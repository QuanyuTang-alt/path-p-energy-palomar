module

public import PathEnergy.ResolventScalars
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Scalar Mellin representation of the integrated resolvent, Section 3.1.
The normalization is given by a positive integral rather than a sine formula. -/

@[expose] public noncomputable section
open Set MeasureTheory intervalIntegral

namespace PathEnergy

private theorem kernel_deriv (y : ℝ) (hy : 0 ≤ y) :
    HasDerivAt resolventKernel (y/(1+y)) y := by
  have hp : 0 < 1 + y := by positivity
  have h := (hasDerivAt_id y).sub (((hasDerivAt_id y).const_add 1).log hp.ne')
  unfold resolventKernel
  convert h using 1
  · ext t; rfl
  · simp only [id_eq]
    field_simp
    ring

/-- The integrated resolvent is bounded by both a linear and a quadratic function. -/
theorem resolventKernel_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ resolventKernel y ∧ resolventKernel y ≤ y ∧ resolventKernel y ≤ y^2/2 := by
  have hlog := Real.log_nonneg (show 1 ≤ 1+y by linarith)
  have hnonneg : 0 ≤ resolventKernel y := by
    simpa [resolventKernel] using resolventKernel_monotone (show 0 ∈ Ici (0:ℝ) by simp) hy hy
  refine ⟨hnonneg, by unfold resolventKernel; linarith, ?_⟩
  let f := fun z : ℝ => z^2/2 - resolventKernel z
  have hder (z : ℝ) (hz : 0 ≤ z) : HasDerivAt f (z - z/(1+z)) z := by
    have hf : HasDerivAt (fun t : ℝ => t^2/2) z z := by
      convert ((hasDerivAt_id z).pow 2).div_const 2 using 1
      · ext t; rfl
      · change z = (2 * z ^ (2 - 1) * 1) / 2
        ring
    exact hf.sub (kernel_deriv z hz)
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · exact fun z hz => (hder z hz).continuousAt.continuousWithinAt
    · intro z hz
      have hz' : 0 < z := by simpa using hz
      exact (hder z hz'.le).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : 0 < z := by simpa using hz
      rw [(hder z hz'.le).deriv]
      apply sub_nonneg.mpr
      exact (div_le_iff₀ (by positivity : 0 < 1+z)).2 (by nlinarith [sq_nonneg z])
  have h0 : f 0 = 0 := by simp [f, resolventKernel]
  have hh := hm (show 0 ∈ Ici (0:ℝ) by simp) (show y ∈ Ici (0:ℝ) from hy) hy
  rw [h0] at hh
  exact sub_nonneg.mp hh

/-- The Mellin kernel in the v3 proof of Lemma 3.1. -/
def mellinKernel (α u x : ℝ) : ℝ := resolventKernel (x*u) * x ^ (-α-1)

private theorem continuousOn_mellinKernel (α u : ℝ) (hu : 0 ≤ u) :
    ContinuousOn (mellinKernel α u) (Ioi 0) := by
  have hc : ContinuousOn (fun x : ℝ => x * u) (Ioi 0) :=
    (continuous_id.mul continuous_const).continuousOn
  have hlog : ContinuousOn (fun x : ℝ => Real.log (1 + x * u)) (Ioi 0) :=
    (continuousOn_const.add hc).log (fun x hx => by
      have : 0 < x := hx
      exact (show 0 < 1 + x*u by positivity).ne')
  exact (hc.sub hlog).mul (continuousOn_id.rpow_const fun x hx =>
    Or.inl (show 0 < x from hx).ne')

/-- The Mellin kernel is integrable at both endpoints for `1 < α < 2`. -/
theorem integrableOn_mellinKernel {α u : ℝ} (hα₀ : 1 < α) (hα₁ : α < 2) (hu : 0 ≤ u) :
    IntegrableOn (mellinKernel α u) (Ioi 0) := by
  have hbound (x : ℝ) (hx : 0 < x) := resolventKernel_bounds (mul_nonneg hx.le hu)
  have hsq (x : ℝ) (hx : 0 < x) : x^2 * x ^ (-α-1) = x ^ (1-α) := by
    rw [← Real.rpow_ofNat, ← Real.rpow_add hx]
    congr 1
    ring
  have hlin (x : ℝ) (hx : 0 < x) : x * x ^ (-α-1) = x ^ (-α) := by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hnear : IntegrableOn (mellinKernel α u) (Ioo 0 1) := by
    have hi : IntegrableOn (fun x : ℝ => x ^ (1-α)) (Ioo 0 1) :=
      (integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine (hi.const_mul (u^2/2)).mono' ((continuousOn_mellinKernel α u hu).mono
      Ioo_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioo) ?_
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro x hx
    have hx' : 0 < x := hx.1
    rw [mellinKernel, Real.norm_of_nonneg (mul_nonneg (hbound x hx').1 (Real.rpow_nonneg hx'.le _))]
    calc
      _ ≤ (x*u)^2/2 * x ^ (-α-1) :=
        mul_le_mul_of_nonneg_right (hbound x hx').2.2 (Real.rpow_nonneg hx'.le _)
      _ = _ := by
        have he : (x*u)^2/2 * x ^ (-α-1) = (u^2/2)*(x^2*x ^ (-α-1)) := by ring
        rw [he, hsq x hx']
  have hfar : IntegrableOn (mellinKernel α u) (Ioi 1) := by
    have hi : IntegrableOn (fun x : ℝ => x ^ (-α)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine (hi.const_mul u).mono' ((continuousOn_mellinKernel α u hu).mono
      (Ioi_subset_Ioi zero_le_one) |>.aestronglyMeasurable measurableSet_Ioi) ?_
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    rw [mellinKernel, Real.norm_of_nonneg (mul_nonneg (hbound x hx').1 (Real.rpow_nonneg hx'.le _))]
    calc
      _ ≤ (x*u) * x ^ (-α-1) :=
        mul_le_mul_of_nonneg_right (hbound x hx').2.1 (Real.rpow_nonneg hx'.le _)
      _ = _ := by rw [mul_comm x u, mul_assoc, hlin x hx']
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (hnear.congr_set_ae Ioo_ae_eq_Ioc.symm).union hfar

/-- The scalar Mellin formula, normalized by the value at `u = 1`. -/
theorem mellinKernel_scaling {α u : ℝ} (hα : 1 < α) (hu : 0 ≤ u) :
    (∫ x in Ioi 0, mellinKernel α u x) =
      u ^ α * ∫ x in Ioi 0, mellinKernel α 1 x := by
  rcases hu.eq_or_lt with hu | hu
  · subst u
    simp [mellinKernel, resolventKernel, Real.zero_rpow (by linarith : α ≠ 0)]
  · have hh : EqOn (mellinKernel α u)
        (fun x : ℝ => u ^ (α+1) * mellinKernel α 1 (x*u)) (Ioi 0) := by
      intro x hx
      have hx' : 0 < x := hx
      unfold mellinKernel
      dsimp
      rw [mul_one, Real.mul_rpow hx'.le hu.le]
      have he : u ^ (α+1) * u ^ (-α-1) = 1 := by
        rw [← Real.rpow_add hu, show α + 1 + (-α-1) = 0 by ring, Real.rpow_zero]
      calc
        _ = (u ^ (α+1) * u ^ (-α-1)) * (resolventKernel (x*u) * x ^ (-α-1)) := by rw [he, one_mul]
        _ = _ := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hh, MeasureTheory.integral_const_mul,
      integral_comp_mul_right_Ioi (mellinKernel α 1) 0 hu, zero_mul, smul_eq_mul,
      ← mul_assoc, Real.rpow_add hu, Real.rpow_one]
    field_simp [hu.ne']

/-- The normalization constant in the scalar Mellin identity is strictly positive. -/
theorem mellinKernel_one_pos {α : ℝ} (hα₀ : 1 < α) (hα₁ : α < 2) :
    0 < ∫ x in Ioi 0, mellinKernel α 1 x := by
  have hi := integrableOn_mellinKernel hα₀ hα₁ (u := 1) zero_le_one
  have hp (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : 0 < mellinKernel α 1 x := by
    have hx' : 0 < x := hx
    simp only [mellinKernel, mul_one]
    refine mul_pos ?_ (Real.rpow_pos_of_pos hx' _)
    unfold resolventKernel
    have hl := Real.log_lt_sub_one_of_pos (show 0 < 1+x by positivity) (by linarith : 1+x ≠ 1)
    linarith
  have he : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ mellinKernel α 1 x :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => (hp x hx).le
  apply (integral_pos_iff_support_of_nonneg_ae he hi).2
  have hsub : Ioo (0:ℝ) 1 ⊆ Function.support (mellinKernel α 1) :=
    fun x hx => (hp x hx.1).ne'
  have hm : (volume.restrict (Ioi (0 : ℝ))) (Ioo 0 1) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
    simp [Real.volume_Ioo]
  exact bot_lt_iff_ne_bot.mpr (fun hz => hm (measure_mono_null hsub hz))

open scoped BigOperators

/-- The finite scalar comparison of Section 3.1. No ordering of the entries is required. -/
theorem powerSum_compare_of_resolvent {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    {α : ℝ} (hα₀ : 1 < α) (hα₁ : α < 2)
    (hc : ∀ x > 0, (∑ j, resolventKernel (x * v j)) ≤ ∑ i, resolventKernel (x * u i)) :
    (∑ j, v j ^ α) ≤ (∑ i, u i ^ α) ∧
      ((∃ x > 0, (∑ j, resolventKernel (x * v j)) < ∑ i, resolventKernel (x * u i)) →
        (∑ j, v j ^ α) < ∑ i, u i ^ α) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let C := ∫ x, mellinKernel α 1 x ∂μ
  have hC : 0 < C := mellinKernel_one_pos hα₀ hα₁
  have hIu : Integrable (fun x => ∑ i, mellinKernel α (u i) x) μ :=
    integrable_finsetSum _ (fun i _ => integrableOn_mellinKernel hα₀ hα₁ (hu i))
  have hIv : Integrable (fun x => ∑ j, mellinKernel α (v j) x) μ :=
    integrable_finsetSum _ (fun j _ => integrableOn_mellinKernel hα₀ hα₁ (hv j))
  have hVu : (∫ x, (∑ i, mellinKernel α (u i) x) ∂μ) = (∑ i, u i ^ α) * C := by
    rw [MeasureTheory.integral_finsetSum _ (fun i _ => integrableOn_mellinKernel hα₀ hα₁ (hu i)),
      Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => mellinKernel_scaling hα₀ (hu i))
  have hVv : (∫ x, (∑ j, mellinKernel α (v j) x) ∂μ) = (∑ j, v j ^ α) * C := by
    rw [MeasureTheory.integral_finsetSum _ (fun j _ => integrableOn_mellinKernel hα₀ hα₁ (hv j)),
      Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => mellinKernel_scaling hα₀ (hv j))
  have hle : ∀ᵐ x ∂μ, (∑ j, mellinKernel α (v j) x) ≤ ∑ i, mellinKernel α (u i) x := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro x hx
    simp only [mellinKernel, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc x hx) (Real.rpow_nonneg (le_of_lt hx) _)
  have h := MeasureTheory.integral_mono_ae hIv hIu hle
  rw [hVv, hVu] at h
  refine ⟨le_of_mul_le_mul_right h hC, ?_⟩
  rintro ⟨x, hx, hlt⟩
  let f := fun t : ℝ => (∑ i, mellinKernel α (u i) t) - ∑ j, mellinKernel α (v j) t
  have hf : ContinuousOn f (Ioi 0) :=
    (continuousOn_finsetSum _ (fun i _ => continuousOn_mellinKernel α (u i) (hu i))).sub
      (continuousOn_finsetSum _ (fun j _ => continuousOn_mellinKernel α (v j) (hv j)))
  have hfx : 0 < f x := by
    apply sub_pos.mpr
    simp only [mellinKernel, ← Finset.sum_mul]
    exact mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hx _)
  have hfAt : ContinuousAt f x := hf.continuousAt (isOpen_Ioi.mem_nhds hx)
  have hnear : ∀ᶠ t in nhds x, 0 < f t :=
    (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) x from continuousAt_const).eventually_lt hfAt hfx
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  have hs : Ioo x (x + ε) ⊆ Function.support f := by
    intro t ht
    apply (hball ?_).ne'
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2]
  have hm : μ (Ioo x (x+ε)) ≠ 0 := by
    dsimp [μ]
    have hsub : Ioo x (x+ε) ⊆ Ioi (0 : ℝ) := fun _ ht => hx.trans ht.1
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub]
    simp [Real.volume_Ioo, hε]
  have hnonneg : ∀ᵐ t ∂μ, 0 ≤ f t := hle.mono (fun t ht => sub_nonneg.mpr ht)
  have hp := (integral_pos_iff_support_of_nonneg_ae hnonneg (hIu.sub hIv)).2
    (bot_lt_iff_ne_bot.mpr (fun hz => hm (measure_mono_null hs hz)))
  change 0 < ∫ t, ((∑ i, mellinKernel α (u i) t) - ∑ j, mellinKernel α (v j) t) ∂μ at hp
  rw [MeasureTheory.integral_sub hIu hIv, hVu, hVv] at hp
  exact lt_of_mul_lt_mul_right (sub_pos.mp hp) hC.le

/-- A lower bound which, together with the quadratic upper bound, gives the
second-order coefficient at zero. -/
theorem resolventKernel_lower {y : ℝ} (hy : 0 ≤ y) :
    y^2 / (2 * (1+y)) ≤ resolventKernel y := by
  let f := fun z : ℝ => resolventKernel z - z^2 / (2*(1+y))
  have hp : 0 < 1+y := by positivity
  have hder (z : ℝ) (hz : 0 ≤ z) : HasDerivAt f (z/(1+z) - z/(1+y)) z := by
    have hq : HasDerivAt (fun t : ℝ => t^2 / (2*(1+y))) (z/(1+y)) z := by
      convert ((hasDerivAt_id z).pow 2).div_const (2*(1+y)) using 1
      · ext t; rfl
      · change _ = (2*z^(2-1)*1)/(2*(1+y))
        field_simp
        ring
    exact (kernel_deriv z hz).sub hq
  have hm : MonotoneOn f (Icc 0 y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    · exact fun z hz => (hder z hz.1).continuousAt.continuousWithinAt
    · intro z hz
      have hz' : z ∈ Icc 0 y := interior_subset hz
      exact (hder z hz'.1).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : z ∈ Icc 0 y := interior_subset hz
      rw [(hder z hz'.1).deriv]
      apply sub_nonneg.mpr
      exact div_le_div_of_nonneg_left hz'.1 (by linarith [hz'.1]) (by linarith [hz'.2])
  have hh := hm (show 0 ∈ Icc (0:ℝ) y from ⟨le_rfl, hy⟩)
    (show y ∈ Icc (0:ℝ) y from ⟨hy, le_rfl⟩) hy
  have h0 : f 0 = 0 := by simp [f, resolventKernel]
  rw [h0] at hh
  exact sub_nonneg.mp hh

end PathEnergy
