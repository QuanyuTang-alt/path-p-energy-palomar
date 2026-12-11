module

public import PathEnergy.StopLossIntegral
import Mathlib.Tactic

/-! The finite-spectrum analytic implication in Section 7. -/

public noncomputable section

open Set MeasureTheory intervalIntegral
open scoped BigOperators Interval

namespace PathEnergy

private theorem continuous_stopLoss (u : ℝ) : Continuous (stopLoss u) := by
  unfold stopLoss
  exact ((continuous_const.sub continuous_id).max continuous_const).pow 2

private theorem intervalIntegrable_stopLoss_mul (u b α : ℝ) (hα : 2 < α) :
    IntervalIntegrable (fun t : ℝ => stopLoss u t * t ^ (α - 3)) volume 0 b := by
  have h : IntervalIntegrable (fun t : ℝ => t ^ (α - 3)) volume 0 b :=
    intervalIntegrable_rpow' (by linarith)
  simpa only [mul_comm] using h.mul_continuousOn (continuous_stopLoss u).continuousOn

private theorem finiteStopLoss_integral {ι : Type*} [Fintype ι]
    (u : ι → ℝ) {b α : ℝ} (hα : 2 < α) (hu : ∀ i, 0 ≤ u i) (hub : ∀ i, u i ≤ b) :
    (∫ t in (0 : ℝ)..b, (∑ i, stopLoss (u i) t) * t ^ (α - 3)) =
      (2 / (α * (α - 1) * (α - 2))) * ∑ i, u i ^ α := by
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun i _ => intervalIntegrable_stopLoss_mul (u i) b α hα),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [stopLoss_power_identity (hu i) (hub i) hα]
  ring

/-- Stop-loss domination implies domination of the higher real power sums.
Strict second-moment domination implies strict higher power domination. -/
theorem powerSum_compare_of_stopLoss {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    {α : ℝ} (hα : 2 < α)
    (h : ∀ t ≥ 0, (∑ j, stopLoss (v j) t) ≤ ∑ i, stopLoss (u i) t) :
    (∑ j, v j ^ α) ≤ (∑ i, u i ^ α) ∧
      ((∑ j, (v j)^2) < (∑ i, (u i)^2) → (∑ j, v j ^ α) < (∑ i, u i ^ α)) := by
  classical
  let b : ℝ := 1 + (∑ i, u i) + ∑ j, v j
  have hbu (i : ι) : u i ≤ b := by
    have h₁ := Finset.single_le_sum (f := u) (fun i _ => hu i) (Finset.mem_univ i)
    have h₂ : 0 ≤ ∑ j, v j := Finset.sum_nonneg (fun j _ => hv j)
    dsimp [b]; linarith
  have hbv (j : κ) : v j ≤ b := by
    have h₁ := Finset.single_le_sum (f := v) (fun j _ => hv j) (Finset.mem_univ j)
    have h₂ : 0 ≤ ∑ i, u i := Finset.sum_nonneg (fun i _ => hu i)
    dsimp [b]; linarith
  have hb : 0 < b := by
    have hu' : 0 ≤ ∑ i, u i := Finset.sum_nonneg (fun i _ => hu i)
    have hv' : 0 ≤ ∑ j, v j := Finset.sum_nonneg (fun j _ => hv j)
    dsimp [b]; linarith
  let U := fun t : ℝ => ∑ i, stopLoss (u i) t
  let V := fun t : ℝ => ∑ j, stopLoss (v j) t
  let w := fun t : ℝ => t ^ (α - 3)
  have hI (x : ℝ → ℝ) (hc : Continuous x) :
      IntervalIntegrable (fun t => w t * x t) volume 0 b :=
    (intervalIntegrable_rpow' (by linarith : -1 < α - 3)).mul_continuousOn hc.continuousOn
  have hcu : Continuous U := continuous_finsetSum _ fun i _ => continuous_stopLoss (u i)
  have hcv : Continuous V := continuous_finsetSum _ fun j _ => continuous_stopLoss (v j)
  have hwt (t : ℝ) (ht : 0 ≤ t) : 0 ≤ w t := Real.rpow_nonneg ht _
  have hUv : ∀ t, 0 ≤ t → V t ≤ U t := h
  let C := 2 / (α * (α - 1) * (α - 2))
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (by norm_num) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  have eu : (∫ t in (0 : ℝ)..b, w t * U t) = C * ∑ i, u i ^ α := by
    simpa only [mul_comm (w _), U, w, C] using finiteStopLoss_integral u hα hu hbu
  have ev : (∫ t in (0 : ℝ)..b, w t * V t) = C * ∑ j, v j ^ α := by
    simpa only [mul_comm (w _), V, w, C] using finiteStopLoss_integral v hα hv hbv
  have hm := integral_mono_on hb.le (hI V hcv) (hI U hcu)
    (fun t ht => mul_le_mul_of_nonneg_left (hUv t ht.1) (hwt t ht.1))
  rw [eu, ev] at hm
  refine ⟨le_of_mul_le_mul_left hm hC, ?_⟩
  intro hstrict
  have hpos : 0 < U 0 - V 0 := by
    apply sub_pos.mpr
    simpa only [U, V, stopLoss, sub_zero, max_eq_left (hu _), max_eq_left (hv _)] using hstrict
  let f := fun t : ℝ => U t - V t
  have hcf : Continuous f := hcu.sub hcv
  have hnear : ∀ᶠ t in nhds (0 : ℝ), 0 < f t :=
    (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0 from continuousAt_const).eventually_lt
      hcf.continuousAt hpos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let c := min (ε / 2) (b / 2)
  have hc : 0 < c := lt_min (by linarith) (by linarith)
  have hcb : c ≤ b := (min_le_right _ _).trans (by linarith)
  have hi := hI f hcf
  have hiz : IntervalIntegrable (fun t => w t * f t) volume 0 c :=
    hi.mono_set (by rw [uIcc_of_le hb.le, uIcc_of_le hc.le]; exact Icc_subset_Icc (le_refl _) hcb)
  have hic : IntervalIntegrable (fun t => w t * f t) volume c b :=
    hi.mono_set (by rw [uIcc_of_le hb.le, uIcc_of_le hcb]; exact Icc_subset_Icc hc.le (le_refl _))
  have hpz : 0 < ∫ t in (0 : ℝ)..c, w t * f t := by
    refine intervalIntegral_pos_of_pos_on hiz (fun t ht => mul_pos (Real.rpow_pos_of_pos ht.1 _) (hball ?_)) hc
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    have hce : c ≤ ε / 2 := min_le_left _ _
    linarith [ht.2]
  have hpc : 0 ≤ ∫ t in c..b, w t * f t :=
    integral_nonneg hcb (fun t ht => mul_nonneg (hwt t (hc.le.trans ht.1))
      (sub_nonneg.mpr (hUv t (hc.le.trans ht.1))))
  have hpb : 0 < ∫ t in (0 : ℝ)..b, w t * f t := by
    rw [← integral_add_adjacent_intervals hiz hic]
    linarith
  have he : (∫ t in (0 : ℝ)..b, w t * f t) =
      (∫ t in (0 : ℝ)..b, w t * U t) - (∫ t in (0 : ℝ)..b, w t * V t) := by
    simp only [f, mul_sub, intervalIntegral.integral_sub (hI U hcu) (hI V hcv)]
  rw [he, eu, ev] at hpb
  exact lt_of_mul_lt_mul_left (sub_pos.mp hpb) hC.le

end PathEnergy
