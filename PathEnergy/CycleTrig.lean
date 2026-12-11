module

public import PathEnergy.CycleSpectrum
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Trigonometric pair comparison for the even-cycle stop-loss bound. -/

public section

open Set
open scoped Real

namespace PathEnergy

private theorem cosine_pos_on {x : ℝ} (hx : x ∈ Ico 0 (π/2)) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩

private theorem convex_tan_nonneg : ConvexOn ℝ (Ico 0 (π/2)) Real.tan := by
  have h (x : ℝ) (hx : x ∈ Ico 0 (π/2)) := Real.hasDerivAt_tan (cosine_pos_on hx).ne'
  refine MonotoneOn.convexOn_of_deriv (convex_Ico _ _) (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro a ha b hb hab
  have ha' := interior_subset ha
  have hb' := interior_subset hb
  rw [(h a ha').deriv, (h b hb').deriv]
  apply one_div_le_one_div_of_le (sq_pos_of_pos (cosine_pos_on hb'))
  exact pow_le_pow_left₀ (cosine_pos_on hb').le
    (Real.cos_le_cos_of_nonneg_of_le_pi ha'.1 (by linarith [hb'.2, Real.pi_pos]) hab) 2

private theorem tan_div_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π/2) :
    Real.tan a / a ≤ Real.tan b / b := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  have hh := convex_tan_nonneg.secant_mono_aux2 (x := 0) (y := a) (z := b)
    ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨(ha.trans hab).le, hb⟩ ha hab
  simpa only [Real.tan_zero, sub_zero] using hh

private theorem cosine_product_of_sq {a b u v : ℝ} (hb : 0 < b) (hba : b < a)
    (hau : a ≤ u) (huv : u < v) (hv : v < π/2) (hsq : a^2-b^2 ≤ v^2-u^2) :
    Real.cos v * Real.cos b ≤ Real.cos u * Real.cos a := by
  let F (x : ℝ) := -Real.log (Real.cos (Real.sqrt x))
  have ha := hb.trans hba
  have hu := ha.trans_le hau
  have hv' := hu.trans huv
  have hD (x : ℝ) (hx : x ∈ Ioo 0 ((π/2)^2)) :
      HasDerivAt F (Real.tan (Real.sqrt x) / (2 * Real.sqrt x)) x := by
    have hp := Real.sqrt_pos.2 hx.1
    have hU : Real.sqrt x < π/2 := by
      have hh := Real.sqrt_lt_sqrt hx.1.le hx.2
      rwa [Real.sqrt_sq (by positivity : 0 ≤ π/2)] at hh
    have hc := cosine_pos_on (x := Real.sqrt x) ⟨hp.le, hU⟩
    convert ((((Real.hasDerivAt_log hc.ne').comp _ (Real.hasDerivAt_cos _)).neg).comp _
      (Real.hasDerivAt_sqrt hx.1.ne')) using 1
    · rfl
    · rw [Real.tan_eq_sin_div_cos]
      ring
  have hs (x : ℝ) (hx : 0 < x) (hxv : x ≤ v) : x^2 ∈ Ioo 0 ((π/2)^2) := by
    refine ⟨sq_pos_of_pos hx, ?_⟩
    exact pow_lt_pow_left₀ (hxv.trans_lt hv) hx.le (by decide)
  have hsB := hs b hb (hba.le.trans (hau.trans huv.le))
  have hsA := hs a ha (hau.trans huv.le)
  have hsU := hs u hu huv.le
  have hsV := hs v hv' le_rfl
  have lt₁ := pow_lt_pow_left₀ hba hb.le (by decide : 2 ≠ 0)
  have lt₂ := pow_lt_pow_left₀ huv hu.le (by decide : 2 ≠ 0)
  have supp {l r : ℝ} (hl : l ∈ Ioo 0 ((π/2)^2)) (hr : r ∈ Ioo 0 ((π/2)^2)) :
      Icc l r ⊆ Ioo 0 ((π/2)^2) := fun _ hx => ⟨hl.1.trans_le hx.1, hx.2.trans_lt hr.2⟩
  have mvt {l r : ℝ} (hl : l ∈ Ioo 0 ((π/2)^2)) (hr : r ∈ Ioo 0 ((π/2)^2)) (hlr : l < r) :=
    exists_deriv_eq_slope F hlr
      (fun x hx => (hD x (supp hl hr hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hD x (supp hl hr (Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt)
  obtain ⟨y, hy, hey⟩ := mvt hsB hsA lt₁
  obtain ⟨z, hz, hez⟩ := mvt hsU hsV lt₂
  have hy' := supp hsB hsA (Ioo_subset_Icc_self hy)
  have hz' := supp hsU hsV (Ioo_subset_Icc_self hz)
  have hyz : y ≤ z := hy.2.le.trans ((pow_le_pow_left₀ ha.le hau 2).trans hz.1.le)
  have hsz : Real.sqrt z < π/2 := by
    have hh := Real.sqrt_lt_sqrt hz'.1.le hz'.2
    rwa [Real.sqrt_sq (by positivity : 0 ≤ π/2)] at hh
  have slopes := tan_div_mono (Real.sqrt_pos.2 hy'.1) (Real.sqrt_le_sqrt hyz) hsz
  have hm : deriv F y ≤ deriv F z := by
    rw [(hD y hy').deriv, (hD z hz').deriv]
    simp only [div_mul_eq_div_div, div_right_comm _ (2:ℝ)]
    exact div_le_div_of_nonneg_right slopes (by norm_num)
  have hnon : 0 ≤ deriv F z := by
    rw [(hD z hz').deriv, Real.tan_eq_sin_div_cos]
    have hsp := Real.sqrt_nonneg z
    have h₁ := Real.sin_nonneg_of_nonneg_of_le_pi hsp (by linarith [Real.pi_pos])
    exact div_nonneg (div_nonneg h₁ (cosine_pos_on ⟨hsp,hsz⟩).le) (by positivity)
  have hyEq : deriv F y * (a^2-b^2) = F (a^2) - F (b^2) := by
    rw [hey, div_mul_cancel₀ _ (sub_ne_zero.mpr lt₁.ne')]
  have hzEq : deriv F z * (v^2-u^2) = F (v^2) - F (u^2) := by
    rw [hez, div_mul_cancel₀ _ (sub_ne_zero.mpr lt₂.ne')]
  have hle : F (a^2) - F (b^2) ≤ F (v^2) - F (u^2) := by
    rw [← hyEq, ← hzEq]
    exact (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr lt₁.le)).trans
      (mul_le_mul_of_nonneg_left hsq hnon)
  dsimp only [F] at hle
  rw [Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, Real.sqrt_sq hv'.le, Real.sqrt_sq hu.le] at hle
  have cb := cosine_pos_on (x := b) ⟨hb.le, by linarith⟩
  have ca := cosine_pos_on (x := a) ⟨ha.le, by linarith⟩
  have cu := cosine_pos_on (x := u) ⟨hu.le, by linarith⟩
  have cv := cosine_pos_on (x := v) ⟨hv'.le, hv⟩
  apply Real.strictMonoOn_log.le_iff_le (mul_pos cv cb) (mul_pos cu ca) |>.mp
  rw [Real.log_mul cv.ne' cb.ne', Real.log_mul cu.ne' ca.ne']
  linarith only [hle]

private theorem cosine_product_upper_half {a b u v : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (ha : a ≤ π/2) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ π)
    (hs : v-u ≤ a-b) (hh : π/2 ≤ v) :
    Real.cos v * Real.cos b ≤ Real.cos u * Real.cos a := by
  have hb' := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hba.trans ha⟩
  have ha' := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha⟩
  have hv' : Real.cos v ≤ 0 := by
    simpa only [Real.cos_pi_div_two] using
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/2) hv hh
  by_cases hU : u ≤ π/2
  · have hu' := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hU⟩
    exact (mul_nonpos_of_nonpos_of_nonneg hv' hb').trans (mul_nonneg hu' ha')
  · let r := v-u
    let s := a-b
    have hr : 0 ≤ r := sub_nonneg.mpr huv
    have hs' : r ≤ s := hs
    have hs₀ : 0 ≤ s := hr.trans hs'
    have hsπ : s ≤ π := by dsimp [s]; linarith [Real.pi_pos]
    have hm := Real.cos_le_cos_of_nonneg_of_le_pi hr hsπ hs'
    have hu' : Real.cos u ≤ 0 := by
      simpa only [Real.cos_pi_div_two] using
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/2) (huv.trans hv)
          (le_of_not_ge hU)
    have H₁ := mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu (huv.trans hv)) hb')
      (Real.sin_nonneg_of_nonneg_of_le_pi hr (hs'.trans hsπ))
    have H₂ := mul_nonneg (mul_nonneg (neg_nonneg.mpr hu')
      (Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith [Real.pi_pos])))
      (Real.sin_nonneg_of_nonneg_of_le_pi hs₀ hsπ)
    have H₃ := mul_nonneg (mul_nonneg (neg_nonneg.mpr hu') hb') (sub_nonneg.mpr hm)
    have e₁ : v = u+r := by dsimp [r]; ring
    have e₂ : a = b+s := by dsimp [s]; ring
    rw [e₁,e₂,Real.cos_add,Real.cos_add]
    nlinarith only [H₁,H₂,H₃]

private theorem cycle_square_gap (m h : ℝ) (hh : 2 ≤ h) (hm : 4*h-1 ≤ m) :
    0 ≤ (8*h-6)*m^2 - (4*h^2-4*h+2)*(4*m+1) := by
  let d := m - (4*h-1)
  let a := h-2
  have hd : 0 ≤ d := sub_nonneg.mpr hm
  have ha : 0 ≤ a := sub_nonneg.mpr hh
  have he : (8*h-6)*m^2 - (4*h^2-4*h+2)*(4*m+1) =
      (8*a+10)*d^2 + (48*a^2+144*a+100)*d + 4*h*(16*a^2+43*a+25) := by
    unfold d a
    ring
  rw [he]
  positivity

private theorem cos_sq_pair_identity (x y : ℝ) :
    Real.cos x^2 + Real.cos y^2 = 1 + Real.cos (x+y)*Real.cos (x-y) := by
  rw [Real.cos_add, Real.cos_sub]
  have hx : Real.sin x^2 = 1 - Real.cos x^2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hy : Real.sin y^2 = 1 - Real.cos y^2 := by linarith [Real.sin_sq_add_cos_sq y]
  calc
    _ = 1 + (Real.cos x^2 * Real.cos y^2 - Real.sin x^2 * Real.sin y^2) := by rw [hx,hy]; ring
    _ = _ := by ring

/-- The trigonometric pairing of the even-cycle and path squared spectra. -/
theorem even_cycle_cos_sq_pair (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) (h2 : 2*h ≤ m) :
    Real.cos ((2*(h : ℝ)-1)*π/(2*(m : ℝ)+1))^2 +
      Real.cos (2*(h : ℝ)*π/(2*(m : ℝ)+1))^2 ≤
    Real.cos (((h : ℝ)-1)*π/m)^2 + Real.cos ((h : ℝ)*π/m)^2 := by
  let a : ℝ := π/m
  let b : ℝ := π/(2*(m : ℝ)+1)
  let u : ℝ := (2*(h : ℝ)-1)*a
  let v : ℝ := (4*(h : ℝ)-1)*b
  have hrm : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hrh : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hr2 : 2*(h : ℝ) ≤ m := by exact_mod_cast h2
  have mp : (0:ℝ) < m := by linarith
  have mq : (0:ℝ) < 2*(m : ℝ)+1 := by positivity
  have pb : 0 < b := div_pos Real.pi_pos mq
  have ba : b < a := div_lt_div_of_pos_left Real.pi_pos mp (by linarith)
  have ha : a ≤ π/2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hrm
  have au : a ≤ u := by
    dsimp [u]
    nlinarith [mul_nonneg (show 0 ≤ (h : ℝ)-1 by linarith) (pb.le.trans ba.le)]
  have uv : u < v := by
    dsimp [u,v,a,b]
    simp only [← mul_div_assoc]
    rw [div_lt_div_iff₀ mp mq]
    have hh' := mul_pos Real.pi_pos (show 0 < (m : ℝ)+1-2*(h : ℝ) by linarith)
    nlinarith only [hh']
  have vp : v ≤ π := by
    dsimp [v,b]
    rw [← mul_div_assoc, div_le_iff₀ mq]
    nlinarith only [mul_nonneg Real.pi_pos.le (show 0 ≤ 2*(m : ℝ)+1-(4*(h : ℝ)-1) by linarith)]
  have hs : v-u ≤ a-b := by
    suffices H : v+b ≤ u+a by linarith
    dsimp [v,u]
    have hc := mul_le_mul_of_nonneg_left (show 2*b ≤ a by
      dsimp [a,b]
      rw [← mul_div_assoc, div_le_div_iff₀ mq mp]
      nlinarith only [Real.pi_pos]) (show 0 ≤ 2*(h : ℝ) by positivity)
    linarith only [hc]
  have hprod : Real.cos v * Real.cos b ≤ Real.cos u * Real.cos a := by
    by_cases hv : π/2 ≤ v
    · exact cosine_product_upper_half pb.le ba.le ha (pb.le.trans (ba.le.trans au)) uv.le vp hs hv
    have hv' : v < π/2 := lt_of_not_ge hv
    by_cases hsmall : h = 1 ∧ m < 5
    · obtain ⟨rfl, hm'⟩ := hsmall
      have hm2 : m ≠ 2 := by
        rintro rfl
        norm_num [v,b] at hv'
        linarith [Real.pi_pos]
      rcases (show m = 3 ∨ m = 4 by omega) with rfl | rfl
      · have hs := Real.sin_le (x := π/14) (by positivity)
        have hc : Real.cos (3 * (π / 7)) = Real.sin (π / 14) := by
          rw [← Real.sin_pi_div_two_sub]
          congr 1
          ring
        have hn : 0 ≤ Real.cos (3*(π/7)) :=
          (cosine_pos_on ⟨by positivity, by linarith [Real.pi_pos]⟩).le
        have hsmall3 : Real.cos (3*(π/7)) * Real.cos (π/7) ≤ Real.cos (π/3)*Real.cos (π/3) := by
          calc
            _ ≤ Real.cos (3*(π/7)) * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) hn
            _ ≤ _ := by rw [hc,mul_one,Real.cos_pi_div_three]; linarith [Real.pi_lt_d2]
        simpa [a,b,u,v, show (4:ℝ)-1 = 3 by norm_num,
          show (2:ℝ)-1 = 1 by norm_num, show (2:ℝ)*3+1 = 7 by norm_num] using hsmall3
      · have ht : Real.cos (3*(π/9)) * Real.cos (π/9) ≤ Real.cos (π/4)*Real.cos (π/4) := by
          rw [show 3 * (π/9) = π/3 by ring, Real.cos_pi_div_three, Real.cos_pi_div_four]
          have hs := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
          nlinarith only [hs, Real.cos_le_one (π/9)]
        simpa [a,b,u,v, show (4:ℝ)-1 = 3 by norm_num,
          show (2:ℝ)-1 = 1 by norm_num, show (2:ℝ)*4+1 = 9 by norm_num] using ht
    · apply cosine_product_of_sq pb ba au uv hv'
      have hvAlg : 4*h ≤ m+1 := by
        by_contra! H
        have H' : (m : ℝ)+2 ≤ 4*(h : ℝ) := by
          exact_mod_cast (show m+2 ≤ 4*h by omega)
        have Hv : (4*(h : ℝ)-1)*π < (π/2)*(2*(m : ℝ)+1) := by
          apply (div_lt_iff₀ mq).mp
          simpa only [v,b,mul_div_assoc] using hv'
        nlinarith only [Hv, Real.pi_pos,
          mul_nonneg Real.pi_pos.le (sub_nonneg.mpr H')]
      have hgap : 0 ≤ (8*(h : ℝ)-6)*(m : ℝ)^2 -
          (4*(h : ℝ)^2-4*(h : ℝ)+2)*(4*(m : ℝ)+1) := by
        by_cases h1 : h = 1
        · subst h
          have hm5 : (5:ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
          norm_num
          nlinarith only [mul_nonneg (sub_nonneg.mpr hm5) (show 0 ≤ (m : ℝ)+1 by positivity)]
        · apply cycle_square_gap _ _ (by exact_mod_cast (show 2 ≤ h by omega))
          have hcast : 4*(h : ℝ) ≤ (m : ℝ)+1 := by exact_mod_cast hvAlg
          linarith only [hcast]
      dsimp [u,v,a,b]
      field_simp [mp.ne', mq.ne']
      nlinarith only [hgap]
  have hl := cos_sq_pair_identity ((2*(h : ℝ)-1)*b) (2*(h : ℝ)*b)
  have hr := cos_sq_pair_identity (((h : ℝ)-1)*a) ((h : ℝ)*a)
  have hl1 : (2*(h : ℝ)-1)*b + 2*(h : ℝ)*b = v := by dsimp [v]; ring
  have hl2 : (2*(h : ℝ)-1)*b - 2*(h : ℝ)*b = -b := by ring
  have hr1 : ((h : ℝ)-1)*a + (h : ℝ)*a = u := by dsimp [u]; ring
  have hr2' : ((h : ℝ)-1)*a - (h : ℝ)*a = -a := by ring
  rw [hl1,hl2,Real.cos_neg] at hl
  rw [hr1,hr2',Real.cos_neg] at hr
  simp only [a,b,← mul_div_assoc] at hl hr
  linarith only [hl,hr,hprod]

end PathEnergy
