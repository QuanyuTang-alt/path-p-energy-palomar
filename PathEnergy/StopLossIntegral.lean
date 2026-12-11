module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The scalar power representation used in Section 7 of arXiv:2605.22730v3. -/

public noncomputable section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace PathEnergy

/-- Second-order stop-loss kernel, applied to a single squared spectral value. -/
@[expose] def stopLoss (u t : ℝ) : ℝ := (max (u - t) 0) ^ 2

private theorem integral_rpow_zero_to (u r : ℝ) (hr : -1 < r) :
    (∫ t in (0 : ℝ)..u, t ^ r) = u ^ (r + 1) / (r + 1) := by
  rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

private theorem polynomial_mul_rpow_eq (u t r : ℝ) (ht : 0 < t) :
    (u - t)^2 * t ^ r = u^2 * t ^ r - (2*u) * t ^ (r + 1) + t ^ (r + 2) := by
  rw [Real.rpow_add ht, Real.rpow_add ht]
  simp only [Real.rpow_one, Real.rpow_ofNat]
  ring

/-- The positive-part square integral represents `u ^ α` for `α > 2`.
The upper endpoint can be any `b ≥ u`, since the stop-loss kernel vanishes beyond `u`. -/
theorem stopLoss_power_identity {u b α : ℝ} (hu : 0 ≤ u) (hub : u ≤ b) (hα : 2 < α) :
    (∫ t in (0 : ℝ)..b, stopLoss u t * t ^ (α - 3)) =
      2 * u ^ α / (α * (α - 1) * (α - 2)) := by
  let r : ℝ := α - 3
  change (∫ t in (0 : ℝ)..b, stopLoss u t * t ^ r) = _
  have hr : -1 < r := by dsimp [r]; linarith
  have hr1 : -1 < r + 1 := by linarith
  have hr2 : -1 < r + 2 := by linarith
  have f0 : IntervalIntegrable (fun t : ℝ => u^2 * t ^ r) volume 0 u :=
    (intervalIntegrable_rpow' hr).const_mul _
  have f1 : IntervalIntegrable (fun t : ℝ => (2*u) * t ^ (r + 1)) volume 0 u :=
    (intervalIntegrable_rpow' hr1).const_mul _
  have f2 : IntervalIntegrable (fun t : ℝ => t ^ (r + 2)) volume 0 u :=
    intervalIntegrable_rpow' hr2
  have hcongr : EqOn (fun t : ℝ => stopLoss u t * t ^ r)
      (fun t => u^2 * t ^ r - (2*u) * t ^ (r + 1) + t ^ (r + 2)) (Ioc 0 u) := by
    intro t ht
    dsimp [stopLoss]
    rw [max_eq_left (sub_nonneg.mpr ht.2)]
    exact polynomial_mul_rpow_eq u t r ht.1
  have hInt0 : IntervalIntegrable (fun t : ℝ => stopLoss u t * t ^ r) volume 0 u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp ((f0.sub f1).add f2)).congr_fun
      (fun t ht => (hcongr ht).symm) measurableSet_Ioc
  have hz : EqOn (fun t : ℝ => stopLoss u t * t ^ r) (fun _ => 0) (Icc u b) := by
    intro t ht
    simp [stopLoss, max_eq_right (sub_nonpos.mpr ht.1)]
  have hInt1 : IntervalIntegrable (fun t : ℝ => stopLoss u t * t ^ r) volume u b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hub]
    refine (integrableOn_const (C := (0 : ℝ)) (by simp)).congr_fun ?_ measurableSet_Ioc
    exact fun t ht => (hz ⟨ht.1.le, ht.2⟩).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt0 hInt1]
  rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le hub] :
    EqOn (fun t => stopLoss u t * t ^ r) (fun _ => 0) [[u,b]])]
  simp only [intervalIntegral.integral_zero, add_zero]
  rw [intervalIntegral.integral_congr_Ioo_of_le hu (hcongr.mono Ioo_subset_Ioc_self),
    intervalIntegral.integral_add (f0.sub f1) f2, intervalIntegral.integral_sub f0 f1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow_zero_to u r hr, integral_rpow_zero_to u (r + 1) hr1,
    integral_rpow_zero_to u (r + 2) hr2]
  rcases hu.eq_or_lt with rfl | hu'
  · simp [Real.zero_rpow (by linarith : r + 2 + 1 ≠ 0),
      Real.zero_rpow (by linarith : α ≠ 0)]
  · have h0 : u ^ (r + 1) * u ^ (2 : ℕ) = u ^ α := by
      rw [← Real.rpow_ofNat, ← Real.rpow_add hu']
      congr 1
      dsimp [r]
      ring
    have h1 : u ^ (r + 1 + 1) * u = u ^ α := by
      nth_rw 2 [← Real.rpow_one u]
      rw [← Real.rpow_add hu']
      congr 1
      dsimp [r]
      ring
    have h2 : r + 2 + 1 = α := by dsimp [r]; ring
    rw [show r + 1 = α - 2 by dsimp [r]; ring] at h0
    rw [show r + 1 + 1 = α - 1 by dsimp [r]; ring] at h1
    rw [h2, show r + 1 + 1 = α - 1 by dsimp [r]; ring,
      show r + 1 = α - 2 by dsimp [r]; ring]
    field_simp [show α ≠ 0 by linarith, show α - 1 ≠ 0 by linarith, show α - 2 ≠ 0 by linarith]
    linear_combination (α * (α - 1)) * h0 - 2 * α * (α - 2) * h1

end PathEnergy
