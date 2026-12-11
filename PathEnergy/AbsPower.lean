module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! Strict convexity of the scalar function used in the spectral cut reduction. -/

public section
namespace PathEnergy
open Set

/-- The absolute real power is strictly convex for exponents greater than one. -/
theorem strictConvexOn_abs_rpow {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ univ (fun t : ℝ => |t| ^ p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  simp only [smul_eq_mul]
  have hmono := Real.strictMonoOn_rpow_Ici_of_exponent_pos (show 0 < p by linarith)
  have ht : |a*x+b*y| ≤ a*|x|+b*|y| := by
    calc
      _ ≤ |a*x| + |b*y| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  by_cases h : |x| = |y|
  · have hy : y = -x := by
      have hs : x^2 = y^2 := by rw [← sq_abs x, ← sq_abs y, h]
      have hz : (x-y)*(x+y) = 0 := by nlinarith
      rcases mul_eq_zero.mp hz with hz | hz
      · exact (hxy (sub_eq_zero.mp hz)).elim
      · linarith
    have hx : x ≠ 0 := fun hx => hxy (by simp [hy, hx])
    have hd : |a-b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hlt : |a*x+b*y| < |x| := by
      rw [hy, show a*x+b*(-x) = (a-b)*x by ring, abs_mul]
      exact mul_lt_of_lt_one_left (abs_pos.mpr hx) hd
    rw [← h, ← add_mul, hab, one_mul]
    exact hmono (abs_nonneg _) (abs_nonneg _) hlt
  · have hw : 0 ≤ a*|x|+b*|y| := by positivity
    exact (hmono.monotoneOn (abs_nonneg _) hw ht).trans_lt
      ((strictConvexOn_rpow hp).2 (show |x| ∈ Ici 0 from abs_nonneg _)
        (show |y| ∈ Ici 0 from abs_nonneg _) h ha hb hab)

end PathEnergy
