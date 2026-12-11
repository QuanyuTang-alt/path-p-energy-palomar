module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Algebra of the path matching-polynomial recurrence in Section 2.3.
The graph-to-polynomial identification is a separate task. -/

@[expose] public section

namespace PathEnergy

/-- The value of the matching recurrence on an `n`-vertex path. -/
def pathRecurrence {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 1
  | 1 => 1
  | n + 2 => pathRecurrence x (n+1) + x * pathRecurrence x n

theorem pathRecurrence_add_two {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    pathRecurrence x (n+2) = pathRecurrence x (n+1) + x * pathRecurrence x n := by
  rw [pathRecurrence]

/-- Joining two nonempty path segments contributes the term for using the joining edge. -/
theorem pathRecurrence_concat {R : Type*} [CommRing R] (x : R) (a b : ℕ) :
    pathRecurrence x (a+b+2) = pathRecurrence x (a+1) * pathRecurrence x (b+1) +
      x * pathRecurrence x a * pathRecurrence x b := by
  induction a using Nat.twoStepInduction with
  | zero =>
      simp only [Nat.zero_add, pathRecurrence]
      ring
  | one =>
      rw [show 1 + b + 2 = b + 1 + 2 by omega, pathRecurrence_add_two,
        show b + 1 + 1 = b + 2 by omega, pathRecurrence_add_two x b]
      simp only [pathRecurrence]
      ring
  | more a ih₀ ih₁ =>
      rw [show a + 2 + b + 2 = (a + b + 2) + 2 by omega, pathRecurrence_add_two,
        show a+b+2+1 = (a+1)+b+2 by omega, ih₀, ih₁,
        show a+2+1 = (a+1)+2 by omega, pathRecurrence_add_two x (a+1),
        pathRecurrence_add_two x a]
      ring

/-- The one-shorter concatenation identity used in Lemma 2.7. -/
theorem pathRecurrence_concat_sub_one {R : Type*} [CommRing R] (x : R) (a b : ℕ) :
    pathRecurrence x (a+b+1) = pathRecurrence x a * pathRecurrence x (b+1) +
      pathRecurrence x (a+1) * pathRecurrence x b - pathRecurrence x a * pathRecurrence x b := by
  cases b with
  | zero => simp [pathRecurrence]
  | succ b =>
      rw [show a+(b+1)+1 = a+b+2 by omega, pathRecurrence_concat,
        show b+1+1 = b+2 by omega, pathRecurrence_add_two]
      ring

/-- The exact algebra of the one-branch shift, after decomposing matchings at the
attachment vertex of the two arms. This is not the graph decomposition lemma. -/
theorem pathRecurrence_branch_shift {R : Type*} [CommRing R] (x C Cdel W : R)
    (a b : ℕ) (hC : C - Cdel = x * W) :
    (pathRecurrence x (a+b+2) * C + x * pathRecurrence x (a+b+1) * Cdel) -
      (pathRecurrence x (a+1) * pathRecurrence x (b+1) * C +
        x * (pathRecurrence x a * pathRecurrence x (b+1) +
          pathRecurrence x (a+1) * pathRecurrence x b) * Cdel) =
      x^2 * pathRecurrence x a * pathRecurrence x b * W := by
  rw [pathRecurrence_concat, pathRecurrence_concat_sub_one]
  linear_combination x * pathRecurrence x a * pathRecurrence x b * hC

end PathEnergy
