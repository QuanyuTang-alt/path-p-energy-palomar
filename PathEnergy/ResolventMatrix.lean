module

public import PathEnergy.ResolventScalars
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! Spectral and determinant formulas for the integrated resolvent (Section 3.2). -/

@[expose] public noncomputable section
open Matrix
open scoped BigOperators

namespace PathEnergy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of the integrated resolvent kernel over the eigenvalues of a Hermitian matrix. -/
def matrixResolvent (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : ℝ) : ℝ :=
  ∑ i : ι, resolventKernel (x * hA.eigenvalues i)

/-- The matrix `I + xA` has determinant given by multiplying the shifted eigenvalues. -/
theorem det_one_add_smul_eq_eigenvalue_prod (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : ℝ) :
    ((1 : Matrix ι ι ℝ) + x • A).det = ∏ i, (1 + x * hA.eigenvalues i) := by
  let D := diagonal hA.eigenvalues
  let U := hA.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℝ _ U
  have hspec : A = f D := by
    simpa only [D, f, U, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using hA.spectral_theorem
  have hconj (M : Matrix ι ι ℝ) : (f M).det = M.det := by
    dsimp [f]
    rw [Matrix.det_mul, Matrix.det_mul]
    have h := congrArg Matrix.det (Unitary.coe_star_mul_self U)
    rw [Matrix.det_mul, Matrix.det_one] at h
    calc
      (U : Matrix ι ι ℝ).det * M.det * (star (U : Matrix ι ι ℝ)).det =
          ((star (U : Matrix ι ι ℝ)).det * (U : Matrix ι ι ℝ).det) * M.det := by ring
      _ = M.det := by rw [h, one_mul]
  calc
    ((1 : Matrix ι ι ℝ) + x • A).det = ((1 : Matrix ι ι ℝ) + x • f D).det :=
      congrArg (fun M : Matrix ι ι ℝ => ((1 : Matrix ι ι ℝ) + x • M).det) hspec
    _ = ((1 : Matrix ι ι ℝ) + x • D).det := by
      have hm : f ((1 : Matrix ι ι ℝ) + x • D) = (1 : Matrix ι ι ℝ) + x • f D := by
        simp only [map_add, map_one, map_smul]
      exact (congrArg Matrix.det hm).symm.trans (hconj _)
    _ = ∏ i, (1 + x * hA.eigenvalues i) := by
      have hdiag : (1 : Matrix ι ι ℝ) + x • D = diagonal (fun i => 1+x*hA.eigenvalues i) := by
        ext i j
        by_cases h : i = j
        · subst j; simp [D, smul_eq_mul]
        · simp [D, Matrix.one_apply_ne h, diagonal_apply_ne _ h]
      rw [hdiag, det_diagonal]

/-- For a positive semidefinite matrix, the spectral resolvent is `x tr A − log det(I + xA)`. -/
theorem matrixResolvent_eq_trace_log_det (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    {x : ℝ} (hx : 0 ≤ x) : matrixResolvent A hA.isHermitian x =
      x * A.trace - Real.log (((1 : Matrix ι ι ℝ) + x • A).det) := by
  rw [matrixResolvent, det_one_add_smul_eq_eigenvalue_prod A hA.isHermitian,
    Real.log_prod (fun i _ => (show 0 < 1 + x * hA.isHermitian.eigenvalues i by
      have := hA.eigenvalues_nonneg i
      positivity).ne'), hA.isHermitian.trace_eq_sum_eigenvalues]
  simp only [resolventKernel, Finset.sum_sub_distrib, Finset.mul_sum, RCLike.ofReal_real_eq_id, id_eq]

end PathEnergy
