module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import PathEnergy.ResolventMatrix
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-! The rank-one determinant identity used in Section 3.3. -/

public noncomputable section
open Matrix
open scoped BigOperators

namespace PathEnergy

/-- The determinant multiplier for an invertible real matrix plus a rank-one matrix. -/
theorem det_rankOne_update {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : IsUnit A.det) (u v : ι → ℝ) :
    (A + vecMulVec u v).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  rw [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow hA,
    Matrix.mul_assoc, ← replicateCol_mulVec]
  congr 1
  rw [det_unique]
  simp

/-- A positive semidefinite shift has a contractive inverse quadratic form. -/
theorem resolvent_quadratic_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : Q.PosSemidef) (b : ι → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ b ⬝ᵥ (((1 : Matrix ι ι ℝ) + x • Q)⁻¹ *ᵥ b) ∧
    b ⬝ᵥ (((1 : Matrix ι ι ℝ) + x • Q)⁻¹ *ᵥ b) ≤ b ⬝ᵥ b := by
  let M : Matrix ι ι ℝ := 1 + x • Q
  let v := M⁻¹ *ᵥ b
  have hM : M.PosDef := Matrix.PosDef.one.add_posSemidef (hQ.smul hx)
  have hv : M *ᵥ v = b := by
    dsimp only [v]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), one_mulVec]
  have hb : v + x • (Q *ᵥ v) = b := by
    simpa only [M, add_mulVec, one_mulVec, smul_mulVec] using hv
  have hn (w : ι → ℝ) : 0 ≤ w ⬝ᵥ w := by
    unfold dotProduct
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hq : 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg v
  have hf : 0 ≤ (x • (Q *ᵥ v)) ⬝ᵥ v := by
    rw [smul_dotProduct, dotProduct_comm (Q *ᵥ v) v, smul_eq_mul]
    exact mul_nonneg hx hq
  change 0 ≤ b ⬝ᵥ v ∧ b ⬝ᵥ v ≤ b ⬝ᵥ b
  rw [← hb]
  simp only [add_dotProduct, dotProduct_add]
  rw [dotProduct_comm v (x • (Q *ᵥ v))]
  constructor
  · linarith [hn v]
  · linarith [hn (x • (Q *ᵥ v))]

/-- The integrated-resolvent gain for a positive semidefinite Gram matrix after
adding one row, as in the matrix step of Lemma 3.4. -/
theorem matrix_resolvent_rank_one_gain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : Q.PosSemidef) (b : ι → ℝ) {x : ℝ} (hx : 0 ≤ x) : by
    let hP : (Q + vecMulVec b b).PosSemidef := hQ.add (by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star b)
    exact resolventKernel ((b ⬝ᵥ b)*x) ≤
      matrixResolvent (Q + vecMulVec b b) hP.isHermitian x - matrixResolvent Q hQ.isHermitian x := by
  let P := Q + vecMulVec b b
  have hP : P.PosSemidef := hQ.add (by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star b)
  let M : Matrix ι ι ℝ := 1 + x • Q
  let s : ℝ := b ⬝ᵥ (M⁻¹ *ᵥ b)
  have hM : M.PosDef := Matrix.PosDef.one.add_posSemidef (hQ.smul hx)
  have hs : 0 ≤ s ∧ s ≤ b ⬝ᵥ b := resolvent_quadratic_bounds Q hQ b hx
  have h₀ : 0 < 1 + x*s := by have := hs.1; positivity
  have hdet : ((1 : Matrix ι ι ℝ) + x • P).det = M.det * (1 + x*s) := by
    have he : (1 : Matrix ι ι ℝ) + x • P = M + vecMulVec (x • b) b := by
      simp only [P, smul_add, M, add_assoc, smul_vecMulVec]
    rw [he, det_rankOne_update _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')]
    simp only [mulVec_smul, dotProduct_smul, smul_eq_mul, s]
  have ht : P.trace = Q.trace + b ⬝ᵥ b := by
    simp only [P, Matrix.trace_add, Matrix.trace_vecMulVec]
  change _ ≤ matrixResolvent P hP.isHermitian x - matrixResolvent Q hQ.isHermitian x
  rw [matrixResolvent_eq_trace_log_det P hP hx, matrixResolvent_eq_trace_log_det Q hQ hx,
    hdet, ht, Real.log_mul hM.det_pos.ne' h₀.ne']
  change _ ≤ x * (Q.trace + b ⬝ᵥ b) - (Real.log M.det + Real.log (1+x*s)) -
    (x * Q.trace - Real.log M.det)
  linarith [resolvent_rank_one_gain_bound hx hs.1 hs.2]

/-- The diagonal of the inverse of a shifted Gram matrix is at least the reciprocal
of the original diagonal. The proof uses matrix Cauchy--Schwarz on a coordinate vector. -/
theorem resolvent_inv_diagonal_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : Q.PosSemidef) (i : ι) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x * Q i i)⁻¹ ≤ ((1 : Matrix ι ι ℝ) + x • Q)⁻¹ i i := by
  let M : Matrix ι ι ℝ := 1 + x • Q
  let e : ι → ℝ := Pi.single i 1
  let v := M⁻¹ *ᵥ e
  have hM : M.PosDef := PosDef.one.add_posSemidef (hQ.smul hx)
  have he : M *ᵥ v = e := by
    unfold v
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), one_mulVec]
  have hn : e ⬝ᵥ e = 1 := by simp [e]
  have hw : (e ⬝ᵥ (M *ᵥ e)) = 1 + x * Q i i := by
    simp [e, M, single_dotProduct, smul_eq_mul]
  have ht : (v ⬝ᵥ e) = M⁻¹ i i := by
    rw [dotProduct_comm]
    simp [e, v, single_dotProduct]
  have hCS := hM.star_dotProduct_mulVec_mul_le e v
  simp only [star_trivial, he, hn, one_mul, hw, ht] at hCS
  change (1 + x * Q i i)⁻¹ ≤ M⁻¹ i i
  rw [inv_eq_one_div, div_le_iff₀]
  · simpa only [mul_comm] using hCS
  · have h : 0 < M i i := hM.diag_pos
    simpa [M, smul_eq_mul] using h

/-- The inverse quadratic form of a shifted positive semidefinite matrix is
an atomic Stieltjes transform with nonnegative weights. -/
theorem resolvent_quadratic_eq_spectral_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : Q.PosSemidef) (b : ι → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    b ⬝ᵥ (((1 : Matrix ι ι ℝ) + x • Q)⁻¹ *ᵥ b) = ∑ i,
      (((star (hQ.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)) *ᵥ b) i)^2 /
        (1 + x*hQ.isHermitian.eigenvalues i) := by
  let U := hQ.isHermitian.eigenvectorUnitary
  let M : Matrix ι ι ℝ := U
  let d := hQ.isHermitian.eigenvalues
  let D := diagonal (fun i => 1+x*d i)
  let E := diagonal (fun i => (1+x*d i)⁻¹)
  let c := star M *ᵥ b
  let f := Unitary.conjStarAlgAut ℝ _ U
  have hp (i : ι) : 0 < 1+x*d i := by
    have hi : 0 ≤ d i := hQ.eigenvalues_nonneg i
    positivity
  have hQ' : Q = f (diagonal d) := by
    simpa only [f,U,d,RCLike.ofReal_real_eq_id,Function.id_comp] using hQ.isHermitian.spectral_theorem
  have hD : (1 : Matrix ι ι ℝ) + x • diagonal d = D := by
    ext i j
    by_cases h : i = j
    · subst j; simp [D,smul_eq_mul]
    · simp [D,h,Matrix.one_apply_ne,diagonal_apply_ne]
  have hf : (1 : Matrix ι ι ℝ) + x • Q = f D := by
    rw [← hD,map_add,map_one,map_smul,← hQ']
  have hmul : D * E = 1 := by
    dsimp only [D, E]
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hp i).ne'
  have hi : ((1 : Matrix ι ι ℝ) + x • Q)⁻¹ = f E := by
    apply Matrix.inv_eq_right_inv
    rw [hf,← map_mul,hmul,map_one]
  have hT : star M = Mᵀ := by ext i j; exact star_trivial _
  have hb : b ᵥ* M = c := by
    unfold c
    rw [hT, Matrix.mulVec_transpose]
  rw [hi]
  change b ⬝ᵥ ((M * E * star M) *ᵥ b) = _
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.dotProduct_mulVec,hb]
  change c ⬝ᵥ (E *ᵥ c) = ∑ i, (c i)^2/(1+x*d i)
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [E]
  rw [mulVec_diagonal, div_eq_mul_inv]
  ring

end PathEnergy
