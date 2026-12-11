module

public import PathEnergy.Stieltjes
import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic
import Mathlib.Algebra.Order.Star.Real

/-! Determinant realization of two coupled finite atomic resolvents. -/

public noncomputable section

open Matrix
open scoped BigOperators

namespace PathEnergy

/-- A fixed-coordinate realization of the coupling of two atomic resolvents. -/
@[expose] def feedbackMatrix {I J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J]
    (a b : I → ℝ) (q e : J → ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  let C₁ : Matrix J I ℝ := of (fun j i => e j*b i)
  let C₂ : Matrix J J ℝ := diagonal (fun j => Real.sqrt (q j))
  let C := fromCols C₁ C₂
  diagonal (Sum.elim a (0 : J → ℝ)) + Cᵀ*C

/-- Finite matrix realization of the feedback factor in a tree-shift
interpolation. The realization adds fixed factors to the denominator, and
requires neither a real-rootedness theorem for general matchings nor any
root-labelling hypothesis. -/
theorem feedbackMatrix_det {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (a b : I → ℝ) (q e : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hq : ∀ j, 0 ≤ q j) :
    (feedbackMatrix a b q e).PosSemidef ∧ ∀ x : ℝ, 0 ≤ x →
      (1+x • feedbackMatrix a b q e).det = (∏ i, (1+x*a i)) * (∏ j, (1+x*q j)) *
        (1+x*(∑ i, (b i)^2/(1+x*a i))*(∑ j, (e j)^2/(1+x*q j))) := by
  let C₁ : Matrix J I ℝ := of (fun j i => e j*b i)
  let C₂ : Matrix J J ℝ := diagonal (fun j => Real.sqrt (q j))
  let C := fromCols C₁ C₂
  let A := diagonal (Sum.elim a (0 : J → ℝ))
  let K := A + Cᵀ*C
  have hA : A.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr (by
    intro k
    cases k with
    | inl i => exact ha i
    | inr j => exact le_rfl)
  change K.PosSemidef ∧ ∀ x : ℝ, 0 ≤ x → (1+x • K).det = _
  refine ⟨hA.add ?_,?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self C
  intro x hx
  let p (i : I) := 1+x*a i
  let r (j : J) := 1+x*q j
  let c := ∑ i, (b i)^2/p i
  let d := ∑ j, (e j)^2/r j
  let U := diagonal (Sum.elim p (1 : J → ℝ))
  let V := diagonal (Sum.elim (fun i => (p i)⁻¹) (1 : J → ℝ))
  have hp (i : I) : 0 < p i := by dsimp [p]; have := ha i; positivity
  have hr (j : J) : 0 < r j := by dsimp [r]; have := hq j; positivity
  have hU : (1 : Matrix (I ⊕ J) (I ⊕ J) ℝ) + x • A = U := by
    ext i j
    by_cases h : i = j
    · subst j
      cases i <;> simp [A,U,p,smul_eq_mul]
    · simp [A,U,h,Matrix.one_apply_ne]
  have hUV : U * V = 1 := by
    rw [show U * V = diagonal (fun k => Sum.elim p (1 : J → ℝ) k *
        Sum.elim (fun i => (p i)⁻¹) (1 : J → ℝ) k) from diagonal_mul_diagonal _ _,
      ← diagonal_one]
    congr 1
    funext k
    cases k with
    | inl i => exact mul_inv_cancel₀ (hp i).ne'
    | inr j => exact one_mul 1
  have hUi : U⁻¹ = V := Matrix.inv_eq_right_inv hUV
  have hdetU : U.det = ∏ i, p i := by
    rw [show U = diagonal (Sum.elim p (1 : J → ℝ)) from rfl, det_diagonal, Fintype.prod_sum_type]
    simp
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (by
    rw [hdetU]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hp i).ne'))
  have hEntry (i j : J) : (C * V * Cᵀ) i j = c * (e i * e j) + diagonal q i j := by
    unfold V
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, C, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr,
      Pi.one_apply, mul_one]
    have h₁ : (∑ k : I, C₁ i k * (p k)⁻¹ * C₁ j k) = c*(e i*e j) := by
      rw [show c*(e i*e j) = ∑ k : I, ((b k)^2/p k)*(e i*e j) from Finset.sum_mul ..]
      apply Finset.sum_congr rfl
      intro k _
      change (e i*b k)*(p k)⁻¹*(e j*b k) = _
      rw [div_eq_mul_inv]
      ring
    have h₂ : (∑ k : J, C₂ i k * C₂ j k) = diagonal q i j := by
      change (C₂ * C₂ᵀ) i j = _
      have hC₂ : C₂ᵀ = C₂ := by
        ext j k
        by_cases h : j = k
        · subst k; rfl
        · simp [C₂, Matrix.transpose_apply, h, Ne.symm h]
      rw [hC₂, show C₂ * C₂ =
        diagonal (fun k => Real.sqrt (q k)*Real.sqrt (q k)) from diagonal_mul_diagonal _ _]
      congr 1
      funext k
      rw [← pow_two, Real.sq_sqrt (hq k)]
    rw [h₁,h₂]
  have hM : 1 + C * U⁻¹ * (x • Cᵀ) = diagonal r + (x*c) • vecMulVec e e := by
    rw [hUi, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hEntry, Matrix.vecMulVec_apply]
    by_cases ht : i = j
    · subst j
      simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, r]
      ring
    · simp only [Matrix.one_apply_ne ht, Matrix.diagonal_apply_ne _ ht]
      ring
  have hR : IsUnit (diagonal r).det := isUnit_iff_ne_zero.mpr (by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr (fun j _ => (hr j).ne'))
  have hInv : (diagonal r)⁻¹ = diagonal (fun j => (r j)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext j
    exact mul_inv_cancel₀ (hr j).ne'
  have hRank : (diagonal r + (x*c) • vecMulVec e e).det =
      (∏ j, r j)*(1+x*c*d) := by
    have hvec : (x*c) • vecMulVec e e = replicateCol Unit (fun j => x*c*e j) * replicateRow Unit e := by
      ext i j
      simp [Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow, Matrix.vecMulVec_apply,
        smul_eq_mul,mul_assoc]
    rw [hvec, Matrix.det_add_replicateCol_mul_replicateRow hR, det_diagonal,
      Matrix.det_eq_elem_of_subsingleton _ (), hInv, Matrix.add_apply, Matrix.one_apply_eq]
    congr 1
    change 1 + _ = 1 + _
    congr 1
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.replicateRow_apply, Matrix.replicateCol_apply]
    rw [show (x*c)*d = ∑ j, (x*c)*((e j)^2/r j) from Finset.mul_sum ..]
    apply Finset.sum_congr rfl
    intro j _
    rw [div_eq_mul_inv]
    ring
  change (1+x • (A + Cᵀ*C)).det = _
  rw [smul_add, ← add_assoc, hU, ← Matrix.smul_mul,
    Matrix.det_add_mul (x • Cᵀ) C hunit,hM,hdetU,hRank]
  change (∏ i, p i) * ((∏ j, r j) * (1+x*c*d)) = (∏ i, p i) * (∏ j, r j) * (1+x*c*d)
  ring

theorem stieltjes_feedback_det {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (a b : I → ℝ) (q e : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hq : ∀ j, 0 ≤ q j) :
    ∃ K : Matrix (I ⊕ J) (I ⊕ J) ℝ, K.PosSemidef ∧ ∀ x : ℝ, 0 ≤ x →
      (1+x • K).det = (∏ i, (1+x*a i)) * (∏ j, (1+x*q j)) *
        (1+x*(∑ i, (b i)^2/(1+x*a i))*(∑ j, (e j)^2/(1+x*q j))) :=
  ⟨feedbackMatrix a b q e, feedbackMatrix_det a b q e ha hq⟩

open Polynomial in
/-- The feedback determinant certifies the real negative roots of the
interpolant once the two deletion-ratio expansions and their common
padding factors have been identified. No differentiability of those roots
is an input of this result. -/
theorem stieltjes_feedback_polynomial_splits {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (a b : I → ℝ) (q e : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hq : ∀ j, 0 ≤ q j)
    (R H W D F : Polynomial ℝ)
    (hR : ∀ x : ℝ, 0 ≤ x → R.eval x ≠ 0) (hH : ∀ x : ℝ, 0 ≤ x → H.eval x ≠ 0)
    (hprod : (∏ i, (1 + C (a i) * X)) * (∏ j, (1 + C (q j) * X)) = F * (R * H))
    (hc : ∀ x : ℝ, 0 ≤ x → W.eval x / R.eval x = ∑ i, (b i)^2/(1+x*a i))
    (hd : ∀ x : ℝ, 0 ≤ x → D.eval x / H.eval x = ∑ j, (e j)^2/(1+x*q j)) :
    let P := R * H + X * W * D
    P.Splits ∧ ∀ r ∈ P.roots, r < 0 := by
  classical
  let P : Polynomial ℝ := R * H + X * W * D
  obtain ⟨K,hK,hdet⟩ := stieltjes_feedback_det a b q e ha hq
  let S : Polynomial ℝ := ∏ k, (1 + C (hK.isHermitian.eigenvalues k) * X)
  have hS x : S.eval x = (1 + x • K).det := by
    rw [det_one_add_smul_eq_eigenvalue_prod K hK.isHermitian]
    simp only [S, eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X, mul_comm]
  have hFP : S = F * P := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℝ)).mono
    intro x hx
    change 0 < x at hx
    change S.eval x = (F*P).eval x
    have h := congrArg (Polynomial.eval x) hprod
    simp only [eval_mul, eval_prod, eval_add, eval_one, eval_C, eval_X] at h
    rw [hS, hdet x hx.le, ← hc x hx.le, ← hd x hx.le]
    simp_rw [mul_comm x] at h ⊢
    rw [h]
    simp only [P,eval_mul,eval_add,eval_X]
    field_simp [hR x hx.le, hH x hx.le]
  have hS₀ : S ≠ 0 := by
    intro he
    have he' := hS 0
    simp [he] at he'
  have hSplits : S.Splits := by
    apply Splits.prod
    intro k _
    let d := hK.isHermitian.eigenvalues k
    by_cases hz : d = 0
    · change (1 + C d * X).Splits
      simpa [hz] using (Splits.one : (1 : Polynomial ℝ).Splits)
    · have he : (1 + C d * X : Polynomial ℝ) = C d * (X - C (-d⁻¹)) := by
        rw [mul_sub, ← C_mul, mul_neg, mul_inv_cancel₀ hz, C_neg, C_1, sub_neg_eq_add, add_comm]
      change (1 + C d * X).Splits
      rw [he]
      exact (Splits.X_sub_C _).C_mul _
  refine ⟨hSplits.of_dvd hS₀ ⟨F, by rw [hFP,mul_comm]⟩, ?_⟩
  intro r hr
  by_contra! hn
  have hpr := isRoot_of_mem_roots hr
  have hh := hS r
  rw [hFP,eval_mul,show P.eval r = 0 from hpr,mul_zero] at hh
  exact (PosDef.one.add_posSemidef (hK.smul hn)).det_pos.ne' hh.symm

end PathEnergy
