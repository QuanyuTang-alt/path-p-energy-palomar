module

public import PathEnergy.BipartiteGram
import Mathlib.Tactic

/-! A Schur-complement identity for attaching a bipartite core to a single
vertex of a second bipartite graph. -/

public noncomputable section

open Matrix

namespace PathEnergy

/-- A rank-one rectangular block attaches the first bipartite piece to the
second. The determinant is the product of the old Gram determinants times
one feedback factor. The identity does not require the pieces to be trees. -/
theorem det_gram_gluing {I L J R : Type*} [Fintype I] [Fintype L] [Fintype J] [Fintype R]
    [DecidableEq I] [DecidableEq L] [DecidableEq J] [DecidableEq R]
    (X : Matrix I L ℝ) (Y : Matrix J R ℝ) (b : L → ℝ) (e : J → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    let B := fromBlocks X (0 : Matrix I R ℝ) (vecMulVec e b) Y
    let A := (1 : Matrix L L ℝ) + x • (Xᵀ * X)
    let C := (1 : Matrix J J ℝ) + x • (Y * Yᵀ)
    (1 + x • (B * Bᵀ)).det = A.det * C.det *
      (1 + x * (b ⬝ᵥ (A⁻¹ *ᵥ b)) * (e ⬝ᵥ (C⁻¹ *ᵥ e))) := by
  let B := fromBlocks X (0 : Matrix I R ℝ) (vecMulVec e b) Y
  let A := (1 : Matrix L L ℝ) + x • (Xᵀ * X)
  let P := (1 : Matrix I I ℝ) + x • (X * Xᵀ)
  let C := (1 : Matrix J J ℝ) + x • (Y * Yᵀ)
  let u := X *ᵥ b
  let v := b ᵥ* Xᵀ
  have hX : (X * Xᵀ).PosSemidef := by simpa only [transpose_transpose] using gram_real_psd Xᵀ
  have hY : (Y * Yᵀ).PosSemidef := by simpa only [transpose_transpose] using gram_real_psd Yᵀ
  have hP : IsUnit P.det := isUnit_iff_ne_zero.mpr (PosDef.one.add_posSemidef (hX.smul hx)).det_pos.ne'
  have hC : IsUnit C.det := isUnit_iff_ne_zero.mpr (PosDef.one.add_posSemidef (hY.smul hx)).det_pos.ne'
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (PosDef.one.add_posSemidef ((gram_real_psd X).smul hx)).det_pos.ne'
  letI := P.invertibleOfIsUnitDet hP
  have hB : 1 + x • (B * Bᵀ) = fromBlocks P (x • vecMulVec u e) (x • vecMulVec e v)
      (C + (x * (b ⬝ᵥ b)) • vecMulVec e e) := by
    simp only [B, fromBlocks_transpose, transpose_zero, transpose_vecMulVec, fromBlocks_multiply,
      ← fromBlocks_one (l := I) (m := J), fromBlocks_smul, fromBlocks_add]
    rw [Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, add_zero, add_zero]
    rw [mul_vecMulVec, vecMulVec_mul, vecMulVec_mul_vecMulVec]
    simp only [zero_add, smul_add, P, C, u, v]
    rw [vecMulVec_smul (b ⬝ᵥ b) e e, smul_smul]
    congr 1
    abel
  have intertwine : P * X = X * A := by
    simp only [P, A, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hinv : P⁻¹ * X = X * A⁻¹ := by
    calc
      _ = (P⁻¹ * X) * (A * A⁻¹) := by rw [mul_nonsing_inv _ hA, Matrix.mul_one]
      _ = P⁻¹ * (X * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← intertwine, ← Matrix.mul_assoc P⁻¹ P X, nonsing_inv_mul _ hP, Matrix.one_mul]
  have hId : (1 : Matrix L L ℝ) - x • (Xᵀ * P⁻¹ * X) = A⁻¹ := by
    have h : A * A⁻¹ = 1 := mul_nonsing_inv _ hA
    rw [show Xᵀ * P⁻¹ * X = (Xᵀ * X) * A⁻¹ by rw [Matrix.mul_assoc, hinv, ← Matrix.mul_assoc]]
    have he : A⁻¹ + x • ((Xᵀ * X) * A⁻¹) = 1 := by
      simpa only [A, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] using h
    rw [sub_eq_iff_eq_add, add_comm]
    exact ((add_comm _ _).trans he).symm
  have hq : (b ⬝ᵥ b) - x * (v ⬝ᵥ (P⁻¹ *ᵥ u)) = b ⬝ᵥ (A⁻¹ *ᵥ b) := by
    have H := congrArg (fun M : Matrix L L ℝ => b ⬝ᵥ (M *ᵥ b)) hId
    simpa only [sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, ← mulVec_mulVec, Matrix.dotProduct_mulVec, u, v, vecMul_vecMul] using H
  change (1+x • (B * Bᵀ)).det = _
  rw [hB, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have hs : C + (x * (b ⬝ᵥ b)) • vecMulVec e e -
      (x • vecMulVec e v) * P⁻¹ * (x • vecMulVec u e) =
      C + vecMulVec ((x * (b ⬝ᵥ (A⁻¹ *ᵥ b))) • e) e := by
    have hcross : (x • vecMulVec e v) * P⁻¹ * (x • vecMulVec u e) =
        (x*x*(v ⬝ᵥ (P⁻¹ *ᵥ u))) • vecMulVec e e := by
      simp only [vecMulVec_mul, ← smul_vecMulVec, Matrix.dotProduct_mulVec, mul_assoc]
      rw [vecMul_vecMulVec, dotProduct_smul]
      ext j k
      simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcross, add_sub_assoc, ← sub_smul, ← hq, mul_sub, mul_assoc, smul_vecMulVec]
  rw [hs, det_rankOne_update _ hC]
  simp only [mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [show P.det = A.det from det_shift_gram_eq X x]
  ring

end PathEnergy
