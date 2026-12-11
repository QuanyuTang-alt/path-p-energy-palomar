module

public import PathEnergy.RankOne
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-! A finite-dimensional realization of the rational Stieltjes closure
in Lemma 2.11. The Schur complement is implemented by solving a block system. -/

public noncomputable section

open Matrix
open scoped BigOperators

namespace PathEnergy

/-- A positive semidefinite matrix extended by an all-zero block. -/
private theorem psd_extend_zero {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℝ) (hA : A.PosSemidef) :
    (fromBlocks A (0 : Matrix I J ℝ) (0 : Matrix J I ℝ) (0 : Matrix J J ℝ)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have h := hA.isHermitian.eq
    change (fromBlocks A (0 : Matrix I J ℝ) 0 0)ᴴ = _
    simp only [fromBlocks_conjTranspose, conjTranspose_zero, h]
  · intro w
    have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
      funext i
      cases i <;> rfl
    have h := hA.dotProduct_mulVec_nonneg (w ∘ Sum.inl)
    simp only [star_trivial] at h ⊢
    simp only [fromBlocks_mulVec, zero_mulVec, add_zero]
    conv_rhs =>
      arg 1
      rw [hw]
    simpa only [sumElim_dotProduct_sumElim, dotProduct_zero, add_zero] using h

/-- For two atomic positive resolvents `c` and `d`, the expression
`c / (1 + x*c*d)` is again a finite sum of positive resolvent factors.
The representing weights and support are independent of `x`. -/
theorem stieltjes_feedback_closure {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (a : I → ℝ) (b : I → ℝ) (q e : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hq : ∀ j, 0 ≤ q j) :
    ∃ r w : I ⊕ J → ℝ, (∀ k, 0 ≤ r k) ∧ (∀ k, 0 ≤ w k) ∧
      ∀ x : ℝ, 0 ≤ x →
        let c := ∑ i, (b i)^2/(1+x*a i)
        let d := ∑ j, (e j)^2/(1+x*q j)
        c/(1+x*c*d) = ∑ k, w k/(1+x*r k) := by
  let A : Matrix I I ℝ := diagonal a
  have hA : A.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr ha
  let C₁ : Matrix J I ℝ := fun j i => e j*b i
  let C₂ : Matrix J J ℝ := diagonal (fun j => Real.sqrt (q j))
  let C := fromCols C₁ C₂
  let K := fromBlocks A (0 : Matrix I J ℝ) (0 : Matrix J I ℝ) (0 : Matrix J J ℝ) + Cᵀ*C
  have hK : K.PosSemidef := (psd_extend_zero A hA).add (by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact posSemidef_conjTranspose_mul_self C)
  let B : I ⊕ J → ℝ := Sum.elim b 0
  let w (k : I ⊕ J) := (((star (hK.isHermitian.eigenvectorUnitary : Matrix (I ⊕ J) (I ⊕ J) ℝ)) *ᵥ B) k)^2
  refine ⟨hK.isHermitian.eigenvalues,w,hK.eigenvalues_nonneg,fun _ => sq_nonneg _,?_⟩
  intro x hx
  let P (i : I) := 1+x*a i
  let Q (j : J) := 1+x*q j
  let c := ∑ i, (b i)^2/P i
  let d := ∑ j, (e j)^2/Q j
  let D := 1+x*c*d
  have hP (i : I) : 0 < P i := by unfold P; have := ha i; positivity
  have hQ (j : J) : 0 < Q j := by unfold Q; have := hq j; positivity
  have hD : 0 < D := by
    have hc : 0 ≤ c := Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hP i).le)
    have hd : 0 ≤ d := Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (hQ j).le)
    unfold D
    positivity
  let z₁ (i : I) := b i/(P i*D)
  let z₂ (j : J) := -x * Real.sqrt (q j)*e j*c/(Q j*D)
  let z : I ⊕ J → ℝ := Sum.elim z₁ z₂
  have hdot : b ⬝ᵥ z₁ = c/D := by
    unfold dotProduct c
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold z₁
    field_simp [(hP i).ne',hD.ne']
  have hC₁ (j : J) : (C₁ *ᵥ z₁) j = e j*(c/D) := by
    rw [← hdot]
    change (∑ i, (e j*b i)*z₁ i) = e j * (∑ i, b i*z₁ i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hCz (j : J) : (C *ᵥ z) j = (e j/Q j)*(c/D) := by
    change (fromCols C₁ C₂ *ᵥ Sum.elim z₁ z₂) j = _
    rw [fromCols_mulVec_sumElim, Pi.add_apply, hC₁]
    change e j*(c/D)+(diagonal (fun j => Real.sqrt (q j)) *ᵥ z₂) j = _
    rw [mulVec_diagonal]
    have hs := Real.sq_sqrt (hq j)
    unfold z₂
    field_simp [(hQ j).ne',hD.ne']
    unfold Q
    nlinarith only [congrArg (fun r : ℝ => x*e j*c*r) hs]
  have hCt : Cᵀ *ᵥ (C *ᵥ z) = Sum.elim (fun i => b i*d*(c/D))
      (fun j => Real.sqrt (q j)*(e j/Q j)*(c/D)) := by
    change (fromCols C₁ C₂)ᵀ *ᵥ (C *ᵥ z) = _
    rw [transpose_fromCols,fromRows_mulVec]
    funext k
    cases k with
    | inl i =>
      change (∑ j, e j*b i*(C *ᵥ z) j) = b i*d*(c/D)
      simp_rw [hCz]
      unfold d
      rw [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    | inr j =>
      change ((diagonal (fun k => Real.sqrt (q k)))ᵀ *ᵥ (C *ᵥ z)) j = _
      rw [diagonal_transpose,mulVec_diagonal,hCz]
      exact (mul_assoc _ _ _).symm
  let M : Matrix (I ⊕ J) (I ⊕ J) ℝ := 1+x • K
  have hsys : M *ᵥ z = B := by
    change ((1 : Matrix (I ⊕ J) (I ⊕ J) ℝ)+x • K) *ᵥ z = B
    rw [add_mulVec,one_mulVec,smul_mulVec]
    change z+x • ((fromBlocks A (0 : Matrix I J ℝ) (0 : Matrix J I ℝ) (0 : Matrix J J ℝ)
      + Cᵀ*C) *ᵥ z) = B
    rw [add_mulVec,← mulVec_mulVec,hCt,fromBlocks_mulVec,zero_mulVec,zero_mulVec,zero_mulVec,
      add_zero,add_zero]
    funext k
    cases k with
    | inl i =>
      change z₁ i+x*((A *ᵥ z₁) i+b i*d*(c/D)) = b i
      change z₁ i+x*((diagonal a *ᵥ z₁) i+b i*d*(c/D)) = b i
      rw [mulVec_diagonal]
      unfold z₁
      field_simp [(hP i).ne',hD.ne']
      unfold P D
      ring
    | inr j =>
      change z₂ j+x*(0+Real.sqrt (q j)*(e j/Q j)*(c/D)) = 0
      unfold z₂
      rw [zero_add]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring
  have hM : M.PosDef := PosDef.one.add_posSemidef (hK.smul hx)
  have hz : M⁻¹ *ᵥ B = z := by
    rw [← hsys,mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),one_mulVec]
  have h := resolvent_quadratic_eq_spectral_sum K hK B hx
  change B ⬝ᵥ (M⁻¹ *ᵥ B) = ∑ k, w k/(1+x*hK.isHermitian.eigenvalues k) at h
  rw [hz] at h
  change Sum.elim b 0 ⬝ᵥ Sum.elim z₁ z₂ = _ at h
  rw [sumElim_dotProduct_sumElim,zero_dotProduct,add_zero,hdot] at h
  exact h

/-- Jacobi's complementary principal-minor identity. Multiplying a matrix
with identity rows off `s` by `A⁻¹` swaps the two sets of identity rows. -/
theorem det_complementary_principal_minors {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : IsUnit A.det) (s : Finset I) :
    (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det =
      A.det * (A⁻¹.submatrix (fun i : (sᶜ : Finset I) => i.val)
        (fun i : (sᶜ : Finset I) => i.val)).det := by
  let E : Matrix I I ℝ := Matrix.of (s.piecewise A.row (1 : Matrix I I ℝ).row)
  let F : Matrix I I ℝ := Matrix.of ((sᶜ : Finset I).piecewise A⁻¹.row (1 : Matrix I I ℝ).row)
  have hmul : E * A⁻¹ = F := by
    ext i j
    by_cases hi : i ∈ s
    · have hrow : ∀ k, E i k = A i k := by
        intro k
        change (s.piecewise A.row (1 : Matrix I I ℝ).row) i k = _
        rw [Finset.piecewise, ite_eq_left hi]
        rfl
      have hf : F i j = (1 : Matrix I I ℝ) i j := by
        change ((sᶜ : Finset I).piecewise A⁻¹.row (1 : Matrix I I ℝ).row) i j = _
        rw [Finset.piecewise, ite_eq_right (fun h => Finset.mem_compl.mp h hi)]
        rfl
      rw [Matrix.mul_apply, hf]
      simp_rw [hrow]
      exact congrArg (fun M : Matrix I I ℝ => M i j) (Matrix.mul_nonsing_inv A hA)
    · have hrow : ∀ k, E i k = (1 : Matrix I I ℝ) i k := by
        intro k
        change (s.piecewise A.row (1 : Matrix I I ℝ).row) i k = _
        rw [Finset.piecewise, ite_eq_right hi]
        rfl
      have hf : F i j = A⁻¹ i j := by
        change ((sᶜ : Finset I).piecewise A⁻¹.row (1 : Matrix I I ℝ).row) i j = _
        rw [Finset.piecewise, ite_eq_left (Finset.mem_compl.mpr hi)]
        rfl
      rw [Matrix.mul_apply, hf]
      simp_rw [hrow]
      exact congrArg (fun M : Matrix I I ℝ => M i j) (Matrix.one_mul A⁻¹)
  have he : E.det = (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det :=
    Matrix.det_piecewise_one_eq_submatrix_det A s
  have hf : F.det = (A⁻¹.submatrix (fun i : (sᶜ : Finset I) => i.val)
        (fun i : (sᶜ : Finset I) => i.val)).det :=
    Matrix.det_piecewise_one_eq_submatrix_det A⁻¹ _
  have heq : F * A = E := by rw [← hmul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.mul_one]
  have hd := congrArg Matrix.det heq
  rw [Matrix.det_mul, he, hf, mul_comm] at hd
  exact hd.symm

/-- The two-coordinate Cauchy–Binet identity in scalar form. In the
resolvent application, `p` and `q` are the two rows of the eigenbasis. -/
theorem stieltjes_two_minor {I : Type*} [Fintype I] (p q d : I → ℝ) :
    (∑ i, p i^2*d i) * (∑ i, q i^2*d i) - (∑ i, (p i*q i)*d i)^2 =
      (1/2 : ℝ) * ∑ i, ∑ j, (p i*q j-p j*q i)^2*(d i*d j) := by
  let A (i j : I) := (p i^2*d i)*(q j^2*d j)
  let C (i j : I) := (p i*q i*d i)*(p j*q j*d j)
  have h (i j : I) : (p i*q j-p j*q i)^2*(d i*d j) = A i j + A j i - 2*C i j := by
    unfold A C
    ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA : (∑ i, ∑ j, A i j) = (∑ i, p i^2*d i)*(∑ i, q i^2*d i) := by
    unfold A
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hC : (∑ i, ∑ j, C i j) = (∑ i, p i*q i*d i)^2 := by
    unfold C
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  rw [Finset.sum_comm (f := fun i j => A j i), hA, hC]
  ring

/-- Entrywise spectral expansion of the resolvent of a positive semidefinite matrix. -/
theorem stieltjes_resolvent_entry {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosSemidef) {x : ℝ} (hx : 0 ≤ x) (i j : I) :
    ((1 : Matrix I I ℝ) + x • A)⁻¹ i j = ∑ k,
      ((hA.isHermitian.eigenvectorUnitary : Matrix I I ℝ) i k *
        (hA.isHermitian.eigenvectorUnitary : Matrix I I ℝ) j k) /
        (1+x*hA.isHermitian.eigenvalues k) := by
  let U := hA.isHermitian.eigenvectorUnitary
  let M : Matrix I I ℝ := U
  let d := hA.isHermitian.eigenvalues
  let D := diagonal (fun k => 1+x*d k)
  let E := diagonal (fun k => (1+x*d k)⁻¹)
  let f := Unitary.conjStarAlgAut ℝ _ U
  have hp (k : I) : 0 < 1+x*d k := by
    have : 0 ≤ d k := hA.eigenvalues_nonneg k
    positivity
  have hA' : A = f (diagonal d) := by
    simpa only [f,U,d,RCLike.ofReal_real_eq_id,Function.id_comp] using hA.isHermitian.spectral_theorem
  have hD : (1 : Matrix I I ℝ) + x • diagonal d = D := by
    ext u v
    by_cases h : u = v
    · subst v; simp [D,smul_eq_mul]
    · simp [D,h,Matrix.one_apply_ne,diagonal_apply_ne]
  have hf : (1 : Matrix I I ℝ) + x • A = f D := by
    rw [← hD,map_add,map_one,map_smul,← hA']
  have hmul : D * E = 1 := by
    dsimp only [D,E]
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext k
    exact mul_inv_cancel₀ (hp k).ne'
  have hi : ((1 : Matrix I I ℝ) + x • A)⁻¹ = f E := by
    apply Matrix.inv_eq_right_inv
    rw [hf,← map_mul,hmul,map_one]
  rw [hi]
  change (M * E * star M) i j = ∑ k, (M i k * M j k)/(1+x*d k)
  rw [Matrix.mul_apply]
  dsimp only [E]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
  exact Finset.sum_congr rfl (fun k _ => by rw [div_eq_mul_inv]; ring)

/-- The determinant of the two-coordinate resolvent block is a positive
linear combination of products of two first-order resolvent factors. -/
theorem stieltjes_resolvent_two_coordinates {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosSemidef) (i j : I) :
    ∃ w : I → I → ℝ, (∀ k l, 0 ≤ w k l) ∧ ∀ x : ℝ, 0 ≤ x →
      let R := ((1 : Matrix I I ℝ) + x • A)⁻¹
      R i i * R j j - R i j * R j i = ∑ k, ∑ l,
        w k l / ((1+x*hA.isHermitian.eigenvalues k)*(1+x*hA.isHermitian.eigenvalues l)) := by
  let U : Matrix I I ℝ := hA.isHermitian.eigenvectorUnitary
  let p := U i
  let q := U j
  let w (k l : I) := (1/2 : ℝ)*(p k*q l-p l*q k)^2
  refine ⟨w,fun k l => mul_nonneg (by norm_num) (sq_nonneg _), ?_⟩
  intro x hx
  let d (k : I) := (1+x*hA.isHermitian.eigenvalues k)⁻¹
  let R := ((1 : Matrix I I ℝ) + x • A)⁻¹
  have hentry (a b : I) : R a b = ∑ k, (U a k * U b k)*d k := by
    simpa only [R,U,d,div_eq_mul_inv] using stieltjes_resolvent_entry A hA hx a b
  change R i i * R j j - R i j * R j i = _
  rw [hentry i i,hentry j j,hentry i j,hentry j i]
  have hswap : (∑ k, (U j k * U i k)*d k) = ∑ k, (U i k * U j k)*d k :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hswap, ← pow_two]
  simp only [← pow_two]
  rw [show (∑ k, U i k ^ 2 * d k)*(∑ k, U j k ^ 2 * d k) -
      (∑ k, U i k * U j k*d k)^2 =
      (1/2 : ℝ)*∑ k, ∑ l, (p k*q l-p l*q k)^2*(d k*d l) from stieltjes_two_minor p q d]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp only [w,d,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

/-- A two-vertex principal deletion ratio is a nonnegative sum of products
of two resolvent factors, including possible zero eigenvalues. -/
theorem stieltjes_delete_two_coordinates {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosSemidef) (i j : I) (hij : i ≠ j) :
    ∃ w : I → I → ℝ, (∀ k l, 0 ≤ w k l) ∧ ∀ x : ℝ, 0 ≤ x →
      let S := ({i,j} : Finset I)
      let M : Matrix I I ℝ := 1+x • A
      (M.submatrix (fun k : (Sᶜ : Finset I) => k.val)
        (fun k : (Sᶜ : Finset I) => k.val)).det / M.det = ∑ k, ∑ l,
        w k l / ((1+x*hA.isHermitian.eigenvalues k)*(1+x*hA.isHermitian.eigenvalues l)) := by
  classical
  obtain ⟨w, hw, hspec⟩ := stieltjes_resolvent_two_coordinates A hA i j
  refine ⟨w,hw,?_⟩
  intro x hx
  let S := ({i,j} : Finset I)
  let M : Matrix I I ℝ := 1+x • A
  have hM : M.PosDef := PosDef.one.add_posSemidef (hA.smul hx)
  have hdet := det_complementary_principal_minors M (isUnit_iff_ne_zero.mpr hM.det_pos.ne') (Sᶜ)
  rw [compl_compl] at hdet
  change (M.submatrix (fun k : (Sᶜ : Finset I) => k.val)
    (fun k : (Sᶜ : Finset I) => k.val)).det / M.det = _
  rw [hdet, mul_comm, mul_div_cancel_right₀ _ hM.det_pos.ne']
  let f (k : Fin 2) : S := if k = 0 then ⟨i, by simp [S]⟩ else ⟨j, by simp [S]⟩
  have f0 : (f 0).val = i := by simp [f]
  have f1 : (f 1).val = j := by simp [f]
  have hinj : Function.Injective f := by
    intro k l h
    have he := congrArg (fun z : S => z.val) h
    fin_cases k <;> fin_cases l <;> simp_all
  have hsurj : Function.Surjective f := by
    intro k
    have hk' : k.val ∈ ({i,j} : Finset I) := k.property
    have hk : k.val = i ∨ k.val = j := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hk'
    rcases hk with hk | hk
    · exact ⟨0, Subtype.ext (f0.trans hk.symm)⟩
    · exact ⟨1, Subtype.ext (f1.trans hk.symm)⟩
  let e : Fin 2 ≃ S := Equiv.ofBijective f ⟨hinj,hsurj⟩
  let R := M⁻¹
  let C : Matrix S S ℝ := R.submatrix Subtype.val Subtype.val
  change C.det = _
  rw [← Matrix.det_submatrix_equiv_self e C, Matrix.det_fin_two]
  have he (a b : Fin 2) : (C.submatrix e e) a b = R (f a).val (f b).val := rfl
  rw [he 0 0,he 1 1,he 0 1,he 1 0,f0,f1]
  exact hspec x hx

/-- The one-coordinate deletion ratio is a nonnegative finite sum of
first-order resolvent factors. The weights and support do not depend on `x`. -/
theorem stieltjes_delete_one_coordinate {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosSemidef) (i : I) {x : ℝ} (hx : 0 ≤ x) :
    let S := ({i} : Finset I)
    let M : Matrix I I ℝ := 1+x • A
    (M.submatrix (fun k : (Sᶜ : Finset I) => k.val)
      (fun k : (Sᶜ : Finset I) => k.val)).det / M.det = ∑ k,
      ((hA.isHermitian.eigenvectorUnitary : Matrix I I ℝ) i k)^2 /
        (1+x*hA.isHermitian.eigenvalues k) := by
  classical
  let S := ({i} : Finset I)
  let M : Matrix I I ℝ := 1+x • A
  have hM : M.PosDef := PosDef.one.add_posSemidef (hA.smul hx)
  have hdet := det_complementary_principal_minors M (isUnit_iff_ne_zero.mpr hM.det_pos.ne') Sᶜ
  rw [compl_compl] at hdet
  change (M.submatrix (fun k : (Sᶜ : Finset I) => k.val)
    (fun k : (Sᶜ : Finset I) => k.val)).det / M.det = _
  rw [hdet, mul_comm, mul_div_cancel_right₀ _ hM.det_pos.ne']
  let a : S := ⟨i, Finset.mem_singleton_self _⟩
  have : Unique S := ⟨⟨a⟩, fun b => Subtype.ext (Finset.mem_singleton.mp b.property)⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ a]
  change M⁻¹ i i = _
  simpa only [pow_two] using stieltjes_resolvent_entry A hA hx i i

end PathEnergy
