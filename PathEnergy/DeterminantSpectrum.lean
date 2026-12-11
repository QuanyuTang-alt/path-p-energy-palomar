module

public import PathEnergy.TreeInterpolation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! A shifted determinant determines every spectral sum insensitive to zero padding. -/

public noncomputable section

open Matrix Polynomial
open scoped BigOperators Polynomial

namespace PathEnergy

private theorem roots_one_add_C_mul_X_sum (v : ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ((1 + C v * X : ℝ[X]).roots.map (fun r => f (-r⁻¹))).sum = f v := by
  by_cases hv : v = 0
  · simp [hv, hf]
  · have he : (1 + C v * X : ℝ[X]) = C v * (X - C (-v⁻¹)) := by
      rw [mul_sub, ← C_mul, mul_neg, mul_inv_cancel₀ hv, C_neg, C_1, sub_neg_eq_add, add_comm]
    rw [he, roots_C_mul _ hv, roots_X_sub_C]
    simp

private theorem roots_product_sum {κ : Type*} (s : Finset κ) (u : κ → ℝ)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    (((∏ i ∈ s, (1 + C (u i) * X : ℝ[X])).roots).map (fun r => f (-r⁻¹))).sum =
      ∑ i ∈ s, f (u i) := by
  classical
  have hp (x : ℝ) : (1 + C x * X : ℝ[X]) ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval 0) h
    simp at he
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      roots_mul (mul_ne_zero (hp (u i)) (Finset.prod_ne_zero_iff.mpr fun j _ => hp (u j))),
      Multiset.map_add, Multiset.sum_add, ih, roots_one_add_C_mul_X_sum _ _ hf]

/-- Two products with identical values on the positive half-line have the
same nonzero nodes, counted with multiplicity. The test function ignores zero. -/
theorem sum_eq_of_shifted_product_eq {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ) (b : J → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0)
    (H : ∀ x : ℝ, 0 < x → (∏ i, (1+x*a i)) = ∏ j, (1+x*b j)) :
    (∑ i, f (a i)) = ∑ j, f (b j) := by
  classical
  let p (u : ℝ) : ℝ[X] := 1 + C u * X
  have hp (u : ℝ) : p u ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval 0) h
    simp [p] at he
  have he : (∏ i, p (a i)) = ∏ j, p (b j) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0:ℝ)).mono ?_
    intro x hx
    change (∏ i, p (a i)).eval x = (∏ j, p (b j)).eval x
    simpa only [p,eval_prod,eval_add,eval_one,eval_mul,eval_C,eval_X,mul_comm] using H x hx
  have h := congrArg (fun P : ℝ[X] => (P.roots.map (fun r => f (-r⁻¹))).sum) he
  exact (roots_product_sum Finset.univ a f hf).symm.trans
    (h.trans (roots_product_sum Finset.univ b f hf))

/-- Equality of shifted determinants identifies the spectral sums of two
symmetric matrices, even on different finite index sets. -/
theorem spectral_sum_eq_of_shifted_det_eq {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I I ℝ) (B : Matrix J J ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) (hf : f 0 = 0)
    (H : ∀ x : ℝ, 0 < x → (1+x • A).det = (1+x • B).det) :
    (∑ i, f (hA.eigenvalues i)) = ∑ j, f (hB.eigenvalues j) := by
  apply sum_eq_of_shifted_product_eq _ _ f hf
  intro x hx
  rw [← det_one_add_smul_eq_eigenvalue_prod A hA x, ← det_one_add_smul_eq_eigenvalue_prod B hB x]
  exact H x hx

/-- Adding the same spectral factor to both shifted determinants preserves
an inequality of either spectral sum, provided its test vanishes at zero. -/
theorem spectral_sum_le_of_padded_shifted_det {I J L M N : Type*}
    [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype N]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq M] [DecidableEq N]
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) (C : Matrix L L ℝ)
    (U : Matrix M M ℝ) (V : Matrix N N ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (hU : U.IsHermitian) (hV : V.IsHermitian) (f : ℝ → ℝ) (hf : f 0 = 0)
    (hUA : ∀ x : ℝ, 0 < x → (1+x • U).det = (1+x • A).det * (1+x • C).det)
    (hVB : ∀ x : ℝ, 0 < x → (1+x • V).det = (1+x • B).det * (1+x • C).det)
    (h : (∑ i, f (hU.eigenvalues i)) ≤ ∑ i, f (hV.eigenvalues i)) :
    (∑ i, f (hA.eigenvalues i)) ≤ ∑ i, f (hB.eigenvalues i) := by
  have eA := sum_eq_of_shifted_product_eq hU.eigenvalues (Sum.elim hA.eigenvalues hC.eigenvalues) f hf
    (fun x hx => by
      rw [← det_one_add_smul_eq_eigenvalue_prod U hU x, Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← det_one_add_smul_eq_eigenvalue_prod A hA x, ← det_one_add_smul_eq_eigenvalue_prod C hC x]
      exact hUA x hx)
  have eB := sum_eq_of_shifted_product_eq hV.eigenvalues (Sum.elim hB.eigenvalues hC.eigenvalues) f hf
    (fun x hx => by
      rw [← det_one_add_smul_eq_eigenvalue_prod V hV x, Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← det_one_add_smul_eq_eigenvalue_prod B hB x, ← det_one_add_smul_eq_eigenvalue_prod C hC x]
      exact hVB x hx)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at eA eB
  rw [eA, eB] at h
  exact le_of_add_le_add_right h

/-- Compare two actual symmetric spectra using the endpoint feedback comparison.
The node sets for the two attachments can differ; common padding is removed
with multiplicities, not by matching the indices of eigenvalues. -/
theorem spectral_stopLoss_of_feedback_endpoints {I J₀ J₁ L U V : Type*}
    [Fintype I] [Fintype J₀] [Fintype J₁] [Fintype L] [Fintype U] [Fintype V]
    [DecidableEq I] [DecidableEq J₀] [DecidableEq J₁] [DecidableEq U] [DecidableEq V]
    (a b : I → ℝ) (q₀ e₀ : J₀ → ℝ) (q₁ e₁ : J₁ → ℝ) (r : L → ℝ) (w : L → L → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hq₀ : ∀ j, 0 ≤ q₀ j) (hq₁ : ∀ j, 0 ≤ q₁ j)
    (hr : ∀ l, 0 ≤ r l) (hw : ∀ l k, 0 ≤ w l k)
    (A₀ : Matrix U U ℝ) (A₁ : Matrix V V ℝ) (h₀ : A₀.IsHermitian) (h₁ : A₁.IsHermitian)
    (Hprod : ∀ x > (0:ℝ), (∏ j, (1+x*q₀ j)) = ∏ j, (1+x*q₁ j))
    (Hdiff : ∀ x > (0:ℝ), (∑ j, (e₁ j)^2/(1+x*q₁ j)) - (∑ j, (e₀ j)^2/(1+x*q₀ j)) =
      x * ∑ l, ∑ k, w l k / ((1+x*r l)*(1+x*r k)))
    (H₀ : ∀ x > (0:ℝ), (1+x • A₀).det = (∏ i, (1+x*a i)) * (∏ j, (1+x*q₀ j)) *
      (1+x*(∑ i, (b i)^2/(1+x*a i))*(∑ j, (e₀ j)^2/(1+x*q₀ j))))
    (H₁ : ∀ x > (0:ℝ), (1+x • A₁).det = (∏ i, (1+x*a i)) * (∏ j, (1+x*q₁ j)) *
      (1+x*(∑ i, (b i)^2/(1+x*a i))*(∑ j, (e₁ j)^2/(1+x*q₁ j))))
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ i, stopLoss (h₁.eigenvalues i) t) ≤ ∑ i, stopLoss (h₀.eigenvalues i) t := by
  classical
  let J := J₀ ⊕ J₁
  let q : J → ℝ := Sum.elim q₀ q₁
  let E₀ : J → ℝ := Sum.elim e₀ (fun _ => 0)
  let E₁ : J → ℝ := Sum.elim (fun _ => 0) e₁
  have hq (j : J) : 0 ≤ q j := by cases j; exact hq₀ _; exact hq₁ _
  have e0 (x : ℝ) : (∑ j, (E₀ j)^2/(1+x*q j)) = ∑ j, (e₀ j)^2/(1+x*q₀ j) := by
    simp [E₀, q, J, Fintype.sum_sum_type]
  have e1 (x : ℝ) : (∑ j, (E₁ j)^2/(1+x*q j)) = ∑ j, (e₁ j)^2/(1+x*q₁ j) := by
    simp [E₁, q, J, Fintype.sum_sum_type]
  have he (x : ℝ) (hx : 0 < x) : (∑ j, (E₁ j)^2/(1+x*q j)) - (∑ j, (E₀ j)^2/(1+x*q j)) =
      x * ∑ l, ∑ k, w l k / ((1+x*r l)*(1+x*r k)) := by rw [e0, e1, Hdiff x hx]
  let E (z : ℝ) (j : J ⊕ J) := Sum.elim (fun j => Real.sqrt (1-z)*E₀ j)
    (fun j => Real.sqrt z*E₁ j) j
  let Z (z : ℝ) := feedbackMatrix a b (Sum.elim q q) (E z)
  have hq' (j : J ⊕ J) : 0 ≤ Sum.elim q q j := by cases j <;> exact hq _
  let hZ (z : ℝ) := (feedbackMatrix_det a b (Sum.elim q q) (E z) ha hq').1.isHermitian
  have hstop := feedback_stopLoss_endpoints a b q E₀ E₁ r w ha hq hr hw he t
  change (∑ i, stopLoss ((hZ 1).eigenvalues i) t) ≤ ∑ i, stopLoss ((hZ 0).eigenvalues i) t at hstop
  let p : J₀ ⊕ (J₀ ⊕ J₀) → ℝ := Sum.elim q₀ (Sum.elim q₀ q₀)
  let P := diagonal p
  have hP : P.PosSemidef := posSemidef_diagonal_iff.mpr (by
    intro j
    rcases j with j | (j | j) <;> exact hq₀ j)
  have hbase (x : ℝ) : (1+x • P).det = ((∏ j, (1+x*q₀ j)) : ℝ)^3 := by
    have h : 1 + x • P = diagonal (fun j => 1+x*p j) := by
      ext j k
      by_cases h : j = k
      · subst k; simp [P, smul_eq_mul]
      · simp [P, h, Matrix.one_apply_ne]
    rw [h, det_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [p, Sum.elim_inl, Sum.elim_inr]
    ring
  have hp (x : ℝ) (hx : 0 < x) : (∏ j : J ⊕ J, (1+x*Sum.elim q q j)) =
      ((∏ j, (1+x*q₀ j)) : ℝ)^4 := by
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, J, q]
    rw [← Hprod x hx]
    ring
  have hz0 (x : ℝ) (hx : 0 < x) : (1+x • Z 0).det = (1+x • A₀).det * (1+x • P).det := by
    rw [(feedbackMatrix_det a b (Sum.elim q q) (E 0) ha hq').2 x hx.le, hp x hx, H₀ x hx, hbase]
    have eq : (∑ j, (E 0 j)^2/(1+x*Sum.elim q q j)) = ∑ j, (e₀ j)^2/(1+x*q₀ j) := by
      simpa [E, Fintype.sum_sum_type] using e0 x
    rw [eq]
    ring
  have hz1 (x : ℝ) (hx : 0 < x) : (1+x • Z 1).det = (1+x • A₁).det * (1+x • P).det := by
    rw [(feedbackMatrix_det a b (Sum.elim q q) (E 1) ha hq').2 x hx.le, hp x hx, H₁ x hx, hbase]
    have eq : (∑ j, (E 1 j)^2/(1+x*Sum.elim q q j)) = ∑ j, (e₁ j)^2/(1+x*q₁ j) := by
      simpa [E, Fintype.sum_sum_type] using e1 x
    rw [eq, ← Hprod x hx]
    ring
  exact spectral_sum_le_of_padded_shifted_det A₁ A₀ P (Z 1) (Z 0) h₁ h₀ hP.isHermitian
    (hZ 1) (hZ 0) (fun u => stopLoss u t)
    (by simp [stopLoss, max_eq_right (neg_nonpos.mpr ht)]) hz1 hz0 hstop

end PathEnergy
