module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-! The diagonal Jensen step for trace convexity in the bipartite reduction. -/

public noncomputable section

open Matrix Set
open scoped BigOperators

namespace PathEnergy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal of a real symmetric matrix is weakly majorized in the
convex-function sense by its eigenvalues. -/
theorem sum_convex_diag_le_eigenvalues (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f) :
    (∑ i, f (A i i)) ≤ (∑ i, f (hA.eigenvalues i)) ∧
      ((∑ i, f (A i i)) = (∑ i, f (hA.eigenvalues i)) → A = diagonal (fun i => A i i)) := by
  let U := hA.eigenvectorUnitary
  let M : Matrix ι ι ℝ := U
  have ht : star M = Mᵀ := by
    ext i j
    change star (M j i) = M j i
    exact star_trivial _
  have hl : M * Mᵀ = 1 := by
    rw [← ht]
    exact Unitary.coe_mul_star_self U
  have hr : Mᵀ * M = 1 := by
    rw [← ht]
    exact Unitary.coe_star_mul_self U
  have hn (i : ι) : (∑ j, M i j ^ 2) = 1 := by
    have h := congrArg (fun B : Matrix ι ι ℝ => B i i) hl
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using h
  have hn' (j : ι) : (∑ i, M i j ^ 2) = 1 := by
    have h := congrArg (fun B : Matrix ι ι ℝ => B j j) hr
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using h
  have hs : A = M * diagonal hA.eigenvalues * Mᵀ := by
    rw [← ht]
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA.spectral_theorem
  have hd (i : ι) : A i i = ∑ j, M i j ^ 2 * hA.eigenvalues j := by
    calc
      A i i = (M * diagonal hA.eigenvalues * Mᵀ) i i :=
        congrArg (fun B : Matrix ι ι ℝ => B i i) hs
      _ = _ := by
        rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply, Matrix.mul_diagonal]
        apply Finset.sum_congr rfl
        intro j _
        ring
  let q (i : ι) := ∑ j, M i j ^ 2 * f (hA.eigenvalues j)
  have hq (i : ι) : f (A i i) ≤ q i := by
    rw [hd]
    exact hf.convexOn.map_sum_le (fun j _ => sq_nonneg (M i j)) (hn i) (fun _ _ => mem_univ _)
  have H : (∑ i, q i) = ∑ i, f (hA.eigenvalues i) := by
    unfold q
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hn', one_mul]
  refine ⟨H ▸ Finset.sum_le_sum (fun i _ => hq i), ?_⟩
  intro he
  have he' (i : ι) : f (A i i) = q i := by
    apply le_antisymm (hq i)
    by_contra! hh
    have hh' := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hq j)
      ⟨i, Finset.mem_univ _, hh⟩
    rw [H, he] at hh'
    exact (lt_irrefl _ hh')
  have hweight (i j : ι) (hm : M i j ≠ 0) : hA.eigenvalues j = A i i := by
    have hj := (hf.map_sum_eq_iff_of_nonneg (p := hA.eigenvalues)
      (fun k _ => sq_nonneg (M i k)) (hn i) (fun _ _ => mem_univ _)).mp (by
        simpa only [smul_eq_mul, q, ← hd] using he' i)
    rw [hd]
    have heq : (∑ k, M i k ^ 2 * hA.eigenvalues k) = ∑ k, M i k ^ 2 * hA.eigenvalues j := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hk0 : M i k = 0
      · simp [hk0]
      · rw [hj hk (pow_ne_zero _ hk0) (Finset.mem_univ j) (pow_ne_zero _ hm)]
    rw [heq, ← Finset.sum_mul, hn, one_mul]
  have hdm : M * diagonal hA.eigenvalues = diagonal (fun i => A i i) * M := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hm : M i j = 0
    · simp [hm]
    · rw [hweight i j hm, mul_comm]
  calc
    A = (M * diagonal hA.eigenvalues) * Mᵀ := hs
    _ = diagonal (fun i => A i i) := by rw [hdm, Matrix.mul_assoc, hl, Matrix.mul_one]

private theorem same_spectral_sum {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) (f : ℝ → ℝ) :
    (∑ i, f (hA.eigenvalues i)) = ∑ i, f (hB.eigenvalues i) := by
  rw [(hA.eigenvalues_eq_eigenvalues_iff hB).2 h]

/-- Strict midpoint convexity of the Hermitian trace functional for a strictly
convex real scalar function. -/
theorem spectral_sum_midpoint (A B C : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hC : C.IsHermitian) (hmid : C = (1/2 : ℝ) • (A+B))
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f) :
    (∑ i, f (hC.eigenvalues i)) ≤ ((∑ i, f (hA.eigenvalues i)) + ∑ i, f (hB.eigenvalues i))/2 ∧
    ((∑ i, f (hC.eigenvalues i)) = ((∑ i, f (hA.eigenvalues i)) + ∑ i, f (hB.eigenvalues i))/2 → A = B) := by
  let U := hC.eigenvectorUnitary
  let g := Unitary.conjStarAlgAut ℝ _ (star U)
  have hpoly (X : Matrix ι ι ℝ) : (g X).charpoly = X.charpoly := by
    dsimp [g]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp [U]
  have hherm (X : Matrix ι ι ℝ) (hX : X.IsHermitian) : (g X).IsHermitian := by
    change star X = X at hX
    change star (g X) = g X
    rw [← map_star, hX]
  have hdiag : g C = diagonal hC.eigenvalues := by
    simpa only [g, U, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hC.conjStarAlgAut_star_eigenvectorUnitary
  have hgm : g C = (1/2 : ℝ) • (g A + g B) := by rw [hmid, map_smul, map_add]
  let l (i : ι) := f (hC.eigenvalues i)
  let r (i : ι) := (f (g A i i) + f (g B i i))/2
  have hcoord (i : ι) : hC.eigenvalues i = (g A i i + g B i i)/2 := by
    have hh := congrArg (fun M : Matrix ι ι ℝ => M i i) (hdiag.symm.trans hgm)
    rw [Matrix.diagonal_apply_eq] at hh
    change hC.eigenvalues i = (1/2 : ℝ) * (g A i i + g B i i) at hh
    linarith
  have hstrict (i : ι) (hi : g A i i ≠ g B i i) : l i < r i := by
    have hh := hf.2 (mem_univ (g A i i)) (mem_univ (g B i i)) hi
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    simp only [smul_eq_mul] at hh
    unfold l r
    convert hh using 1
    · congr 1
      rw [hcoord]
      ring
    · ring
  have hle (i : ι) : l i ≤ r i := by
    by_cases hh : g A i i = g B i i
    · unfold l r
      rw [hcoord, hh, show (g B i i + g B i i)/2 = g B i i by ring]
      linarith
    · exact (hstrict i hh).le
  have jA := sum_convex_diag_le_eigenvalues (g A) (hherm A hA) hf
  have jB := sum_convex_diag_le_eigenvalues (g B) (hherm B hB) hf
  have eA := same_spectral_sum (hherm A hA) hA (hpoly A) f
  have eB := same_spectral_sum (hherm B hB) hB (hpoly B) f
  have hR : (∑ i, r i) = ((∑ i, f (g A i i)) + ∑ i, f (g B i i))/2 := by
    unfold r
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hRest : (∑ i, r i) ≤ ((∑ i, f (hA.eigenvalues i)) + ∑ i, f (hB.eigenvalues i))/2 := by
    rw [hR]
    linarith [jA.1, jB.1]
  have hLR : (∑ i, l i) ≤ ∑ i, r i := Finset.sum_le_sum fun i _ => hle i
  refine ⟨hLR.trans hRest, ?_⟩
  intro he
  have hABdiag (i : ι) : g A i i = g B i i := by
    by_contra hi
    have hh := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hle j)
      ⟨i, Finset.mem_univ _, hstrict i hi⟩
    have hcontra := hh.trans_le hRest
    exact hcontra.ne he
  have hmidEq : (∑ i, r i) = ((∑ i, f (hA.eigenvalues i)) + ∑ i, f (hB.eigenvalues i))/2 :=
    le_antisymm hRest (he ▸ hLR)
  rw [hR] at hmidEq
  have eqA : (∑ i, f (g A i i)) = ∑ i, f ((hherm A hA).eigenvalues i) := by
    linarith [jA.1, jB.1]
  have eqB : (∑ i, f (g B i i)) = ∑ i, f ((hherm B hB).eigenvalues i) := by
    linarith [jA.1, jB.1]
  apply g.injective
  exact (jA.2 eqA).trans ((congrArg diagonal (funext hABdiag)).trans (jB.2 eqB).symm)

end PathEnergy
