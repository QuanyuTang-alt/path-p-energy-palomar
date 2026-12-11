module

public import PathEnergy.StopLossRankOne
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Differentiating the stop-loss spectral sum by a quadratic remainder
estimate, without choosing differentiable eigenvectors or eigenvalues. -/

public noncomputable section

open Matrix
open scoped BigOperators

namespace PathEnergy

/-- The supporting line has error bounded by the square of the increment,
including when the increment changes the active side of the kink. -/
theorem stopLoss_scalar_remainder (u v t : ℝ) :
    stopLoss v t - (stopLoss u t + 2 * max (u-t) 0 * (v-u)) ≤ (v-u)^2 := by
  unfold stopLoss
  by_cases hu : 0 ≤ u-t <;> by_cases hv : 0 ≤ v-t
  · rw [max_eq_left hu, max_eq_left hv]; ring_nf; exact le_rfl
  · rw [max_eq_left hu, max_eq_right (le_of_not_ge hv)]
    nlinarith only [sq_nonneg (v-t)]
  · rw [max_eq_right (le_of_not_ge hu), max_eq_left hv]
    have hh : v-t ≤ v-u := by linarith only [hu]
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero, sub_zero] using
      pow_le_pow_left₀ hv hh 2
  · rw [max_eq_right (le_of_not_ge hu), max_eq_right (le_of_not_ge hv)]
    simpa using sq_nonneg (v-u)

/-- For two real symmetric matrices, the spectral stop-loss difference has
an exact first-order expansion with a remainder between zero and the trace
of the square of the matrix increment. The diagonal of the increment is
read in the first matrix's eigenbasis. -/
theorem stopLoss_spectral_remainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    let F := Unitary.conjStarAlgAut ℝ _ (star hA.eigenvectorUnitary)
    let E := (∑ j, stopLoss (hB.eigenvalues j) t) - (∑ i, stopLoss (hA.eigenvalues i) t) -
      ∑ i, (2 * max (hA.eigenvalues i-t) 0) * (F (B-A)) i i
    0 ≤ E ∧ E ≤ ((B-A)^2).trace := by
  let F := Unitary.conjStarAlgAut ℝ _ (star hA.eigenvectorUnitary)
  let C := F B
  have hC : C.IsHermitian := by
    change star B = B at hB
    change star (F B) = F B
    rw [← map_star, hB]
  have hchar : C.charpoly = B.charpoly := by
    dsimp [C, F]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp
  have hspec := (hC.eigenvalues_eq_eigenvalues_iff hB).mpr hchar
  let M : Matrix ι ι ℝ := hC.eigenvectorUnitary
  have ht : star M = Mᵀ := by ext i j; exact star_trivial _
  have hL : M*Mᵀ = 1 := by rw [← ht]; exact Unitary.coe_mul_star_self hC.eigenvectorUnitary
  have hR : Mᵀ*M = 1 := by rw [← ht]; exact Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have hrow (i : ι) : (∑ j, M i j ^ 2) = 1 := by
    have h := congrArg (fun X : Matrix ι ι ℝ => X i i) hL
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using h
  have hcol (j : ι) : (∑ i, M i j ^ 2) = 1 := by
    have h := congrArg (fun X : Matrix ι ι ℝ => X j j) hR
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using h
  have hFA : F A = diagonal hA.eigenvalues := by
    simpa only [F, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  have hD (n : ℕ) : C^n = M * diagonal (fun j => hC.eigenvalues j ^ n) * Mᵀ := by
    apply (Unitary.conjStarAlgAut ℝ _ (star hC.eigenvectorUnitary)).injective
    let G := Unitary.conjStarAlgAut ℝ _ (star hC.eigenvectorUnitary)
    change G (C^n) = G (M * diagonal (fun j => hC.eigenvalues j ^ n) * Mᵀ)
    rw [map_pow]
    change G C ^ n = _
    rw [show G C = diagonal hC.eigenvalues by
      simpa only [G, RCLike.ofReal_real_eq_id, Function.id_comp] using
        hC.conjStarAlgAut_star_eigenvectorUnitary, diagonal_pow]
    change diagonal _ = star M * (M * diagonal _ * Mᵀ) * M
    rw [ht, ← mul_assoc Mᵀ (M * diagonal _) Mᵀ, ← mul_assoc Mᵀ M,
      hR, one_mul, mul_assoc, hR, mul_one]
    rfl
  have hdiag (n : ℕ) (i : ι) : (C^n) i i = ∑ j, M i j ^ 2 * hC.eigenvalues j ^ n := by
    rw [hD, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.mul_diagonal]
    exact Finset.sum_congr rfl fun j _ => by ring
  let v := hA.eigenvalues
  let u := hC.eigenvalues
  have h₁ (i : ι) : (∑ j, M i j^2 * (u j-v i)) = (F (B-A)) i i := by
    simp only [map_sub, hFA, Matrix.sub_apply, diagonal_apply_eq]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]
    simpa [u, v] using congrArg (fun x : ℝ => x - v i) (hdiag 1 i).symm
  have h₂ (i : ι) : (∑ j, M i j^2 * (u j-v i)^2) = ((F (B-A))^2) i i := by
    rw [map_sub, hFA, ← show C = F B from rfl]
    rw [show (C - diagonal hA.eigenvalues)^2 = C^2 - C * diagonal hA.eigenvalues -
      diagonal hA.eigenvalues * C + (diagonal hA.eigenvalues)^2 by noncomm_ring]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      diagonal_pow, diagonal_apply_eq, hdiag 2]
    have hd := hdiag 1 i
    simp only [pow_one] at hd
    rw [hd]
    symm
    calc
      _ = (∑ j, M i j^2 * (u j)^2) - (∑ j, M i j^2 * u j) * v i -
          v i * (∑ j, M i j^2 * u j) + (∑ j, M i j^2) * (v i)^2 := by
        rw [hrow, one_mul]
        rfl
      _ = _ := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
  let D (i j : ι) := stopLoss (u j) t - (stopLoss (v i) t + 2 * max (v i-t) 0 * (u j-v i))
  have hE : (∑ i, ∑ j, M i j^2 * D i j) = (∑ j, stopLoss (hB.eigenvalues j) t) -
      (∑ i, stopLoss (hA.eigenvalues i) t) - ∑ i, (2 * max (v i-t) 0) * (F (B-A)) i i := by
    have e (i : ι) : (∑ j, M i j^2 * D i j) =
        (∑ j, M i j^2 * stopLoss (u j) t) - stopLoss (v i) t -
          (2 * max (v i-t) 0) * (F (B-A)) i i := by
      rw [← h₁, Finset.mul_sum, ← one_mul (stopLoss (v i) t), ← hrow i, Finset.sum_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold D
      ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_comm (f := fun i j => M i j^2 * stopLoss (u j) t)]
    simp_rw [← Finset.sum_mul, hcol, one_mul, u, hspec]
    rfl
  dsimp only
  change 0 ≤ _ ∧ _ ≤ _
  rw [← hE]
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (stopLoss_support (v i) (u j) t)), ?_⟩
  calc
    _ ≤ ∑ i, ∑ j, M i j^2 * (u j-v i)^2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (stopLoss_scalar_remainder (v i) (u j) t) (sq_nonneg _)
    _ = _ := by
      simp only [h₂, ← map_pow]
      change (F ((B-A)^2)).trace = _
      change (star (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (B-A)^2 *
        (hA.eigenvectorUnitary : Matrix ι ι ℝ)).trace = _
      have hU : (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
          star (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
        Unitary.coe_mul_star_self hA.eigenvectorUnitary
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul]

open Filter Set in
open scoped Topology in
/-- Entrywise differentiability suffices to differentiate the stop-loss
sum, even at spectral collisions and at an eigenvalue equal to the threshold. -/
theorem hasDerivAt_spectral_stopLoss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (hA : ∀ z, (A z).IsHermitian)
    (D : Matrix ι ι ℝ) (z t : ℝ)
    (hD : ∀ i j, HasDerivAt (fun y => A y i j) (D i j) z) :
    let F := Unitary.conjStarAlgAut ℝ _ (star (hA z).eigenvectorUnitary)
    HasDerivAt (fun y => ∑ i, stopLoss ((hA y).eigenvalues i) t)
      (∑ i, (2 * max ((hA z).eigenvalues i-t) 0) * (F D) i i) z := by
  let F := Unitary.conjStarAlgAut ℝ _ (star (hA z).eigenvectorUnitary)
  let S (y : ℝ) := ∑ i, stopLoss ((hA y).eigenvalues i) t
  let L (M : Matrix ι ι ℝ) := ∑ i, (2 * max ((hA z).eigenvalues i-t) 0) * (F M) i i
  let E (h : ℝ) : Matrix ι ι ℝ := h⁻¹ • (A (z+h) - A z)
  have hE : Tendsto E (𝓝[≠] (0:ℝ)) (𝓝 D) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact (hD i j).tendsto_slope_zero
  have hL : Continuous L := by
    unfold L F
    simp only [Unitary.conjStarAlgAut_apply]
    fun_prop
  have hQ : Continuous (fun M : Matrix ι ι ℝ => (M^2).trace) := by
    simp only [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply]
    fun_prop
  have hh : Tendsto (fun h : ℝ => |h| * ((E h)^2).trace) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ => |h|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      simpa only [abs_zero] using
        (continuous_abs.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul, Function.comp_apply] using h0.mul (hQ.continuousAt.tendsto.comp hE)
  have hbound : ∀ᶠ h in 𝓝[≠] (0:ℝ),
      |h⁻¹ * (S (z+h) - S z) - L (E h)| ≤ |h| * ((E h)^2).trace := by
    filter_upwards [self_mem_nhdsWithin] with h (hn : h ≠ 0)
    have H := stopLoss_spectral_remainder (A z) (A (z+h)) (hA z) (hA (z+h)) t
    change 0 ≤ S (z+h)-S z-L (A (z+h)-A z) ∧
      S (z+h)-S z-L (A (z+h)-A z) ≤ ((A (z+h)-A z)^2).trace at H
    have hM : A (z+h)-A z = h • E h := by
      simp [E, smul_smul, mul_inv_cancel₀ hn]
    have hl : L (h • E h) = h * L (E h) := by
      simp only [L, map_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hM, hl, smul_pow, Matrix.trace_smul, smul_eq_mul] at H
    have heq : h⁻¹ * (S (z+h)-S z) - L (E h) = h⁻¹ * (S (z+h)-S z-h*L (E h)) := by
      field_simp [hn]
    rw [heq, abs_mul, abs_of_nonneg H.1, abs_inv]
    calc
      _ ≤ |h|⁻¹ * (h^2 * ((E h)^2).trace) := mul_le_mul_of_nonneg_left H.2 (by positivity)
      _ = _ := by rw [← sq_abs h, pow_two, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ (abs_ne_zero.mpr hn), one_mul]
  have hsmall : Tendsto (fun h : ℝ => h⁻¹ * (S (z+h) - S z) - L (E h))
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound hh
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hlim := hsmall.add (hL.continuousAt.tendsto.comp hE)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add, smul_eq_mul] using hlim

open Equiv in
/-- Jacobi's formula at a diagonal matrix, in a form which also covers
singular matrices. A nonidentity permutation has at least two zero factors
at the base point, so its first derivative vanishes. -/
theorem hasDerivAt_det_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (D : Matrix ι ι ℝ) (d : ι → ℝ) (z : ℝ)
    (hA : A z = diagonal d)
    (hD : ∀ i j, HasDerivAt (fun y => A y i j) (D i j) z) :
    HasDerivAt (fun y => (A y).det)
      (∑ i, (∏ j ∈ Finset.univ.erase i, d j) * D i i) z := by
  classical
  let q (σ : Perm ι) := ∑ i, (∏ j ∈ Finset.univ.erase i, A z (σ j) j) * D (σ i) i
  have hp (σ : Perm ι) : HasDerivAt (fun y => ∏ i, A y (σ i) i) (q σ) z := by
    simpa only [q, smul_eq_mul] using HasDerivAt.fun_finsetProd
      (u := Finset.univ) (fun i _ => hD (σ i) i)
  have hz (σ : Perm ι) (hσ : σ ≠ 1) : q σ = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hj : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! h
      apply hσ
      ext j
      change σ j = j
      by_cases he : j = i
      · subst j
        by_contra hn
        exact hn (σ.injective (h (σ i) hn))
      · exact h j he
    obtain ⟨j, hji, hsj⟩ := hj
    have hm : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
    exact mul_eq_zero_of_left (Finset.prod_eq_zero hm (by rw [hA, diagonal_apply_ne _ hsj])) _
  simp_rw [Matrix.det_apply']
  have H := HasDerivAt.fun_sum (u := Finset.univ)
    (fun (σ : Perm ι) _ => (hp σ).const_mul (↑(↑(Perm.sign σ) : ℤ) : ℝ))
  convert H using 1
  rw [Finset.sum_eq_single (1 : Perm ι)]
  · simp [q, hA]
  · intro σ _ hσ
    rw [hz σ hσ, mul_zero]
  · simp

/-- The determinant derivative in an eigenbasis, normalized by the determinant
when `A z` is positive semidefinite and the shift is positive. -/
theorem hasDerivAt_shifted_spectral_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (D : Matrix ι ι ℝ) (z x : ℝ) (hx : 0 ≤ x)
    (hA : (A z).PosSemidef) (hD : ∀ i j, HasDerivAt (fun y => A y i j) (D i j) z) :
    let F := Unitary.conjStarAlgAut ℝ _ (star hA.isHermitian.eigenvectorUnitary)
    HasDerivAt (fun y => (1 + x • A y).det)
      ((1 + x • A z).det * x *
        ∑ i, (F D) i i / (1 + x * hA.isHermitian.eigenvalues i)) z := by
  let F := Unitary.conjStarAlgAut ℝ _ (star hA.isHermitian.eigenvectorUnitary)
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let d (i : ι) := 1 + x * hA.isHermitian.eigenvalues i
  let M (y : ℝ) := F (1 + x • A y)
  have hpos (i : ι) : 0 < d i := by
    dsimp [d]
    have := hA.eigenvalues_nonneg i
    positivity
  have he (y : ℝ) : (M y).det = (1 + x • A y).det := by
    change (star U * (1 + x • A y) * U).det = _
    have hu : U * star U = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    rw [← det_mul_comm U _, ← mul_assoc, hu, one_mul]
  have hm : M z = diagonal d := by
    unfold M
    rw [map_add, map_one, map_smul]
    rw [show F (A z) = diagonal hA.isHermitian.eigenvalues by
      simpa only [F, RCLike.ofReal_real_eq_id, Function.id_comp] using
        hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary]
    ext i j
    by_cases hij : i = j
    · subst j; simp [d, smul_eq_mul]
    · simp [hij, Matrix.one_apply_ne]
  have hM (i j : ι) : HasDerivAt (fun y => M y i j) ((x • F D) i j) z := by
    change HasDerivAt (fun y => F (1 + x • A y) i j) _ z
    simp only [map_add, map_one, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    apply HasDerivAt.const_add
    apply HasDerivAt.const_mul
    change HasDerivAt (fun y => (star U * A y * U) i j) ((star U * D * U) i j) z
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ =>
      (HasDerivAt.fun_sum fun l _ => (hD l k).const_mul (star U i l)).mul_const (U k j)
  have H := hasDerivAt_det_of_diagonal M (x • F D) d z hm hM
  simp only [he] at H
  convert H using 1
  rw [← he z, hm, det_diagonal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
  simp only [Matrix.smul_apply, smul_eq_mul]
  change d i * (∏ j ∈ Finset.univ.erase i, d j) * x * ((F D) i i / d i) = _
  field_simp [(hpos i).ne']

end PathEnergy
