module

public import PathEnergy.Definitions
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! The adjacency spectrum of the cycle, with multiplicities, via the discrete
characters of the cyclic group. -/

public noncomputable section

open Matrix SimpleGraph Polynomial
open scoped BigOperators Real

namespace PathEnergy

private theorem cycle_char_frequency {n : ℕ} [NeZero n] (k : ZMod n) :
    ZMod.stdAddChar k + ZMod.stdAddChar (-k) =
      ((2 * Real.cos (2 * π * k.val / n) : ℝ) : ℂ) := by
  let x : ℝ := 2 * π * k.val / n
  have h (a : ℤ) := ZMod.stdAddChar_coe (N := n) a
  have hk : ((k.val : ℤ) : ZMod n) = k := by simp
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h₁ : ZMod.stdAddChar k = Complex.exp ((x : ℂ) * Complex.I) := by
    rw [← hk, h]
    congr 1
    dsimp only [x]
    push_cast
    ring
  have h₂ : ZMod.stdAddChar (-k) = Complex.exp ((-x : ℝ) * (Complex.I : ℂ)) := by
    rw [← hk, ← Int.cast_neg, h]
    congr 1
    dsimp only [x]
    push_cast
    ring
  rw [h₁, h₂]
  change _ = ((2 * Real.cos x : ℝ) : ℂ)
  apply Complex.ext
  · rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg, Complex.ofReal_re, two_mul]
  · rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg, Complex.ofReal_im, add_neg_cancel]

private theorem cycle_fourier_charpoly (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n |>.adjMatrix ℂ).charpoly =
      ∏ k : Fin n, (X - C (((2 * Real.cos (2 * π * k.val / n) : ℝ) : ℂ))) := by
  classical
  let : NeZero n := ⟨by omega⟩
  let e := ZMod.finEquiv n
  let χ := ZMod.stdAddChar (N := n)
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => χ (e i * e j)
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (n : ℂ)⁻¹ * χ (-(e i * e j))
  let d : Fin n → ℂ := fun k => χ (e k) + χ (-e k)
  let A := (cycleGraph n).adjMatrix ℂ
  have hV : U * V = 1 := by
    ext i j
    have hterm (k : Fin n) : U i k * V k j = (n : ℂ)⁻¹ * χ ((e i - e j) * e k) := by
      change χ (e i * e k) * ((n : ℂ)⁻¹ * χ (-(e k * e j))) = _
      rw [mul_left_comm, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    rw [Matrix.mul_apply]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsums : (∑ k : Fin n, χ ((e i - e j) * e k)) =
        ∑ k : ZMod n, χ ((e i - e j) * k) :=
      Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)
    rw [hsums]
    by_cases hij : i = j
    · subst j
      simp [χ, ZMod.card, NeZero.ne n]
    · have hs : e i - e j ≠ 0 := sub_ne_zero.mpr (fun h => hij (e.injective h))
      rw [show (∑ k : ZMod n, χ ((e i - e j) * k)) = 0 from
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hs)]
      simp [hij]
  have hUV : A * U = U * diagonal d := by
    ext i j
    have hne : i - 1 ≠ i + 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
      exact ne_of_beq_false rfl
    have hnf : (cycleGraph n).neighborFinset i = {i - 1, i + 1} := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact cycleGraph_neighborFinset
    change (A *ᵥ fun k => U k j) i = _
    rw [SimpleGraph.adjMatrix_mulVec_apply, hnf, Finset.sum_pair hne, Matrix.mul_diagonal]
    change χ (e (i - 1) * e j) + χ (e (i + 1) * e j) = χ (e i * e j) * d j
    have hm : e (i - 1) = e i - 1 := by rw [map_sub, map_one]
    rw [hm, map_add, map_one, sub_mul, add_mul, one_mul, sub_eq_add_neg,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    change _ = χ (e i * e j) * (χ (e j) + χ (-e j))
    ring
  have hVU : V * U = 1 := mul_eq_one_comm.mp hV
  have hc : A.charpoly = (diagonal d).charpoly := by
    calc
      A.charpoly = ((A * U) * V).charpoly := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
      _ = (U * (diagonal d * V)).charpoly := by rw [hUV, Matrix.mul_assoc]
      _ = (diagonal d * (V * U)).charpoly := by
        rw [Matrix.charpoly_mul_comm U, Matrix.mul_assoc]
      _ = (diagonal d).charpoly := by rw [hVU, Matrix.mul_one]
  rw [hc, Matrix.charpoly_diagonal]
  apply Finset.prod_congr rfl
  intro k _
  have he : (e k).val = k.val := by
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
    rfl
  rw [show d k = _ from cycle_char_frequency (e k), he]

/-- For a cycle on at least three vertices the cosine list is precisely the
adjacency spectrum as a multiset. In particular repeated eigenvalues are kept. -/
theorem adjacencyEigenvalues_cycleGraph_multiset (n : ℕ) (hn : 3 ≤ n) :
    Finset.univ.val.map (adjacencyEigenvalues (cycleGraph n)) =
      (Finset.univ : Finset (Fin n)).val.map (fun k => 2 * Real.cos (2 * π * k.val / n)) := by
  classical
  let A := (cycleGraph n).adjMatrix ℝ
  let f : Fin n → ℝ := fun k => 2 * Real.cos (2 * π * k.val / n)
  have hmap : A.map Complex.ofRealHom = (cycleGraph n).adjMatrix ℂ := by
    ext i j
    by_cases hij : (cycleGraph n).Adj i j <;> simp [A, SimpleGraph.adjMatrix_apply, hij]
  have hp : A.charpoly = (diagonal f).charpoly := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [← Matrix.charpoly_map A Complex.ofRealHom, hmap, cycle_fourier_charpoly n hn,
      Matrix.charpoly_diagonal, Polynomial.map_prod]
    simp [f]
  have hspec : A.charpoly.roots = Finset.univ.val.map (adjacencyEigenvalues (cycleGraph n)) := by
    have hM : A = @SimpleGraph.adjMatrix ℝ (Fin n) (cycleGraph n)
        (Classical.decRel _) _ _ := by
      ext i j
      by_cases h : (cycleGraph n).Adj i j <;> simp only [A, SimpleGraph.adjMatrix_apply, h,
        ite_true, ite_false]
    rw [hM]
    rw [(@SimpleGraph.isHermitian_adjMatrix (Fin n) ℝ (cycleGraph n) (Classical.decRel _) _ _).roots_charpoly_eq_eigenvalues₀]
    rfl
  rw [hp, Matrix.charpoly_diagonal, Polynomial.roots_prod] at hspec
  · simpa only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] using hspec.symm
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero (f i))

/-- Squared eigenvalue in the natural cyclic frequency order of the even cycle. -/
@[expose] def evenCycleSquared (m j : ℕ) : ℝ := (2 * Real.cos ((j : ℝ) * π / m))^2

/-- Both halves of the Fourier frequencies give the same squared spectrum. -/
theorem even_cycle_spectral_sum_half (m : ℕ) (hm : 2 ≤ m) (f : ℝ → ℝ) :
    (∑ i, f ((adjacencyEigenvalues (cycleGraph (2*m)) i)^2)) =
      2 * ∑ j ∈ Finset.range m, f (evenCycleSquared m j) := by
  have h := congrArg (fun M : Multiset ℝ => (M.map (fun x => f (x^2))).sum)
    (adjacencyEigenvalues_cycleGraph_multiset (2*m) (by omega))
  simp only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] at h
  rw [h, Fin.sum_univ_eq_sum_range (fun j => f ((2 * Real.cos (2 * π * (j : ℝ) /
    ((2*m : ℕ) : ℝ)))^2))]
  have hsq (j : ℕ) : (2 * Real.cos (2 * π * (j : ℝ) / ((2*m : ℕ) : ℝ)))^2 =
      evenCycleSquared m j := by
    unfold evenCycleSquared
    push_cast
    rw [show 2 * π * (j : ℝ) / (2 * m) = (j : ℝ) * π / m by
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      field_simp
      <;> ring]
  simp_rw [hsq]
  rw [two_mul m, Finset.sum_range_add]
  have hper (j : ℕ) : evenCycleSquared m (m+j) = evenCycleSquared m j := by
    unfold evenCycleSquared
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [show ((m+j : ℕ) : ℝ) * π / m = (j : ℝ) * π / m + π by
      push_cast
      field_simp
      <;> ring, Real.cos_add_pi]
    ring
  simp_rw [hper, two_mul]

/-- The same frequency can be read from either end of the cyclic list. -/
theorem evenCycleSquared_reflect (m j : ℕ) (hm : 0 < m) (hj : j ≤ m) :
    evenCycleSquared m (m-j) = evenCycleSquared m j := by
  unfold evenCycleSquared
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show ((m-j : ℕ) : ℝ) * π / m = π - (j : ℝ) * π / m by
    rw [Nat.cast_sub hj]
    field_simp
    <;> ring, Real.cos_pi_sub]
  ring

/-- Rearranging the half spectrum into two-element blocks gives an exact sum
identity, including the one unmatched frequency. -/
theorem even_cycle_spectral_sum_pairs (m : ℕ) (hm : 2 ≤ m) (f : ℝ → ℝ) :
    (∑ i, f ((adjacencyEigenvalues (cycleGraph (2*m)) i)^2)) =
      2 * ((∑ j ∈ Finset.range (m/2), (f (evenCycleSquared m j) +
        f (evenCycleSquared m (j+1)))) + if m % 2 = 1 then f (evenCycleSquared m (m/2)) else 0) := by
  rw [even_cycle_spectral_sum_half m hm f]
  congr 1
  let k := m/2
  let F := fun j => f (evenCycleSquared m j)
  have hk : k + (m-k) = m := by omega
  have ht : (∑ j ∈ Finset.range (m-k), F (k+j)) =
      ∑ j ∈ Finset.range (m-k), F (j+1) := by
    rw [← Finset.sum_range_reflect (fun j => F (k+j))]
    apply Finset.sum_congr rfl
    intro j hj
    have h : j < m-k := Finset.mem_range.mp hj
    have he : k + (m-k-1-j) = m-(j+1) := by omega
    change F (k + (m-k-1-j)) = F (j+1)
    rw [he]
    exact congrArg f (evenCycleSquared_reflect m (j+1) (by omega) (by omega))
  change ∑ j ∈ Finset.range m, F j =
    (∑ j ∈ Finset.range k, (F j + F (j+1))) + if m%2 = 1 then F k else 0
  have hsplit := Finset.sum_range_add F k (m-k)
  rw [hk, ht] at hsplit
  rw [hsplit, Finset.sum_add_distrib]
  by_cases hp : m%2 = 1
  · rw [if_pos hp, show m-k = k+1 by omega, Finset.sum_range_succ]
    have hh : F (k+1) = F k := by
      change f (evenCycleSquared m (k+1)) = _
      rw [show k+1 = m-k by omega, evenCycleSquared_reflect m k (by omega) (by omega)]
    rw [hh, add_assoc]
  · rw [if_neg hp, show m-k = k by omega, add_zero]

end PathEnergy
