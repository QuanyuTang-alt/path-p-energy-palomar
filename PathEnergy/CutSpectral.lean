module

public import PathEnergy.BipartiteCut
public import PathEnergy.TraceJensen
public import PathEnergy.AbsPower
import Mathlib.Tactic

/-! Strict energy comparison under taking a spanning bipartite cut (Lemma 2.1 and Section 7). -/

public noncomputable section
open Matrix SimpleGraph
open scoped BigOperators

namespace PathEnergy
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem energy_eq_spectralSum (G : SimpleGraph ι) (p : ℝ) : by
    classical
    exact energy G p = ∑ i : ι, |(G.isHermitian_adjMatrix ℝ).eigenvalues i| ^ p := by
  classical
  unfold energy adjacencyEigenvalues Matrix.IsHermitian.eigenvalues
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact (e.symm.sum_comp (fun i => |(G.isHermitian_adjMatrix ℝ).eigenvalues₀ i| ^ p)).symm

/-- A split characteristic polynomial determines every spectral sum with multiplicity. -/
theorem spectralSum_of_charpoly_prod {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (d : ι → ℝ) (hd : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i)))
    (f : ℝ → ℝ) : (∑ i, f (hA.eigenvalues i)) = ∑ i, f (d i) := by
  have hr : A.charpoly.roots = Finset.univ.val.map d := by
    rw [hd, Polynomial.roots_prod (fun i : ι => Polynomial.X - Polynomial.C (d i)) Finset.univ]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero (d i))
  have hr' : A.charpoly.roots = Finset.univ.val.map hA.eigenvalues := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.roots_charpoly_eq_eigenvalues
  have he := congrArg (fun s : Multiset ℝ => (s.map f).sum) (hr'.symm.trans hr)
  simpa only [Multiset.map_map, Finset.sum, Function.comp_def] using he

/-- For `p > 1` the energy cannot increase upon retaining only cut edges.
If no energy is lost, no edges were deleted. -/
theorem energy_cut_le (G : SimpleGraph ι) (c : ι → Fin 2) {p : ℝ} (hp : 1 < p) :
    energy (cutGraph G c) p ≤ energy G p ∧
      (energy (cutGraph G c) p = energy G p → cutGraph G c = G) := by
  classical
  let A := G.adjMatrix ℝ
  let D : Matrix ι ι ℝ := diagonal (cutSign c)
  let B := D * (-A) * D
  let H := cutGraph G c
  let C := H.adjMatrix ℝ
  have hD : Dᴴ = D := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    exact star_trivial _
  have hDD : D * D = 1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : c i = 0 <;> simp [cutSign, hi]
  have hA : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  have hB : B.IsHermitian := by
    have h := Matrix.isHermitian_conjTranspose_mul_mul D hA.neg
    rwa [hD] at h
  have hC : C.IsHermitian := H.isHermitian_adjMatrix ℝ
  have hmid : C = (1/2 : ℝ) • (A+B) := by
    rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    simpa [A, B, C, H, D, sub_eq_add_neg, Matrix.mul_neg, Matrix.neg_mul] using adjMatrix_cut_eq G c
  have hpoly : B.charpoly = (-A).charpoly := by
    unfold B
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
  have hneg : (-A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (-(hA.eigenvalues i))) := by
    calc
      (-A).charpoly = (-(Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary (diagonal hA.eigenvalues))).charpoly := by
        apply congrArg (fun X : Matrix ι ι ℝ => (-X).charpoly)
        simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem
      _ = _ := by
        rw [← map_neg, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
          Unitary.coe_star_mul_self, Matrix.one_mul]
        have hd : -(diagonal hA.eigenvalues : Matrix ι ι ℝ) = diagonal (fun i => -(hA.eigenvalues i)) := by
          ext i j
          by_cases h : i = j <;> simp [Matrix.diagonal, h]
        rw [hd, Matrix.charpoly_diagonal]
  have hspec := spectralSum_of_charpoly_prod hB (fun i => -(hA.eigenvalues i))
    (hpoly.trans hneg) (fun t => |t| ^ p)
  simp only [abs_neg] at hspec
  have mid := spectral_sum_midpoint A B C hA hB hC hmid (strictConvexOn_abs_rpow hp)
  rw [hspec] at mid
  have heq (x : ℝ) : (x+x)/2 = x := by ring
  simp only [heq] at mid
  have eG := energy_eq_spectralSum G p
  have eH := energy_eq_spectralSum H p
  refine ⟨by simpa only [← eH, ← eG] using mid.1, ?_⟩
  intro h
  have hAB : A = B := mid.2 (by simpa only [← eH, ← eG] using h)
  have hCA : C = A := by
    rw [hmid, ← hAB]
    ext i j
    change (1/2 : ℝ) * (A i j + A i j) = A i j
    ring
  apply SimpleGraph.ext
  funext i j
  apply propext
  have he := congrArg (fun M : Matrix ι ι ℝ => M i j) hCA
  change H.adjMatrix ℝ i j = G.adjMatrix ℝ i j at he
  change H.Adj i j ↔ G.Adj i j
  simp only [SimpleGraph.adjMatrix_apply] at he
  by_cases h₁ : H.Adj i j <;> by_cases h₂ : G.Adj i j
  · exact iff_of_true h₁ h₂
  · simp only [ite_eq_left h₁, ite_eq_right h₂, one_ne_zero] at he
  · simp only [ite_eq_right h₁, ite_eq_left h₂, zero_ne_one] at he
  · exact iff_of_false h₁ h₂

end PathEnergy
