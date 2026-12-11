module

public import PathEnergy.Moments
import Mathlib.Tactic

/-! Fourth-moment inequalities from the closed-walk argument in Section 7. -/

public noncomputable section

open SimpleGraph Matrix Finset
open scoped BigOperators

namespace PathEnergy
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem adjSq_nat_nonneg (G : SimpleGraph V) (i j : V) : by
    classical
    exact ∃ k : ℕ, ((G.adjMatrix ℝ) ^ 2) i j = k := by
  classical
  exact ⟨_, G.adjMatrix_pow_apply_eq_card_walk 2 i j⟩

/-- The fourth moment is the squared Frobenius norm of the square of the adjacency matrix. -/
theorem energy_four_eq_sum_squares (G : SimpleGraph V) : by
    classical
    exact energy G 4 = ∑ i : V, ∑ j : V, (((G.adjMatrix ℝ)^2) i j)^2 := by
  classical
  have ht := energy_even_eq_trace G 2
  norm_num at ht
  rw [ht, show (4 : ℕ) = 2 + 2 by decide, pow_add, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  change ((G.adjMatrix ℝ)^2 * (G.adjMatrix ℝ)^2) i i = _
  rw [Matrix.mul_apply]
  have hsym : ((G.adjMatrix ℝ)^2)ᵀ = (G.adjMatrix ℝ)^2 := by
    rw [pow_two, Matrix.transpose_mul, G.transpose_adjMatrix]
  apply Finset.sum_congr rfl
  intro j _
  have hij := congrArg (fun M : Matrix V V ℝ => M i j) hsym
  change ((G.adjMatrix ℝ)^2) j i = ((G.adjMatrix ℝ)^2) i j at hij
  rw [hij]
  exact (pow_two _).symm

/-- Closed-walk computation: the diagonal gives the degree squares, and each
non-diagonal entry is counted in the correction by its square minus itself. -/
theorem energy_four_degree_correction (G : SimpleGraph V) : by
    classical
    exact energy G 4 = (∑ i : V, ((G.degree i : ℝ)^2 + (G.degree i : ℝ)^2 - (G.degree i : ℝ))) +
      (∑ i : V, ∑ j ∈ univ.erase i, ((((G.adjMatrix ℝ)^2) i j)^2 - ((G.adjMatrix ℝ)^2) i j)) := by
  classical
  rw [energy_four_eq_sum_squares G]
  let A := G.adjMatrix ℝ
  have hii (i : V) : (A ^ 2) i i = (G.degree i : ℝ) := by
    rw [pow_two, G.adjMatrix_mul_self_apply_self]
  have hsum : (∑ i : V, ∑ j : V, (A^2) i j) = ∑ i : V, (G.degree i : ℝ)^2 := by
    simp only [pow_two, Matrix.mul_apply]
    simp_rw [Finset.sum_comm (s := (univ : Finset V)) (t := (univ : Finset V))
      (f := fun j k => A _ k * A k j), ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hright : ∑ j : V, A i j = (G.degree i : ℝ) := by
      simpa [A, G.neighborFinset_eq_filter] using
        congrArg (fun n : ℕ => (n : ℝ)) (G.card_neighborFinset_eq_degree i)
    have hleft : ∑ j : V, A j i = (G.degree i : ℝ) := by
      simpa [A, G.adjMatrix_apply, G.adj_comm] using hright
    rw [hleft, hright]
  change (∑ i : V, ∑ j : V, (A^2) i j ^ 2) =
    (∑ i : V, ((G.degree i : ℝ)^2 + (G.degree i : ℝ)^2 - (G.degree i : ℝ))) +
    (∑ i : V, ∑ j ∈ univ.erase i, ((A^2) i j ^ 2 - (A^2) i j))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  nth_rw 2 [← hsum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_erase_add _ (fun j => (A^2) i j) (Finset.mem_univ i), hii]
  rw [← Finset.sum_erase_add _ (fun j => (A^2) i j ^ 2) (Finset.mem_univ i), hii]
  rw [Finset.sum_sub_distrib]
  ring

/-- For an arbitrary graph, the off-diagonal correction is nonnegative. -/
theorem energy_four_ge_deg (G : SimpleGraph V) : by
    classical
    exact (∑ i : V, ((G.degree i : ℝ)^2 + (G.degree i : ℝ)^2 - (G.degree i : ℝ))) ≤
      energy G 4 := by
  classical
  rw [energy_four_degree_correction G]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  obtain ⟨k, hk⟩ := adjSq_nat_nonneg G i j
  rw [hk]
  apply sub_nonneg.mpr
  exact_mod_cast (show k ≤ k^2 by cases k <;> nlinarith)

/-- For a connected graph with at least two vertices, the fourth moment is at least `6n - 10`. -/
theorem energy_four_ge_order (G : SimpleGraph V) (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) : 6 * (Fintype.card V : ℝ) - 10 ≤ energy G 4 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg (v : V) : 1 ≤ G.degree v := by
    have hv : v ∈ G.support := by rw [hG.preconnected.support_eq_univ]; trivial
    exact (G.degree_pos_iff_mem_support v).mpr hv
  have hs (v : V) : 5 * (G.degree v : ℝ) - 4 ≤
      (G.degree v : ℝ)^2 + (G.degree v : ℝ)^2 - (G.degree v : ℝ) := by
    have hd : (G.degree v : ℝ) = 1 ∨ 2 ≤ (G.degree v : ℝ) := by
      rcases eq_or_lt_of_le (hdeg v) with h | h
      · left; exact_mod_cast h.symm
      · right; exact_mod_cast (show 2 ≤ G.degree v by omega)
    rcases hd with hd | hd
    · rw [hd]; norm_num
    · nlinarith [mul_nonneg (show 0 ≤ (G.degree v : ℝ) - 2 by linarith)
        (show 0 ≤ (G.degree v : ℝ) - 1 by linarith)]
  have hhand : (∑ v : V, (G.degree v : ℝ)) = 2 * (Nat.card G.edgeSet : ℝ) := by
    exact_mod_cast (G.sum_degrees_eq_twice_card_edges.trans
      (by rw [edgeFinset_card, Nat.card_eq_fintype_card]))
  have hcount : (Fintype.card V : ℝ) ≤ (Nat.card G.edgeSet : ℝ) + 1 := by
    exact_mod_cast (Nat.card_eq_fintype_card (α := V) ▸ hG.card_vert_le_card_edgeSet_add_one)
  calc
    _ ≤ ∑ v : V, (5 * (G.degree v : ℝ) - 4) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hhand, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      linarith
    _ ≤ _ := (Finset.sum_le_sum (fun v _ => hs v)).trans (energy_four_ge_deg G)

private theorem path_degree_formula (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    (pathGraph n).degree i = (if i.val = 0 then 0 else 1) + (if i.val + 1 < n then 1 else 0) := by
  classical
  let a : Fin n := ⟨i.val - 1, by omega⟩
  let b : Fin n := ⟨min (i.val + 1) (n - 1), by omega⟩
  have hf : (pathGraph n).neighborFinset i =
      (if i.val = 0 then ∅ else {a}) ∪ (if i.val + 1 < n then {b} else ∅) := by
    ext j
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_union]
    by_cases hzero : i.val = 0 <;> by_cases hlast : i.val + 1 < n
    · simp only [ite_eq_left hzero, ite_eq_left hlast, Finset.notMem_empty, false_or,
        Finset.mem_singleton, Fin.ext_iff]
      dsimp [b]
      omega
    · omega
    · simp only [ite_eq_right hzero, ite_eq_left hlast, Finset.mem_singleton, Fin.ext_iff]
      dsimp [a,b]
      omega
    · simp only [ite_eq_right hzero, ite_eq_right hlast, Finset.notMem_empty, or_false,
        Finset.mem_singleton, Fin.ext_iff]
      dsimp [a]
      omega
  rw [← (pathGraph n).card_neighborFinset_eq_degree i, hf]
  by_cases hzero : i.val = 0 <;> by_cases hlast : i.val + 1 < n
  · simp only [ite_eq_left hzero, ite_eq_left hlast, Finset.empty_union, Finset.card_singleton, zero_add]
  · omega
  · have hab : a ≠ b := by
      intro h
      have hh := congrArg Fin.val h
      dsimp [a,b] at hh
      omega
    simp only [ite_eq_right hzero, ite_eq_left hlast, Finset.singleton_union, Finset.card_pair hab]
  · simp only [ite_eq_right hzero, ite_eq_right hlast, Finset.union_empty, Finset.card_singleton, add_zero]

private theorem adjSq_path_offdiag (n : ℕ) {i j : Fin n} (hij : i ≠ j) : by
    classical
    exact ((pathGraph n).adjMatrix ℝ ^ 2) i j = 0 ∨ ((pathGraph n).adjMatrix ℝ ^ 2) i j = 1 := by
  classical
  let S : Finset (Fin n) := univ.filter fun k => (pathGraph n).Adj i k ∧ (pathGraph n).Adj j k
  have he : ((pathGraph n).adjMatrix ℝ ^ 2) i j = (S.card : ℝ) := by
    rw [pow_two, Matrix.mul_apply]
    simp only [SimpleGraph.adjMatrix_apply]
    have hk (k : Fin n) : (if (pathGraph n).Adj i k then (1 : ℝ) else 0) *
        (if (pathGraph n).Adj k j then 1 else 0) =
        if (pathGraph n).Adj i k ∧ (pathGraph n).Adj j k then 1 else 0 := by
      have hsym := SimpleGraph.adj_comm (G := pathGraph n) (u := k) (v := j)
      by_cases ha : (pathGraph n).Adj i k <;> by_cases hb : (pathGraph n).Adj k j <;>
        simp [ha, hb, ← hsym]
    simp only [hk, S, Finset.sum_boole]
  have hc : S.card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro u v hu hv
    have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hu' : (pathGraph n).Adj i u ∧ (pathGraph n).Adj j u := (Finset.mem_filter.mp hu).2
    have hv' : (pathGraph n).Adj i v ∧ (pathGraph n).Adj j v := (Finset.mem_filter.mp hv).2
    obtain ⟨hui, huj⟩ := hu'
    obtain ⟨hvi, hvj⟩ := hv'
    rw [pathGraph_adj] at hui huj hvi hvj
    apply Fin.ext
    rcases hui with h | h <;> rcases huj with h' | h' <;>
      rcases hvi with h'' | h'' <;> rcases hvj with h''' | h''' <;> omega
  rw [he]
  rcases (show S.card = 0 ∨ S.card = 1 by omega) with h | h <;> simp [h]

/-- The path attains the sharp fourth-moment value. -/
theorem path_energy_four {n : ℕ} (hn : 2 ≤ n) : pathEnergy n 4 = 6 * (n : ℝ) - 10 := by
  classical
  have hd (i : Fin n) : (pathGraph n).degree i = 1 ∨ (pathGraph n).degree i = 2 := by
    rw [path_degree_formula n hn i]
    split <;> split <;> omega
  have hpoint (i : Fin n) : ((pathGraph n).degree i : ℝ)^2 +
      ((pathGraph n).degree i : ℝ)^2 - ((pathGraph n).degree i : ℝ) =
      5 * ((pathGraph n).degree i : ℝ) - 4 := by
    rcases hd i with h | h <;> norm_num [h]
  have ht := (isTree_pathGraph.mpr (show n ≠ 0 by omega)).ncard_edgeSet_add_one
  have hsum : (∑ i : Fin n, ((pathGraph n).degree i : ℝ)) = 2 * ((n : ℝ) - 1) := by
    rw [Set.ncard_eq_toFinset_card', ← edgeFinset] at ht
    rw [Nat.card_fin] at ht
    have hhand := (pathGraph n).sum_degrees_eq_twice_card_edges
    have he : (∑ i : Fin n, (pathGraph n).degree i) = 2 * (n - 1) := by omega
    rw [← Nat.cast_sum, he, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    norm_num
  have hz : (∑ i : Fin n, ∑ j ∈ univ.erase i,
      (((((pathGraph n).adjMatrix ℝ)^2) i j)^2 - (((pathGraph n).adjMatrix ℝ)^2) i j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j hj
    rcases adjSq_path_offdiag n (Finset.ne_of_mem_erase hj).symm with h | h <;> norm_num [h]
  unfold pathEnergy
  calc
    energy (pathGraph n) 4 = (∑ i : Fin n, (((pathGraph n).degree i : ℝ)^2 +
        ((pathGraph n).degree i : ℝ)^2 - ((pathGraph n).degree i : ℝ))) +
        (∑ i : Fin n, ∑ j ∈ univ.erase i,
          (((((pathGraph n).adjMatrix ℝ)^2) i j)^2 - (((pathGraph n).adjMatrix ℝ)^2) i j)) := by
      let d₁ : DecidableRel (pathGraph n).Adj := inferInstance
      let d₂ : DecidableRel (pathGraph n).Adj := fun i j => Classical.propDecidable _
      have he : d₁ = d₂ := Subsingleton.elim _ _
      let rhs (d : DecidableRel (pathGraph n).Adj) : ℝ := by
        letI := d
        exact (∑ i : Fin n, (((pathGraph n).degree i : ℝ)^2 +
          ((pathGraph n).degree i : ℝ)^2 - ((pathGraph n).degree i : ℝ))) +
          (∑ i : Fin n, ∑ j ∈ univ.erase i,
            (((((pathGraph n).adjMatrix ℝ)^2) i j)^2 - (((pathGraph n).adjMatrix ℝ)^2) i j))
      exact (show energy (pathGraph n) 4 = rhs d₂ from
        energy_four_degree_correction (pathGraph n)).trans (congrArg rhs he.symm)
    _ = 6 * (n : ℝ) - 10 := by
      rw [hz, add_zero]
      simp only [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- The fourth-order inequality in Theorem 1.3. -/
theorem path_minimality_four (G : SimpleGraph V) (hG : G.Connected) :
    pathEnergy (Fintype.card V) 4 ≤ energy G 4 := by
  classical
  by_cases hn : 2 ≤ Fintype.card V
  · rw [path_energy_four hn]
    exact energy_four_ge_order G hG hn
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivOfCardEq (Fintype.card_fin _).symm
    let ei : G ≃g pathGraph (Fintype.card V) := {
      toEquiv := e
      map_rel_iff' := by
        intro a b
        obtain rfl := hsub.elim a b
        simp }
    exact (energy_eq_of_iso_path G 4 ⟨ei⟩).ge

end PathEnergy
