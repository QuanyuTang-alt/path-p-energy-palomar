module

public import PathEnergy.Definitions
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-! The trace interpretation and the quadratic endpoint of Theorem 1.3. -/

public noncomputable section

open Matrix SimpleGraph
open scoped BigOperators

namespace PathEnergy

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The adjacency eigenvalues are precisely the characteristic roots, with multiplicity. -/
theorem adjacencyEigenvalues_eq_roots (G : SimpleGraph V) : by
    classical
    exact (G.adjMatrix ℝ).charpoly.roots.sort (· ≥ ·) = List.ofFn (adjacencyEigenvalues G) := by
  classical
  simpa only [adjacencyEigenvalues, RCLike.re_to_real, Multiset.map_id'] using
    (G.isHermitian_adjMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀

/-- Adjacency energy is invariant under graph isomorphism. -/
theorem energy_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (p : ℝ) :
    energy G p = energy H p := by
  classical
  have hpoly : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
    rw [← SimpleGraph.Iso.reindex_adjMatrix ℝ e, Matrix.charpoly_reindex]
  have hG : energy G p = ((G.adjMatrix ℝ).charpoly.roots.map (fun x => |x| ^ p)).sum := by
    rw [(G.isHermitian_adjMatrix ℝ).roots_charpoly_eq_eigenvalues₀, Multiset.map_map]
    rfl
  have hH : energy H p = ((H.adjMatrix ℝ).charpoly.roots.map (fun x => |x| ^ p)).sum := by
    rw [(H.isHermitian_adjMatrix ℝ).roots_charpoly_eq_eigenvalues₀, Multiset.map_map]
    rfl
  rw [hG, hH, hpoly]

private theorem trace_pow_eq_sum_eigenvalue_pows (M : Matrix V V ℝ)
    (hM : M.IsHermitian) (k : ℕ) :
    (M^k).trace = ∑ i : V, (hM.eigenvalues i)^k := by
  let D : Matrix V V ℝ := diagonal hM.eigenvalues
  let U := hM.eigenvectorUnitary
  have hm : M = Unitary.conjStarAlgAut ℝ _ U D := by
    simpa only [D, U, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using
      hM.spectral_theorem
  conv_lhs => rw [hm, ← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul]
  simp only [D, diagonal_pow, trace_diagonal, Pi.pow_apply]

/-- Every even energy is the trace of the corresponding even adjacency matrix power. -/
theorem energy_even_eq_trace (G : SimpleGraph V) (k : ℕ) : by
    classical
    exact energy G (↑(2 * k) : ℝ) = ((G.adjMatrix ℝ) ^ (2 * k)).trace := by
  classical
  rw [trace_pow_eq_sum_eigenvalue_pows, energy]
  simp only [Real.rpow_natCast, pow_mul, sq_abs, adjacencyEigenvalues,
    Matrix.IsHermitian.eigenvalues]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact e.symm.sum_comp _ |>.symm

/-- The quadratic adjacency energy is twice the number of edges. -/
theorem energy_two_eq_edges (G : SimpleGraph V) :
    energy G 2 = 2 * (Nat.card G.edgeSet : ℝ) := by
  classical
  have h := energy_even_eq_trace G 1
  norm_num at h
  rw [h, pow_two, Matrix.trace]
  change (∑ i, (G.adjMatrix ℝ * G.adjMatrix ℝ) i i) = _
  simp_rw [G.adjMatrix_mul_self_apply_self]
  exact_mod_cast (G.sum_degrees_eq_twice_card_edges.trans (by rw [edgeFinset_card, Nat.card_eq_fintype_card]))

/-- The full `p = 2` case of Theorem 1.3. -/
theorem path_minimality_two (G : SimpleGraph V) (hG : G.Connected) :
    pathEnergy (Fintype.card V) 2 ≤ energy G 2 := by
  have := hG.nonempty
  have hV := Fintype.card_pos (α := V)
  have hP := (isTree_pathGraph.mpr hV.ne').ncard_edgeSet_add_one
  have hE := hG.card_vert_le_card_edgeSet_add_one
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Nat.card_eq_fintype_card,
    Nat.card_fin] at hP
  rw [Nat.card_eq_fintype_card (α := V)] at hE
  unfold pathEnergy
  rw [energy_two_eq_edges, energy_two_eq_edges]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show _ ≤ _ by omega)) (by norm_num)

/-- The easy direction of the equality statement, for every real exponent. -/
theorem energy_eq_of_iso_path (G : SimpleGraph V) (p : ℝ)
    (h : Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) :
    energy G p = pathEnergy (Fintype.card V) p := by
  obtain ⟨e⟩ := h
  exact energy_iso e p

end PathEnergy
