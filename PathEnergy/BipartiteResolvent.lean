module

public import PathEnergy.PathDeficit
import Mathlib.Tactic

/-! Deletion induction for the integrated resolvent, and the complete `2 < p < 4` case. -/

public noncomputable section
open SimpleGraph Set
open scoped BigOperators

namespace PathEnergy

private theorem adjResolvent_delete_gain {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsBipartite) (v : V) {x : ℝ} (hx : 0 ≤ x) : by
    classical
    exact 2 * resolventKernel ((G.degree v : ℝ)*x) ≤
      adjResolvent G x - adjResolvent (G.induce {u | u ≠ v}) x := by
  classical
  obtain ⟨s, hs⟩ := exists_crossing_partition G hG
  by_cases hv : s v
  · exact adjResolvent_induce_compl_singleton_gain G s hs v hv hx
  · exact adjResolvent_induce_compl_singleton_gain G (fun u => ¬s u)
      (fun _ _ h => not_congr (hs h)) v hv hx

/-- Theorem 3.6, normalized using the complete squared adjacency spectrum. -/
theorem adjResolvent_path_le_of_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hb : G.IsBipartite) {x : ℝ} (hx : 0 ≤ x) :
    adjResolvent (pathGraph (Fintype.card V)) x ≤ adjResolvent G x := by
  classical
  suffices H : ∀ n, ∀ (W : Type _) [Fintype W] [DecidableEq W],
      Fintype.card W = n → ∀ K : SimpleGraph W, K.Connected → K.IsBipartite →
      adjResolvent (pathGraph n) x ≤ adjResolvent K x from H _ V rfl G hG hb
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ hW K hK hbK
    by_cases ha : K.IsAcyclic
    · rw [← hW]
      exact adjResolvent_tree_path_le K ⟨hK,ha⟩ hx
    obtain ⟨v, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp ha
    let W' := {u : W // u ≠ v}
    let K' : SimpleGraph W' := K.induce {u | u ≠ v}
    let I := K'.ConnectedComponent
    let _ : Fintype I := Fintype.ofFinite I
    let sz (C : I) := Fintype.card C
    let cs := (Finset.univ : Finset I).toList
    let l := cs.map sz
    have hW' : Fintype.card W' + 1 = n := (card_delete_add_one v).trans hW
    have hcc (C : I) : (C.toSimpleGraph).IsBipartite := by
      obtain ⟨c⟩ := hbK
      exact ⟨Coloring.mk (fun u : C => c u.val.val) (fun h => c.valid h)⟩
    have ihC (C : I) : adjResolvent (pathGraph (sz C)) x ≤ adjResolvent C.toSimpleGraph x := by
      have hc : sz C ≤ Fintype.card W' := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      exact ih (sz C) (by omega) C rfl C.toSimpleGraph C.connected_toSimpleGraph (hcc C)
    have hl : ∀ m ∈ l, 0 < m := by
      intro m hm
      obtain ⟨C, _, rfl⟩ := List.mem_map.mp hm
      have := C.connected_toSimpleGraph.nonempty
      exact Fintype.card_pos
    have hls : l.sum + 1 = n := by
      have hs : (∑ C : I, sz C) = Fintype.card W' := by
        rw [← Fintype.card_sigma]
        exact (Fintype.card_congr K'.verticesEquivSigmaConnectedComponent).symm
      change (cs.map sz).sum + 1 = n
      rw [show (cs.map sz).sum = ∑ C : I, sz C by
        exact Multiset.sum_map_toList (Finset.univ : Finset I).val sz]
      exact hs ▸ hW'
    have hll : l.length = Fintype.card I := by
      simp [l, cs, Finset.length_toList]
    have hdef := adjResolvent_path_deficit hx l hl
    rw [hls, hll] at hdef
    have hmaps : (l.map (fun j => adjResolvent (pathGraph j) x)).sum =
        ∑ C : I, adjResolvent (pathGraph (sz C)) x := by
      change ((cs.map sz).map _).sum = _
      rw [List.map_map]
      exact Multiset.sum_map_toList (Finset.univ : Finset I).val _
    rw [hmaps] at hdef
    have hadd := adjResolvent_components K' x
    have hind : (∑ C : I, adjResolvent (pathGraph (sz C)) x) ≤ adjResolvent K' x := by
      change adjResolvent K' x = ∑ C : I, adjResolvent C.toSimpleGraph x at hadd
      rw [hadd]
      exact Finset.sum_le_sum fun C _ => ihC C
    have hgain := adjResolvent_delete_gain K hbK v hx
    change _ ≤ adjResolvent K x - adjResolvent K' x at hgain
    have hc := card_components_delete_lt_degree_of_cycle K hK v p hp
    change Fintype.card I < K.degree v at hc
    have hd : (Fintype.card I : ℝ) + 1 ≤ (K.degree v : ℝ) := by exact_mod_cast hc
    have hR := resolventKernel_monotone
      (show 0 ≤ ((Fintype.card I : ℝ)+1)*x by positivity)
      (show 0 ≤ (K.degree v : ℝ)*x by positivity) (mul_le_mul_of_nonneg_right hd hx)
    linarith only [hR, hind, hgain, hdef]

/-- The full, unconditional middle-exponent branch of Theorem 1.3, including equality. -/
theorem path_minimality_between_two_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) {p : ℝ} (h₂ : 2 < p) (h₄ : p < 4) :
    pathEnergy (Fintype.card V) p ≤ energy G p ∧
      (energy G p = pathEnergy (Fintype.card V) p ↔
        Nonempty (G ≃g pathGraph (Fintype.card V))) := by
  obtain ⟨c, hc, hb⟩ := exists_connected_bipartite_cut G hG
  have hmid := path_energy_compare_of_adjResolvent (cutGraph G c) hc h₂ h₄
    (fun x hx => adjResolvent_path_le_of_bipartite _ hc hb hx.le)
  have hcut := energy_cut_le G c (show 1 < p by linarith)
  refine ⟨hmid.1.trans hcut.1, ?_, energy_eq_of_iso_path G p⟩
  intro he
  have h : energy (cutGraph G c) p = energy G p :=
    le_antisymm hcut.1 (he.symm ▸ hmid.1)
  have hh := hmid.2.mp (h.trans he)
  rwa [hcut.2 h] at hh

/-- Theorem 1.3 for every real exponent in the closed interval `[2, 4]`. -/
theorem path_minimality_two_to_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) {p : ℝ} (h₂ : 2 ≤ p) (h₄ : p ≤ 4) :
    pathEnergy (Fintype.card V) p ≤ energy G p ∧
      (2 < p → (energy G p = pathEnergy (Fintype.card V) p ↔
        Nonempty (G ≃g pathGraph (Fintype.card V)))) := by
  rcases eq_or_lt_of_le h₂ with h | h
  · subst p
    exact ⟨path_minimality_two G hG, fun hn => (lt_irrefl _ hn).elim⟩
  · rcases eq_or_lt_of_le h₄ with h' | h'
    · subst p
      exact ⟨path_minimality_four G hG, fun _ => energy_four_eq_iff_iso_path G hG⟩
    · obtain ⟨hle, heq⟩ := path_minimality_between_two_four G hG h h'
      exact ⟨hle, fun _ => heq⟩

end PathEnergy
