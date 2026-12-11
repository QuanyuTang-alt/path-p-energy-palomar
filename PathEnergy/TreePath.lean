module

public import PathEnergy.FourthMoment
import Mathlib.Tactic

/-! The equality characterization at the fourth moment. -/

public noncomputable section

open SimpleGraph SimpleGraph.Walk Finset
open scoped BigOperators

namespace PathEnergy
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite tree of maximum degree at most two is a path. -/
theorem iso_path_of_tree_degree_le_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsTree) (hdeg : ∀ v, G.degree v ≤ 2) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  have := hG.connected.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ := exists_isPath_forall_isPath_length_le_length G
  have hs (y : V) : y ∈ p.support := by
    by_contra hy
    obtain ⟨w⟩ := hG.connected.preconnected u y
    obtain ⟨d, _, hd₁, hd₂⟩ := w.exists_boundary_dart {x | x ∈ p.support} p.start_mem_support hy
    have hds : d.fst ∈ p.support := hd₁
    have hdo : d.snd ∉ p.support := hd₂
    have hne₁ : d.fst ≠ u := by
      intro he
      have ha : G.Adj d.snd u := he ▸ d.adj.symm
      have hm := hmax _ _ (p.cons ha) (hp.cons hdo)
      simp only [Walk.length_cons] at hm
      omega
    have hne₂ : d.fst ≠ v := by
      intro he
      have ha : G.Adj v d.snd := he ▸ d.adj
      have hm := hmax _ _ (p.concat ha) (hp.concat hdo ha)
      simp only [Walk.length_concat] at hm
      omega
    obtain ⟨k, hk, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hds
    have hk0 : 0 < k := by
      by_contra! hh
      have e : k = 0 := by omega
      exact hne₁ (by simpa [e] using hk.symm)
    have hk1 : k < p.length := by
      by_contra! hh
      have e : k = p.length := by omega
      exact hne₂ (by simpa [e, Walk.getVert_length] using hk.symm)
    let a := p.getVert (k-1)
    let b := p.getVert (k+1)
    have ha : G.Adj d.fst a := by
      have hh := p.adj_getVert_succ (i := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, hk] at hh
      exact hh.symm
    have hb : G.Adj d.fst b := by
      have hh := p.adj_getVert_succ hk1
      rwa [hk] at hh
    have hab : a ≠ b := by
      intro he
      have hh := hp.getVert_injOn (show k-1 ∈ {i | i ≤ p.length} from by simp; omega)
        (show k+1 ∈ {i | i ≤ p.length} from by simp; omega) he
      omega
    have hao : a ≠ d.snd := fun he => hdo (he ▸ p.getVert_mem_support (k-1))
    have hbo : b ≠ d.snd := fun he => hdo (he ▸ p.getVert_mem_support (k+1))
    have hinc : ({a,b,d.snd} : Finset V) ⊆ G.neighborFinset d.fst := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).2 ha
      · exact (G.mem_neighborFinset _ _).2 hb
      · exact (G.mem_neighborFinset _ _).2 d.adj
    have hh := Finset.card_le_card hinc
    rw [G.card_neighborFinset_eq_degree] at hh
    simp [hab, hao, hbo] at hh
    have := hdeg d.fst
    omega
  let e := hp.pathGraphIsoToSubgraph
  let g : p.toSubgraph.verts ≃ V := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective, fun z => ⟨⟨z, (p.mem_verts_toSubgraph).mpr (hs z)⟩, rfl⟩⟩
  let f : Fin (p.length+1) ≃ V := e.toEquiv.trans g
  have hcard : p.length + 1 = Fintype.card V := by
    simpa using Fintype.card_congr f
  let H := (pathGraph (p.length+1)).map f.toEmbedding
  let ef : pathGraph (p.length+1) ≃g H := {
    toEquiv := f
    map_rel_iff' := SimpleGraph.map_adj_apply }
  have hhG : H ≤ G := by
    intro a b hab
    obtain ⟨x, rfl⟩ := f.surjective a
    obtain ⟨y, rfl⟩ := f.surjective b
    have hxy := ef.map_adj_iff.mp hab
    change G.Adj (p.pathGraphHom x) (p.pathGraphHom y)
    exact p.pathGraphHom.map_adj hxy
  have hcon : H.Connected := ((connected_pathGraph_add_one p.length).map ef.toHom f.surjective)
  have hr := (SimpleGraph.isTree_iff_minimal_connected.mp hG).le_of_le hcon hhG
  have hEq : H = G := le_antisymm hhG hr
  have hz : Nonempty (G ≃g pathGraph (p.length+1)) :=
    Eq.mp (congrArg (fun (K : SimpleGraph V) => Nonempty (K ≃g pathGraph (p.length+1))) hEq)
      ⟨ef.symm⟩
  exact hcard ▸ hz

/-- The complete equality characterization at `p = 4`. -/
theorem energy_four_eq_iff_iso_path (G : SimpleGraph V) (hG : G.Connected) :
    energy G 4 = pathEnergy (Fintype.card V) 4 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  refine ⟨?_, energy_eq_of_iso_path G 4⟩
  intro he
  by_cases hn : 2 ≤ Fintype.card V
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    rw [path_energy_four hn] at he
    have hdeg (v : V) : 1 ≤ G.degree v := by
      have hv : v ∈ G.support := by rw [hG.preconnected.support_eq_univ]; trivial
      exact (G.degree_pos_iff_mem_support v).mpr hv
    let L : V → ℝ := fun v => 5 * (G.degree v : ℝ) - 4
    let U : V → ℝ := fun v => (G.degree v : ℝ)^2 + (G.degree v : ℝ)^2 - (G.degree v : ℝ)
    have hpt (v : V) : L v ≤ U v := by
      have h : G.degree v = 1 ∨ 2 ≤ G.degree v := by have := hdeg v; omega
      dsimp [L,U]
      rcases h with h | h
      · norm_num [h]
      · have hr : 2 ≤ (G.degree v : ℝ) := by exact_mod_cast h
        nlinarith [mul_nonneg (show 0 ≤ (G.degree v : ℝ) - 2 by linarith)
          (show 0 ≤ (G.degree v : ℝ) - 1 by linarith)]
    have hhand : (∑ v : V, (G.degree v : ℝ)) = 2 * (Nat.card G.edgeSet : ℝ) := by
      exact_mod_cast (G.sum_degrees_eq_twice_card_edges.trans
        (by rw [edgeFinset_card, Nat.card_eq_fintype_card]))
    have hec : (∑ v : V, L v) = 10 * (Nat.card G.edgeSet : ℝ) - 4 * (Fintype.card V : ℝ) := by
      simp only [L, Finset.sum_sub_distrib, ← Finset.mul_sum, hhand, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
    have hub : (∑ v : V, U v) ≤ 6 * (Fintype.card V : ℝ) - 10 := by
      have h := energy_four_ge_deg G
      rw [he] at h
      exact h
    have hsum : (∑ v : V, L v) ≤ ∑ v : V, U v := Finset.sum_le_sum (fun v _ => hpt v)
    have hnat : Fintype.card V ≤ Nat.card G.edgeSet + 1 :=
      Nat.card_eq_fintype_card (α := V) ▸ hG.card_vert_le_card_edgeSet_add_one
    have hreal : (Fintype.card V : ℝ) ≤ (Nat.card G.edgeSet : ℝ) + 1 := by exact_mod_cast hnat
    have hrev : (Nat.card G.edgeSet : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
      have hh := hsum.trans hub
      rw [hec] at hh
      linarith
    have heqNat : Nat.card G.edgeSet + 1 = Nat.card V := by
      rw [Nat.card_eq_fintype_card (α := V)]
      apply le_antisymm _ hnat
      exact_mod_cast hrev
    have htree := isTree_iff_connected_and_card.mpr ⟨hG, heqNat⟩
    apply iso_path_of_tree_degree_le_two G htree
    intro v
    by_contra! hv
    have hv' : 3 ≤ (G.degree v : ℝ) := by exact_mod_cast (show 3 ≤ G.degree v by omega)
    have hstrict : L v < U v := by
      dsimp [L,U]
      nlinarith [sq_nonneg ((G.degree v : ℝ) - 3)]
    have hlt : (∑ w : V, L w) < ∑ w : V, U w :=
      Finset.sum_lt_sum (fun w _ => hpt w) ⟨v, Finset.mem_univ v, hstrict⟩
    have hh := hlt.trans_le hub
    rw [hec] at hh
    linarith
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivOfCardEq (Fintype.card_fin _).symm
    let ei : G ≃g pathGraph (Fintype.card V) := {
      toEquiv := e
      map_rel_iff' := by
        intro a b
        obtain rfl := hsub.elim a b
        simp }
    exact ⟨ei⟩

end PathEnergy
