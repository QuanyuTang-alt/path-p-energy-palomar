module

public import PathEnergy.TreeAttachment
import Mathlib.Tactic

/-! Rooted structure of a tree needed to find the two arms of a shift. -/

public noncomputable section
open SimpleGraph SimpleGraph.Walk Finset

namespace PathEnergy

/-- A simple path in a tree is a shortest path. -/
theorem tree_path_length_eq_dist {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq, hl⟩ := hG.connected.exists_path_of_dist u v
  have h : p = q := congrArg Subtype.val ((hG.isAcyclic.subsingleton_path u v).elim
    (⟨p,hp⟩ : G.Path u v) ⟨q,hq⟩)
  exact h ▸ hl

/-- The vertex at position `j` of a path in a tree is at distance `j`
from its start, as long as the index is within the path. -/
theorem tree_dist_getVert {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) {j : ℕ} (hj : j ≤ p.length) :
    G.dist u (p.getVert j) = j := by
  rw [← tree_path_length_eq_dist hG (hp.take j), Walk.take_length, min_eq_left hj]

/-- A vertex in a rooted tree has at most one neighbor one level closer to
the root. This includes the case in which the vertex itself is the root. -/
theorem tree_lower_neighbor_unique {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) {v u w : V} (hu : G.Adj u v) (hw : G.Adj w v)
    (hdu : G.dist r u + 1 = G.dist r v) (hdw : G.dist r w + 1 = G.dist r v) : u = w := by
  obtain ⟨p, hp, hp'⟩ := hG.connected.exists_path_of_dist r u
  obtain ⟨q, hq, hq'⟩ := hG.connected.exists_path_of_dist r w
  have hn {z : V} {p' : G.Walk r z} (hp'' : p'.IsPath)
      (hd : G.dist r z + 1 = G.dist r v) : v ∉ p'.support := by
    intro h
    obtain ⟨j, hj, hj'⟩ := Walk.mem_support_iff_exists_getVert.mp h
    have he := tree_dist_getVert hG hp'' hj'
    rw [hj] at he
    have hf := tree_path_length_eq_dist hG hp''
    omega
  have he : p.concat hu = q.concat hw := congrArg Subtype.val
    ((hG.isAcyclic.subsingleton_path r v).elim
      (⟨_, hp.concat (hn hp hdu) hu⟩ : G.Path r v) ⟨_, hq.concat (hn hq hdw) hw⟩)
  simpa using congrArg Walk.penultimate he

/-- If a finite tree has a branching vertex, choose one farthest from a
root. It has two distinct children, and no vertex at greater depth branches. -/
theorem exists_deep_branch_two_children {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (r : V)
    (hb : ∃ v, 2 < G.degree v) :
    ∃ v u w, 2 < G.degree v ∧ u ≠ w ∧ G.Adj v u ∧ G.Adj v w ∧
      G.dist r u = G.dist r v + 1 ∧ G.dist r w = G.dist r v + 1 ∧
      ∀ x, G.dist r v < G.dist r x → G.degree x ≤ 2 := by
  let s := Finset.univ.filter (fun v => 2 < G.degree v)
  have hs : s.Nonempty := by
    obtain ⟨x,hx⟩ := hb
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image s (G.dist r) hs
  have hv' : 2 < G.degree v := (Finset.mem_filter.mp hv).2
  let N := G.neighborFinset v
  let C := N.filter (fun u => G.dist r u = G.dist r v + 1)
  let P := N.filter (fun u => ¬G.dist r u = G.dist r v + 1)
  have hP : P.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu w hw
    have hu' := Finset.mem_filter.mp hu
    have hw' := Finset.mem_filter.mp hw
    have eu := hG.dist_eq_dist_add_one_of_adj r (G.mem_neighborFinset v u |>.mp hu'.1)
    have ew := hG.dist_eq_dist_add_one_of_adj r (G.mem_neighborFinset v w |>.mp hw'.1)
    exact tree_lower_neighbor_unique hG r ((G.mem_neighborFinset v u |>.mp hu'.1).symm)
      ((G.mem_neighborFinset v w |>.mp hw'.1).symm) (by omega) (by omega)
  have hc : C.card + P.card = G.degree v := by
    exact (Finset.card_filter_add_card_filter_not (s := N) _).trans (G.card_neighborFinset_eq_degree v)
  have hc' : 1 < C.card := by omega
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hc'
  have hu' := Finset.mem_filter.mp hu
  have hw' := Finset.mem_filter.mp hw
  refine ⟨v,u,w,hv',huw,G.mem_neighborFinset v u |>.mp hu'.1,
    G.mem_neighborFinset v w |>.mp hw'.1,hu'.2,hw'.2,?_⟩
  intro x hx
  by_contra! he
  exact hx.not_ge (hvmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))

/-- After a path in a rooted tree takes an outward edge, all subsequent
edges on that simple path also go outward. -/
theorem tree_dist_getVert_of_outward {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) {v w : V} {p : G.Walk v w} (hp : p.IsPath)
    (hfirst : G.dist r p.snd = G.dist r v + 1) (j : ℕ) (hj : j ≤ p.length) :
    G.dist r (p.getVert j) = G.dist r v + j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => exact hfirst
  | more j ih₀ ih₁ =>
    have h₀ := ih₀ (by omega)
    have h₁ := ih₁ (by omega)
    have h₀₁ := p.adj_getVert_succ (i := j) (by omega)
    have h₁₂ := p.adj_getVert_succ (i := j+1) (by omega)
    have hd := hG.dist_eq_dist_add_one_of_adj r h₁₂
    rcases hd with hd | hd
    · exfalso
      have he := tree_lower_neighbor_unique hG r h₀₁ h₁₂.symm (by omega) (by omega)
      have hj' := hp.getVert_injOn (show j ∈ {i | i ≤ p.length} by simp; omega)
        (show j+1+1 ∈ {i | i ≤ p.length} by simp; omega) he
      omega
    · change G.dist r (p.getVert (j+1+1)) = _
      omega

/-- Each component reached by a child after deleting its parent lies strictly
farther from the original root than the deleted parent. -/
theorem tree_child_component_depth {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) {v u : V} (hu : G.Adj v u) (hd : G.dist r u = G.dist r v + 1)
    (x : {w : V // w ≠ v})
    (hx : (G.induce {w | w ≠ v}).connectedComponentMk x =
      (G.induce {w | w ≠ v}).connectedComponentMk ⟨u,hu.ne.symm⟩) :
    G.dist r v < G.dist r x.val := by
  let T := {w : V | w ≠ v}
  let H := G.induce T
  let u' : T := ⟨u,hu.ne.symm⟩
  have hreach : H.Reachable u' x := ConnectedComponent.exact hx.symm
  obtain ⟨p,hp,_⟩ := hreach.exists_path_of_dist
  let q := p.map (Embedding.induce T).toHom
  have hq : q.IsPath := hp.map Subtype.val_injective
  have hn : v ∉ q.support := by
    rw [show q.support = p.support.map Subtype.val from p.support_map _]
    rintro hv
    obtain ⟨z,_,hz⟩ := List.mem_map.mp hv
    exact z.property hz
  let Q := q.cons hu
  have hQ : Q.IsPath := hq.cons hn
  have h₁ : G.dist r Q.snd = G.dist r v+1 := by
    rw [show Q.snd = u from Walk.snd_cons q hu]
    exact hd
  have h₂ := tree_dist_getVert_of_outward hG r hQ h₁ Q.length le_rfl
  rw [Walk.getVert_length] at h₂
  have hlen : 0 < Q.length := Walk.not_nil_iff_lt_length.mp Walk.not_nil_cons
  change G.dist r x.val = G.dist r v + Q.length at h₂
  omega

/-- Different neighbors of a removed vertex in a tree belong to distinct
components of the remaining graph. -/
theorem tree_delete_neighbor_component_injective {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (v : V) : Function.Injective (fun u : G.neighborSet v =>
      (G.induce {w | w ≠ v}).connectedComponentMk ⟨u.val,u.property.ne.symm⟩) := by
  intro u w he
  apply Subtype.ext
  let T := {x : V | x ≠ v}
  let u' : T := ⟨u.val,u.property.ne.symm⟩
  let w' : T := ⟨w.val,w.property.ne.symm⟩
  have hreach : (G.induce T).Reachable u' w' := ConnectedComponent.exact he
  obtain ⟨p,hp,_⟩ := hreach.exists_path_of_dist
  let q := p.map (Embedding.induce T).toHom
  have hq : q.IsPath := hp.map Subtype.val_injective
  have hn : v ∉ q.support := by
    rw [show q.support = p.support.map Subtype.val from p.support_map _]
    intro hv
    obtain ⟨z,_,hz⟩ := List.mem_map.mp hv
    exact z.property hz
  have ha : (q.cons u.property).IsPath := hq.cons hn
  have hb : (Walk.cons w.property Walk.nil).IsPath := Walk.IsPath.nil.cons (by simpa using w.property.ne)
  have hh := congrArg Subtype.val ((hG.isAcyclic.subsingleton_path v w.val).elim ⟨_,ha⟩ ⟨_,hb⟩)
  calc
    u.val = (q.cons u.property).snd := (Walk.snd_cons q u.property).symm
    _ = (Walk.cons w.property Walk.nil).snd := congrArg (fun p : G.Walk v w.val => p.snd) hh
    _ = w.val := Walk.snd_cons Walk.nil w.property

set_option backward.isDefEq.respectTransparency false in
/-- The child of a deepest branching vertex is an endpoint of its path component. -/
theorem tree_child_component_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (r v u : V) (hu : G.Adj v u) (hd : G.dist r u = G.dist r v + 1)
    (hdeg : ∀ x, G.dist r v < G.dist r x → G.degree x ≤ 2) : by
    classical
    let H := G.induce {w | w ≠ v}
    let u' : {w : V // w ≠ v} := ⟨u,hu.ne.symm⟩
    let C := H.connectedComponentMk u'
    exact ∃ n : ℕ, ∃ e : C.toSimpleGraph ≃g pathGraph (n+1),
      e ⟨u', (ConnectedComponent.mem_supp_iff C u').mpr rfl⟩ = 0 := by
  classical
  let H := G.induce {w | w ≠ v}
  let u' : {w : V // w ≠ v} := ⟨u,hu.ne.symm⟩
  let C := H.connectedComponentMk u'
  let U := C.toSimpleGraph
  let y : C := ⟨u', (ConnectedComponent.mem_supp_iff C u').mpr rfl⟩
  let f : C ↪ V := ⟨fun x => x.val.val, Subtype.val_injective.comp Subtype.val_injective⟩
  have hU : U.IsTree := (hG.isAcyclic.induce _).isTree_connectedComponent C
  have hb (x : C) : U.degree x ≤ G.degree (f x) := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_le_of_injective (fun z : U.neighborSet x =>
      (⟨f z.val, z.property⟩ : G.neighborSet (f x))) fun _ _ hh =>
        Subtype.ext (f.injective (congrArg (fun z : G.neighborSet (f x) => z.val) hh))
  have hdeg' (x : C) : U.degree x ≤ 2 :=
    (hb x).trans (hdeg _ (tree_child_component_depth hG r hu hd x.val
      ((ConnectedComponent.mem_supp_iff C x.val).mp x.property)))
  have hy : U.degree y ≤ 1 := by
    let g : Option (U.neighborSet y) → G.neighborSet u := fun z => match z with
      | none => ⟨v,hu.symm⟩
      | some x => ⟨f x.val,x.property⟩
    have hg : Function.Injective g := by
      intro a b h
      have he := congrArg Subtype.val h
      cases a with
      | none => cases b with
        | none => rfl
        | some x => exact (x.val.val.property he.symm).elim
      | some x => cases b with
        | none => exact (x.val.val.property he).elim
        | some z => exact congrArg some (Subtype.ext (f.injective he))
    have h := Fintype.card_le_of_injective g hg
    rw [Fintype.card_option, card_neighborSet_eq_degree, card_neighborSet_eq_degree] at h
    have hu' := hdeg u (by omega)
    omega
  obtain ⟨e⟩ := iso_path_of_tree_degree_le_two U hU hdeg'
  have hn : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨y⟩
  let n := Fintype.card C - 1
  have hcard : Fintype.card C = n+1 := (Nat.sub_add_cancel hn).symm
  let e' : U ≃g pathGraph (n+1) := hcard ▸ e
  let j := e' y
  have hj : (pathGraph (n+1)).degree j ≤ 1 := (e'.degree_eq y).trans_le hy
  have hend : j = 0 ∨ j = Fin.last n := by
    by_contra! he
    have hj0 : 0 < j.val := by
      by_contra! hh
      exact he.1 (Fin.ext (Nat.eq_zero_of_le_zero hh))
    have hjn : j.val < n := by
      have hh := j.isLt
      by_contra! h
      exact he.2 (Fin.ext (by simp; omega))
    let l : Fin (n+1) := ⟨j.val-1, by omega⟩
    let r : Fin (n+1) := ⟨j.val+1, by omega⟩
    have hl : (pathGraph (n+1)).Adj j l := pathGraph_adj.mpr (Or.inr (by dsimp [l]; omega))
    have hr : (pathGraph (n+1)).Adj j r := pathGraph_adj.mpr (Or.inl rfl)
    have hne : l ≠ r := by intro hh; have hh' := congrArg Fin.val hh; dsimp [l,r] at hh'; omega
    have hh : ({l,r} : Finset _).card ≤ ((pathGraph (n+1)).neighborFinset j).card :=
      Finset.card_le_card (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (mem_neighborFinset _ _ _).mpr hl
        · exact (mem_neighborFinset _ _ _).mpr hr)
    rw [Finset.card_pair hne, card_neighborFinset_eq_degree] at hh
    omega
  rcases hend with h | h
  · exact ⟨n,e',h⟩
  · let rev : pathGraph (n+1) ≃g pathGraph (n+1) :=
      ⟨Fin.revPerm, by
        intro i j
        simp only [Fin.revPerm_apply, pathGraph_adj]
        have hi := i.isLt
        have hj := j.isLt
        change ((n+1)-(i.val+1))+1 = (n+1)-(j.val+1) ∨
          ((n+1)-(j.val+1))+1 = (n+1)-(i.val+1) ↔ _
        omega⟩
    refine ⟨n,e'.trans rev,?_⟩
    change (e' y).rev = 0
    rw [show e' y = Fin.last n from h, Fin.rev_last]

end PathEnergy
