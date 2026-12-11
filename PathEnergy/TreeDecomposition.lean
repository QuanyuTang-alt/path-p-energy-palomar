module

public import PathEnergy.TreeArmCoordinates
import Mathlib.Tactic

/-! Decompose an arbitrary branching tree into the two arms and the rest. -/

public noncomputable section
open SimpleGraph

namespace PathEnergy

set_option backward.isDefEq.respectTransparency false in
/-- A branching tree is a path with two nonempty arms, attached at their
common vertex to a nonempty collection of neighbors in the remaining forest. -/
theorem tree_exists_pathAttachment {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (hb : ∃ v, 2 < G.degree v) :
    ∃ (D : Set V) (a b : ℕ) (p s : D → Prop),
      (∃ x, p x) ∧ (∀ x, p x → ¬s x) ∧
      (∀ ⦃u v⦄, (G.induce D).Adj u v → (s u ↔ ¬s v)) ∧
      Nonempty (pathAttachment (G.induce D) p (⟨a+1, by omega⟩ : Fin (a+b+3)) ≃g G) := by
  classical
  obtain ⟨r⟩ := hG.connected.nonempty
  obtain ⟨v,u,w,hv,huw,hu,hw,hdu,hdw,hdeep⟩ := exists_deep_branch_two_children G hG r hb
  let H := G.induce {x | x ≠ v}
  let U : {x // x ≠ v} := ⟨u,hu.ne.symm⟩
  let W : {x // x ≠ v} := ⟨w,hw.ne.symm⟩
  let A := H.connectedComponentMk U
  let B := H.connectedComponentMk W
  have hinj {x y : V} (hx : G.Adj v x) (hy : G.Adj v y)
      (he : H.connectedComponentMk ⟨x,hx.ne.symm⟩ = H.connectedComponentMk ⟨y,hy.ne.symm⟩) : x = y := by
    exact congrArg (fun z : G.neighborSet v => z.val)
      (tree_delete_neighbor_component_injective hG v (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)
  have hab : A ≠ B := fun h => huw (hinj hu hw h)
  let D : Set V := {x | ∃ hn : x ≠ v,
    H.connectedComponentMk ⟨x,hn⟩ ≠ A ∧ H.connectedComponentMk ⟨x,hn⟩ ≠ B}
  let p (x : D) := G.Adj v x.val
  let s (x : D) := G.dist v x.val % 2 = 0
  have hs (x y : D) (h : (G.induce D).Adj x y) : s x ↔ ¬s y := by
    have hh := hG.dist_eq_dist_add_one_of_adj v (show G.Adj x.val y.val from h)
    dsimp [s]
    omega
  have hps (x : D) (hx : p x) : ¬s x := by
    have hh : G.dist v x.val = 1 := dist_eq_one_iff_adj.mpr hx
    simp [s,hh]
  have hpn : ∃ x, p x := by
    have Hcard : 2 < (G.neighborFinset v).card := by rwa [card_neighborFinset_eq_degree]
    have hN : ¬ (G.neighborFinset v ⊆ ({u,w} : Finset V)) := by
      intro hsub
      have he := Finset.card_le_card hsub
      rw [Finset.card_pair huw] at he
      omega
    obtain ⟨x,hx,hnot⟩ := Finset.not_subset.mp hN
    have hx' : G.Adj v x := (G.mem_neighborFinset _ _).mp hx
    have hnot' : x ≠ u ∧ x ≠ w := by simpa using hnot
    exact ⟨⟨x, hx'.ne.symm,
      fun he => hnot'.1 (hinj hx' hu he),
      fun he => hnot'.2 (hinj hx' hw he)⟩, hx'⟩
  obtain ⟨a,eA,heA⟩ := tree_child_component_path G hG r v u hu hdu hdeep
  obtain ⟨b,eB,heB⟩ := tree_child_component_path G hG r v w hw hdw hdeep
  let D' := D ⊕ (A ⊕ (Unit ⊕ B))
  let f : D' → V := fun x => match x with
    | .inl x => x.val
    | .inr (.inl x) => x.val.val
    | .inr (.inr (.inl _)) => v
    | .inr (.inr (.inr x)) => x.val.val
  have hA (x : A) : H.connectedComponentMk x.val = A := (ConnectedComponent.mem_supp_iff A _).mp x.property
  have hB (x : B) : H.connectedComponentMk x.val = B := (ConnectedComponent.mem_supp_iff B _).mp x.property
  have hDA (x : D) (y : A) : x.val ≠ y.val.val := by
    intro he
    obtain ⟨h₀,h₁,_⟩ := x.property
    exact h₁ ((congrArg H.connectedComponentMk (show (⟨x.val,h₀⟩ : {x // x ≠ v}) = y.val from Subtype.ext he)).trans (hA y))
  have hDB (x : D) (y : B) : x.val ≠ y.val.val := by
    intro he
    obtain ⟨h₀,_,h₁⟩ := x.property
    exact h₁ ((congrArg H.connectedComponentMk (show (⟨x.val,h₀⟩ : {x // x ≠ v}) = y.val from Subtype.ext he)).trans (hB y))
  have hAB (x : A) (y : B) : x.val.val ≠ y.val.val := by
    intro he
    exact hab ((hA x).symm.trans ((congrArg H.connectedComponentMk (Subtype.ext he)).trans (hB y)))
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      rcases x with x | (x | (⟨⟩ | x)) <;> rcases y with y | (y | (⟨⟩ | y))
      all_goals dsimp only [f] at h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (hDA x y h).elim
      · exact (x.property.choose h).elim
      · exact (hDB x y h).elim
      · exact (hDA y x h.symm).elim
      · exact congrArg (fun z : A => (Sum.inr (Sum.inl z) : D')) (Subtype.ext (Subtype.ext h))
      · exact (x.val.property h).elim
      · exact (hAB x y h).elim
      · exact (y.property.choose h.symm).elim
      · exact (y.val.property h.symm).elim
      · rfl
      · exact (y.val.property h.symm).elim
      · exact (hDB y x h.symm).elim
      · exact (hAB y x h.symm).elim
      · exact (x.val.property h).elim
      · exact congrArg (fun z : B => (Sum.inr (Sum.inr (Sum.inr z)) : D')) (Subtype.ext (Subtype.ext h))
    · intro x
      by_cases hx : x = v
      · exact ⟨.inr (.inr (.inl ())),hx.symm⟩
      let x' : {x // x ≠ v} := ⟨x,hx⟩
      by_cases h₁ : H.connectedComponentMk x' = A
      · exact ⟨.inr (.inl ⟨x',(ConnectedComponent.mem_supp_iff A _).mpr h₁⟩),rfl⟩
      by_cases h₂ : H.connectedComponentMk x' = B
      · exact ⟨.inr (.inr (.inr ⟨x',(ConnectedComponent.mem_supp_iff B _).mpr h₂⟩)),rfl⟩
      exact ⟨.inl ⟨x,hx,h₁,h₂⟩,rfl⟩
  let E : D' ≃ V := Equiv.ofBijective f hf
  let F := Equiv.sumCongr (Equiv.refl D)
    ((Equiv.sumCongr eA.toEquiv (Equiv.sumCongr (Equiv.refl Unit) eB.toEquiv)).trans (armCoordinates a b))
  let c : Fin (a+b+3) := ⟨a+1, by omega⟩
  have hDA' (x : D) (y : A) : ¬G.Adj x.val y.val.val := by
    intro hh
    obtain ⟨h₀,h₁,_⟩ := x.property
    exact h₁ ((ConnectedComponent.sound (show H.Adj ⟨x.val,h₀⟩ y.val from hh).reachable).trans (hA y))
  have hDB' (x : D) (y : B) : ¬G.Adj x.val y.val.val := by
    intro hh
    obtain ⟨h₀,_,h₁⟩ := x.property
    exact h₁ ((ConnectedComponent.sound (show H.Adj ⟨x.val,h₀⟩ y.val from hh).reachable).trans (hB y))
  have hAB' (x : A) (y : B) : ¬G.Adj x.val.val y.val.val := by
    intro hh
    exact hab ((hA x).symm.trans ((ConnectedComponent.sound (show H.Adj x.val y.val from hh).reachable).trans (hB y)))
  have hAu (x : A) : G.Adj v x.val.val ↔ eA x = 0 := by
    let u₀ : A := ⟨U, (ConnectedComponent.mem_supp_iff A U).mpr rfl⟩
    have h0 : eA u₀ = 0 := heA
    rw [← h0]
    constructor
    · intro hh
      have he : x.val.val = u := hinj hh hu (hA x)
      exact congrArg (fun z : A => eA z) (Subtype.ext (Subtype.ext he))
    · intro he
      have hh : x = u₀ := eA.injective he
      subst x
      exact hu
  have hBw (x : B) : G.Adj v x.val.val ↔ eB x = 0 := by
    let w₀ : B := ⟨W, (ConnectedComponent.mem_supp_iff B W).mpr rfl⟩
    have h0 : eB w₀ = 0 := heB
    rw [← h0]
    constructor
    · intro hh
      have he : x.val.val = w := hinj hh hw (hB x)
      exact congrArg (fun z : B => eB z) (Subtype.ext (Subtype.ext he))
    · intro he
      have hh : x = w₀ := eB.injective he
      subst x
      exact hw
  have F₀ (x : D) : F (.inl x) = .inl x := rfl
  have F₁ (x : A) : F (.inr (.inl x)) = .inr (armCoordinates a b (.inl (eA x))) := rfl
  have F₂ (x : Unit) : F (.inr (.inr (.inl x))) = .inr (armCoordinates a b (.inr (.inl ()))) := by
    cases x; rfl
  have F₃ (x : B) : F (.inr (.inr (.inr x))) = .inr (armCoordinates a b (.inr (.inr (eB x)))) := rfl
  have hF (x y : D') : (pathAttachment (G.induce D) p c).Adj (F x) (F y) ↔ G.Adj (f x) (f y) := by
    rcases x with x | (x | (x | x)) <;> rcases y with y | (y | (y | y))
    all_goals simp only [F₀,F₁,F₂,F₃,f,pathAttachment]
    · rfl
    · have he := armCoordinates_left a b (eA y)
      have hh : armCoordinates a b (.inl (eA y)) ≠ c := by
        intro eq; have H := congrArg Fin.val eq; change _ = a+1 at H; omega
      simp [hh, hDA' x y]
    · have he : armCoordinates a b (.inr (.inl ())) = c := Fin.ext (armCoordinates_center _ _)
      rw [he]
      exact ⟨fun h => h.1.symm, fun h => ⟨h.symm,rfl⟩⟩
    · have he := armCoordinates_right a b (eB y)
      have hh : armCoordinates a b (.inr (.inr (eB y))) ≠ c := by
        intro eq; have H := congrArg Fin.val eq; change _ = a+1 at H; omega
      simp [hh, hDB' x y]
    · have he := armCoordinates_left a b (eA x)
      have hh : armCoordinates a b (.inl (eA x)) ≠ c := by
        intro eq; have H := congrArg Fin.val eq; change _ = a+1 at H; omega
      have hn : ¬G.Adj x.val.val y.val := fun h => hDA' y x h.symm
      simp [hh, hn]
    · rw [← show A.toSimpleGraph.Adj x y ↔ G.Adj x.val.val y.val.val from Iff.rfl,
        ← eA.map_adj_iff]
      simp only [pathGraph_adj, armCoordinates_left]
      have h₀ := (eA x).isLt
      have h₁ := (eA y).isLt
      omega
    · rw [show G.Adj x.val.val v ↔ G.Adj v x.val.val from ⟨Adj.symm, Adj.symm⟩, hAu]
      simp only [pathGraph_adj, armCoordinates_left, armCoordinates_center, Fin.ext_iff, Fin.val_zero]
      omega
    · simp only [pathGraph_adj, armCoordinates_left, armCoordinates_right]
      exact iff_of_false (by omega) (hAB' x y)
    · have he : armCoordinates a b (.inr (.inl ())) = c := Fin.ext (armCoordinates_center _ _)
      simp [he, p]
    · rw [hAu]
      simp only [pathGraph_adj, armCoordinates_left, armCoordinates_center, Fin.ext_iff, Fin.val_zero]
      omega
    · exact iff_of_false (by simp) (by simp)
    · rw [hBw]
      simp only [pathGraph_adj, armCoordinates_right, armCoordinates_center, Fin.ext_iff, Fin.val_zero]
      omega
    · have he := armCoordinates_right a b (eB x)
      have hh : armCoordinates a b (.inr (.inr (eB x))) ≠ c := by
        intro eq; have H := congrArg Fin.val eq; change _ = a+1 at H; omega
      have hn : ¬G.Adj x.val.val y.val := fun h => hDB' y x h.symm
      simp [hh, hn]
    · simp only [pathGraph_adj, armCoordinates_left, armCoordinates_right]
      exact iff_of_false (by omega) (fun h => hAB' y x h.symm)
    · rw [show G.Adj x.val.val v ↔ G.Adj v x.val.val from ⟨Adj.symm, Adj.symm⟩, hBw]
      simp only [pathGraph_adj, armCoordinates_right, armCoordinates_center, Fin.ext_iff, Fin.val_zero]
      omega
    · rw [← show B.toSimpleGraph.Adj x y ↔ G.Adj x.val.val y.val.val from Iff.rfl,
        ← eB.map_adj_iff]
      simp only [pathGraph_adj, armCoordinates_right]
      omega
  refine ⟨D,a,b,p,s,hpn,hps,fun _ _ h => hs _ _ h,⟨?_⟩⟩
  exact ⟨F.symm.trans E, by
    intro x y
    obtain ⟨x,rfl⟩ := F.surjective x
    obtain ⟨y,rfl⟩ := F.surjective y
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, E, Equiv.ofBijective_apply] using (hF x y).symm⟩

end PathEnergy
