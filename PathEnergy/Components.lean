module

public import PathEnergy.BipartiteGram
import Mathlib.Tactic

/-! Additivity of squared adjacency spectral tests over connected components. -/

public noncomputable section
open Matrix SimpleGraph
open scoped BigOperators Polynomial

namespace PathEnergy

private theorem charpoly_blockDiagonal_hermitian {I : Type*} [Fintype I] [DecidableEq I]
    {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (A : ∀ i, Matrix (V i) (V i) ℝ) (hA : ∀ i, (A i).IsHermitian) :
    (blockDiagonal' A).charpoly = ∏ j : Σ i, V i,
      (Polynomial.X - Polynomial.C ((hA j.1).eigenvalues j.2)) := by
  let U (i : I) : Matrix (V i) (V i) ℝ := (hA i).eigenvectorUnitary
  let D (i : I) := diagonal (hA i).eigenvalues
  have hr (i : I) : (U i)ᴴ * U i = 1 :=
    Unitary.coe_star_mul_self (hA i).eigenvectorUnitary
  have hdiag (i : I) : A i = U i * D i * (U i)ᴴ := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp, Matrix.star_eq_conjTranspose]
      using (hA i).spectral_theorem
  have hF : blockDiagonal' A = blockDiagonal' U * blockDiagonal' D * (blockDiagonal' U)ᴴ := by
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
    exact congrArg blockDiagonal' (funext hdiag)
  rw [hF, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, blockDiagonal'_conjTranspose,
    ← blockDiagonal'_mul, show (fun i => (U i)ᴴ * U i) = 1 from funext hr,
    blockDiagonal'_one, Matrix.one_mul]
  simp only [D, blockDiagonal'_diagonal, Matrix.charpoly_diagonal]

/-- A real spectral test of the adjacency eigenvalues adds over connected components. -/
theorem adjacency_spectral_sum_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℝ → ℝ) : by
    classical
    letI := Fintype.ofFinite G.ConnectedComponent
    exact (∑ i, f (adjacencyEigenvalues G i)) =
      ∑ C : G.ConnectedComponent, ∑ i, f (adjacencyEigenvalues C.toSimpleGraph i) := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let A := G.adjMatrix ℝ
  let hA : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  let B (C : G.ConnectedComponent) := C.toSimpleGraph.adjMatrix ℝ
  let hB (C : G.ConnectedComponent) : (B C).IsHermitian := C.toSimpleGraph.isHermitian_adjMatrix ℝ
  let e := G.verticesEquivSigmaConnectedComponent
  have hdiag : reindex e e A = blockDiagonal' B := by
    ext ⟨C,u⟩ ⟨D,v⟩
    by_cases he : C = D
    · subst D
      rw [blockDiagonal'_apply_eq]
      rfl
    · rw [blockDiagonal'_apply_ne _ _ _ he]
      change G.adjMatrix ℝ u.val v.val = 0
      have hno : ¬ G.Adj u.val v.val := by
        intro h
        exact he (((ConnectedComponent.mem_supp_iff C _).mp u.property).symm.trans
          ((ConnectedComponent.sound h.reachable).trans ((ConnectedComponent.mem_supp_iff D _).mp v.property)))
      simp only [SimpleGraph.adjMatrix_apply, ite_eq_right hno]
  have hp : A.charpoly = ∏ j : Σ C : G.ConnectedComponent, C,
      (Polynomial.X - Polynomial.C ((hB j.1).eigenvalues j.2)) := by
    rw [← Matrix.charpoly_reindex e A, hdiag]
    exact charpoly_blockDiagonal_hermitian B hB
  have hsum {W : Type _} [Fintype W] [DecidableEq W] (H : SimpleGraph W) :
      (∑ i, f (adjacencyEigenvalues H i)) = ∑ i, f ((H.isHermitian_adjMatrix ℝ).eigenvalues i) := by
    unfold adjacencyEigenvalues Matrix.IsHermitian.eigenvalues
    let ev : Fin (Fintype.card W) ≃ W := Fintype.equivOfCardEq (Fintype.card_fin _)
    exact (ev.symm.sum_comp (fun i => f ((H.isHermitian_adjMatrix ℝ).eigenvalues₀ i))).symm
  change (∑ i, f (adjacencyEigenvalues G i)) = ∑ C : G.ConnectedComponent,
    ∑ i, f (adjacencyEigenvalues C.toSimpleGraph i)
  rw [hsum G]
  simp_rw [hsum]
  have hr := congrArg (fun P : ℝ[X] => (P.roots.map f).sum) hp
  change (A.charpoly.roots.map f).sum = _ at hr
  rw [hA.roots_charpoly_eq_eigenvalues,
    Polynomial.roots_prod (fun j : Σ C : G.ConnectedComponent, C =>
      Polynomial.X - Polynomial.C ((hB j.1).eigenvalues j.2)) Finset.univ] at hr
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
      RCLike.ofReal_real_eq_id, Function.comp_def, id_eq] at hr
    change (∑ i, f (hA.eigenvalues i)) =
      ∑ j : Σ C : G.ConnectedComponent, C, f ((hB j.1).eigenvalues j.2) at hr
    rw [Fintype.sum_sigma] at hr
    exact hr
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

/-- The full-spectrum integrated resolvent is additive over connected components. -/
theorem adjResolvent_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : ℝ) : by
    classical
    letI := Fintype.ofFinite G.ConnectedComponent
    exact adjResolvent G x = ∑ C : G.ConnectedComponent, adjResolvent C.toSimpleGraph x :=
  adjacency_spectral_sum_components G (fun r => resolventKernel (x * r ^ 2))

/-- The full-spectrum second-order stop-loss is additive over connected components. -/
theorem adjStopLoss_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : ℝ) : by
    classical
    letI := Fintype.ofFinite G.ConnectedComponent
    exact adjStopLoss G t = ∑ C : G.ConnectedComponent, adjStopLoss C.toSimpleGraph t :=
  adjacency_spectral_sum_components G (fun r => stopLoss (r ^ 2) t)

/-- Every component after deleting `v` contains a neighbor of `v`. -/
theorem delete_neighbor_component_surjective {V : Type*} (G : SimpleGraph V)
    (hG : G.Connected) (v : V) : Function.Surjective (fun w : G.neighborSet v =>
      (G.induce {u | u ≠ v}).connectedComponentMk ⟨w.val, w.property.ne.symm⟩) := by
  intro C
  obtain ⟨w, rfl⟩ := C.exists_rep
  obtain ⟨q, hq⟩ := hG.exists_isPath v w.val
  have hnil : ¬q.Nil := Walk.not_nil_of_ne w.property.symm
  have hno : v ∉ q.tail.support := by
    have hq' : (Walk.cons (q.adj_snd hnil) q.tail).IsPath := by
      rw [q.cons_tail_eq hnil]
      exact hq
    exact ((Walk.cons_isPath_iff (q.adj_snd hnil) q.tail).mp hq').2
  have hs : ∀ u ∈ q.tail.support, u ∈ ({u | u ≠ v} : Set V) :=
    fun u hu he => hno (he ▸ hu)
  exact ⟨⟨q.snd, q.adj_snd hnil⟩, ConnectedComponent.sound ⟨q.tail.induce _ hs⟩⟩

/-- A surjection with a triple in one fiber has at least two more domain
points than codomain points. -/
theorem card_add_two_le_of_surjective_triple {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (hf : Function.Surjective f) {a b c : X} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (he₁ : f a = f c) (he₂ : f b = f c) : Fintype.card Y+2 ≤ Fintype.card X := by
  classical
  let S := ({a,b} : Finset X)
  let g (x : {x : X // x ∉ S}) := f x.val
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := hf y
    by_cases hx : x ∈ S
    · have hc : c ∉ S := by simp [S,hac.symm,hbc.symm]
      refine ⟨⟨c,hc⟩, ?_⟩
      have hx' : x = a ∨ x = b := by simpa [S] using hx
      rcases hx' with rfl | rfl
      · exact he₁.symm
      · exact he₂.symm
    · exact ⟨⟨x,hx⟩,rfl⟩
  have h := Fintype.card_le_of_surjective g hsurj
  have hS : S.card = 2 := by simp [S,hab]
  have hcard : Fintype.card {x : X // x ∈ S} = 2 := by rw [Fintype.card_coe, hS]
  have hc := Fintype.card_congr (Equiv.sumCompl fun x : X => x ∈ S)
  rw [Fintype.card_sum, hcard] at hc
  omega

/-- A component containing two different representatives has at least two vertices. -/
theorem component_card_two_of_ne {V : Type*} [Fintype V] (G : SimpleGraph V)
    {x y : V} (hne : x ≠ y) (he : G.connectedComponentMk x = G.connectedComponentMk y) :
    by
      classical
      exact 2 ≤ Fintype.card (G.connectedComponentMk x) := by
  classical
  let C := G.connectedComponentMk x
  let a : C := ⟨x, (ConnectedComponent.mem_supp_iff C x).mpr rfl⟩
  let b : C := ⟨y, (ConnectedComponent.mem_supp_iff C y).mpr he.symm⟩
  have hab : a ≠ b := fun h => hne (congrArg Subtype.val h)
  have h : ({a,b} : Finset C).card ≤ (Finset.univ : Finset C).card :=
    Finset.card_le_card (Finset.subset_univ _)
  simpa [Finset.card_pair hab] using h

/-- If a component different from the one containing a given pair has at
most one vertex, every vertex in that component has no incident edge. -/
theorem not_adj_of_component_card_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : V) (h : by classical exact Fintype.card (G.connectedComponentMk x) ≤ 1)
    (y : V) : ¬ G.Adj x y := by
  classical
  intro hadj
  have hn := component_card_two_of_ne G hadj.ne (ConnectedComponent.sound hadj.reachable)
  omega

/-- Two distinct cycle neighbors of the deleted vertex are still in one component. -/
theorem delete_cycle_neighbor_collision_on_cycle {V : Type*} (G : SimpleGraph V)
    (v : V) (p : G.Walk v v) (hp : p.IsCycle) :
    let H := G.induce {u | u ≠ v}
    let f (w : G.neighborSet v) := H.connectedComponentMk ⟨w.val,w.property.ne.symm⟩
    ∃ a b : G.neighborSet v, a ≠ b ∧ f a = f b ∧ a.val ∈ p.support ∧ b.val ∈ p.support := by
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let f (w : G.neighborSet v) := H.connectedComponentMk ⟨w.val,w.property.ne.symm⟩
  change ∃ a b : G.neighborSet v, a ≠ b ∧ f a = f b ∧ a.val ∈ p.support ∧ b.val ∈ p.support
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hnil : ¬p.tail.Nil := by
    intro h
    have hzero := Walk.length_eq_zero_iff.mpr h
    rw [Walk.length_tail] at hzero
    omega
  let q := p.tail.dropLast
  have hno : v ∉ q.support := by
    have hn := hp.isPath_tail.support_nodup
    rw [← p.tail.support_dropLast_concat hnil, List.nodup_append'] at hn
    exact fun h => hn.2.2 h (List.mem_singleton_self v)
  have hs : ∀ u ∈ q.support, u ∈ ({u | u ≠ v} : Set V) :=
    fun u hu he => hno (he ▸ hu)
  have hn : p.snd ≠ p.tail.penultimate := by
    intro he
    have hq := hp.isPath_tail.dropLast
    change q.IsPath at hq
    have hzero : q.length = 0 := by
      apply hq.getVert_injOn (show q.length ≤ q.length from le_rfl) (show 0 ≤ q.length from Nat.zero_le _)
      simpa only [Walk.getVert_length, Walk.getVert_zero] using he.symm
    simp only [q, Walk.length_dropLast, Walk.length_tail] at hzero
    omega
  let a : G.neighborSet v := ⟨p.snd, p.adj_snd hp.not_nil⟩
  let b : G.neighborSet v := ⟨p.tail.penultimate, (p.tail.adj_penultimate hnil).symm⟩
  have hab : f a = f b := ConnectedComponent.sound ⟨q.induce _ hs⟩
  have hsub : q.support ⊆ p.support := by
    intro x hx
    have ht : x ∈ p.tail.support := by
      rw [← p.tail.support_dropLast_concat hnil]
      exact List.mem_append_left _ hx
    rw [← Walk.cons_support_tail hp.not_nil]
    exact List.mem_cons_of_mem _ ht
  exact ⟨a,b,fun h => hn (congrArg Subtype.val h),hab,
    hsub q.start_mem_support, hsub q.end_mem_support⟩

/-- The support of a cycle with its first vertex removed is connected in
 the graph with that vertex deleted. -/
theorem cycle_support_delete_reachable {V : Type*} (G : SimpleGraph V)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) {x y : V}
    (hx : x ∈ p.support) (hy : y ∈ p.support) (hxv : x ≠ v) (hyv : y ≠ v) :
    (G.induce {u | u ≠ v}).Reachable ⟨x,hxv⟩ ⟨y,hyv⟩ := by
  have hlen := hp.three_le_length
  have hnil : ¬p.tail.Nil := by
    intro h
    have hzero := Walk.length_eq_zero_iff.mpr h
    rw [Walk.length_tail] at hzero
    omega
  let q := p.tail.dropLast
  have heq : v :: (q.support ++ [v]) = p.support := by
    rw [show q.support ++ [v] = p.tail.support from p.tail.support_dropLast_concat hnil]
    exact Walk.cons_support_tail hp.not_nil
  have hno : v ∉ q.support := by
    have hn := hp.isPath_tail.support_nodup
    rw [← p.tail.support_dropLast_concat hnil, List.nodup_append'] at hn
    exact fun h => hn.2.2 h (List.mem_singleton_self v)
  have hm {z : V} (hz : z ∈ p.support) (hzv : z ≠ v) : z ∈ q.support := by
    rw [← heq, List.mem_cons, List.mem_append, List.mem_singleton] at hz
    exact (hz.resolve_left hzv).resolve_right hzv
  let S : Set V := {z | z ∈ q.support}
  have hS : S ≤ {z | z ≠ v} := by
    intro z hz e
    change z ∈ q.support at hz
    exact hno (e ▸ hz)
  have hr := q.connected_induce_support.preconnected ⟨x,hm hx hxv⟩ ⟨y,hm hy hyv⟩
  exact hr.map (G.induceHomOfLE hS).toHom

/-- The cycle-neighbor collision without the support witnesses. -/
theorem delete_cycle_neighbor_collision {V : Type*} (G : SimpleGraph V)
    (v : V) (p : G.Walk v v) (hp : p.IsCycle) :
    let H := G.induce {u | u ≠ v}
    let f (w : G.neighborSet v) := H.connectedComponentMk ⟨w.val,w.property.ne.symm⟩
    ∃ a b : G.neighborSet v, a ≠ b ∧ f a = f b := by
  obtain ⟨a,b,hab,he,_,_⟩ := delete_cycle_neighbor_collision_on_cycle G v p hp
  exact ⟨a,b,hab,he⟩

/-- Deleting a vertex on a cycle leaves strictly fewer components than its degree. -/
theorem card_components_delete_lt_degree_of_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (v : V) (p : G.Walk v v) (hp : p.IsCycle) : by
    classical
    let H := G.induce {u | u ≠ v}
    letI := Fintype.ofFinite H.ConnectedComponent
    exact Fintype.card H.ConnectedComponent < G.degree v := by
  classical
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let f (w : G.neighborSet v) := H.connectedComponentMk ⟨w.val, w.property.ne.symm⟩
  have hf : Function.Surjective f := delete_neighbor_component_surjective G hG v
  obtain ⟨a,b,hn,hab⟩ := delete_cycle_neighbor_collision G v p hp
  have hni : ¬Function.Injective f := fun hi => hn (hi hab)
  change Fintype.card H.ConnectedComponent < G.degree v
  rw [← G.card_neighborSet_eq_degree v]
  exact Fintype.card_lt_of_surjective_not_injective f hf hni

end PathEnergy
