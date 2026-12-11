module

public import PathEnergy.TreeDecomposition
public import PathEnergy.CycleCore
import Mathlib.Tactic

/-! Moving the attachment preserves trees and removes one leaf. -/

public noncomputable section
open SimpleGraph
open scoped BigOperators

namespace PathEnergy

private theorem attach_reachable_to_center {V : Type*} {n : ℕ} (C : SimpleGraph V)
    (p : V → Prop) (k : Fin n) {u v : V ⊕ Fin n}
    (w : (pathAttachment C p k).Walk u v) (x : V) (hu : u = .inl x)
    (hv : v = .inr k) : ∃ y, C.Reachable x y ∧ p y := by
  induction w generalizing x with
  | nil => simp_all
  | cons h w ih =>
    rename_i u' j v'
    subst u'
    cases j with
    | inl y =>
      obtain ⟨z, hz, hp⟩ := ih y rfl hv
      exact ⟨z, (show C.Adj x y from h).reachable.trans hz, hp⟩
    | inr y => exact ⟨x, .rfl, (show p x ∧ y = k from h).1⟩

/-- Changing the attachment vertex on a connected path preserves connectedness. -/
theorem pathAttachment_connected_move {V : Type*} {n : ℕ} (C : SimpleGraph V)
    (p : V → Prop) (k l : Fin n) (hc : (pathAttachment C p k).Connected) :
    (pathAttachment C p l).Connected := by
  let H := pathAttachment C p l
  let i : C →g H := ⟨Sum.inl, fun h => h⟩
  let j : pathGraph n →g H := ⟨Sum.inr, fun h => h⟩
  have h (z : V ⊕ Fin n) : H.Reachable z (.inr l) := by
    rcases z with x | x
    · obtain ⟨w⟩ := hc (.inl x) (.inr k)
      obtain ⟨y,hy,hp⟩ := attach_reachable_to_center C p k w x rfl rfl
      exact (hy.map i).trans (show H.Adj (.inl y) (.inr l) from ⟨hp,rfl⟩).reachable
    · exact ((preconnected_pathGraph n) x l).map j
  letI : Nonempty (V ⊕ Fin n) := ⟨.inr l⟩
  exact Connected.mk (fun u v => (h u).trans (h v).symm)

private theorem pathAttachment_degree_core {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (C : SimpleGraph V) (p : V → Prop) (k : Fin n) (x : V) : by
    classical
    exact (pathAttachment C p k).degree (.inl x) = C.degree x + if p x then 1 else 0 := by
  classical
  have h := degree_eq_sum_if_adj (R := ℕ) (pathAttachment C p k) (Sum.inl x)
  have h' := degree_eq_sum_if_adj (R := ℕ) C x
  change _ = _ at h h'
  simp only [Nat.cast_id] at h h'
  rw [h, h', Fintype.sum_sum_type]
  change (∑ y : V, if C.Adj x y then 1 else 0) + (∑ i : Fin n, @ite ℕ (p x ∧ i = k) (Classical.propDecidable _) 1 0) = _
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [hi]
  · simp

private theorem pathAttachment_degree_path {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (C : SimpleGraph V) (p : V → Prop) (k i : Fin n) : by
    classical
    exact (pathAttachment C p k).degree (.inr i) = (pathGraph n).degree i +
      if i = k then ∑ x : V, if p x then 1 else 0 else 0 := by
  classical
  have h := degree_eq_sum_if_adj (R := ℕ) (pathAttachment C p k) (Sum.inr i)
  have h' := degree_eq_sum_if_adj (R := ℕ) (pathGraph n) i
  simp only [Nat.cast_id] at h h'
  rw [h, h', Fintype.sum_sum_type]
  change (∑ x : V, @ite ℕ (p x ∧ i = k) (Classical.propDecidable _) 1 0) +
    (∑ j : Fin n, @ite ℕ ((pathGraph n).Adj i j) (Classical.propDecidable _) 1 0) = _
  rw [add_comm (∑ x : V, @ite ℕ (p x ∧ i = k) (Classical.propDecidable _) 1 0)]
  have he : (∑ j : Fin n, @ite ℕ ((pathGraph n).Adj i j) (Classical.propDecidable _) 1 0) =
      ∑ j : Fin n, if (pathGraph n).Adj i j then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (pathGraph n).Adj i j <;> simp only [hj, ite_true, ite_false]
  rw [he]
  congr 1
  by_cases hi : i = k <;> simp only [hi, and_true, and_false, ite_true, ite_false, Finset.sum_const_zero]

/-- A new attachment vertex leaves the total number of edges unchanged. -/
theorem pathAttachment_tree_move {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (C : SimpleGraph V) (p : V → Prop) (k l : Fin n) (ht : (pathAttachment C p k).IsTree) :
    (pathAttachment C p l).IsTree := by
  classical
  let G := pathAttachment C p k
  let H := pathAttachment C p l
  have hsum : (∑ x, G.degree x) = ∑ x, H.degree x := by
    simp only [Fintype.sum_sum_type, G,H, pathAttachment_degree_core, pathAttachment_degree_path,
      Finset.sum_add_distrib]
    have he (j : Fin n) : (∑ i : Fin n, if i = j then (∑ x : V, if p x then 1 else 0) else 0) =
        ∑ x : V, if p x then 1 else 0 := by simp
    rw [he k,he l]
  rw [sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges] at hsum
  apply isTree_iff_connected_and_card.mpr
  refine ⟨pathAttachment_connected_move C p k l ht.connected, ?_⟩
  have hn := (isTree_iff_connected_and_card.mp ht).2
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card] at hn ⊢
  have he : G.edgeFinset.card = H.edgeFinset.card := by omega
  exact he ▸ hn

/-- The number of degree-one vertices, invariant under graph isomorphism. -/
@[expose] def leafCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ := by
  classical
  exact ∑ x : V, if G.degree x = 1 then 1 else 0

theorem leafCount_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : leafCount G = leafCount H := by
  classical
  unfold leafCount
  rw [← e.toEquiv.sum_comp (fun x : W => if H.degree x = 1 then (1:ℕ) else 0)]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (fun n : ℕ => if n = 1 then (1:ℕ) else 0) (e.degree_eq x).symm

private theorem path_degree_zero (n : ℕ) : (pathGraph (n+2)).degree 0 = 1 := by
  apply degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨⟨1,by omega⟩, pathGraph_adj.mpr (Or.inl rfl), ?_⟩
  intro j hj
  rw [pathGraph_adj] at hj
  apply Fin.ext
  change j.val = 1
  have h : (0 : Fin (n+2)).val = 0 := rfl
  omega

private theorem path_degree_center_ne_one (a b : ℕ) :
    (pathGraph (a+b+3)).degree (⟨a+1, by omega⟩ : Fin (a+b+3)) ≠ 1 := by
  intro h
  obtain ⟨u,hu,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp h
  let l : Fin (a+b+3) := ⟨a,by omega⟩
  let r : Fin (a+b+3) := ⟨a+2,by omega⟩
  have h₁ := huniq l (pathGraph_adj.mpr (Or.inr rfl))
  have h₂ := huniq r (pathGraph_adj.mpr (Or.inl rfl))
  have he := congrArg Fin.val (h₁.trans h₂.symm)
  change a = a+2 at he
  omega

/-- Attaching the core at the endpoint rather than the center removes
exactly one leaf, provided that the core has an attachment edge. -/
theorem leafCount_pathAttachment_endpoint {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (p : V → Prop) (hp : ∃ x, p x) (a b : ℕ) :
    let n := a+b+3
    let c : Fin n := ⟨a+1, by dsimp [n]; omega⟩
    leafCount (pathAttachment C p (0 : Fin n)) + 1 = leafCount (pathAttachment C p c) := by
  classical
  let n := a+b+3
  let c : Fin n := ⟨a+1,by dsimp [n]; omega⟩
  let e : Fin n := 0
  let d (i : Fin n) := (pathGraph n).degree i
  let m : ℕ := ∑ x : V, if p x then 1 else 0
  have hm : 0 < m := by
    obtain ⟨x,hx⟩ := hp
    have H := Finset.single_le_sum (f := fun x : V => if p x then (1:ℕ) else 0)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ x)
    simpa [m,hx] using H
  have hzero : d e = 1 := path_degree_zero (a+b+1)
  have hc : d c ≠ 1 := path_degree_center_ne_one a b
  have hc' : d c + m ≠ 1 := by
    have hpos : 0 < d c := by
      apply Nat.pos_of_ne_zero
      intro h
      have H := (SimpleGraph.degree_eq_zero (G := pathGraph n) (v := c)).mp h
      have hh : (pathGraph n).Adj c ⟨a,by dsimp [n]; omega⟩ := pathGraph_adj.mpr (Or.inr rfl)
      exact H _ hh
    omega
  have hce : c ≠ e := by intro h; have H := congrArg Fin.val h; change a+1 = 0 at H; omega
  let f (k i : Fin n) : ℕ := if d i + (if i = k then m else 0) = 1 then 1 else 0
  have hdiff (i : Fin n) : f e i + (if i = e then 1 else 0) = f c i := by
    by_cases h : i = e
    · subst i; simp [f, hce.symm, hzero, hm.ne']
    by_cases h' : i = c
    · subst i; simp [f, hce, hc, hc']
    simp [f,h,h']
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ => hdiff i)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  change leafCount (pathAttachment C p e) + 1 = leafCount (pathAttachment C p c)
  simp only [leafCount, Fintype.sum_sum_type, pathAttachment_degree_core, pathAttachment_degree_path]
  change _ + (∑ i, f e i) + 1 = _ + (∑ i, f c i)
  rw [add_assoc, hsum]

universe u

/-- Corollary 4.12: an arbitrary finite tree dominates the path in
second-order stop-loss at every nonnegative threshold. -/
theorem adjStopLoss_path_le_tree {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsTree) {t : ℝ} (ht : 0 ≤ t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  classical
  have H (m : ℕ) : ∀ (W : Type u) [Fintype W] [DecidableEq W] (T : SimpleGraph W),
      T.IsTree → leafCount T = m →
      adjStopLoss (pathGraph (Fintype.card W)) t ≤ adjStopLoss T t := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro W _ _ T hT hleaf
      by_cases hb : ∃ v, 2 < T.degree v
      · obtain ⟨D,a,b,p,s,hp,hps,hs,⟨e⟩⟩ := tree_exists_pathAttachment T hT hb
        let n := a+b+3
        let c : Fin n := ⟨a+1,by dsimp [n]; omega⟩
        let C := T.induce D
        let A := pathAttachment C p c
        let B := pathAttachment C p (0 : Fin n)
        have hA : A.IsTree := e.isTree_iff.mpr hT
        have hB : B.IsTree := pathAttachment_tree_move C p c 0 hA
        have he : leafCount A = m := (leafCount_iso e).trans hleaf
        have hlt : leafCount B < m := by
          have h := leafCount_pathAttachment_endpoint C p hp a b
          change leafCount B + 1 = leafCount A at h
          omega
        have hstop : adjStopLoss B t ≤ adjStopLoss A t :=
          adjStopLoss_pathAttachment_endpoint_le C s p (fun _ _ h => hs h) hps a b t ht
        have hcard : Fintype.card (D ⊕ Fin n) = Fintype.card W := Fintype.card_congr e.toEquiv
        have h := ih _ hlt _ B hB rfl
        rw [hcard] at h
        exact h.trans (hstop.trans_eq (adjStopLoss_iso e t))
      · have hdeg (v : W) : T.degree v ≤ 2 := le_of_not_gt (fun h => hb ⟨v,h⟩)
        obtain ⟨e⟩ := iso_path_of_tree_degree_le_two T hT hdeg
        exact (adjStopLoss_iso e t).ge
  exact H _ V G hG rfl

end PathEnergy
