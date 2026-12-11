module

public import PathEnergy.CycleCore
public import PathEnergy.EndpointEnvelope
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! Incidence data for the support-neighbor deletion in a sparse sun. -/

public noncomputable section

open SimpleGraph
open scoped BigOperators

namespace PathEnergy

private theorem card_neighbors_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v a b : V} (hab : a ≠ b)
    (h : ∀ w, G.Adj v w ↔ w = a ∨ w = b) : Nat.card (G.neighborSet v) = 2 := by
  classical
  have he : G.neighborFinset v = {a,b} := by
    ext w
    rw [G.mem_neighborFinset, h]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, SimpleGraph.degree, he,
    Finset.card_pair hab]

private theorem card_neighbors_triple {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ w, G.Adj v w ↔ w = a ∨ w = b ∨ w = c) : Nat.card (G.neighborSet v) = 3 := by
  classical
  have he : G.neighborFinset v = {a,b,c} := by
    ext w
    rw [G.mem_neighborFinset, h]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, SimpleGraph.degree, he,
    Finset.card_insert_of_notMem (by simp [hab,hac]), Finset.card_pair hbc]

private theorem deleted_neighbors_two_le {V : Type*} [Finite V]
    (G : SimpleGraph V) {v w a b : V} (ha : G.Adj w a) (hb : G.Adj w b)
    (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v) :
    2 ≤ Nat.card {u : G.neighborSet w // u.val ≠ v} := by
  let A : {u : G.neighborSet w // u.val ≠ v} := ⟨⟨a,ha⟩,hav⟩
  let B : {u : G.neighborSet w // u.val ≠ v} := ⟨⟨b,hb⟩,hbv⟩
  have hne : A ≠ B := fun h => hab (congrArg (fun u => u.val.val) h)
  have : Nontrivial {u : G.neighborSet w // u.val ≠ v} := ⟨A,B,hne⟩
  exact Finite.one_lt_card

/-- The sum of neighbor degrees of a core vertex is bounded by five when
its core neighbors have degree at most three, at most one has degree three,
and an attached leaf precludes either degree-three core neighbor. -/
private theorem sun_neighbor_degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) [DecidablePred (· ∈ S)]
    (hcore : ∀ x : S, Nat.card ((G.induce S).neighborSet x) = 2)
    (hoff : ∀ x, x ∉ S → ∃ y ∈ S, G.Adj x y ∧ ∀ z, G.Adj x z → z = y)
    (hsparse : ∀ {x y z}, x ∈ S → y ∉ S → z ∉ S → G.Adj x y → G.Adj x z → y = z)
    (hsep : ∀ {a b l k}, a ∈ S → b ∈ S → a ≠ b → l ∉ S → k ∉ S →
      G.Adj a l → G.Adj b k → ¬G.Adj a b ∧ ¬∃ x ∈ S, G.Adj x a ∧ G.Adj x b)
    (x : V) : by classical exact (∑ y : V, if G.Adj x y then (G.degree y : ℝ) else 0) ≤ 5 := by
  classical
  have hs (a : V) (ha : a ∈ S) : ∃ p q : V, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
      ∀ y, y ∈ S → (G.Adj a y ↔ y = p ∨ y = q) := by
    let K := G.induce S
    let aa : S := ⟨a,ha⟩
    have h2 : (K.neighborFinset aa).card = 2 := by
      change K.degree aa = 2
      rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
      exact hcore aa
    obtain ⟨p,q,hpq,he⟩ := Finset.card_eq_two.mp h2
    refine ⟨p.val,q.val,p.property,q.property,fun h => hpq (Subtype.ext h),?_⟩
    intro y hy
    have hh := (K.mem_neighborFinset aa ⟨y,hy⟩).symm
    rw [he,Finset.mem_insert,Finset.mem_singleton] at hh
    exact hh.trans (or_congr Subtype.ext_iff Subtype.ext_iff)
  have hdegree (a : V) (ha : a ∈ S) :
      G.degree a = if ∃ l, l ∉ S ∧ G.Adj a l then 3 else 2 := by
    obtain ⟨p,q,hp,hq,hpq,h⟩ := hs a ha
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    split
    · next H =>
      obtain ⟨l,hl,hal⟩ := H
      have hpl : p ≠ l := fun e => hl (e ▸ hp)
      have hql : q ≠ l := fun e => hl (e ▸ hq)
      apply card_neighbors_triple G hpq hpl hql
      intro w
      by_cases hw : w ∈ S
      · have hwl : w ≠ l := fun e => hl (e ▸ hw)
        simpa only [hwl,or_false] using h w hw
      · have hwp : w ≠ p := fun e => hw (e.symm ▸ hp)
        have hwq : w ≠ q := fun e => hw (e.symm ▸ hq)
        simp only [hwp,hwq,false_or]
        exact ⟨fun h' => hsparse ha hw hl h' hal, fun e => e.symm ▸ hal⟩
    · next H =>
      apply card_neighbors_pair G hpq
      intro w
      by_cases hw : w ∈ S
      · exact h w hw
      · constructor
        · exact fun h' => (H ⟨w,hw,h'⟩).elim
        · rintro (rfl | rfl)
          · exact (hw hp).elim
          · exact (hw hq).elim
  have hleaf (a : V) (ha : a ∉ S) : G.degree a = 1 := by
    obtain ⟨b,_,hab,hu⟩ := hoff a ha
    exact degree_eq_one_iff_existsUnique_adj.mpr ⟨b,hab,hu⟩
  have sum_eq : (∑ y : V, if G.Adj x y then (G.degree y : ℝ) else 0) =
      ∑ y ∈ G.neighborFinset x, (G.degree y : ℝ) := by
    simp [SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter]
  rw [sum_eq]
  by_cases hx : x ∈ S
  · obtain ⟨p,q,hp,hq,hpq,h⟩ := hs x hx
    have hxp : G.Adj x p := (h p hp).2 (Or.inl rfl)
    have hxq : G.Adj x q := (h q hq).2 (Or.inr rfl)
    by_cases H : ∃ l, l ∉ S ∧ G.Adj x l
    · obtain ⟨l,hl,hxl⟩ := H
      have hpl : p ≠ l := fun e => hl (e ▸ hp)
      have hql : q ≠ l := fun e => hl (e ▸ hq)
      have hn : G.neighborFinset x = {p,q,l} := by
        ext y
        simp only [G.mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton]
        by_cases hy : y ∈ S
        · have hyl : y ≠ l := fun e => hl (e ▸ hy)
          simpa only [hyl,or_false] using h y hy
        · simp only [show y ≠ p from fun e => hy (e.symm ▸ hp),
            show y ≠ q from fun e => hy (e.symm ▸ hq),false_or]
          exact ⟨fun H' => hsparse hx hy hl H' hxl,fun e => e.symm ▸ hxl⟩
      have hnot (y : V) (hy : y ∈ S) (hxy : G.Adj x y) : ¬∃ k, k ∉ S ∧ G.Adj y k := by
        rintro ⟨k,hk,hyk⟩
        exact (hsep hx hy hxy.ne hl hk hxl hyk).1 hxy
      rw [hn,Finset.sum_insert (by simp [hpq,hpl]),Finset.sum_pair hql,
        hdegree p hp, hdegree q hq, if_neg (hnot p hp hxp), if_neg (hnot q hq hxq), hleaf l hl]
      norm_num
    · have hn : G.neighborFinset x = {p,q} := by
        ext y
        simp only [G.mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton]
        by_cases hy : y ∈ S
        · exact h y hy
        · have ha : ¬G.Adj x y := fun k => H ⟨y,hy,k⟩
          simp [ha,show y ≠ p from fun e => hy (e.symm ▸ hp),
            show y ≠ q from fun e => hy (e.symm ▸ hq)]
      rw [hn,Finset.sum_pair hpq,hdegree p hp,hdegree q hq]
      split_ifs with P Q R
      · obtain ⟨l,hl,hpl⟩ := P
        obtain ⟨k,hk,hqk⟩ := Q
        exact ((hsep hp hq hpq hl hk hpl hqk).2 ⟨x,hx,hxp,hxq⟩).elim
      all_goals norm_num
  · obtain ⟨y,hy,hxy,hu⟩ := hoff x hx
    have hn : G.neighborFinset x = {y} := by
      ext w
      rw [G.mem_neighborFinset,Finset.mem_singleton]
      exact ⟨hu w,fun e => e.symm ▸ hxy⟩
    rw [hn,Finset.sum_singleton,hdegree y hy,if_pos ⟨x,hx,hxy.symm⟩]
    norm_num

private theorem cycleGraph_adj_nat {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ i.val+1 = j.val ∨ j.val+1 = i.val ∨
      (i.val=0 ∧ j.val+1=n) ∨ (j.val=0 ∧ i.val+1=n) := by
  rw [cycleGraph_adj']
  rcases le_or_gt i.val j.val with h | h
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr h)]
    by_cases he : i.val = j.val
    · have he' : i = j := Fin.ext he
      subst j
      have hz : (i-i).val = 0 := by
        rw [Fin.sub_val_of_le le_rfl, Nat.sub_self]
      rw [hz]
      omega
    · have hi : i.val < j.val := by omega
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hi)]
      omega
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr h.le),
        Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr h)]
    omega

private theorem sun_crossing_neighbor_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → Prop) [DecidablePred s]
    (hc : ∀ ⦃u w⦄, G.Adj u w → (s u ↔ ¬s w)) (i : {w : V // ¬s w}) : by
    classical
    exact (∑ u : {u : V // s u}, if G.Adj u.val i.val then (G.degree u.val : ℝ) else 0) =
      ∑ u : V, if G.Adj i.val u then (G.degree u : ℝ) else 0 := by
  classical
  let f (u : V) : ℝ := if G.Adj i.val u then (G.degree u : ℝ) else 0
  have h := (Equiv.sumCompl s).sum_comp f
  rw [Fintype.sum_sum_type] at h
  simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr] at h
  have hzero : (∑ u : {w : V // ¬s w}, f u.val) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    exact ite_eq_right (fun a => i.property ((hc a).mpr u.property))
  rw [hzero,add_zero] at h
  simpa only [f, G.adj_comm i.val] using h

/-- The support-neighbor deletion pays for adding a path endpoint, including
 the exceptional base cycle of length four. -/
theorem adjStopLoss_path_le_of_sparse_sun {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hb : G.IsBipartite) {a l : V} (p : G.Walk a a) (hp : p.IsCycle)
    (hl : l ∉ p.support) (hal : G.Adj a l)
    (hcore : ∀ x : {x : V // x ∈ p.support},
      Nat.card ((G.induce {y | y ∈ p.support}).neighborSet x) = 2)
    (hoff : ∀ x, x ∉ p.support → ∃ y ∈ p.support, G.Adj x y ∧ ∀ z, G.Adj x z → z = y)
    (hsparse : ∀ {x y z}, x ∈ p.support → y ∉ p.support → z ∉ p.support →
      G.Adj x y → G.Adj x z → y = z)
    (hsep : ∀ {x y j k}, x ∈ p.support → y ∈ p.support → x ≠ y → j ∉ p.support →
      k ∉ p.support → G.Adj x j → G.Adj y k → ¬G.Adj x y ∧
      ¬∃ w ∈ p.support, G.Adj w x ∧ G.Adj w y)
    {t : ℝ} (ht : 0 ≤ t)
    (hprev : ∀ v : V, (G.induce {w | w ≠ v}).Connected →
      adjStopLoss (pathGraph (Fintype.card {w : V // w ≠ v})) t ≤
        adjStopLoss (G.induce {w | w ≠ v}) t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  classical
  let S : Set V := {x | x ∈ p.support}
  obtain ⟨E, hE⟩ := cycle_core_coordinates G p hp hcore
  obtain ⟨c⟩ := hb
  let cc : G.Coloring Bool := recolorOfEquiv G finTwoEquiv c
  obtain ⟨m,hm⟩ := (cc.even_length_iff_congr p).mpr Iff.rfl
  have hlen : p.length = 2*m := by omega
  have hp3 := hp.three_le_length
  have hm2 : 2 ≤ m := by omega
  let e : Fin (2*m) ≃ S := (finCongr hlen.symm).trans E.toEquiv
  let f (i : ℕ) (hi : i < 2*m) : V := (e ⟨i,hi⟩).val
  have fS (i : ℕ) (hi : i < 2*m) : f i hi ∈ S := (e ⟨i,hi⟩).property
  have fne {i j : ℕ} (hi : i < 2*m) (hj : j < 2*m) (hij : i ≠ j) : f i hi ≠ f j hj :=
    fun h => hij (congrArg Fin.val (e.injective (Subtype.ext h)))
  have frep (x : V) (hx : x ∈ S) : ∃ (i : ℕ) (hi : i < 2*m), f i hi = x := by
    let i := e.symm ⟨x,hx⟩
    exact ⟨i.val,i.isLt,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  have fadj (i j : ℕ) (hi : i < 2*m) (hj : j < 2*m) : G.Adj (f i hi) (f j hj) ↔
      i+1=j ∨ j+1=i ∨ (i=0 ∧ j+1=2*m) ∨ (j=0 ∧ i+1=2*m) := by
    change (G.induce S).Adj (E (finCongr hlen.symm ⟨i,hi⟩))
      (E (finCongr hlen.symm ⟨j,hj⟩)) ↔ _
    rw [E.map_rel_iff, cycleGraph_adj_nat hp3]
    change (i+1=j ∨ j+1=i ∨ (i=0 ∧ j+1=p.length) ∨ (j=0 ∧ i+1=p.length)) ↔ _
    rw [hlen]
  have hf0 : f 0 (by omega) = a := by
    change (E (finCongr hlen.symm ⟨0,by omega⟩)).val = a
    rw [hE]
    exact p.getVert_zero
  let u := f (2*m-1) (by omega)
  let b := f (2*m-2) (by omega)
  have huS : u ∈ S := fS _ _
  have hbS : b ∈ S := fS _ _
  have haS : a ∈ S := p.start_mem_support
  have hab : a ≠ b := hf0 ▸ fne (by omega) (by omega) (by omega)
  have hua : G.Adj u a := hf0 ▸ (fadj (2*m-1) 0 (by omega) (by omega)).2 (by omega)
  have hub : G.Adj u b := (fadj (2*m-1) (2*m-2) (by omega) (by omega)).2 (by omega)
  have hunload (v : V) (h : G.Adj u v) : v ∈ S := by
    by_contra hv
    exact (hsep haS huS hua.ne.symm hl hv hal h).1 hua.symm
  have hbunload (v : V) (h : G.Adj b v) : v ∈ S := by
    by_contra hv
    exact (hsep haS hbS hab hl hv hal h).2 ⟨u,huS,hua,hub⟩
  have huAdj (v : V) : G.Adj u v ↔ v = a ∨ v = b := by
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := frep v (hunload v h)
      have hh := (fadj (2*m-1) i (by omega) hi).1 h
      rcases (show i=0 ∨ i=2*m-2 by omega) with rfl | rfl
      · exact Or.inl hf0
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact hua
      · exact hub
  have hprev' := hprev u (connected_delete_unloaded_cycle_vertex G p hp huS
    (fun y hy => by obtain ⟨z,hz,h,_⟩ := hoff y hy; exact ⟨z,hz,h⟩) hunload)
  by_cases h4 : m = 2
  · let v := f 1 (by omega)
    have hvu : v ≠ u := fne (by omega) (by omega) (by omega)
    have hva : G.Adj v a := hf0 ▸ (fadj 1 0 (by omega) (by omega)).2 (by omega)
    have hvb : G.Adj v b := (fadj 1 (2*m-2) (by omega) (by omega)).2 (by omega)
    exact adjStopLoss_path_le_of_delete_four_cycle_vertex G ⟨c⟩
      (card_neighbors_pair G hab huAdj) hvu hab hua hub hva hvb ht hprev'
  have hm3 : 3 ≤ m := by omega
  have hA : Nat.card (G.neighborSet a) = 3 := by
    let v := f 1 (by omega)
    have hv : v ∈ S := fS _ _
    have hava : G.Adj a v := hf0 ▸ (fadj 0 1 (by omega) (by omega)).2 (by omega)
    have hvL : v ≠ l := fun h => hl (h ▸ hv)
    have huL : u ≠ l := fun h => hl (h ▸ huS)
    apply card_neighbors_triple G (fne (by omega) (by omega) (by omega) : v ≠ u) hvL huL
    intro w
    constructor
    · intro h
      by_cases hw : w ∈ S
      · obtain ⟨i,hi,rfl⟩ := frep w hw
        have hh := (fadj 0 i (by omega) hi).1 (hf0.symm ▸ h)
        rcases (show i=1 ∨ i=2*m-1 by omega) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (hsparse haS hw hl h hal))
    · rintro (rfl | rfl | rfl)
      · exact hava
      · exact hua.symm
      · exact hal
  have hB : Nat.card (G.neighborSet b) = 2 := by
    let v := f (2*m-3) (by omega)
    apply card_neighbors_pair G (fne (by omega) (by omega) (by omega) : v ≠ u)
    intro w
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := frep w (hbunload w h)
      have hh := (fadj (2*m-2) i (by omega) hi).1 h
      rcases (show i=2*m-3 ∨ i=2*m-1 by omega) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact (fadj (2*m-2) (2*m-3) (by omega) (by omega)).2 (by omega)
      · exact hub.symm
  have hnocommon (v : V) (hvu : v ≠ u) : ¬(G.Adj v a ∧ G.Adj v b) := by
    rintro ⟨hva,hvb⟩
    obtain ⟨i,hi,rfl⟩ := frep v (hbunload _ hvb.symm)
    have hia := (fadj i 0 hi (by omega)).1 (hf0.symm ▸ hva)
    have hib := (fadj i (2*m-2) hi (by omega)).1 hvb
    have h : i = 2*m-1 := by omega
    subst i
    exact hvu rfl
  have hb' : G.IsBipartite := ⟨c⟩
  obtain ⟨s,hs,hu⟩ : ∃ s : V → Prop,
      (∀ ⦃v w⦄, G.Adj v w → (s v ↔ ¬s w)) ∧ s u := by
    obtain ⟨s,hs⟩ := exists_crossing_partition G hb'
    by_cases hu : s u
    · exact ⟨s,hs,hu⟩
    · exact ⟨fun v => ¬s v,fun _ _ h => not_congr (hs h),hu⟩
  have hright (j : ℕ) (hj : j < m) : ¬s (f (2*j) (by omega)) := by
    induction j with
    | zero => simpa only [Nat.mul_zero,hf0] using (hs hua).mp hu
    | succ j ih =>
      have hj' : j < m := by omega
      have h₁ := (fadj (2*j) (2*j+1) (by omega) (by omega)).2 (by omega)
      have h₂ := (fadj (2*j+1) (2*(j+1)) (by omega) (by omega)).2 (by omega)
      exact (hs h₂).mp ((hs h₁.symm).mpr (ih hj'))
  let F : Fin m ↪ {v : V // ¬s v} :=
    ⟨fun j => ⟨f (2*j.val) (by omega),hright j.val j.isLt⟩,
      fun i j h => Fin.ext (by
        by_contra hne
        exact fne (by omega) (by omega) (show 2*i.val ≠ 2*j.val by omega)
          (congrArg (fun z : {v : V // ¬s v} => z.val) h))⟩
  let z : Fin m := ⟨0,by omega⟩
  let w : Fin m := ⟨m-1,by omega⟩
  have hfz : (F z).val = a := by change f (2*0) _ = a; exact hf0
  have hfw : (F w).val = b := by
    change f (2*(m-1)) _ = f (2*m-2) _
    congr 1
    omega
  refine adjStopLoss_path_le_of_delete_sun_incidence G s hs u hu m hm3 F z w rfl
    (by change m-1+1=m; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht hprev'
  · intro v
    rw [hfz,hfw,huAdj]
  · rwa [hfz]
  · rwa [hfw]
  · simpa only [hfz,hfw] using hnocommon
  · intro i hi
    change 2 ≤ Nat.card {v : G.neighborSet (f (2*i.val) _) // v.val ≠ u}
    by_cases h0 : i.val = 0
    · have hh : i = z := Fin.ext h0
      subst i
      change 2 ≤ Nat.card {v : G.neighborSet (F z).val // v.val ≠ u}
      rw [hfz]
      let v := f 1 (by omega)
      exact deleted_neighbors_two_le G hal
        (hf0 ▸ (fadj 0 1 (by omega) (by omega)).2 (by omega) : G.Adj a v)
        (fun e => hl (e.symm ▸ fS 1 (by omega))) (fun e => hl (e.symm ▸ huS))
        (fne (by omega) (by omega) (by omega))
    · exact deleted_neighbors_two_le G
        ((fadj (2*i.val) (2*i.val-1) (by omega) (by omega)).2 (by omega))
        ((fadj (2*i.val) (2*i.val+1) (by omega) (by omega)).2 (by omega))
        (fne (by omega) (by omega) (by omega)) (fne (by omega) (by omega) (by omega))
        (fne (by omega) (by omega) (by omega))
  · intro i j hij
    refine ⟨f (2*i.val+1) (by omega),fne (by omega) (by omega) (by omega), ?_, ?_⟩
    · exact (fadj (2*i.val+1) (2*i.val) (by omega) (by omega)).2 (by omega)
    · exact (fadj (2*i.val+1) (2*j.val) (by omega) (by omega)).2 (by omega)
  · intro i
    rw [sun_crossing_neighbor_sum G s hs i]
    exact sun_neighbor_degree_sum G S hcore hoff hsparse hsep i.val

/-- The cyclic case of the deletion induction. Only comparisons on strictly
smaller graphs are used; the acyclic case is handled separately. -/
theorem adjStopLoss_path_le_of_cyclic_delete_induction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hb : G.IsBipartite) (hcyc : ¬G.IsAcyclic)
    {t : ℝ} (ht : 0 ≤ t)
    (ih : by
      classical
      exact ∀ x : V, let G' := G.induce {u | u ≠ x};
        ∀ C : G'.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
          adjStopLoss C.toSimpleGraph t)
    (ihConn : ∀ x : V, (G.induce {u | u ≠ x}).Connected →
      adjStopLoss (pathGraph (Fintype.card {u : V // u ≠ x})) t ≤
        adjStopLoss (G.induce {u | u ≠ x}) t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  classical
  by_contra! hbad
  obtain ⟨v,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hcyc
  by_cases hcover : ∀ x, x ∈ p.support
  · exact hbad.not_ge (adjStopLoss_path_le_of_spanning_chordless_cycle G hb p hp hcover
      (counterexample_cycle_core G hG hb p hp ht hbad ih).2 ht)
  · push_neg at hcover
    obtain ⟨l,hl⟩ := hcover
    obtain ⟨a,ha,hal,_⟩ := counterexample_off_cycle_is_leaf G hG hb p hp ht hbad ih l hl
    let q := p.rotate a ha
    have hq := (Walk.isCycle_rotate ha).2 hp
    have hql : l ∉ q.support := fun h => hl ((p.mem_support_rotate_iff a ha).1 h)
    exact hbad.not_ge (adjStopLoss_path_le_of_sparse_sun G hb q hq hql hal
      (counterexample_cycle_core G hG hb q hq ht hbad ih).2
      (fun y hy => by
        obtain ⟨x,hx,hxy,hu⟩ := counterexample_off_cycle_is_leaf G hG hb q hq ht hbad ih y hy
        exact ⟨x,hx,hxy.symm,hu⟩)
      (fun hx hy hz hxy hxz => counterexample_cycle_sparse G hG hb q hq ht hbad ih ihConn
        hx hy hz hxy hxz)
      (fun hx hy hxy hj hk hxj hyk => counterexample_loaded_three_separated G hG hb q hq ht
        hbad ih ihConn hx hy hxy hj hk hxj hyk)
      ht ihConn)

end PathEnergy
