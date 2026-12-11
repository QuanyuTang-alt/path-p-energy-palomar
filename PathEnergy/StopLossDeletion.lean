module

public import PathEnergy.PathSplice
public import PathEnergy.ForestDeterminant
import Mathlib.Tactic

/-! Stop-loss deletion: connected remainders and multi-component steps. -/

public noncomputable section

open SimpleGraph

namespace PathEnergy

/-- Graph-level rank-one lower bound, independent of the choice of bipartition. -/
theorem adjStopLoss_delete_interval {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hb : G.IsBipartite) (v : V) (d : ℕ)
    (hd : Nat.card (G.neighborSet v) = d) (hd₀ : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    2 * stopLossInterval (deletionLeverage G v / (d : ℝ))
        (deletionLeverage G v / (d : ℝ) + (d : ℝ)) t ≤
      adjStopLoss G t - adjStopLoss (G.induce {u | u ≠ v}) t := by
  classical
  have hd' : G.degree v = d := by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hd
    exact hd
  have hpos : 0 < G.degree v := hd' ▸ hd₀
  obtain ⟨s, hs⟩ := exists_crossing_partition G hb
  have hgain (s' : V → Prop) (hs' : ∀ ⦃u w⦄, G.Adj u w → (s' u ↔ ¬s' w))
      (hv' : s' v) := adjStopLoss_delete_gain G s' hs' v hv' hpos ht
  have h : 2 * (stopLoss (deletionLeverage G v / (G.degree v : ℝ) + (G.degree v : ℝ)) t -
      stopLoss (deletionLeverage G v / (G.degree v : ℝ)) t) ≤
      adjStopLoss G t - adjStopLoss (G.induce {u | u ≠ v}) t := by
    by_cases hv : s v
    · exact hgain s hs hv
    · exact hgain (fun u => ¬s u) (fun _ _ h => not_congr (hs h)) hv
  rw [hd'] at h
  exact h

/-- A connected vertex-deletion step: the rank-one gain pays for one path
endpoint whenever its bounding interval reaches four and has length at least one.
The input comparison is on the smaller induced graph, not on the original graph. -/
theorem adjStopLoss_path_le_of_delete_endpoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hb : G.IsBipartite) (v : V) (d : ℕ)
    (hd : Nat.card (G.neighborSet v) = d) (hd₀ : 0 < d)
    (hend : 4 ≤ deletionLeverage G v / (d : ℝ) + (d : ℝ)) {t : ℝ} (ht : 0 ≤ t)
    (hprev : adjStopLoss (pathGraph (Fintype.card {u : V // u ≠ v})) t ≤
      adjStopLoss (G.induce {u | u ≠ v}) t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  let n := Fintype.card {u : V // u ≠ v}
  have hn : 1 ≤ n := by
    have hcard : 0 < Nat.card (G.neighborSet v) := hd.symm ▸ hd₀
    rw [Nat.card_pos_iff] at hcard
    let ⟨⟨w, hw⟩⟩ := hcard.1
    have hne : w ≠ v := (show G.Adj v w from hw).ne.symm
    have : Nonempty {u : V // u ≠ v} := ⟨⟨w, hne⟩⟩
    exact Fintype.card_pos
  have hcard : n+1 = Fintype.card V := card_delete_add_one v
  have hpath := adjStopLoss_path_endpoint n hn ht
  rw [hcard] at hpath
  let a := deletionLeverage G v / (d : ℝ)
  let b := a + (d : ℝ)
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast hd₀
  have htr := stopLossInterval_translate (t := t) (show (3 : ℝ) ≤ b-1 by linarith only [hend])
    (show (0 : ℝ) ≤ 1 by norm_num)
  rw [show (3:ℝ)+1=4 by norm_num, sub_add_cancel] at htr
  have hinc : stopLossInterval (b-1) b t ≤ stopLossInterval a b t := by
    unfold stopLossInterval
    exact sub_le_sub_left (stopLoss_mono_left t (show a ≤ b-1 by dsimp [b]; linarith only [hd₁])) _
  have hgain := adjStopLoss_delete_interval G hb v d hd hd₀ ht
  change 2 * stopLossInterval a b t ≤ _ at hgain
  change adjStopLoss (pathGraph n) t ≤ _ at hprev
  linarith only [hpath, htr, hinc, hgain, hprev]

/-- Degree four alone suffices to pay the endpoint cost when deletion leaves a
smaller graph already known to satisfy the comparison. -/
theorem adjStopLoss_path_le_of_delete_degree_ge_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hb : G.IsBipartite) (v : V)
    (hd : 4 ≤ Nat.card (G.neighborSet v)) {t : ℝ} (ht : 0 ≤ t)
    (hprev : adjStopLoss (pathGraph (Fintype.card {u : V // u ≠ v})) t ≤
      adjStopLoss (G.induce {u | u ≠ v}) t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  let d := Nat.card (G.neighborSet v)
  refine adjStopLoss_path_le_of_delete_endpoint G hb v d rfl (by omega) ?_ ht hprev
  have hL : 0 ≤ deletionLeverage G v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd' : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith only [hd', div_nonneg hL (show 0 ≤ (d : ℝ) by positivity)]

open scoped BigOperators in
/-- If the number of components is smaller than the deleted degree, isolated
neighbors occupy distinct components and miss at least one component. -/
theorem deletionLeverage_ge_degree_sub_components_add_one {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : by
    classical
    let H := G.induce {u | u ≠ v}
    exact Nat.card H.ConnectedComponent < Nat.card (G.neighborSet v) →
      (Nat.card (G.neighborSet v) : ℝ) - (Nat.card H.ConnectedComponent : ℝ) + 1 ≤
        deletionLeverage G v := by
  classical
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let I := H.ConnectedComponent
  let _ : Fintype I := Fintype.ofFinite I
  let N := G.neighborSet v
  let lift (w : N) : W := ⟨w.val, w.property.ne.symm⟩
  let f (w : N) := H.connectedComponentMk (lift w)
  let P (w : N) := H.degree (lift w) = 0
  change Nat.card I < Nat.card N → (Nat.card N : ℝ) - (Nat.card I : ℝ) + 1 ≤ deletionLeverage G v
  intro hlt
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlt
  have hlift : Function.Injective lift := fun _ _ h => Subtype.ext (congrArg (fun z : W => z.val) h)
  have hfibre {w z : N} (hw : P w) (he : f w = f z) : w = z := by
    apply hlift
    by_contra hne
    exact (H.not_reachable_of_left_degree_zero hne hw) (ConnectedComponent.exact he)
  have hninj : ¬Function.Injective f := fun hi =>
    (not_le_of_gt hlt) (Fintype.card_le_of_injective f hi)
  unfold Function.Injective at hninj
  push Not at hninj
  obtain ⟨w,z,he,hn⟩ := hninj
  let e : {j : N // P j} → I := fun j => f j.val
  have heinj : Function.Injective e := fun j k h => Subtype.ext (hfibre j.property h)
  have hmiss : ¬Function.Surjective e := by
    intro hs
    obtain ⟨j,hj⟩ := hs (f w)
    have h₁ : j.val = w := hfibre j.property hj
    have h₂ : j.val = z := hfibre j.property (hj.trans he)
    exact hn (h₁.symm.trans h₂)
  have hI : Fintype.card {j : N // P j} < Fintype.card I :=
    Fintype.card_lt_of_injective_not_surjective e heinj hmiss
  have hN : Fintype.card {j : N // P j} + Fintype.card {j : N // ¬ P j} = Fintype.card N := by
    simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl P)
  have hsum : (Fintype.card {j : N // ¬P j} : ℝ) ≤ ∑ j : N, (H.degree (lift j) : ℝ) := by
    rw [← (Equiv.sumCompl P).sum_comp, Fintype.sum_sum_type]
    have h₀ : 0 ≤ ∑ j : {j : N // P j}, (H.degree (lift j.val) : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hp (j : {j : N // ¬ P j}) : (1:ℝ) ≤ (H.degree (lift j.val) : ℝ) := by
      have hn := j.property
      change H.degree (lift j.val) ≠ 0 at hn
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    have hpos : (Fintype.card {j : N // ¬P j} : ℝ) ≤
        ∑ j : {j : N // ¬P j}, (H.degree (lift j.val) : ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
    change _ ≤ (∑ j : {j : N // P j}, (H.degree (lift j.val) : ℝ)) +
      ∑ j : {j : N // ¬P j}, (H.degree (lift j.val) : ℝ)
    linarith only [h₀,hpos]
  have hγ := deletionLeverage_ge_neighbor_degrees G v
  change (∑ j : N, (H.degree (lift j) : ℝ)) ≤ deletionLeverage G v at hγ
  have hcnt : Fintype.card N + 1 ≤ Fintype.card I + Fintype.card {j : N // ¬P j} := by omega
  have hcnt' : (Fintype.card N : ℝ) + 1 ≤ (Fintype.card I : ℝ) +
      (Fintype.card {j : N // ¬P j} : ℝ) := by exact_mod_cast hcnt
  change (Nat.card N : ℝ) - (Nat.card I : ℝ) + 1 ≤ _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  linarith only [hcnt',hsum,hγ]

open scoped BigOperators in
/-- The nonborderline deletion criterion (`d ≥ q+2`) at every nonnegative
threshold. At low thresholds use the moment-based splice estimate, and at
larger thresholds use the coarse splice estimate with its matching gain. -/
theorem adjStopLoss_path_le_of_delete_many {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hb : G.IsBipartite) (v : V) {t : ℝ} (ht : 0 ≤ t) : by
    classical
    let H := G.induce {u | u ≠ v}
    letI := Fintype.ofFinite H.ConnectedComponent
    let q := Fintype.card H.ConnectedComponent
    let d := Nat.card (G.neighborSet v)
    exact q+2 ≤ d →
      (∀ C : H.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
        adjStopLoss C.toSimpleGraph t) →
      adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  classical
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let I := H.ConnectedComponent
  let _ : Fintype I := Fintype.ofFinite I
  let q := Fintype.card I
  let d := Nat.card (G.neighborSet v)
  change q+2 ≤ d →
    (∀ C : I, adjStopLoss (pathGraph (Fintype.card C)) t ≤ adjStopLoss C.toSimpleGraph t) → _
  intro hd ih
  have hqN : Nat.card I < Nat.card (G.neighborSet v) := by
    rw [Nat.card_eq_fintype_card]
    change q < d
    omega
  have hγ := deletionLeverage_ge_degree_sub_components_add_one G v hqN
  change (d : ℝ) - (Nat.card I : ℝ) + 1 ≤ _ at hγ
  rw [Nat.card_eq_fintype_card] at hγ
  change (d : ℝ) - (q : ℝ) + 1 ≤ _ at hγ
  have hq : 1 ≤ q := by
    have hN : 0 < Nat.card (G.neighborSet v) := by change 0 < d; omega
    obtain ⟨w⟩ := (Nat.card_pos_iff.mp hN).1
    have : Nonempty I := ⟨H.connectedComponentMk ⟨w.val, w.property.ne.symm⟩⟩
    exact Fintype.card_pos
  have hd₀ : 0 < d := by omega
  have hdp : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd₀
  have hdq : (q : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hd
  let A := deletionLeverage G v/(d : ℝ)
  have hgain := adjStopLoss_delete_interval G hb v d rfl hd₀ ht
  change 2 * stopLossInterval A (A+(d : ℝ)) t ≤ adjStopLoss G t - adjStopLoss H t at hgain
  have htr := stopLossInterval_translate (t := t) (l := (d : ℝ))
    (div_le_div_of_nonneg_right (show 3 ≤ deletionLeverage G v by linarith only [hγ,hdq]) hdp.le) hdp.le
  rw [add_comm (3/(d : ℝ)) (d : ℝ)] at htr
  have hgain' : 2 * stopLossInterval (3/(d : ℝ)) ((d : ℝ)+3/(d : ℝ)) t ≤
      adjStopLoss G t - adjStopLoss H t := by
    change _ ≤ stopLossInterval A (A+(d : ℝ)) t at htr
    linarith only [htr,hgain]
  let cs := (Finset.univ : Finset I).toList
  let sz (C : I) := Fintype.card C
  let l := cs.map sz
  have hsz : (∑ C : I, sz C) = Fintype.card W := by
    rw [← Fintype.card_sigma]
    exact (Fintype.card_congr H.verticesEquivSigmaConnectedComponent).symm
  have hsum : 1 + l.sum = Fintype.card V := by
    change 1 + (cs.map sz).sum = Fintype.card V
    rw [show (cs.map sz).sum = ∑ C : I, sz C from Multiset.sum_map_toList _ _, hsz, add_comm]
    exact card_delete_add_one v
  have hlen : l.length = q := by simp [l, cs, q, Finset.length_toList]
  have hmap : (l.map (fun n => adjStopLoss (pathGraph n) t)).sum =
      ∑ C : I, adjStopLoss (pathGraph (sz C)) t := by
    change ((cs.map sz).map _).sum = _
    rw [List.map_map]
    exact Multiset.sum_map_toList (Finset.univ : Finset I).val _
  have hadd := adjStopLoss_components H t
  change adjStopLoss H t = ∑ C : I, adjStopLoss C.toSimpleGraph t at hadd
  have hind : (l.map (fun n => adjStopLoss (pathGraph n) t)).sum ≤ adjStopLoss H t := by
    rw [hmap, hadd]
    exact Finset.sum_le_sum fun C _ => ih C
  have hl : ∀ n ∈ l, 1 ≤ n := by
    intro n hn
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hn
    obtain ⟨w, hw⟩ := C.nonempty_supp
    have : Nonempty C := ⟨⟨w, hw⟩⟩
    exact Fintype.card_pos
  by_cases hq₂ : 2 ≤ q
  · have hl₂ : 2 ≤ l.length := hlen ▸ hq₂
    by_cases hlo : t ≤ 4/3
    · have hsq : t^2 ≤ 2 := by
        nlinarith only [mul_nonneg ht (sub_nonneg.mpr hlo), hlo]
      have hp := adjStopLoss_path_list_of_splice l hl hl₂ ht
        (fun a b ha hb => adjStopLoss_path_splice_of_sq_le_two a b ha hb ht hsq)
      rw [hsum, hlen] at hp
      have hs := stopLossInterval_domination_sharp (d := d) (by omega) t
      have hc := mul_le_mul_of_nonneg_right (show (q:ℝ)-2 ≤ (d:ℝ)-3 by linarith only [hdq])
        (stopLossInterval_nonneg (t := t) (by norm_num : (3:ℝ) ≤ 4))
      linarith only [hp,hs,hc,hgain',hind]
    · have hp := adjStopLoss_path_list_of_splice l hl hl₂ ht
        (fun a b _ _ => adjStopLoss_path_splice_le_top a b ht)
      rw [hsum, hlen] at hp
      have hs := stopLossInterval_domination_coarse hq₂ hd (le_of_not_ge hlo)
      linarith only [hp,hs,hgain',hind]
  · have hlen₁ : l.length = 1 := by omega
    obtain ⟨m, hm⟩ := List.length_eq_one_iff.mp hlen₁
    have hm₁ : 1 ≤ m := hl m (by simp [hm])
    have hp := adjStopLoss_path_endpoint m hm₁ ht
    rw [hm] at hsum hind
    simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil] at hsum hind
    rw [Nat.add_comm] at hsum
    rw [hsum] at hp
    have hs := stopLossInterval_domination_sharp (d := d) (by omega) t
    have hI := stopLossInterval_nonneg (t := t) (by norm_num : (3:ℝ) ≤ 4)
    have hd₃ : (3:ℝ) ≤ (d:ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
    have hx := mul_nonneg (sub_nonneg.mpr hd₃) hI
    have hy : stopLossInterval 3 4 t ≤ stopLossInterval 2 4 t :=
      sub_le_sub_left (stopLoss_mono_left t (by norm_num : (2:ℝ) ≤ 3)) _
    linarith only [hp,hs,hx,hy,hgain',hind]

open scoped BigOperators in
/-- The high-threshold specialization of the nonborderline deletion criterion. -/
theorem adjStopLoss_path_le_of_delete_many_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hb : G.IsBipartite) (v : V) {t : ℝ} (ht : 3 ≤ t) : by
    classical
    let H := G.induce {u | u ≠ v}
    letI := Fintype.ofFinite H.ConnectedComponent
    let q := Fintype.card H.ConnectedComponent
    let d := Nat.card (G.neighborSet v)
    exact q+2 ≤ d →
      (∀ C : H.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
        adjStopLoss C.toSimpleGraph t) →
      adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t :=
  adjStopLoss_path_le_of_delete_many G hb v (by linarith only [ht])

open scoped BigOperators in
/-- The borderline deletion criterion of Lemma 5.8. Connectivity supplies a
neighbor in each component. A second nontrivial component contributes a
third nonisolated neighbor beyond the colliding pair. -/
theorem adjStopLoss_path_le_of_delete_borderline {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hb : G.IsBipartite) (v : V) {t : ℝ} (ht : 0 ≤ t) : by
    classical
    let H := G.induce {u | u ≠ v}
    letI := Fintype.ofFinite H.ConnectedComponent
    let N := G.neighborSet v
    let f (w : N) := H.connectedComponentMk ⟨w.val,w.property.ne.symm⟩
    exact Fintype.card H.ConnectedComponent+1 = Nat.card N →
      (∃ a b : N, a ≠ b ∧ f a = f b) →
      (∃ C D : H.ConnectedComponent, C ≠ D ∧ 2 ≤ Fintype.card C ∧ 2 ≤ Fintype.card D) →
      (∀ C : H.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
        adjStopLoss C.toSimpleGraph t) →
      adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  classical
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let I := H.ConnectedComponent
  let _ : Fintype I := Fintype.ofFinite I
  let N := G.neighborSet v
  let q := Fintype.card I
  let d := Nat.card N
  let lift (w : N) : W := ⟨w.val,w.property.ne.symm⟩
  let f (w : N) := H.connectedComponentMk (lift w)
  change q+1 = d → (∃ a b : N, a ≠ b ∧ f a = f b) →
    (∃ C D : I, C ≠ D ∧ 2 ≤ Fintype.card C ∧ 2 ≤ Fintype.card D) →
    (∀ C : I, adjStopLoss (pathGraph (Fintype.card C)) t ≤ adjStopLoss C.toSimpleGraph t) → _
  intro hd ⟨a,b,hab,he⟩ ⟨C,D,hCD,hC,hD⟩ ih
  have hlift : Function.Injective lift := fun _ _ h => Subtype.ext (congrArg (fun w : W => w.val) h)
  have hzero (w : N) (hw : H.degree (lift w) = 0) : Fintype.card (f w) = 1 := by
    have hex (z : f w) : z.val = lift w := by
      have hz : H.connectedComponentMk z.val = f w :=
        (ConnectedComponent.mem_supp_iff (f w) z.val).mp z.property
      by_contra hne
      exact (H.not_reachable_of_left_degree_zero (Ne.symm hne) hw) (ConnectedComponent.exact hz.symm)
    have hs : Subsingleton (f w) := ⟨fun x y => Subtype.ext ((hex x).trans (hex y).symm)⟩
    have : Nonempty (f w) := ⟨⟨lift w, (ConnectedComponent.mem_supp_iff (f w) (lift w)).mpr rfl⟩⟩
    exact Nat.le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hs) Fintype.card_pos
  have ha : 1 ≤ H.degree (lift a) := by
    by_contra! h
    exact (H.not_reachable_of_left_degree_zero (fun x => hab (hlift x)) (by omega)) (ConnectedComponent.exact he)
  have hb' : 1 ≤ H.degree (lift b) := by
    by_contra! h
    exact (H.not_reachable_of_left_degree_zero (fun x => hab.symm (hlift x)) (by omega)) (ConnectedComponent.exact he.symm)
  have hf : Function.Surjective f := delete_neighbor_component_surjective G hG v
  have hthird : ∃ c : N, f c ≠ f a ∧ 1 ≤ H.degree (lift c) := by
    have Hc (E : I) (he' : E ≠ f a) (hE : 2 ≤ Fintype.card E) :
        ∃ c : N, f c ≠ f a ∧ 1 ≤ H.degree (lift c) := by
      obtain ⟨c,hc⟩ := hf E
      refine ⟨c,hc ▸ he',?_⟩
      by_contra! hh
      have hz := hzero c (by omega)
      rw [hc] at hz
      omega
    by_cases h : C = f a
    · exact Hc D (fun he' => hCD (h.trans he'.symm)) hD
    · exact Hc C h hC
  obtain ⟨c,hc,hdeg⟩ := hthird
  have hca : c ≠ a := fun h => hc (congrArg f h)
  have hcb : c ≠ b := fun h => hc ((congrArg f h).trans he.symm)
  have hq₂ : 2 ≤ q := by
    have hh : ({C,D} : Finset I).card ≤ (Finset.univ : Finset I).card := Finset.card_le_card (Finset.subset_univ _)
    simpa [q, Finset.card_pair hCD] using hh
  have hγbase := deletionLeverage_ge_neighbor_degrees G v
  change (∑ w : N, (H.degree (lift w) : ℝ)) ≤ _ at hγbase
  have hγ : 3 ≤ deletionLeverage G v := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({c,a,b} : Finset N))
      (f := fun w : N => (H.degree (lift w):ℝ)) (fun _ _ _ => by positivity)
    rw [Finset.sum_insert (by simp [hca,hcb]), Finset.sum_pair hab] at hsum
    have haR : (1:ℝ) ≤ (H.degree (lift a):ℝ) := by exact_mod_cast ha
    have hbR : (1:ℝ) ≤ (H.degree (lift b):ℝ) := by exact_mod_cast hb'
    have hcR : (1:ℝ) ≤ (H.degree (lift c):ℝ) := by exact_mod_cast hdeg
    linarith only [hsum,hγbase,haR,hbR,hcR]
  let cs := (Finset.univ : Finset I).toList
  let sz (E : I) := Fintype.card E
  let l := cs.map sz
  have hsz : (∑ E : I, sz E) = Fintype.card W := by
    rw [← Fintype.card_sigma]
    exact (Fintype.card_congr H.verticesEquivSigmaConnectedComponent).symm
  have hsum : 1 + l.sum = Fintype.card V := by
    change 1 + (cs.map sz).sum = Fintype.card V
    rw [show (cs.map sz).sum = ∑ E : I, sz E from Multiset.sum_map_toList _ _, hsz, add_comm]
    exact card_delete_add_one v
  have hlen : l.length = q := by simp [l,cs,q,Finset.length_toList]
  have hl : ∀ n ∈ l, 1 ≤ n := by
    intro n hn
    obtain ⟨E, _, rfl⟩ := List.mem_map.mp hn
    obtain ⟨w,hw⟩ := E.nonempty_supp
    have : Nonempty E := ⟨⟨w,hw⟩⟩
    exact Fintype.card_pos
  have hfour (hd₄ : d = 4) : 4 ≤ deletionLeverage G v ∨ 1 ∈ l := by
    by_cases h : 1 ∈ l
    · exact Or.inr h
    · left
      have hp (w : N) : (1 : ℝ) ≤ (H.degree (lift w):ℝ) := by
        have hh : 1 ≤ H.degree (lift w) := by
          by_contra! hz
          exact h (List.mem_map.mpr ⟨f w, by simp [cs], hzero w (by omega)⟩)
        exact_mod_cast hh
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun w (_ : w ∈ Finset.univ) => hp w)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hh
      have hcard : Fintype.card N = 4 := (Nat.card_eq_fintype_card (α := N)).symm.trans hd₄
      norm_num [hcard] at hh
      linarith only [hh,hγbase]
  have hpath := adjStopLoss_path_list_borderline l hl d (by rw [hlen]; exact hd)
    (by omega) ht hγ hfour
  rw [hsum] at hpath
  have hind : (l.map (fun n => adjStopLoss (pathGraph n) t)).sum ≤ adjStopLoss H t := by
    have hmap : (l.map (fun n => adjStopLoss (pathGraph n) t)).sum = ∑ E : I, adjStopLoss (pathGraph (sz E)) t := by
      change ((cs.map sz).map _).sum = _
      rw [List.map_map]
      exact Multiset.sum_map_toList (Finset.univ : Finset I).val _
    rw [hmap, adjStopLoss_components H t]
    exact Finset.sum_le_sum fun E _ => ih E
  have hgain := adjStopLoss_delete_interval G hb v d rfl (by omega) ht
  linarith only [hpath,hind,hgain]

/-- Deletion with two surviving arms, or one surviving nontrivial component and
one isolated vertex. An interval of length at least two ending at or above four
pays for inserting a central vertex, for every nonnegative threshold. -/
theorem adjStopLoss_path_le_of_delete_two_arms {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hb : G.IsBipartite) (v : V) (d a b : ℕ)
    (hd : Nat.card (G.neighborSet v) = d) (hd₂ : 2 ≤ d)
    (ha : 1 ≤ a) (hb' : 1 ≤ b) (hcard : a+b+1 = Fintype.card V)
    (hend : 4 ≤ deletionLeverage G v / (d : ℝ) + (d : ℝ)) {t : ℝ} (ht : 0 ≤ t)
    (hprev : adjStopLoss (pathGraph a) t + adjStopLoss (pathGraph b) t ≤
      adjStopLoss (G.induce {u | u ≠ v}) t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  have hpath := adjStopLoss_path_insert_center a b ha hb' ht
  rw [hcard] at hpath
  let A := deletionLeverage G v / (d : ℝ)
  let B := A + (d : ℝ)
  have htr := stopLossInterval_translate (t := t) (show (2 : ℝ) ≤ B-2 by linarith only [hend])
    (show (0 : ℝ) ≤ 2 by norm_num)
  rw [show (2:ℝ)+2=4 by norm_num, sub_add_cancel] at htr
  have hd' : (2:ℝ) ≤ (d : ℝ) := by exact_mod_cast hd₂
  have hinc : stopLossInterval (B-2) B t ≤ stopLossInterval A B t := by
    unfold stopLossInterval
    exact sub_le_sub_left (stopLoss_mono_left t (show A ≤ B-2 by dsimp [B]; linarith only [hd'])) _
  have hgain := adjStopLoss_delete_interval G hb v d hd (by omega) ht
  change 2 * stopLossInterval A B t ≤ _ at hgain
  linarith only [hpath, htr, hinc, hgain, hprev]

/-- In the sparse-sun pattern with adjacent loaded vertices, the deleted loaded
vertex has degree three and leverage at least three. These local bounds pay
for the single isolated vertex as well as the central insertion. -/
theorem adjStopLoss_path_le_of_delete_loaded_adjacent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hb : G.IsBipartite) (v : V) (a : ℕ)
    (hd : Nat.card (G.neighborSet v) = 3) (hγ : 3 ≤ deletionLeverage G v)
    (ha : 1 ≤ a) (hcard : a+2 = Fintype.card V) {t : ℝ} (ht : 0 ≤ t)
    (hprev : adjStopLoss (pathGraph a) t ≤ adjStopLoss (G.induce {u | u ≠ v}) t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  have hz : adjStopLoss (pathGraph 1) t = 0 := by
    rw [adjStopLoss_pathGraph_formula 1 ht]
    norm_num
  refine adjStopLoss_path_le_of_delete_two_arms G hb v 3 a 1 hd (by decide) ha le_rfl
    (by omega) ?_ ht ?_
  · norm_num
    linarith only [hγ]
  · rwa [hz, add_zero]

open scoped BigOperators in
/-- Two common neighbors of a deleted vertex and another vertex contribute
at least four to the leverage: they appear in the *same* squared summand. -/
theorem deletionLeverage_ge_four_of_two_common_neighbors {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) {v u a b : V}
    (hu : u ≠ v) (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hua : G.Adj u a) (hub : G.Adj u b) : 4 ≤ deletionLeverage G v := by
  classical
  let f (w : V) : ℝ := if G.Adj u w ∧ G.Adj v w then 1 else 0
  have hf (w : V) : 0 ≤ f w := by unfold f; split <;> norm_num
  have ham : a ∈ (Finset.univ.erase b : Finset V) :=
    Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
  have hsub := Finset.single_le_sum (fun w (_ : w ∈ (Finset.univ.erase b : Finset V)) => hf w) ham
  have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset V)) f (Finset.mem_univ b)
  have ha : f a = 1 := ite_eq_left ⟨hua,hva⟩
  have hb : f b = 1 := ite_eq_left ⟨hub,hvb⟩
  have htwo : (2 : ℝ) ≤ ∑ w, f w := by linarith only [hsub,hsplit,ha,hb]
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo 2
  let x : {w : V // w ≠ v} := ⟨u,hu⟩
  have hsingle := Finset.single_le_sum
    (f := fun z : {w : V // w ≠ v} => (∑ w : V,
      if G.Adj z.val w ∧ G.Adj v w then (1:ℝ) else 0)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  change (∑ w, f w)^2 ≤ deletionLeverage G v at hsingle
  exact (show (4:ℝ) ≤ (∑ w, f w)^2 by norm_num at hsq ⊢; exact hsq).trans hsingle

/-- A degree-two vertex on a four-cycle pays the full path endpoint cost.
In particular this handles the four-cycle with a single pendant leaf by
induction after deleting a cycle neighbor of the loaded vertex. -/
theorem adjStopLoss_path_le_of_delete_four_cycle_vertex {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hb : G.IsBipartite)
    {v u a b : V} (hd : Nat.card (G.neighborSet v) = 2)
    (hu : u ≠ v) (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hua : G.Adj u a) (hub : G.Adj u b) {t : ℝ} (ht : 0 ≤ t)
    (hprev : adjStopLoss (pathGraph (Fintype.card {w : V // w ≠ v})) t ≤
      adjStopLoss (G.induce {w | w ≠ v}) t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  have h := deletionLeverage_ge_four_of_two_common_neighbors G hu hab hva hvb hua hub
  apply adjStopLoss_path_le_of_delete_endpoint G hb v 2 hd (by decide) _ ht hprev
  norm_num
  linarith only [h]

open scoped BigOperators in
/-- In a counterexample for which the smaller components already satisfy the
comparison, a cycle vertex has exactly one excess neighbor over the number of
components, and deletion leaves at most one nonsingleton component. -/
theorem counterexample_cycle_vertex_constraints {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hb : G.IsBipartite)
    (v : V) (p : G.Walk v v) (hp : p.IsCycle) {t : ℝ} (ht : 0 ≤ t)
    (hbad : adjStopLoss G t < adjStopLoss (pathGraph (Fintype.card V)) t) : by
    classical
    let H := G.induce {u | u ≠ v}
    letI := Fintype.ofFinite H.ConnectedComponent
    exact (∀ C : H.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
      adjStopLoss C.toSimpleGraph t) →
      (Fintype.card H.ConnectedComponent + 1 = Nat.card (G.neighborSet v)) ∧
      ∀ C D : H.ConnectedComponent, 2 ≤ Fintype.card C → 2 ≤ Fintype.card D → C = D := by
  classical
  let H := G.induce {u | u ≠ v}
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let q := Fintype.card H.ConnectedComponent
  let d := Nat.card (G.neighborSet v)
  change (∀ C : H.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
      adjStopLoss C.toSimpleGraph t) → q+1 = d ∧ _
  intro ih
  have hlt := card_components_delete_lt_degree_of_cycle G hG v p hp
  have hd : q < d := by
    unfold d
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    exact hlt
  have hnot : ¬ q+2 ≤ d := fun h => (not_le_of_gt hbad)
    (adjStopLoss_path_le_of_delete_many G hb v ht h ih)
  have he : q+1 = d := by omega
  refine ⟨he, fun C D hC hD => ?_⟩
  by_contra hCD
  exact (not_le_of_gt hbad) (adjStopLoss_path_le_of_delete_borderline G hG hb v ht he
    (delete_cycle_neighbor_collision G v p hp) ⟨C,D,hCD,hC,hD⟩ ih)

open scoped BigOperators in
/-- At a cycle vertex surviving the two deletion criteria, exactly two neighbors
can be nonleaves. Every other neighbor is isolated after the deletion. -/
theorem counterexample_cycle_vertex_only_two_nonleaf_neighbors {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    (hb : G.IsBipartite) (v : V) (p : G.Walk v v) (hp : p.IsCycle)
    {t : ℝ} (ht : 0 ≤ t) (hbad : adjStopLoss G t < adjStopLoss (pathGraph (Fintype.card V)) t) : by
    classical
    let H := G.induce {u | u ≠ v}
    letI := Fintype.ofFinite H.ConnectedComponent
    exact (∀ C : H.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
        adjStopLoss C.toSimpleGraph t) →
      ∃ a b : G.neighborSet v, a ≠ b ∧ a.val ∈ p.support ∧ b.val ∈ p.support ∧
        ∀ w : G.neighborSet v, w ≠ a → w ≠ b → ∀ z : V, G.Adj w.val z → z = v := by
  classical
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let I := H.ConnectedComponent
  let _ : Fintype I := Fintype.ofFinite I
  let N := G.neighborSet v
  let lift (w : N) : W := ⟨w.val,w.property.ne.symm⟩
  let f (w : N) : I := H.connectedComponentMk (lift w)
  change (∀ C : I, adjStopLoss (pathGraph (Fintype.card C)) t ≤ adjStopLoss C.toSimpleGraph t) → _
  intro ih
  obtain ⟨hcard, huniq⟩ := counterexample_cycle_vertex_constraints G hG hb v p hp ht hbad ih
  change Fintype.card I + 1 = Nat.card N at hcard
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨a,b,hab,he,haOn,hbOn⟩ := delete_cycle_neighbor_collision_on_cycle G v p hp
  change f a = f b at he
  have hne : lift a ≠ lift b := fun h => hab (Subtype.ext (congrArg (fun x : W => x.val) h))
  have hca := component_card_two_of_ne H hne he
  change 2 ≤ Fintype.card (f a) at hca
  have hsurj : Function.Surjective f := delete_neighbor_component_surjective G hG v
  refine ⟨a,b,hab,haOn,hbOn,fun w hwa hwb z hz => ?_⟩
  by_contra hne'
  let zw : W := ⟨z,hne'⟩
  have hAdj : H.Adj (lift w) zw := hz
  have hcw := component_card_two_of_ne H hAdj.ne (ConnectedComponent.sound hAdj.reachable)
  change 2 ≤ Fintype.card (f w) at hcw
  have hw : f w = f a := huniq (f w) (f a) hcw hca
  have hbadCard := card_add_two_le_of_surjective_triple f hsurj hab hwa.symm hwb.symm hw.symm (he.symm.trans hw.symm)
  omega

/-- In a deletion-minimal counterexample every vertex outside a fixed cycle
is a leaf attached directly to that cycle. This uses the local two-neighbor
constraint at each rotation, without invoking a block decomposition. -/
theorem counterexample_off_cycle_is_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hb : G.IsBipartite)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) {t : ℝ} (ht : 0 ≤ t)
    (hbad : adjStopLoss G t < adjStopLoss (pathGraph (Fintype.card V)) t) : by
    classical
    exact (∀ x : V, let H := G.induce {u | u ≠ x};
      ∀ C : H.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
        adjStopLoss C.toSimpleGraph t) →
      ∀ y : V, y ∉ p.support → ∃ x ∈ p.support, G.Adj x y ∧ ∀ z, G.Adj y z → z = x := by
  classical
  intro ih
  have hstep {x y : V} (hx : x ∈ p.support) (hy : y ∉ p.support)
      (hxy : G.Adj x y) : ∀ z, G.Adj y z → z = x := by
    have hr := counterexample_cycle_vertex_only_two_nonleaf_neighbors G hG hb x
      (p.rotate x hx) (Walk.isCycle_rotate hx |>.2 hp) ht hbad (ih x)
    obtain ⟨a,b,_,ha,hb',hleaf⟩ := hr
    let w : G.neighborSet x := ⟨y,hxy⟩
    have ha' : w ≠ a := by
      intro h
      have he : y = a.val := congrArg (fun u : G.neighborSet x => u.val) h
      exact hy ((p.mem_support_rotate_iff x hx).mp (he.symm ▸ ha))
    have hb'' : w ≠ b := by
      intro h
      have he : y = b.val := congrArg (fun u : G.neighborSet x => u.val) h
      exact hy ((p.mem_support_rotate_iff x hx).mp (he.symm ▸ hb'))
    exact hleaf w ha' hb''
  let Q (y : V) := y ∈ p.support ∨ ∃ x ∈ p.support,
    G.Adj x y ∧ ∀ z, G.Adj y z → z = x
  have hclosed {x y : V} (hx : Q x) (hxy : G.Adj x y) : Q y := by
    rcases hx with hx | ⟨z,hz,_,huniq⟩
    · by_cases hy : y ∈ p.support
      · exact Or.inl hy
      · exact Or.inr ⟨x,hx,hxy,hstep hx hy hxy⟩
    · exact Or.inl (huniq y hxy ▸ hz)
  have hw {x y : V} (q : G.Walk x y) (hx : Q x) : Q y := by
    induction q with
    | nil => exact hx
    | cons h _ ih' => exact ih' (hclosed hx h)
  intro y hy
  obtain ⟨q⟩ := hG.preconnected v y
  exact (hw q (Or.inl p.start_mem_support)).resolve_left hy

/-- The induced graph on the support of any cycle of a deletion-minimal
counterexample is connected and has exactly two neighbors at each vertex.
In particular the cycle has no chords. -/
theorem counterexample_cycle_core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hb : G.IsBipartite)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) {t : ℝ} (ht : 0 ≤ t)
    (hbad : adjStopLoss G t < adjStopLoss (pathGraph (Fintype.card V)) t) : by
    classical
    let K := G.induce {x | x ∈ p.support}
    exact (∀ x : V, let H := G.induce {u | u ≠ x};
      ∀ C : H.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
        adjStopLoss C.toSimpleGraph t) → K.Connected ∧ ∀ x, Nat.card (K.neighborSet x) = 2 := by
  classical
  let S : Set V := {x | x ∈ p.support}
  let K := G.induce S
  change (∀ x : V, let H := G.induce {u | u ≠ x};
    ∀ C : H.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
      adjStopLoss C.toSimpleGraph t) → K.Connected ∧ ∀ x, Nat.card (K.neighborSet x) = 2
  intro ih
  have hpair (x : S) : ∃ a b : G.neighborSet x.val, a ≠ b ∧ a.val ∈ S ∧ b.val ∈ S ∧
      ∀ w : G.neighborSet x.val, w ≠ a → w ≠ b → ∀ z, G.Adj w.val z → z = x.val := by
    obtain ⟨a,b,hab,ha,hb',hnew⟩ := counterexample_cycle_vertex_only_two_nonleaf_neighbors
      G hG hb x.val (p.rotate x.val x.property) ((Walk.isCycle_rotate x.property).2 hp) ht hbad (ih x.val)
    exact ⟨a,b,hab,(p.mem_support_rotate_iff _ _).mp ha,(p.mem_support_rotate_iff _ _).mp hb',hnew⟩
  refine ⟨p.connected_induce_support, ?_⟩
  intro x
  obtain ⟨a,b,hab,ha,hb',hrestrict⟩ := hpair x
  let a' : S := ⟨a.val,ha⟩
  let b' : S := ⟨b.val,hb'⟩
  have hab' : a' ≠ b' := fun h => hab (Subtype.ext (congrArg (fun w : S => w.val) h))
  have hNbr : K.neighborSet x = {a',b'} := by
    ext y
    constructor
    · intro hy
      let w : G.neighborSet x.val := ⟨y.val,hy⟩
      by_cases hwa : w = a
      · exact Or.inl (Subtype.ext (congrArg (fun u : G.neighborSet x.val => u.val) hwa))
      by_cases hwb : w = b
      · exact Or.inr (Subtype.ext (congrArg (fun u : G.neighborSet x.val => u.val) hwb))
      obtain ⟨c,d,hcd,_,_,_⟩ := hpair y
      exact False.elim (hcd (Subtype.ext ((hrestrict w hwa hwb c.val c.property).trans
        (hrestrict w hwa hwb d.val d.property).symm)))
    · intro hy
      change y = a' ∨ y = b' at hy
      rcases hy with rfl | rfl
      · exact a.property
      · exact b.property
  rw [hNbr, Nat.card_coe_set_eq]
  exact Set.ncard_pair hab'

open scoped BigOperators in
/-- A leaf at a vertex of degree at least four can be deleted. The sole row
neighbor has at least three other neighbors, which pays for the path endpoint. -/
theorem adjStopLoss_path_le_of_delete_leaf_at_high_degree {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    (hb : G.IsBipartite) {v x : V} (hvx : G.Adj v x)
    (hv : ∀ z, G.Adj v z → z = x) (hx : 4 ≤ Nat.card (G.neighborSet x))
    {t : ℝ} (ht : 0 ≤ t)
    (hprev : (G.induce {u | u ≠ v}).Connected →
      adjStopLoss (pathGraph (Fintype.card {u : V // u ≠ v})) t ≤
        adjStopLoss (G.induce {u | u ≠ v}) t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  classical
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let xx : W := ⟨x,hvx.ne.symm⟩
  have hdeg : G.degree v = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨x,hvx,hv⟩
  have hcard : Nat.card (G.neighborSet v) = 1 := by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    exact hdeg
  have hconn : H.Connected := hG.induce_compl_singleton_of_degree_eq_one hdeg
  have hdegx : 4 ≤ G.degree x := by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hx
    exact hx
  have hmap := G.map_neighborFinset_induce (s := {u : V | u ≠ v}) xx
  change (H.neighborFinset xx).map (.subtype (fun u : V => u ≠ v)) = _ at hmap
  have hinter : G.neighborFinset x ∩ ({u : V | u ≠ v} : Set V).toFinset =
      (G.neighborFinset x).erase v := by
    ext u
    simp [and_comm]
  rw [hinter] at hmap
  have hc := congrArg Finset.card hmap
  simp only [Finset.card_map, Finset.card_erase_of_mem ((G.mem_neighborFinset x v).mpr hvx.symm),
    card_neighborFinset_eq_degree] at hc
  have hx' : (3 : ℝ) ≤ (H.degree xx : ℝ) := by exact_mod_cast (show 3 ≤ H.degree xx by omega)
  have hL := deletionLeverage_ge_neighbor_degrees G v
  have hsingle := Finset.single_le_sum (s := Finset.univ)
    (f := fun w : G.neighborSet v => (H.degree ⟨w.val,w.property.ne.symm⟩ : ℝ))
    (fun _ _ => by positivity) (Finset.mem_univ (⟨x,hvx⟩ : G.neighborSet v))
  have h3 : 3 ≤ deletionLeverage G v := hx'.trans (hsingle.trans hL)
  refine adjStopLoss_path_le_of_delete_endpoint G hb v 1 hcard (by decide) ?_ ht (hprev hconn)
  simp only [Nat.cast_one, div_one]
  linarith only [h3]

/-- At most one off-cycle leaf can attach to each core vertex of a minimal
counterexample: two such leaves force degree four and permit leaf deletion. -/
theorem counterexample_cycle_sparse {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hb : G.IsBipartite)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) {t : ℝ} (ht : 0 ≤ t)
    (hbad : adjStopLoss G t < adjStopLoss (pathGraph (Fintype.card V)) t)
    (ih : by
      classical
      exact ∀ x : V, let H := G.induce {u | u ≠ x};
        ∀ C : H.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
          adjStopLoss C.toSimpleGraph t)
    (ihConn : ∀ y : V, (G.induce {u | u ≠ y}).Connected →
      adjStopLoss (pathGraph (Fintype.card {u : V // u ≠ y})) t ≤
        adjStopLoss (G.induce {u | u ≠ y}) t)
    {x y z : V} (hx : x ∈ p.support) (hy : y ∉ p.support) (hz : z ∉ p.support)
    (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
  classical
  by_contra hyz
  obtain ⟨a,b,hab,ha,hb',_⟩ := counterexample_cycle_vertex_only_two_nonleaf_neighbors
    G hG hb x (p.rotate x hx) ((Walk.isCycle_rotate hx).2 hp) ht hbad (ih x)
  have ha' := (p.mem_support_rotate_iff x hx).mp ha
  have hb'' := (p.mem_support_rotate_iff x hx).mp hb'
  let yy : G.neighborSet x := ⟨y,hxy⟩
  let zz : G.neighborSet x := ⟨z,hxz⟩
  have hyz' : yy ≠ zz := fun h => hyz (congrArg Subtype.val h)
  have not_eq_on (w c : G.neighborSet x) (hw : w.val ∉ p.support)
      (hc : c.val ∈ p.support) : w ≠ c := by
    intro h
    exact hw (h.symm ▸ hc)
  have hya : yy ≠ a := not_eq_on yy a hy ha'
  have hyb : yy ≠ b := not_eq_on yy b hy hb''
  have hza : zz ≠ a := not_eq_on zz a hz ha'
  have hzb : zz ≠ b := not_eq_on zz b hz hb''
  have h4 : 4 ≤ Nat.card (G.neighborSet x) := by
    rw [Nat.card_eq_fintype_card]
    have hbound : ({yy,zz,a,b} : Finset (G.neighborSet x)).card ≤
        (Finset.univ : Finset (G.neighborSet x)).card := Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem (by simp [hyz',hya,hyb]),
      Finset.card_insert_of_notMem (by simp [hza,hzb]), Finset.card_pair hab,
      Finset.card_univ] at hbound
    exact hbound
  obtain ⟨s,_,hsy,hunique⟩ := counterexample_off_cycle_is_leaf G hG hb p hp ht hbad ih y hy
  have hs : x = s := hunique x hxy.symm
  have hyLeaf (w : V) (h : G.Adj y w) : w = x := (hunique w h).trans hs.symm
  exact (not_le_of_gt hbad)
    (adjStopLoss_path_le_of_delete_leaf_at_high_degree G hG hb hxy.symm hyLeaf h4 ht (ihConn y))

open scoped BigOperators in
/-- A degree-two vertex adjacent to two vertices of degree at least three
can be deleted at every threshold. This is the local step for two loaded
cycle vertices at distance two. -/
theorem adjStopLoss_path_le_of_delete_between_loaded {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hb : G.IsBipartite)
    {v a b : V} (hd : Nat.card (G.neighborSet v) = 2)
    (hab : a ≠ b) (ha : G.Adj v a) (hb' : G.Adj v b)
    (hda : 3 ≤ Nat.card (G.neighborSet a)) (hdb : 3 ≤ Nat.card (G.neighborSet b))
    {t : ℝ} (ht : 0 ≤ t)
    (hprev : adjStopLoss (pathGraph (Fintype.card {u : V // u ≠ v})) t ≤
      adjStopLoss (G.induce {u | u ≠ v}) t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  classical
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let N := G.neighborSet v
  let lift (w : N) : W := ⟨w.val,w.property.ne.symm⟩
  let x : N := ⟨a,ha⟩
  let y : N := ⟨b,hb'⟩
  have hxy : x ≠ y := fun h => hab (congrArg Subtype.val h)
  have hdeg (w : N) (hw : 3 ≤ Nat.card (G.neighborSet w.val)) : (2:ℝ) ≤ H.degree (lift w) := by
    have hw' : 3 ≤ G.degree w.val := by
      rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hw
      exact hw
    have hmap := G.map_neighborFinset_induce (s := {u : V | u ≠ v}) (lift w)
    change (H.neighborFinset (lift w)).map (.subtype (fun u : V => u ≠ v)) = _ at hmap
    have hinter : G.neighborFinset w.val ∩ ({u : V | u ≠ v} : Set V).toFinset =
        (G.neighborFinset w.val).erase v := by
      ext u
      simp [and_comm]
    rw [hinter] at hmap
    have h := congrArg Finset.card hmap
    simp only [Finset.card_map,
      Finset.card_erase_of_mem ((G.mem_neighborFinset w.val v).mpr w.property.symm),
      card_neighborFinset_eq_degree] at h
    exact_mod_cast (show 2 ≤ H.degree (lift w) by omega)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({x,y} : Finset N))
    (f := fun w : N => (H.degree (lift w):ℝ)) (fun _ _ _ => by positivity)
  rw [Finset.sum_pair hxy] at hsum
  have hL := deletionLeverage_ge_neighbor_degrees G v
  change (∑ w : N, (H.degree (lift w):ℝ)) ≤ deletionLeverage G v at hL
  have hγ : 4 ≤ deletionLeverage G v := by linarith only [hdeg x hda,hdeg y hdb,hsum,hL]
  apply adjStopLoss_path_le_of_delete_endpoint G hb v 2 hd (by decide) _ ht hprev
  norm_num
  linarith only [hγ]

/-- Deleting an unloaded cycle vertex leaves a connected graph when every
vertex outside the cycle is attached directly to it. -/
theorem connected_delete_unloaded_cycle_vertex {V : Type*} (G : SimpleGraph V)
    {v x : V} (p : G.Walk v v) (hp : p.IsCycle) (hx : x ∈ p.support)
    (hoff : ∀ y, y ∉ p.support → ∃ z ∈ p.support, G.Adj y z)
    (hunloaded : ∀ y, G.Adj x y → y ∈ p.support) :
    (G.induce {u | u ≠ x}).Connected := by
  classical
  let W := {u : V // u ≠ x}
  let H : SimpleGraph W := G.induce {u | u ≠ x}
  let q := p.rotate x hx
  have hq : q.IsCycle := (Walk.isCycle_rotate hx).2 hp
  obtain ⟨a, b, _, _, ha, _⟩ := delete_cycle_neighbor_collision_on_cycle G x q hq
  let root : W := ⟨a.val, a.property.ne.symm⟩
  have hroot (y : W) : H.Reachable y root := by
    by_cases hy : y.val ∈ p.support
    · exact cycle_support_delete_reachable G q hq ((p.mem_support_rotate_iff x hx).2 hy)
        ha y.property root.property
    · obtain ⟨z, hz, hyz⟩ := hoff y.val hy
      have hzx : z ≠ x := by
        intro he
        exact hy (hunloaded _ (he ▸ hyz.symm))
      have hadj : H.Adj y ⟨z, hzx⟩ := hyz
      exact hadj.reachable.trans (cycle_support_delete_reachable G q hq
        ((p.mem_support_rotate_iff x hx).2 hz) ha hzx root.property)
  have : Nonempty W := ⟨root⟩
  exact ⟨fun y z => (hroot y).trans (hroot z).symm⟩

/-- If an unloaded core vertex is adjacent to two loaded core vertices, the
actual graph satisfies the comparison by deleting the middle vertex. -/
theorem counterexample_no_loaded_pair_through_unloaded {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected) (hb : G.IsBipartite)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) {t : ℝ} (ht : 0 ≤ t)
    (hbad : adjStopLoss G t < adjStopLoss (pathGraph (Fintype.card V)) t)
    (ih : by
      classical
      exact ∀ x : V, let H := G.induce {u | u ≠ x};
        ∀ C : H.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
          adjStopLoss C.toSimpleGraph t)
    (ihConn : ∀ y : V, (G.induce {u | u ≠ y}).Connected →
      adjStopLoss (pathGraph (Fintype.card {u : V // u ≠ y})) t ≤
        adjStopLoss (G.induce {u | u ≠ y}) t)
    {x a b α β : V} (hx : x ∈ p.support) (ha : a ∈ p.support) (hbOn : b ∈ p.support)
    (hab : a ≠ b) (hxa : G.Adj x a) (hxb : G.Adj x b)
    (hα : α ∉ p.support) (hβ : β ∉ p.support) (haα : G.Adj a α) (hbβ : G.Adj b β)
    (hunloaded : ∀ y, G.Adj x y → y ∈ p.support) : False := by
  classical
  let S : Set V := {y | y ∈ p.support}
  let K : SimpleGraph S := G.induce S
  have hc := (counterexample_cycle_core G hG hb p hp ht hbad ih).2
  change ∀ y : S, Nat.card (K.neighborSet y) = 2 at hc
  let xx : S := ⟨x,hx⟩
  have hsub : G.neighborSet xx.val ⊆ S := fun y hy => hunloaded y hy
  have hd : Nat.card (G.neighborSet x) = 2 := by
    have hdeg := G.degree_induce_of_neighborSet_subset (s := S) (v := xx) hsub
    have hk := hc xx
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hk ⊢
    exact hdeg.symm.trans hk
  have hloaded {y z : V} (hy : y ∈ p.support) (hz : z ∉ p.support) (hyz : G.Adj y z) :
      3 ≤ Nat.card (G.neighborSet y) := by
    obtain ⟨c,d,hcd,hc',hd',_⟩ := counterexample_cycle_vertex_only_two_nonleaf_neighbors
      G hG hb y (p.rotate y hy) ((Walk.isCycle_rotate hy).2 hp) ht hbad (ih y)
    let zz : G.neighborSet y := ⟨z,hyz⟩
    have hne (w : G.neighborSet y) (hw : w.val ∈ (p.rotate y hy).support) : zz ≠ w := by
      intro he
      have hz' : zz.val ∈ (p.rotate y hy).support := he.symm ▸ hw
      exact hz ((p.mem_support_rotate_iff y hy).mp hz')
    have h := Finset.card_le_card (Finset.subset_univ ({zz,c,d} : Finset (G.neighborSet y)))
    rw [Finset.card_insert_of_notMem (by simp [hne c hc',hne d hd']), Finset.card_pair hcd,
      Finset.card_univ] at h
    rwa [Nat.card_eq_fintype_card]
  have hoff (y : V) (hy : y ∉ p.support) : ∃ z ∈ p.support, G.Adj y z := by
    obtain ⟨z,hz,hzy,_⟩ := counterexample_off_cycle_is_leaf G hG hb p hp ht hbad ih y hy
    exact ⟨z,hz,hzy.symm⟩
  have hconn := connected_delete_unloaded_cycle_vertex G p hp hx hoff hunloaded
  exact (not_le_of_gt hbad) (adjStopLoss_path_le_of_delete_between_loaded G hb hd hab hxa hxb
    (hloaded ha hα haα) (hloaded hbOn hβ hbβ) ht (ihConn x hconn))

open scoped BigOperators in
/-- The nonisolated remainder after deleting a loaded core vertex is a single
component: the only vertex outside it is the leaf of the deleted vertex. -/
theorem exists_component_delete_loaded_cycle_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    {v x ℓ : V} (p : G.Walk v v) (hp : p.IsCycle) (hx : x ∈ p.support)
    (hℓ : ℓ ∉ p.support) (hxℓ : G.Adj x ℓ) (hleaf : ∀ z, G.Adj ℓ z → z = x)
    (hoff : ∀ y, y ∉ p.support → ∃ z ∈ p.support, G.Adj y z)
    (hsparse : ∀ y, y ∉ p.support → G.Adj x y → y = ℓ) : by
    classical
    let H := G.induce {u | u ≠ x}
    exact ∃ C : H.ConnectedComponent, Fintype.card C + 2 = Fintype.card V := by
  classical
  let W := {u : V // u ≠ x}
  let H : SimpleGraph W := G.induce {u | u ≠ x}
  change ∃ C : H.ConnectedComponent, Fintype.card C + 2 = Fintype.card V
  let q := p.rotate x hx
  have hq : q.IsCycle := (Walk.isCycle_rotate hx).2 hp
  obtain ⟨a,_,_,_,ha,_⟩ := delete_cycle_neighbor_collision_on_cycle G x q hq
  let r : W := ⟨a.val,a.property.ne.symm⟩
  let l : W := ⟨ℓ,hxℓ.ne.symm⟩
  let C := H.connectedComponentMk r
  have hrl : r ≠ l := by
    intro he
    have he' : a.val = ℓ := congrArg (fun w : W => w.val) he
    exact hℓ (he' ▸ ((p.mem_support_rotate_iff x hx).mp ha))
  have hreach (y : W) (hne : y ≠ l) : H.Reachable y r := by
    by_cases hy : y.val ∈ p.support
    · exact cycle_support_delete_reachable G q hq ((p.mem_support_rotate_iff x hx).2 hy)
        ha y.property r.property
    · obtain ⟨z,hz,hyz⟩ := hoff y.val hy
      have hzx : z ≠ x := fun he => hne (Subtype.ext (hsparse y.val hy (he ▸ hyz.symm)))
      have hAdj : H.Adj y ⟨z,hzx⟩ := hyz
      exact hAdj.reachable.trans (cycle_support_delete_reachable G q hq
        ((p.mem_support_rotate_iff x hx).2 hz) ha hzx r.property)
  have hzero : H.degree l = 0 := by
    by_contra! hn
    obtain ⟨z,hz⟩ := (H.degree_pos_iff_exists_adj l).mp (Nat.pos_of_ne_zero hn)
    exact z.property (hleaf z.val hz)
  have he : C.supp = {y : W | y ≠ l} := by
    ext y
    constructor
    · intro hy heq
      have heq' : H.connectedComponentMk y = C := (ConnectedComponent.mem_supp_iff C y).mp hy
      have hr' : H.Reachable l r := heq ▸ ConnectedComponent.exact heq'
      exact (H.not_reachable_of_left_degree_zero hrl.symm hzero) hr'
    · intro hy
      exact (ConnectedComponent.mem_supp_iff C y).mpr (ConnectedComponent.sound (hreach y hy))
  refine ⟨C,?_⟩
  have hh : Nat.card C = Nat.card {y : W // y ≠ l} := by
    change Nat.card C.supp = Nat.card {y : W // y ≠ l}
    rw [he]
    rfl
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hh
  have hw : Fintype.card W + 1 = Fintype.card V := card_delete_add_one x
  have hwl : Fintype.card {y : W // y ≠ l} + 1 = Fintype.card W := card_delete_add_one l
  omega

private theorem cardinal_neighbors_delete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v w : V} (h : G.Adj v w) : by
    classical
    let H := G.induce {u | u ≠ v}
    exact H.degree ⟨w,h.ne.symm⟩ + 1 = Nat.card (G.neighborSet w) := by
  classical
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let z : W := ⟨w,h.ne.symm⟩
  change H.degree z + 1 = _
  have hm := G.map_neighborFinset_induce (s := {u : V | u ≠ v}) z
  have he : G.neighborFinset w ∩ ({u : V | u ≠ v} : Set V).toFinset =
      (G.neighborFinset w).erase v := by
    ext u
    simp [and_comm]
  change (H.neighborFinset z).map (.subtype (fun u : V => u ≠ v)) = _ at hm
  rw [he] at hm
  have hh := congrArg Finset.card hm
  simp only [Finset.card_map,
    Finset.card_erase_of_mem ((G.mem_neighborFinset w v).mpr h.symm),
    card_neighborFinset_eq_degree] at hh
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hp := G.degree_pos_iff_exists_adj w |>.2 ⟨v,h.symm⟩
  omega

open scoped BigOperators in
/-- Two distinct cycle neighbors, one loaded and the other still of degree at
least two, give the leverage needed for adjacent-loaded deletion. -/
theorem deletionLeverage_ge_three_of_adjacent_loaded {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v a b : V} (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b)
    (ha : 3 ≤ Nat.card (G.neighborSet a)) (hb : 2 ≤ Nat.card (G.neighborSet b)) :
    3 ≤ deletionLeverage G v := by
  classical
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let N := G.neighborSet v
  let lift (w : N) : W := ⟨w.val,w.property.ne.symm⟩
  let x : N := ⟨a,hva⟩
  let y : N := ⟨b,hvb⟩
  have hxy : x ≠ y := fun h => hab (congrArg Subtype.val h)
  have hx : H.degree (lift x) + 1 = Nat.card (G.neighborSet a) := cardinal_neighbors_delete G hva
  have hy : H.degree (lift y) + 1 = Nat.card (G.neighborSet b) := cardinal_neighbors_delete G hvb
  have hx' : (2 : ℝ) ≤ H.degree (lift x) := by exact_mod_cast (show 2 ≤ H.degree (lift x) by omega)
  have hy' : (1 : ℝ) ≤ H.degree (lift y) := by exact_mod_cast (show 1 ≤ H.degree (lift y) by omega)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({x,y} : Finset N))
    (f := fun w : N => (H.degree (lift w):ℝ)) (fun _ _ _ => by positivity)
  rw [Finset.sum_pair hxy] at hsum
  have hL := deletionLeverage_ge_neighbor_degrees G v
  change (∑ w : N, (H.degree (lift w):ℝ)) ≤ deletionLeverage G v at hL
  linarith only [hx',hy',hsum,hL]

/-- Adjacent loaded core vertices cannot occur in a deletion-minimal counterexample. -/
theorem counterexample_no_adjacent_loaded {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hb : G.IsBipartite)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) {t : ℝ} (ht : 0 ≤ t)
    (hbad : adjStopLoss G t < adjStopLoss (pathGraph (Fintype.card V)) t)
    (ih : by
      classical
      exact ∀ x : V, let H := G.induce {u | u ≠ x};
        ∀ C : H.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
          adjStopLoss C.toSimpleGraph t)
    (ihConn : ∀ y : V, (G.induce {u | u ≠ y}).Connected →
      adjStopLoss (pathGraph (Fintype.card {u : V // u ≠ y})) t ≤
        adjStopLoss (G.induce {u | u ≠ y}) t)
    {x y ℓ m : V} (hx : x ∈ p.support) (hy : y ∈ p.support)
    (hxy : G.Adj x y) (hℓ : ℓ ∉ p.support) (hm : m ∉ p.support)
    (hxℓ : G.Adj x ℓ) (hym : G.Adj y m) : False := by
  classical
  let S : Set V := {z | z ∈ p.support}
  let K : SimpleGraph S := G.induce S
  let X : S := ⟨x,hx⟩
  let Y : S := ⟨y,hy⟩
  have hcore := (counterexample_cycle_core G hG hb p hp ht hbad ih).2
  change ∀ z : S, Nat.card (K.neighborSet z) = 2 at hcore
  have hcount (z : S) : Nat.card (G.neighborSet z.val) = 2 + Nat.card {w : G.neighborSet z.val // w.val ∉ S} := by
    let N := G.neighborSet z.val
    let e : K.neighborSet z ≃ {w : N // w.val ∈ S} :=
      { toFun := fun w => ⟨⟨w.val.val,w.property⟩,w.val.property⟩
        invFun := fun w => ⟨⟨w.val.val,w.property⟩,w.val.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← hcore z, Nat.card_congr e, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun w : N => w.val ∈ S)).symm
  have huniq (w : V) (hw : w ∉ p.support) (hadj : G.Adj x w) : w = ℓ :=
    counterexample_cycle_sparse G hG hb p hp ht hbad ih ihConn hx hw hℓ hadj hxℓ
  have hxd : Nat.card (G.neighborSet x) = 3 := by
    have h1 : Nat.card {w : G.neighborSet x // w.val ∉ S} = 1 := by
      have : Unique {w : G.neighborSet x // w.val ∉ S} :=
        { default := ⟨⟨ℓ,hxℓ⟩,hℓ⟩
          uniq := fun w => Subtype.ext (Subtype.ext (huniq w.val.val w.property w.val.property)) }
      exact Nat.card_unique
    rw [hcount X, h1]
  have hyd : 3 ≤ Nat.card (G.neighborSet y) := by
    have h1 : 0 < Nat.card {w : G.neighborSet y // w.val ∉ S} := Nat.card_pos_iff.mpr
      ⟨⟨⟨⟨m,hym⟩,hm⟩⟩, inferInstance⟩
    have he := hcount Y
    change Nat.card (G.neighborSet y) = 2 + Nat.card {w : G.neighborSet y // w.val ∉ S} at he
    omega
  let A : K.neighborSet X := ⟨Y,hxy⟩
  have htwo : 1 < Fintype.card (K.neighborSet X) := by
    rw [← Nat.card_eq_fintype_card, hcore X]
    decide
  obtain ⟨B,hBA⟩ : ∃ B : K.neighborSet X, B ≠ A := by
    obtain ⟨b,c,hbc⟩ := Fintype.exists_pair_of_one_lt_card htwo
    by_cases h : b = A
    · exact ⟨c,fun he => hbc (h.trans he.symm)⟩
    · exact ⟨b,h⟩
  have hneq : y ≠ B.val.val := by
    intro h
    exact hBA (Subtype.ext (Subtype.ext h.symm))
  have hbAdj : G.Adj x B.val.val := B.property
  have hbd : 2 ≤ Nat.card (G.neighborSet B.val.val) := by rw [hcount B.val]; omega
  have hγ := deletionLeverage_ge_three_of_adjacent_loaded G hneq hxy hbAdj hyd hbd
  have hoff (w : V) (hw : w ∉ p.support) : ∃ z ∈ p.support, G.Adj w z ∧ ∀ k, G.Adj w k → k = z := by
    obtain ⟨z,hz,hzw,hunique⟩ := counterexample_off_cycle_is_leaf G hG hb p hp ht hbad ih w hw
    exact ⟨z,hz,hzw.symm,hunique⟩
  obtain ⟨z,_,_,hlf⟩ := hoff ℓ hℓ
  have hzx : x = z := hlf x hxℓ.symm
  have hleaf (w : V) (hw : G.Adj ℓ w) : w = x := (hlf w hw).trans hzx.symm
  obtain ⟨C,hC⟩ := exists_component_delete_loaded_cycle_vertex G p hp hx hℓ hxℓ hleaf
    (fun w hw => by obtain ⟨z,hz,haz,_⟩ := hoff w hw; exact ⟨z,hz,haz⟩) huniq
  let H := G.induce {u | u ≠ x}
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  have hsmall := ih x C
  have hbound : adjStopLoss C.toSimpleGraph t ≤ adjStopLoss H t := by
    rw [adjStopLoss_components H]
    refine Finset.single_le_sum (f := fun E : H.ConnectedComponent => adjStopLoss E.toSimpleGraph t)
      (fun E _ => ?_) (Finset.mem_univ C)
    unfold adjStopLoss stopLoss
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 1 ≤ Fintype.card C := by
    have := C.connected_toSimpleGraph.nonempty
    exact Fintype.card_pos
  exact (not_le_of_gt hbad) (adjStopLoss_path_le_of_delete_loaded_adjacent G hb x (Fintype.card C)
    hxd hγ hpos hC ht (hsmall.trans hbound))

/-- In the cycle core, two distinct loaded vertices cannot be joined by one
or two core edges. If the middle vertex of a two-edge walk is loaded, the
adjacent-loaded exclusion already applies. -/
theorem counterexample_loaded_three_separated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hb : G.IsBipartite)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) {t : ℝ} (ht : 0 ≤ t)
    (hbad : adjStopLoss G t < adjStopLoss (pathGraph (Fintype.card V)) t)
    (ih : by
      classical
      exact ∀ x : V, let H := G.induce {u | u ≠ x};
        ∀ C : H.ConnectedComponent, adjStopLoss (pathGraph (Fintype.card C)) t ≤
          adjStopLoss C.toSimpleGraph t)
    (ihConn : ∀ y : V, (G.induce {u | u ≠ y}).Connected →
      adjStopLoss (pathGraph (Fintype.card {u : V // u ≠ y})) t ≤
        adjStopLoss (G.induce {u | u ≠ y}) t)
    {a b ℓ m : V} (ha : a ∈ p.support) (hb' : b ∈ p.support) (hab : a ≠ b)
    (hℓ : ℓ ∉ p.support) (hm : m ∉ p.support) (haℓ : G.Adj a ℓ) (hbm : G.Adj b m) :
    ¬ G.Adj a b ∧ ¬ ∃ x ∈ p.support, G.Adj x a ∧ G.Adj x b := by
  refine ⟨fun h => counterexample_no_adjacent_loaded G hG hb p hp ht hbad ih ihConn
    ha hb' h hℓ hm haℓ hbm, ?_⟩
  rintro ⟨x,hx,hxa,hxb⟩
  have hxunloaded (z : V) (hxz : G.Adj x z) : z ∈ p.support := by
    by_contra hz
    exact counterexample_no_adjacent_loaded G hG hb p hp ht hbad ih ihConn
      hx ha hxa hz hℓ hxz haℓ
  exact counterexample_no_loaded_pair_through_unloaded G hG hb p hp ht hbad ih ihConn
    hx ha hb' hab hxa hxb hℓ hm haℓ hbm hxunloaded

end PathEnergy
