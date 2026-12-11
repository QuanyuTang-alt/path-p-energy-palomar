module

public import PathEnergy.CycleStopLoss
public import PathEnergy.StopLossDeletion
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! Coordinate the chordless support of a cycle, and transfer the comparison
for a standard pure even cycle to any isomorphic graph. -/

public noncomputable section

open SimpleGraph

namespace PathEnergy

theorem adjStopLoss_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t : ℝ) : adjStopLoss G t = adjStopLoss H t := by
  classical
  have hpoly : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
    rw [← SimpleGraph.Iso.reindex_adjMatrix ℝ e, Matrix.charpoly_reindex]
  have hG : adjStopLoss G t = ((G.adjMatrix ℝ).charpoly.roots.map (fun x => stopLoss (x^2) t)).sum := by
    rw [(G.isHermitian_adjMatrix ℝ).roots_charpoly_eq_eigenvalues₀, Multiset.map_map]
    rfl
  have hH : adjStopLoss H t = ((H.adjMatrix ℝ).charpoly.roots.map (fun x => stopLoss (x^2) t)).sum := by
    rw [(H.isHermitian_adjMatrix ℝ).roots_charpoly_eq_eigenvalues₀, Multiset.map_map]
    rfl
  rw [hG, hH, hpoly]

private theorem cycle_adj_step {V : Type*} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : p.IsCycle) {i j : Fin p.length}
    (h : (j-i).val = 1) : G.Adj (p.getVert i) (p.getVert j) := by
  rcases Nat.lt_or_ge j i with hij | hij
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij)] at h
    rw [show i = p.length - 1 by omega, show ↑j = 0 by omega, Walk.getVert_zero]
    exact p.adj_penultimate hp.not_nil
  · grind [Walk.adj_getVert_succ, Fin.sub_val_of_le]

/-- Explicit coordinates retain the ordering of the given closed walk. The
assumption on the induced core excludes any edge other than the cycle edges. -/
theorem cycle_core_coordinates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v : V} (p : G.Walk v v) (hp : p.IsCycle)
    (hdeg : ∀ x : {x : V // x ∈ p.support},
      Nat.card ((G.induce {y | y ∈ p.support}).neighborSet x) = 2) :
    ∃ e : cycleGraph p.length ≃g G.induce {x | x ∈ p.support},
      ∀ i : Fin p.length, (e i).val = p.getVert i := by
  classical
  let S := {x : V // x ∈ p.support}
  let f : Fin p.length → S := fun i => ⟨p.getVert i,p.getVert_mem_support i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      apply Fin.ext
      exact hp.getVert_injOn' (by change i.val ≤ p.length-1; omega)
        (by change j.val ≤ p.length-1; omega) (congrArg Subtype.val hij)
    · intro x
      obtain ⟨i,he,hi⟩ := Walk.mem_support_iff_exists_getVert.mp x.property
      by_cases H : i < p.length
      · exact ⟨⟨i,H⟩,Subtype.ext he⟩
      · have hx : i = p.length := by omega
        have hn := hp.three_le_length
        refine ⟨⟨0,by omega⟩,Subtype.ext ?_⟩
        change p.getVert 0 = x.val
        simpa [hx,Walk.getVert_length] using he
  let e := Equiv.ofBijective f hf
  let K : SimpleGraph (Fin p.length) := (G.induce {x | x ∈ p.support}).comap e
  have hle : cycleGraph p.length ≤ K := by
    intro i j hij
    change G.Adj (p.getVert i) (p.getVert j)
    rcases cycleGraph_adj'.mp hij with h | h
    · exact (cycle_adj_step p hp h).symm
    · exact cycle_adj_step p hp h
  have hdK (i : Fin p.length) : K.degree i = 2 := by
    let e' : K.neighborSet i ≃ (G.induce {x | x ∈ p.support}).neighborSet (e i) :=
      { toFun := fun j => ⟨e j.val,j.property⟩
        invFun := fun j => ⟨e.symm j.val, by
          change (G.induce {x | x ∈ p.support}).Adj (e i) (e (e.symm j.val))
          rw [e.apply_symm_apply]; exact j.property⟩
        left_inv := fun j => Subtype.ext (e.symm_apply_apply j.val)
        right_inv := fun j => Subtype.ext (e.apply_symm_apply j.val) }
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_congr e']
    exact hdeg (e i)
  have hdC (i : Fin p.length) : (cycleGraph p.length).degree i = 2 := by
    have hn := hp.three_le_length
    obtain ⟨k, hk⟩ : ∃ k, p.length = k+3 := ⟨p.length-3,by omega⟩
    revert i
    rw [hk]
    intro i
    exact cycleGraph_degree_three_le
  have heq : cycleGraph p.length = K := by
    ext i j
    have hsub : (cycleGraph p.length).neighborFinset i ⊆ K.neighborFinset i := by
      intro w hw
      exact (K.mem_neighborFinset i w).mpr (hle (((cycleGraph p.length).mem_neighborFinset i w).mp hw))
    have hcard : (K.neighborFinset i).card ≤ ((cycleGraph p.length).neighborFinset i).card := by
      change K.degree i ≤ (cycleGraph p.length).degree i
      rw [hdK,hdC]
    rw [← (cycleGraph p.length).mem_neighborFinset i j, ← K.mem_neighborFinset i j,
      Finset.eq_of_subset_of_card_le hsub hcard]
  refine ⟨⟨e,?_⟩,fun _ => rfl⟩
  intro i j
  change K.Adj i j ↔ (cycleGraph p.length).Adj i j
  rw [heq]

/-- A bipartite graph whose entire vertex set is a chordless cycle satisfies
all the nonnegative-threshold comparisons. -/
theorem adjStopLoss_path_le_of_spanning_chordless_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hb : G.IsBipartite) {v : V} (p : G.Walk v v) (hp : p.IsCycle)
    (hcover : ∀ x, x ∈ p.support)
    (hdeg : ∀ x : {x : V // x ∈ p.support},
      Nat.card ((G.induce {y | y ∈ p.support}).neighborSet x) = 2)
    {t : ℝ} (ht : 0 ≤ t) : adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  classical
  obtain ⟨e, _⟩ := cycle_core_coordinates G p hp hdeg
  let es : G.induce {x | x ∈ p.support} ≃g G :=
    ⟨{ toFun := Subtype.val, invFun := fun x => ⟨x,hcover x⟩,
       left_inv := fun _ => rfl, right_inv := fun _ => rfl },fun {_ _} => Iff.rfl⟩
  let E := e.trans es
  have hcard : p.length = Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_congr E.toEquiv
  have hs := adjStopLoss_iso E t
  obtain ⟨c⟩ := hb
  let cc : G.Coloring Bool := recolorOfEquiv G finTwoEquiv c
  have hEven : Even p.length := (cc.even_length_iff_congr p).mpr Iff.rfl
  obtain ⟨m, hm⟩ := hEven
  have hlen : p.length = 2*m := by omega
  have hge := hp.three_le_length
  rw [← hcard,← hs,hlen]
  exact adjStopLoss_path_le_evenCycle m (by omega) ht

end PathEnergy
