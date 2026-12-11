module

public import PathEnergy.TreeShiftIteration
public import PathEnergy.StopLossReduction
public import PathEnergy.BipartiteResolvent
import Mathlib.Tactic

/-! Theorem 1.3 of Liu and Tang, arXiv:2605.22730v3. -/

public noncomputable section
open SimpleGraph

namespace PathEnergy

/-- A finite connected bipartite graph dominates its same-order path in
second-order stop-loss at every nonnegative threshold. -/
theorem adjStopLoss_path_le_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hb : G.IsBipartite) {t : ℝ} (ht : 0 ≤ t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  by_contra! h
  obtain ⟨W, hW, hD, T, hT, _, hbad⟩ := exists_tree_adjStopLoss_counterexample G hG hb ht h
  letI := hW
  letI := hD
  exact hbad.not_ge (adjStopLoss_path_le_tree T hT ht)

/-- Theorem 1.3: among all finite simple connected graphs of a given order,
the path minimizes the adjacency `p`-energy for every real `p ≥ 2`.
For `p > 2`, equality holds exactly for graphs isomorphic to the path. -/
theorem path_minimality {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) {p : ℝ} (hp : 2 ≤ p) :
    pathEnergy (Fintype.card V) p ≤ energy G p ∧
      (2 < p → (energy G p = pathEnergy (Fintype.card V) p ↔
        Nonempty (G ≃g pathGraph (Fintype.card V)))) := by
  by_cases h : p ≤ 4
  · exact path_minimality_two_to_four G hG hp h
  have h₄ : 4 < p := lt_of_not_ge h
  obtain ⟨c,hc,hbc⟩ := exists_connected_bipartite_cut G hG
  have hcut := energy_cut_le G c (show 1 < p by linarith)
  have hpath := path_energy_compare_of_adjStopLoss (cutGraph G c) hc h₄
    (fun _ ht => adjStopLoss_path_le_bipartite (cutGraph G c) hc hbc ht)
  refine ⟨hpath.1.trans hcut.1, fun _ => ⟨?_, energy_eq_of_iso_path G p⟩⟩
  intro he
  have hEq : energy (cutGraph G c) p = energy G p :=
    le_antisymm hcut.1 (he ▸ hpath.1)
  have hi := hpath.2.mp (hEq.trans he)
  rwa [hcut.2 hEq] at hi

end PathEnergy
