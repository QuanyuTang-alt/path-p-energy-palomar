module

public import PathEnergy.SunIncidence

/-! A least-order obstruction to the full stop-loss comparison must be a tree
with a branching vertex. This is a reduction, not the main theorem. -/

public noncomputable section

open SimpleGraph

namespace PathEnergy

universe u

/-- A fixed-threshold counterexample of least order is necessarily acyclic. -/
theorem acyclic_of_minimal_adjStopLoss_counterexample {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hb : G.IsBipartite) {t : ℝ} (ht : 0 ≤ t)
    (hbad : adjStopLoss G t < adjStopLoss (pathGraph (Fintype.card V)) t)
    (hsmall : ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W < Fintype.card V →
      ∀ H : SimpleGraph W, H.Connected → H.IsBipartite →
      adjStopLoss (pathGraph (Fintype.card W)) t ≤ adjStopLoss H t) : G.IsAcyclic := by
  classical
  by_contra hc
  have hlt (x : V) : Fintype.card {u : V // u ≠ x} < Fintype.card V := by
    have hx := card_delete_add_one x
    omega
  apply hbad.not_ge (adjStopLoss_path_le_of_cyclic_delete_induction G hG hb hc ht ?_ ?_)
  · intro x
    dsimp only
    intro C
    have hc' : Fintype.card C ≤ Fintype.card {u : V // u ≠ x} :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    apply hsmall C (hc'.trans_lt (hlt x)) _ C.connected_toSimpleGraph
    obtain ⟨c⟩ := hb
    exact ⟨Coloring.mk (fun u => c u.val.val) (fun h => c.valid h)⟩
  · intro x hh
    apply hsmall _ (hlt x) _ hh
    obtain ⟨c⟩ := hb
    exact ⟨Coloring.mk (fun u => c u.val) (fun h => c.valid h)⟩

/-- Any obstruction yields a bipartite tree obstruction at the same threshold.
The finite least-order argument uses actual smaller graphs, not a hypothesis
about the spectrum of the input graph. -/
theorem exists_tree_adjStopLoss_counterexample {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hb : G.IsBipartite) {t : ℝ} (ht : 0 ≤ t)
    (hbad : adjStopLoss G t < adjStopLoss (pathGraph (Fintype.card V)) t) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (T : SimpleGraph W),
      T.IsTree ∧ Fintype.card W ≤ Fintype.card V ∧
        adjStopLoss T t < adjStopLoss (pathGraph (Fintype.card W)) t := by
  classical
  let P (n : ℕ) := ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
    Fintype.card W = n ∧ H.Connected ∧ H.IsBipartite ∧ adjStopLoss H t < adjStopLoss (pathGraph n) t
  have h : ∃ n, P n := ⟨_, V, inferInstance, inferInstance, G, rfl, hG, hb, hbad⟩
  obtain ⟨W, iW, iD, H, hcard, hh, hhb, hH⟩ := Nat.find_spec h
  letI := iW
  letI := iD
  have hH' : adjStopLoss H t < adjStopLoss (pathGraph (Fintype.card W)) t := hcard.symm ▸ hH
  have ha := acyclic_of_minimal_adjStopLoss_counterexample H hh hhb ht hH' (by
    intro U _ _ hle J hc hbJ
    by_contra! hj
    have hJ : P (Fintype.card U) := ⟨U,inferInstance,inferInstance,J,rfl,hc,hbJ,hj⟩
    exact (not_lt_of_ge (Nat.find_min' h hJ)) (hcard ▸ hle))
  exact ⟨W,iW,iD,H,⟨hh,ha⟩, hcard.symm ▸ Nat.find_min' h ⟨V,inferInstance,inferInstance,G,rfl,hG,hb,hbad⟩, hH'⟩

end PathEnergy
