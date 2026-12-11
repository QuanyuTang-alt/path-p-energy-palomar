module

public import PathEnergy.TreePath
public import PathEnergy.StopLossComparison
import Mathlib.Tactic

/-! Application of the scalar stop-loss principle to the actual graph spectrum. -/

@[expose] public noncomputable section

open SimpleGraph
open scoped BigOperators

namespace PathEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The second-order stop-loss sum over the full squared adjacency spectrum.
For a bipartite graph this is twice the sum over the positive squared singular
values of its biadjacency matrix when the threshold is nonnegative. -/
def adjStopLoss (G : SimpleGraph V) (t : ℝ) : ℝ :=
  ∑ i, stopLoss ((adjacencyEigenvalues G i)^2) t

/-- Rewrite the adjacency energy as a real power sum of its squared eigenvalues. -/
theorem energy_eq_squared_powerSum (G : SimpleGraph V) (p : ℝ) :
    energy G p = ∑ i, ((adjacencyEigenvalues G i)^2) ^ (p / 2) := by
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  rw [← sq_abs (adjacencyEigenvalues G i), ← Real.rpow_ofNat,
    ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  ring

/-- The analytic end of Section 7 for `p > 4`, separated from the graph-specific
stop-loss domination. The antecedent is not asserted by this theorem. -/
theorem path_energy_compare_of_adjStopLoss (G : SimpleGraph V) (hG : G.Connected)
    {p : ℝ} (hp : 4 < p)
    (h : ∀ t ≥ 0, adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t) :
    pathEnergy (Fintype.card V) p ≤ energy G p ∧
      (energy G p = pathEnergy (Fintype.card V) p ↔
        Nonempty (G ≃g pathGraph (Fintype.card V))) := by
  let P := pathGraph (Fintype.card V)
  let u := fun i => (adjacencyEigenvalues G i)^2
  let v := fun j => (adjacencyEigenvalues P j)^2
  have hstop := powerSum_compare_of_stopLoss u v (fun i => sq_nonneg _) (fun j => sq_nonneg _)
    (α := p / 2) (by linarith) (by simpa only [u, v, adjStopLoss, P] using h)
  have hu4 : (∑ i, (u i)^2) = energy G 4 := by
    rw [energy_eq_squared_powerSum]
    norm_num [u, Real.rpow_natCast]
  have hv4 : (∑ j, (v j)^2) = pathEnergy (Fintype.card V) 4 := by
    change _ = energy P 4
    rw [energy_eq_squared_powerSum]
    norm_num [v, Real.rpow_natCast]
  have hup : energy G p = ∑ i, u i ^ (p / 2) := energy_eq_squared_powerSum G p
  have hvp : pathEnergy (Fintype.card V) p = ∑ j, v j ^ (p / 2) :=
    energy_eq_squared_powerSum P p
  refine ⟨by simpa only [← hup, ← hvp] using hstop.1, ?_, energy_eq_of_iso_path G p⟩
  intro he
  by_contra hne
  have h4 := lt_of_le_of_ne (path_minimality_four G hG)
    (fun hh => hne ((energy_four_eq_iff_iso_path G hG).mp hh.symm))
  have hs := hstop.2 (by simpa only [hu4, hv4] using h4)
  rw [← hup, ← hvp, he] at hs
  exact (lt_irrefl _ hs)

end PathEnergy
