module

public import PathEnergy.MainTheorem

public noncomputable section

namespace PathEnergy

/-- Theorem 1.3 of Liu and Tang, with the inequality for every real exponent
at least two and the equality characterization strictly above two. -/
theorem theorem_1_3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) {p : ℝ} (hp : 2 ≤ p) :
    pathEnergy (Fintype.card V) p ≤ energy G p ∧
      (2 < p → (energy G p = pathEnergy (Fintype.card V) p ↔
        Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)))) :=
  path_minimality G hG hp

end PathEnergy
