module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Theorem 1.3 of Yinchen Liu and Quanyu Tang, arXiv:2605.22730v3.
The spectrum is the real adjacency spectrum with multiplicities. The path
has exactly as many vertices as the input graph. At exponent two the
statement asserts the inequality but makes no uniqueness claim. -/

@[expose] public noncomputable section
open scoped BigOperators

namespace PathEnergy

/-- The adjacency eigenvalues, in descending order with multiplicity. -/
def adjacencyEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Fin (Fintype.card V) → ℝ := by
  classical
  exact (G.isHermitian_adjMatrix ℝ).eigenvalues₀

/-- The adjacency p-energy. -/
def energy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : ℝ) : ℝ :=
  ∑ i, |adjacencyEigenvalues G i| ^ p

/-- The path comparator. -/
def pathEnergy (n : ℕ) (p : ℝ) : ℝ := energy (SimpleGraph.pathGraph n) p

/-- Among finite simple connected graphs, paths minimize the adjacency p-energy.
For an exponent strictly larger than two, equality characterizes the path. -/
theorem theorem_1_3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) {p : ℝ} (hp : 2 ≤ p) :
    pathEnergy (Fintype.card V) p ≤ energy G p ∧
      (2 < p → (energy G p = pathEnergy (Fintype.card V) p ↔
        Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)))) := by
  sorry

end PathEnergy
