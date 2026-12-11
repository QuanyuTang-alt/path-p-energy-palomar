module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! The actual adjacency spectrum and its real power sums. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace PathEnergy

/-- The eigenvalues of the real adjacency matrix, in descending order with multiplicity. -/
def adjacencyEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Fin (Fintype.card V) → ℝ := by
  classical
  exact (G.isHermitian_adjMatrix ℝ).eigenvalues₀

/-- The sum of the absolute adjacency eigenvalues raised to a real exponent. -/
def energy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : ℝ) : ℝ :=
  ∑ i, |adjacencyEigenvalues G i| ^ p

/-- The path comparator on exactly `n` vertices, with the same energy normalization. -/
def pathEnergy (n : ℕ) (p : ℝ) : ℝ := energy (SimpleGraph.pathGraph n) p

end PathEnergy
