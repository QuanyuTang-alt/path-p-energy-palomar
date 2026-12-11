module

public import PathEnergy.Definitions
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-! The graph-theoretic part of the cut reduction in Lemma 2.1. -/

@[expose] public section

open SimpleGraph
namespace PathEnergy

/-- Retain precisely the edges crossing the two colors of `c`. -/
def cutGraph {V : Type*} (G : SimpleGraph V) (c : V → Fin 2) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u ≠ c v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The bipartition of a spanning tree produces a connected bipartite spanning cut. -/
theorem exists_connected_bipartite_cut {V : Type*} (G : SimpleGraph V) (hG : G.Connected) :
    ∃ c : V → Fin 2, (cutGraph G c).Connected ∧ (cutGraph G c).IsBipartite := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  obtain ⟨c⟩ := hT.colorable_two
  have hle : T ≤ cutGraph G c := fun _ _ ha => ⟨hTG ha, c.valid ha⟩
  exact ⟨c, hT.connected.mono hle, ⟨Coloring.mk c fun ha => ha.2⟩⟩

/-- The signed diagonal entry assigned to a vertex by a two-coloring. -/
def cutSign {V : Type*} (c : V → Fin 2) (i : V) : ℝ := if c i = 0 then 1 else -1

/-- The adjacency matrix of the cut is the midpoint of `A` and `-DAD`. -/
theorem adjMatrix_cut_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Fin 2) [DecidableRel (cutGraph G c).Adj] :
    (cutGraph G c).adjMatrix ℝ = (2 : ℝ)⁻¹ • (G.adjMatrix ℝ -
      Matrix.diagonal (cutSign c) * G.adjMatrix ℝ * Matrix.diagonal (cutSign c)) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    SimpleGraph.adjMatrix_apply, smul_eq_mul]
  by_cases h : G.Adj i j
  · by_cases h₁ : c i = 0 <;> by_cases h₂ : c j = 0
    · have hs : c i = c j := h₁.trans h₂.symm
      norm_num [cutGraph, cutSign, h, h₁, h₂, hs]
    · have hs : c i ≠ c j := by exact fun he => h₂ (he ▸ h₁)
      norm_num [cutGraph, cutSign, h, h₁, h₂, hs, Ne.symm h₂]
    · have hs : c i ≠ c j := by exact fun he => h₁ (he.symm ▸ h₂)
      norm_num [cutGraph, cutSign, h, h₁, h₂, hs]
    · have hs : c i = c j := by
        have hi : c i = 1 := by
          have hi0 : (c i).val ≠ 0 := fun hz => h₁ (Fin.ext hz)
          apply Fin.ext
          have hb := (c i).isLt
          change (c i).val = 1
          omega
        have hj : c j = 1 := by
          have hj0 : (c j).val ≠ 0 := fun hz => h₂ (Fin.ext hz)
          apply Fin.ext
          have hb := (c j).isLt
          change (c j).val = 1
          omega
        exact hi.trans hj.symm
      norm_num [cutGraph, cutSign, h, h₁, h₂, hs]
  · norm_num [cutGraph, h]

end PathEnergy
