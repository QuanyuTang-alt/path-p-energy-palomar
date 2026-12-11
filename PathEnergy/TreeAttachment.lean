module

public import PathEnergy.PathGramShift
import Mathlib.Tactic

/-! Graph realization of the one-branch shift: a common core is attached to
one vertex of a path, first at its center and then at an endpoint. -/

public noncomputable section
open Matrix SimpleGraph

namespace PathEnergy

/-- Attach a fixed graph to a path at a single path vertex, using the
prescribed set of neighbors in the first piece. -/
@[expose] def pathAttachment {V : Type*} {n : ℕ}
    (C : SimpleGraph V) (p : V → Prop) (k : Fin n) : SimpleGraph (V ⊕ Fin n) where
  Adj
    | .inl u, .inl v => C.Adj u v
    | .inr u, .inr v => (pathGraph n).Adj u v
    | .inl u, .inr v => p u ∧ v = k
    | .inr u, .inl v => p v ∧ u = k
  symm.symm := by rintro (u | u) (v | v) h; exacts [h.symm, h, h, h.symm]
  loopless.irrefl := by rintro (u | u); exacts [C.loopless.irrefl u, (pathGraph n).loopless.irrefl u]

set_option backward.isDefEq.respectTransparency false in
/-- The one-branch shift for an actual graph assembled from a bipartite core
and two nonempty arms. All thresholds covered by the paper are included. -/
theorem adjStopLoss_pathAttachment_endpoint_le {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (s p : V → Prop)
    (hs : ∀ ⦃u v⦄, C.Adj u v → (s u ↔ ¬s v)) (hp : ∀ u, p u → ¬s u)
    (a d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    let n := a+d+3
    let c : Fin n := ⟨a+1, by dsimp [n]; omega⟩
    adjStopLoss (pathAttachment C p (0 : Fin n)) t ≤ adjStopLoss (pathAttachment C p c) t := by
  classical
  let I := {u : V // s u}
  let L := {u : V // ¬s u}
  let n := a+d+3
  let c : Fin n := ⟨a+1, by dsimp [n]; omega⟩
  let X : Matrix I L ℝ := fun u v => if C.Adj u.val v.val then 1 else 0
  let b : L → ℝ := fun u => if p u.val then 1 else 0
  have h (k : Fin n) : adjStopLoss (pathAttachment C p k) t =
      2 * ∑ i, stopLoss ((gram_real_psd (pathAttachmentBiadj X b k)).isHermitian.eigenvalues i) t := by
    let J := {u : Fin n // pathSide k u}
    let R := {u : Fin n // ¬pathSide k u}
    let flip : (I ⊕ J) ⊕ (L ⊕ R) ≃ (I ⊕ L) ⊕ (J ⊕ R) :=
      { toFun := fun x => match x with
          | .inl (.inl i) => .inl (.inl i)
          | .inl (.inr j) => .inr (.inl j)
          | .inr (.inl l) => .inl (.inr l)
          | .inr (.inr r) => .inr (.inr r)
        invFun := fun x => match x with
          | .inl (.inl i) => .inl (.inl i)
          | .inl (.inr l) => .inr (.inl l)
          | .inr (.inl j) => .inl (.inr j)
          | .inr (.inr r) => .inr (.inr r)
        left_inv := by rintro ((i|j)|(l|r)) <;> rfl
        right_inv := by rintro ((i|l)|(j|r)) <;> rfl }
    let E := (flip.trans (Equiv.sumCongr (Equiv.sumCompl s) (Equiv.sumCompl (pathSide k)))).symm
    let B := pathAttachmentBiadj X b k
    apply squared_adjacency_sum_eq_two_gram (pathAttachment C p k) E B _
      (gram_real_psd B).isHermitian (fun u => stopLoss u t) (by simp [stopLoss, ht])
    ext i j
    rcases i with (i|i) | (i|i) <;> rcases j with (j|j) | (j|j) <;>
      simp only [E, Equiv.symm_symm, Equiv.trans_apply, flip,
        Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, reindex_apply, submatrix_apply,
        SimpleGraph.adjMatrix_apply, pathAttachment, bipartiteBlock, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.transpose_apply,
        B, pathAttachmentBiadj, Matrix.vecMulVec_apply, Matrix.zero_apply]
    all_goals try simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
    · exact ite_eq_right (fun h => (hs h).mp i.property j.property)
    · exact ite_eq_right (fun h => hp _ h.1 i.property)
    · rfl
    · exact ite_eq_right (fun h => hp _ h.1 i.property)
    · exact ite_eq_right (fun h => hp _ h.1 j.property)
    · exact ite_eq_right (fun h => (pathSide_cross k h).mp i.property j.property)
    · have hh : i = (⟨k,rfl⟩ : J) ↔ i.val = k := ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
      change (@ite ℝ (p j.val ∧ i.val = k) (Classical.propDecidable _) 1 0) = _
      by_cases h₁ : p j.val <;> by_cases h₂ : i.val = k <;> simp [b, Pi.single_apply, hh, h₁, h₂]
    · change (@ite ℝ ((pathGraph n).Adj i.val j.val) (Classical.propDecidable _) 1 0) = _
      unfold pathBiadj
      by_cases h : (pathGraph n).Adj i.val j.val
      · rw [ite_eq_left h, ite_eq_left (pathGraph_adj.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun hh => h (pathGraph_adj.mpr hh))]
    · change (@ite ℝ (C.Adj i.val j.val) (Classical.propDecidable _) 1 0) = _
      unfold X
      by_cases h : C.Adj j.val i.val
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (fun hh => h hh.symm), ite_eq_right h]
    · have hh : j = (⟨k,rfl⟩ : J) ↔ j.val = k := ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
      change (@ite ℝ (p i.val ∧ j.val = k) (Classical.propDecidable _) 1 0) = _
      by_cases h₁ : p i.val <;> by_cases h₂ : j.val = k <;> simp [b, Pi.single_apply, hh, h₁, h₂]
    · exact ite_eq_right (fun h => i.property ((hs h).mpr j.property))
    · apply ite_eq_right
      intro h
      change p i.val ∧ j.val = k at h
      exact j.property (h.2.symm ▸ (show pathSide k k from rfl))
    · exact ite_eq_right (fun h => hp _ h.1 j.property)
    · change (@ite ℝ ((pathGraph n).Adj i.val j.val) (Classical.propDecidable _) 1 0) = _
      unfold pathBiadj
      by_cases h : (pathGraph n).Adj j.val i.val
      · rw [ite_eq_left h.symm, ite_eq_left (pathGraph_adj.mp h)]
      · rw [ite_eq_right (fun hh => h hh.symm), ite_eq_right (fun hh => h (pathGraph_adj.mpr hh))]
    · apply ite_eq_right
      intro h
      change p j.val ∧ i.val = k at h
      exact i.property (h.2.symm ▸ (show pathSide k k from rfl))
    · exact ite_eq_right (fun h => i.property ((pathSide_cross k h).mpr j.property))
  change adjStopLoss (pathAttachment C p (0 : Fin n)) t ≤ adjStopLoss (pathAttachment C p c) t
  rw [h (0 : Fin n), h c]
  exact mul_le_mul_of_nonneg_left (pathAttachment_gram_stopLoss X b a d t ht) (by norm_num)

end PathEnergy
