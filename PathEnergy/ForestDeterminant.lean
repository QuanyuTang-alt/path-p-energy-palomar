module

public import PathEnergy.PathDeterminant
import Mathlib.Tactic

/-! Leaf expansions of the forest determinant. -/

public noncomputable section
open Matrix SimpleGraph

namespace PathEnergy

private theorem det_leaf_fin {n : ℕ} (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ) (z : ℂ)
    (h00 : A 0 0 = 1) (h01 : A 0 1 = z) (h10 : A 1 0 = z)
    (h0j : ∀ j : Fin n, A 0 j.succ.succ = 0)
    (hi0 : ∀ i : Fin n, A i.succ.succ 0 = 0) :
    A.det = (A.submatrix Fin.succ Fin.succ).det -
      z^2 * (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  let B := A.submatrix Fin.succ ((1 : Fin (n+2)).succAbove)
  have hb0 : B 0 0 = z := h10
  have hbz (i : Fin n) : B i.succ 0 = 0 := hi0 i
  have htail : B.submatrix Fin.succ Fin.succ = A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) := by
    ext i j
    simp only [B, Matrix.submatrix_apply, Fin.one_succAbove_succ, Function.comp_apply]
  have hB : B.det = z * (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
    rw [Matrix.det_succ_column_zero B, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hb0, htail, hbz, mul_zero,
      zero_mul, Finset.sum_const_zero, add_zero]
  rw [Matrix.det_succ_row_zero A, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, h00, Fin.succAbove_zero, Fin.succ_zero_eq_one,
    h01, h0j, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  change (A.submatrix Fin.succ Fin.succ).det + (-1 : ℂ) ^ ((1 : Fin (n+2)).val) * z * B.det = _
  rw [hB]
  simp only [Fin.val_one, pow_one]
  ring

/-- Deleting a distinguished vertex subtracts exactly one from the cardinality. -/
theorem card_delete_add_one {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {u : V // u ≠ v} + 1 = Fintype.card V := by
  simpa [Fintype.card_option] using Fintype.card_congr (Equiv.optionSubtypeNe v)

/-- A leaf determinant expansion. The two minors are the induced graphs obtained
by deleting the leaf, and by deleting both the leaf and its unique neighbor. -/
theorem adjacencyDet_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : ℂ) (v w : V) (hvw : G.Adj v w)
    (honly : ∀ u, G.Adj v u → u = w) :
    adjacencyDet G z = adjacencyDet (G.induce {u | u ≠ v}) z - z^2 *
      adjacencyDet ((G.induce {u | u ≠ v}).induce {u | u ≠ ⟨w, hvw.ne.symm⟩}) z := by
  classical
  let W := {u : V // u ≠ v}
  let w' : W := ⟨w, hvw.ne.symm⟩
  let U := {u : W // u ≠ w'}
  let n := Fintype.card U
  let a : Fin n ≃ U := (Fintype.equivFin U).symm
  let b : Fin (n+1) ≃ W := (finSuccEquiv n).trans ((Equiv.optionCongr a).trans (Equiv.optionSubtypeNe w'))
  let e : Fin (n+2) ≃ V := (finSuccEquiv (n+1)).trans ((Equiv.optionCongr b).trans (Equiv.optionSubtypeNe v))
  have b0 : b 0 = w' := by simp [b, Equiv.optionSubtypeNe]
  have bs (i : Fin n) : b i.succ = (a i).val := by simp [b, Equiv.optionSubtypeNe]
  have e0 : e 0 = v := by simp [e, Equiv.optionSubtypeNe]
  have es (i : Fin (n+1)) : e i.succ = (b i).val := by simp [e, Equiv.optionSubtypeNe]
  have e1 : e 1 = w := by rw [← Fin.succ_zero_eq_one, es, b0]
  let M : Matrix V V ℂ := 1 + z • G.adjMatrix ℂ
  let A := M.submatrix e e
  have hv (i : Fin n) : ¬G.Adj v (e i.succ.succ) := by
    intro h
    have hh := honly _ h
    rw [es, bs] at hh
    exact (a i).property (Subtype.ext hh)
  have h00 : A 0 0 = 1 := by
    simp [A, M, e0, Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply]
  have h01 : A 0 1 = z := by
    simp [A, M, e0, e1, Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
      hvw, hvw.ne]
  have h10 : A 1 0 = z := by
    simp [A, M, e0, e1, Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
      hvw.symm, hvw.ne.symm]
  have h0j (i : Fin n) : A 0 i.succ.succ = 0 := by
    have hn : v ≠ e i.succ.succ := by
      rw [← e0]
      exact e.injective.ne (Fin.succ_ne_zero _).symm
    simp [A, M, Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
      hn, e0, hv i]
  have hi0 (i : Fin n) : A i.succ.succ 0 = 0 := by
    have hn : e i.succ.succ ≠ v := by
      rw [← e0]
      exact e.injective.ne (Fin.succ_ne_zero _)
    have h : ¬G.Adj (e i.succ.succ) v := fun hh => hv i hh.symm
    simp [A, M, Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
      hn, e0, h]
  let G' : SimpleGraph W := G.induce {u | u ≠ v}
  let G'' : SimpleGraph U := G'.induce {u | u ≠ w'}
  let M' : Matrix W W ℂ := 1 + z • G'.adjMatrix ℂ
  let M'' : Matrix U U ℂ := 1 + z • G''.adjMatrix ℂ
  have hA' : A.submatrix Fin.succ Fin.succ = M'.submatrix b b := by
    ext i j
    simp only [A, M, M', Matrix.submatrix_apply, es, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, SimpleGraph.adjMatrix_apply]
    simp only [G', SimpleGraph.induce_adj, Subtype.val_inj]
  have hA'' : A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) = M''.submatrix a a := by
    ext i j
    simp only [A, M, M'', Matrix.submatrix_apply, Function.comp_apply, es, bs, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply]
    simp only [G', G'', SimpleGraph.induce_adj, Subtype.val_inj]
  change M.det = M'.det - z^2 * M''.det
  have h := det_leaf_fin A z h00 h01 h10 h0j hi0
  change (M.submatrix e e).det = _ at h
  rw [hA', hA'', Matrix.det_submatrix_equiv_self e M,
    Matrix.det_submatrix_equiv_self b M', Matrix.det_submatrix_equiv_self a M''] at h
  exact h

/-- Deleting an isolated vertex leaves the adjacency determinant unchanged. -/
theorem adjacencyDet_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : ℂ) (v : V) (hv : ∀ w, ¬G.Adj v w) :
    adjacencyDet G z = adjacencyDet (G.induce {u | u ≠ v}) z := by
  classical
  let W := {u : V // u ≠ v}
  let e : Unit ⊕ W ≃ V :=
    { toFun := fun u => u.elim (fun _ => v) Subtype.val
      invFun := fun u => if h : u = v then .inl () else .inr ⟨u, h⟩
      left_inv := by
        rintro (u | w)
        · cases u
          change (if h : v = v then (Sum.inl () : Unit ⊕ W) else Sum.inr ⟨v,h⟩) = _
          simp
        · change (if h : w.val = v then (Sum.inl () : Unit ⊕ W) else Sum.inr ⟨w.val,h⟩) = _
          simp [w.property]
      right_inv := by
        intro u
        change Sum.elim (fun _ : Unit => v) Subtype.val
          (if h : u = v then .inl () else .inr (⟨u,h⟩ : W)) = u
        by_cases h : u = v <;> simp [h] }
  let M : Matrix V V ℂ := 1 + z • G.adjMatrix ℂ
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let N : Matrix W W ℂ := 1 + z • H.adjMatrix ℂ
  have he : M.submatrix e e = fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 N := by
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp [M, e, SimpleGraph.adjMatrix_apply]
    · have hn : v ≠ j.val := j.property.symm
      simp [M, e, SimpleGraph.adjMatrix_apply, hv, hn]
    · have hn : ¬G.Adj i.val v := fun h => hv _ h.symm
      simp [M, e, SimpleGraph.adjMatrix_apply, hn, i.property]
    · simp only [M, N, e, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inr,
        fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        SimpleGraph.adjMatrix_apply, Subtype.val_inj, H, SimpleGraph.induce_adj]
  change M.det = N.det
  rw [← det_submatrix_equiv_self e M, he, det_fromBlocks_zero₂₁, det_one, one_mul]

private theorem forest_exists_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ha : G.IsAcyclic) {a b : V} (h : G.Adj a b) :
    ∃ v w, G.Adj v w ∧ ∀ u, G.Adj v u → u = w := by
  classical
  let C := G.connectedComponentMk a
  let a' : C := ⟨a, rfl⟩
  let b' : C := ⟨b, ConnectedComponent.sound h.symm.reachable⟩
  have : Nontrivial C := ⟨⟨a', b', fun he => h.ne (congrArg Subtype.val he)⟩⟩
  obtain ⟨v, hv⟩ := (ha.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  obtain ⟨w, hw, huw⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  refine ⟨v.val, w.val, hw, ?_⟩
  intro u hu
  have hum : u ∈ C.supp := C.mem_supp_of_adj_mem_supp v.property hu
  exact congrArg Subtype.val (huw ⟨u,hum⟩ hu)

/-- A forest adjacency determinant at an imaginary argument is real and lies between
one and the path continuant of the same order. The proof uses deletion at a leaf. -/
theorem forest_adjacencyDet_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ha : G.IsAcyclic) (z : ℂ) (x : ℝ)
    (hx : 0 ≤ x) (hz : -(z^2) = (x : ℂ)) :
    ∃ y : ℝ, adjacencyDet G z = (y : ℂ) ∧ 1 ≤ y ∧ y ≤ pathRecurrence x (Fintype.card V) := by
  classical
  have hrec (n : ℕ) : 1 ≤ pathRecurrence x n := by
    induction n using Nat.twoStepInduction with
    | zero => simp [pathRecurrence]
    | one => simp [pathRecurrence]
    | more n h₀ h₁ =>
      rw [pathRecurrence]
      exact h₁.trans (le_add_of_nonneg_right (mul_nonneg hx (zero_le_one.trans h₀)))
  suffices H : ∀ n, ∀ (W : Type _) [Fintype W] [DecidableEq W],
      Fintype.card W = n → ∀ K : SimpleGraph W, K.IsAcyclic →
      ∃ y : ℝ, adjacencyDet K z = (y : ℂ) ∧ 1 ≤ y ∧ y ≤ pathRecurrence x n from
    H _ V rfl G ha
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ hW K hK
    by_cases he : ∃ a b, K.Adj a b
    · obtain ⟨a,b,hab⟩ := he
      obtain ⟨v,w,hvw,honly⟩ := forest_exists_leaf K hK hab
      let W' := {u : W // u ≠ v}
      let w' : W' := ⟨w, hvw.ne.symm⟩
      let W'' := {u : W' // u ≠ w'}
      let K' : SimpleGraph W' := K.induce {u | u ≠ v}
      let K'' : SimpleGraph W'' := K'.induce {u | u ≠ w'}
      have h₁ : Fintype.card W' + 1 = n := (card_delete_add_one v).trans hW
      have h₂ : Fintype.card W'' + 1 = Fintype.card W' := card_delete_add_one w'
      have hk' : K'.IsAcyclic := hK.induce _
      have hk'' : K''.IsAcyclic := hk'.induce _
      obtain ⟨y', hy', hb', ht'⟩ := ih (Fintype.card W') (by omega) W' rfl K' hk'
      obtain ⟨y'', hy'', hb'', ht''⟩ := ih (Fintype.card W'') (by omega) W'' rfl K'' hk''
      refine ⟨y'+x*y'', ?_, ?_, ?_⟩
      · have hh := adjacencyDet_leaf K z v w hvw honly
        change adjacencyDet K z = adjacencyDet K' z - z^2 * adjacencyDet K'' z at hh
        rw [hh, hy', hy'', sub_eq_add_neg, ← neg_mul, hz]
        push_cast
        rfl
      · exact hb'.trans (le_add_of_nonneg_right (mul_nonneg hx (zero_le_one.trans hb'')))
      · have hn : n = Fintype.card W'' + 2 := by omega
        rw [hn, pathRecurrence, h₂]
        exact add_le_add ht' (mul_le_mul_of_nonneg_left ht'' hx)
    · have hbot : K = ⊥ := by
        apply le_antisymm _ bot_le
        intro a b h
        exact (he ⟨a,b,h⟩).elim
      refine ⟨1, ?_, le_rfl, hrec n⟩
      unfold adjacencyDet
      have hzero : K.adjMatrix ℂ = 0 := by
        ext a b
        exact ite_eq_right (fun h => he ⟨a,b,h⟩)
      rw [hzero, smul_zero, add_zero, det_one]
      norm_num

/-- Corollary 3.3: the integrated resolvent of a tree is no smaller than the path's.
The determinant bound is proved by leaf induction rather than tree shifts. -/
theorem adjResolvent_tree_path_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsTree) {x : ℝ} (hx : 0 ≤ x) :
    adjResolvent (pathGraph (Fintype.card V)) x ≤ adjResolvent G x := by
  classical
  let n := Fintype.card V
  have := hG.connected.nonempty
  have hn : n ≠ 0 := Fintype.card_pos.ne'
  have hP := isTree_pathGraph.mpr hn
  have hge := hG.ncard_edgeSet_add_one
  have hpe := hP.ncard_edgeSet_add_one
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := V)] at hge
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Nat.card_eq_fintype_card,
    Nat.card_fin] at hpe
  have he : energy G 2 = energy (pathGraph n) 2 := by
    rw [energy_two_eq_edges, energy_two_eq_edges]
    congr 2
    omega
  let z := (Real.sqrt x : ℂ) * Complex.I
  have hz : -(z^2) = (x : ℂ) := neg_sq_imag_sqrt hx
  obtain ⟨y, hy, hy₀, hy₁⟩ := forest_adjacencyDet_bounds G hG.isAcyclic z x hx hz
  change adjResolvent (pathGraph n) x ≤ adjResolvent G x
  rw [adjResolvent_eq_energy_two_sub_log G hG.colorable_two z hx hz,
    adjResolvent_eq_energy_two_sub_log _ hP.colorable_two z hx hz, he, hy,
    Complex.ofReal_re, adjacencyDet_pathGraph_re z n hz]
  have hypos : 0 < y := zero_lt_one.trans_le hy₀
  have hlog := Real.strictMonoOn_log.monotoneOn hypos (hypos.trans_le hy₁) hy₁
  linarith

end PathEnergy
