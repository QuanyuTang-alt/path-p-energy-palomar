module

public import PathEnergy.GraphResolvent
public import PathEnergy.CutSpectral
public import PathEnergy.RankOne
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-! From the actual squared adjacency spectrum to the Gram resolvent of a bipartite graph. -/

public noncomputable section
open Matrix SimpleGraph
open scoped BigOperators Polynomial

namespace PathEnergy

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- The symmetric adjacency block associated to a rectangular matrix. -/
@[expose] def bipartiteBlock (B : Matrix L R ℝ) : Matrix (L ⊕ R) (L ⊕ R) ℝ :=
  fromBlocks 0 B Bᵀ 0

/-- The square has the two Gram matrices on the diagonal. -/
theorem bipartiteBlock_sq (B : Matrix L R ℝ) : bipartiteBlock B ^ 2 =
    fromBlocks (B * Bᵀ) 0 0 (Bᵀ * B) := by
  rw [bipartiteBlock, pow_two, fromBlocks_multiply]
  simp

/-- Sylvester's determinant identity for the two shifted Gram matrices. -/
theorem det_shift_gram_eq (B : Matrix L R ℝ) (x : ℝ) :
    ((1 : Matrix L L ℝ) + x • (B * Bᵀ)).det =
      ((1 : Matrix R R ℝ) + x • (Bᵀ * B)).det := by
  rw [← Matrix.smul_mul, det_one_add_mul_comm, Matrix.mul_smul]

/-- The squared adjacency spectrum counts the contribution of a single Gram block twice.
This identity uses the full actual adjacency spectrum, including its zero eigenvalues. -/
theorem adjResolvent_eq_two_gram {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : V ≃ L ⊕ R) (B : Matrix L R ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hblock : by
      classical
      exact reindex e e (G.adjMatrix ℝ) = bipartiteBlock B) : by
    have hQ : (Bᵀ * B).PosSemidef := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact posSemidef_conjTranspose_mul_self B
    exact adjResolvent G x = 2 * matrixResolvent _ hQ.isHermitian x := by
  classical
  let A := G.adjMatrix ℝ
  let hA : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  let Q := Bᵀ * B
  have hQ : Q.PosSemidef := by
    unfold Q
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self B
  have hAA : (A^2).PosSemidef := by
    rw [pow_two]
    simpa only [hA.eq] using posSemidef_conjTranspose_mul_self A
  let f := reindexAlgEquiv ℝ ℝ e
  have hsq : f (A^2) = fromBlocks (B * Bᵀ) 0 0 Q := by
    rw [map_pow]
    change (reindex e e (G.adjMatrix ℝ)) ^ 2 = _
    rw [hblock, bipartiteBlock_sq]
  have htr : (A^2).trace = Q.trace + Q.trace := by
    calc
      _ = (f (A^2)).trace := by
        unfold Matrix.trace
        exact (e.symm.sum_comp (fun i => (A^2) i i)).symm
      _ = _ := by
        rw [hsq]
        unfold Matrix.trace
        rw [Fintype.sum_sum_type]
        change (B * Bᵀ).trace + (Bᵀ * B).trace = Q.trace + Q.trace
        rw [trace_mul_comm B Bᵀ]
  have hdet : ((1 : Matrix V V ℝ) + x • A^2).det =
      ((1 : Matrix R R ℝ) + x • Q).det * ((1 : Matrix R R ℝ) + x • Q).det := by
    calc
      _ = (f (1 + x • A^2)).det := (det_reindex_self e _).symm
      _ = _ := by
        rw [map_add, map_smul, map_one, hsq, ← fromBlocks_one (l := L) (m := R),
          fromBlocks_smul, fromBlocks_add]
        simp only [smul_zero, zero_add]
        rw [det_fromBlocks_zero₂₁, det_shift_gram_eq]
  have hdetpos : 0 < ((1 : Matrix R R ℝ) + x • Q).det :=
    (PosDef.one.add_posSemidef (hQ.smul hx)).det_pos
  have hs : adjResolvent G x = matrixResolvent (A^2) hAA.isHermitian x := by
    let U := hA.eigenvectorUnitary
    let g := Unitary.conjStarAlgAut ℝ _ U
    let d := fun i : V => hA.eigenvalues i ^ 2
    have hdiag : A^2 = g (diagonal d) := by
      have hh : A = g (diagonal hA.eigenvalues) := by
        simpa only [g, U, RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem
      exact (congrArg (fun X : Matrix V V ℝ => X^2) hh).trans (by
        rw [← map_pow, diagonal_pow]; rfl)
    have hpoly : (A^2).charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i)) := by
      rw [hdiag]
      dsimp [g]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
        one_mul, Matrix.charpoly_diagonal]
    unfold matrixResolvent
    rw [spectralSum_of_charpoly_prod hAA.isHermitian d hpoly (fun t => resolventKernel (x*t))]
    unfold adjResolvent adjacencyEigenvalues d Matrix.IsHermitian.eigenvalues
    let ev : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
    exact (ev.symm.sum_comp (fun i => resolventKernel (x * hA.eigenvalues₀ i ^ 2))).symm
  change adjResolvent G x = 2 * matrixResolvent Q hQ.isHermitian x
  rw [hs, matrixResolvent_eq_trace_log_det _ hAA hx, matrixResolvent_eq_trace_log_det _ hQ hx,
    htr, hdet, Real.log_mul hdetpos.ne' hdetpos.ne']
  ring

omit [Fintype R] [DecidableEq R] in
/-- Restricting a rectangular matrix to all but one row removes a rank-one term from its Gram
matrix. This identity allows the column index type to be kept fixed in a vertex deletion. -/
theorem gram_eq_delete_row_add {B : Matrix L R ℝ} (v : L)
    (B₀ : Matrix {u : L // u ≠ v} R ℝ)
    (hB₀ : ∀ u i, B₀ u i = B u.val i) :
    Bᵀ * B = B₀ᵀ * B₀ + vecMulVec (B v) (B v) := by
  classical
  ext i j
  change (∑ u, B u i * B u j) = (∑ u : {u : L // u ≠ v}, B₀ u i * B₀ u j) + B v i * B v j
  simp only [hB₀]
  have hsum : (∑ u ∈ Finset.univ.erase v, B u i * B u j) =
      ∑ u : {u : L // u ≠ v}, B u.val i * B u.val j :=
    Finset.sum_subtype (Finset.univ.erase v) (by simp) (fun u => B u i * B u j)
  rw [← hsum]
  exact (Finset.sum_erase_add Finset.univ (fun u => B u i * B u j) (Finset.mem_univ v)).symm

/-- The block matrix of a partition in which every edge crosses. -/
theorem reindex_adjMatrix_eq_bipartiteBlock {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → Prop) [DecidablePred s]
    (hcross : ∀ ⦃u v⦄, G.Adj u v → (s u ↔ ¬ s v)) : by
    classical
    let e := (Equiv.sumCompl s).symm
    exact reindex e e (G.adjMatrix ℝ) = bipartiteBlock
      (fun (u : {u : V // s u}) (v : {u : V // ¬s u}) => if G.Adj u.val v.val then 1 else 0) := by
  classical
  let e := (Equiv.sumCompl s).symm
  let B : Matrix {u : V // s u} {u : V // ¬s u} ℝ :=
    fun u v => if G.Adj u.val v.val then 1 else 0
  change reindex e e (G.adjMatrix ℝ) = bipartiteBlock B
  ext i j
  rcases i with u | u <;> rcases j with v | v
  · have h : ¬ G.Adj u.val v.val := fun h => (hcross h).mp u.property v.property
    change (G.adjMatrix ℝ) ((Equiv.sumCompl s) (.inl u))
      ((Equiv.sumCompl s) (.inl v)) = 0
    simp only [Equiv.sumCompl_apply_inl, SimpleGraph.adjMatrix_apply, ite_eq_right h]
  · change (G.adjMatrix ℝ) ((Equiv.sumCompl s) (.inl u))
      ((Equiv.sumCompl s) (.inr v)) = B u v
    simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, SimpleGraph.adjMatrix_apply, B]
  · change (G.adjMatrix ℝ) ((Equiv.sumCompl s) (.inr u))
      ((Equiv.sumCompl s) (.inl v)) = B v u
    simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, SimpleGraph.adjMatrix_apply, B,
      show G.Adj u.val v.val = G.Adj v.val u.val from propext ⟨Adj.symm, Adj.symm⟩]
  · have h : ¬ G.Adj u.val v.val := fun h => u.property ((hcross h).mpr v.property)
    change (G.adjMatrix ℝ) ((Equiv.sumCompl s) (.inr u))
      ((Equiv.sumCompl s) (.inr v)) = 0
    simp only [Equiv.sumCompl_apply_inr, SimpleGraph.adjMatrix_apply, ite_eq_right h]

/-- If a simple graph has all its edges crossing a given partition, the biadjacency matrix
of that partition computes its full squared-spectrum resolvent. -/
theorem adjResolvent_eq_two_biadjacency {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → Prop) [DecidablePred s]
    (hcross : ∀ ⦃u v⦄, G.Adj u v → (s u ↔ ¬ s v)) {x : ℝ} (hx : 0 ≤ x) : by
    classical
    let B : Matrix {u : V // s u} {u : V // ¬s u} ℝ :=
      fun u v => if G.Adj u.val v.val then 1 else 0
    have hQ : (Bᵀ * B).PosSemidef := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact posSemidef_conjTranspose_mul_self B
    exact adjResolvent G x = 2 * matrixResolvent _ hQ.isHermitian x := by
  classical
  exact adjResolvent_eq_two_gram G (Equiv.sumCompl s).symm _ hx
    (reindex_adjMatrix_eq_bipartiteBlock G s hcross)

omit [DecidableEq L] [DecidableEq R] in
/-- A real right Gram matrix is positive semidefinite. -/
theorem gram_real_psd (B : Matrix L R ℝ) : (Bᵀ * B).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self B

private theorem roots_spectral_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (A.charpoly.roots.map f).sum = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp only [RCLike.ofReal_real_eq_id, Function.comp_def, id_eq, Finset.sum]

/-- The two rectangular Gram matrices have the same spectral sums for every test
function vanishing at zero; they may have different zero multiplicities. -/
theorem gram_spectralSum_eq (B : Matrix L R ℝ) (hL : (B * Bᵀ).IsHermitian)
    (hR : (Bᵀ * B).IsHermitian) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ i, f (hL.eigenvalues i)) = ∑ i, f (hR.eigenvalues i) := by
  have zero_sum (k : ℕ) : (((Polynomial.X : ℝ[X]) ^ k).roots.map f).sum = 0 := by
    rw [Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.map_singleton, hf,
      Multiset.nsmul_singleton, Multiset.sum_replicate, nsmul_zero]
  have he := congrArg (fun P : ℝ[X] => (P.roots.map f).sum)
    (Matrix.charpoly_mul_comm' B Bᵀ)
  change ((((Polynomial.X : ℝ[X]) ^ Fintype.card R * (B * Bᵀ).charpoly).roots.map f).sum) =
    ((((Polynomial.X : ℝ[X]) ^ Fintype.card L * (Bᵀ * B).charpoly).roots.map f).sum) at he
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    (Matrix.charpoly_monic _).ne_zero), Polynomial.roots_mul
    (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero),
    Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
    zero_sum, zero_sum, zero_add, zero_add, roots_spectral_sum _ hL f,
    roots_spectral_sum _ hR f] at he
  exact he

/-- For a test function vanishing at zero, the full squared adjacency spectral sum
is twice the spectral sum on the right Gram matrix of a bipartite block. -/
theorem squared_adjacency_sum_eq_two_gram {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : V ≃ L ⊕ R) (B : Matrix L R ℝ)
    (hblock : by
      classical
      exact reindex e e (G.adjMatrix ℝ) = bipartiteBlock B)
    (hR : (Bᵀ * B).IsHermitian) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ i, f (adjacencyEigenvalues G i ^ 2)) = 2 * ∑ i, f (hR.eigenvalues i) := by
  classical
  let A := G.adjMatrix ℝ
  have hA : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  have hL : (B * Bᵀ).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_self_mul_conjTranspose B).isHermitian
  let d := fun i : V => hA.eigenvalues i ^ 2
  let c := Sum.elim hL.eigenvalues hR.eigenvalues
  have hPoly : (A^2).charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i)) := by
    let U := hA.eigenvectorUnitary
    let g := Unitary.conjStarAlgAut ℝ _ U
    have ha : A = g (diagonal hA.eigenvalues) := by
      simpa only [g, U, RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem
    have hb : A^2 = g (diagonal d) :=
      (congrArg (fun M : Matrix V V ℝ => M^2) ha).trans (by
        rw [← map_pow, diagonal_pow]; rfl)
    rw [hb]
    dsimp [g]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
      one_mul, Matrix.charpoly_diagonal]
  have hPoly' : (A^2).charpoly = ∏ i : L ⊕ R, (Polynomial.X - Polynomial.C (c i)) := by
    let g := reindexAlgEquiv ℝ ℝ e
    have he : g (A^2) = fromBlocks (B * Bᵀ) 0 0 (Bᵀ * B) := by
      rw [map_pow]
      change (reindex e e (G.adjMatrix ℝ)) ^ 2 = _
      rw [hblock, bipartiteBlock_sq]
    calc
      _ = (g (A^2)).charpoly := (Matrix.charpoly_reindex e _).symm
      _ = _ := by
        rw [he, Matrix.charpoly_fromBlocks_zero₂₁, hL.charpoly_eq, hR.charpoly_eq,
          Fintype.prod_sum_type]
        simp only [c, Sum.elim_inl, Sum.elim_inr, RCLike.ofReal_real_eq_id, id_eq]
  have hsum : (∑ i : V, f (d i)) = ∑ i : L ⊕ R, f (c i) :=
    (spectralSum_of_charpoly_prod (hA.pow 2) d hPoly f).symm.trans
      ((roots_spectral_sum _ (hA.pow 2) f).symm.trans (by
        rw [hPoly', Polynomial.roots_prod (fun i : L ⊕ R => Polynomial.X - Polynomial.C (c i)) Finset.univ]
        · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
            Function.comp_def, Finset.sum]
        · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero (c i))))
  have hleft : (∑ i, f (adjacencyEigenvalues G i ^ 2)) = ∑ i : V, f (d i) := by
    unfold adjacencyEigenvalues d Matrix.IsHermitian.eigenvalues
    let ev : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
    exact (ev.symm.sum_comp (fun i => f (hA.eigenvalues₀ i ^ 2))).symm
  rw [hleft, hsum, Fintype.sum_sum_type]
  simp only [c, Sum.elim_inl, Sum.elim_inr]
  rw [gram_spectralSum_eq B hL hR f hf, two_mul]

/-- For nonnegative thresholds, the full adjacency stop-loss sum is twice the stop-loss
sum on the squared singular values of the biadjacency matrix. -/
theorem adjStopLoss_eq_two_biadjacency {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → Prop) [DecidablePred s]
    (hcross : ∀ ⦃u v⦄, G.Adj u v → (s u ↔ ¬ s v)) {t : ℝ} (ht : 0 ≤ t) : by
    classical
    let B : Matrix {u : V // s u} {u : V // ¬s u} ℝ :=
      fun u v => if G.Adj u.val v.val then 1 else 0
    have hQ : (Bᵀ * B).PosSemidef := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact posSemidef_conjTranspose_mul_self B
    exact adjStopLoss G t = 2 * ∑ i, stopLoss (hQ.isHermitian.eigenvalues i) t := by
  classical
  let B : Matrix {u : V // s u} {u : V // ¬s u} ℝ :=
    fun u v => if G.Adj u.val v.val then 1 else 0
  change adjStopLoss G t = 2 * ∑ i, stopLoss ((gram_real_psd B).isHermitian.eigenvalues i) t
  exact squared_adjacency_sum_eq_two_gram G (Equiv.sumCompl s).symm B
    (reindex_adjMatrix_eq_bipartiteBlock G s hcross) (gram_real_psd B).isHermitian
    (fun u => stopLoss u t) (by simp [stopLoss, ht])

/-- Simultaneously represent the squared spectral sums before and after deleting
one vertex, with the same right-column index set. -/
theorem squared_adjacency_sum_delete_gram {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → Prop) [DecidablePred s]
    (hcross : ∀ ⦃u v⦄, G.Adj u v → (s u ↔ ¬ s v)) (v : V) (hv : s v)
    (f : ℝ → ℝ) (hf : f 0 = 0) : by
    classical
    let L := {u : V // s u}
    let R := {u : V // ¬s u}
    let a : L := ⟨v, hv⟩
    let B : Matrix L R ℝ := fun u w => if G.Adj u.val w.val then 1 else 0
    let B₀ : Matrix {u : L // u ≠ a} R ℝ := fun u w => B u.val w
    let H := G.induce {u | u ≠ v}
    exact (∑ i, f (adjacencyEigenvalues G i ^ 2)) =
      2 * ∑ j, f ((gram_real_psd B).isHermitian.eigenvalues j) ∧
      (∑ i, f (adjacencyEigenvalues H i ^ 2)) =
        2 * ∑ j, f ((gram_real_psd B₀).isHermitian.eigenvalues j) := by
  classical
  let L := {u : V // s u}
  let R := {u : V // ¬ s u}
  let a : L := ⟨v, hv⟩
  let L₀ := {u : L // u ≠ a}
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let B : Matrix L R ℝ := fun u w => if G.Adj u.val w.val then 1 else 0
  let B₀ : Matrix L₀ R ℝ := fun u w => B u.val w
  change (∑ i, f (adjacencyEigenvalues G i ^ 2)) =
    2 * ∑ j, f ((gram_real_psd B).isHermitian.eigenvalues j) ∧
    (∑ i, f (adjacencyEigenvalues H i ^ 2)) =
      2 * ∑ j, f ((gram_real_psd B₀).isHermitian.eigenvalues j)
  refine ⟨squared_adjacency_sum_eq_two_gram G (Equiv.sumCompl s).symm B
    (reindex_adjMatrix_eq_bipartiteBlock G s hcross) (gram_real_psd B).isHermitian f hf, ?_⟩
  let s₀ (w : W) := s w.val
  let eL : {w : W // s₀ w} ≃ L₀ :=
    { toFun := fun w => ⟨⟨w.val.val, w.property⟩, fun he => w.val.property (congrArg Subtype.val he)⟩
      invFun := fun u => ⟨⟨u.val.val, fun he => u.property (Subtype.ext he)⟩, u.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eR : {w : W // ¬s₀ w} ≃ R :=
    { toFun := fun w => ⟨w.val.val, w.property⟩
      invFun := fun u => ⟨⟨u.val, fun he => u.property (he.symm ▸ hv)⟩, u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₀ := (Equiv.sumCompl s₀).symm.trans (Equiv.sumCongr eL eR)
  apply squared_adjacency_sum_eq_two_gram H e₀ B₀ _ (gram_real_psd B₀).isHermitian f hf
  have hh := reindex_adjMatrix_eq_bipartiteBlock H s₀ (fun _ _ h => hcross h)
  change reindex (Equiv.sumCompl s₀).symm (Equiv.sumCompl s₀).symm (H.adjMatrix ℝ) = _ at hh
  change reindex (Equiv.sumCongr eL eR) (Equiv.sumCongr eL eR)
    (reindex (Equiv.sumCompl s₀).symm (Equiv.sumCompl s₀).symm (H.adjMatrix ℝ)) = _
  rw [hh]
  ext i j
  rcases i with u | u <;> rcases j with w | w <;> rfl

/-- The graph version of the rank-one gain in Lemma 3.4, with `adjResolvent`
counting both members of each nonzero adjacency eigenvalue pair. -/
theorem adjResolvent_induce_compl_singleton_gain {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → Prop) [DecidablePred s]
    (hcross : ∀ ⦃u v⦄, G.Adj u v → (s u ↔ ¬ s v)) (v : V) (hv : s v)
    {x : ℝ} (hx : 0 ≤ x) : by
    classical
    exact 2 * resolventKernel ((G.degree v : ℝ) * x) ≤
      adjResolvent G x - adjResolvent (G.induce {u | u ≠ v}) x := by
  classical
  let L := {u : V // s u}
  let R := {u : V // ¬ s u}
  let a : L := ⟨v, hv⟩
  let L₀ := {u : L // u ≠ a}
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let B : Matrix L R ℝ := fun u w => if G.Adj u.val w.val then 1 else 0
  let B₀ : Matrix L₀ R ℝ := fun u w => B u.val w
  let s₀ (w : W) := s w.val
  let eL : {w : W // s₀ w} ≃ L₀ :=
    { toFun := fun w => ⟨⟨w.val.val, w.property⟩, fun he => w.val.property (congrArg Subtype.val he)⟩
      invFun := fun u => ⟨⟨u.val.val, fun he => u.property (Subtype.ext he)⟩, u.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eR : {w : W // ¬s₀ w} ≃ R :=
    { toFun := fun w => ⟨w.val.val, w.property⟩
      invFun := fun u => ⟨⟨u.val, fun he => u.property (he.symm ▸ hv)⟩, u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₀ := (Equiv.sumCompl s₀).symm.trans (Equiv.sumCongr eL eR)
  have hb₀ : reindex e₀ e₀ (H.adjMatrix ℝ) = bipartiteBlock B₀ := by
    have hh := reindex_adjMatrix_eq_bipartiteBlock H s₀ (fun _ _ h => hcross h)
    change reindex (Equiv.sumCompl s₀).symm (Equiv.sumCompl s₀).symm (H.adjMatrix ℝ) = _ at hh
    change reindex (Equiv.sumCongr eL eR) (Equiv.sumCongr eL eR)
      (reindex (Equiv.sumCompl s₀).symm (Equiv.sumCompl s₀).symm (H.adjMatrix ℝ)) = _
    rw [hh]
    ext i j
    rcases i with u | u <;> rcases j with w | w <;> rfl
  have hg : adjResolvent G x = 2 * matrixResolvent (Bᵀ * B) (gram_real_psd B).isHermitian x :=
    adjResolvent_eq_two_biadjacency G s hcross hx
  have hh : adjResolvent H x = 2 * matrixResolvent (B₀ᵀ * B₀) (gram_real_psd B₀).isHermitian x :=
    adjResolvent_eq_two_gram H e₀ B₀ hx hb₀
  have hd : B a ⬝ᵥ B a = (G.degree v : ℝ) := by
    rw [G.degree_eq_sum_if_adj]
    unfold dotProduct
    have hsplit := (Equiv.sumCompl s).sum_comp (fun w : V => if G.Adj v w then (1 : ℝ) else 0)
    rw [Fintype.sum_sum_type] at hsplit
    rw [← hsplit]
    simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
    have hz : (∑ w : L, if G.Adj v w.val then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      exact ite_eq_right (fun h => (hcross h).mp hv w.property)
    change (∑ w : R, B a w * B a w) =
      (∑ w : L, if G.Adj v w.val then (1 : ℝ) else 0) +
      (∑ w : R, if G.Adj v w.val then (1 : ℝ) else 0)
    rw [hz, zero_add]
    apply Finset.sum_congr rfl
    intro w _
    change (if G.Adj v w.val then (1 : ℝ) else 0) * (if G.Adj v w.val then 1 else 0) = _
    split <;> simp
  have hr := matrix_resolvent_rank_one_gain (B₀ᵀ * B₀) (gram_real_psd B₀) (B a) hx
  have he := gram_eq_delete_row_add (B := B) a B₀ (fun _ _ => rfl)
  have hr' : resolventKernel ((G.degree v : ℝ) * x) ≤
      matrixResolvent (Bᵀ * B) (gram_real_psd B).isHermitian x -
      matrixResolvent (B₀ᵀ * B₀) (gram_real_psd B₀).isHermitian x := by
    rw [← hd]
    have hspecEq (A C : Matrix R R ℝ) (hA : A.IsHermitian) (hC : C.IsHermitian)
        (h : A = C) : matrixResolvent A hA x = matrixResolvent C hC x := by
      subst C
      rfl
    rw [hspecEq _ _ (gram_real_psd B).isHermitian
      ((gram_real_psd B₀).add (by
        simpa only [star_trivial] using posSemidef_vecMulVec_self_star (B a))).isHermitian he]
    exact hr
  change _ ≤ adjResolvent G x - adjResolvent H x
  rw [hg, hh]
  linarith

/-- A row sum of the right Gram matrix of a bipartite graph is the sum
of the degrees of the left neighbors of that column vertex. -/
theorem biadjacency_gram_row_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : V → Prop) [DecidablePred s]
    (hc : ∀ ⦃u v⦄, G.Adj u v → (s u ↔ ¬s v)) (i : {w : V // ¬s w}) : by
    classical
    let L := {u : V // s u}
    let R := {w : V // ¬s w}
    let B : Matrix L R ℝ := fun u w => if G.Adj u.val w.val then 1 else 0
    exact (∑ j, (Bᵀ * B) i j) = ∑ u : L, if G.Adj u.val i.val then (G.degree u.val : ℝ) else 0 := by
  classical
  let L := {u : V // s u}
  let R := {w : V // ¬s w}
  let B : Matrix L R ℝ := fun u w => if G.Adj u.val w.val then 1 else 0
  change (∑ j : R, ∑ u : L, B u i * B u j) =
    ∑ u : L, if G.Adj u.val i.val then (G.degree u.val : ℝ) else 0
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.mul_sum, G.degree_eq_sum_if_adj]
  have hs := (Equiv.sumCompl s).sum_comp (fun w : V => if G.Adj u.val w then (1:ℝ) else 0)
  rw [Fintype.sum_sum_type] at hs
  simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr] at hs
  have hz : (∑ w : L, if G.Adj u.val w.val then (1:ℝ) else 0) = 0 := by
    exact Finset.sum_eq_zero fun w _ => ite_eq_right (fun h => (hc h).mp u.property w.property)
  change ((∑ w : L, if G.Adj u.val w.val then (1:ℝ) else 0) +
    (∑ w : R, if G.Adj u.val w.val then (1:ℝ) else 0)) = _ at hs
  have hright : (∑ w : R, B u w) = (∑ w : V, if G.Adj u.val w then (1:ℝ) else 0) := by
    change (∑ w : R, if G.Adj u.val w.val then (1:ℝ) else 0) = _
    simpa only [hz, zero_add] using hs
  rw [hright]
  unfold B
  by_cases h : G.Adj u.val i.val <;> simp [h]

end PathEnergy
