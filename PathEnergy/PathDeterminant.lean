module

public import PathEnergy.Components
public import PathEnergy.PathRecurrence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic

/-! The path recurrence as an actual adjacency determinant. -/

@[expose] public noncomputable section
open Matrix SimpleGraph Polynomial
open scoped Polynomial

namespace PathEnergy

/-- The complex adjacency determinant with parameter `z`. -/
def adjacencyDet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (z : ℂ) : ℂ := by
  classical
  exact ((1 : Matrix V V ℂ) + z • G.adjMatrix ℂ).det

private def pathMat {K : Type*} [Zero K] (a z : K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i = j then a else if i.val + 1 = j.val ∨ j.val + 1 = i.val then z else 0

private theorem pathMat_tail {K : Type*} [Zero K] (a z : K) (n : ℕ) :
    (pathMat a z (n+1)).submatrix Fin.succ Fin.succ = pathMat a z n := by
  ext i j
  simp only [submatrix_apply, pathMat, Fin.succ_inj, Fin.val_succ]
  have h : (i.val+1+1 = j.val+1 ∨ j.val+1+1 = i.val+1) ↔
      (i.val+1 = j.val ∨ j.val+1 = i.val) := by omega
  simp only [h]

private theorem pathMat_adj (z : ℂ) (n : ℕ) :
    adjacencyDet (pathGraph n) z = (pathMat 1 z n).det := by
  classical
  unfold adjacencyDet
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    SimpleGraph.adjMatrix_apply, pathGraph_adj, pathMat]
  by_cases h : i = j
  · subst j
    simp
  · by_cases h' : i.val + 1 = j.val ∨ j.val + 1 = i.val <;> simp [h, h']

private theorem pathMat_det_step {K : Type*} [CommRing K] (a z : K) (n : ℕ) :
    (pathMat a z (n+2)).det = a * (pathMat a z (n+1)).det - z^2 * (pathMat a z n).det := by
  let A := pathMat a z (n+2)
  let B := A.submatrix Fin.succ ((1 : Fin (n+2)).succAbove)
  have ha0 : A 0 0 = a := by simp [A, pathMat]
  have ha1 : A 0 1 = z := by simp [A, pathMat]
  have haz (j : Fin n) : A 0 j.succ.succ = 0 := by
    simp [A, pathMat, Fin.ext_iff]
  have hb0 : B 0 0 = z := by simp [B, A, pathMat]
  have hbz (i : Fin n) : B i.succ 0 = 0 := by
    simp [B, A, pathMat, Fin.ext_iff]
  have htail : B.submatrix Fin.succ Fin.succ = pathMat a z n := by
    calc
      _ = ((pathMat a z (n+2)).submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ := by
        ext i j
        simp only [B, A, Matrix.submatrix_apply, Fin.one_succAbove_succ]
      _ = _ := by rw [pathMat_tail, pathMat_tail]
  have hB : B.det = z * (pathMat a z n).det := by
    rw [Matrix.det_succ_column_zero B, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hb0, htail, hbz, mul_zero,
      zero_mul, Finset.sum_const_zero, add_zero]
  change A.det = _
  rw [Matrix.det_succ_row_zero A, Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, ha0, Fin.succAbove_zero, Fin.succ_zero_eq_one,
    ha1, haz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  change a * ((pathMat a z (n+2)).submatrix Fin.succ Fin.succ).det +
    (-1 : K) ^ ((1 : Fin (n+2)).val) * z * B.det = _
  rw [pathMat_tail, hB]
  simp only [Fin.val_one, pow_one]
  ring

/-- Path continuant evaluated at the negative square of the adjacency parameter. -/
theorem adjacencyDet_pathGraph (z : ℂ) (n : ℕ) :
    adjacencyDet (pathGraph n) z = pathRecurrence (-(z ^ 2)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [adjacencyDet, pathRecurrence]
  | one => rw [pathMat_adj, det_fin_one]; simp [pathMat, pathRecurrence]
  | more n h₀ h₁ =>
    rw [pathMat_adj] at h₀ h₁
    rw [pathMat_adj, pathMat_det_step, one_mul, h₀, h₁, pathRecurrence]
    ring

/-- The adjacency determinant at an imaginary argument is the real Gram determinant,
with the normalization of Section 3.2. -/
theorem adjacencyDet_eq_gram {V L R : Type*} [Fintype V] [Fintype L] [Fintype R]
    [DecidableEq V] [DecidableEq L] [DecidableEq R] (G : SimpleGraph V) (e : V ≃ L ⊕ R)
    (B : Matrix L R ℝ) (z : ℂ) (x : ℝ) (hz : -(z ^ 2) = (x : ℂ))
    (hb : by classical exact reindex e e (G.adjMatrix ℝ) = bipartiteBlock B) :
    adjacencyDet G z = (((1 : Matrix R R ℝ) + x • (Bᵀ * B)).det : ℂ) := by
  classical
  let BC := B.map Complex.ofRealHom
  have hblock : reindex e e (G.adjMatrix ℂ) = fromBlocks 0 BC BCᵀ 0 := by
    calc
      _ = (reindex e e (G.adjMatrix ℝ)).map Complex.ofRealHom := by
        ext i j
        simp only [reindex_apply, submatrix_apply, Matrix.map_apply, SimpleGraph.adjMatrix_apply]
        split <;> simp
      _ = _ := by
        rw [hb]
        ext i j
        rcases i with u | u <;> rcases j with v | v <;>
          simp [bipartiteBlock, BC, Matrix.map_apply]
  unfold adjacencyDet
  rw [← det_reindex_self e]
  let f := reindexAlgEquiv ℂ ℂ e
  change (f (1 + z • G.adjMatrix ℂ)).det = _
  rw [map_add, map_one, map_smul]
  change (1 + z • reindex e e (G.adjMatrix ℂ)).det = _
  rw [hblock]
  have hsplit : (1 + z • fromBlocks 0 BC BCᵀ 0 : Matrix (L ⊕ R) (L ⊕ R) ℂ) =
      fromBlocks 1 (z • BC) (z • BCᵀ) 1 := by
    rw [← fromBlocks_one (l := L) (m := R), fromBlocks_smul, fromBlocks_add]
    simp
  rw [hsplit, det_fromBlocks_one₁₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_eq_add_neg,
    ← neg_smul, ← pow_two, hz]
  change _ = Complex.ofRealHom _
  rw [Complex.ofRealHom.map_det]
  congr 1
  have hm : (Bᵀ * B).map Complex.ofRealHom = BCᵀ * BC := by
    rw [Matrix.map_mul]
    rfl
  ext i j
  change (1 : Matrix R R ℂ) i j + (x : ℂ) * (BCᵀ * BC) i j =
    Complex.ofRealHom ((1 : Matrix R R ℝ) i j + x * (Bᵀ * B) i j)
  rw [map_add, map_mul]
  have hp := congrArg (fun M : Matrix R R ℂ => M i j) hm
  change Complex.ofRealHom ((Bᵀ * B) i j) = (BCᵀ * BC) i j at hp
  rw [hp]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- A two-coloring can be viewed as a partition in which every edge crosses. -/
theorem exists_crossing_partition {V : Type*} (G : SimpleGraph V) (hG : G.IsBipartite) :
    ∃ s : V → Prop, ∀ ⦃u v⦄, G.Adj u v → (s u ↔ ¬ s v) := by
  obtain ⟨c⟩ := hG
  refine ⟨fun u => c u = 0, ?_⟩
  intro u v huv
  have hne : c u ≠ c v := c.valid huv
  have hn : (c u).val ≠ (c v).val := fun h => hne (Fin.ext h)
  have hu := (c u).isLt
  have hv := (c v).isLt
  simp only [Fin.ext_iff, Fin.val_zero]
  omega

/-- For a bipartite graph the full-spectrum integrated resolvent is the quadratic
term minus twice the logarithm of the real imaginary-argument determinant. -/
theorem adjResolvent_eq_energy_two_sub_log {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsBipartite) (z : ℂ) {x : ℝ} (hx : 0 ≤ x)
    (hz : -(z^2) = (x : ℂ)) :
    adjResolvent G x = x * energy G 2 - 2 * Real.log (adjacencyDet G z).re := by
  classical
  obtain ⟨s, hs⟩ := exists_crossing_partition G hG
  let e := (Equiv.sumCompl s).symm
  let B : Matrix {u : V // s u} {u : V // ¬s u} ℝ :=
    fun u v => if G.Adj u.val v.val then 1 else 0
  let Q := Bᵀ * B
  let A := G.adjMatrix ℝ
  let f := reindexAlgEquiv ℝ ℝ e
  have hQ : Q.PosSemidef := by
    unfold Q
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self B
  have hb : reindex e e A = bipartiteBlock B := reindex_adjMatrix_eq_bipartiteBlock G s hs
  have htr : (A^2).trace = Q.trace + Q.trace := by
    have hsq : f (A^2) = fromBlocks (B * Bᵀ) 0 0 Q := by
      rw [map_pow]
      change (reindex e e A)^2 = _
      rw [hb, bipartiteBlock_sq]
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
  have htwo : energy G 2 = (A^2).trace := by
    simpa using energy_even_eq_trace G 1
  have hd := adjacencyDet_eq_gram G e B z x hz hb
  have hr : adjResolvent G x = 2 * matrixResolvent Q hQ.isHermitian x :=
    adjResolvent_eq_two_gram G e B hx hb
  rw [hr, matrixResolvent_eq_trace_log_det _ hQ hx, htwo, htr, hd, Complex.ofReal_re]
  ring

/-- A canonical imaginary parameter whose negative square is the real input. -/
theorem neg_sq_imag_sqrt {x : ℝ} (hx : 0 ≤ x) :
    -((Real.sqrt x : ℂ) * Complex.I)^2 = (x : ℂ) := by
  rw [mul_pow, Complex.I_sq, mul_neg_one, neg_neg, ← Complex.ofReal_pow, Real.sq_sqrt hx]

/-- The real imaginary-argument adjacency determinant of the path is the continuant. -/
theorem adjacencyDet_pathGraph_re (z : ℂ) (n : ℕ) {x : ℝ} (hz : -(z^2) = (x : ℂ)) :
    (adjacencyDet (pathGraph n) z).re = pathRecurrence x n := by
  rw [adjacencyDet_pathGraph, hz]
  have hc : pathRecurrence (x : ℂ) n = Complex.ofReal (pathRecurrence x n) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [pathRecurrence]
    | one => simp [pathRecurrence]
    | more n h₀ h₁ =>
      rw [pathRecurrence, pathRecurrence, h₀, h₁]
      push_cast
      rfl
  rw [hc, Complex.ofReal_re]

private theorem path_charmatrix_eq (n : ℕ) : by
    classical
    exact ((pathGraph n).adjMatrix ℝ).charmatrix = pathMat (X : ℝ[X]) (-1) n := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp [pathMat, SimpleGraph.adjMatrix_apply]
  · rw [Matrix.charmatrix_apply_ne _ _ _ hij]
    simp only [pathMat, ite_eq_right hij, SimpleGraph.adjMatrix_apply, pathGraph_adj]
    split <;> simp

/-- The characteristic polynomial of the path is the rescaled Chebyshev polynomial
of the second kind, evaluated at `z / 2`. -/
theorem path_charpoly_eval (n : ℕ) (z : ℝ) : by
    classical
    exact ((pathGraph n).adjMatrix ℝ).charpoly.eval z =
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (z/2) := by
  classical
  suffices h : (pathMat (X : ℝ[X]) (-1) n).det.eval z =
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (z/2) by
    rw [Matrix.charpoly, path_charmatrix_eq]
    exact h
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [pathMat]; ring
  | more n h₀ h₁ =>
    rw [pathMat_det_step]
    simp only [neg_one_sq, one_mul, Nat.cast_add, Nat.cast_ofNat]
    rw [Polynomial.Chebyshev.U_add_two]
    simp only [eval_sub, eval_mul, eval_X, eval_ofNat, h₀, h₁, Nat.cast_add, Nat.cast_one]
    ring

private theorem pathCos_strictAnti (n : ℕ) : StrictAnti (fun k : Fin n =>
    2 * Real.cos (((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) := by
  intro i j hij
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hj : (j.val : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have := j.isLt
    exact_mod_cast (Nat.add_le_add_right this.le 1)
  have ha : ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) ≤ Real.pi :=
    (div_le_iff₀ hd).mpr (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hj Real.pi_pos.le)
  have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  exact mul_lt_mul_of_pos_left (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ha
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos) hd)) (by norm_num)

/-- The actual adjacency eigenvalues of a path, in descending order, including
zero when the path has odd order. -/
theorem adjacencyEigenvalues_pathGraph (n : ℕ) (k : Fin n) :
    adjacencyEigenvalues (pathGraph n) (Fin.cast (Fintype.card_fin n).symm k) =
      2 * Real.cos (((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  classical
  let f (k : Fin n) := 2 * Real.cos (((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
  let A : Matrix (Fin n) (Fin n) ℝ :=
    @SimpleGraph.adjMatrix ℝ (Fin n) (pathGraph n) (fun _ _ => Classical.propDecidable _) _ _
  have hroot (k : Fin n) : f k ∈ A.charpoly.roots := by
    apply (Polynomial.mem_roots A.charpoly_monic.ne_zero).2
    unfold Polynomial.IsRoot
    have he := path_charpoly_eval n (f k)
    have hA : A = (pathGraph n).adjMatrix ℝ := by
      ext i j
      simp only [A, SimpleGraph.adjMatrix_apply]
      by_cases hij : (pathGraph n).Adj i j <;> simp [hij]
    rw [hA]
    exact he.trans (by
      have hf : f k / 2 = Real.cos (((k.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
        unfold f
        ring
      rw [hf]
      have hu := Polynomial.Chebyshev.rootMultiplicity_U_real (n := n) (k := k.val) k.isLt
      apply (Polynomial.mem_roots (Polynomial.Chebyshev.U_ne_zero ℝ (n : ℤ) (by omega))).1
      rw [← Multiset.count_pos, Polynomial.count_roots, hu]
      omega)
  have hm : (↑(List.ofFn f) : Multiset ℝ) = A.charpoly.roots := by
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset ?_).2 ?_) ?_
    · exact List.nodup_ofFn.mpr (pathCos_strictAnti n).injective
    · intro z hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact hroot i
    · rw [Multiset.coe_card, List.length_ofFn]
      exact (Polynomial.card_roots' _).trans_eq (by simp [A, Matrix.charpoly_natDegree_eq_dim])
  have hs := adjacencyEigenvalues_eq_roots (pathGraph n)
  change A.charpoly.roots.sort (· ≥ ·) = _ at hs
  rw [← hm, Multiset.coe_sort, List.mergeSort_of_pairwise] at hs
  · rw [List.ofFn_congr (Fintype.card_fin n) (adjacencyEigenvalues (pathGraph n))] at hs
    exact (congrFun (List.ofFn_inj.mp hs) k).symm
  · simp only [decide_eq_true_eq]
    exact (pathCos_strictAnti n).antitone.sortedGE_ofFn.pairwise

end PathEnergy
