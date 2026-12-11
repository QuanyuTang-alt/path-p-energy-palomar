module

public import PathEnergy.BipartiteGram
import Mathlib.Tactic

/-! Finite-dimensional estimates for the rank-one stop-loss gain in Section 5. -/

public noncomputable section
open Matrix Set
open scoped BigOperators

namespace PathEnergy

/-- Supporting-line inequality for the positive-part square. -/
theorem stopLoss_support (u v t : ℝ) :
    stopLoss u t + 2 * max (u-t) 0 * (v-u) ≤ stopLoss v t := by
  unfold stopLoss
  by_cases hu : 0 ≤ u-t <;> by_cases hv : 0 ≤ v-t
  · rw [max_eq_left hu, max_eq_left hv]; nlinarith [sq_nonneg (v-u)]
  · rw [max_eq_left hu, max_eq_right (le_of_not_ge hv)]
    nlinarith [sq_nonneg (u-t), mul_nonpos_of_nonneg_of_nonpos hu (le_of_not_ge hv)]
  · rw [max_eq_right (le_of_not_ge hu), max_eq_left hv]
    simpa using sq_nonneg (v-t)
  · rw [max_eq_right (le_of_not_ge hu), max_eq_right (le_of_not_ge hv)]; simp

/-- A supporting-line bound for the change of the symmetric spectral sum after adding
one rank-one term. The bound is obtained directly from the two orthonormal eigenbases. -/
theorem stopLoss_spectral_rankOne_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (b : ι → ℝ) (s t : ℝ)
    (hB : (A + s • vecMulVec b b).IsHermitian) :
    2*s*(∑ i, max (hA.eigenvalues i-t) 0 *
      ((star (hA.eigenvectorUnitary : Matrix ι ι ℝ)) *ᵥ b) i ^ 2) ≤
      (∑ i, stopLoss (hB.eigenvalues i) t) - ∑ i, stopLoss (hA.eigenvalues i) t := by
  let B := A + s • vecMulVec b b
  let U := hA.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ _ (star U)
  let C := F B
  have hc : C.IsHermitian := by
    change star B = B at hB
    change star (F B) = F B
    rw [← map_star, hB]
  have hp : C.charpoly = B.charpoly := by
    dsimp [C, F]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp
  have hspec := (hc.eigenvalues_eq_eigenvalues_iff hB).mpr hp
  let Q := hc.eigenvectorUnitary
  let M : Matrix ι ι ℝ := Q
  have ht : star M = Mᵀ := by ext i j; exact star_trivial _
  have hL : M*Mᵀ = 1 := by rw [← ht]; exact Unitary.coe_mul_star_self Q
  have hR : Mᵀ*M = 1 := by rw [← ht]; exact Unitary.coe_star_mul_self Q
  have hrow (i : ι) : (∑ j, M i j ^ 2) = 1 := by
    have h := congrArg (fun X : Matrix ι ι ℝ => X i i) hL
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using h
  have hcol (j : ι) : (∑ i, M i j ^ 2) = 1 := by
    have h := congrArg (fun X : Matrix ι ι ℝ => X j j) hR
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using h
  have hdiag (i : ι) : C i i = ∑ j, M i j ^ 2 * hc.eigenvalues j := by
    have hC : C = M * diagonal hc.eigenvalues * Mᵀ := by
      rw [← ht]
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using hc.spectral_theorem
    calc
      _ = (M * diagonal hc.eigenvalues * Mᵀ) i i := congrArg (fun X : Matrix ι ι ℝ => X i i) hC
      _ = _ := by
        rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply, Matrix.mul_diagonal]
        exact Finset.sum_congr rfl fun j _ => by ring
  have hC' (i : ι) : C i i = hA.eigenvalues i + s * ((star (U : Matrix ι ι ℝ)) *ᵥ b) i ^ 2 := by
    have hFA : F A = diagonal hA.eigenvalues := by
      simpa only [F, U, RCLike.ofReal_real_eq_id, Function.id_comp] using
        hA.conjStarAlgAut_star_eigenvectorUnitary
    have hfb : F (vecMulVec b b) = vecMulVec ((star (U : Matrix ι ι ℝ)) *ᵥ b)
        ((star (U : Matrix ι ι ℝ)) *ᵥ b) := by
      have hU : (star (U : Matrix ι ι ℝ))ᵀ = U := by ext i j; exact star_trivial _
      change star (U : Matrix ι ι ℝ) * vecMulVec b b * (U : Matrix ι ι ℝ) = _
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
      congr 1
      conv_lhs => rw [← hU, Matrix.vecMul_transpose]
    change (F (A+s • vecMulVec b b)) i i = _
    rw [map_add, map_smul, hFA, hfb]
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, pow_two]
  let f (i : ι) := stopLoss (hA.eigenvalues i) t
  let d (i : ι) := 2 * max (hA.eigenvalues i-t) 0
  have hline (i : ι) : f i + d i * (C i i - hA.eigenvalues i) ≤
      ∑ j, M i j ^ 2 * stopLoss (hc.eigenvalues j) t := by
    calc
      _ = ∑ j, M i j ^ 2 * (f i + d i * (hc.eigenvalues j - hA.eigenvalues i)) := by
        rw [hdiag]
        calc
          _ = (∑ j, M i j ^ 2) * f i + d i *
              ((∑ j, M i j ^ 2 * hc.eigenvalues j) - (∑ j, M i j ^ 2) * hA.eigenvalues i) := by
            rw [hrow, one_mul, one_mul]
          _ = _ := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (stopLoss_support (hA.eigenvalues i) (hc.eigenvalues j) t) (sq_nonneg _)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hline i)
  rw [Finset.sum_comm (f := fun i j => M i j ^ 2 * stopLoss (hc.eigenvalues j) t)] at hsum
  simp only [← Finset.sum_mul, hcol, one_mul, hspec, hC'] at hsum
  simp only [f, d, Finset.sum_add_distrib] at hsum
  have hs' : (∑ i, (2 * max (hA.eigenvalues i - t) 0) *
        (hA.eigenvalues i + s * ((star (U : Matrix ι ι ℝ)) *ᵥ b) i ^ 2 - hA.eigenvalues i)) =
      2*s*(∑ i, max (hA.eigenvalues i-t) 0 * ((star (U : Matrix ι ι ℝ)) *ᵥ b) i ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs'] at hsum
  linarith

/-- Jensen's lower bound for the quadratic form of the positive part of a matrix. -/
theorem spectral_positive_part_leverage {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (b : ι → ℝ) (t : ℝ) :
    max ((b ⬝ᵥ (A *ᵥ b)) - t * (b ⬝ᵥ b)) 0 ≤
      ∑ i, max (hA.eigenvalues i-t) 0 *
        ((star (hA.eigenvectorUnitary : Matrix ι ι ℝ)) *ᵥ b) i ^ 2 := by
  let U := hA.eigenvectorUnitary
  let M : Matrix ι ι ℝ := U
  let c := star M *ᵥ b
  have hT : star M = Mᵀ := by ext i j; exact star_trivial _
  have hL : M * Mᵀ = 1 := by rw [← hT]; exact Unitary.coe_mul_star_self U
  have hD : A = M * diagonal hA.eigenvalues * Mᵀ := by
    rw [← hT]
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hA.spectral_theorem
  have he (v : ι → ℝ) : b ⬝ᵥ (M *ᵥ v) = c ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec]
    congr 1
    unfold c
    rw [hT, ← Matrix.vecMul_transpose, transpose_transpose]
  have hs : b ⬝ᵥ b = ∑ i, c i ^ 2 := by
    calc
      _ = b ⬝ᵥ (M *ᵥ c) := by
        unfold c
        rw [hT, mulVec_mulVec, hL, one_mulVec]
      _ = c ⬝ᵥ c := he c
      _ = _ := by simp only [dotProduct, pow_two]
  have hq : b ⬝ᵥ (A *ᵥ b) = ∑ i, hA.eigenvalues i * c i ^ 2 := by
    conv_lhs => rw [hD, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← hT]
    change b ⬝ᵥ (M *ᵥ (diagonal hA.eigenvalues *ᵥ c)) = _
    rw [he, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  rw [hs, hq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply max_le
  · apply Finset.sum_le_sum
    intro i _
    calc
      _ = (hA.eigenvalues i - t) * c i ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (sq_nonneg _)

/-- A one-sided error bound for the supporting-line approximation. -/
lemma stopLoss_increment_upper (u t h : ℝ) (hh : 0 ≤ h) :
    stopLoss (u+h) t - stopLoss u t ≤ 2 * max (u-t) 0 * h + h^2 := by
  unfold stopLoss
  by_cases hu : 0 ≤ u-t
  · rw [max_eq_left hu, max_eq_left (by linarith : 0 ≤ u+h-t)]
    ring_nf
    exact le_rfl
  · rw [max_eq_right (le_of_not_ge hu)]
    have h₀ : 0 ≤ max (u+h-t) 0 := le_max_right _ _
    have h₁ : max (u+h-t) 0 ≤ h := max_le (by linarith) hh
    simpa using pow_le_pow_left₀ h₀ h₁ 2

/-- The rank-one lower gain of Lemma 5.2, in its equivalent endpoint form.
The finite-increment argument avoids differentiating ordered eigenvalues. -/
theorem stopLoss_rankOne_gain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (b : ι → ℝ) (t : ℝ)
    (hd : 0 < b ⬝ᵥ b) (hB : (A + vecMulVec b b).IsHermitian) :
    stopLoss ((b ⬝ᵥ (A *ᵥ b))/(b ⬝ᵥ b) + b ⬝ᵥ b) t -
      stopLoss ((b ⬝ᵥ (A *ᵥ b))/(b ⬝ᵥ b)) t ≤
      (∑ i, stopLoss (hB.eigenvalues i) t) - ∑ i, stopLoss (hA.eigenvalues i) t := by
  let d := b ⬝ᵥ b
  let γ := b ⬝ᵥ (A *ᵥ b)
  let P := vecMulVec b b
  let M (r : ℝ) := A + r • P
  have hP : P.IsHermitian := by
    change Pᴴ = P
    ext i j
    change star (b j * b i) = b i * b j
    rw [star_trivial, mul_comm]
  have hM (r : ℝ) : (M r).IsHermitian := hA.add (hP.smul (star_trivial r))
  let F (r : ℝ) := (∑ i, stopLoss ((hM r).eigenvalues i) t) - stopLoss (γ/d + r*d) t
  have hq (r : ℝ) : b ⬝ᵥ (M r *ᵥ b) = γ + r*d^2 := by
    unfold M P γ d
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Matrix.vecMulVec_mulVec, dotProduct_smul]
    change b ⬝ᵥ (A *ᵥ b) + r * ((b ⬝ᵥ b) * (b ⬝ᵥ b)) = _
    ring
  have hd' : 0 < d := hd
  have step (r h : ℝ) (hh : 0 ≤ h) : -(h*d)^2 ≤ F (r+h) - F r := by
    have hM' : (M r + h • vecMulVec b b).IsHermitian := (hM r).add (hP.smul (star_trivial h))
    have hC : M r + h • vecMulVec b b = M (r+h) := by
      unfold M P
      rw [add_smul, add_assoc]
    have hs := stopLoss_spectral_rankOne_step (M r) (hM r) b h t hM'
    have hJ := spectral_positive_part_leverage (M r) (hM r) b t
    rw [hq] at hJ
    have hEq : max (γ + r*d^2 - t*d) 0 = d*max (γ/d + r*d - t) 0 := by
      rw [mul_max_of_nonneg _ _ hd'.le, mul_zero]
      congr 1
      field_simp
    change max (γ + r*d^2 - t*d) 0 ≤ _ at hJ
    rw [hEq] at hJ
    have hs' := (mul_le_mul_of_nonneg_left hJ (show 0 ≤ 2*h by positivity)).trans hs
    have hp := stopLoss_increment_upper (γ/d+r*d) t (h*d) (mul_nonneg hh hd'.le)
    have hh' : γ/d+(r+h)*d = (γ/d+r*d)+h*d := by ring
    have heigen : hM'.eigenvalues = (hM (r+h)).eigenvalues :=
      (hM'.eigenvalues_eq_eigenvalues_iff (hM (r+h))).mpr (congrArg Matrix.charpoly hC)
    rw [heigen] at hs'
    unfold F
    rw [hh']
    linarith only [hs', hp]
  have final : F 0 ≤ F 1 := by
    by_contra! hn
    have hpos : 0 < F 0 - F 1 := sub_pos.mpr hn
    obtain ⟨N, hN⟩ := exists_nat_gt (d^2 / (F 0-F 1))
    have hNpos : (0 : ℝ) < N := (div_nonneg (sq_nonneg _) hpos.le).trans_lt hN
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    let δ : ℝ := 1/(N : ℝ)
    have hδ : 0 ≤ δ := by positivity
    have htel (k : ℕ) : F 0 - (k : ℝ)*(δ*d)^2 ≤ F ((k : ℝ)*δ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk := step ((k : ℝ)*δ) δ hδ
        rw [Nat.cast_succ, show ((k : ℝ)+1)*δ = (k : ℝ)*δ+δ by ring]
        linarith only [ih, hk]
    have hend := htel N
    have hnδ : (N : ℝ)*δ = 1 := by unfold δ; field_simp
    rw [hnδ] at hend
    have hsmall : d^2 < (N : ℝ)*(F 0-F 1) := by
      have h := (div_lt_iff₀ hpos).mp hN
      simpa only [mul_comm] using h
    have herr : (N : ℝ)*(δ*d)^2 = d^2/(N : ℝ) := by unfold δ; field_simp
    rw [herr] at hend
    have hbound := (div_lt_iff₀ hNpos).mpr (show d^2 < (F 0-F 1)*(N : ℝ) by linarith)
    linarith only [hend, hbound]
  have h0 : M 0 = A := by simp [M]
  have h1 : M 1 = A + vecMulVec b b := by simp [M,P]
  have hE0 : (hM 0).eigenvalues = hA.eigenvalues :=
    ((hM 0).eigenvalues_eq_eigenvalues_iff hA).mpr (congrArg Matrix.charpoly h0)
  have hE1 : (hM 1).eigenvalues = hB.eigenvalues :=
    ((hM 1).eigenvalues_eq_eigenvalues_iff hB).mpr (congrArg Matrix.charpoly h1)
  unfold F at final
  rw [hE0, hE1, zero_mul, add_zero, one_mul] at final
  change stopLoss (γ/d + d) t - stopLoss (γ/d) t ≤ _
  linarith only [final]

/-- The local non-backtracking count in the Gram quadratic form of Lemma 5.2:
the sum of squared common-neighbor counts at all vertices other than `v`. -/
@[expose] def deletionLeverage {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : ℝ := by
  classical
  exact ∑ u : {u : V // u ≠ v}, (∑ w : V,
    if G.Adj u.val w ∧ G.Adj v w then (1 : ℝ) else 0)^2

/-- The rank-one stop-loss lower bound for a deleted bipartite vertex. The full
adjacency spectrum contributes a factor of two relative to the Gram spectrum. -/
theorem adjStopLoss_delete_gain {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → Prop) [DecidablePred s]
    (hcross : ∀ ⦃u v⦄, G.Adj u v → (s u ↔ ¬ s v)) (v : V) (hv : s v)
    (hd : by classical exact 0 < G.degree v) {t : ℝ} (ht : 0 ≤ t) :
    2 * (stopLoss (deletionLeverage G v / (by classical exact (G.degree v : ℝ)) +
        (by classical exact (G.degree v : ℝ))) t -
        stopLoss (deletionLeverage G v / (by classical exact (G.degree v : ℝ))) t) ≤
      adjStopLoss G t - (by classical exact adjStopLoss (G.induce {u | u ≠ v}) t) := by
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
  let b := B a
  have hd' : b ⬝ᵥ b = (G.degree v : ℝ) := by
    rw [G.degree_eq_sum_if_adj]
    have hsplit := (Equiv.sumCompl s).sum_comp (fun w : V => if G.Adj v w then (1 : ℝ) else 0)
    rw [Fintype.sum_sum_type] at hsplit
    rw [← hsplit]
    simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
    have hz : (∑ w : L, if G.Adj v w.val then (1 : ℝ) else 0) = 0 := by
      exact Finset.sum_eq_zero fun w _ => ite_eq_right (fun h => (hcross h).mp hv w.property)
    change (∑ w : R, B a w * B a w) =
      (∑ w : L, if G.Adj v w.val then (1 : ℝ) else 0) +
      (∑ w : R, if G.Adj v w.val then (1 : ℝ) else 0)
    rw [hz, zero_add]
    apply Finset.sum_congr rfl
    intro w _
    change (if G.Adj v w.val then (1 : ℝ) else 0) * (if G.Adj v w.val then 1 else 0) = _
    split <;> simp
  have hgam : b ⬝ᵥ ((B₀ᵀ * B₀) *ᵥ b) = deletionLeverage G v := by
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec B₀]
    change (∑ i : L₀, (B₀ *ᵥ b) i * (B₀ *ᵥ b) i) = _
    let f (u : W) := (∑ w : V, if G.Adj u.val w ∧ G.Adj v w then (1 : ℝ) else 0)^2
    change _ = ∑ u : W, f u
    rw [← (Equiv.sumCompl s₀).sum_comp f, Fintype.sum_sum_type]
    simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
    have hz : (∑ u : {u : W // ¬s₀ u}, f u.val) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      have hh (w : V) : ¬(G.Adj u.val.val w ∧ G.Adj v w) :=
        fun h => u.property ((hcross h.1).mpr ((hcross h.2).mp hv))
      simp [f, hh]
    rw [hz, add_zero, ← eL.symm.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    have hsplit := (Equiv.sumCompl s).sum_comp
      (fun w : V => if G.Adj i.val.val w ∧ G.Adj v w then (1 : ℝ) else 0)
    rw [Fintype.sum_sum_type] at hsplit
    simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr] at hsplit
    have hz' : (∑ w : L, if G.Adj i.val.val w.val ∧ G.Adj v w.val then (1 : ℝ) else 0) = 0 := by
      exact Finset.sum_eq_zero fun w _ => ite_eq_right (fun h => (hcross h.2).mp hv w.property)
    change (B₀ *ᵥ b) i * (B₀ *ᵥ b) i =
      (∑ w : V, if G.Adj i.val.val w ∧ G.Adj v w then (1 : ℝ) else 0)^2
    rw [← hsplit]
    change (B₀ *ᵥ b) i * (B₀ *ᵥ b) i =
      ((∑ w : L, if G.Adj i.val.val w.val ∧ G.Adj v w.val then (1 : ℝ) else 0) +
        (∑ w : R, if G.Adj i.val.val w.val ∧ G.Adj v w.val then (1 : ℝ) else 0))^2
    rw [hz', zero_add, ← pow_two]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    change (if G.Adj i.val.val w.val then (1 : ℝ) else 0) * (if G.Adj v w.val then 1 else 0) = _
    by_cases h₁ : G.Adj i.val.val w.val <;> by_cases h₂ : G.Adj v w.val <;> simp [h₁,h₂]
  let Q := B₀ᵀ * B₀
  have hQ : Q.IsHermitian := by
    unfold Q
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_conjTranspose_mul_self B₀).isHermitian
  have hP : (Bᵀ * B).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_conjTranspose_mul_self B).isHermitian
  have hE : Bᵀ * B = Q + vecMulVec b b := gram_eq_delete_row_add (B := B) a B₀ (fun _ _ => rfl)
  have hP' : (Q + vecMulVec b b).IsHermitian := hE ▸ hP
  have hs := stopLoss_rankOne_gain Q hQ b t (by rw [hd']; exact_mod_cast hd) hP'
  have hspec : hP'.eigenvalues = hP.eigenvalues :=
    (hP'.eigenvalues_eq_eigenvalues_iff hP).mpr (congrArg Matrix.charpoly hE.symm)
  change b ⬝ᵥ (Q *ᵥ b) = _ at hgam
  rw [hspec, hgam, hd'] at hs
  have hg : adjStopLoss G t = 2 * ∑ i, stopLoss (hP.eigenvalues i) t :=
    adjStopLoss_eq_two_biadjacency G s hcross ht
  have hh : adjStopLoss H t = 2 * ∑ i, stopLoss (hQ.eigenvalues i) t :=
    squared_adjacency_sum_eq_two_gram H e₀ B₀ hb₀ hQ (fun u => stopLoss u t) (by simp [stopLoss, ht])
  change _ ≤ adjStopLoss G t - adjStopLoss H t
  rw [hg, hh]
  linarith only [hs]

/-- Lemma 5.3: the deletion quadratic form dominates the sum, over neighbors of
`v`, of their degrees in the vertex-deleted graph. -/
theorem deletionLeverage_ge_neighbor_degrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : by
    classical
    let H := G.induce {u | u ≠ v}
    exact (∑ w : {w : V // G.Adj v w}, (H.degree ⟨w.val, w.property.ne.symm⟩ : ℝ)) ≤
      deletionLeverage G v := by
  classical
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u | u ≠ v}
  let f (u : W) (w : V) : ℕ := if G.Adj u.val w ∧ G.Adj v w then 1 else 0
  have hs (u : W) : (∑ w : V, if G.Adj u.val w ∧ G.Adj v w then (1 : ℝ) else 0) =
      ((∑ w, f u w : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun w _ => by unfold f; split <;> norm_num
  have hi (w : V) : (∑ u : W, if G.Adj u.val w ∧ G.Adj v w then (1 : ℝ) else 0) =
      if h : G.Adj v w then (H.degree ⟨w,h.ne.symm⟩ : ℝ) else 0 := by
    by_cases h : G.Adj v w
    · rw [dite_eq_left h, H.degree_eq_sum_if_adj]
      exact Finset.sum_congr rfl fun u _ => by
        change (if G.Adj u.val w ∧ G.Adj v w then (1 : ℝ) else 0) =
          if G.Adj w u.val then 1 else 0
        simp only [h, and_true, show G.Adj u.val w = G.Adj w u.val from propext ⟨.symm, .symm⟩]
    · simp [h]
  change (∑ w : {w : V // G.Adj v w}, (H.degree ⟨w.val,w.property.ne.symm⟩ : ℝ)) ≤ _
  have hu : (∑ w : {w : V // G.Adj v w}, (H.degree ⟨w.val,w.property.ne.symm⟩ : ℝ)) =
      ∑ w : V, if h : G.Adj v w then (H.degree ⟨w,h.ne.symm⟩ : ℝ) else 0 := by
    let e := Equiv.sumCompl (fun w => G.Adj v w)
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hp (w : {w : V // G.Adj v w}) :
        (if h : G.Adj v (e (.inl w)) then (H.degree ⟨e (.inl w), h.ne.symm⟩ : ℝ) else 0) =
          (H.degree ⟨w.val,w.property.ne.symm⟩ : ℝ) := by
      change (if h : G.Adj v w.val then (H.degree ⟨w.val,h.ne.symm⟩ : ℝ) else 0) = _
      exact dite_eq_left w.property
    have hn (w : {w : V // ¬G.Adj v w}) :
        (if h : G.Adj v (e (.inr w)) then (H.degree ⟨e (.inr w), h.ne.symm⟩ : ℝ) else 0) = 0 := by
      change (if h : G.Adj v w.val then (H.degree ⟨w.val,h.ne.symm⟩ : ℝ) else 0) = 0
      exact dite_eq_right w.property
    simp only [hp, hn, Finset.sum_const_zero, add_zero]
  rw [hu]
  simp_rw [← hi]
  rw [Finset.sum_comm]
  unfold deletionLeverage
  apply Finset.sum_le_sum
  intro u _
  rw [hs]
  exact_mod_cast (show ∑ w, f u w ≤ (∑ w, f u w)^2 by
    cases hk : ∑ w, f u w with
    | zero => simp
    | succ n => nlinarith)

end PathEnergy
