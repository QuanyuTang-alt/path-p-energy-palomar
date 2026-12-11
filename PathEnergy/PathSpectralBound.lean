module

public import PathEnergy.StopLossIntervals
import Mathlib.Tactic

/-! The high-threshold part of the graph stop-loss comparison. -/

public noncomputable section
open Matrix SimpleGraph
open scoped BigOperators

namespace PathEnergy

private theorem path_degree_le_two (n : ℕ) (i : Fin n) : (pathGraph n).degree i ≤ 2 := by
  let a : Fin n := ⟨i.val - 1, by omega⟩
  let b : Fin n := ⟨min (i.val + 1) (n-1), by omega⟩
  have hs : (pathGraph n).neighborFinset i ⊆ {a,b} := by
    intro j hj
    have hj' : (pathGraph n).Adj i j := by simpa only [mem_neighborFinset] using hj
    have ha := pathGraph_adj.mp hj'
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases ha with ha | ha
    · right
      apply Fin.ext
      dsimp [b]
      omega
    · left
      apply Fin.ext
      dsimp [a]
      omega
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _ |>.trans (by simp))

/-- A uniform absolute row-sum bound bounds the absolute real spectrum. -/
theorem abs_eigenvalues_le_of_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (B : ℝ)
    (hB : ∀ i, ∑ j, |A i j| ≤ B) (k : V) : |hA.eigenvalues k| ≤ B := by
  let u : V → ℝ := ⇑(hA.eigenvectorBasis k)
  let a := hA.eigenvalues k
  have hu : u ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero k)
  have he : A *ᵥ u = a • u := hA.mulVec_eigenvectorBasis k
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|)
    ⟨j, Finset.mem_univ j⟩
  have hpos : 0 < |u i| := (abs_pos.mpr hj).trans_le (hi j (Finset.mem_univ j))
  have hs : a * u i = ∑ j, A i j * u j := by
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using (congrFun he i).symm
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = |a * u i| := (abs_mul _ _).symm
    _ ≤ ∑ j, |A i j * u j| := by
      rw [hs]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * |u i| := by
      apply Finset.sum_le_sum
      intro j hj'
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi j hj') (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hB i) hpos.le

/-- Every eigenvalue of a finite simple graph lies in the interval of radius equal
 to any uniform bound on the vertex degrees. -/
theorem abs_adjacencyEigenvalues_le_of_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (hd : ∀ i, Nat.card (G.neighborSet i) ≤ d)
    (k : Fin (Fintype.card V)) : |adjacencyEigenvalues G k| ≤ (d : ℝ) := by
  classical
  let hA := G.isHermitian_adjMatrix ℝ
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let u : V → ℝ := ⇑(hA.eigenvectorBasis (e k))
  let a := adjacencyEigenvalues G k
  have hu : u ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero _)
  have he : G.adjMatrix ℝ *ᵥ u = a • u := by
    have h := hA.mulVec_eigenvectorBasis (e k)
    have ha : hA.eigenvalues (e k) = a := by
      unfold Matrix.IsHermitian.eigenvalues a adjacencyEigenvalues
      change hA.eigenvalues₀ (e.symm (e k)) = hA.eigenvalues₀ k
      rw [e.symm_apply_apply]
    rw [ha] at h
    exact h
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|)
    ⟨j, Finset.mem_univ j⟩
  have hpos : 0 < |u i| := (abs_pos.mpr hj).trans_le (hi j (Finset.mem_univ j))
  have hs : a * u i = ∑ j, (if G.Adj i j then (1 : ℝ) else 0) * u j := by
    have h := congrFun he i
    simpa only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = |a * u i| := (abs_mul _ _).symm
    _ ≤ ∑ j, |(if G.Adj i j then (1 : ℝ) else 0) * u j| := by
      rw [hs]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (if G.Adj i j then (1 : ℝ) else 0) * |u i| := by
      apply Finset.sum_le_sum
      intro j hj'
      by_cases h : G.Adj i j
      · simpa [h] using hi j hj'
      · simp [h]
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← G.degree_eq_sum_if_adj]
      have hi' := hd i
      rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hi'
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hpos.le

/-- For thresholds at least four, the path's squared adjacency spectrum contributes zero. -/
theorem adjStopLoss_pathGraph_eq_zero_of_four_le (n : ℕ) {t : ℝ} (ht : 4 ≤ t) :
    adjStopLoss (pathGraph n) t = 0 := by
  unfold adjStopLoss
  apply Finset.sum_eq_zero
  intro k _
  have hdeg (i : Fin n) : Nat.card ((pathGraph n).neighborSet i) ≤ 2 := by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    exact path_degree_le_two n i
  have h := abs_adjacencyEigenvalues_le_of_degree_le (pathGraph n) 2 hdeg k
  norm_num at h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hsq
  simp [stopLoss, max_eq_right (show adjacencyEigenvalues (pathGraph n) k ^ 2 - t ≤ 0 by linarith)]

/-- The high-threshold slice of Theorem 4.5 is valid for every graph. -/
theorem adjStopLoss_path_le_of_four_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : ℝ} (ht : 4 ≤ t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  rw [adjStopLoss_pathGraph_eq_zero_of_four_le _ ht]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- At threshold zero the stop-loss sum is the fourth energy. -/
theorem adjStopLoss_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    adjStopLoss G 0 = energy G 4 := by
  rw [energy_eq_squared_powerSum]
  have he : (4 : ℝ) / 2 = ↑(2 : ℕ) := by norm_num
  simp only [he, Real.rpow_natCast, adjStopLoss, stopLoss, sub_zero,
    max_eq_left (sq_nonneg _)]

private theorem continuous_adjStopLoss {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) : Continuous (adjStopLoss K) := by
  unfold adjStopLoss stopLoss
  exact continuous_finsetSum _ (fun i _ => ((continuous_const.sub continuous_id).max
    continuous_const).pow 2)

/-- For each connected nonpath, stop-loss comparison is strict on a neighborhood
of zero (the size of the neighborhood may depend on the graph). -/
theorem adjStopLoss_path_lt_near_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (h : ¬ Nonempty (G ≃g pathGraph (Fintype.card V))) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, |t| < ε →
      adjStopLoss (pathGraph (Fintype.card V)) t < adjStopLoss G t := by
  let P := pathGraph (Fintype.card V)
  have hs : adjStopLoss P 0 < adjStopLoss G 0 := by
    rw [adjStopLoss_zero, adjStopLoss_zero]
    exact lt_of_le_of_ne (path_minimality_four G hG)
      (fun he => h ((energy_four_eq_iff_iso_path G hG).mp he.symm))
  have ho : IsOpen {t : ℝ | adjStopLoss P t < adjStopLoss G t} :=
    isOpen_lt (continuous_adjStopLoss P) (continuous_adjStopLoss G)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho 0 hs
  refine ⟨ε,hε,fun t ht => hsub ?_⟩
  simpa [Metric.mem_ball, Real.dist_eq] using ht

end PathEnergy
