module

public import PathEnergy.CycleTrig
public import PathEnergy.PathStopLoss
public import PathEnergy.StopLossIntervals

/-! The full second-order stop-loss comparison for pure even cycles. -/

public section

open SimpleGraph
open scoped BigOperators Real

namespace PathEnergy

private theorem cos_sq_mono_on_half {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ π/2) : (2 * Real.cos y)^2 ≤ (2 * Real.cos x)^2 := by
  have h₁ := Real.cos_nonneg_of_mem_Icc (x := y) ⟨by linarith [Real.pi_pos], hy⟩
  have h₂ := Real.cos_le_cos_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos]) hxy
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₂ (by norm_num)) 2

private theorem pathSquared_mono_even (m j : ℕ) (hj : j+1 < m) :
    pathSquared (2*m) (j+1) ≤ pathSquared (2*m) j := by
  unfold pathSquared
  push_cast
  have hj' : (j : ℝ)+2 ≤ m := by exact_mod_cast (show j+2 ≤ m by omega)
  apply cos_sq_mono_on_half (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hj'), Real.pi_pos]

private theorem pathSquared_le_cycleSquared (m j k : ℕ) (hm : 2 ≤ m)
    (hk : k < m) (hjk : j*(2*m+1) ≤ (k+1)*m) :
    pathSquared (2*m) k ≤ evenCycleSquared m j := by
  unfold pathSquared evenCycleSquared
  push_cast
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk' : (k : ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m by omega)
  have hjk' : (j : ℝ)*(2*(m : ℝ)+1) ≤ ((k : ℝ)+1)*(m : ℝ) := by exact_mod_cast hjk
  apply cos_sq_mono_on_half (by positivity)
  · rw [div_le_div_iff₀ hm' (by positivity)]
    nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hjk')]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hk'), Real.pi_pos]

private theorem stopLoss_mono_value (t : ℝ) {x y : ℝ} (h : x ≤ y) :
    stopLoss x t ≤ stopLoss y t :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right h t) le_rfl) 2

private theorem sum_range_double (f : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (2*k), f j = ∑ j ∈ Finset.range k, (f (2*j)+f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- Theorem 4.16: the path on `2*m` vertices has no greater second-order
stop-loss than the cycle on the same number of vertices. -/
theorem adjStopLoss_path_le_evenCycle (m : ℕ) (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    adjStopLoss (pathGraph (2*m)) t ≤ adjStopLoss (cycleGraph (2*m)) t := by
  have hz : stopLoss 0 t = 0 := by simp [stopLoss, ht]
  unfold adjStopLoss
  rw [path_spectral_sum_half _ (fun u => stopLoss u t) hz,
    even_cycle_spectral_sum_pairs m hm (fun u => stopLoss u t)]
  have hh : 2*m/2 = m := by omega
  rw [hh]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let K := m/2
  let F (j : ℕ) := stopLoss (pathSquared (2*m) j) t
  let C (j : ℕ) := stopLoss (evenCycleSquared m j) t
  change ∑ j ∈ Finset.range m, F j ≤
    (∑ j ∈ Finset.range K, (C j + C (j+1))) + if m%2 = 1 then C K else 0
  have hpair : (∑ j ∈ Finset.range K, (F (2*j)+F (2*j+1))) ≤
      ∑ j ∈ Finset.range K, (C j+C (j+1)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j < m/2 := Finset.mem_range.mp hj
    apply stopLoss_pair_le_of_weak_majorization (pathSquared_mono_even m (2*j) (by omega))
      (pathSquared_le_cycleSquared m j (2*j) hm (by omega) (by
        have hle : j ≤ m := by omega
        nlinarith only [hle])) _ t
    have hs := even_cycle_cos_sq_pair m (j+1) hm (by omega) (by omega)
    unfold pathSquared evenCycleSquared
    push_cast at hs ⊢
    have h₁ : (2*((j : ℝ)+1)-1) = 2*(j : ℝ)+1 := by ring
    have h₂ : 2*((j : ℝ)+1) = 2*(j : ℝ)+1+1 := by ring
    have h₃ : ((j : ℝ)+1)-1 = j := by ring
    rw [h₁,h₂,h₃] at hs
    nlinarith only [hs]
  by_cases ho : m%2 = 1
  · have hmk : m = 2*K+1 := by dsimp [K]; omega
    have htail : F (2*K) ≤ C K := by
      apply stopLoss_mono_value
      apply pathSquared_le_cycleSquared m K (2*K) hm (by omega)
      have hkle : K ≤ 2*K+1 := by omega
      nlinarith only [hmk, hkle]
    rw [ite_eq_left ho, show Finset.range m = Finset.range (2*K+1) by rw [← hmk],
      Finset.sum_range_succ, sum_range_double F K]
    exact add_le_add hpair htail
  · have hmk : m = 2*K := by dsimp [K]; omega
    rw [ite_eq_right ho, add_zero, show Finset.range m = Finset.range (2*K) by rw [← hmk],
      sum_range_double F K]
    exact hpair

end PathEnergy
