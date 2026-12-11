module

public import PathEnergy.PathDeterminant
public import PathEnergy.PathSpectralBound
import Mathlib.Tactic

/-! Squared spectral coordinates for the path and its endpoint increment. -/

@[expose] public noncomputable section

open SimpleGraph
open scoped BigOperators

namespace PathEnergy

/-- Squared adjacency eigenvalue at the angle with numerator `k+1`. -/
def pathSquared (n k : ℕ) : ℝ := (2 * Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)))^2

theorem pathSquared_nonneg (n k : ℕ) : 0 ≤ pathSquared n k := sq_nonneg _

theorem pathSquared_le_four (n k : ℕ) : pathSquared n k ≤ 4 := by
  unfold pathSquared
  have h := Real.abs_cos_le_one (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  nlinarith only [hs]

private theorem pathSquared_reflect (n k : ℕ) (hk : k < n) :
    pathSquared n (n - 1 - k) = pathSquared n k := by
  unfold pathSquared
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hNat : n - 1 - k + (k + 1) = n := by omega
  have hCast : (((n - 1 - k : ℕ) : ℝ) + ((k : ℝ) + 1)) = n := by exact_mod_cast hNat
  have hAngle : (((n - 1 - k : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
      Real.pi - ((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) := by
    rw [show ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 by linarith only [hCast]]
    field_simp [hd.ne']
    ring
  rw [hAngle, Real.cos_pi_sub]
  ring

/-- Full squared spectrum evaluated with an arbitrary test function. -/
theorem path_spectral_sum (n : ℕ) (f : ℝ → ℝ) :
    (∑ i, f ((adjacencyEigenvalues (pathGraph n) i)^2)) =
      ∑ k ∈ Finset.range n, f (pathSquared n k) := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  calc
    _ = ∑ k : Fin n, f ((adjacencyEigenvalues (pathGraph n) (e.symm k))^2) :=
      (e.symm.sum_comp _).symm
    _ = ∑ k : Fin n, f (pathSquared n k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [show e.symm k = Fin.cast (Fintype.card_fin n).symm k from rfl,
        adjacencyEigenvalues_pathGraph, pathSquared]
    _ = _ := Fin.sum_univ_eq_sum_range (fun k => f (pathSquared n k)) n

/-- The middle eigenvalue of an odd path is zero. -/
theorem pathSquared_middle (m : ℕ) : pathSquared (2*m+1) m = 0 := by
  unfold pathSquared
  have hAngle : ((m : ℝ) + 1) * Real.pi / (((2*m+1 : ℕ) : ℝ) + 1) = Real.pi / 2 := by
    push_cast
    have h : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    field_simp
    ring
  rw [hAngle, Real.cos_pi_div_two, mul_zero, zero_pow (by decide : 2 ≠ 0)]

/-- The positive half of the spectrum suffices for functions vanishing at zero. -/
theorem path_spectral_sum_half (n : ℕ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ i, f ((adjacencyEigenvalues (pathGraph n) i)^2)) =
      2 * ∑ k ∈ Finset.range (n/2), f (pathSquared n k) := by
  rw [path_spectral_sum]
  let m := n/2
  let F := fun k => f (pathSquared n k)
  change ∑ k ∈ Finset.range n, F k = 2 * ∑ k ∈ Finset.range m, F k
  have htail : (∑ k ∈ Finset.range m, F (n-m+k)) = ∑ k ∈ Finset.range m, F k := by
    rw [← Finset.sum_range_reflect F m]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have he : n-m+k = n-1-(m-1-k) := by dsimp [m]; omega
    rw [he]
    exact congrArg f (pathSquared_reflect n _ (by dsimp [m]; omega))
  have hn : n-m+m = n := by dsimp [m]; omega
  have hs := Finset.sum_range_add F (n-m) m
  rw [hn, htail] at hs
  rcases (show n = 2*m ∨ n = 2*m+1 by dsimp [m]; omega) with h | h
  · have hlen : n-m = m := by omega
    rw [hlen] at hs
    linarith only [hs]
  · have hlen : n-m = m+1 := by omega
    have hmid : F m = 0 := by
      have hz : pathSquared n m = 0 := h ▸ pathSquared_middle m
      rw [show F m = f (pathSquared n m) from rfl, hz, hf]
    rw [hlen, Finset.sum_range_succ, hmid, add_zero] at hs
    linarith only [hs]

/-- The paper's half-spectrum coordinates, with the project-wide factor of two. -/
theorem adjStopLoss_pathGraph_formula (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    adjStopLoss (pathGraph n) t =
      2 * ∑ k ∈ Finset.range (n/2), stopLoss (pathSquared n k) t := by
  unfold adjStopLoss
  exact path_spectral_sum_half n (fun u => stopLoss u t) (by
    simp [stopLoss, ht])

/-- The sum of squared eigenvalues in the half-spectrum is the number of path edges. -/
theorem pathSquared_half_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n/2), pathSquared n k) = ((n-1 : ℕ) : ℝ) := by
  have he := path_spectral_sum_half n id rfl
  have h := energy_eq_squared_powerSum (pathGraph n) 2
  norm_num only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at h
  change (∑ i, (adjacencyEigenvalues (pathGraph n) i)^2) = _ at he
  change _ = 2 * ∑ k ∈ Finset.range (n/2), pathSquared n k at he
  rw [← h, energy_two_eq_edges] at he
  rcases n with _ | n
  · norm_num
  · have htree : (pathGraph (n+1)).IsTree := isTree_pathGraph.mpr (Nat.succ_ne_zero n)
    have hcard := htree.ncard_edgeSet_add_one
    rw [← Nat.card_coe_set_eq, Nat.card_fin] at hcard
    have hcard' : Nat.card (pathGraph (n+1)).edgeSet = n := by omega
    rw [hcard'] at he
    simpa only [Nat.add_sub_cancel] using (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) he).symm

private theorem pathSquared_angle_mono {n m i j : ℕ}
    (hm : j < m/2) (hang : ((i : ℝ)+1)/((n : ℝ)+1) ≤ ((j : ℝ)+1)/((m : ℝ)+1)) :
    pathSquared m j ≤ pathSquared n i := by
  have hhalfNat : 2*(j+1) ≤ m := by omega
  have hhalf : (2:ℝ)*((j:ℝ)+1) ≤ (m:ℝ) := by exact_mod_cast hhalfNat
  have hden : 0 < (m:ℝ)+1 := by positivity
  have hy : ((j:ℝ)+1)*Real.pi/((m:ℝ)+1) ≤ Real.pi/2 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg Real.pi_pos.le (show 0 ≤ (m:ℝ)+1-2*((j:ℝ)+1) by linarith only [hhalf])]
  have hc := mul_le_mul_of_nonneg_right hang Real.pi_pos.le
  simp only [div_mul_eq_mul_div] at hc
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hc
  have hz : 0 ≤ Real.cos (((j:ℝ)+1)*Real.pi/((m:ℝ)+1)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, (show 0 ≤ ((j:ℝ)+1)*Real.pi/((m:ℝ)+1) by positivity)], hy⟩
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hz)
    (mul_le_mul_of_nonneg_left hcos (by norm_num)) 2

/-- Endpoint-extension bound of Lemma 5.5. The required interlacing follows here
from the explicit path angles, rather than a general matrix interlacing theorem. -/
theorem adjStopLoss_path_endpoint (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    adjStopLoss (pathGraph (n+1)) t - adjStopLoss (pathGraph n) t ≤
      2 * stopLossInterval 3 4 t := by
  classical
  let N := (n+1)/2
  let M := n/2
  let a (k : ℕ) := if k < M then pathSquared n k else 0
  let b (k : ℕ) := pathSquared (n+1) k
  have hMN : M ≤ N := by dsimp [M,N]; omega
  have hpad (F : ℝ → ℝ) (hF : F 0 = 0) :
      ∑ k ∈ Finset.range N, F (a k) = ∑ k ∈ Finset.range M, F (pathSquared n k) := by
    calc
      _ = ∑ k ∈ Finset.range N, if k ∈ Finset.range M then F (pathSquared n k) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k < M <;> simp [a, hk, hF]
      _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext k
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun hk => ⟨Finset.range_mono hMN hk, hk⟩⟩
  have hab (i : ℕ) (hi : i < N) : a i ≤ b i := by
    by_cases h : i < M
    · rw [show a i = pathSquared n i by simp [a,h]]
      apply pathSquared_angle_mono h
      push_cast
      gcongr
      linarith
    · rw [show a i = 0 by simp [a,h]]
      exact pathSquared_nonneg _ _
  have hgap (i : ℕ) (hi : i+1 < N) : b (i+1) ≤ a i := by
    have h : i < M := by dsimp [M,N] at *; omega
    rw [show a i = pathSquared n i by simp [a,h]]
    apply pathSquared_angle_mono hi
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hn' : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show i ≤ n by dsimp [M] at h; omega)
    nlinarith only [hn']
  have hlen : (∑ k ∈ Finset.range N, (b k - a k)) = 1 := by
    have hh := hpad id rfl
    simp only [id_eq] at hh
    rw [Finset.sum_sub_distrib, hh]
    change (∑ k ∈ Finset.range ((n+1)/2), pathSquared (n+1) k) -
      (∑ k ∈ Finset.range (n/2), pathSquared n k) = 1
    rw [pathSquared_half_sum, pathSquared_half_sum, Nat.add_sub_cancel,
      Nat.cast_sub hn, Nat.cast_one]
    ring
  have hp := stopLossInterval_pack N a b 4 t hab (fun i _ => pathSquared_le_four _ _) hgap
  rw [hlen] at hp
  norm_num only at hp
  unfold stopLossInterval at hp
  rw [Finset.sum_sub_distrib, hpad (fun x => stopLoss x t) (by simp [stopLoss, ht])] at hp
  rw [adjStopLoss_pathGraph_formula _ ht, adjStopLoss_pathGraph_formula _ ht]
  change _ ≤ 2 * (stopLoss 4 t - stopLoss 3 t)
  change (∑ i ∈ Finset.range ((n+1)/2), stopLoss (pathSquared (n+1) i) t) -
      (∑ i ∈ Finset.range (n/2), stopLoss (pathSquared n i) t) ≤ _ at hp
  linarith only [hp]

end PathEnergy
