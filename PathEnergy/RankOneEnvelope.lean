module

public import PathEnergy.StopLossRankOne
public import PathEnergy.SunEnvelope
import Mathlib.Tactic

/-! Integrating a continuous lower envelope of a rank-one spectral gain.
This argument does not require differentiability of ordered eigenvalues. -/

public noncomputable section
open Matrix MeasureTheory Set intervalIntegral
open scoped BigOperators Interval

namespace PathEnergy

private theorem integral_le_endpoint_of_steps (F g : ℝ → ℝ) (hg : Continuous g)
    (hs : ∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ 1 → (s-r)*g r ≤ F s - F r) :
    (∫ r in (0:ℝ)..1, g r) ≤ F 1 - F 0 := by
  by_contra! h
  let ε := ((∫ r in (0:ℝ)..1, g r) - (F 1-F 0))/2
  have hε : 0 < ε := by dsimp [ε]; linarith only [h]
  obtain ⟨δ,hδ,hcon⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hg.continuousOn : ContinuousOn g (Icc 0 1))) ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hN₀ : (0:ℝ) < N := (by positivity : (0:ℝ) ≤ 1/δ).trans_lt hN
  let a (i : ℕ) : ℝ := i/(N:ℝ)
  have hgap : 1/(N:ℝ) < δ := (div_lt_iff₀ hN₀).2 (by
    have ht := (div_lt_iff₀ hδ).1 hN
    linarith only [ht, mul_comm (N:ℝ) δ])
  have ha₀ (i : ℕ) : 0 ≤ a i := by unfold a; positivity
  have ha₁ (i : ℕ) (hi : i ≤ N) : a i ≤ 1 := by
    apply (div_le_iff₀ hN₀).2
    simpa using (show (i:ℝ) ≤ N by exact_mod_cast hi)
  have ha (i : ℕ) : a i ≤ a (i+1) := by
    unfold a
    gcongr
    omega
  have hdiff (i : ℕ) : a (i+1)-a i = 1/(N:ℝ) := by
    unfold a
    rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
  have hseg (i : ℕ) (hi : i < N) : (∫ r in a i..a (i+1), g r) ≤
      F (a (i+1)) - F (a i) + ε/(N:ℝ) := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (ha i)
      (hg.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (g := fun _ => g (a i) + ε) (fun x hx => by
        have hh := hcon x ⟨(ha₀ i).trans hx.1,hx.2.trans (ha₁ _ hi)⟩ (a i)
          ⟨ha₀ i,ha₁ _ hi.le⟩ (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
            calc
              x-a i ≤ a (i+1)-a i := sub_le_sub_right hx.2 _
              _ = _ := hdiff i
              _ < _ := hgap)
        rw [Real.dist_eq] at hh
        linarith only [(abs_lt.mp hh).2])
    rw [intervalIntegral.integral_const, smul_eq_mul, hdiff] at hm
    have hh := hs _ _ (ha₀ i) (ha i) (ha₁ _ hi)
    rw [hdiff] at hh
    linarith only [hm,hh,show (1/(N:ℝ))*(g (a i)+ε) =
      (1/(N:ℝ))*g (a i)+ε/(N:ℝ) by ring]
  have htel (k : ℕ) : (∑ i ∈ Finset.range k, (F (a (i+1))-F (a i) + ε/(N:ℝ))) =
      F (a k)-F (a 0) + (k:ℝ)*(ε/(N:ℝ)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  have hsum := Finset.sum_le_sum (s := Finset.range N) fun i hi => hseg i (Finset.mem_range.mp hi)
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hg.intervalIntegrable (μ := volume) _ _), htel] at hsum
  have h₀ : a 0 = 0 := by simp [a]
  have h₁ : a N = 1 := div_self hN₀.ne'
  have hcancel : (N:ℝ) * (ε/(N:ℝ)) = ε := by field_simp [hN₀.ne']
  rw [h₀,h₁,hcancel] at hsum
  dsimp [ε] at hsum
  linarith only [hsum,h]

/-- A continuous lower bound for the spectral quadratic form of the positive
part integrates to a lower bound for the stop-loss increment. -/
theorem stopLoss_rankOne_integral_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (t : ℝ)
    (hM : ∀ r : ℝ, (A + r • vecMulVec b b).IsHermitian)
    (g : ℝ → ℝ) (hg : Continuous g)
    (hle : ∀ r ∈ Icc (0:ℝ) 1, g r ≤ ∑ i, max ((hM r).eigenvalues i-t) 0 *
      ((star ((hM r).eigenvectorUnitary : Matrix ι ι ℝ)) *ᵥ b) i ^ 2) :
    2 * (∫ r in (0:ℝ)..1, g r) ≤
      (∑ i, stopLoss ((hM 1).eigenvalues i) t) - ∑ i, stopLoss ((hM 0).eigenvalues i) t := by
  let M (r : ℝ) := A + r • vecMulVec b b
  let F (r : ℝ) := ∑ i, stopLoss ((hM r).eigenvalues i) t
  rw [← intervalIntegral.integral_const_mul]
  apply integral_le_endpoint_of_steps F (fun r => 2*g r) (continuous_const.mul hg)
  intro r s hr hrs hs
  have hEq : M r + (s-r) • vecMulVec b b = M s := by
    dsimp [M]
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have hh : (M r + (s-r) • vecMulVec b b).IsHermitian := hEq ▸ hM s
  have hE : hh.eigenvalues = (hM s).eigenvalues :=
    (hh.eigenvalues_eq_eigenvalues_iff (hM s)).mpr (congrArg Matrix.charpoly hEq)
  have hStep := stopLoss_spectral_rankOne_step (M r) (hM r) b (s-r) t hh
  rw [hE] at hStep
  have h := mul_le_mul_of_nonneg_left (hle r ⟨hr,hrs.trans hs⟩)
    (show 0 ≤ 2*(s-r) by positivity)
  dsimp [F]
  linarith only [hStep,h]

private theorem quadratic_moment_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (b : ι → ℝ) (k : ℕ) :
    b ⬝ᵥ (A^k *ᵥ b) = ∑ i, hA.eigenvalues i ^ k *
      ((star (hA.eigenvectorUnitary : Matrix ι ι ℝ)) *ᵥ b) i ^ 2 := by
  let U := hA.eigenvectorUnitary
  let M : Matrix ι ι ℝ := U
  let D := diagonal hA.eigenvalues
  let c := star M *ᵥ b
  have hT : star M = Mᵀ := by ext i j; exact star_trivial _
  have hD : A = Unitary.conjStarAlgAut ℝ _ U D := by
    simpa only [D, U, RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem
  have hpow : A^k = M * diagonal (fun i => hA.eigenvalues i ^ k) * Mᵀ := by
    conv_lhs => rw [hD, ← map_pow, Unitary.conjStarAlgAut_apply]
    rw [← hT]
    simp only [D, diagonal_pow]
    rfl
  have he : b ᵥ* M = c := by
    unfold c
    rw [hT, Matrix.mulVec_transpose]
  conv_lhs => rw [hpow, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← hT,
    Matrix.dotProduct_mulVec, he]
  change c ⬝ᵥ (diagonal (fun i => hA.eigenvalues i ^ k) *ᵥ c) = _
  unfold dotProduct
  exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

/-- Matrix form of the high-threshold lower bound of Lemma 6.5, with its
three moment/support inputs explicit. The results of the scalar integration
and the finite-step spectral argument are composed here. -/
theorem stopLoss_sun_fifth_envelope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) {t : ℝ} (ht : 3 ≤ t) (ht' : t ≤ 4)
    (hM : ∀ r : ℝ, (A + r • vecMulVec b b).IsHermitian)
    (hSpec : ∀ r ∈ Icc (0:ℝ) 1, ∀ i, (hM r).eigenvalues i ∈ Icc (0:ℝ) 5)
    (hm₁ : ∀ r ∈ Icc (0:ℝ) 1, b ⬝ᵥ ((A + r • vecMulVec b b) *ᵥ b) = 3+4*r)
    (hm₅ : ∀ r ∈ Icc (0:ℝ) 1, sunFifthPoly r ≤ b ⬝ᵥ ((A + r • vecMulVec b b)^5 *ᵥ b)) :
    2 * sunFifthEnvelope t ≤
      (∑ i, stopLoss ((hM 1).eigenvalues i) t) - ∑ i, stopLoss ((hM 0).eigenvalues i) t := by
  let K := ScalarCertificate.kPoly t
  let g (r : ℝ) := max (sunFifthPoly r - t^4*(3+4*r)) 0 / K
  have ht₀ : 0 ≤ t := by linarith
  have hK : 0 < K := by unfold K ScalarCertificate.kPoly; positivity
  have hgc : Continuous g := by unfold g sunFifthPoly; fun_prop
  apply le_trans _ (stopLoss_rankOne_integral_lower A b t hM g hgc ?_)
  · have h := sun_fifth_integral_lower ht ht'
    have hi : (∫ r in (0:ℝ)..1, g r) = (∫ r in (0:ℝ)..1,
        max (sunFifthPoly r - t^4*(3+4*r)) 0) / K := by
      unfold g
      simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    rw [hi]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hK.le) (by norm_num)
  · intro r hr
    let ev := (hM r).eigenvalues
    let c := (star ((hM r).eigenvectorUnitary : Matrix ι ι ℝ)) *ᵥ b
    let S := ∑ i, max (ev i-t) 0 * c i ^ 2
    change g r ≤ S
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (sq_nonneg _)
    have h1 := quadratic_moment_spectral _ (hM r) b 1
    have h5 := quadratic_moment_spectral _ (hM r) b 5
    simp only [pow_one] at h1
    change _ = ∑ i, ev i * c i ^ 2 at h1
    change _ = ∑ i, ev i ^ 5 * c i ^ 2 at h5
    have hp : sunFifthPoly r - t^4*(3+4*r) ≤ ∑ i, (ev i ^ 5 - t^4*ev i) * c i ^ 2 := by
      calc
        _ ≤ (∑ i, ev i ^ 5 * c i ^ 2) - t^4 * (∑ i, ev i * c i ^ 2) := by
          rw [← h1, ← h5, hm₁ r hr]
          exact sub_le_sub_right (hm₅ r hr) _
        _ = _ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
    have hs : (∑ i, (ev i ^ 5 - t^4*ev i) * c i ^ 2) ≤ S * K := by
      unfold S
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have hi := hSpec r hr i
      have h := (div_le_iff₀ hK).1 (sun_positive_part_ge_fifth ht₀ hi.1 hi.2)
      change ev i ^ 5 - t^4*ev i ≤ max (ev i-t) 0 * K at h
      nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (c i))]
    apply (div_le_iff₀ hK).2
    exact max_le (hp.trans hs) (mul_nonneg hS hK.le)

end PathEnergy
