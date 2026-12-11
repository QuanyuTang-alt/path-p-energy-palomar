module

public import PathEnergy.ScalarCertificates
public import PathEnergy.StopLossIntegral
import Mathlib.Tactic

/-! Scalar lower-envelope estimates for the terminal sparse-sun argument. -/

@[expose] public noncomputable section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace PathEnergy
open ScalarCertificate

/-- The stable local fifth moment. -/
def sunFifthPoly (θ : ℝ) : ℝ := 64*θ^5 + 240*θ^4 + 440*θ^3 + 507*θ^2 + 387*θ + 174

/-- Scalar minorant in the proof of Lemma 6.5. -/
theorem sun_positive_part_ge_fifth {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (hy₅ : y ≤ 5) :
    (y^5-t^4*y)/kPoly t ≤ max (y-t) 0 := by
  have hk : 0 < kPoly t := by unfold kPoly; positivity
  apply (div_le_iff₀ hk).2
  by_cases h : y ≤ t
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    have hp := pow_le_pow_left₀ hy h 4
    nlinarith only [mul_nonneg hy (sub_nonneg.mpr hp)]
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    have hprod : y*(y+t)*(y^2+t^2) ≤ kPoly t := by
      have hs := pow_le_pow_left₀ hy hy₅ 2
      calc
        _ ≤ 5*(5+t)*(5^2+t^2) := by gcongr
        _ = _ := by unfold kPoly; ring
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hprod)]

/-- The expansion in Appendix C.3. -/
theorem sun_fifth_reflect (t z : ℝ) :
    sunFifthPoly (1-z)-t^4*(3+4*(1-z)) =
      aPoly t-bPoly t*z+3907*z^2-2040*z^3+560*z^4-64*z^5 := by
  unfold sunFifthPoly aPoly bPoly
  ring

private theorem envelope_data {t : ℝ} (ht : 3 ≤ t) (ht' : t ≤ 4) :
    0 < aPoly t ∧ 0 < bPoly t ∧ aPoly t / bPoly t ≤ 1245/3677 := by
  have ht₀ : 0 ≤ t := by linarith
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) ht 4
  have h₄ := pow_le_pow_left₀ ht₀ ht' 4
  norm_num at h₃ h₄
  have ha : 0 < aPoly t := by unfold aPoly; linarith only [h₄]
  have hb : 0 < bPoly t := by unfold bPoly; linarith only [h₄]
  refine ⟨ha,hb,(div_le_iff₀ hb).2 ?_⟩
  unfold aPoly bPoly
  linarith only [h₃]

/-- On the initial part of the reflected interpolation interval, the fifth-moment
polynomial lies above the quadratic envelope used in Lemma 6.5. -/
theorem sun_fifth_quadratic_minorant {t z : ℝ} (ht : 3 ≤ t) (ht' : t ≤ 4)
    (hz : 0 ≤ z) (hz' : z ≤ aPoly t / bPoly t) :
    aPoly t-bPoly t*z+3000*z^2 ≤ sunFifthPoly (1-z)-t^4*(3+4*(1-z)) := by
  obtain ⟨_,_,h⟩ := envelope_data ht ht'
  have hcap : z ≤ (1245/3677 : ℝ) := hz'.trans h
  have hcube := pow_le_pow_left₀ hz hcap 3
  have hc : 3000 ≤ 3907-2040*z-64*z^3 := by
    norm_num at hcube ⊢
    linarith only [hcap,hcube]
  rw [sun_fifth_reflect]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg z), pow_nonneg hz 4]

/-- The scalar integral bound in Lemma 6.5, with the positivity window verified
by exact rational inequalities rather than an external certificate. -/
theorem sun_fifth_integral_lower {t : ℝ} (ht : 3 ≤ t) (ht' : t ≤ 4) :
    (aPoly t)^2/(2*bPoly t)+1000*(aPoly t/bPoly t)^3 ≤
      ∫ θ in (0:ℝ)..1, max (sunFifthPoly θ-t^4*(3+4*θ)) 0 := by
  obtain ⟨ha,hb,hcap⟩ := envelope_data ht ht'
  let A := aPoly t
  let B := bPoly t
  let r := A/B
  have hr : 0 ≤ r := (div_pos ha hb).le
  have hr' : r ≤ 1 := hcap.trans (by norm_num)
  let g (θ : ℝ) := max (sunFifthPoly θ-t^4*(3+4*θ)) 0
  let f (z : ℝ) := A-B*z+3000*z^2
  have hg : Continuous g := by unfold g sunFifthPoly; fun_prop
  have hgc : Continuous (fun z : ℝ => g (1-z)) := hg.comp (continuous_const.sub continuous_id)
  have hf : Continuous f := by unfold f; fun_prop
  have he : (∫ z in (0:ℝ)..1, g (1-z)) = ∫ z in (0:ℝ)..1, g z := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have hm := intervalIntegral.integral_mono_on (μ := volume) hr (hf.intervalIntegrable 0 r)
      (hgc.intervalIntegrable 0 r) (fun z hz =>
    (sun_fifth_quadratic_minorant ht ht' hz.1 hz.2).trans (le_max_left _ _))
  have htail := intervalIntegral.integral_nonneg_of_forall (μ := volume) hr'
    (f := fun z => g (1-z)) (fun z => le_max_right _ _)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hgc.intervalIntegrable (μ := volume) 0 r) (hgc.intervalIntegrable r 1)
  have hind : (∫ z in (0:ℝ)..r, f z) ≤ ∫ z in (0:ℝ)..1, g z := by
    linarith only [hm, htail, hadd, he]
  refine le_trans (le_of_eq ?_) hind
  have hprim (z : ℝ) : HasDerivAt (fun x : ℝ => A*x - (B/2)*x^2 + 1000*x^3) (f z) z := by
    have hd := (((hasDerivAt_id z).const_mul A).sub
      (((hasDerivAt_id z).pow 2).const_mul (B/2))).add (((hasDerivAt_id z).pow 3).const_mul 1000)
    convert hd using 1
    · rfl
    · dsimp [f]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hprim z) (hf.intervalIntegrable 0 r)]
  change A^2/(2*B)+1000*r^3 = _
  dsimp [r]
  field_simp [show B ≠ 0 from hb.ne']
  ring

/-- The lower envelope from Lemma 6.5, using the stable local fifth moment. -/
def sunFifthEnvelope (t : ℝ) : ℝ :=
  (aPoly t ^ 2 / (2*bPoly t) + 1000*(aPoly t/bPoly t)^3) / kPoly t

private theorem sunFifthEnvelope_eq {t : ℝ} (ht : 3 ≤ t) (ht' : t ≤ 4) :
    sunFifthEnvelope t = lhat t / (bPoly t ^ 3 * kPoly t) := by
  obtain ⟨_,hb,_⟩ := envelope_data ht ht'
  have ht₀ : 0 ≤ t := by linarith
  have hk : 0 < kPoly t := by unfold kPoly; positivity
  unfold sunFifthEnvelope lhat
  field_simp [hb.ne', hk.ne']

/-- The first high-threshold path envelope is dominated by the sun envelope.
The Bernstein certificate is consumed here as an exact real inequality. -/
theorem sunFifthEnvelope_ge_path_first {t : ℝ} (ht : 3 ≤ t) (ht' : t ≤ 72/19) :
    c19 * (18^18/19^19) / t^18 ≤ sunFifthEnvelope t := by
  have ht₄ : t ≤ 4 := ht'.trans (by norm_num)
  obtain ⟨_,hb,_⟩ := envelope_data ht ht₄
  have ht₀ : 0 < t := by linarith
  have hk : 0 < kPoly t := by unfold kPoly; positivity
  have hD : 0 < bPoly t ^ 3 * kPoly t := mul_pos (pow_pos hb _) hk
  have hF : 0 ≤ f1 t := (by norm_num : (0:ℝ) ≤ 100000000000000000000).trans (F1_bound t ht ht')
  rw [sunFifthEnvelope_eq ht ht₄]
  apply (div_le_div_iff₀ (pow_pos ht₀ _) hD).2
  unfold f1 at hF
  linarith only [hF, show c19 * (18^18/19^19) * (bPoly t ^ 3 * kPoly t) =
    c19 * (18^18/19^19) * bPoly t ^ 3 * kPoly t by ring,
    mul_comm (lhat t) (t^18)]

/-- The terminal high-threshold path envelope is dominated by the sun envelope. -/
theorem sunFifthEnvelope_ge_path_last {t : ℝ} (ht : 72/19 ≤ t) (ht' : t ≤ 4) :
    c19 * (4-t) / 4^19 ≤ sunFifthEnvelope t := by
  have ht₃ : 3 ≤ t := (by norm_num : (3:ℝ) ≤ 72/19).trans ht
  obtain ⟨_,hb,_⟩ := envelope_data ht₃ ht'
  have ht₀ : 0 < t := by linarith
  have hk : 0 < kPoly t := by unfold kPoly; positivity
  have hD : 0 < bPoly t ^ 3 * kPoly t := mul_pos (pow_pos hb _) hk
  have hF : 0 ≤ f2 t := by
    by_cases ha : t ≤ 74/19
    · exact (by norm_num : (0:ℝ) ≤ 100000000000).trans (F2a_bound t ht ha)
    by_cases hb' : t ≤ 75/19
    · exact (by norm_num : (0:ℝ) ≤ 10000000000).trans (F2b_bound t (le_of_not_ge ha) hb')
    by_cases hc : t ≤ 151/38
    · exact (by norm_num : (0:ℝ) ≤ 1000000000).trans (F2c_bound t (le_of_not_ge hb') hc)
    exact (by norm_num : (0:ℝ) ≤ 100000000).trans (F2d_bound t (le_of_not_ge hc) ht')
  rw [sunFifthEnvelope_eq ht₃ ht']
  apply (le_div_iff₀ hD).2
  unfold f2 at hF
  rw [← mul_assoc]
  exact sub_nonneg.mp hF

/-- The low-threshold comparison of the three path upper envelopes with the
Jensen lower envelope, in Lemma 6.7. -/
theorem sun_average_envelope_ge_path (t : ℝ) :
    ((0 ≤ t ∧ t ≤ 3/2) → (3/2 : ℝ) < 5-2*t) ∧
    ((3/2 ≤ t ∧ t ≤ 2) → 5/(6*t) < (7/2-t)^2/2) ∧
    ((2 ≤ t ∧ t ≤ 3) → 1701/(640*t^3) < (7/2-t)^2/2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ht, ht'⟩
    have h := G0_bound t ht ht'
    unfold g0 at h
    linarith only [h]
  · rintro ⟨ht, ht'⟩
    have ht₀ : 0 < t := by linarith
    have h := G1_bound t ht ht'
    unfold g1 at h
    apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 6) ht₀)).2
    nlinarith only [h]
  · rintro ⟨ht, ht'⟩
    have ht₀ : 0 < t := by linarith
    have h := G2_bound t ht ht'
    unfold g2 at h
    apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 640) (pow_pos ht₀ _))).2
    nlinarith only [h]

end PathEnergy
