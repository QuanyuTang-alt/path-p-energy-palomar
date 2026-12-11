module

public import PathEnergy.Stieltjes
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! The confluent divided differences needed for the Stieltjes cone sign.
Zero nodes allow the same three-node formula for products of one or two factors. -/

public noncomputable section

open Set

namespace PathEnergy

/-- A secant slope with its prescribed value on the diagonal. -/
@[expose] def jetSlope (f f₁ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a = b then f₁ a else (f b - f a)/(b-a)

/-- A second divided difference on ordered nodes, including the confluent
case with three identical nodes. Here `f₂` is the second derivative. -/
@[expose] def jetDivDiff₂ (f f₁ f₂ : ℝ → ℝ) (a b c : ℝ) : ℝ :=
  if a = c then f₂ a/2 else (jetSlope f f₁ b c - jetSlope f f₁ a b)/(c-a)

/-- Convexity controls the sign of the second divided difference, also at
repeated nodes. -/
theorem jetDivDiff₂_nonneg {f f₁ f₂ : ℝ → ℝ} {S : Set ℝ}
    (hf : ConvexOn ℝ S f) (h₁ : ∀ x ∈ S, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ S, 0 ≤ f₂ x) {a b c : ℝ}
    (ha : a ∈ S) (hc : c ∈ S) (hab : a ≤ b) (hbc : b ≤ c) :
    0 ≤ jetDivDiff₂ f f₁ f₂ a b c := by
  unfold jetDivDiff₂
  rcases (hab.trans hbc).eq_or_lt with rfl | hac
  · rw [ite_eq_left rfl]
    exact div_nonneg (h₂ a ha) (by norm_num)
  rw [ite_eq_right hac.ne]
  apply div_nonneg _ (sub_nonneg.mpr hac.le)
  apply sub_nonneg.mpr
  rcases hab.eq_or_lt with rfl | hab'
  · rw [jetSlope, jetSlope, ite_eq_right hac.ne, ite_eq_left rfl]
    simpa only [slope_def_field] using hf.le_slope_of_hasDerivAt ha hc hac (h₁ a ha)
  rcases hbc.eq_or_lt with rfl | hbc'
  · rw [jetSlope, jetSlope, ite_eq_left rfl, ite_eq_right hab'.ne]
    simpa only [slope_def_field] using hf.slope_le_of_hasDerivAt ha hc hab' (h₁ b hc)
  · rw [jetSlope, jetSlope, ite_eq_right hbc'.ne, ite_eq_right hab'.ne]
    exact hf.slope_mono_adjacent ha hc hab' hbc'

/-- The rational generator identity used in the three-factor Stieltjes cone.
The nodes may repeat or be zero. -/
theorem jetDivDiff₂_resolvent (x a b c : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    jetDivDiff₂ (fun u => u/(1+x*u)) (fun u => 1/(1+x*u)^2)
      (fun u => -2*x/(1+x*u)^3) a b c =
        -x / ((1+x*a)*(1+x*b)*(1+x*c)) := by
  have ha' : 0 < 1+x*a := by positivity
  have hb' : 0 < 1+x*b := by have := ha.trans hab; positivity
  have hc' : 0 < 1+x*c := by have := ha.trans (hab.trans hbc); positivity
  have hs (p q : ℝ) (hp : 1+x*p ≠ 0) (hq : 1+x*q ≠ 0) :
      jetSlope (fun u => u/(1+x*u)) (fun u => 1/(1+x*u)^2) p q =
        1/((1+x*p)*(1+x*q)) := by
    rcases eq_or_ne p q with rfl | h
    · rw [jetSlope,ite_eq_left rfl,pow_two]
    · rw [jetSlope,ite_eq_right h]
      change ((q/(1+x*q)-p/(1+x*p))/(q-p)) = _
      rw [div_eq_iff (sub_ne_zero.mpr h.symm), div_mul_eq_mul_div, one_mul]
      rw [div_sub_div _ _ hq hp, mul_comm (1+x*q) (1+x*p)]
      congr 1
      ring
  unfold jetDivDiff₂
  rcases (hab.trans hbc).eq_or_lt with he | hac
  · have he' : b = a := le_antisymm (he ▸ hbc) hab
    subst b c
    rw [ite_eq_left rfl]
    field_simp [ha'.ne']
  · rw [ite_eq_right hac.ne,hs _ _ hb'.ne' hc'.ne',hs _ _ ha'.ne' hb'.ne']
    field_simp [ha'.ne',hb'.ne',hc'.ne',sub_ne_zero.mpr hac.ne]
    ring

end PathEnergy
