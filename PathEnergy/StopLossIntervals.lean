module

public import PathEnergy.StopLossRankOne
import Mathlib.Tactic

/-! The elementary interval domination in Lemma 5.7 and Appendix B.
The interval cost here is twice the integral in the paper. -/

@[expose] public noncomputable section

namespace PathEnergy

/-- Twice the integral of the positive part of `u-t` from `a` to `b`. -/
def stopLossInterval (a b t : ℝ) : ℝ := stopLoss b t - stopLoss a t

lemma stopLoss_mono_left (t : ℝ) : Monotone (fun a => stopLoss a t) := by
  intro a b hab
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right hab _) le_rfl) 2

lemma stopLossInterval_nonneg {a b t : ℝ} (hab : a ≤ b) : 0 ≤ stopLossInterval a b t :=
  sub_nonneg.mpr (stopLoss_mono_left t hab)

/-- At fixed nonnegative interval length, translating to the right increases the cost. -/
lemma stopLossInterval_translate {a b l t : ℝ} (hab : a ≤ b) (hl : 0 ≤ l) :
    stopLossInterval a (a+l) t ≤ stopLossInterval b (b+l) t := by
  unfold stopLossInterval stopLoss
  by_cases ha : a ≤ t
  · rw [max_eq_right (sub_nonpos.mpr ha)]
    by_cases hb : b ≤ t
    · rw [max_eq_right (sub_nonpos.mpr hb)]
      linarith [pow_le_pow_left₀ (le_max_right (a+l-t) 0)
        (max_le_max (show a+l-t ≤ b+l-t by linarith) le_rfl) 2]
    · rw [max_eq_left (show 0 ≤ b-t by linarith), max_eq_left (show 0 ≤ b+l-t by linarith)]
      have hmax : max (a+l-t) 0 ≤ l := max_le (by linarith) hl
      nlinarith [pow_le_pow_left₀ (le_max_right (a+l-t) 0) hmax 2,
        mul_nonneg hl (show 0 ≤ b-t by linarith)]
  · rw [max_eq_left (show 0 ≤ a-t by linarith), max_eq_left (show 0 ≤ a+l-t by linarith),
      max_eq_left (show 0 ≤ b-t by linarith), max_eq_left (show 0 ≤ b+l-t by linarith)]
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hab)]

/-- The sharper part of Lemma 5.7, normalized to the squared positive part. -/
theorem stopLossInterval_domination_sharp {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    stopLossInterval 2 4 t + ((d : ℝ)-3) * stopLossInterval 3 4 t ≤
      stopLossInterval (3/(d : ℝ)) ((d : ℝ)+3/(d : ℝ)) t := by
  rcases eq_or_lt_of_le hd with h | h
  · subst d
    norm_num [stopLossInterval]
    have hh : stopLoss 1 t ≤ stopLoss 2 t := stopLoss_mono_left t (by norm_num : (1:ℝ) ≤ 2)
    linarith only [hh]
  let D := (d : ℝ)
  let a := 3/D
  let B := D+a
  have hD : 4 ≤ D := by
    unfold D
    exact_mod_cast (show 4 ≤ d by omega)
  have hDp : 0 < D := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have haD : a*D = 3 := div_mul_cancel₀ _ hDp.ne'
  have ha1 : a ≤ 1 := (div_le_iff₀ hDp).mpr (by linarith)
  have hB : 4 ≤ B := by dsimp [B]; linarith
  have hbase : 0 ≤ (D-3)*(D^2-4*D+2)/D := by
    have hq : 0 ≤ D^2-4*D+2 := by nlinarith [mul_nonneg hDp.le (show 0 ≤ D-4 by linarith)]
    exact div_nonneg (mul_nonneg (by linarith) hq) hDp.le
  have hconst : B^2-12-(D-3)*7-(a+1)^2 ≥ 0 := by
    have he : B^2-12-(D-3)*7-(a+1)^2 = (D-3)*(D^2-4*D+2)/D := by
      unfold B a
      field_simp
      ring
    rw [he]
    exact hbase
  let H (y : ℝ) := stopLossInterval a B y - stopLossInterval 2 4 y - (D-3)*stopLossInterval 3 4 y
  have hlow (y : ℝ) (hy : a ≤ y) (hy' : y ≤ 2) : 0 ≤ H y := by
    unfold H stopLossInterval stopLoss
    rw [max_eq_right (by linarith : a-y ≤ 0), max_eq_left (by linarith : 0 ≤ B-y),
      max_eq_left (by linarith : 0 ≤ 4-y), max_eq_left (by linarith : 0 ≤ 2-y),
      max_eq_left (by linarith : 0 ≤ 3-y)]
    dsimp [B] at hconst ⊢
    nlinarith only [hconst, sq_nonneg (y-(a+1))]
  have hmid (y : ℝ) (hy : 2 ≤ y) (hy' : y ≤ 3) : 0 ≤ H y := by
    have hh := hlow 2 (by linarith) le_rfl
    unfold H stopLossInterval stopLoss at hh ⊢
    norm_num at hh
    rw [max_eq_right (by linarith : a-y ≤ 0), max_eq_left (by linarith : 0 ≤ B-y),
      max_eq_left (by linarith : 0 ≤ 4-y), max_eq_right (by linarith : 2-y ≤ 0),
      max_eq_left (by linarith : 0 ≤ 3-y)]
    rw [max_eq_left (by linarith : 0 ≤ B-2), max_eq_right (by linarith : a-2 ≤ 0)] at hh
    dsimp [B] at hh ⊢
    nlinarith [mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ y-2 by linarith)]
  suffices h : 0 ≤ H t by
    unfold H at h
    linarith only [h]

  by_cases h₁ : t ≤ a
  · have hh := hlow a le_rfl (by linarith)
    unfold H stopLossInterval stopLoss at hh ⊢
    rw [sub_self, max_self, max_eq_left (by linarith : 0 ≤ B-a),
      max_eq_left (by linarith : 0 ≤ 4-a), max_eq_left (by linarith : 0 ≤ 3-a),
      max_eq_left (by linarith : 0 ≤ 2-a)] at hh
    rw [max_eq_left (by linarith : 0 ≤ a-t), max_eq_left (by linarith : 0 ≤ B-t),
      max_eq_left (by linarith : 0 ≤ 4-t), max_eq_left (by linarith : 0 ≤ 3-t),
      max_eq_left (by linarith : 0 ≤ 2-t)]
    dsimp [B] at hh ⊢
    linarith only [show (D+a-t)^2-(a-t)^2-((4-t)^2-(2-t)^2)-(D-3)*((4-t)^2-(3-t)^2) =
      (D+a-a)^2-0^2-((4-a)^2-(2-a)^2)-(D-3)*((4-a)^2-(3-a)^2)+2*(a-t) by ring, hh, h₁]
  · by_cases h₂ : t ≤ 2
    · exact hlow t (le_of_not_ge h₁) h₂
    · by_cases h₃ : t ≤ 3
      · exact hmid t (le_of_not_ge h₂) h₃
      · by_cases h₄ : t ≤ 4
        · have hh := hmid 3 (by norm_num) le_rfl
          unfold H stopLossInterval stopLoss at hh ⊢
          norm_num at hh
          rw [max_eq_left (by linarith : 0 ≤ B-3), max_eq_right (by linarith : a-3 ≤ 0)] at hh
          have he : D-2 ≤ (B-3)^2 := by nlinarith
          have hlin : (B-3)*(4-t) ≤ B-t := by
            nlinarith [mul_nonneg (show 0 ≤ B-4 by linarith) (show 0 ≤ t-3 by linarith)]
          have hsq := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ B-3 by linarith)
            (show 0 ≤ 4-t by linarith)) hlin 2
          have hm := mul_le_mul_of_nonneg_right he (sq_nonneg (4-t))
          rw [max_eq_left (by linarith : 0 ≤ B-t), max_eq_right (by linarith : a-t ≤ 0),
            max_eq_left (by linarith : 0 ≤ 4-t), max_eq_right (by linarith : 2-t ≤ 0),
            max_eq_right (by linarith : 3-t ≤ 0)]
          nlinarith only [hsq, hm]
        · have hz (v : ℝ) (hv : v ≤ 4) : stopLoss v t = 0 := by
            simp [stopLoss, max_eq_right (show v-t ≤ 0 by linarith)]
          unfold H
          have haB : a ≤ B := by dsimp [B]; linarith
          have hnon := stopLossInterval_nonneg (t := t) haB
          unfold stopLossInterval at hnon ⊢
          rw [hz 4 le_rfl, hz 2 (by norm_num), hz 3 (by norm_num)]
          linarith

/-- The first part of Lemma 5.7 follows from the sharp bound at `d = r + 2`.
Increasing `d` thereafter increases both the left endpoint and the length. -/
theorem stopLossInterval_domination {d r : ℕ} (hr : 1 ≤ r) (hd : r+2 ≤ d) (t : ℝ) :
    (r : ℝ) * stopLossInterval 3 4 t ≤
      stopLossInterval (((d : ℝ)-(r : ℝ)+1)/(d : ℝ))
        ((d : ℝ)+((d : ℝ)-(r : ℝ)+1)/(d : ℝ)) t := by
  let D := (d : ℝ)
  let R := (r : ℝ)
  let A := (D-R+1)/D
  let a := 3/(R+2)
  have hr' : 1 ≤ R := by unfold R; exact_mod_cast hr
  have hd' : R+2 ≤ D := by
    unfold R D
    exact_mod_cast hd
  have hd₀ : 0 < D := by linarith
  have hr₀ : 0 < R+2 := by linarith
  have ha : a ≤ A := by
    unfold a A
    apply (div_le_div_iff₀ hr₀ hd₀).mpr
    have hh := mul_nonneg (show 0 ≤ R-1 by linarith) (sub_nonneg.mpr hd')
    nlinarith only [hh]
  have hT := stopLossInterval_translate (t := t) ha (show 0 ≤ R+2 by positivity)
  have hb : stopLossInterval A (A+(R+2)) t ≤ stopLossInterval A (D+A) t := by
    unfold stopLossInterval
    exact sub_le_sub_right (stopLoss_mono_left t (by linarith only [hd'])) _
  have hS := stopLossInterval_domination_sharp (d := r+2) (by omega) t
  rw [Nat.cast_add] at hS
  norm_num only [Nat.cast_ofNat] at hS
  change stopLossInterval 2 4 t + (R+2-3) * stopLossInterval 3 4 t ≤
    stopLossInterval a (R+2+a) t at hS
  have hL : stopLossInterval 3 4 t ≤ stopLossInterval 2 4 t := by
    unfold stopLossInterval
    exact sub_le_sub_left (stopLoss_mono_left t (by norm_num : (2:ℝ) ≤ 3)) _
  change R * stopLossInterval 3 4 t ≤ stopLossInterval A (D+A) t
  rw [add_comm (R+2) a] at hS
  linarith only [hL, hS, hT, hb]

/-- Above `4/3` the coarse splice cost suffices in the nonborderline
multi-component case. The bound uses only the top of the splice window. -/
theorem stopLossInterval_domination_coarse {d q : ℕ} (hq : 2 ≤ q) (hd : q+2 ≤ d)
    {t : ℝ} (ht : 4/3 ≤ t) :
    stopLossInterval 2 4 t + ((q : ℝ)-2)*stopLoss 4 t ≤
      stopLossInterval (3/(d : ℝ)) ((d : ℝ)+3/(d : ℝ)) t := by
  let D := (d : ℝ)
  let Q := (q : ℝ)
  let a := 3/D
  let B := D+a
  have hQ : 2 ≤ Q := by unfold Q; exact_mod_cast hq
  have hD : Q+2 ≤ D := by unfold Q D; exact_mod_cast hd
  have hD₀ : 0 < D := by linarith only [hQ,hD]
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_iff₀ hD₀).2 (by linarith only [hQ,hD])
  have hB : 4 ≤ B := by unfold B; linarith only [hQ,hD,ha]
  change stopLossInterval 2 4 t + (Q-2)*stopLoss 4 t ≤ stopLossInterval a B t
  by_cases h₄ : 4 ≤ t
  · have hz (u : ℝ) (hu : u ≤ 4) : stopLoss u t = 0 := by
      simp [stopLoss, max_eq_right (sub_nonpos.mpr (hu.trans h₄))]
    simpa only [stopLossInterval, hz 4 le_rfl, hz 2 (by norm_num), sub_zero, mul_zero, add_zero]
      using stopLossInterval_nonneg (t := t) (show a ≤ B by dsimp [B]; linarith)
  have ht₄ : t ≤ 4 := le_of_not_ge h₄
  have hz : stopLoss a t = 0 := by simp [stopLoss, max_eq_right (show a-t ≤ 0 by linarith only [ha',ht])]
  have hnon : 0 ≤ stopLoss 2 t := by unfold stopLoss; positivity
  suffices h : (Q-1)*(4-t)^2 ≤ (B-t)^2 by
    unfold stopLossInterval
    rw [hz, sub_zero, show stopLoss 4 t = (4-t)^2 by simp [stopLoss,max_eq_left (sub_nonneg.mpr ht₄)],
      show stopLoss B t = (B-t)^2 by simp [stopLoss,max_eq_left (sub_nonneg.mpr (ht₄.trans hB))]]
    nlinarith only [h,hnon]
  have hratio : (B-4/3)*(4-t) ≤ (8/3)*(B-t) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr ht)]
  have hs := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ B-4/3 by linarith only [hB])
    (sub_nonneg.mpr ht₄)) hratio 2
  have hk : (64/9)*(Q-1) ≤ (B-4/3)^2 := by
    by_cases h₆ : 6 ≤ d
    · have h₆' : (6:ℝ) ≤ D := by unfold D; exact_mod_cast h₆
      have hs' := pow_le_pow_left₀ (show 0 ≤ D-4/3 by linarith only [h₆'])
        (show D-4/3 ≤ B-4/3 by dsimp [B]; linarith only [ha]) 2
      have hquad : (64/9)*(D-3) ≤ (D-4/3)^2 := by
        nlinarith only [sq_nonneg (D-6), h₆']
      exact le_trans (mul_le_mul_of_nonneg_left (show Q-1 ≤ D-3 by linarith only [hD])
        (by norm_num)) (hquad.trans hs')
    · have hd₄ : 4 ≤ d := by omega
      have H (k : ℕ) (hdk : d = k) : B = (k : ℝ) + 3/(k : ℝ) := by simp only [B,a,D,hdk]
      rcases (show d = 4 ∨ d = 5 by omega) with h | h
      · have hd' : D = 4 := by simp [D,h]
        rw [H 4 h]
        norm_num
        nlinarith only [hD,hd']
      · have hd' : D = 5 := by simp [D,h]
        rw [H 5 h]
        norm_num
        nlinarith only [hD,hd']
  have hm := mul_le_mul_of_nonneg_right hk (sq_nonneg (4-t))
  nlinarith only [hs,hm]

/-- Middle and high threshold costs in the borderline case. For degree four
we use leverage four; for all larger degrees leverage three suffices. -/
theorem stopLossInterval_borderline {d : ℕ} (hd : 4 ≤ d) (t : ℝ) (ht : 4/3 ≤ t) :
    let D := (d : ℝ)
    let a := (if d = 4 then 4 else 3 : ℝ)/D
    let c := if t ≤ 11/6 then 5-2*t+t^2 else stopLoss 4 t
    stopLossInterval 2 4 t + (D-3)*c ≤ stopLossInterval a (D+a) t := by
  dsimp only
  let D := (d : ℝ)
  let a := (if d = 4 then 4 else 3 : ℝ)/D
  let B := D+a
  change stopLossInterval 2 4 t + (D-3)*(if t ≤ 11/6 then 5-2*t+t^2 else stopLoss 4 t) ≤
    stopLossInterval a B t
  have hD : 4 ≤ D := by unfold D; exact_mod_cast hd
  have hD₀ : 0 < D := by linarith only [hD]
  have ha : 0 ≤ a := by unfold a; split <;> positivity
  have ha₁ : a ≤ 1 := by
    apply (div_le_iff₀ hD₀).2
    simp only [one_mul]
    split <;> linarith only [hD]
  have hB : 4 ≤ B := by unfold B; linarith only [hD,ha]
  have he₁ : 20/3+(D-3)*(37/9) ≤ (B-4/3)^2 := by
    by_cases hh : 7 ≤ d
    · have hh' : 7 ≤ D := by unfold D; exact_mod_cast hh
      have hsq := pow_le_pow_left₀ (show 0 ≤ D-4/3 by linarith only [hh'])
        (show D-4/3 ≤ B-4/3 by unfold B; linarith only [ha]) 2
      nlinarith only [sq_nonneg (D-7), hh', hsq]
    · have he (k : ℕ) (h : d = k) : D = (k:ℝ) ∧
          B = (k:ℝ)+(if k=4 then 4 else 3 : ℝ)/(k : ℝ) := by simp [D,B,a,h]
      rcases (show d=4 ∨ d=5 ∨ d=6 by omega) with h | h | h
      · rw [(he 4 h).1, (he 4 h).2]; norm_num
      · rw [(he 5 h).1, (he 5 h).2]; norm_num
      · rw [(he 6 h).1, (he 6 h).2]; norm_num
  have he₂ : (D-2)*(169/36) ≤ (B-11/6)^2 := by
    by_cases hh : 7 ≤ d
    · have hh' : 7 ≤ D := by unfold D; exact_mod_cast hh
      have hsq := pow_le_pow_left₀ (show 0 ≤ D-11/6 by linarith only [hh'])
        (show D-11/6 ≤ B-11/6 by unfold B; linarith only [ha]) 2
      nlinarith only [sq_nonneg (D-7), hh', hsq]
    · have he (k : ℕ) (h : d = k) : D = (k:ℝ) ∧
          B = (k:ℝ)+(if k=4 then 4 else 3 : ℝ)/(k : ℝ) := by simp [D,B,a,h]
      rcases (show d=4 ∨ d=5 ∨ d=6 by omega) with h | h | h
      · rw [(he 4 h).1, (he 4 h).2]; norm_num
      · rw [(he 5 h).1, (he 5 h).2]; norm_num
      · rw [(he 6 h).1, (he 6 h).2]; norm_num
  have hz : stopLoss a t = 0 := by simp [stopLoss, max_eq_right (show a-t ≤ 0 by linarith only [ha₁,ht])]
  by_cases ht' : t ≤ 11/6
  · rw [ite_eq_left ht']
    have htw : t ≤ 2 := by linarith only [ht']
    have hB' : t ≤ B := by linarith only [ht',hB]
    have h4 : t ≤ 4 := by linarith only [ht']
    unfold stopLossInterval
    rw [hz, sub_zero]
    simp only [stopLoss, max_eq_left (sub_nonneg.mpr htw), max_eq_left (sub_nonneg.mpr h4),
      max_eq_left (sub_nonneg.mpr hB')]
    let F (x : ℝ) := (B-x)^2-(12-4*x)-(D-3)*(5-2*x+x^2)
    have hf₁ : 0 ≤ F (4/3) := by dsimp [F]; linarith only [he₁]
    have hf₂ : 0 ≤ F (11/6) := by dsimp [F]; linarith only [he₂]
    let s := 2*(t-4/3)
    have hs : 0 ≤ s := by unfold s; linarith only [ht]
    have hs' : 0 ≤ 1-s := by unfold s; linarith only [ht']
    have hf : F t = (1-s)*F (4/3) + s*F (11/6) + (D-4)*((t-4/3)*(11/6-t)) := by
      unfold F s
      ring
    have h := add_nonneg (add_nonneg (mul_nonneg hs' hf₁) (mul_nonneg hs hf₂))
      (mul_nonneg (sub_nonneg.mpr hD) (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht')))
    rw [← hf] at h
    dsimp [F] at h
    linarith only [h]
  · rw [ite_eq_right ht']
    have hl : 11/6 ≤ t := le_of_not_ge ht'
    by_cases he : 4 ≤ t
    · have hzero (u : ℝ) (hu : u ≤ 4) : stopLoss u t = 0 := by
        simp [stopLoss, max_eq_right (sub_nonpos.mpr (hu.trans he))]
      simpa only [stopLossInterval, hzero 2 (by norm_num), hzero 4 le_rfl, sub_zero, mul_zero, add_zero]
        using stopLossInterval_nonneg (t := t) (show a ≤ B by unfold B; linarith only [hD])
    · have hu := le_of_not_ge he
      have hratio : (B-11/6)*(4-t) ≤ (13/6)*(B-t) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hl)]
      have hs := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ B-11/6 by linarith only [hB])
        (sub_nonneg.mpr hu)) hratio 2
      have hm := mul_le_mul_of_nonneg_right he₂ (sq_nonneg (4-t))
      have hkey : (D-2)*(4-t)^2 ≤ (B-t)^2 := by nlinarith only [hs,hm]
      have hn : 0 ≤ stopLoss 2 t := by unfold stopLoss; positivity
      unfold stopLossInterval
      rw [hz, sub_zero, show stopLoss 4 t = (4-t)^2 by simp [stopLoss,max_eq_left (sub_nonneg.mpr hu)],
        show stopLoss B t = (B-t)^2 by simp [stopLoss,max_eq_left (sub_nonneg.mpr (hu.trans hB))]]
      linarith only [hkey, hn, show (4-t)^2+(D-3)*(4-t)^2 = (D-2)*(4-t)^2 by ring]

/-- Finite ordered-interval packing (Lemma 5.4). No integral or measure
normalization is needed when the cost is written as a difference. -/
theorem stopLossInterval_pack (n : ℕ) (a b : ℕ → ℝ) (B t : ℝ)
    (hab : ∀ i < n, a i ≤ b i) (hB : ∀ i < n, b i ≤ B)
    (hi : ∀ i, i+1 < n → b (i+1) ≤ a i) :
    (∑ i ∈ Finset.range n, stopLossInterval (a i) (b i) t) ≤
      stopLossInterval (B - ∑ i ∈ Finset.range n, (b i - a i)) B t := by
  induction n generalizing a b B with
  | zero => simp [stopLossInterval]
  | succ n ih =>
    have hz := Nat.zero_lt_succ n
    let L := ∑ i ∈ Finset.range n, (b (i+1) - a (i+1))
    have hL : 0 ≤ L := Finset.sum_nonneg fun i h => sub_nonneg.mpr
      (hab (i+1) (by have := Finset.mem_range.mp h; omega))
    have htail := ih (fun i => a (i+1)) (fun i => b (i+1)) (a 0)
      (fun i h => hab (i+1) (by omega))
      (fun i h => (hi i (by omega)).trans (by
        induction i with
        | zero => exact le_rfl
        | succ i hh => exact (hab (i+1) (by omega)).trans ((hi i (by omega)).trans (hh (by omega)))))
      (fun i h => hi (i+1) (by omega))
    change ∑ i ∈ Finset.range n, stopLossInterval (a (i+1)) (b (i+1)) t ≤
      stopLossInterval (a 0-L) (a 0) t at htail
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hlength : (∑ i ∈ Finset.range n, (b (i+1) - a (i+1))) + (b 0 - a 0) = b 0 - a 0 + L := by
      dsimp [L]
      ring
    rw [hlength]
    have hp := stopLossInterval_translate (t := t)
      (show a 0-L ≤ B-(b 0-a 0+L) by linarith [hB 0 hz])
      (show 0 ≤ b 0-a 0+L by linarith [hab 0 hz])
    rw [show a 0-L+(b 0-a 0+L) = b 0 by ring,
      show B-(b 0-a 0+L)+(b 0-a 0+L) = B by ring] at hp
    unfold stopLossInterval at htail hp ⊢
    linarith only [htail, hp]

/-- Two-entry weak majorization implies second-order stop-loss domination.
This is the scalar pair step for the pure even-cycle comparison. -/
theorem stopLoss_pair_le_of_weak_majorization {a b x y : ℝ}
    (hxy : y ≤ x) (hmax : x ≤ a) (hsum : x+y ≤ a+b) (t : ℝ) :
    stopLoss x t + stopLoss y t ≤ stopLoss a t + stopLoss b t := by
  let X := max (x-t) 0
  let Y := max (y-t) 0
  let A := max (a-t) 0
  let B := max (b-t) 0
  have hYA : Y ≤ X := max_le_max (sub_le_sub_right hxy _) le_rfl
  have hXA : X ≤ A := max_le_max (sub_le_sub_right hmax _) le_rfl
  have hX : 0 ≤ X := le_max_right _ _
  have hY : 0 ≤ Y := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have hAB : X+Y ≤ A+B := by
    by_cases h : y ≤ t
    · have hzero : Y = 0 := max_eq_right (sub_nonpos.mpr h)
      rw [hzero, add_zero]
      linarith only [hXA,hB]
    · have hy := sub_nonneg.mpr (le_of_not_ge h)
      have hx := sub_nonneg.mpr ((le_of_not_ge h).trans hxy)
      have hAl : a-t ≤ A := le_max_left _ _
      have hBl : b-t ≤ B := le_max_left _ _
      change max (x-t) 0 + max (y-t) 0 ≤ A+B
      rw [max_eq_left hx, max_eq_left hy]
      linarith only [hAl,hBl,hsum]
  change X^2+Y^2 ≤ A^2+B^2
  by_cases h : Y ≤ B
  · exact add_le_add (pow_le_pow_left₀ hX hXA 2) (pow_le_pow_left₀ hY h 2)
  · have h₀ : 0 ≤ Y-B := sub_nonneg.mpr (le_of_not_ge h)
    have h₁ : X+(Y-B) ≤ A := by linarith only [hAB]
    have h₂ := pow_le_pow_left₀ (add_nonneg hX h₀) h₁ 2
    nlinarith only [h₂, mul_nonneg h₀ (sub_nonneg.mpr hYA), sq_nonneg (Y-B)]

end PathEnergy
