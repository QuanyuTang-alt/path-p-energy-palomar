module

public import PathEnergy.PathStopLoss
public import PathEnergy.PathWalkMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! Path-splicing bounds and endpoint moments. Counting in the squared-spectral
coordinate gives the high-threshold part of Theorem 4.14 and the all-threshold
center-insertion bound of Lemma 5.5. -/

public noncomputable section
open SimpleGraph Set MeasureTheory intervalIntegral
open scoped BigOperators Interval

namespace PathEnergy

private theorem integral_stopLoss_count {t z : ℝ} (ht : t ≤ 4) (hz : z ≤ 4) :
    (∫ u in t..4, (Iic z).indicator (fun u : ℝ => 2 * (u-t)) u) = stopLoss z t := by
  by_cases h : t ≤ z
  · have hi : (∫ u in t..4, (Iic z).indicator (fun u : ℝ => 2 * (u-t)) u) =
        ∫ u in t..z, 2 * (u-t) :=
      intervalIntegral.integral_indicator (μ := volume) (f := fun u : ℝ => 2 * (u-t)) ⟨h,hz⟩
    rw [hi]
    unfold stopLoss
    rw [max_eq_left (sub_nonneg.mpr h)]
    have hF (x : ℝ) : HasDerivAt (fun x : ℝ => (x-t)^2) (2*(x-t)) x := by
      have hpow := ((hasDerivAt_id x).sub_const t).pow 2
      change HasDerivAt (fun y : ℝ => (y-t)^2) (2 * (x-t)^1 * 1) x at hpow
      simpa only [pow_one, mul_one] using hpow
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
    ring
  · rw [intervalIntegral.integral_congr_Ioo_of_le ht (g := fun _ => 0) (fun u hu =>
      indicator_of_notMem (show u ∉ Iic z from fun hmem => h (hu.1.le.trans hmem)) _),
      intervalIntegral.integral_zero]
    simp [stopLoss, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

private theorem path_threshold_angle {u : ℝ} (hu : 0 < u) (hu' : u ≤ 4) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1/2 ∧ (2 * Real.cos (Real.pi * r))^2 = u := by
  let x := Real.sqrt u / 2
  have hu₀ : 0 ≤ u := by linarith
  have hs := Real.sq_sqrt hu₀
  have hx : 0 ≤ x := by unfold x; positivity
  have h1 : x ≤ 1 := by
    have h2 : Real.sqrt u ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
    dsimp [x]
    linarith
  have hx₀ : 0 < x := div_pos (Real.sqrt_pos.2 hu) (by norm_num)
  let r := Real.arccos x / Real.pi
  have hθ : Real.pi * r = Real.arccos x := by dsimp [r]; field_simp [Real.pi_ne_zero]
  have hcos : Real.cos (Real.pi * r) = x := by
    rw [hθ, Real.cos_arccos (by linarith) h1]
  refine ⟨r, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le, ?_, ?_⟩
  · apply (div_lt_iff₀ Real.pi_pos).mpr
    have h := Real.arccos_lt_pi_div_two.mpr hx₀
    linarith only [h]
  · rw [hcos]
    dsimp [x]
    nlinarith only [hs]

private theorem path_count_at_angle (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1/2) :
    ((Finset.range (n/2)).filter fun k => (2 * Real.cos (Real.pi*r))^2 ≤ pathSquared n k).card =
      ⌊((n:ℝ)+1)*r⌋₊ := by
  classical
  let y := ((n:ℝ)+1)*r
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hden : 0 < (n:ℝ)+1 := by positivity
  have hn : ⌊y⌋₊ ≤ n/2 := by
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt' (Nat.succ_ne_zero _)).2
    have hn' : (n:ℝ) ≤ 2*((n/2 : ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    have hp := mul_lt_mul_of_pos_left hr' hden
    have hm : 0 ≤ ((n/2 : ℕ):ℝ) := by positivity
    dsimp [y] at *
    push_cast
    linarith only [hp, hn', hm]
  suffices h : (Finset.range (n/2)).filter (fun k =>
      (2 * Real.cos (Real.pi*r))^2 ≤ pathSquared n k) = Finset.range ⌊y⌋₊ by
    rw [h, Finset.card_range]
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  have he (hk : k < n/2) : (2 * Real.cos (Real.pi*r))^2 ≤ pathSquared n k ↔ k < ⌊y⌋₊ := by
    let a := ((k:ℝ)+1)*Real.pi/((n:ℝ)+1)
    let b := Real.pi*r
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hka : (2:ℝ)*((k:ℝ)+1) ≤ (n:ℝ) := by exact_mod_cast (show 2*(k+1) ≤ n by omega)
    have ha' : a ≤ Real.pi/2 := by
      apply (div_le_iff₀ hden).mpr
      nlinarith only [mul_nonneg Real.pi_pos.le (show 0 ≤ (n:ℝ)+1-2*((k:ℝ)+1) by linarith only [hka])]
    have hb' : b ≤ Real.pi/2 := by
      dsimp [b]
      nlinarith only [mul_le_mul_of_nonneg_left hr'.le Real.pi_pos.le, Real.pi_pos]
    have hna : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha'⟩
    have hnb : 0 ≤ Real.cos b := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb'⟩
    have horder : (2 * Real.cos b)^2 ≤ (2 * Real.cos a)^2 ↔ a ≤ b := by
      constructor
      · intro h
        by_contra! hh
        have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hb (by linarith [Real.pi_pos]) hh
        have hs := pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hc (by norm_num : (0:ℝ) < 2))
          (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hna) (by decide : 2 ≠ 0)
        exact (not_lt_of_ge h) hs
      · intro h
        have hc := Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]) h
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hnb)
          (mul_le_mul_of_nonneg_left hc (by norm_num)) 2
    change (2 * Real.cos b)^2 ≤ (2 * Real.cos a)^2 ↔ _
    rw [horder, ← Nat.succ_le_iff, Nat.le_floor_iff hy]
    push_cast
    dsimp [a,b,y]
    rw [div_le_iff₀ hden]
    constructor
    · intro h
      apply le_of_mul_le_mul_right _ Real.pi_pos
      calc
        _ = ((k:ℝ)+1)*Real.pi := rfl
        _ ≤ _ := by convert h using 1; ring
    · intro h
      convert mul_le_mul_of_nonneg_right h Real.pi_pos.le using 1; ring
  exact ⟨fun ⟨hk,h⟩ => (he hk).1 h, fun hk => ⟨hk.trans_le hn, (he (hk.trans_le hn)).2 hk⟩⟩

private theorem path_count_splice (a b : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 4) :
    ((Finset.range ((a+b)/2)).filter fun k => u ≤ pathSquared (a+b) k).card ≤
      ((Finset.range (a/2)).filter fun k => u ≤ pathSquared a k).card +
        ((Finset.range (b/2)).filter fun k => u ≤ pathSquared b k).card + 1 := by
  obtain ⟨r,hr,hr',rfl⟩ := path_threshold_angle hu hu'
  rw [path_count_at_angle _ _ hr hr', path_count_at_angle _ _ hr hr', path_count_at_angle _ _ hr hr']
  let x := ((a:ℝ)+1)*r
  let y := ((b:ℝ)+1)*r
  have hxy : (((a+b:ℕ):ℝ)+1)*r ≤ x+y := by
    dsimp [x,y]
    push_cast
    nlinarith only [hr]
  refine (Nat.floor_mono hxy).trans ?_
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt' (Nat.succ_ne_zero _)).2
  push_cast
  linarith only [Nat.lt_floor_add_one x, Nat.lt_floor_add_one y]

private theorem path_count_center (a b : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 4) :
    let C := fun n => ((Finset.range (n/2)).filter fun k => u ≤ pathSquared n k).card
    C a + C b ≤ C (a+b+1) ∧ C (a+b+1) ≤ C a + C b + 1 := by
  dsimp only
  obtain ⟨r,hr,hr',rfl⟩ := path_threshold_angle hu hu'
  rw [path_count_at_angle _ _ hr hr', path_count_at_angle _ _ hr hr', path_count_at_angle _ _ hr hr']
  let x := ((a:ℝ)+1)*r
  let y := ((b:ℝ)+1)*r
  have he : (((a+b+1:ℕ):ℝ)+1)*r = x+y := by
    push_cast
    dsimp [x,y]
    ring
  rw [he]
  constructor
  · apply Nat.le_floor
    push_cast
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hy : 0 ≤ y := by dsimp [y]; positivity
    exact add_le_add (Nat.floor_le hx) (Nat.floor_le hy)
  · apply Nat.le_of_lt_succ
    apply (Nat.floor_lt' (Nat.succ_ne_zero _)).2
    push_cast
    linarith only [Nat.lt_floor_add_one x, Nat.lt_floor_add_one y]

private noncomputable def pathCount (n : ℕ) (u : ℝ) : ℝ :=
  ((Finset.range (n/2)).filter fun k => u ≤ pathSquared n k).card

private theorem pathCount_mul_eq_sum (n : ℕ) (w : ℝ → ℝ) (u : ℝ) :
    pathCount n u * w u = ∑ k ∈ Finset.range (n/2), (Iic (pathSquared n k)).indicator w u := by
  classical
  unfold pathCount
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : u ≤ pathSquared n k <;> simp [hk, mem_Iic]

private theorem pathCount_mul_integrable (n : ℕ) {w : ℝ → ℝ} {l h : ℝ}
    (hw : IntervalIntegrable w volume l h) : IntervalIntegrable (fun u => pathCount n u * w u) volume l h := by
  have he : (fun u => pathCount n u * w u) = ∑ k ∈ Finset.range (n/2), (Iic (pathSquared n k)).indicator w := by
    funext u
    rw [Finset.sum_apply, pathCount_mul_eq_sum]
  rw [he]
  exact IntervalIntegrable.sum (Finset.range (n/2)) fun _ _ =>
    ⟨hw.1.indicator measurableSet_Iic, hw.2.indicator measurableSet_Iic⟩

private theorem pathCount_mul_integral (n : ℕ) {w : ℝ → ℝ} {l h : ℝ}
    (hw : IntervalIntegrable w volume l h) :
    (∫ u in l..h, pathCount n u * w u) =
      ∑ k ∈ Finset.range (n/2), ∫ u in l..h, (Iic (pathSquared n k)).indicator w u := by
  rw [← intervalIntegral.integral_finsetSum (fun _ _ =>
      ⟨hw.1.indicator measurableSet_Iic, hw.2.indicator measurableSet_Iic⟩)]
  exact intervalIntegral.integral_congr (fun u _ => pathCount_mul_eq_sum n w u)

private theorem count_sum_integral (n : ℕ) {t : ℝ} (ht : t ≤ 4) :
    (∫ u in t..4, pathCount n u * (2*(u-t))) =
      ∑ k ∈ Finset.range (n/2), stopLoss (pathSquared n k) t := by
  have hw : Continuous (fun u : ℝ => 2*(u-t)) := continuous_const.mul (continuous_id.sub continuous_const)
  rw [pathCount_mul_integral n (hw.intervalIntegrable _ _)]
  exact Finset.sum_congr rfl (fun k _ => integral_stopLoss_count ht (pathSquared_le_four n k))

/-- A uniform, possibly non-sharp bound for joining two paths by an edge.
The path counting discrepancy is at most one, independently of both lengths. -/
theorem adjStopLoss_path_splice_le_top (a b : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) :
    adjStopLoss (pathGraph (a+b)) t - adjStopLoss (pathGraph a) t - adjStopLoss (pathGraph b) t ≤
      2 * stopLoss 4 t := by
  by_cases h4 : 4 ≤ t
  · rw [adjStopLoss_pathGraph_eq_zero_of_four_le _ h4, adjStopLoss_pathGraph_eq_zero_of_four_le _ h4,
      adjStopLoss_pathGraph_eq_zero_of_four_le _ h4]
    simp only [sub_zero, stopLoss]
    positivity
  · have h4' : t ≤ 4 := le_of_not_ge h4
    let C (n : ℕ) (u : ℝ) := (((Finset.range (n/2)).filter fun k => u ≤ pathSquared n k).card : ℝ) * (2*(u-t))
    let w := fun (u : ℝ) => 2*(u-t)
    have hw : Continuous w := continuous_const.mul (continuous_id.sub continuous_const)
    have hwi : IntervalIntegrable w volume t 4 := hw.intervalIntegrable _ _
    have hC (n : ℕ) : IntervalIntegrable (C n) volume t 4 := by
      have he : C n = fun u => ∑ k ∈ Finset.range (n/2), (Iic (pathSquared n k)).indicator w u := by
        funext u
        change _ * w u = _
        simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : u ≤ pathSquared n k <;> simp [hk, mem_Iic]
      rw [he]
      have hs : (fun u => ∑ k ∈ Finset.range (n/2), (Iic (pathSquared n k)).indicator w u) =
          ∑ k ∈ Finset.range (n/2), (Iic (pathSquared n k)).indicator w := by
        funext u
        rw [Finset.sum_apply]
      rw [hs]
      exact IntervalIntegrable.sum (Finset.range (n/2)) fun _ _ =>
        ⟨hwi.1.indicator measurableSet_Iic, hwi.2.indicator measurableSet_Iic⟩
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo h4' (hC (a+b))
      (((hC a).add (hC b)).add hwi) (fun u hu => by
        have hc := path_count_splice a b (ht₀.trans_lt hu.1) hu.2.le
        have hc' : (((Finset.range ((a+b)/2)).filter fun k => u ≤ pathSquared (a+b) k).card : ℝ) ≤
            ((Finset.range (a/2)).filter fun k => u ≤ pathSquared a k).card +
              ((Finset.range (b/2)).filter fun k => u ≤ pathSquared b k).card + 1 := by exact_mod_cast hc
        dsimp [C,w]
        have h := mul_le_mul_of_nonneg_right hc' (show 0 ≤ 2*(u-t) by linarith [hu.1])
        linarith only [h])
    rw [intervalIntegral.integral_add ((hC a).add (hC b)) hwi,
      intervalIntegral.integral_add (hC a) (hC b)] at hm
    change (∫ u in t..4, pathCount (a+b) u * (2*(u-t))) ≤
      (∫ u in t..4, pathCount a u * (2*(u-t))) +
      (∫ u in t..4, pathCount b u * (2*(u-t))) + (∫ u in t..4, w u) at hm
    rw [count_sum_integral _ h4', count_sum_integral _ h4', count_sum_integral _ h4'] at hm
    have hI := integral_stopLoss_count (t := t) (z := 4) h4' le_rfl
    rw [intervalIntegral.integral_congr (g := w) (by
      intro u hu
      rw [uIcc_of_le h4'] at hu
      exact indicator_of_mem hu.2 _)] at hI
    rw [hI] at hm
    rw [adjStopLoss_pathGraph_formula _ ht₀, adjStopLoss_pathGraph_formula _ ht₀,
      adjStopLoss_pathGraph_formula _ ht₀]
    linarith only [hm]

/-- The high-threshold range of Theorem 4.14 (full adjacency normalization). -/
theorem adjStopLoss_path_splice_of_three_le (a b : ℕ) {t : ℝ} (ht : 3 ≤ t) :
    adjStopLoss (pathGraph (a+b)) t - adjStopLoss (pathGraph a) t - adjStopLoss (pathGraph b) t ≤
      2 * stopLossInterval 3 4 t := by
  have hz : stopLoss 3 t = 0 := by simp [stopLoss, max_eq_right (sub_nonpos.mpr ht)]
  rw [stopLossInterval, hz, sub_zero]
  exact adjStopLoss_path_splice_le_top a b (by linarith only [ht])

private theorem integral_count_constant (n : ℕ) : (∫ u in (0:ℝ)..4, pathCount n u * 1) =
    ((n-1 : ℕ) : ℝ) := by
  have hwi : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 4 := continuous_const.intervalIntegrable _ _
  rw [pathCount_mul_integral n hwi, ← pathSquared_half_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hi := intervalIntegral.integral_indicator (μ := volume) (f := fun _ : ℝ => (1:ℝ))
    (show pathSquared n k ∈ Icc (0:ℝ) 4 from ⟨pathSquared_nonneg _ _,pathSquared_le_four _ _⟩)
  exact hi.trans (by simp)

private theorem integral_count_power (n k : ℕ) :
    (∫ u in (0:ℝ)..4, pathCount n u * u^k) =
      (∑ i ∈ Finset.range (n/2), pathSquared n i^(k+1)) / ((k:ℝ)+1) := by
  have hwi : IntervalIntegrable (fun u : ℝ => u^k) volume 0 4 :=
    (continuous_id.pow k).intervalIntegrable _ _
  rw [pathCount_mul_integral n hwi, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hi := intervalIntegral.integral_indicator (μ := volume) (f := fun u : ℝ => u^k)
    (show pathSquared n i ∈ Icc (0:ℝ) 4 from ⟨pathSquared_nonneg _ _, pathSquared_le_four _ _⟩)
  refine hi.trans ?_
  rw [integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero k), sub_zero]

private theorem pathCount_succ_ge (n : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 4) :
    pathCount n u ≤ pathCount (n+1) u := by
  obtain ⟨r, hr, hr', rfl⟩ := path_threshold_angle hu hu'
  unfold pathCount
  rw [path_count_at_angle _ _ hr hr', path_count_at_angle _ _ hr hr']
  exact_mod_cast Nat.floor_mono (by push_cast; nlinarith only [hr] :
    ((n:ℝ)+1)*r ≤ (((n+1:ℕ):ℝ)+1)*r)

private theorem count_integral_posPart (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 4) :
    (∫ u in (0:ℝ)..4, pathCount n u * (2 * max (u-t) 0)) =
      ∑ k ∈ Finset.range (n/2), stopLoss (pathSquared n k) t := by
  let w := fun u : ℝ => 2 * max (u-t) 0
  have hcon : Continuous w := continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (pathCount_mul_integrable n (hcon.intervalIntegrable 0 t))
    (pathCount_mul_integrable n (hcon.intervalIntegrable t 4))]
  have hzero : (∫ u in (0:ℝ)..t, pathCount n u * w u) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
      intro u hu
      rw [uIcc_of_le ht] at hu
      simp [w, max_eq_right (sub_nonpos.mpr hu.2)]), intervalIntegral.integral_zero]
  change (∫ u in (0:ℝ)..t, pathCount n u * w u) + (∫ u in t..4, pathCount n u * w u) = _
  rw [hzero, zero_add]
  refine (intervalIntegral.integral_congr (g := fun u => pathCount n u * (2*(u-t))) ?_).trans
    (count_sum_integral n ht')
  intro u hu
  rw [uIcc_of_le ht'] at hu
  simp only [w, max_eq_left (sub_nonneg.mpr hu.1)]

private theorem integral_posPart_range {t : ℝ} (ht : t ≤ 4) :
    (∫ u in (2:ℝ)..4, 2 * max (u-t) 0) = stopLossInterval 2 4 t := by
  have h (c : ℝ) : Continuous (fun u : ℝ => 2 * max (u-c) 0) :=
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  have hdiff (c : ℝ) : HasDerivAt (fun x : ℝ => (x-t)^2) (2*(c-t)) c := by
    have hp := ((hasDerivAt_id c).sub_const t).pow 2
    change HasDerivAt (fun x : ℝ => (x-t)^2) (2 * (c-t)^1 * 1) c at hp
    simpa only [pow_one, mul_one] using hp
  have hformula (a : ℝ) (ha : t ≤ a) (ha' : a ≤ 4) :
      (∫ u in a..4, 2 * max (u-t) 0) = (4-t)^2 - (a-t)^2 := by
    rw [intervalIntegral.integral_congr (g := fun u : ℝ => 2*(u-t)) (by
      intro u hu
      rw [uIcc_of_le ha'] at hu
      simp only [max_eq_left (sub_nonneg.mpr (ha.trans hu.1))])]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdiff x)
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
  by_cases ht₂ : t ≤ 2
  · rw [hformula _ ht₂ (by norm_num), stopLossInterval, stopLoss, stopLoss,
      max_eq_left (sub_nonneg.mpr ht), max_eq_left (sub_nonneg.mpr ht₂)]
  · have h₂t := (lt_of_not_ge ht₂).le
    rw [← intervalIntegral.integral_add_adjacent_intervals ((h t).intervalIntegrable 2 t)
      ((h t).intervalIntegrable t 4), hformula t le_rfl ht]
    have hz : (∫ u in (2:ℝ)..t, 2 * max (u-t) 0) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
        intro u hu
        rw [uIcc_of_le h₂t] at hu
        simp [max_eq_right (sub_nonpos.mpr hu.2)]), intervalIntegral.integral_zero]
    rw [hz, stopLossInterval, stopLoss, stopLoss, max_eq_left (sub_nonneg.mpr ht),
      max_eq_right (sub_nonpos.mpr h₂t)]
    ring

/-- The two-arm insertion estimate of Lemma 5.5. Counting at each positive
threshold gives a density in `[0,1]`; its integral is the two newly added edges. -/
theorem adjStopLoss_path_insert_center (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {t : ℝ}
    (ht : 0 ≤ t) :
    adjStopLoss (pathGraph (a+b+1)) t - adjStopLoss (pathGraph a) t - adjStopLoss (pathGraph b) t ≤
      2 * stopLossInterval 2 4 t := by
  by_cases h4 : 4 ≤ t
  · rw [adjStopLoss_pathGraph_eq_zero_of_four_le _ h4, adjStopLoss_pathGraph_eq_zero_of_four_le _ h4,
      adjStopLoss_pathGraph_eq_zero_of_four_le _ h4]
    simpa only [sub_zero] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (stopLossInterval_nonneg (t := t) (by norm_num : (2:ℝ) ≤ 4))
  have ht' : t ≤ 4 := le_of_not_ge h4
  let d := fun u => pathCount (a+b+1) u - pathCount a u - pathCount b u
  let w := fun u : ℝ => 2 * max (u-t) 0
  let f := fun u => w u - w 2
  have hw : Continuous w := continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  have hf : Continuous f := hw.sub continuous_const
  have hdint {g : ℝ → ℝ} (hg : Continuous g) :
      IntervalIntegrable (fun u => d u * g u) volume 0 4 := by
    have hi := fun n => pathCount_mul_integrable n (hg.intervalIntegrable 0 4)
    have hfun : (fun u => d u * g u) = fun u =>
        (pathCount (a+b+1) u*g u - pathCount a u*g u) - pathCount b u*g u := by
      funext u
      simp only [d, sub_mul]
    rw [hfun]
    exact ((hi _).sub (hi _)).sub (hi _)
  have hlin (g : ℝ → ℝ) (hg : Continuous g) : (∫ u in (0:ℝ)..4, d u*g u) =
      (∫ u in (0:ℝ)..4, pathCount (a+b+1) u*g u) - (∫ u in (0:ℝ)..4, pathCount a u*g u) -
        (∫ u in (0:ℝ)..4, pathCount b u*g u) := by
    have hi := fun n => pathCount_mul_integrable n (hg.intervalIntegrable 0 4)
    simp only [d, sub_mul]
    rw [intervalIntegral.integral_sub ((hi _).sub (hi _)) (hi _), intervalIntegral.integral_sub (hi _) (hi _)]
  have hmass : (∫ u in (0:ℝ)..4, d u) = 2 := by
    have he := hlin (fun _ => 1) continuous_const
    rw [integral_count_constant, integral_count_constant, integral_count_constant] at he
    simp only [mul_one] at he
    rw [he, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_one]
    ring
  have hmono : Monotone w := fun x y h => mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_right h _) le_rfl) (by norm_num)
  have hfi : IntervalIntegrable ((Ioi (2:ℝ)).indicator f) volume 0 4 := by
    have h := hf.intervalIntegrable (μ := volume) 0 4
    exact ⟨h.1.indicator measurableSet_Ioi,h.2.indicator measurableSet_Ioi⟩
  have hcompare := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num : (0:ℝ) ≤ 4)
    (hdint hf) hfi (fun u hu => by
      have hc := path_count_center a b hu.1 hu.2.le
      dsimp only at hc
      have hx : 0 ≤ d u ∧ d u ≤ 1 := by
        have h₁ : pathCount a u + pathCount b u ≤ pathCount (a+b+1) u := by
          unfold pathCount
          exact_mod_cast hc.1
        have h₂ : pathCount (a+b+1) u ≤ pathCount a u + pathCount b u + 1 := by
          unfold pathCount
          exact_mod_cast hc.2
        dsimp [d]
        constructor <;> linarith only [h₁,h₂]
      by_cases hu₂ : 2 < u
      · rw [indicator_of_mem (show u ∈ Ioi (2:ℝ) from hu₂)]
        exact mul_le_of_le_one_left (sub_nonneg.mpr (hmono hu₂.le)) hx.2
      · rw [indicator_of_notMem (show u ∉ Ioi (2:ℝ) from hu₂)]
        exact mul_nonpos_of_nonneg_of_nonpos hx.1 (sub_nonpos.mpr (hmono (le_of_not_gt hu₂))))
  have hind : (∫ u in (0:ℝ)..4, (Ioi (2:ℝ)).indicator f u) = ∫ u in (2:ℝ)..4, f u := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 4),
      intervalIntegral.integral_of_le (by norm_num : (2:ℝ) ≤ 4),
      MeasureTheory.integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    have he : Ioi (2:ℝ) ∩ Ioc 0 4 = Ioc 2 4 := by
      ext u
      change (2 < u ∧ (0 < u ∧ u ≤ 4)) ↔ (2 < u ∧ u ≤ 4)
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith [h.1],h.2⟩⟩
    rw [he]
  rw [hind] at hcompare
  have hsub : (∫ u in (0:ℝ)..4, d u*f u) = (∫ u in (0:ℝ)..4, d u*w u) - 2*w 2 := by
    simp only [f, mul_sub]
    have hi : IntervalIntegrable (fun u => d u * w 2) volume 0 4 := by
      simpa only [mul_one, one_mul, mul_comm] using
        (hdint (g := fun _ => (1:ℝ)) continuous_const).const_mul (w 2)
    rw [intervalIntegral.integral_sub (hdint hw) hi]
    simp_rw [mul_comm _ (w 2)]
    rw [intervalIntegral.integral_const_mul, hmass]
  have hsub' : (∫ u in (2:ℝ)..4, f u) = stopLossInterval 2 4 t - 2*w 2 := by
    dsimp only [f]
    rw [intervalIntegral.integral_sub (hw.intervalIntegrable 2 4) (continuous_const.intervalIntegrable 2 4),
      show (∫ u in (2:ℝ)..4, w u) = _ from integral_posPart_range ht', intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hsub, hsub', hlin w hw] at hcompare
  dsimp [w] at hcompare
  rw [count_integral_posPart _ ht ht', count_integral_posPart _ ht ht', count_integral_posPart _ ht ht'] at hcompare
  rw [adjStopLoss_pathGraph_formula _ ht, adjStopLoss_pathGraph_formula _ ht, adjStopLoss_pathGraph_formula _ ht]
  linarith only [hcompare]

/-- Splicing any list of paths onto one additional vertex at thresholds `t ≥ 3`.
The list may include singleton paths. -/
theorem adjStopLoss_path_list_of_three_le (l : List ℕ) {t : ℝ} (ht : 3 ≤ t) :
    adjStopLoss (pathGraph (1+l.sum)) t - (l.map fun n => adjStopLoss (pathGraph n) t).sum ≤
      2 * (l.length : ℝ) * stopLossInterval 3 4 t := by
  suffices H : ∀ (P : ℕ → ℝ) (c : ℝ), P 1 = 0 →
      (∀ a b, P (a+b) - P a - P b ≤ c) →
      P (1+l.sum) - (l.map P).sum ≤ (l.length : ℝ) * c by
    have hz : adjStopLoss (pathGraph 1) t = 0 := by
      rw [adjStopLoss_pathGraph_formula 1 (show 0 ≤ t by linarith)]
      norm_num
    have h := H (fun n => adjStopLoss (pathGraph n) t) (2 * stopLossInterval 3 4 t) hz
      (fun a b => adjStopLoss_path_splice_of_three_le a b ht)
    simpa only [mul_left_comm (l.length : ℝ) 2, ← mul_assoc] using h
  induction l with
  | nil =>
    intro P c h₁ _
    simp [h₁]
  | cons a l ih =>
    intro P c h₁ h₂
    have htail := ih P c h₁ h₂
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons]
    have hs := h₂ a (1+l.sum)
    rw [show a+(1+l.sum) = 1+(a+l.sum) by omega] at hs
    nlinarith only [htail, hs]

/-- A pointwise power majorant for the positive part gives a uniform upper bound
on the path endpoint increment, via the closed-walk bound of Lemma 6.3. -/
theorem adjStopLoss_path_endpoint_le_of_power_majorant (n k : ℕ) {t C : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 4) (hC : 0 ≤ C)
    (h : ∀ u ∈ Icc (0:ℝ) 4, max (u-t) 0 ≤ C*u^k) :
    adjStopLoss (pathGraph (n+1)) t - adjStopLoss (pathGraph n) t ≤
      4*C * (↑((2*(k+1)).choose (k+1)) / (2*((k:ℝ)+1))) := by
  let w := fun u : ℝ => 2*max (u-t) 0
  let f := fun u : ℝ => u^k
  have hw : Continuous w := continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  have hf : Continuous f := continuous_id.pow _
  have hlin (g : ℝ → ℝ) (hg : Continuous g) :
      (∫ u in (0:ℝ)..4, (pathCount (n+1) u - pathCount n u)*g u) =
        (∫ u in (0:ℝ)..4, pathCount (n+1) u*g u) - (∫ u in (0:ℝ)..4, pathCount n u*g u) := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (pathCount_mul_integrable _ (hg.intervalIntegrable _ _))
      (pathCount_mul_integrable _ (hg.intervalIntegrable _ _))]
  have hint (g : ℝ → ℝ) (hg : Continuous g) : IntervalIntegrable
      (fun u => (pathCount (n+1) u - pathCount n u)*g u) volume 0 4 := by
    simp only [sub_mul]
    exact (pathCount_mul_integrable _ (hg.intervalIntegrable _ _)).sub
      (pathCount_mul_integrable _ (hg.intervalIntegrable _ _))
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
    (by norm_num : (0:ℝ) ≤ 4) (hint w hw) ((hint f hf).const_mul (2*C))
    (fun u hu => by
      have hp := pathCount_succ_ge n hu.1 hu.2.le
      change (pathCount (n+1) u - pathCount n u)*w u ≤
        2*C*((pathCount (n+1) u - pathCount n u)*f u)
      have hh := mul_le_mul_of_nonneg_left (h u ⟨hu.1.le,hu.2.le⟩) (sub_nonneg.mpr hp)
      dsimp [w,f]
      nlinarith only [hh])
  rw [intervalIntegral.integral_const_mul, hlin w hw, hlin f hf] at hm
  dsimp [w,f] at hm
  rw [count_integral_posPart _ ht ht', count_integral_posPart _ ht ht',
    integral_count_power, integral_count_power, ← sub_div] at hm
  have hs (j : ℕ) : pathEnergy j (↑(2*(k+1)) : ℝ) =
      2 * ∑ i ∈ Finset.range (j/2), pathSquared j i^(k+1) := by
    unfold pathEnergy
    rw [energy_eq_squared_powerSum, show (↑(2*(k+1)) : ℝ)/2 = ↑(k+1 : ℕ) by push_cast; ring]
    simp only [Real.rpow_natCast]
    exact path_spectral_sum_half j (fun x => x^(k+1)) (zero_pow (Nat.succ_ne_zero k))
  have htrace := path_energy_even_endpoint_bound n (k+1)
  rw [hs, hs] at htrace
  have hmoment : ((∑ i ∈ Finset.range ((n+1)/2), pathSquared (n+1) i^(k+1)) -
      (∑ i ∈ Finset.range (n/2), pathSquared n i^(k+1))) / ((k:ℝ)+1) ≤
      (↑((2*(k+1)).choose (k+1)) / (2*((k:ℝ)+1)) : ℝ) := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
    linarith only [htrace]
  have hh := mul_le_mul_of_nonneg_left hmoment (show 0 ≤ 2*C by positivity)
  rw [adjStopLoss_pathGraph_formula _ ht, adjStopLoss_pathGraph_formula _ ht]
  linarith only [hm,hh, show 4*C * (↑((2*(k+1)).choose (k+1)) / (2*((k:ℝ)+1))) =
    2*(2*C*(↑((2*(k+1)).choose (k+1)) / (2*((k:ℝ)+1)))) by ring]

/-- At high thresholds the two-arm bound and successive splicings pay only
one copy of the endpoint cost per extra component. -/
theorem adjStopLoss_path_list_sharp_of_three_le (l : List ℕ) (hl : ∀ n ∈ l, 1 ≤ n)
    (h₂ : 2 ≤ l.length) {t : ℝ} (ht : 3 ≤ t) :
    adjStopLoss (pathGraph (1+l.sum)) t - (l.map fun n => adjStopLoss (pathGraph n) t).sum ≤
      2 * stopLossInterval 2 4 t + 2 * ((l.length : ℝ)-2) * stopLossInterval 3 4 t := by
  have ht₀ : 0 ≤ t := by linarith
  have hzero (c : ℝ) (hc : c ≤ 3) : stopLoss c t = 0 := by
    simp [stopLoss, max_eq_right (sub_nonpos.mpr (hc.trans ht))]
  have he : stopLossInterval 2 4 t = stopLossInterval 3 4 t := by
    unfold stopLossInterval
    rw [hzero 2 (by norm_num), hzero 3 le_rfl]
  -- Induct on the path orders before substituting the dependently typed graph expression.
  suffices H : ∀ (P : ℕ → ℝ) (c : ℝ),
      (∀ a b, P (a+b) - P a - P b ≤ c) →
      (∀ a b, 1 ≤ a → 1 ≤ b → P (a+b+1) - P a - P b ≤ c) →
      P (1+l.sum) - (l.map P).sum ≤ ((l.length : ℝ)-1) * c by
    have h := H (fun n => adjStopLoss (pathGraph n) t) (2 * stopLossInterval 3 4 t)
      (fun a b => adjStopLoss_path_splice_of_three_le a b ht)
      (fun a b ha hb => he ▸ adjStopLoss_path_insert_center a b ha hb ht₀)
    rw [he]
    convert h using 1
    ring
  induction l with
  | nil => simp at h₂
  | cons a l ih =>
    intro P c hs hi
    cases l with
    | nil => simp at h₂
    | cons b l =>
      cases l with
      | nil =>
        have h := hi a b (hl a (by simp)) (hl b (by simp))
        simpa [Nat.add_comm 1, sub_sub, show (2 : ℝ) - 1 = 1 by norm_num] using h
      | cons z l =>
        have hh := ih (fun n hn => hl n (List.mem_cons_of_mem a hn)) (by simp) P c hs hi
        have hstep := hs a (1+(b::z::l).sum)
        rw [show a + (1+(b::z::l).sum) = 1 + (a+(b::z::l).sum) by omega] at hstep
        simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons] at hh hstep ⊢
        nlinarith only [hh,hstep]

private theorem pathCount_splice_le_one (a b : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 4) :
    pathCount (a+b) u - pathCount a u - pathCount b u ≤ 1 := by
  have h := path_count_splice a b hu hu'
  have h' : pathCount (a+b) u ≤ pathCount a u + pathCount b u + 1 := by
    unfold pathCount
    exact_mod_cast h
  linarith only [h']

/-- A moment bound for splicing two paths of order at least two, valid even
outside the range where it implies the sharp splice constant. -/
theorem adjStopLoss_path_splice_moment (a b : ℕ) (ha₂ : 2 ≤ a) (hb₂ : 2 ≤ b)
    {t : ℝ} (ht : 0 ≤ t) (ht₄ : t ≤ 4) :
    adjStopLoss (pathGraph (a+b)) t - adjStopLoss (pathGraph a) t - adjStopLoss (pathGraph b) t ≤
      2 * (5 - 2*t + t^2) := by
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  let d (u : ℝ) := pathCount (a+b) u - pathCount a u - pathCount b u
  let w (u : ℝ) := 2*(u-t)
  have hw : Continuous w := continuous_const.mul (continuous_id.sub continuous_const)
  have hint (g : ℝ → ℝ) (hg : Continuous g) (l h : ℝ) :
      IntervalIntegrable (fun u => d u*g u) volume l h := by
    simp only [d, sub_mul]
    exact ((pathCount_mul_integrable (a+b) (hg.intervalIntegrable _ _)).sub
      (pathCount_mul_integrable a (hg.intervalIntegrable _ _))).sub
      (pathCount_mul_integrable b (hg.intervalIntegrable _ _))
  have hlin (g : ℝ → ℝ) (hg : Continuous g) (l h : ℝ) :
      (∫ u in l..h, d u*g u) = (∫ u in l..h, pathCount (a+b) u*g u) -
        (∫ u in l..h, pathCount a u*g u) - ∫ u in l..h, pathCount b u*g u := by
    have hi (n : ℕ) := pathCount_mul_integrable n (hg.intervalIntegrable l h)
    simp only [d, sub_mul]
    rw [intervalIntegral.integral_sub ((hi _).sub (hi _)) (hi _), intervalIntegral.integral_sub (hi _) (hi _)]
  have hmass : (∫ u in (0:ℝ)..4, d u) = 1 := by
    have h := hlin (fun _ => 1) continuous_const 0 4
    rw [integral_count_constant, integral_count_constant, integral_count_constant] at h
    simp only [mul_one] at h
    rw [h, Nat.cast_sub (by omega : 1 ≤ a+b), Nat.cast_sub ha, Nat.cast_sub hb,
      Nat.cast_add, Nat.cast_one]
    ring
  have hF (n : ℕ) (hn : 2 ≤ n) :
      (∫ u in (0:ℝ)..4, pathCount n u * (2*u)) = (6*(n:ℝ)-10)/2 := by
    have hs := count_sum_integral n (t := 0) (by norm_num)
    have h := adjStopLoss_pathGraph_formula n (t := 0) (by norm_num)
    have hh : adjStopLoss (pathGraph n) 0 = 6*(n:ℝ)-10 := by
      rw [adjStopLoss_zero]
      exact path_energy_four hn
    simp only [sub_zero] at hs
    linarith only [hs,h,hh]
  have htwice : Continuous (fun u : ℝ => 2*u) := continuous_const.mul continuous_id
  have hfirst : (∫ u in (0:ℝ)..4, d u * (2*u)) = 5 := by
    rw [hlin _ htwice, hF _ (by omega), hF _ (by omega), hF _ (by omega), Nat.cast_add]
    ring
  have htot : (∫ u in (0:ℝ)..4, d u*w u) = 5 - 2*t := by
    have he : (fun u => d u*w u) = fun u => d u*(2*u) - (2*t)*d u := by
      funext u
      unfold w
      ring
    have hdi : IntervalIntegrable d volume 0 4 := by
      simpa only [mul_one] using hint (fun _ => 1) continuous_const 0 4
    rw [he, intervalIntegral.integral_sub (hint _ htwice _ _) (hdi.const_mul _),
      intervalIntegral.integral_const_mul, hfirst, hmass, mul_one]
  have hlo := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) ht
    (hw.intervalIntegrable 0 t) (hint _ hw 0 t) (fun u hu => by
      have h := pathCount_splice_le_one a b hu.1 (hu.2.le.trans ht₄)
      have hw' : w u ≤ 0 := by unfold w; linarith only [hu.2]
      simpa only [one_mul] using mul_le_mul_of_nonpos_right h hw')
  have hbase : (∫ u in (0:ℝ)..t, w u) = -t^2 := by
    have hd (u : ℝ) : HasDerivAt (fun x : ℝ => (x-t)^2) (w u) u := by
      have h := ((hasDerivAt_id u).sub_const t).pow 2
      change HasDerivAt (fun x : ℝ => (x-t)^2) (2*(u-t)^1*1) u at h
      simpa only [w,pow_one,mul_one] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hw.intervalIntegrable 0 t)]
    ring
  rw [hbase] at hlo
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint _ hw 0 t) (hint _ hw t 4)
  rw [htot] at hsplit
  have hhi : (∫ u in t..4, d u*w u) ≤ 5-2*t+t^2 := by linarith only [hlo,hsplit]
  rw [hlin _ hw] at hhi
  dsimp [w] at hhi
  rw [count_sum_integral _ ht₄, count_sum_integral _ ht₄, count_sum_integral _ ht₄] at hhi
  rw [adjStopLoss_pathGraph_formula _ ht, adjStopLoss_pathGraph_formula _ ht, adjStopLoss_pathGraph_formula _ ht]
  linarith only [hhi]

/-- The sharp splice estimate at thresholds up to `sqrt 2`. -/
theorem adjStopLoss_path_splice_of_sq_le_two (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {t : ℝ} (ht : 0 ≤ t) (ht₂ : t^2 ≤ 2) :
    adjStopLoss (pathGraph (a+b)) t - adjStopLoss (pathGraph a) t - adjStopLoss (pathGraph b) t ≤
      2 * stopLossInterval 3 4 t := by
  rcases eq_or_lt_of_le ha with ha₁ | ha₂
  · subst a
    have h := adjStopLoss_path_endpoint b hb ht
    rw [Nat.add_comm 1 b]
    have hz : adjStopLoss (pathGraph 1) t = 0 := by rw [adjStopLoss_pathGraph_formula 1 ht]; norm_num
    linarith only [hz,h]
  rcases eq_or_lt_of_le hb with hb₁ | hb₂
  · subst b
    have h := adjStopLoss_path_endpoint a ha ht
    have hz : adjStopLoss (pathGraph 1) t = 0 := by rw [adjStopLoss_pathGraph_formula 1 ht]; norm_num
    linarith only [hz,h]
  have ht₃ : t ≤ 3 := by nlinarith only [ht, ht₂, sq_nonneg (t-3)]
  have ht₄ : t ≤ 4 := by linarith only [ht₃]
  have h := adjStopLoss_path_splice_moment a b (by omega) (by omega) ht ht₄
  have hcost : stopLossInterval 3 4 t = 7 - 2*t := by
    unfold stopLossInterval stopLoss
    rw [max_eq_left (sub_nonneg.mpr ht₄), max_eq_left (sub_nonneg.mpr ht₃)]
    ring
  rw [hcost]
  linarith only [h,ht₂]

/-- Iterating the two-arm estimate followed by binary splicings. The same
list assembly applies to the sharp and crude edge-joining estimates. -/
theorem adjStopLoss_path_list_of_splice (l : List ℕ) (hl : ∀ n ∈ l, 1 ≤ n)
    (h₂ : 2 ≤ l.length) {t c : ℝ} (ht : 0 ≤ t)
    (hs : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      adjStopLoss (pathGraph (a+b)) t - adjStopLoss (pathGraph a) t - adjStopLoss (pathGraph b) t ≤ 2*c) :
    adjStopLoss (pathGraph (1+l.sum)) t - (l.map fun n => adjStopLoss (pathGraph n) t).sum ≤
      2 * (stopLossInterval 2 4 t + ((l.length : ℝ)-2)*c) := by
  suffices H : ∀ (P : ℕ → ℝ) (k cost : ℝ),
      (∀ a b, 1 ≤ a → 1 ≤ b → P (a+b) - P a - P b ≤ 2*cost) →
      (∀ a b, 1 ≤ a → 1 ≤ b → P (a+b+1) - P a - P b ≤ 2*k) →
      P (1+l.sum) - (l.map P).sum ≤ 2*(k + ((l.length : ℝ)-2)*cost) by
    exact H (fun n => adjStopLoss (pathGraph n) t) (stopLossInterval 2 4 t) c hs
      (fun a b ha hb => adjStopLoss_path_insert_center a b ha hb ht)
  induction l with
  | nil => simp at h₂
  | cons a l ih =>
    intro P k cost hs hi
    cases l with
    | nil => simp at h₂
    | cons b l =>
      cases l with
      | nil =>
        have h := hi a b (hl a (by simp)) (hl b (by simp))
        convert h using 1 <;> simp [Nat.add_comm 1, sub_sub]
      | cons z l =>
        have hh := ih (fun n hn => hl n (List.mem_cons_of_mem a hn)) (by simp) P k cost hs hi
        have hstep := hs a (1+(b::z::l).sum) (hl a (by simp)) (by omega)
        rw [show a + (1+(b::z::l).sum) = 1 + (a+(b::z::l).sum) by omega] at hstep
        simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons] at hh hstep ⊢
        nlinarith only [hh,hstep]

/-- The middle-threshold splice bound also holds if one path is a singleton. -/
theorem adjStopLoss_path_splice_moment_pos (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : 4/3 ≤ t) (ht₂ : t ≤ 11/6) :
    adjStopLoss (pathGraph (a+b)) t - adjStopLoss (pathGraph a) t - adjStopLoss (pathGraph b) t ≤
      2 * (5 - 2*t + t^2) := by
  have htpos : 0 < t := by linarith only [ht₁]
  -- For singleton splices, the endpoint sixth moment improves the crude interval cost.
  have hsingle (n : ℕ) (hn : 1 ≤ n) :
      adjStopLoss (pathGraph (n+1)) t - adjStopLoss (pathGraph n) t ≤ 2*(5-2*t+t^2) := by
    have h4 : t ≤ 4 := by linarith only [ht₂]
    have hmajor (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 4) : max (u-t) 0 ≤ u^2/(4*t) := by
      refine max_le ?_ (div_nonneg (sq_nonneg _) (by positivity))
      exact (le_div_iff₀ (by positivity)).2 (by nlinarith only [sq_nonneg (u-2*t)])
    have hmaj (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 4) : max (u-t) 0 ≤ (1/(4*t))*u^2 := by
      convert hmajor u hu using 1; ring
    have he := adjStopLoss_path_endpoint_le_of_power_majorant n 2 ht h4
      (show 0 ≤ (1:ℝ)/(4*t) by positivity) hmaj
    norm_num [Nat.choose] at he
    have hp : (10/3)/t ≤ 2*(5-2*t+t^2) := by
      have hlow : 10/3 ≤ (8:ℝ)*t := by linarith only [ht₁]
      exact (div_le_iff₀ (show 0 < t by linarith only [ht₁])).2
        (by nlinarith only [hlow, mul_nonneg ht (sq_nonneg (t-1))])
    have hh : 4 * (t⁻¹ * (1/4)) * (10/3) = (10/3)/t := by rw [div_eq_mul_inv]; ring
    rw [hh] at he
    linarith only [he,hp]
  rcases eq_or_lt_of_le ha with ha₁ | ha₂
  · subst a
    rw [Nat.add_comm 1 b]
    have hz : adjStopLoss (pathGraph 1) t = 0 := by rw [adjStopLoss_pathGraph_formula 1 ht]; norm_num
    linarith only [hsingle b hb,hz]
  rcases eq_or_lt_of_le hb with hb₁ | hb₂
  · subst b
    have hz : adjStopLoss (pathGraph 1) t = 0 := by rw [adjStopLoss_pathGraph_formula 1 ht]; norm_num
    linarith only [hsingle a ha,hz]
  exact adjStopLoss_path_splice_moment a b (by omega) (by omega) ht (by linarith only [ht₂])

/-- The cost of the two-arm construction with one further singleton arm.
The singleton can be appended at an endpoint, so no sharp binary splice is needed. -/
theorem adjStopLoss_path_three_arms_with_singleton (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    adjStopLoss (pathGraph (1+(a+b+1))) t - adjStopLoss (pathGraph a) t -
        adjStopLoss (pathGraph b) t ≤
      2 * (stopLossInterval 2 4 t + stopLossInterval 3 4 t) := by
  have hp := adjStopLoss_path_insert_center a b ha hb ht
  have he := adjStopLoss_path_endpoint (a+b+1) (by omega) ht
  rw [Nat.add_comm (a+b+1) 1] at he
  linarith only [hp,he]

/-- A three-arm cost with a singleton, written independently of arm ordering. -/
theorem adjStopLoss_path_list_three_with_singleton (l : List ℕ) (h₃ : l.length = 3)
    (hl : ∀ n ∈ l, 1 ≤ n) (h₁ : 1 ∈ l) {t : ℝ} (ht : 0 ≤ t) :
    adjStopLoss (pathGraph (1+l.sum)) t - (l.map fun n => adjStopLoss (pathGraph n) t).sum ≤
      2 * (stopLossInterval 2 4 t + stopLossInterval 3 4 t) := by
  have hp := List.perm_cons_erase h₁
  have hlen := hp.length_eq
  have hlen₂ : (l.erase 1).length = 2 := by simp only [List.length_cons] at hlen; omega
  have hshape : ∀ xs : List ℕ, xs.length = 2 → ∃ a b, xs = [a,b] := by
    intro xs h
    cases xs with
    | nil => simp at h
    | cons a xs =>
      have hh : xs.length = 1 := by simp only [List.length_cons] at h; omega
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hh
      exact ⟨a,b,rfl⟩
  obtain ⟨a,b,hab⟩ := hshape _ hlen₂
  rw [hab] at hp
  have ha : 1 ≤ a := hl a (hp.mem_iff.mpr (by simp))
  have hb : 1 ≤ b := hl b (hp.mem_iff.mpr (by simp))
  have hsum := hp.sum_eq
  have hspec := (hp.map (fun n => adjStopLoss (pathGraph n) t)).sum_eq
  rw [hsum,hspec]
  have hz : adjStopLoss (pathGraph 1) t = 0 := by rw [adjStopLoss_pathGraph_formula 1 ht]; norm_num
  simp only [List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,add_zero,Nat.add_zero,hz,zero_add]
  change adjStopLoss (pathGraph (1+(1+(a+b)))) t -
    (adjStopLoss (pathGraph a) t + adjStopLoss (pathGraph b) t) ≤ _
  rw [show 1+(1+(a+b))=1+(a+b+1) by omega]
  linarith only [adjStopLoss_path_three_arms_with_singleton a b ha hb ht]

/-- The path deficit needed at the borderline `d = q+1`. At degree four,
a singleton component substitutes for one unit of local leverage. -/
theorem adjStopLoss_path_list_borderline (l : List ℕ) (hl : ∀ n ∈ l, 1 ≤ n)
    (d : ℕ) (hd : l.length+1 = d) (hd₃ : 3 ≤ d) {t γ : ℝ} (ht : 0 ≤ t)
    (hγ : 3 ≤ γ) (hfour : d = 4 → 4 ≤ γ ∨ 1 ∈ l) :
    adjStopLoss (pathGraph (1+l.sum)) t - (l.map fun n => adjStopLoss (pathGraph n) t).sum ≤
      2 * stopLossInterval (γ/(d : ℝ)) (γ/(d : ℝ)+(d : ℝ)) t := by
  have hd₀ : (0:ℝ) < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h₂ : 2 ≤ l.length := by omega
  have hcast : (l.length:ℝ) + 1 = (d:ℝ) := by exact_mod_cast hd
  have htransfer (g : ℝ) (hg : g ≤ γ) :
      stopLossInterval (g/(d:ℝ)) ((d:ℝ)+g/(d:ℝ)) t ≤
        stopLossInterval (γ/(d:ℝ)) (γ/(d:ℝ)+(d:ℝ)) t := by
    rw [add_comm (d:ℝ)]
    exact stopLossInterval_translate (div_le_div_of_nonneg_right hg hd₀.le) hd₀.le
  have hlenR : (l.length:ℝ)-2 = (d:ℝ)-3 := by linarith only [hcast]
  have hsharp := (stopLossInterval_domination_sharp hd₃ t).trans (htransfer 3 hγ)
  by_cases hlo : t ≤ 4/3
  · have hsq : t^2 ≤ 2 := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hlo), hlo]
    have h := adjStopLoss_path_list_of_splice l hl h₂ ht
      (fun a b ha hb => adjStopLoss_path_splice_of_sq_le_two a b ha hb ht hsq)
    rw [hlenR] at h
    linarith only [h,hsharp]
  by_cases hd₄ : 4 ≤ d
  · by_cases hx : d = 4 ∧ 1 ∈ l
    · have hp := adjStopLoss_path_list_three_with_singleton l (by omega) hl hx.2 ht
      have hh : (d:ℝ)-3 = 1 := by norm_num [hx.1]
      rw [hh, one_mul] at hsharp
      linarith only [hp,hsharp]
    · have hg : (if d = 4 then 4 else 3 : ℝ) ≤ γ := by
        split
        next h => exact (hfour h).resolve_right (fun hm => hx ⟨h,hm⟩)
        next _ => exact hγ
      have hs := (stopLossInterval_borderline hd₄ t (le_of_not_ge hlo)).trans (htransfer _ hg)
      let c := if t ≤ 11/6 then 5-2*t+t^2 else stopLoss 4 t
      have hp := adjStopLoss_path_list_of_splice l hl h₂ (c := c) ht (fun a b ha hb => by
        by_cases hm : t ≤ 11/6
        · simpa [c,hm] using adjStopLoss_path_splice_moment_pos a b ha hb ht (le_of_not_ge hlo) hm
        · simpa [c,hm] using adjStopLoss_path_splice_le_top a b ht)
      change stopLossInterval 2 4 t + ((d:ℝ)-3)*c ≤ _ at hs
      rw [hlenR] at hp
      linarith only [hp,hs]
  · have hd' : d = 3 := by omega
    have hq : (l.length:ℝ)-2 = 0 := by simp only [hd', Nat.cast_ofNat] at hcast; linarith only [hcast]
    have hz : (d:ℝ)-3 = 0 := by simp [hd']
    have hp := adjStopLoss_path_list_of_splice l hl h₂ ht (fun a b _ _ => adjStopLoss_path_splice_le_top a b ht)
    rw [hq,zero_mul,add_zero] at hp
    rw [hz,zero_mul,add_zero] at hsharp
    linarith only [hp,hsharp]

end PathEnergy
