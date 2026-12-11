module

public import PathEnergy.PathSplice
public import PathEnergy.RankOneEnvelope
public import PathEnergy.StopLossDeletion
public import PathEnergy.SunLocalMoment
import Mathlib.Tactic

/-! Path endpoint upper envelopes for the terminal comparison in Section 6. -/

public noncomputable section
open Set SimpleGraph Matrix
open scoped BigOperators

namespace PathEnergy

private theorem power_tangent (k : ℕ) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    a^k * (1+(k:ℝ)*(x/a-1)) ≤ x^k := by
  have h := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ x/a from (by norm_num : (-1:ℝ) ≤ 0).trans (div_nonneg hx ha.le)) k
  have he : a^k * (x/a)^k = x^k := by
    rw [← mul_pow, show a*(x/a) = x by field_simp [ha.ne']]
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg ha.le _)).trans_eq he

/-- A power majorant from a positive tangent point. Choosing the tangent at the
unconstrained maximizer or at the right endpoint gives the two branches. -/
theorem posPart_le_power_of_tangent (k : ℕ) {x a t : ℝ}
    (hx : 0 ≤ x) (ha : 0 < a) (hat : t ≤ a)
    (hlin : (x-a)*((k:ℝ)*(a-t)-a) ≥ 0) :
    max (x-t) 0 ≤ ((a-t)/a^k)*x^k := by
  have hp := pow_pos ha k
  have h := mul_le_mul_of_nonneg_left (power_tangent k hx ha) (sub_nonneg.mpr hat)
  apply max_le _ (mul_nonneg (div_nonneg (sub_nonneg.mpr hat) hp.le) (pow_nonneg hx _))
  have he : (a-t)*(a^k*(1+(k:ℝ)*(x/a-1))) - (x-t)*a^k =
      (a^k/a)*((x-a)*((k:ℝ)*(a-t)-a)) := by
    field_simp [ha.ne']
    ring
  have hn : 0 ≤ (a-t)*(a^k*(1+(k:ℝ)*(x/a-1))) - (x-t)*a^k := by
    rw [he]
    exact mul_nonneg (div_nonneg hp.le ha.le) hlin
  have h' : (x-t)*a^k ≤ (a-t)*x^k := (sub_nonneg.mp hn).trans h
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hp).2 h'

private theorem posPart_le_power_unconstrained (k : ℕ) (hk : 2 ≤ k) {x t : ℝ}
    (hx : 0 ≤ x) (ht : 0 < t) :
    max (x-t) 0 ≤ (((k:ℝ)-1)^(k-1)/((k:ℝ)^k*t^(k-1)))*x^k := by
  let K := (k:ℝ)
  let a := K*t/(K-1)
  have hK : 1 < K := by
    change (1:ℝ) < (k:ℝ)
    exact_mod_cast (show 1 < k by omega)
  have ha : 0 < a := by unfold a; positivity
  have hdiff : a-t = t/(K-1) := by unfold a; field_simp; ring
  have hlin : K*(a-t)-a = 0 := by rw [hdiff]; unfold a; ring
  have hh := posPart_le_power_of_tangent k hx ha (sub_nonneg.mp (hdiff ▸ div_nonneg ht.le (by linarith : 0 ≤ K-1)))
    (show 0 ≤ (x-a)*(K*(a-t)-a) by rw [hlin,mul_zero])
  have he : (a-t)/a^k = (K-1)^(k-1)/(K^k*t^(k-1)) := by
    rw [hdiff]
    unfold a
    rw [div_pow, mul_pow]
    have hp (z : ℝ) : z^k = z^(k-1)*z := by
      conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
    rw [hp t, hp (K-1)]
    field_simp [show K ≠ 0 by linarith, show K-1 ≠ 0 by linarith, ht.ne']
  rwa [he] at hh

private theorem posPart_le_power_boundary (k : ℕ) {x t : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 4) (ht : t ≤ 4)
    (hc : (k:ℝ)*(4-t) ≤ 4) : max (x-t) 0 ≤ ((4-t)/4^k)*x^k :=
  posPart_le_power_of_tangent k hx (by norm_num) ht
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx') (sub_nonpos.mpr hc))

/-- The three low-threshold upper envelopes of Lemma 6.7, with factor four
for the full squared adjacency spectral sum. -/
theorem path_endpoint_low_envelopes (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 3) :
    let d := adjStopLoss (pathGraph (n+1)) t - adjStopLoss (pathGraph n) t
    d ≤ 4*(3/2) ∧
      (0 < t → d ≤ 4*(5/(6*t))) ∧ (0 < t → d ≤ 4*(1701/(640*t^3))) := by
  have ht₄ : t ≤ 4 := ht'.trans (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h := adjStopLoss_path_endpoint_le_of_power_majorant n 1 ht ht₄ zero_le_one
      (fun u hu => by simpa only [one_mul, pow_one] using max_le (sub_le_self u ht) hu.1)
    norm_num [Nat.choose] at h ⊢
    exact h
  · intro h₀
    have h := adjStopLoss_path_endpoint_le_of_power_majorant n 2 ht ht₄
      (C := 1/(4*t)) (by positivity)
      (fun u hu => by
        have h := posPart_le_power_unconstrained 2 (by decide) hu.1 h₀
        norm_num only [Nat.reduceSub, Nat.cast_ofNat, sub_self, one_pow, pow_one, pow_succ, mul_one] at h
        convert h using 1; ring)
    norm_num [Nat.choose] at h ⊢
    convert h using 1
    field_simp [h₀.ne']
    ring
  · intro h₀
    have h := adjStopLoss_path_endpoint_le_of_power_majorant n 4 ht ht₄
      (C := 27/(256*t^3)) (by positivity)
      (fun u hu => by
        have h := posPart_le_power_unconstrained 4 (by decide) hu.1 h₀
        norm_num only [Nat.reduceSub, Nat.cast_ofNat, sub_self, one_pow, pow_one, pow_succ, mul_one] at h
        convert h using 1; ring)
    norm_num [Nat.choose] at h ⊢
    convert h using 1
    field_simp [h₀.ne']
    ring

/-- The high-threshold upper envelope on the first subinterval of Lemma 6.7. -/
theorem path_endpoint_high_envelope_first (n : ℕ) {t : ℝ} (ht : 3 ≤ t) (ht' : t ≤ 4) :
    adjStopLoss (pathGraph (n+1)) t - adjStopLoss (pathGraph n) t ≤
      4 * (ScalarCertificate.c19*(18^18/19^19)/t^18) := by
  have ht₀ : 0 < t := by linarith
  have h := adjStopLoss_path_endpoint_le_of_power_majorant n 19 ht₀.le ht'
    (C := 18^18/(19^19*t^18)) (by positivity) (fun u hu => by
      have hs := posPart_le_power_unconstrained 19 (by decide) hu.1 ht₀
      simpa only [Nat.reduceSub, Nat.cast_ofNat, sub_self, show (19:ℝ)-1 = 18 by norm_num] using hs)
  convert h using 1
  norm_num [ScalarCertificate.c19, show Nat.choose 40 20 = 137846528820 by decide]
  field_simp [ht₀.ne']
  norm_num

/-- The high-threshold upper envelope on the last subinterval of Lemma 6.7. -/
theorem path_endpoint_high_envelope_last (n : ℕ) {t : ℝ} (ht : 72/19 ≤ t) (ht' : t ≤ 4) :
    adjStopLoss (pathGraph (n+1)) t - adjStopLoss (pathGraph n) t ≤
      4 * (ScalarCertificate.c19*(4-t)/4^19) := by
  have ht₀ : 0 ≤ t := by linarith
  have h := adjStopLoss_path_endpoint_le_of_power_majorant n 19 ht₀ ht'
    (C := (4-t)/4^19) (div_nonneg (sub_nonneg.mpr ht') (by positivity)) (fun u hu =>
      posPart_le_power_boundary 19 hu.1 hu.2 ht' (by norm_num; linarith))
  convert h using 1
  norm_num [ScalarCertificate.c19, show Nat.choose 40 20 = 137846528820 by decide]
  ring

/-- The degree-two, leverage-three Jensen interval already pays for the entire
path endpoint increment up to threshold three. -/
theorem path_endpoint_le_sun_average (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 3) :
    adjStopLoss (pathGraph (n+1)) t - adjStopLoss (pathGraph n) t ≤
      2 * stopLossInterval (3/2) (7/2) t := by
  obtain ⟨h₀,h₁,h₂⟩ := path_endpoint_low_envelopes n ht ht'
  obtain ⟨g₀,g₁,g₂⟩ := sun_average_envelope_ge_path t
  unfold stopLossInterval stopLoss
  rw [max_eq_left (show 0 ≤ 7/2-t by linarith)]
  by_cases h : t ≤ 3/2
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith only [h₀, g₀ ⟨ht,h⟩]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    have ht₀ : 0 < t := by linarith
    by_cases h' : t ≤ 2
    · nlinarith only [h₁ ht₀, g₁ ⟨le_of_not_ge h,h'⟩]
    · nlinarith only [h₂ ht₀, g₂ ⟨le_of_not_ge h',ht'⟩]

/-- Spectral endpoint comparison for the terminal sun update, once the Gram
matrix data have been verified. This includes the full real threshold range. -/
theorem path_endpoint_le_sun_rankOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hM : ∀ r : ℝ, (A + r • vecMulVec b b).IsHermitian)
    (hd : b ⬝ᵥ b = 2)
    (hSpec : ∀ r ∈ Icc (0:ℝ) 1, ∀ i, (hM r).eigenvalues i ∈ Icc (0:ℝ) 5)
    (hm₁ : ∀ r ∈ Icc (0:ℝ) 1, b ⬝ᵥ ((A + r • vecMulVec b b) *ᵥ b) = 3+4*r)
    (hm₅ : ∀ r ∈ Icc (0:ℝ) 1, sunFifthPoly r ≤ b ⬝ᵥ ((A + r • vecMulVec b b)^5 *ᵥ b)) :
    adjStopLoss (pathGraph (n+1)) t - adjStopLoss (pathGraph n) t ≤
      2 * ((∑ i, stopLoss ((hM 1).eigenvalues i) t) - ∑ i, stopLoss ((hM 0).eigenvalues i) t) := by
  let P := vecMulVec b b
  let F (r : ℝ) := ∑ i, stopLoss ((hM r).eigenvalues i) t
  have hA : A.IsHermitian := by simpa only [zero_smul, add_zero] using hM 0
  have hB : (A + P).IsHermitian := by simpa only [one_smul] using hM 1
  have hE₀ : hA.eigenvalues = (hM 0).eigenvalues :=
    (hA.eigenvalues_eq_eigenvalues_iff (hM 0)).mpr (by rw [zero_smul, add_zero])
  have hE₁ : hB.eigenvalues = (hM 1).eigenvalues :=
    (hB.eigenvalues_eq_eigenvalues_iff (hM 1)).mpr (by rw [one_smul])
  have hγ : b ⬝ᵥ (A *ᵥ b) = 3 := by
    simpa only [zero_smul, add_zero, mul_zero] using hm₁ 0 (by norm_num)
  have hgain := stopLoss_rankOne_gain A hA b t (by rw [hd]; norm_num) hB
  rw [hE₁, hE₀, hd, hγ] at hgain
  change stopLoss (3/2+2) t - stopLoss (3/2) t ≤ F 1 - F 0 at hgain
  rw [show (3:ℝ)/2+2=7/2 by norm_num] at hgain
  change stopLossInterval (3/2) (7/2) t ≤ F 1 - F 0 at hgain
  change _ ≤ 2*(F 1-F 0)
  by_cases ht₃ : t ≤ 3
  · linarith only [hgain, path_endpoint_le_sun_average n ht ht₃]
  by_cases ht₄ : 4 ≤ t
  · rw [adjStopLoss_pathGraph_eq_zero_of_four_le _ ht₄, adjStopLoss_pathGraph_eq_zero_of_four_le _ ht₄]
    have hz := stopLossInterval_nonneg (t := t) (by norm_num : (3:ℝ)/2 ≤ 7/2)
    linarith only [hgain,hz]
  have h₃ : 3 ≤ t := le_of_not_ge ht₃
  have h₄ : t ≤ 4 := le_of_not_ge ht₄
  have hlo := stopLoss_sun_fifth_envelope A b h₃ h₄ hM hSpec hm₁ hm₅
  change 2*sunFifthEnvelope t ≤ F 1-F 0 at hlo
  by_cases h : t ≤ 72/19
  · have hhi := path_endpoint_high_envelope_first n h₃ h₄
    linarith only [hhi,hlo,sunFifthEnvelope_ge_path_first h₃ h]
  · have hhi := path_endpoint_high_envelope_last n (le_of_not_ge h) h₄
    linarith only [hhi,hlo,sunFifthEnvelope_ge_path_last (le_of_not_ge h) h₄]

/-- The low-threshold part of support-neighbor deletion on the actual graph.
Only the local degree and leverage bound are used, not the fifth moment. -/
theorem adjStopLoss_path_le_of_delete_degree_two_of_le_three {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hb : G.IsBipartite) (v : V)
    (hd : Nat.card (G.neighborSet v) = 2) (hγ : 3 ≤ deletionLeverage G v)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 3)
    (hprev : adjStopLoss (pathGraph (Fintype.card {u : V // u ≠ v})) t ≤
      adjStopLoss (G.induce {u | u ≠ v}) t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  let n := Fintype.card {u : V // u ≠ v}
  have hpath := path_endpoint_le_sun_average n ht ht'
  rw [show n+1 = Fintype.card V from card_delete_add_one v] at hpath
  let a := deletionLeverage G v / 2
  have htr := stopLossInterval_translate (t := t)
    (show (3:ℝ)/2 ≤ a by unfold a; linarith only [hγ]) (show (0:ℝ) ≤ 2 by norm_num)
  rw [show (3:ℝ)/2+2=7/2 by norm_num] at htr
  have hgain := adjStopLoss_delete_interval G hb v 2 hd (by decide) ht
  change 2 * stopLossInterval a (a+2) t ≤ _ at hgain
  change adjStopLoss (pathGraph n) t ≤ _ at hprev
  linarith only [hpath, htr, hgain, hprev]

/-- Turn concrete row sums and a reduced-model embedding into the full
terminal endpoint comparison. The entrywise bounds are on the matrices
along the rank-one interpolation, not on their unknown spectra. -/
theorem path_endpoint_le_sun_of_local_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (n N : ℕ) (hN : 3 ≤ N) (e : Fin N ↪ ι)
    {t : ℝ} (ht : 0 ≤ t)
    (hM : ∀ r : ℝ, (A + r • vecMulVec b b).IsHermitian)
    (hd : b ⬝ᵥ b = 2) (hγ : b ⬝ᵥ (A *ᵥ b) = 3)
    (hb : ∀ i, 0 ≤ b i) (he : ∀ i, sunLocalEndpoints N i ≤ b (e i))
    (hpos : ∀ r ∈ Icc (0:ℝ) 1, (A + r • vecMulVec b b).PosSemidef)
    (hentry : ∀ r ∈ Icc (0:ℝ) 1, ∀ i j, 0 ≤ (A + r • vecMulVec b b) i j)
    (hrow : ∀ r ∈ Icc (0:ℝ) 1, ∀ i, (∑ j, (A + r • vecMulVec b b) i j) ≤ 5)
    (hlocal : ∀ r ∈ Icc (0:ℝ) 1, ∀ i j,
      sunLocalMatrix N r i j ≤ (A + r • vecMulVec b b) (e i) (e j)) :
    adjStopLoss (pathGraph (n+1)) t - adjStopLoss (pathGraph n) t ≤
      2 * ((∑ i, stopLoss ((hM 1).eigenvalues i) t) - ∑ i, stopLoss ((hM 0).eigenvalues i) t) := by
  refine path_endpoint_le_sun_rankOne A b n ht hM hd ?_ ?_ ?_
  · intro r hr i
    refine ⟨(hpos r hr).eigenvalues_nonneg i, ?_⟩
    apply le_trans (le_abs_self _)
    apply abs_eigenvalues_le_of_row_sum _ (hM r) 5 _ i
    intro j
    simpa only [abs_of_nonneg (hentry r hr j _)] using hrow r hr j
  · intro r _
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Matrix.vecMulVec_mulVec, dotProduct_smul]
    change b ⬝ᵥ (A *ᵥ b) + r * ((b ⬝ᵥ b) * (b ⬝ᵥ b)) = _
    rw [hγ,hd]
    ring
  · intro r hr
    have ha (i : Fin N) : 0 ≤ sunLocalEndpoints N i := by
      unfold sunLocalEndpoints
      split <;> norm_num
    have hA (i j : Fin N) : 0 ≤ sunLocalMatrix N r i j := by
      change 0 ≤ sunLocalTridiagonal N i j + r*(sunLocalEndpoints N i * sunLocalEndpoints N j)
      apply add_nonneg _ (mul_nonneg hr.1 (mul_nonneg (ha i) (ha j)))
      unfold sunLocalTridiagonal
      split <;> split <;> norm_num
    exact (sunLocal_fifth_moment_lower N hN hr.1).trans
      (moment_le_of_nonneg_submatrix e _ _ _ _ hA (hentry r hr) ha hb (hlocal r hr) he 5)

/-- A terminal deletion in the actual graph, using its true biadjacency Gram
matrix. The local submatrix and row-sum hypotheses are the remaining graph data. -/
theorem adjStopLoss_path_le_of_delete_sun_local {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → Prop) [DecidablePred s]
    (hcross : ∀ ⦃u w⦄, G.Adj u w → (s u ↔ ¬s w)) (v : V) (hv : s v)
    (N : ℕ) (hN : 3 ≤ N) (e : Fin N ↪ {w : V // ¬s w}) {t : ℝ} (ht : 0 ≤ t)
    (hprev : adjStopLoss (pathGraph (Fintype.card {u : V // u ≠ v})) t ≤
      adjStopLoss (G.induce {u | u ≠ v}) t) : by
    classical
    let L := {u : V // s u}
    let R := {w : V // ¬s w}
    let a : L := ⟨v,hv⟩
    let B : Matrix L R ℝ := fun u w => if G.Adj u.val w.val then 1 else 0
    let B₀ : Matrix {u : L // u ≠ a} R ℝ := fun u w => B u.val w
    let A := B₀ᵀ * B₀
    let b := B a
    exact (b ⬝ᵥ b = 2) → (b ⬝ᵥ (A *ᵥ b) = 3) →
      (∀ i, sunLocalEndpoints N i ≤ b (e i)) →
      (∀ i j, sunLocalTridiagonal N i j ≤ A (e i) (e j)) →
      (∀ i, (∑ j, (A + vecMulVec b b) i j) ≤ 5) →
      adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  classical
  let L := {u : V // s u}
  let R := {w : V // ¬s w}
  let a : L := ⟨v,hv⟩
  let B : Matrix L R ℝ := fun u w => if G.Adj u.val w.val then 1 else 0
  let B₀ : Matrix {u : L // u ≠ a} R ℝ := fun u w => B u.val w
  let A := B₀ᵀ * B₀
  let b := B a
  let M (r : ℝ) := A + r • vecMulVec b b
  change (b ⬝ᵥ b = 2) → (b ⬝ᵥ (A *ᵥ b) = 3) →
    (∀ i, sunLocalEndpoints N i ≤ b (e i)) →
    (∀ i j, sunLocalTridiagonal N i j ≤ A (e i) (e j)) →
    (∀ i, (∑ j, (A + vecMulVec b b) i j) ≤ 5) → _
  intro hd hγ he hloc hrow₀
  have hrow (i : R) : (∑ j, M 1 i j) ≤ 5 := by
    simpa only [M, one_smul] using hrow₀ i
  have hB (i : L) (j : R) : 0 ≤ B i j := by unfold B; split <;> norm_num
  have hb : ∀ j, 0 ≤ b j := hB a
  have hA (i j : R) : 0 ≤ A i j := by
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hB k.val i) (hB k.val j)
  have hM : ∀ r : ℝ, (M r).IsHermitian := fun r =>
    (gram_real_psd B₀).isHermitian.add
      ((by simpa only [star_trivial] using (posSemidef_vecMulVec_self_star b).isHermitian :
        (vecMulVec b b).IsHermitian).smul (star_trivial r))
  have hpos : ∀ r ∈ Icc (0:ℝ) 1, (M r).PosSemidef := fun r hr =>
    (gram_real_psd B₀).add ((by simpa only [star_trivial] using posSemidef_vecMulVec_self_star b :
      (vecMulVec b b).PosSemidef).smul hr.1)
  have hb₀ (i : Fin N) : 0 ≤ sunLocalEndpoints N i := by unfold sunLocalEndpoints; split <;> norm_num
  let n := Fintype.card {u : V // u ≠ v}
  have h := path_endpoint_le_sun_of_local_matrix A b n N hN e ht hM hd hγ hb he hpos
    (fun r hr i j => by
      change 0 ≤ A i j + r*(b i*b j)
      exact add_nonneg (hA i j) (mul_nonneg hr.1 (mul_nonneg (hb i) (hb j))))
    (fun r hr i => (Finset.sum_le_sum (fun j _ => by
      change A i j + r*(b i*b j) ≤ A i j + 1*(b i*b j)
      exact add_le_add_right (mul_le_mul_of_nonneg_right hr.2 (mul_nonneg (hb i) (hb j))) _)).trans (hrow i))
    (fun r hr i j => by
      change sunLocalTridiagonal N i j + r*(sunLocalEndpoints N i * sunLocalEndpoints N j) ≤
        A (e i) (e j) + r*(b (e i)*b (e j))
      exact add_le_add (hloc i j) (mul_le_mul_of_nonneg_left
        (mul_le_mul (he i) (he j) (hb₀ j) (hb (e i))) hr.1))
  have hOne : Bᵀ * B = M 1 := by
    change Bᵀ * B = A + (1:ℝ) • vecMulVec b b
    rw [one_smul]
    exact gram_eq_delete_row_add a B₀ (fun _ _ => rfl)
  have hZero : B₀ᵀ * B₀ = M 0 := by simp [M,A]
  have eqOne := ((gram_real_psd B).isHermitian.eigenvalues_eq_eigenvalues_iff (hM 1)).2
    (congrArg Matrix.charpoly hOne)
  have eqZero := ((gram_real_psd B₀).isHermitian.eigenvalues_eq_eigenvalues_iff (hM 0)).2
    (congrArg Matrix.charpoly hZero)
  obtain ⟨hg,hh⟩ := squared_adjacency_sum_delete_gram G s hcross v hv (fun x => stopLoss x t)
    (by simp [stopLoss,ht])
  change adjStopLoss G t = 2 * ∑ j, stopLoss ((gram_real_psd B).isHermitian.eigenvalues j) t at hg
  change adjStopLoss (G.induce {u | u ≠ v}) t =
    2 * ∑ j, stopLoss ((gram_real_psd B₀).isHermitian.eigenvalues j) t at hh
  rw [eqOne] at hg
  rw [eqZero] at hh
  rw [show n+1 = Fintype.card V from card_delete_add_one v] at h
  change adjStopLoss (pathGraph n) t ≤ _ at hprev
  linarith only [h,hg,hh,hprev]

/-- The hypotheses of the terminal matrix step expressed entirely as incidence
and degree data in the graph. The columns run from the loaded endpoint to
its other neighbor across the broken cycle. -/
theorem adjStopLoss_path_le_of_delete_sun_incidence {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → Prop) [DecidablePred s]
    (hc : ∀ ⦃u w⦄, G.Adj u w → (s u ↔ ¬s w)) (v : V) (hv : s v)
    (N : ℕ) (hN : 3 ≤ N) (e : Fin N ↪ {w : V // ¬s w})
    (a c : Fin N) (ha : a.val = 0) (hc' : c.val + 1 = N)
    (hvAdj : ∀ w : V, G.Adj v w ↔ w = (e a).val ∨ w = (e c).val)
    (hdegA : Nat.card (G.neighborSet (e a).val) = 3)
    (hdegC : Nat.card (G.neighborSet (e c).val) = 2)
    (hno : ∀ u : V, u ≠ v → ¬ (G.Adj u (e a).val ∧ G.Adj u (e c).val))
    (hdegLocal : ∀ i : Fin N, i.val + 1 ≠ N →
      2 ≤ Nat.card {u : G.neighborSet (e i).val // u.val ≠ v})
    (hedge : ∀ i j : Fin N, i.val + 1 = j.val →
      ∃ u : V, u ≠ v ∧ G.Adj u (e i).val ∧ G.Adj u (e j).val)
    (hrow : by classical exact ∀ i : {w : V // ¬s w},
      (∑ u : {u : V // s u}, if G.Adj u.val i.val then (G.degree u.val : ℝ) else 0) ≤ 5)
    {t : ℝ} (ht : 0 ≤ t)
    (hprev : adjStopLoss (pathGraph (Fintype.card {u : V // u ≠ v})) t ≤
      adjStopLoss (G.induce {u | u ≠ v}) t) :
    adjStopLoss (pathGraph (Fintype.card V)) t ≤ adjStopLoss G t := by
  classical
  let L := {u : V // s u}
  let R := {w : V // ¬s w}
  let z : L := ⟨v,hv⟩
  let L₀ := {u : L // u ≠ z}
  let B : Matrix L R ℝ := fun u w => if G.Adj u.val w.val then 1 else 0
  let B₀ : Matrix L₀ R ℝ := fun u w => B u.val w
  let A := B₀ᵀ * B₀
  let b := B z
  let x : R := e a
  let y : R := e c
  have hxy : x ≠ y := fun h => by
    have hh := congrArg Fin.val (e.injective h)
    omega
  have hb (i : R) : b i = if i = x ∨ i = y then 1 else 0 := by
    change (if G.Adj v i.val then (1:ℝ) else 0) = _
    rw [hvAdj]
    have hi (j : R) : i.val = j.val ↔ i = j := ⟨Subtype.ext, congrArg Subtype.val⟩
    rw [hi (e a), hi (e c)]
    by_cases hh : i = x ∨ i = y
    · have hj : i = e a ∨ i = e c := hh
      rw [ite_eq_left hj, ite_eq_left hh]
    · have hj : ¬ (i = e a ∨ i = e c) := hh
      rw [ite_eq_right hj, ite_eq_right hh]
  have hbx : b x = 1 := by simp [hb]
  have hby : b y = 1 := by simp [hb]
  have hbz (i : R) (hi : i ∉ ({x,y} : Finset R)) : b i = 0 := by simpa [hb, Finset.mem_insert,Finset.mem_singleton] using hi
  have hsum (f : R → ℝ) : (∑ i, b i*f i) = f x + f y := by
    rw [← Finset.sum_add_sum_compl ({x,y} : Finset R), Finset.sum_pair hxy, hbx,hby,one_mul,one_mul]
    rw [Finset.sum_eq_zero (fun i hi => by rw [hbz i (Finset.mem_compl.mp hi),zero_mul]),add_zero]
  have hdiag (i : R) : A i i = (Nat.card {u : G.neighborSet i.val // u.val ≠ v} : ℝ) := by
    let P (u : L₀) := G.Adj u.val.val i.val
    let E : {u : L₀ // P u} ≃ {u : G.neighborSet i.val // u.val ≠ v} :=
      { toFun := fun u => ⟨⟨u.val.val.val,u.property.symm⟩,
          fun h => u.val.property (Subtype.ext h)⟩
        invFun := fun u => ⟨⟨⟨u.val.val,(hc u.val.property.symm).mpr i.property⟩,
          fun h => u.property (congrArg (fun w : L => w.val) h)⟩,u.val.property.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    change (∑ u : L₀, B₀ u i*B₀ u i) = _
    calc
      _ = ∑ u : L₀, if P u then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        change (if P u then (1:ℝ) else 0)*(if P u then 1 else 0) = _
        split <;> norm_num
      _ = (Fintype.card {u : L₀ // P u} : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]
      _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_congr E]
  have hcount (i : R) (hi : G.Adj v i.val) :
      Nat.card {u : G.neighborSet i.val // u.val ≠ v} + 1 = Nat.card (G.neighborSet i.val) := by
    let w : G.neighborSet i.val := ⟨v,hi.symm⟩
    let e' : {u : G.neighborSet i.val // u.val ≠ v} ≃ {u : G.neighborSet i.val // u ≠ w} :=
      Equiv.subtypeEquivRight fun u => not_congr (show u.val = w.val ↔ u = w from
        ⟨fun h => Subtype.ext h, fun h => congrArg (fun q : G.neighborSet i.val => q.val) h⟩)
    rw [Nat.card_congr e', Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact card_delete_add_one w
  have hxx : A x x = 2 := by
    rw [hdiag]
    have hh := hcount x ((hvAdj _).2 (Or.inl rfl))
    change Nat.card (G.neighborSet x.val) = 3 at hdegA
    exact_mod_cast (show Nat.card {u : G.neighborSet x.val // u.val ≠ v} = 2 by omega)
  have hyy : A y y = 1 := by
    rw [hdiag]
    have hh := hcount y ((hvAdj _).2 (Or.inr rfl))
    change Nat.card (G.neighborSet y.val) = 2 at hdegC
    exact_mod_cast (show Nat.card {u : G.neighborSet y.val // u.val ≠ v} = 1 by omega)
  have hzero (i j : R) (h : ∀ u : V, u ≠ v → ¬(G.Adj u i.val ∧ G.Adj u j.val)) : A i j = 0 := by
    change (∑ u : L₀, B₀ u i*B₀ u j) = 0
    apply Finset.sum_eq_zero
    intro u _
    have hne : u.val.val ≠ v := fun eq => u.property (Subtype.ext eq)
    change (if G.Adj u.val.val i.val then (1:ℝ) else 0)*
      (if G.Adj u.val.val j.val then 1 else 0) = 0
    by_cases hi : G.Adj u.val.val i.val
    · have hj : ¬ G.Adj u.val.val j.val := fun hj => h u.val.val hne ⟨hi,hj⟩
      simp [hi,hj]
    · simp [hi]
  have hsumA (i : R) : (A *ᵥ b) i = A i x + A i y := by
    change (∑ j, A i j*b j) = _
    simp_rw [mul_comm (A i _) (b _)]
    exact hsum (A i)
  refine adjStopLoss_path_le_of_delete_sun_local G s hc v hv N hN e ht hprev ?_ ?_ ?_ ?_ ?_
  · change b ⬝ᵥ b = 2
    rw [dotProduct,hsum b,hbx,hby]
    norm_num
  · change b ⬝ᵥ (A *ᵥ b) = 3
    rw [dotProduct,hsum (A *ᵥ b),hsumA,hsumA,hxx,hyy,hzero x y hno,
      hzero y x (fun u hu h => hno u hu h.symm)]
    norm_num
  · intro i
    change sunLocalEndpoints N i ≤ b (e i)
    unfold sunLocalEndpoints
    split
    next h =>
      have hi : i = a ∨ i = c := h.imp (fun h => Fin.ext (h.trans ha.symm))
        (fun h => Fin.ext (by omega))
      rcases hi with rfl | rfl
      · exact hbx.ge
      · exact hby.ge
    next _ => rw [hb]; split <;> norm_num
  · intro i j
    change sunLocalTridiagonal N i j ≤ A (e i) (e j)
    have hB (u : L₀) (w : R) : 0 ≤ B₀ u w := by unfold B₀ B; split <;> norm_num
    have hone (i j : Fin N) (w : V) (hw : w ≠ v)
        (hwi : G.Adj w (e i).val) (hwj : G.Adj w (e j).val) : 1 ≤ A (e i) (e j) := by
      let u : L₀ := ⟨⟨w,(hc hwi).mpr (e i).property⟩,
        fun eq => hw (congrArg (fun q : L => q.val) eq)⟩
      have hh := Finset.single_le_sum (f := fun u : L₀ => B₀ u (e i)*B₀ u (e j))
        (fun k _ => mul_nonneg (hB k _) (hB k _)) (Finset.mem_univ u)
      change (if G.Adj w (e i).val then (1:ℝ) else 0)*(if G.Adj w (e j).val then 1 else 0) ≤
        A (e i) (e j) at hh
      simpa [hwi,hwj] using hh
    unfold sunLocalTridiagonal
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      by_cases hi : i.val+1=N
      · have hh : i = c := Fin.ext (by omega)
        subst i
        rw [ite_eq_left hi]
        exact hyy.ge
      · rw [ite_eq_right hi,hdiag]
        exact_mod_cast hdegLocal i hi
    · rw [ite_eq_right hij]
      by_cases h : i.val+1=j.val ∨ j.val+1=i.val
      · rw [ite_eq_left h]
        rcases h with h | h
        · obtain ⟨u,hu,hui,huj⟩ := hedge i j h
          exact hone i j u hu hui huj
        · obtain ⟨u,hu,huj,hui⟩ := hedge j i h
          exact hone i j u hu hui huj
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun u _ => mul_nonneg (hB u _) (hB u _)
  · intro i
    change (∑ j, (A + vecMulVec b b) i j) ≤ 5
    rw [← gram_eq_delete_row_add (B := B) z B₀ (fun _ _ => rfl), biadjacency_gram_row_sum G s hc i]
    exact hrow i

end PathEnergy
