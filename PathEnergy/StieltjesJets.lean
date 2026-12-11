module

public import PathEnergy.StieltjesDivDiff
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

/-! Finite second-jet functionals are determined by the resolvent kernel. -/

public noncomputable section

open scoped BigOperators Polynomial
open Polynomial

namespace PathEnergy

/-- Uniqueness of a partial fraction expansion with real poles of order at
most three, tested just below all the poles. -/
theorem stieltjes_jet_coefficients_zero (s : Finset ℝ) (hs : ∀ a ∈ s, 0 ≤ a)
    (b : ℝ → Fin 3 → ℝ)
    (hb : ∀ y : ℝ, y < 0 →
      (∑ a ∈ s, (b a 0 / (y-a) + b a 1 / (y-a)^2 + b a 2 / (y-a)^3)) = 0) :
    ∀ a ∈ s, b a = 0 := by
  classical
  let g (a : ℝ) : ℝ[X] := X - C a
  let r (a : ℝ) (j : Fin 3) : ℝ[X] := C (b a (Fin.rev j))
  let P : ℝ[X] := ∑ a ∈ s, ∑ j : Fin 3, r a j * g a ^ j.val * ∏ k ∈ s.erase a, g k ^ 3
  have hP : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Iio_infinite (0:ℝ)).mono
    intro y hy
    change y < 0 at hy
    change P.eval y = (0 : ℝ[X]).eval y
    have hn (a : ℝ) (ha : a ∈ s) : y-a ≠ 0 := sub_ne_zero.mpr (ne_of_lt (hy.trans_le (hs a ha)))
    have he (a : ℝ) (ha : a ∈ s) : (∏ k ∈ s, (y-k)^3) =
        (y-a)^3 * ∏ k ∈ s.erase a, (y-k)^3 := (Finset.mul_prod_erase s _ ha).symm
    have h : P.eval y = (∑ a ∈ s, (b a 0 / (y-a) + b a 1 / (y-a)^2 + b a 2 / (y-a)^3)) *
        ∏ k ∈ s, (y-k)^3 := by
      simp only [P,eval_finsetSum,eval_mul,eval_prod,eval_pow,r,g,eval_C,eval_sub,eval_X,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [he a ha]
      simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one]
      norm_num [Fin.rev]
      field_simp [hn a ha]
      <;> ring
    rw [h,hb y hy,zero_mul,eval_zero]
  have hu := Polynomial.quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique
    (s := s) (g := g) (n := fun _ => 3) (q₁ := 0) (q₂ := 0) (r₁ := r) (r₂ := fun _ _ => 0)
    (fun a _ => monic_X_sub_C a) (fun _ _ _ _ h =>
      isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)))
    (fun a _ j => by
      change (C (b a (Fin.rev j))).degree < (X-C a).degree
      rw [degree_X_sub_C]
      exact degree_C_le.trans_lt (by decide))
    (fun a _ _ => by simp [g]) (by simpa only [zero_mul,zero_add,Finset.sum_const_zero] using hP)
  intro a ha
  funext j
  have he := congrArg (fun f : Fin 3 → ℝ[X] => (f (Fin.rev j)).eval 0) (hu.2 a ha)
  simpa [r,Fin.rev_rev] using he

open scoped BigOperators in
/-- A finite linear combination of function values and two normalized derivatives. -/
@[expose] def evalJet (s : Finset ℝ) (b : ℝ → Fin 3 → ℝ) (h d dd : ℝ → ℝ) : ℝ :=
  ∑ a ∈ s, (b a 0 * h a + b a 1 * d a + b a 2 * (dd a / 2))

/-- An identity of finite jet functionals can be tested using just the
Cauchy kernel and its first two derivatives at negative parameters. -/
theorem evalJet_eq_of_cauchy (s : Finset ℝ) (hs : ∀ a ∈ s, 0 ≤ a)
    (b c : ℝ → Fin 3 → ℝ)
    (he : ∀ y < 0, evalJet s b (fun u => 1/(y-u)) (fun u => 1/(y-u)^2)
      (fun u => 2/(y-u)^3) = evalJet s c (fun u => 1/(y-u)) (fun u => 1/(y-u)^2)
      (fun u => 2/(y-u)^3)) (h d dd : ℝ → ℝ) : evalJet s b h d dd = evalJet s c h d dd := by
  have hb := stieltjes_jet_coefficients_zero s hs (fun a j => b a j - c a j) (by
    intro y hy
    have H := he y hy
    unfold evalJet at H
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at H
    convert H using 2 with a ha
    ring)
  unfold evalJet
  apply Finset.sum_congr rfl
  intro a ha
  have hh := hb a ha
  have hh' (j : Fin 3) : b a j = c a j :=
    sub_eq_zero.mp (congrFun hh j)
  simp only [hh']

private theorem evalJet_add (s : Finset ℝ) (b c : ℝ → Fin 3 → ℝ) (f d dd : ℝ → ℝ) :
    evalJet s (fun a j => b a j + c a j) f d dd =
      evalJet s b f d dd + evalJet s c f d dd := by
  simp only [evalJet, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem evalJet_smul (s : Finset ℝ) (b : ℝ → Fin 3 → ℝ) (w : ℝ) (f d dd : ℝ → ℝ) :
    evalJet s (fun a j => w * b a j) f d dd = w * evalJet s b f d dd := by
  simp only [evalJet, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem evalJet_sum {ι : Type*} (I : Finset ι) (s : Finset ℝ)
    (b : ι → ℝ → Fin 3 → ℝ) (f d dd : ℝ → ℝ) :
    evalJet s (fun a j => ∑ i ∈ I, b i a j) f d dd =
      ∑ i ∈ I, evalJet s (b i) f d dd := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [evalJet]
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    rw [evalJet_add, ih]

private noncomputable def jetAt (a : ℝ) (j : Fin 3) (x : ℝ) (k : Fin 3) : ℝ :=
  if x = a ∧ k = j then 1 else 0

private theorem evalJet_at (s : Finset ℝ) (a : ℝ) (ha : a ∈ s) (j : Fin 3) (f d dd : ℝ → ℝ) :
    evalJet s (jetAt a j) f d dd = ( ![f a, d a, dd a / 2] : Fin 3 → ℝ ) j := by
  classical
  unfold evalJet
  rw [Finset.sum_eq_single a]
  · fin_cases j <;> norm_num [jetAt]
  · intro x hx hxa
    simp [jetAt, hxa]
  · exact fun h => (h ha).elim

private noncomputable def slopeJet (a b : ℝ) : ℝ → Fin 3 → ℝ :=
  if a = b then jetAt a 1 else fun x k =>
    (b-a)⁻¹ * (jetAt b 0 x k + (-1) * jetAt a 0 x k)

private theorem evalJet_slope (s : Finset ℝ) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (f d dd : ℝ → ℝ) : evalJet s (slopeJet a b) f d dd = jetSlope f d a b := by
  classical
  by_cases h : a = b
  · simp [slopeJet, jetSlope, h, evalJet_at, hb]
  · simp only [slopeJet, jetSlope, if_neg h, evalJet_smul, evalJet_add, evalJet_at s a ha,
      evalJet_at s b hb, Matrix.cons_val_zero]
    ring

private noncomputable def secondJet (a b c : ℝ) : ℝ → Fin 3 → ℝ :=
  if a = c then jetAt a 2 else fun x k =>
    (c-a)⁻¹ * (slopeJet b c x k + (-1) * slopeJet a b x k)

private theorem evalJet_second (s : Finset ℝ) {a b c : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (f d dd : ℝ → ℝ) : evalJet s (secondJet a b c) f d dd = jetDivDiff₂ f d dd a b c := by
  classical
  by_cases h : a = c
  · simpa [secondJet, jetDivDiff₂, h] using evalJet_at s c hc 2 f d dd
  · simp only [secondJet, jetDivDiff₂, if_neg h, evalJet_smul, evalJet_add,
      evalJet_slope s ha hb, evalJet_slope s hb hc]
    ring

/-- For the stop-loss test, use one-sided jets at the kink. This avoids a
smoothing limit: the product `u * max (u-t) 0` is the maximum of zero and
`u²-tu` on the nonnegative axis, and the chosen first jet is a subgradient. -/
theorem jetDivDiff₂_positive_part_mul_nonneg (t a b c : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    0 ≤ jetDivDiff₂ (fun u => u * max (u-t) 0)
      (fun u => if u ≤ t then 0 else 2*u-t) (fun u => if u ≤ t then 0 else 2) a b c := by
  let f : ℝ → ℝ := fun u => u * max (u-t) 0
  let d : ℝ → ℝ := fun u => if u ≤ t then 0 else 2*u-t
  have hsupport (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : f u + d u * (v-u) ≤ f v := by
    by_cases hut : u ≤ t
    · simp only [f, d, ite_eq_left hut, max_eq_right (sub_nonpos.mpr hut), mul_zero, zero_add]
      simpa only [zero_mul] using mul_nonneg hv (le_max_right (v-t) (0:ℝ))
    · have huv : 0 ≤ (v-u)^2 := sq_nonneg _
      have hh : v * (v-t) ≤ f v := mul_le_mul_of_nonneg_left (le_max_left _ _) hv
      simp only [f,d,if_neg hut,max_eq_left (sub_nonneg.mpr (le_of_not_ge hut))]
      linarith only [hh, huv]
  change 0 ≤ jetDivDiff₂ f d _ a b c
  unfold jetDivDiff₂
  rcases (hab.trans hbc).eq_or_lt with h | h
  · rw [if_pos h]
    by_cases hat : a ≤ t <;> simp [hat]
  rw [ite_eq_right h.ne]
  apply div_nonneg _ (sub_nonneg.mpr h.le)
  apply sub_nonneg.mpr
  rcases hab.eq_or_lt with rfl | hab'
  · rw [jetSlope, jetSlope, if_neg h.ne, if_pos rfl, le_div_iff₀ (sub_pos.mpr h)]
    linarith only [hsupport a c ha (ha.trans h.le)]
  rcases hbc.eq_or_lt with rfl | hbc'
  · rw [jetSlope, jetSlope, if_pos rfl, if_neg hab'.ne, div_le_iff₀ (sub_pos.mpr hab')]
    linarith only [hsupport b a (ha.trans hab) ha]
  · rw [jetSlope, jetSlope, if_neg hbc'.ne, if_neg hab'.ne]
    have h1 : (f b - f a)/(b-a) ≤ d b := by
      rw [div_le_iff₀ (sub_pos.mpr hab')]
      linarith only [hsupport b a (ha.trans hab) ha]
    have h2 : d b ≤ (f c - f b)/(c-b) := by
      rw [le_div_iff₀ (sub_pos.mpr hbc')]
      linarith only [hsupport b c (ha.trans hab) (ha.trans (hab.trans hbc))]
    exact h1.trans h2

private theorem evalJet_eq_of_stieltjes (s : Finset ℝ) (hs : ∀ a ∈ s, 0 ≤ a)
    (b c : ℝ → Fin 3 → ℝ)
    (he : ∀ x > 0, evalJet s b (fun u => 1/(1+x*u)) (fun u => -x/(1+x*u)^2)
      (fun u => 2*x^2/(1+x*u)^3) = evalJet s c (fun u => 1/(1+x*u))
      (fun u => -x/(1+x*u)^2) (fun u => 2*x^2/(1+x*u)^3)) (h d dd : ℝ → ℝ) :
    evalJet s b h d dd = evalJet s c h d dd := by
  apply evalJet_eq_of_cauchy s hs b c
  intro y hy
  let x := -1/y
  have hx : 0 < x := div_pos_of_neg_of_neg (by norm_num : (-1:ℝ) < 0) hy
  have hres (a : ℝ) (ha : a ∈ s) : 1 + x*a = (y-a)/y := by
    dsimp [x]
    field_simp [hy.ne]
    ring
  have hjet (r : ℝ → Fin 3 → ℝ) :
      evalJet s r (fun u => 1/(y-u)) (fun u => 1/(y-u)^2) (fun u => 2/(y-u)^3) =
        (1/y) * evalJet s r (fun u => 1/(1+x*u)) (fun u => -x/(1+x*u)^2)
          (fun u => 2*x^2/(1+x*u)^3) := by
    simp only [evalJet, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hres a ha]
    have hn : y-a ≠ 0 := sub_ne_zero.mpr (hy.trans_le (hs a ha)).ne
    dsimp [x]
    field_simp [hy.ne, hn]
  rw [hjet b, hjet c, he x hx]

private theorem jetDivDiff₂_stieltjes_product (x a b c : ℝ) (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    jetDivDiff₂ (fun u => u * (1/(1+x*u)))
      (fun u => 1/(1+x*u) + u * (-x/(1+x*u)^2))
      (fun u => 2 * (-x/(1+x*u)^2) + u * (2*x^2/(1+x*u)^3)) a b c =
        -x / ((1+x*a)*(1+x*b)*(1+x*c)) := by
  have h (u : ℝ) (hu : 0 ≤ u) :
      1/(1+x*u) + u * (-x/(1+x*u)^2) = 1/(1+x*u)^2 ∧
      2 * (-x/(1+x*u)^2) + u * (2*x^2/(1+x*u)^3) = -2*x/(1+x*u)^3 := by
    have hn : 1+x*u ≠ 0 := by positivity
    constructor <;> field_simp [hn] <;> ring
  have ha' := h a ha
  have hb' := h b (ha.trans hab)
  have hc' := h c (ha.trans (hab.trans hbc))
  have he := jetDivDiff₂_resolvent x a b c hx ha hab hbc
  simp only [jetDivDiff₂, jetSlope, mul_one_div, ha'.1, hb'.1, hc'.1, ha'.2]
  exact he

/-- The finite atomic Stieltjes cone sign (Lemma 4.7). One and two-factor
terms are encoded by zero nodes. The identity of jets makes the sign valid
also at the exact threshold, without any smoothing or limit hypothesis. -/
theorem stieltjes_cone_positive_part_nonpos {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (a b c w : ι → ℝ) (r m : κ → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hab : ∀ i ∈ I, a i ≤ b i) (hbc : ∀ i ∈ I, b i ≤ c i)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hr : ∀ j ∈ J, 0 ≤ r j)
    (H : ∀ x > 0, (∑ j ∈ J, m j * (1 / (1+x*r j))) =
      ∑ i ∈ I, w i * (x / ((1+x*a i)*(1+x*b i)*(1+x*c i)))) (t : ℝ) :
    (∑ j ∈ J, m j * max (r j-t) 0) ≤ 0 := by
  classical
  let s := (I.image a ∪ I.image b ∪ I.image c) ∪ J.image r
  have hs : ∀ u ∈ s, 0 ≤ u := by
    intro u hu
    simp only [s, Finset.mem_union, Finset.mem_image] at hu
    rcases hu with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩
    · exact ha i hi
    · exact (ha i hi).trans (hab i hi)
    · exact (ha i hi).trans ((hab i hi).trans (hbc i hi))
    · exact hr j hj
  have haS (i : ι) (hi : i ∈ I) : a i ∈ s := by simp [s, Finset.mem_image_of_mem a hi]
  have hbS (i : ι) (hi : i ∈ I) : b i ∈ s := by simp [s, Finset.mem_image_of_mem b hi]
  have hcS (i : ι) (hi : i ∈ I) : c i ∈ s := by simp [s, Finset.mem_image_of_mem c hi]
  have hrS (j : κ) (hj : j ∈ J) : r j ∈ s := by simp [s, Finset.mem_image_of_mem r hj]
  let A (u : ℝ) (k : Fin 3) := ∑ j ∈ J, m j * jetAt (r j) 0 u k
  let B (u : ℝ) (k : Fin 3) := ∑ i ∈ I, (-w i) * secondJet (a i) (b i) (c i) u k
  let T (u : ℝ) (k : Fin 3) :=
    B u k * u + (if k = 0 then B u 1 else if k = 1 then B u 2 else 0)
  have hA (f d dd : ℝ → ℝ) : evalJet s A f d dd = ∑ j ∈ J, m j * f (r j) := by
    rw [show A = _ from rfl, evalJet_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [evalJet_smul, evalJet_at s _ (hrS j hj)]
    rfl
  have hB (f d dd : ℝ → ℝ) : evalJet s T f d dd =
      ∑ i ∈ I, (-w i) * jetDivDiff₂ (fun u => u*f u)
        (fun u => f u+u*d u) (fun u => 2*d u+u*dd u) (a i) (b i) (c i) := by
    calc
      _ = evalJet s B (fun u => u*f u) (fun u => f u+u*d u) (fun u => 2*d u+u*dd u) := by
        unfold evalJet
        apply Finset.sum_congr rfl
        intro u _
        norm_num [T]
        ring
      _ = _ := by
        rw [show B = _ from rfl, evalJet_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [evalJet_smul, evalJet_second s (haS i hi) (hbS i hi) (hcS i hi)]
  have he : ∀ f d dd, evalJet s A f d dd = evalJet s T f d dd := by
    apply evalJet_eq_of_stieltjes s hs A T
    intro x hx
    rw [hA, hB, H x hx]
    apply Finset.sum_congr rfl
    intro i hi
    rw [jetDivDiff₂_stieltjes_product x _ _ _ hx.le (ha i hi) (hab i hi) (hbc i hi)]
    ring
  let f : ℝ → ℝ := fun u => max (u-t) 0
  let d : ℝ → ℝ := fun u => if u ≤ t then 0 else 1
  have hh := he f d (fun _ => 0)
  rw [hA, hB] at hh
  change (∑ j ∈ J, m j * f (r j)) ≤ 0
  rw [hh]
  apply Finset.sum_nonpos
  intro i hi
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hw i hi))
  have h1 : (fun u => f u + u*d u) = fun u => if u ≤ t then 0 else 2*u-t := by
    funext u
    by_cases hu : u ≤ t
    · simp [f, d, hu, max_eq_right (sub_nonpos.mpr hu)]
    · simp [f, d, hu, max_eq_left (sub_nonneg.mpr (le_of_not_ge hu))]
      ring
  have h2 : (fun u => 2*d u + u*0) = fun u => if u ≤ t then 0 else 2 := by
    funext u
    by_cases hu : u ≤ t <;> simp [d, hu]
  rw [h1, h2]
  exact jetDivDiff₂_positive_part_mul_nonneg t _ _ _ (ha i hi) (hab i hi) (hbc i hi)

end PathEnergy
