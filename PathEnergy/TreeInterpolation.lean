module

public import PathEnergy.TreeFeedback
public import PathEnergy.TreeSpectralMonotonicity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Stop-loss monotonicity for the finite matrix interpolation used by the
one-branch shift. The graph-to-determinant identities are separate. -/

public noncomputable section

open Matrix Set Filter
open scoped BigOperators Topology

namespace PathEnergy

private theorem sort_three_factors (a b c x : ℝ) :
    let l := min a (min b c)
    let h := max a (max b c)
    let m := max (min a b) (min (max a b) c)
    (1+x*l)*(1+x*m)*(1+x*h) = (1+x*a)*(1+x*b)*(1+x*c) := by
  dsimp only
  rcases le_total a b with hab | hab <;> rcases le_total a c with hac | hac <;>
    rcases le_total b c with hbc | hbc <;>
    simp only [min_def, max_def] <;> grind

private theorem sorted_three_order (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let l := min a (min b c)
    let h := max a (max b c)
    let m := max (min a b) (min (max a b) c)
    0 ≤ l ∧ l ≤ m ∧ m ≤ h := by
  exact ⟨le_min ha (le_min hb hc), (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))).trans (le_max_left _ _),
    max_le ((min_le_left _ _).trans (le_max_left _ _))
      ((min_le_left _ _).trans (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))))⟩

/-- Stop-loss comparison for a feedback interpolation. The input `he` is the
path deletion identity in resolvent form, not any spectral comparison. -/
theorem feedback_stopLoss_endpoints {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] [DecidableEq J]
    (a b : I → ℝ) (q e₀ e₁ : J → ℝ) (r : L → ℝ) (v : L → L → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hq : ∀ j, 0 ≤ q j) (hr : ∀ l, 0 ≤ r l) (hv : ∀ l k, 0 ≤ v l k)
    (he : ∀ x > 0, (∑ j, (e₁ j)^2/(1+x*q j)) - (∑ j, (e₀ j)^2/(1+x*q j)) =
      x * ∑ l, ∑ k, v l k / ((1+x*r l)*(1+x*r k))) (t : ℝ) :
    let e (z : ℝ) (j : J ⊕ J) := Sum.elim (fun j => Real.sqrt (1-z)*e₀ j) (fun j => Real.sqrt z*e₁ j) j
    let K (z : ℝ) := feedbackMatrix a b (Sum.elim q q) (e z)
    let hK (z : ℝ) := (feedbackMatrix_det a b (Sum.elim q q) (e z) ha (fun j => by cases j <;> exact hq _)).1.isHermitian
    (∑ i, stopLoss ((hK 1).eigenvalues i) t) ≤ ∑ i, stopLoss ((hK 0).eigenvalues i) t := by
  classical
  let e (z : ℝ) (j : J ⊕ J) := Sum.elim (fun j => Real.sqrt (1-z)*e₀ j) (fun j => Real.sqrt z*e₁ j) j
  let Q := Sum.elim q q
  have hQ (j : J ⊕ J) : 0 ≤ Q j := by cases j <;> exact hq _
  let K (z : ℝ) := feedbackMatrix a b Q (e z)
  let hK (z : ℝ) := (feedbackMatrix_det a b Q (e z) ha hQ).1
  let H (x : ℝ) := (∏ i, (1+x*a i)) * (∏ j, (1+x*Q j))
  let C (x : ℝ) := ∑ i, (b i)^2/(1+x*a i)
  let E (f : J → ℝ) (x : ℝ) := ∑ j, (f j)^2/(1+x*q j)
  let Dz (z x : ℝ) := ∑ j, (e z j)^2/(1+x*Q j)
  have hec (j : J ⊕ J) : Continuous (fun z => e z j) := by
    cases j <;> simp only [e, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hed (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) (j : J ⊕ J) :
      DifferentiableAt ℝ (fun y => e y j) z := by
    cases j with
    | inl i =>
      exact (((Real.hasDerivAt_sqrt (sub_ne_zero.mpr hz.2.ne')).comp z
        ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z))).mul_const (e₀ i)).differentiableAt
    | inr i => exact ((Real.hasDerivAt_sqrt hz.1.ne').mul_const (e₁ i)).differentiableAt
  have hEntry (i j : I ⊕ (J ⊕ J)) :
      K = fun z => feedbackMatrix a b Q (e z) := rfl
  have hc (i j : I ⊕ (J ⊕ J)) : Continuous (fun z => K z i j) := by
    simp only [K, feedbackMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    cases i <;> cases j <;>
      simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.of_apply] <;> fun_prop
  have hd (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) (i j : I ⊕ (J ⊕ J)) :
      DifferentiableAt ℝ (fun y => K y i j) z := by
    have he' (j : J ⊕ J) := hed z hz j
    simp only [K, feedbackMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    cases i <;> cases j <;>
      simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.of_apply] <;> fun_prop
  have hDz (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) (x : ℝ) : Dz z x = (1-z)*E e₀ x + z*E e₁ x := by
    simp only [Dz, Fintype.sum_sum_type, e, Q, Sum.elim_inl, Sum.elim_inr, E, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;>
      rw [mul_pow, Real.sq_sqrt (by linarith [hz.1, hz.2])] <;> ring
  have hdet (z x : ℝ) (hx : 0 ≤ x) : (1+x • K z).det = H x * (1+x*C x*Dz z x) :=
    (feedbackMatrix_det a b Q (e z) ha hQ).2 x hx
  let D (z : ℝ) : Matrix (I ⊕ (J ⊕ J)) (I ⊕ (J ⊕ J)) ℝ :=
    fun i j => deriv (fun y => K y i j) z
  apply (spectral_stopLoss_antitone_of_stieltjes K (fun z => (hK z).isHermitian)
    (fun z _ => hK z) (fun z _ i j => (hc i j).continuousAt)
    D (fun z hz i j => (hd z hz i j).hasDerivAt)
    (Finset.univ : Finset ((I ⊕ (J ⊕ J)) × L × L)) ?_ t)
    (by exact ⟨le_rfl, zero_le_one⟩) (by exact ⟨zero_le_one, le_rfl⟩) zero_le_one
  intro z hz
  obtain ⟨u, w, hu, hw, hf⟩ := stieltjes_feedback_closure a b Q (e z) ha hQ
  let al (i : (I ⊕ (J ⊕ J)) × L × L) := min (u i.1) (min (r i.2.1) (r i.2.2))
  let be (i : (I ⊕ (J ⊕ J)) × L × L) :=
    max (min (u i.1) (r i.2.1)) (min (max (u i.1) (r i.2.1)) (r i.2.2))
  let ga (i : (I ⊕ (J ⊕ J)) × L × L) := max (u i.1) (max (r i.2.1) (r i.2.2))
  let we (i : (I ⊕ (J ⊕ J)) × L × L) := w i.1 * v i.2.1 i.2.2
  have ho (i : (I ⊕ (J ⊕ J)) × L × L) : 0 ≤ al i ∧ al i ≤ be i ∧ be i ≤ ga i :=
    sorted_three_order _ _ _ (hu _) (hr _) (hr _)
  refine ⟨al, be, ga, we, fun i _ => (ho i).1, fun i _ => (ho i).2.1,
    fun i _ => (ho i).2.2, fun i _ => mul_nonneg (hw _) (hv _ _), ?_⟩
  intro x hx
  have hb : ∀ᶠ y in 𝓝 z, (1+x • K y).det = H x * (1+x*C x*((1-y)*E e₀ x+y*E e₁ x)) := by
    filter_upwards [Icc_mem_nhds hz.1 hz.2] with y hy
    rw [hdet y x hx.le, hDz y hy]
  have hD' : HasDerivAt (fun y : ℝ => H x * (1+x*C x*((1-y)*E e₀ x+y*E e₁ x)))
      (H x * (x*C x*(E e₁ x-E e₀ x))) z := by
    convert ((((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)).mul_const (E e₀ x)).add
      ((hasDerivAt_id z).mul_const (E e₁ x))).const_mul (x*C x) |>.const_add 1 |>.const_mul (H x) using 1
    · funext y
      simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    · ring
  apply (hD'.congr_of_eventuallyEq hb).congr_deriv
  have hcx : 0 ≤ C x := Finset.sum_nonneg fun i _ => by have := ha i; positivity
  have hdx : 0 ≤ Dz z x := Finset.sum_nonneg fun j _ => by have := hQ j; positivity
  have hN : 1+x*C x*Dz z x ≠ 0 := by positivity
  have hs : (∑ i, we i * (x/((1+x*al i)*(1+x*be i)*(1+x*ga i)))) =
      x * (∑ i, w i/(1+x*u i)) * (∑ l, ∑ k, v l k/((1+x*r l)*(1+x*r k))) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.mul_sum (a := x), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro k _
    change w i * v l k * (x / ((1+x*al (i,l,k))*(1+x*be (i,l,k))*(1+x*ga (i,l,k)))) = _
    rw [show (1+x*al (i,l,k))*(1+x*be (i,l,k))*(1+x*ga (i,l,k)) =
      (1+x*u i)*(1+x*r l)*(1+x*r k) from sort_three_factors _ _ _ _]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  rw [hs, ← hf x hx.le, hdet z x hx.le]
  change H x * (x*C x*(E e₁ x-E e₀ x)) =
    H x * (1+x*C x*Dz z x) * x *
      (x * (C x/(1+x*C x*Dz z x)) * (∑ l, ∑ k, v l k/((1+x*r l)*(1+x*r k))))
  rw [show E e₁ x-E e₀ x = _ from he x hx]
  field_simp [hN]

end PathEnergy
