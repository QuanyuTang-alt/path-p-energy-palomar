module

public import PathEnergy.SpectralDifferentiation
public import PathEnergy.StieltjesJets
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! A matrix version of the tree-shift monotonicity argument. -/

public noncomputable section

open Matrix Set Filter
open scoped BigOperators Topology

namespace PathEnergy

/-- Entrywise continuity implies continuity of the symmetric stop-loss spectral sum. -/
theorem continuousAt_spectral_stopLoss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (hA : ∀ z, (A z).IsHermitian) (z t : ℝ)
    (hc : ∀ i j, ContinuousAt (fun y => A y i j) z) :
    ContinuousAt (fun y => ∑ i, stopLoss ((hA y).eigenvalues i) t) z := by
  let F := Unitary.conjStarAlgAut ℝ _ (star (hA z).eigenvectorUnitary)
  let S (y : ℝ) := ∑ i, stopLoss ((hA y).eigenvalues i) t
  let E (y : ℝ) := A y - A z
  let L (M : Matrix ι ι ℝ) := ∑ i, (2 * max ((hA z).eigenvalues i-t) 0) * (F M) i i
  have hE : Tendsto E (𝓝 z) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [E, Matrix.sub_apply, Matrix.zero_apply, sub_self] using
      (hc i j).tendsto.sub (tendsto_const_nhds (x := A z i j))
  have hL : Continuous L := by
    unfold L F
    simp only [Unitary.conjStarAlgAut_apply]
    fun_prop
  have hQ : Continuous (fun M : Matrix ι ι ℝ => (M^2).trace) := by
    simp only [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply]
    fun_prop
  have hp : Tendsto (fun y => ((E y)^2).trace) (𝓝 z) (𝓝 0) := by
    simpa [Function.comp_def] using (hQ.continuousAt (x := 0)).tendsto.comp hE
  have hbound (y : ℝ) := stopLoss_spectral_remainder (A z) (A y) (hA z) (hA y) t
  have he : Tendsto (fun y => S y - S z - L (E y)) (𝓝 z) (𝓝 0) := by
    apply squeeze_zero (fun y => (hbound y).1) (fun y => (hbound y).2) hp
  have hl : Tendsto (fun y => L (E y)) (𝓝 z) (𝓝 0) := by
    simpa [L, Function.comp_def] using (hL.continuousAt (x := 0)).tendsto.comp hE
  unfold ContinuousAt
  simpa only [sub_add_cancel, sub_add_cancel, zero_add] using (he.add hl).add
    (tendsto_const_nhds (x := S z))

/-- If the normalized derivative of the shifted determinant is `x²` times
an element of the three-factor Stieltjes cone, the spectral stop-loss sum
is antitone. The spectral weights are diagonal entries of the derivative
matrix, not derivatives of selected eigenvalue branches. -/
theorem spectral_stopLoss_antitone_of_stieltjes {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (hA : ∀ z, (A z).IsHermitian)
    (hpsd : ∀ z ∈ Ioo (0:ℝ) 1, (A z).PosSemidef)
    (hc : ∀ z ∈ Icc (0:ℝ) 1, ∀ i j, ContinuousAt (fun y => A y i j) z)
    (D : ℝ → Matrix ι ι ℝ)
    (hd : ∀ z ∈ Ioo (0:ℝ) 1, ∀ i j, HasDerivAt (fun y => A y i j) (D z i j) z)
    (I : Finset κ)
    (H : ∀ z ∈ Ioo (0:ℝ) 1, ∃ a b c w : κ → ℝ,
      (∀ i ∈ I, 0 ≤ a i) ∧ (∀ i ∈ I, a i ≤ b i) ∧
      (∀ i ∈ I, b i ≤ c i) ∧ (∀ i ∈ I, 0 ≤ w i) ∧ ∀ x > 0,
      HasDerivAt (fun y => (1 + x • A y).det)
        ((1 + x • A z).det * x *
          ∑ i ∈ I, w i * (x / ((1+x*a i)*(1+x*b i)*(1+x*c i)))) z)
    (t : ℝ) : AntitoneOn (fun z => ∑ i, stopLoss ((hA z).eigenvalues i) t) (Icc (0:ℝ) 1) := by
  let S (y : ℝ) := ∑ i, stopLoss ((hA y).eigenvalues i) t
  let F (z : ℝ) := Unitary.conjStarAlgAut ℝ _ (star (hA z).eigenvectorUnitary)
  let L (z : ℝ) := ∑ i, (2 * max ((hA z).eigenvalues i-t) 0) * (F z (D z)) i i
  have hcS : ContinuousOn S (Icc 0 1) := fun z hz =>
    (continuousAt_spectral_stopLoss A hA z t (hc z hz)).continuousWithinAt
  have hds (z : ℝ) (hz : z ∈ Ioo 0 1) : HasDerivAt S (L z) z :=
    hasDerivAt_spectral_stopLoss A hA (D z) z t (hd z hz)
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcS
  · rw [interior_Icc]
    exact fun z hz => (hds z hz).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    rw [(hds z hz).deriv]
    obtain ⟨a, b, c, w, ha, hab, hbc, hw, H⟩ := H z hz
    let r := (hA z).eigenvalues
    let m (i : ι) := (F z (D z)) i i
    have hp := hpsd z hz
    have h1 (x : ℝ) (hx : 0 < x) :
        (∑ i, m i * (1/(1+x*r i))) =
          ∑ i ∈ I, w i * (x / ((1+x*a i)*(1+x*b i)*(1+x*c i))) := by
      have ht := (hasDerivAt_shifted_spectral_det A (D z) z x hx.le hp (hd z hz)).unique (H x hx)
      have hpos := (PosDef.one.add_posSemidef (hp.smul hx.le)).det_pos
      have he := mul_left_cancel₀ (mul_pos hpos hx).ne' ht
      simpa only [m, r, F, mul_one_div] using he
    have h := stieltjes_cone_positive_part_nonpos I Finset.univ a b c w r m
      ha hab hbc hw (fun i _ => hp.eigenvalues_nonneg i) h1 t
    calc
      L z = 2 * ∑ i, m i * max (r i-t) 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change 2 * max (r i-t) 0 * m i = 2 * (m i * max (r i-t) 0)
        ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) h

end PathEnergy
