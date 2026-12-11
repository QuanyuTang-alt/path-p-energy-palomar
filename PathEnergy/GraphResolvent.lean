module

public import PathEnergy.GraphStopLoss
public import PathEnergy.Mellin
import Mathlib.Tactic

/-! The equality step in the Mellin branch of Section 7. -/

@[expose] public noncomputable section
open SimpleGraph Filter Set
open scoped Topology BigOperators

namespace PathEnergy

/-- Right-hand quadratic limit of the argument-scaled integrated resolvent. -/
theorem tendsto_resolvent_div_sq {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun x : ℝ => resolventKernel (x*u) / x^2) (𝓝[>] 0) (𝓝 (u^2/2)) := by
  have hC : ContinuousAt (fun x : ℝ => u^2 / (2*(1+x*u))) 0 := by
    exact continuousAt_const.div (by fun_prop) (by norm_num)
  have hL : Tendsto (fun x : ℝ => u^2 / (2*(1+x*u))) (𝓝[>] 0) (𝓝 (u^2/2)) := by
    have hh : ContinuousWithinAt (fun x : ℝ => u^2 / (2*(1+x*u))) (Ioi 0) 0 :=
      hC.continuousWithinAt
    have hh' := hh.tendsto
    norm_num at hh'
    exact hh'
  refine hL.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
    have hx' : 0 < x := hx
    have hp : 0 < 1+x*u := by positivity
    have he : (u^2 / (2*(1+x*u))) * x^2 = (x*u)^2 / (2*(1+x*u)) := by ring
    exact (le_div_iff₀ (sq_pos_of_pos hx')).2 (he ▸ resolventKernel_lower (mul_nonneg hx'.le hu))
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
    have hx' : 0 < x := hx
    have h := (resolventKernel_bounds (mul_nonneg hx'.le hu)).2.2
    apply (div_le_iff₀ (sq_pos_of_pos hx')).2
    convert h using 1
    ring

/-- The full squared adjacency spectrum evaluated against the integrated resolvent. -/
def adjResolvent {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : ℝ) : ℝ :=
  ∑ i, resolventKernel (x * (adjacencyEigenvalues G i)^2)

/-- The normalized graph resolvent tends to half the fourth adjacency energy. -/
theorem tendsto_adjResolvent_div_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Tendsto (fun x : ℝ => adjResolvent G x / x^2) (𝓝[>] 0)
      (𝓝 (energy G 4 / 2)) := by
  rw [energy_eq_squared_powerSum]
  have he : (4 : ℝ) / 2 = ↑(2 : ℕ) := by norm_num
  simp only [he, Real.rpow_natCast, Finset.sum_div, adjResolvent]
  exact tendsto_finsetSum _ (fun i _ => tendsto_resolvent_div_sq (sq_nonneg _))

/-- The strict analytic implication in the range `2 < p < 4`. The graph-specific
pointwise domination is a separate input, not a conclusion of this lemma. -/
theorem path_energy_compare_of_adjResolvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) {p : ℝ} (hp₀ : 2 < p) (hp₁ : p < 4)
    (h : ∀ x > 0, adjResolvent (pathGraph (Fintype.card V)) x ≤ adjResolvent G x) :
    pathEnergy (Fintype.card V) p ≤ energy G p ∧
      (energy G p = pathEnergy (Fintype.card V) p ↔
        Nonempty (G ≃g pathGraph (Fintype.card V))) := by
  let P := pathGraph (Fintype.card V)
  let u := fun i => (adjacencyEigenvalues G i)^2
  let v := fun j => (adjacencyEigenvalues P j)^2
  have hcomp := powerSum_compare_of_resolvent u v (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (α := p / 2) (by linarith) (by linarith) (by simpa only [u, v, P, adjResolvent] using h)
  have hu : energy G p = ∑ i, u i ^ (p / 2) := energy_eq_squared_powerSum G p
  have hv : pathEnergy (Fintype.card V) p = ∑ j, v j ^ (p / 2) := energy_eq_squared_powerSum P p
  refine ⟨by simpa only [← hu, ← hv] using hcomp.1, ?_, energy_eq_of_iso_path G p⟩
  intro he
  have heq (x : ℝ) (hx : 0 < x) : adjResolvent G x = adjResolvent P x := by
    apply le_antisymm _ (h x hx)
    by_contra! hlt
    have hs := hcomp.2 ⟨x, hx, hlt⟩
    rw [← hu, ← hv, he] at hs
    exact lt_irrefl _ hs
  have hlim : Tendsto (fun x : ℝ => adjResolvent G x / x^2) (𝓝[>] 0) (𝓝 (energy P 4 / 2)) := by
    apply (tendsto_adjResolvent_div_sq P).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
    exact congrArg (fun t : ℝ => t / x^2) (heq x hx).symm
  have hf := tendsto_nhds_unique (tendsto_adjResolvent_div_sq G) hlim
  apply (energy_four_eq_iff_iso_path G hG).mp
  change energy G 4 = energy P 4
  linarith

end PathEnergy
