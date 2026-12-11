module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Scalar inequalities used by the rank-one resolvent argument in Section 3.3. -/

@[expose] public noncomputable section

open Set
namespace PathEnergy

/-- The integrated resolvent kernel `r₁`. -/
def resolventKernel (x : ℝ) : ℝ := x - Real.log (1 + x)

/-- The integrated resolvent is nondecreasing on nonnegative arguments. -/
theorem resolventKernel_monotone : MonotoneOn resolventKernel (Ici 0) := by
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt resolventKernel (1 - (1 + x)⁻¹) x := by
    have hp : 0 < 1 + x := by positivity
    unfold resolventKernel
    have h := (hasDerivAt_id x).sub (((hasDerivAt_id x).const_add 1).log hp.ne')
    convert h using 1
    · ext t; rfl
    · simp [id, div_eq_mul_inv]
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa using hx
    exact (hd x hx'.le).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa using hx
    have hp : 0 < 1 + x := by positivity
    rw [(hd x hx'.le).deriv]
    have hh : (1 + x)⁻¹ ≤ 1 := (inv_le_one₀ hp).2 (by linarith)
    linarith

/-- Scalar path-deficit estimate used after applying the matrix determinant lemma
and bounding each endpoint diagonal entry of the resolvent from below. -/
theorem resolvent_path_deficit_bound {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) :
    q*x - Real.log (1 + x*q/(1+x)) ≤ resolventKernel ((q+1)*x) := by
  have ha : 0 < 1 + x := by positivity
  have hb : 0 < 1 + (q+1)*x := by positivity
  have hc : 1 + x*q/(1+x) = (1 + (q+1)*x)/(1+x) := by
    field_simp
    ring
  have hlog := Real.log_le_sub_one_of_pos ha
  rw [resolventKernel, hc, Real.log_div hb.ne' ha.ne']
  linarith

/-- Monotonicity of the scalar update expression in its logarithm argument.
Combining this with a resolvent bound yields the lower gain in Lemma 3.4. -/
theorem resolvent_rank_one_gain_bound {x d s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hsd : s ≤ d) :
    resolventKernel (d*x) ≤ d*x - Real.log (1+x*s) := by
  have hxs : 0 < 1 + x*s := by positivity
  have hxd : 0 < 1 + d*x := by have hd := hs.trans hsd; positivity
  have hle : 1+x*s ≤ 1+d*x := by
    rw [mul_comm d x]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsd hx) _
  exact sub_le_sub_left (Real.strictMonoOn_log.monotoneOn hxs hxd hle) _

end PathEnergy
