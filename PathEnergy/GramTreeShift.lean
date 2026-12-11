module

public import PathEnergy.GramGluing
public import PathEnergy.DeterminantSpectrum
import Mathlib.Tactic

/-! Transport the feedback comparison to the Gram matrices of the two
endpoint attachments. -/

public noncomputable section
open Matrix
open scoped BigOperators

namespace PathEnergy

/-- The Gram matrices obtained by attaching the same piece at two vertices of
another piece have ordered stop-loss sums when the difference of their resolvent
entries is the specified two-coordinate minor. -/
theorem gram_attachment_stopLoss {I L J R K : Type*}
    [Fintype I] [Fintype L] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq I] [DecidableEq L] [DecidableEq J] [DecidableEq R] [DecidableEq K]
    (X : Matrix I L ℝ) (Y : Matrix J R ℝ) (N : Matrix K K ℝ) (hN : N.PosSemidef)
    (b : L → ℝ) (i₀ i₁ : J) (k₀ k₁ : K)
    (he : ∀ x > (0:ℝ),
      let C := (1 : Matrix J J ℝ) + x • (Y * Yᵀ)
      let S := ((1 : Matrix K K ℝ) + x • N)⁻¹
      C⁻¹ i₁ i₁ - C⁻¹ i₀ i₀ = x * (S k₀ k₀ * S k₁ k₁ - S k₀ k₁ * S k₁ k₀))
    (t : ℝ) (ht : 0 ≤ t) :
    let B (i : J) := fromBlocks X (0 : Matrix I R ℝ) (vecMulVec (Pi.single i 1) b) Y
    (∑ k, stopLoss ((gram_real_psd (B i₁)).isHermitian.eigenvalues k) t) ≤
      ∑ k, stopLoss ((gram_real_psd (B i₀)).isHermitian.eigenvalues k) t := by
  let G := Xᵀ * X
  let P := Y * Yᵀ
  let hG := gram_real_psd X
  have hP : P.PosSemidef := by simpa only [P, transpose_transpose] using gram_real_psd Yᵀ
  let a := hG.isHermitian.eigenvalues
  let q := hP.isHermitian.eigenvalues
  let b' := (star (hG.isHermitian.eigenvectorUnitary : Matrix L L ℝ)) *ᵥ b
  let e (i : J) (j : J) := (hP.isHermitian.eigenvectorUnitary : Matrix J J ℝ) i j
  let B (i : J) := fromBlocks X (0 : Matrix I R ℝ) (vecMulVec (Pi.single i 1) b) Y
  let E (z : ℝ) (j : J ⊕ J) := Sum.elim (fun j => Real.sqrt (1-z)*e i₀ j)
    (fun j => Real.sqrt z*e i₁ j) j
  let Z (z : ℝ) := feedbackMatrix a b' (Sum.elim q q) (E z)
  have hq : ∀ j : J ⊕ J, 0 ≤ Sum.elim q q j := by
    intro j
    cases j <;> exact hP.eigenvalues_nonneg _
  let hZ (z : ℝ) := (feedbackMatrix_det a b' (Sum.elim q q) (E z)
    hG.eigenvalues_nonneg hq).1.isHermitian
  obtain ⟨w, hw, hminor⟩ := stieltjes_resolvent_two_coordinates N hN k₀ k₁
  have hdiag (i : J) (x : ℝ) (hx : 0 ≤ x) :
      ((1 : Matrix J J ℝ) + x • P)⁻¹ i i = ∑ j, (e i j)^2 / (1+x*q j) := by
    simpa only [e, q, pow_two] using stieltjes_resolvent_entry P hP hx i i
  have hc (x : ℝ) (hx : 0 ≤ x) :
      b ⬝ᵥ (((1 : Matrix L L ℝ) + x • G)⁻¹ *ᵥ b) = ∑ j, (b' j)^2/(1+x*a j) :=
    resolvent_quadratic_eq_spectral_sum G hG b hx
  have hdiff (x : ℝ) (hx : 0 < x) :
      (∑ j, (e i₁ j)^2/(1+x*q j)) - (∑ j, (e i₀ j)^2/(1+x*q j)) =
        x * ∑ l, ∑ k, w l k / ((1+x*hN.isHermitian.eigenvalues l)*(1+x*hN.isHermitian.eigenvalues k)) := by
    rw [← hdiag i₁ x hx.le, ← hdiag i₀ x hx.le, he x hx, hminor x hx.le]
  have hstop := feedback_stopLoss_endpoints a b' q (e i₀) (e i₁) hN.isHermitian.eigenvalues w
    hG.eigenvalues_nonneg hP.eigenvalues_nonneg hN.eigenvalues_nonneg hw hdiff t
  change (∑ k, stopLoss ((hZ 1).eigenvalues k) t) ≤ ∑ k, stopLoss ((hZ 0).eigenvalues k) t at hstop
  have hdet (z : ℝ) (i : J) (hE : ∀ x : ℝ,
      (∑ j, (E z j)^2/(1+x*Sum.elim q q j)) = ∑ j, (e i j)^2/(1+x*q j))
      (x : ℝ) (hx : 0 < x) : (1+x • Z z).det =
        (1+x • ((B i)ᵀ * B i)).det * (1+x • P).det := by
    rw [(feedbackMatrix_det a b' (Sum.elim q q) (E z) hG.eigenvalues_nonneg hq).2 x hx.le,
      hE, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [show (∏ j, (1+x*a j)) = (1+x • G).det from (det_one_add_smul_eq_eigenvalue_prod G hG.isHermitian x).symm,
      show (∏ j, (1+x*q j)) = (1+x • P).det from (det_one_add_smul_eq_eigenvalue_prod P hP.isHermitian x).symm,
      ← hc x hx.le, ← hdiag i x hx.le, ← det_shift_gram_eq (B i) x]
    have hj (M : Matrix J J ℝ) : (Pi.single i (1:ℝ)) ⬝ᵥ (M *ᵥ Pi.single i 1) = M i i := by
      simp [single_dotProduct, mulVec_single]
    have hg := det_gram_gluing X Y b (Pi.single i 1) hx.le
    change (1+x • (B i * (B i)ᵀ)).det = (1+x • G).det * (1+x • P).det *
      (1 + x * (b ⬝ᵥ (((1 : Matrix L L ℝ) + x • G)⁻¹ *ᵥ b)) *
        (Pi.single i 1 ⬝ᵥ (((1 : Matrix J J ℝ) + x • P)⁻¹ *ᵥ Pi.single i 1))) at hg
    rw [hg, hj]
    change (1+x • G).det * ((1+x • P).det * (1+x • P).det) * _ = _
    ring
  have h₀ := hdet 0 i₀ (by intro x; simp [E, Fintype.sum_sum_type])
  have h₁ := hdet 1 i₁ (by intro x; simp [E, Fintype.sum_sum_type])
  exact spectral_sum_le_of_padded_shifted_det ((B i₁)ᵀ * B i₁) ((B i₀)ᵀ * B i₀) P
    (Z 1) (Z 0) (gram_real_psd (B i₁)).isHermitian (gram_real_psd (B i₀)).isHermitian
    hP.isHermitian (hZ 1) (hZ 0) (fun u => stopLoss u t)
    (by simp [stopLoss, max_eq_right (neg_nonpos.mpr ht)]) h₁ h₀ hstop

end PathEnergy
