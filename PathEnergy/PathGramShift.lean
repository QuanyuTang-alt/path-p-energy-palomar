module

public import PathEnergy.PathAttachmentResolvent
import Mathlib.Tactic

/-! Moving the attachment from the center of an actual path to its endpoint
can change its parity. The two Grams are compared without identifying their
row or column index types. -/

public noncomputable section
open Matrix
open scoped BigOperators

namespace PathEnergy

/-- The Gram of the path attached to a fixed rectangular matrix by one row. -/
@[expose] def pathAttachmentBiadj {I L : Type*} {n : ℕ}
    (X : Matrix I L ℝ) (b : L → ℝ) (k : Fin n) :
    Matrix (I ⊕ {u // pathSide k u}) (L ⊕ {u // ¬pathSide k u}) ℝ :=
  fromBlocks X 0 (vecMulVec (Pi.single ⟨k,rfl⟩ 1) b) (pathBiadj k)

set_option backward.isDefEq.respectTransparency false in
/-- Stop-loss comparison for a fixed bipartite core attached either at the
center or at the endpoint of the same path. There is no resolvent hypothesis. -/
theorem pathAttachment_gram_stopLoss {I L : Type*} [Fintype I] [Fintype L]
    [DecidableEq I] [DecidableEq L] (X : Matrix I L ℝ) (b : L → ℝ)
    (a d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    let n := a+d+3
    let c : Fin n := ⟨a+1, by dsimp [n]; omega⟩
    let e : Fin n := 0
    let B (k : Fin n) := pathAttachmentBiadj X b k
    (∑ i, stopLoss ((gram_real_psd (B e)).isHermitian.eigenvalues i) t) ≤
      ∑ i, stopLoss ((gram_real_psd (B c)).isHermitian.eigenvalues i) t := by
  let n := a+d+3
  let c : Fin n := ⟨a+1, by dsimp [n]; omega⟩
  let e : Fin n := 0
  let k : Fin n := ⟨a, by dsimp [n]; omega⟩
  let l : Fin n := ⟨a+2, by dsimp [n]; omega⟩
  let P (u : Fin n) := pathBiadj u * (pathBiadj u)ᵀ
  have hP (u : Fin n) : (P u).PosSemidef := by
    simpa only [P, transpose_transpose] using gram_real_psd (pathBiadj u)ᵀ
  let q (u : Fin n) := (hP u).isHermitian.eigenvalues
  let f (u : Fin n) (i : {v // pathSide u v}) :=
    ((hP u).isHermitian.eigenvectorUnitary : Matrix {v // pathSide u v} {v // pathSide u v} ℝ) ⟨u,rfl⟩ i
  let G := Xᵀ * X
  let hG := gram_real_psd X
  let A := hG.isHermitian.eigenvalues
  let F := (star (hG.isHermitian.eigenvectorUnitary : Matrix L L ℝ)) *ᵥ b
  let B (u : Fin n) := pathAttachmentBiadj X b u
  let k₀ : {v // pathSide k v} := ⟨k,rfl⟩
  let k₁ : {v // pathSide k v} := ⟨l, by unfold pathSide; change (a+2)%2 = a%2; omega⟩
  obtain ⟨w, hw, hm⟩ := stieltjes_resolvent_two_coordinates (P k) (hP k) k₀ k₁
  have hdiag (u : Fin n) (x : ℝ) (hx : 0 ≤ x) :
      ((1 : Matrix {v // pathSide u v} {v // pathSide u v} ℝ) + x • P u)⁻¹ ⟨u,rfl⟩ ⟨u,rfl⟩ =
        ∑ j, (f u j)^2/(1+x*q u j) := by
    simpa only [q, f, pow_two] using stieltjes_resolvent_entry (P u) (hP u) hx ⟨u,rfl⟩ ⟨u,rfl⟩
  have hdiff (x : ℝ) (hx : 0 < x) :
      (∑ j, (f e j)^2/(1+x*q e j)) - (∑ j, (f c j)^2/(1+x*q c j)) =
        x * ∑ i, ∑ j, w i j / ((1+x*q k i)*(1+x*q k j)) := by
    rw [← hdiag e x hx.le, ← hdiag c x hx.le]
    have H := pathBiadj_endpoint_sub_center a d hx.le
    change _ = x * _
    rw [← hm x hx.le]
    exact H
  have hprod (x : ℝ) (hx : 0 < x) : (∏ j, (1+x*q c j)) = ∏ j, (1+x*q e j) := by
    rw [← det_one_add_smul_eq_eigenvalue_prod (P c) (hP c).isHermitian x,
      ← det_one_add_smul_eq_eigenvalue_prod (P e) (hP e).isHermitian x]
    exact (pathBiadj_det c hx.le).trans (pathBiadj_det e hx.le).symm
  have hdet (u : Fin n) (x : ℝ) (hx : 0 < x) :
      (1+x • ((B u)ᵀ * B u)).det = (∏ i, (1+x*A i)) * (∏ j, (1+x*q u j)) *
        (1+x*(∑ i, (F i)^2/(1+x*A i))*(∑ j, (f u j)^2/(1+x*q u j))) := by
    let v : {s // pathSide u s} := ⟨u,rfl⟩
    rw [← det_shift_gram_eq (B u) x]
    have H := det_gram_gluing X (pathBiadj u) b (Pi.single v 1) hx.le
    change (1+x • (B u * (B u)ᵀ)).det = (1+x • G).det * (1+x • P u).det *
      (1+x*(b ⬝ᵥ (((1 : Matrix L L ℝ) + x • G)⁻¹ *ᵥ b)) *
        (Pi.single v 1 ⬝ᵥ (((1 : Matrix _ _ ℝ) + x • P u)⁻¹ *ᵥ Pi.single v 1))) at H
    rw [H, det_one_add_smul_eq_eigenvalue_prod G hG.isHermitian x,
      det_one_add_smul_eq_eigenvalue_prod (P u) (hP u).isHermitian x,
      resolvent_quadratic_eq_spectral_sum G hG b hx.le]
    have hj (M : Matrix {s // pathSide u s} {s // pathSide u s} ℝ) :
        Pi.single v (1:ℝ) ⬝ᵥ (M *ᵥ Pi.single v 1) = M v v := by
      simp [single_dotProduct, mulVec_single]
    rw [hj, hdiag u x hx.le]
  exact spectral_stopLoss_of_feedback_endpoints A F (q c) (f c) (q e) (f e) (q k) w
    hG.eigenvalues_nonneg (hP c).eigenvalues_nonneg (hP e).eigenvalues_nonneg
    (hP k).eigenvalues_nonneg hw ((B c)ᵀ * B c) ((B e)ᵀ * B e)
    (gram_real_psd (B c)).isHermitian (gram_real_psd (B e)).isHermitian
    hprod hdiff (hdet c) (hdet e) t ht

end PathEnergy
