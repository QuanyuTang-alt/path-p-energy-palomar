module

public import PathEnergy.StopLossRankOne
import Mathlib.Tactic

/-! Exact fifth-moment identity for the stable seven-column model in Appendix C.3. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace PathEnergy

/-- The tridiagonal Gram model after removing the extra pendant leaves. -/
def sunLocalTridiagonal (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i = j then (if i.val + 1 = n then 1 else 2)
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- The vector supported at the first and last columns of the reduced Gram model. -/
def sunLocalEndpoints (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 ∨ i.val + 1 = n then 1 else 0

/-- Rank-one interpolation in the reduced local model. -/
def sunLocalMatrix (n : ℕ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  sunLocalTridiagonal n + θ • vecMulVec (sunLocalEndpoints n) (sunLocalEndpoints n)

private theorem sunLocalMatrix_transpose (n : ℕ) (θ : ℝ) :
    (sunLocalMatrix n θ)ᵀ = sunLocalMatrix n θ := by
  apply Matrix.ext
  intro i j
  rw [transpose_apply]
  change sunLocalTridiagonal n j i + θ * (sunLocalEndpoints n j * sunLocalEndpoints n i) =
    sunLocalTridiagonal n i j + θ * (sunLocalEndpoints n i * sunLocalEndpoints n j)
  unfold sunLocalTridiagonal
  by_cases h : i = j
  · subst j
    rfl
  · have h' : j ≠ i := Ne.symm h
    simp only [ite_eq_right h, ite_eq_right h',
      show (j.val + 1 = i.val ∨ i.val + 1 = j.val) =
        (i.val + 1 = j.val ∨ j.val + 1 = i.val) from propext or_comm,
      mul_comm (sunLocalEndpoints n j) (sunLocalEndpoints n i)]

private theorem fifth_dot_eq_square_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (b : ι → ℝ) :
    b ⬝ᵥ (M^5 *ᵥ b) = (M^2 *ᵥ b) ⬝ᵥ (M *ᵥ (M^2 *ᵥ b)) := by
  have he : M^5 = M^2 * (M * M^2) := by
    rw [← pow_succ', ← pow_add]
  rw [he, ← mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_pow, hM, ← mulVec_mulVec]

private theorem sunLocalMatrix_seven_mulVec (θ : ℝ) (v : Fin 7 → ℝ) :
    sunLocalMatrix 7 θ *ᵥ v =
      ![(2+θ)*v 0 + v 1 + θ*v 6, v 0 + 2*v 1 + v 2, v 1 + 2*v 2 + v 3,
        v 2 + 2*v 3 + v 4, v 3 + 2*v 4 + v 5, v 4 + 2*v 5 + v 6,
        θ*v 0 + v 5 + (1+θ)*v 6] := by
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sunLocalMatrix,
    sunLocalTridiagonal, sunLocalEndpoints, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply] <;> ring

private theorem sunLocalEndpoints_seven : sunLocalEndpoints 7 = ![1,0,0,0,0,0,1] := by
  funext i
  fin_cases i <;> norm_num [sunLocalEndpoints]

/-- Exact stable-model polynomial from Lemma 6.2 and Appendix C.3.
The identity is proved by real matrix algebra, without a numerical oracle. -/
theorem sunLocal_fifth_moment_seven (θ : ℝ) :
    sunLocalEndpoints 7 ⬝ᵥ (sunLocalMatrix 7 θ ^ 5 *ᵥ sunLocalEndpoints 7) =
      64*θ^5 + 240*θ^4 + 440*θ^3 + 507*θ^2 + 387*θ + 174 := by
  rw [fifth_dot_eq_square_dot _ (sunLocalMatrix_transpose 7 θ)]
  let M := sunLocalMatrix 7 θ
  let b := sunLocalEndpoints 7
  let x : Fin 7 → ℝ := ![2+2*θ,1,0,0,0,1,1+2*θ]
  let y : Fin 7 → ℝ := ![5+7*θ+4*θ^2,4+2*θ,1,0,1,3+2*θ,2+5*θ+4*θ^2]
  have hx : M *ᵥ b = x := by
    rw [show M = sunLocalMatrix 7 θ from rfl, show b = _ from sunLocalEndpoints_seven,
      sunLocalMatrix_seven_mulVec]
    funext i
    fin_cases i <;> norm_num [x] <;> ring
  have hy : M *ᵥ x = y := by
    rw [show M = sunLocalMatrix 7 θ from rfl, sunLocalMatrix_seven_mulVec]
    funext i
    fin_cases i <;> norm_num [x, y] <;> ring
  have hsq : M^2 *ᵥ b = y := by rw [pow_two, ← Matrix.mulVec_mulVec, hx, hy]
  change (M^2 *ᵥ b) ⬝ᵥ (M *ᵥ (M^2 *ᵥ b)) = _
  rw [hsq, show M = sunLocalMatrix 7 θ from rfl, sunLocalMatrix_seven_mulVec]
  norm_num [dotProduct, Fin.sum_univ_succ, y]
  ring

/-- Nonnegative matrix entries and nonnegative vector coordinates make every
moment monotone under an injective embedding of a smaller local model. -/
theorem moment_le_of_nonneg_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hAB : ∀ i j, A i j ≤ B (e i) (e j)) (hab : ∀ i, a i ≤ b (e i)) (k : ℕ) :
    a ⬝ᵥ (A^k *ᵥ a) ≤ b ⬝ᵥ (B^k *ᵥ b) := by
  classical
  have hsum (f : κ → ℝ) (hf : ∀ j, 0 ≤ f j) : (∑ i, f (e i)) ≤ ∑ j, f j := by
    rw [← Finset.sum_map (f := f) (s := Finset.univ) (e := e)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hf j)
  have hvec (n : ℕ) : (∀ i, 0 ≤ (A^n *ᵥ a) i) ∧ (∀ j, 0 ≤ (B^n *ᵥ b) j) ∧
      (∀ i, (A^n *ᵥ a) i ≤ (B^n *ᵥ b) (e i)) := by
    induction n with
    | zero => simpa only [pow_zero, one_mulVec] using And.intro ha (And.intro hb hab)
    | succ n ih =>
      have hAstep (i : ι) : (A ^ n.succ *ᵥ a) i = ∑ j, A i j * (A^n *ᵥ a) j := by
        rw [pow_succ', ← mulVec_mulVec]
        rfl
      have hBstep (i : κ) : (B ^ n.succ *ᵥ b) i = ∑ j, B i j * (B^n *ᵥ b) j := by
        rw [pow_succ', ← mulVec_mulVec]
        rfl
      simp only [hAstep, hBstep]
      refine ⟨fun i => Finset.sum_nonneg (fun j _ => mul_nonneg (hA i j) (ih.1 j)),
        fun i => Finset.sum_nonneg (fun j _ => mul_nonneg (hB i j) (ih.2.1 j)), ?_⟩
      intro i
      calc
        _ ≤ ∑ j, B (e i) (e j) * (B^n *ᵥ b) (e j) := by
          exact Finset.sum_le_sum fun j _ =>
            mul_le_mul (hAB i j) (ih.2.2 j) (ih.1 j) (hB (e i) (e j))
        _ ≤ _ := hsum _ (fun j => mul_nonneg (hB (e i) j) (ih.2.1 j))
  rw [dotProduct, dotProduct]
  calc
    _ ≤ ∑ i, b (e i) * (B^k *ᵥ b) (e i) := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul (hab i) ((hvec k).2.2 i) ((hvec k).1 i) (hb (e i))
    _ ≤ _ := hsum _ (fun j => mul_nonneg (hb j) ((hvec k).2.1 j))

private theorem small_three_fifth (θ : ℝ) :
    sunLocalEndpoints 3 ⬝ᵥ (sunLocalMatrix 3 θ ^ 5 *ᵥ sunLocalEndpoints 3) =
      64*θ^5 + 240*θ^4 + 504*θ^3 + 699*θ^2 + 631*θ + 305 := by
  rw [fifth_dot_eq_square_dot _ (sunLocalMatrix_transpose 3 θ)]
  let y : Fin 3 → ℝ := ![6+7*θ+4*θ^2,7+4*θ,3+5*θ+4*θ^2]
  have hy : sunLocalMatrix 3 θ ^ 2 *ᵥ sunLocalEndpoints 3 = y := by
    rw [pow_two, ← Matrix.mulVec_mulVec]
    funext i
    fin_cases i <;> norm_num [y, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      sunLocalMatrix, sunLocalTridiagonal, sunLocalEndpoints, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] <;> ring
  rw [hy]
  norm_num [y, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sunLocalMatrix,
    sunLocalTridiagonal, sunLocalEndpoints, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply]
  ring

private theorem small_four_fifth (θ : ℝ) :
    sunLocalEndpoints 4 ⬝ᵥ (sunLocalMatrix 4 θ ^ 5 *ᵥ sunLocalEndpoints 4) =
      64*θ^5 + 240*θ^4 + 440*θ^3 + 531*θ^2 + 455*θ + 242 := by
  rw [fifth_dot_eq_square_dot _ (sunLocalMatrix_transpose 4 θ)]
  let y : Fin 4 → ℝ := ![5+7*θ+4*θ^2,5+2*θ,4+2*θ,2+5*θ+4*θ^2]
  have hy : sunLocalMatrix 4 θ ^ 2 *ᵥ sunLocalEndpoints 4 = y := by
    rw [pow_two, ← Matrix.mulVec_mulVec]
    funext i
    fin_cases i <;> norm_num [y, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      sunLocalMatrix, sunLocalTridiagonal, sunLocalEndpoints, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] <;> ring
  rw [hy]
  norm_num [y, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sunLocalMatrix,
    sunLocalTridiagonal, sunLocalEndpoints, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply]
  ring

private theorem small_five_fifth (θ : ℝ) :
    sunLocalEndpoints 5 ⬝ᵥ (sunLocalMatrix 5 θ ^ 5 *ᵥ sunLocalEndpoints 5) =
      64*θ^5 + 240*θ^4 + 440*θ^3 + 507*θ^2 + 395*θ + 192 := by
  rw [fifth_dot_eq_square_dot _ (sunLocalMatrix_transpose 5 θ)]
  let y : Fin 5 → ℝ := ![5+7*θ+4*θ^2,4+2*θ,2,3+2*θ,2+5*θ+4*θ^2]
  have hy : sunLocalMatrix 5 θ ^ 2 *ᵥ sunLocalEndpoints 5 = y := by
    rw [pow_two, ← Matrix.mulVec_mulVec]
    funext i
    fin_cases i <;> norm_num [y, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      sunLocalMatrix, sunLocalTridiagonal, sunLocalEndpoints, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] <;> ring
  rw [hy]
  norm_num [y, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sunLocalMatrix,
    sunLocalTridiagonal, sunLocalEndpoints, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply]
  ring

private theorem small_six_fifth (θ : ℝ) :
    sunLocalEndpoints 6 ⬝ᵥ (sunLocalMatrix 6 θ ^ 5 *ᵥ sunLocalEndpoints 6) =
      64*θ^5 + 240*θ^4 + 440*θ^3 + 507*θ^2 + 387*θ + 176 := by
  rw [fifth_dot_eq_square_dot _ (sunLocalMatrix_transpose 6 θ)]
  let y : Fin 6 → ℝ := ![5+7*θ+4*θ^2,4+2*θ,1,1,3+2*θ,2+5*θ+4*θ^2]
  have hy : sunLocalMatrix 6 θ ^ 2 *ᵥ sunLocalEndpoints 6 = y := by
    rw [pow_two, ← Matrix.mulVec_mulVec]
    funext i
    fin_cases i <;> norm_num [y, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      sunLocalMatrix, sunLocalTridiagonal, sunLocalEndpoints, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] <;> ring
  rw [hy]
  norm_num [y, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sunLocalMatrix,
    sunLocalTridiagonal, sunLocalEndpoints, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply]
  ring

/-- The four short reduced models in Appendix C.3 dominate the stable polynomial. -/
theorem sunLocal_fifth_moment_small (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 6) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    64*θ^5 + 240*θ^4 + 440*θ^3 + 507*θ^2 + 387*θ + 174 ≤
      sunLocalEndpoints n ⬝ᵥ (sunLocalMatrix n θ ^ 5 *ᵥ sunLocalEndpoints n) := by
  have h2 := sq_nonneg θ
  have h3 := pow_nonneg hθ 3
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl | rfl | rfl | rfl
  · rw [small_three_fifth]; linarith only [hθ, h2, h3]
  · rw [small_four_fifth]; linarith only [hθ, h2]
  · rw [small_five_fifth]; linarith only [hθ]
  · rw [small_six_fifth]; linarith

private def splitLocalMatrix (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := fun i j =>
  if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 0 else sunLocalMatrix 6 θ i j

private theorem splitLocalMatrix_transpose (θ : ℝ) : (splitLocalMatrix θ)ᵀ = splitLocalMatrix θ := by
  apply Matrix.ext
  intro i j
  rw [transpose_apply]
  have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M i j) (sunLocalMatrix_transpose 6 θ)
  change sunLocalMatrix 6 θ j i = sunLocalMatrix 6 θ i j at h
  unfold splitLocalMatrix
  rw [h]
  congr 1
  apply propext
  tauto

private theorem splitLocal_fifth (θ : ℝ) :
    sunLocalEndpoints 6 ⬝ᵥ (splitLocalMatrix θ ^ 5 *ᵥ sunLocalEndpoints 6) =
      64*θ^5 + 240*θ^4 + 440*θ^3 + 507*θ^2 + 387*θ + 174 := by
  rw [fifth_dot_eq_square_dot _ (splitLocalMatrix_transpose θ)]
  let y : Fin 6 → ℝ := ![5+7*θ+4*θ^2,4+2*θ,1,1,3+2*θ,2+5*θ+4*θ^2]
  have hy : splitLocalMatrix θ ^ 2 *ᵥ sunLocalEndpoints 6 = y := by
    rw [pow_two, ← Matrix.mulVec_mulVec]
    funext i
    fin_cases i <;> norm_num [y, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      splitLocalMatrix, sunLocalMatrix, sunLocalTridiagonal, sunLocalEndpoints,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] <;> ring
  rw [hy]
  norm_num [y, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, splitLocalMatrix,
    sunLocalMatrix, sunLocalTridiagonal, sunLocalEndpoints, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  ring

private theorem sunLocalMatrix_entry (n : ℕ) (θ : ℝ) (i j : Fin n) :
    sunLocalMatrix n θ i j = sunLocalTridiagonal n i j +
      θ * (sunLocalEndpoints n i * sunLocalEndpoints n j) := rfl

private theorem sunLocalEndpoints_nonneg (n : ℕ) (i : Fin n) : 0 ≤ sunLocalEndpoints n i := by
  unfold sunLocalEndpoints
  split <;> norm_num

private theorem sunLocalMatrix_nonneg (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (i j : Fin n) :
    0 ≤ sunLocalMatrix n θ i j := by
  rw [sunLocalMatrix_entry]
  apply add_nonneg _ (mul_nonneg hθ (mul_nonneg (sunLocalEndpoints_nonneg _ _) (sunLocalEndpoints_nonneg _ _)))
  unfold sunLocalTridiagonal
  split <;> split <;> norm_num

/-- The stable fifth-moment lower bound for every reduced model of order at least three.
For large models the two three-column endpoint neighborhoods give a submatrix
with the stable moment; for short models the checked polynomial identities apply. -/
theorem sunLocal_fifth_moment_lower (n : ℕ) (hn : 3 ≤ n) {θ : ℝ} (hθ : 0 ≤ θ) :
    64*θ^5 + 240*θ^4 + 440*θ^3 + 507*θ^2 + 387*θ + 174 ≤
      sunLocalEndpoints n ⬝ᵥ (sunLocalMatrix n θ ^ 5 *ᵥ sunLocalEndpoints n) := by
  by_cases hs : n ≤ 6
  · exact sunLocal_fifth_moment_small n hn hs hθ
  let f (i : Fin 6) : Fin n := ⟨if i.val < 3 then i.val else n-6+i.val, by
    have hi := i.isLt
    split <;> omega⟩
  have hf : Function.Injective f := by
    intro i j h
    have h' := congrArg Fin.val h
    change (if i.val < 3 then i.val else n-6+i.val) =
      (if j.val < 3 then j.val else n-6+j.val) at h'
    apply Fin.ext
    split at h' <;> split at h' <;> omega
  let e : Fin 6 ↪ Fin n := ⟨f,hf⟩
  have hfirst (i : Fin 6) : (f i).val = 0 ↔ i.val = 0 := by
    change (if i.val < 3 then i.val else n-6+i.val) = 0 ↔ _
    split <;> omega
  have hlast (i : Fin 6) : (f i).val + 1 = n ↔ i.val + 1 = 6 := by
    change (if i.val < 3 then i.val else n-6+i.val) + 1 = n ↔ _
    split <;> omega
  have hend (i : Fin 6) : sunLocalEndpoints 6 i = sunLocalEndpoints n (e i) := by
    change sunLocalEndpoints 6 i = sunLocalEndpoints n (f i)
    unfold sunLocalEndpoints
    simp only [hfirst, hlast]
  rw [← splitLocal_fifth]
  refine moment_le_of_nonneg_submatrix e _ _ _ _ ?_ (sunLocalMatrix_nonneg n hθ)
    (sunLocalEndpoints_nonneg 6) (sunLocalEndpoints_nonneg n) ?_ (fun i => (hend i).le) 5
  · intro i j
    unfold splitLocalMatrix
    split
    · exact le_rfl
    · exact sunLocalMatrix_nonneg 6 hθ i j
  · intro i j
    unfold splitLocalMatrix
    split
    · exact sunLocalMatrix_nonneg n hθ _ _
    rename_i hcut
    rw [sunLocalMatrix_entry, sunLocalMatrix_entry, hend, hend]
    apply add_le_add_left
    change sunLocalTridiagonal 6 i j ≤ sunLocalTridiagonal n (f i) (f j)
    unfold sunLocalTridiagonal
    by_cases hij : i = j
    · subst j
      simp only [ite_true, hlast, le_refl]
    · have hfj : f i ≠ f j := fun h => hij (hf h)
      rw [ite_eq_right hij, ite_eq_right hfj]
      by_cases ha : i.val+1=j.val ∨ j.val+1=i.val
      · have hfa : (f i).val+1=(f j).val ∨ (f j).val+1=(f i).val := by
          change (if i.val < 3 then i.val else n-6+i.val)+1 =
            (if j.val < 3 then j.val else n-6+j.val) ∨
            (if j.val < 3 then j.val else n-6+j.val)+1 =
            (if i.val < 3 then i.val else n-6+i.val)
          by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;>
            simp only [hi,hj,ite_true,ite_false] <;> omega
        rw [ite_eq_left ha, ite_eq_left hfa]
      · rw [ite_eq_right ha]
        split <;> norm_num

end PathEnergy
