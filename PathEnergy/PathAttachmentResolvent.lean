module

public import PathEnergy.GramPrincipalDeletion
import Mathlib.Tactic

/-! The difference of the path endpoint and center deletion ratios is a
same-parity two-point principal minor, multiplied by the shift parameter. -/

public noncomputable section
open Matrix SimpleGraph

namespace PathEnergy

/-- The piece of either parity containing position `k` in the path. -/
@[expose] def pathSide {n : ℕ} (k u : Fin n) : Prop := u.val % 2 = k.val % 2

instance {n : ℕ} (k : Fin n) : DecidablePred (pathSide k) :=
  fun u => inferInstanceAs (Decidable (u.val % 2 = k.val % 2))

/-- Every edge of the path crosses either of its parity partitions. -/
theorem pathSide_cross {n : ℕ} (k : Fin n) ⦃u v : Fin n⦄ (h : (pathGraph n).Adj u v) :
    pathSide k u ↔ ¬pathSide k v := by
  rw [pathGraph_adj] at h
  unfold pathSide
  omega

/-- The actual path biadjacency matrix, oriented so that `k` is on the row side. -/
@[expose] def pathBiadj {n : ℕ} (k : Fin n) :
    Matrix {u : Fin n // pathSide k u} {u : Fin n // ¬pathSide k u} ℝ :=
  fun u v => if u.val.val + 1 = v.val.val ∨ v.val.val + 1 = u.val.val then 1 else 0

private theorem pathBiadj_eq {n : ℕ} (k : Fin n) : by
    classical
    exact (fun (u : {v // pathSide k v}) (v : {u // ¬pathSide k u}) =>
      @ite ℝ ((pathGraph n).Adj u.val v.val) (Classical.propDecidable _) 1 0 : Matrix _ _ ℝ) = pathBiadj k := by
  classical
  funext u v
  change (@ite ℝ ((pathGraph n).Adj u.val v.val) (Classical.propDecidable _) 1 0) =
    (if u.val.val + 1 = v.val.val ∨ v.val.val + 1 = u.val.val then 1 else 0)
  by_cases h : (pathGraph n).Adj u.val v.val
  · rw [ite_eq_left h, ite_eq_left (pathGraph_adj.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hj => h (pathGraph_adj.mpr hj))]

/-- Each orientation has the same shifted Gram determinant. -/
theorem pathBiadj_det {n : ℕ} (k : Fin n) {x : ℝ} (hx : 0 ≤ x) :
    (1+x • (pathBiadj k * (pathBiadj k)ᵀ)).det = pathRecurrence x n := by
  classical
  let P := pathGraph n
  let z := (Real.sqrt x : ℂ) * Complex.I
  have hb : reindex (Equiv.sumCompl (pathSide k)).symm (Equiv.sumCompl (pathSide k)).symm
      (@SimpleGraph.adjMatrix ℝ _ P (Classical.decRel P.Adj) _ _) = bipartiteBlock (pathBiadj k) := by
    rw [reindex_adjMatrix_eq_bipartiteBlock P (pathSide k) (fun _ _ h => pathSide_cross k h), pathBiadj_eq k]
  have hz := neg_sq_imag_sqrt hx
  have h := congrArg Complex.re (adjacencyDet_eq_gram P _ (pathBiadj k) z x hz hb)
  rw [Complex.ofReal_re, ← det_shift_gram_eq, adjacencyDet_pathGraph_re z n hz] at h
  exact h.symm

/-- First-order deletion ratio at a prescribed cut position. -/
theorem pathBiadj_diag_delete (a b : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    let k : Fin (a+b+1) := ⟨a, by omega⟩
    let i : {u // pathSide k u} := ⟨k,rfl⟩
    let M := 1+x • (pathBiadj k * (pathBiadj k)ᵀ)
    pathRecurrence x (a+b+1) * M⁻¹ i i = pathRecurrence x a * pathRecurrence x b := by
  classical
  let k : Fin (a+b+1) := ⟨a, by omega⟩
  let z := (Real.sqrt x : ℂ) * Complex.I
  have hz := neg_sq_imag_sqrt hx
  have h := adjacencyDet_delete_row_ratio (pathGraph (a+b+1)) (pathSide k)
    (fun _ _ h => pathSide_cross k h) k rfl z x hx hz
  dsimp only at h
  rw [pathBiadj_eq k, pathBiadj_det k hx, adjacencyDet_path_delete a b z, hz,
    pathRecurrence_ofReal, pathRecurrence_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  exact h.symm

/-- Second-order deletion ratio at the two positions bordering a center. -/
theorem pathBiadj_minor_delete (a b : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    let k : Fin (a+b+3) := ⟨a, by omega⟩
    let l : Fin (a+b+3) := ⟨a+2, by omega⟩
    let i : {u // pathSide k u} := ⟨k,rfl⟩
    let j : {u // pathSide k u} := ⟨l, by unfold pathSide; change (a+2)%2 = a%2; omega⟩
    let M := 1+x • (pathBiadj k * (pathBiadj k)ᵀ)
    pathRecurrence x (a+b+3) * (M⁻¹ i i * M⁻¹ j j - M⁻¹ i j * M⁻¹ j i) =
      pathRecurrence x a * pathRecurrence x b := by
  classical
  let k : Fin (a+b+3) := ⟨a, by omega⟩
  let l : Fin (a+b+3) := ⟨a+2, by omega⟩
  have hl : pathSide k l := by unfold pathSide; change (a+2)%2 = a%2; omega
  have hn : k ≠ l := by intro h; have he := congrArg Fin.val h; change a = a+2 at he; omega
  let z := (Real.sqrt x : ℂ) * Complex.I
  have hz := neg_sq_imag_sqrt hx
  have h := adjacencyDet_delete_two_rows_ratio (pathGraph (a+b+3)) (pathSide k)
    (fun _ _ h => pathSide_cross k h) k l rfl hl hn z x hx hz
  dsimp only at h
  rw [pathBiadj_eq k, pathBiadj_det k hx, adjacencyDet_path_delete_neighbors a b z, hz,
    pathRecurrence_ofReal, pathRecurrence_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The center and the left endpoint may have different parities. Their
resolvents are therefore taken in separately oriented Gram matrices. -/
theorem pathBiadj_endpoint_sub_center (a b : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    let n := a+b+3
    let c : Fin n := ⟨a+1, by dsimp [n]; omega⟩
    let e : Fin n := 0
    let k : Fin n := ⟨a, by dsimp [n]; omega⟩
    let l : Fin n := ⟨a+2, by dsimp [n]; omega⟩
    let S (u : Fin n) : Matrix {v // pathSide u v} {v // pathSide u v} ℝ :=
      ((1 : Matrix {v // pathSide u v} {v // pathSide u v} ℝ) + x • (pathBiadj u * (pathBiadj u)ᵀ))⁻¹
    let i : {u // pathSide k u} := ⟨k,rfl⟩
    let j : {u // pathSide k u} := ⟨l, by unfold pathSide; change (a+2)%2 = a%2; omega⟩
    S e ⟨e,rfl⟩ ⟨e,rfl⟩ - S c ⟨c,rfl⟩ ⟨c,rfl⟩ =
      x * (S k i i * S k j j - S k i j * S k j i) := by
  dsimp only
  have h2 := pathBiadj_minor_delete a b hx
  dsimp only at h2
  have e0 : (0 + (a+b+2) + 1) = a+b+3 := by omega
  have e1 : (a+1+(b+1)+1) = a+b+3 := by omega
  have hc (u v : ℕ) :
      ∀ (e : u+v+1 = a+b+3),
      let k : Fin (a+b+3) := ⟨u, by omega⟩
      let M := 1+x • (pathBiadj k * (pathBiadj k)ᵀ)
      pathRecurrence x (a+b+3) * M⁻¹ ⟨k,rfl⟩ ⟨k,rfl⟩ =
        pathRecurrence x u * pathRecurrence x v := by
    intro e
    have H (n : ℕ) (h : u < n) (eq : u+v+1 = n) :
      let k : Fin n := ⟨u,h⟩
      let M := 1+x • (pathBiadj k * (pathBiadj k)ᵀ)
      pathRecurrence x n * M⁻¹ ⟨k,rfl⟩ ⟨k,rfl⟩ =
        pathRecurrence x u * pathRecurrence x v := by
      subst n
      exact pathBiadj_diag_delete u v hx
    exact H _ (by omega) e
  have h0' := hc 0 (a+b+2) e0
  change pathRecurrence x (a+b+3) *
    (((1 : Matrix {v : Fin (a+b+3) // pathSide (0 : Fin (a+b+3)) v}
      {v : Fin (a+b+3) // pathSide (0 : Fin (a+b+3)) v} ℝ) +
      x • (pathBiadj (0 : Fin (a+b+3)) * (pathBiadj (0 : Fin (a+b+3)))ᵀ))⁻¹
        ⟨0,rfl⟩ ⟨0,rfl⟩) = _ at h0'
  rw [show pathRecurrence x 0 = 1 from rfl, one_mul] at h0'
  have hp : 0 < pathRecurrence x (a+b+3) := by
    let B := pathBiadj (0 : Fin (a+b+3))
    have hB : (B*Bᵀ).PosSemidef := by simpa only [transpose_transpose] using gram_real_psd Bᵀ
    rw [← pathBiadj_det (0 : Fin (a+b+3)) hx]
    exact (PosDef.one.add_posSemidef (hB.smul hx)).det_pos
  apply mul_left_cancel₀ hp.ne'
  rw [mul_sub, h0', hc (a+1) (b+1) e1, mul_left_comm,
    h2, pathRecurrence_concat, add_sub_cancel_left, mul_assoc]

end PathEnergy
