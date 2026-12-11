module

public import PathEnergy.PathDeletionDet
public import PathEnergy.GramTreeShift
import Mathlib.Tactic

/-! Same-side vertex deletion is a principal Gram minor. -/

public noncomputable section
open Matrix SimpleGraph

namespace PathEnergy

/-- Reindexing the induced graph after arbitrary deletions from one side
identifies its determinant with a principal minor of the original row Gram shift. -/
theorem adjacencyDet_delete_rows {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → Prop) [DecidablePred s]
    (hc : ∀ ⦃u v⦄, G.Adj u v → (s u ↔ ¬s v))
    (p : V → Prop) [DecidablePred p] (hp : ∀ v, ¬s v → p v)
    (z : ℂ) (x : ℝ) (hz : -(z^2) = (x:ℂ)) : by
  classical
  let L := {v : V // s v}
  let R := {v : V // ¬s v}
  let B : Matrix L R ℝ := fun u w => if G.Adj u.val w.val then 1 else 0
  let M : Matrix L L ℝ := 1 + x • (B * Bᵀ)
  let f : {i : L // p i.val} → L := Subtype.val
  exact adjacencyDet (G.induce {v | p v}) z = ((M.submatrix f f).det : ℂ) := by
  classical
  let L := {v : V // s v}
  let R := {v : V // ¬s v}
  let B : Matrix L R ℝ := fun u w => if G.Adj u.val w.val then 1 else 0
  let M : Matrix L L ℝ := 1 + x • (B * Bᵀ)
  let L₀ := {i : L // p i.val}
  let f : L₀ → L := Subtype.val
  let B₀ := B.submatrix f (id : R → R)
  let W := {v : V // p v}
  let H : SimpleGraph W := G.induce {v | p v}
  let s₀ (w : W) := s w.val
  let eL : {w : W // s₀ w} ≃ L₀ :=
    { toFun := fun w => ⟨⟨w.val.val, w.property⟩, w.val.property⟩
      invFun := fun u => ⟨⟨u.val.val, u.property⟩, u.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eR : {w : W // ¬s₀ w} ≃ R :=
    { toFun := fun w => ⟨w.val.val, w.property⟩
      invFun := fun u => ⟨⟨u.val, hp u.val u.property⟩, u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₀ := (Equiv.sumCompl s₀).symm.trans (Equiv.sumCongr eL eR)
  have hblock : reindex e₀ e₀ (H.adjMatrix ℝ) = bipartiteBlock B₀ := by
    have hh := reindex_adjMatrix_eq_bipartiteBlock H s₀ (fun _ _ h => hc h)
    change reindex (Equiv.sumCompl s₀).symm (Equiv.sumCompl s₀).symm (H.adjMatrix ℝ) = _ at hh
    change reindex (Equiv.sumCongr eL eR) (Equiv.sumCongr eL eR)
      (reindex (Equiv.sumCompl s₀).symm (Equiv.sumCompl s₀).symm (H.adjMatrix ℝ)) = _
    rw [hh]
    ext i j
    rcases i with u | u <;> rcases j with w | w <;> rfl
  change adjacencyDet H z = ((M.submatrix f f).det : ℂ)
  rw [adjacencyDet_eq_gram H e₀ B₀ z x hz hblock, ← det_shift_gram_eq B₀ x]
  congr 2
  ext i j
  change (1 : Matrix L₀ L₀ ℝ) i j + x * (B₀ * B₀ᵀ) i j =
    (1 : Matrix L L ℝ) (f i) (f j) + x * (B * Bᵀ) (f i) (f j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, B₀, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, f, Subtype.val_inj]

/-- The determinant ratio for deleting one vertex in a crossing partition is
exactly the corresponding diagonal entry of the row Gram resolvent. -/
theorem adjacencyDet_delete_row_ratio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → Prop) [DecidablePred s]
    (hc : ∀ ⦃u v⦄, G.Adj u v → (s u ↔ ¬s v))
    (v : V) (hv : s v) (z : ℂ) (x : ℝ) (hx : 0 ≤ x) (hz : -(z^2) = (x:ℂ)) : by
  classical
  let B : Matrix {v : V // s v} {v : V // ¬s v} ℝ := fun u w => if G.Adj u.val w.val then 1 else 0
  let M := 1 + x • (B * Bᵀ)
  exact (adjacencyDet (G.induce {u | u ≠ v}) z).re = M.det * M⁻¹ ⟨v,hv⟩ ⟨v,hv⟩ := by
  classical
  let L := {u : V // s u}
  let R := {u : V // ¬s u}
  let a : L := ⟨v,hv⟩
  let B : Matrix L R ℝ := fun u w => if G.Adj u.val w.val then 1 else 0
  let M : Matrix L L ℝ := 1 + x • (B * Bᵀ)
  let S : Finset L := {a}
  have hB : (B * Bᵀ).PosSemidef := by simpa only [transpose_transpose] using gram_real_psd Bᵀ
  have hM := (PosDef.one.add_posSemidef (hB.smul hx)).det_pos
  let e : (Sᶜ : Finset L) ≃ {i : L // i.val ≠ v} :=
    Equiv.subtypeEquivRight (fun i => by
      have ha : i = a ↔ i.val = v := ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
      simpa only [S, Finset.mem_compl, Finset.mem_singleton, ha])
  have h := adjacencyDet_delete_rows G s hc (fun u => u ≠ v)
    (fun u hu he => hu (he ▸ hv)) z x hz
  change (adjacencyDet (G.induce {u | u ≠ v}) z).re = M.det * M⁻¹ a a
  rw [h, Complex.ofReal_re]
  change (M.submatrix (Subtype.val : {i : L // i.val ≠ v} → L) Subtype.val).det = _
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.submatrix_submatrix]
  have he : (Subtype.val : {i : L // i.val ≠ v} → L) ∘ e = Subtype.val := rfl
  rw [he, det_complementary_principal_minors M (isUnit_iff_ne_zero.mpr hM.ne') Sᶜ, compl_compl]
  let v' : S := ⟨a, Finset.mem_singleton_self a⟩
  have : Unique S := ⟨⟨v'⟩, fun u => Subtype.ext (Finset.mem_singleton.mp u.property)⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ v']
  rfl

/-- Same-side deletion of two distinct vertices gives the determinant of their
resolvent submatrix times the original Gram determinant. -/
theorem adjacencyDet_delete_two_rows_ratio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → Prop) [DecidablePred s]
    (hc : ∀ ⦃u v⦄, G.Adj u v → (s u ↔ ¬s v))
    (v w : V) (hv : s v) (hw : s w) (hn : v ≠ w)
    (z : ℂ) (x : ℝ) (hx : 0 ≤ x) (hz : -(z^2) = (x:ℂ)) : by
  classical
  let L := {v : V // s v}
  let B : Matrix L {v : V // ¬s v} ℝ := fun u y => if G.Adj u.val y.val then 1 else 0
  let M : Matrix L L ℝ := 1 + x • (B * Bᵀ)
  let a : L := ⟨v,hv⟩
  let b : L := ⟨w,hw⟩
  exact (adjacencyDet (G.induce {u | u ≠ v ∧ u ≠ w}) z).re =
    M.det * (M⁻¹ a a * M⁻¹ b b - M⁻¹ a b * M⁻¹ b a) := by
  classical
  let L := {u : V // s u}
  let R := {u : V // ¬s u}
  let a : L := ⟨v,hv⟩
  let b : L := ⟨w,hw⟩
  have hab : a ≠ b := fun h => hn (congrArg Subtype.val h)
  let B : Matrix L R ℝ := fun u y => if G.Adj u.val y.val then 1 else 0
  let M : Matrix L L ℝ := 1 + x • (B * Bᵀ)
  let S : Finset L := {a,b}
  have hB : (B * Bᵀ).PosSemidef := by simpa only [transpose_transpose] using gram_real_psd Bᵀ
  have hM := (PosDef.one.add_posSemidef (hB.smul hx)).det_pos
  let e : (Sᶜ : Finset L) ≃ {i : L // i.val ≠ v ∧ i.val ≠ w} :=
    Equiv.subtypeEquivRight (fun i => by
      have ha : i = a ↔ i.val = v := ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
      have hb : i = b ↔ i.val = w := ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
      simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or, ha, hb])
  have h := adjacencyDet_delete_rows G s hc (fun u => u ≠ v ∧ u ≠ w)
    (fun u hu => ⟨fun e => hu (e ▸ hv), fun e => hu (e ▸ hw)⟩) z x hz
  change (adjacencyDet (G.induce {u | u ≠ v ∧ u ≠ w}) z).re = _
  rw [h, Complex.ofReal_re]
  change (M.submatrix (Subtype.val : {i : L // i.val ≠ v ∧ i.val ≠ w} → L) Subtype.val).det = _
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.submatrix_submatrix]
  have he : (Subtype.val : {i : L // i.val ≠ v ∧ i.val ≠ w} → L) ∘ e = Subtype.val := rfl
  rw [he, det_complementary_principal_minors M (isUnit_iff_ne_zero.mpr hM.ne') Sᶜ, compl_compl]
  let f (k : Fin 2) : S := if k = 0 then ⟨a, by simp [S]⟩ else ⟨b, by simp [S]⟩
  have f0 : (f 0).val = a := by simp [f]
  have f1 : (f 1).val = b := by simp [f]
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have hev := congrArg (fun u : S => u.val) hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      have hi' : i.val ∈ S := i.property
      have hi : i.val = a ∨ i.val = b := by simpa only [S, Finset.mem_insert, Finset.mem_singleton] using hi'
      rcases hi with hi | hi
      · exact ⟨0, Subtype.ext (f0.trans hi.symm)⟩
      · exact ⟨1, Subtype.ext (f1.trans hi.symm)⟩
  let g : Fin 2 ≃ S := Equiv.ofBijective f hf
  rw [← Matrix.det_submatrix_equiv_self g, Matrix.det_fin_two]
  change M.det * (M⁻¹ (f 0).val (f 0).val * M⁻¹ (f 1).val (f 1).val -
    M⁻¹ (f 0).val (f 1).val * M⁻¹ (f 1).val (f 0).val) = _
  rw [f0, f1]

end PathEnergy
