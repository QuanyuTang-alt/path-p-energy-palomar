module

public import PathEnergy.PathDeterminant
public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Tactic

/-! The actual induced subgraphs in the three path deletion identities. -/

public noncomputable section

open Matrix SimpleGraph

namespace PathEnergy

/-- The imaginary-argument determinant is invariant under relabeling. -/
theorem adjacencyDet_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (z : ℂ) :
    adjacencyDet G z = adjacencyDet H z := by
  classical
  unfold adjacencyDet
  rw [← Matrix.det_submatrix_equiv_self e.toEquiv.symm]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Equiv.apply_eq_iff_eq, SimpleGraph.adjMatrix_apply]
  have h : G.Adj (e.toEquiv.symm i) (e.toEquiv.symm j) ↔ H.Adj i j := e.symm.map_adj_iff
  by_cases hj : H.Adj i j
  · simp only [hj, h.mpr hj, ite_eq_left]
  · simp only [hj, h.not.mpr hj, ite_false]

/-- The determinant of a disjoint sum is the product. -/
theorem adjacencyDet_sum {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (z : ℂ) :
    adjacencyDet (G ⊕g H) z = adjacencyDet G z * adjacencyDet H z := by
  classical
  unfold adjacencyDet
  rw [← det_fromBlocks_zero₂₁ _ (0 : Matrix V W ℂ) _]
  congr 1
  ext (i | i) (j | j) <;> simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply]

/-- Cutting a path at position `a` leaves two paths of orders `a` and `b`. -/
theorem adjacencyDet_path_delete (a b : ℕ) (z : ℂ) :
    adjacencyDet ((pathGraph (a+b+1)).induce {i | i ≠ (⟨a, by omega⟩ : Fin (a+b+1))}) z =
      pathRecurrence (-(z^2)) a * pathRecurrence (-(z^2)) b := by
  let v : Fin (a+b+1) := ⟨a, by omega⟩
  let f : Fin a ⊕ Fin b → {i : Fin (a+b+1) // i ≠ v} := fun s =>
    match s with
    | .inl i => ⟨⟨i.val, by omega⟩, by intro h; have he := congrArg Fin.val h; change i.val = a at he; omega⟩
    | .inr i => ⟨⟨a+1+i.val, by omega⟩, by intro h; have he := congrArg Fin.val h; change a+1+i.val = a at he; omega⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have he := congrArg (fun u => u.val.val) hij
      cases i <;> cases j <;> simp only [f] at he ⊢ <;> first | (congr 1; apply Fin.ext; omega) | omega
    · intro i
      have hi : i.val.val ≠ a := fun h => i.property (Fin.ext h)
      by_cases h : i.val.val < a
      · exact ⟨.inl ⟨i.val.val,h⟩, Subtype.ext (Fin.ext rfl)⟩
      · refine ⟨.inr ⟨i.val.val-(a+1), by have := i.val.isLt; omega⟩, Subtype.ext (Fin.ext ?_)⟩
        change a+1+(i.val.val-(a+1)) = i.val.val
        omega
  let e : pathGraph a ⊕g pathGraph b ≃g (pathGraph (a+b+1)).induce {i | i ≠ v} :=
    ⟨Equiv.ofBijective f hf, by
      intro i j
      change (pathGraph (a+b+1)).Adj (f i).val (f j).val ↔ _
      rcases i with i | i <;> rcases j with j | j <;>
        have hi := i.isLt <;> have hj := j.isLt <;>
        simp [f, SimpleGraph.sum, pathGraph_adj] <;> omega⟩
  rw [← adjacencyDet_iso e z, adjacencyDet_sum, adjacencyDet_pathGraph, adjacencyDet_pathGraph]

/-- Deleting the two neighbors of the center leaves an isolated center and
left and right paths. Both removed vertices have the same parity. -/
theorem adjacencyDet_path_delete_neighbors (a b : ℕ) (z : ℂ) :
    adjacencyDet ((pathGraph (a+b+3)).induce {i |
      i ≠ (⟨a, by omega⟩ : Fin (a+b+3)) ∧ i ≠ ⟨a+2, by omega⟩}) z =
      pathRecurrence (-(z^2)) a * pathRecurrence (-(z^2)) b := by
  let v : Fin (a+b+3) := ⟨a, by omega⟩
  let w : Fin (a+b+3) := ⟨a+2, by omega⟩
  let f : Fin a ⊕ (Fin 1 ⊕ Fin b) → {i : Fin (a+b+3) // i ≠ v ∧ i ≠ w} := fun s =>
    match s with
    | .inl i => ⟨⟨i.val, by omega⟩, by constructor <;> intro h <;> have he := congrArg Fin.val h <;> dsimp [v,w] at he <;> omega⟩
    | .inr (.inl _) => ⟨⟨a+1, by omega⟩, by constructor <;> intro h <;> have he := congrArg Fin.val h <;> dsimp [v,w] at he <;> omega⟩
    | .inr (.inr i) => ⟨⟨a+3+i.val, by omega⟩, by constructor <;> intro h <;> have he := congrArg Fin.val h <;> dsimp [v,w] at he <;> omega⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have he := congrArg (fun u => u.val.val) hij
      rcases i with i | i <;> rcases j with j | j
      · congr 1; apply Fin.ext; change i.val = j.val at he; exact he
      · cases j <;> dsimp [f] at he <;> omega
      · cases i <;> dsimp [f] at he <;> omega
      · rcases i with i | i <;> rcases j with j | j
        · congr 2; exact Subsingleton.elim _ _
        · dsimp [f] at he; omega
        · dsimp [f] at he; omega
        · congr 2; apply Fin.ext; dsimp [f] at he; omega
    · intro i
      have hi₀ : i.val.val ≠ a := fun h => i.property.1 (Fin.ext h)
      have hi₁ : i.val.val ≠ a+2 := fun h => i.property.2 (Fin.ext h)
      by_cases h : i.val.val < a
      · exact ⟨.inl ⟨i.val.val,h⟩, Subtype.ext (Fin.ext rfl)⟩
      by_cases hh : i.val.val = a+1
      · exact ⟨.inr (.inl 0), Subtype.ext (Fin.ext hh.symm)⟩
      refine ⟨.inr (.inr ⟨i.val.val-(a+3), by have := i.val.isLt; omega⟩), Subtype.ext (Fin.ext ?_)⟩
      change a+3+(i.val.val-(a+3)) = i.val.val
      omega
  let e : pathGraph a ⊕g (pathGraph 1 ⊕g pathGraph b) ≃g
      (pathGraph (a+b+3)).induce {i | i ≠ v ∧ i ≠ w} :=
    ⟨Equiv.ofBijective f hf, by
      intro i j
      change (pathGraph (a+b+3)).Adj (f i).val (f j).val ↔ _
      rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
        have hi := i.isLt <;> have hj := j.isLt <;>
        simp [f, SimpleGraph.sum, pathGraph_adj] <;> omega⟩
  rw [← adjacencyDet_iso e z, adjacencyDet_sum, adjacencyDet_sum]
  simp only [adjacencyDet_pathGraph, pathRecurrence, one_mul]

/-- Cast the continuant to the complex numbers without changing its value. -/
theorem pathRecurrence_ofReal (x : ℝ) (n : ℕ) :
    pathRecurrence (x : ℂ) n = Complex.ofReal (pathRecurrence x n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pathRecurrence]
  | one => simp [pathRecurrence]
  | more n h₀ h₁ =>
    rw [pathRecurrence_add_two (x : ℂ) n, pathRecurrence_add_two x n, h₀, h₁]
    simp only [Complex.ofReal_add, Complex.ofReal_mul]

end PathEnergy
