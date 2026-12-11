module

public import PathEnergy.TreeBranches
import Mathlib.Tactic

/-! Coordinates for the union of two pendant paths and their common vertex. -/

public noncomputable section
open SimpleGraph

namespace PathEnergy

/-- In increasing order along the combined path, the first arm is reversed;
its attachment vertex is followed by the second arm in its original order. -/
@[expose] def armCoordinates (a b : ℕ) : (Fin (a+1) ⊕ (Unit ⊕ Fin (b+1))) ≃ Fin (a+b+3) :=
  let g : Unit ⊕ Fin (b+1) ≃ Option (Fin (b+1)) :=
    { toFun := Sum.elim (fun _ => none) some
      invFun := fun x => x.elim (.inl ()) .inr
      left_inv := by rintro (⟨⟩ | x) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  ((Equiv.sumCongr Fin.revPerm (g.trans (finSuccEquiv (b+1)).symm)).trans
      (finSumFinEquiv.trans (finCongr (show (a+1)+(b+1+1)=a+b+3 by omega))))

@[simp] theorem armCoordinates_left (a b : ℕ) (i : Fin (a+1)) :
    (armCoordinates a b (.inl i)).val = a-i.val := by
  change a+1-(i.val+1) = _
  omega

@[simp] theorem armCoordinates_center (a b : ℕ) :
    (armCoordinates a b (.inr (.inl ()))).val = a+1 := by rfl

@[simp] theorem armCoordinates_right (a b : ℕ) (i : Fin (b+1)) :
    (armCoordinates a b (.inr (.inr i))).val = a+2+i.val := by
  change a+1+(i.val+1) = _
  omega

end PathEnergy
