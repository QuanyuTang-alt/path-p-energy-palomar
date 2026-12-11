module

public import PathEnergy.ForestDeterminant
import Mathlib.Tactic

/-! Path deficit estimate (Lemma 3.5), directly from path continuants. -/

public noncomputable section
open SimpleGraph
open scoped BigOperators

namespace PathEnergy

lemma pathRecurrence_one_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 1 ≤ pathRecurrence x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pathRecurrence]
  | one => simp [pathRecurrence]
  | more n h₀ h₁ =>
    rw [pathRecurrence_add_two]
    exact h₁.trans (le_add_of_nonneg_right (mul_nonneg hx (zero_le_one.trans h₀)))

lemma pathRecurrence_le_succ {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    pathRecurrence x n ≤ pathRecurrence x (n+1) := by
  cases n with
  | zero => simp [pathRecurrence]
  | succ n =>
    rw [pathRecurrence_add_two]
    exact le_add_of_nonneg_right (mul_nonneg hx (zero_le_one.trans (pathRecurrence_one_le hx n)))

lemma pathRecurrence_succ_le_mul {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    pathRecurrence x (n+1) ≤ (1+x) * pathRecurrence x n := by
  cases n with
  | zero => simp [pathRecurrence, hx]
  | succ n =>
    rw [pathRecurrence_add_two, add_mul, one_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (pathRecurrence_le_succ hx n) hx) _

lemma pathRecurrence_append_ge_mul {x : ℝ} (hx : 0 ≤ x) (a b : ℕ) :
    pathRecurrence x a * pathRecurrence x b ≤ pathRecurrence x (a+b) := by
  cases a with
  | zero => simp [pathRecurrence]
  | succ a =>
    cases b with
    | zero => simp [pathRecurrence]
    | succ b =>
      rw [show a+1+(b+1) = a+b+2 by omega, pathRecurrence_concat]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hx
        (zero_le_one.trans (pathRecurrence_one_le hx a))) (zero_le_one.trans (pathRecurrence_one_le hx b)))

/-- The ratio of the path continuant to the product of the component continuants
is bounded below using only the ordinary path recurrence and concatenation. -/
theorem pathRecurrence_deficit_ratio {x : ℝ} (hx : 0 ≤ x) (l : List ℕ)
    (hl : ∀ n ∈ l, 0 < n) :
    (1 + x * (l.length : ℝ) / (1+x)) * (l.map (pathRecurrence x)).prod ≤
      pathRecurrence x (l.sum+1) := by
  have hp (n : ℕ) : 0 ≤ pathRecurrence x n := zero_le_one.trans (pathRecurrence_one_le hx n)
  have hm (m : List ℕ) : (m.map (pathRecurrence x)).prod ≤ pathRecurrence x m.sum := by
    induction m with
    | nil => simp [pathRecurrence]
    | cons a m ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact (mul_le_mul_of_nonneg_left ih (hp a)).trans (pathRecurrence_append_ge_mul hx a m.sum)
  have hd : 0 < 1+x := by positivity
  induction l with
  | nil => simp [pathRecurrence]
  | cons b l ih =>
    have hb : 0 < b := hl b (List.mem_cons_self ..)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    specialize ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    let P := (l.map (pathRecurrence x)).prod
    have hP : 0 ≤ P := by
      apply List.prod_nonneg
      intro y hy
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hy
      exact hp n
    have hu : pathRecurrence x (k+1) / (1+x) ≤ pathRecurrence x k :=
      (div_le_iff₀ hd).mpr (by simpa [mul_comm] using pathRecurrence_succ_le_mul hx k)
    have h₁ := mul_le_mul_of_nonneg_right ih (hp (k+1))
    have h₂ : x * (P * (pathRecurrence x (k+1) / (1+x))) ≤
        x * (pathRecurrence x l.sum * pathRecurrence x k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hm l) hu (div_nonneg (hp _) hd.le) (hp l.sum)) hx
    have hcat : pathRecurrence x ((k+1)+l.sum+1) =
        pathRecurrence x (l.sum+1) * pathRecurrence x (k+1) +
          x * pathRecurrence x l.sum * pathRecurrence x k := by
      rw [show k+1+l.sum+1 = l.sum+k+2 by omega, pathRecurrence_concat]
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    change (1+x*((l.length : ℝ)+1)/(1+x)) * (pathRecurrence x (k+1) * P) ≤ _
    rw [hcat]
    unfold P at h₁ h₂ ⊢
    calc
      _ = (1+x*(l.length:ℝ)/(1+x)) * (l.map (pathRecurrence x)).prod * pathRecurrence x (k+1) +
        x * ((l.map (pathRecurrence x)).prod * (pathRecurrence x (k+1)/(1+x))) := by ring
      _ ≤ _ := by linarith only [h₁, h₂]

private theorem path_resolvent_formula {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    adjResolvent (pathGraph n) x = 2 * ((n-1 : ℝ) * x - Real.log (pathRecurrence x n)) := by
  classical
  have hP := isTree_pathGraph.mpr hn.ne'
  let z := (Real.sqrt x : ℂ) * Complex.I
  have hz : -(z^2) = (x : ℂ) := neg_sq_imag_sqrt hx
  rw [adjResolvent_eq_energy_two_sub_log _ hP.colorable_two z hx hz,
    adjacencyDet_pathGraph_re z n hz, energy_two_eq_edges]
  have he := hP.ncard_edgeSet_add_one
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Nat.card_eq_fintype_card,
    Nat.card_fin] at he
  have he' : (Nat.card (pathGraph n).edgeSet : ℝ) + 1 = n := by exact_mod_cast he
  nlinarith

/-- Lemma 3.5, with a factor of two for the full squared adjacency spectrum. -/
theorem adjResolvent_path_deficit {x : ℝ} (hx : 0 ≤ x) (l : List ℕ)
    (hl : ∀ n ∈ l, 0 < n) :
    adjResolvent (pathGraph (l.sum+1)) x - (l.map (fun n => adjResolvent (pathGraph n) x)).sum ≤
      2 * resolventKernel (((l.length : ℝ)+1)*x) := by
  let P := (l.map (pathRecurrence x)).prod
  have hP : 0 < P := by
    apply List.prod_pos
    intro y hy
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hy
    exact zero_lt_one.trans_le (pathRecurrence_one_le hx n)
  have hsum : (l.map (fun n => adjResolvent (pathGraph n) x)).sum =
      2 * (((l.sum : ℝ)-(l.length : ℝ))*x - Real.log P) := by
    induction l with
    | nil => simp [P]
    | cons a l ih =>
      have ha := hl a (List.mem_cons_self ..)
      have hpos : 0 < pathRecurrence x a := zero_lt_one.trans_le (pathRecurrence_one_le hx a)
      have hpos' : 0 < (l.map (pathRecurrence x)).prod := by
        apply List.prod_pos
        intro y hy
        obtain ⟨n, _, rfl⟩ := List.mem_map.mp hy
        exact zero_lt_one.trans_le (pathRecurrence_one_le hx n)
      simp only [P, List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, Nat.cast_succ,
        Nat.cast_add] at ih ⊢
      rw [path_resolvent_formula hx ha, ih (fun n hn => hl n (List.mem_cons_of_mem _ hn)) hpos',
        Real.log_mul hpos.ne' hpos'.ne']
      ring
  rw [path_resolvent_formula hx (Nat.succ_pos _), hsum, Nat.cast_succ]
  let a : ℝ := 1 + x * (l.length : ℝ)/(1+x)
  have ha : 0 < a := by unfold a; positivity
  have hrat : a * P ≤ pathRecurrence x (l.sum+1) := pathRecurrence_deficit_ratio hx l hl
  have hlog := Real.strictMonoOn_log.monotoneOn (mul_pos ha hP) ((mul_pos ha hP).trans_le hrat) hrat
  rw [Real.log_mul ha.ne' hP.ne'] at hlog
  have hbound := resolvent_path_deficit_bound hx (show 0 ≤ (l.length : ℝ) by positivity)
  change (l.length : ℝ)*x - Real.log a ≤ _ at hbound
  linarith only [hlog, hbound]

end PathEnergy
