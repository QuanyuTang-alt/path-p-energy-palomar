module

public import PathEnergy.Moments
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! The walk injection behind the endpoint moment bound of Lemma 6.3. -/

public noncomputable section

open SimpleGraph Matrix
open scoped BigOperators

namespace PathEnergy

private def stepUp {n : ℕ} {v w : Fin n} (p : (pathGraph n).Walk v w) (i : ℕ) : Prop :=
  (p.getVert i).val < (p.getVert (i+1)).val

private instance stepUpDecidable {n : ℕ} {v w : Fin n} (p : (pathGraph n).Walk v w)
    (i : ℕ) : Decidable (stepUp p i) := by unfold stepUp; infer_instance

private theorem step_eq_signed {n : ℕ} {v w : Fin n} (p : (pathGraph n).Walk v w)
    {i : ℕ} (hi : i < p.length) :
    (↑(p.getVert (i+1)).val : ℤ) - ↑(p.getVert i).val = if stepUp p i then 1 else -1 := by
  classical
  have h := pathGraph_adj.mp (p.adj_getVert_succ hi)
  unfold stepUp
  split <;> omega

private theorem cardinal_stepUp {n m : ℕ} {v : Fin n} (p : (pathGraph n).Walk v v)
    (hp : p.length = 2*m) : by
    classical
    exact ((Finset.univ : Finset (Fin (2*m))).filter (fun i => stepUp p i.val)).card = m := by
  classical
  have hsum : (∑ i : Fin (2*m), (if stepUp p i.val then (1:ℤ) else -1)) = 0 := by
    calc
      _ = ∑ i : Fin (2*m), ((↑(p.getVert (i.val+1)).val : ℤ) - ↑(p.getVert i.val).val) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (step_eq_signed p (show i.val < p.length by rw [hp]; exact i.isLt)).symm
      _ = 0 := by
        let f : ℕ → ℤ := fun i => (p.getVert i).val
        change (∑ i : Fin (2*m), (f (i.val+1) - f i.val)) = 0
        rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i), Finset.sum_range_sub f, ← hp]
        simp [f, Walk.getVert_length]
  let U := (Finset.univ : Finset (Fin (2*m))).filter (fun i => stepUp p i.val)
  have hs : (∑ i : Fin (2*m), (if stepUp p i.val then (1:ℤ) else -1)) =
      2*(U.card : ℤ) - (2*(m:ℤ)) := by
    have ht (i : Fin (2*m)) : (if stepUp p i.val then (1:ℤ) else -1) =
        2*(if stepUp p i.val then (1:ℤ) else 0) - 1 := by split <;> norm_num
    simp_rw [ht]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [U, Nat.cast_mul]
  rw [hs] at hsum
  change U.card = m
  omega

/-- A closed path walk visiting the last vertex is encoded by its positive steps.
The starting vertex is recovered from the maximal relative displacement. -/
theorem card_path_closedWalks_visiting_last (n m : ℕ) : by
    classical
    exact Fintype.card {x : (Σ v : Fin (n+1), {p : (pathGraph (n+1)).Walk v v // p.length = 2*m}) //
      Fin.last n ∈ x.2.val.support} ≤ (2*m).choose m := by
  classical
  let X := {x : (Σ v : Fin (n+1), {p : (pathGraph (n+1)).Walk v v // p.length = 2*m}) //
    Fin.last n ∈ x.2.val.support}
  let Y := {s : Finset (Fin (2*m)) // s.card = m}
  let f (x : X) : Y := ⟨Finset.univ.filter (fun i => stepUp x.val.2.val i.val),
    cardinal_stepUp x.val.2.val x.val.2.property⟩
  have hfc : Fintype.card Y = (2*m).choose m := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  rw [← hfc]
  apply Fintype.card_le_of_injective f
  rintro ⟨⟨v,p,hp⟩,hv⟩ ⟨⟨w,q,hq⟩,hw⟩ hf
  have hf' : (Finset.univ.filter fun i : Fin (2*m) => stepUp p i.val) =
      (Finset.univ.filter fun i : Fin (2*m) => stepUp q i.val) :=
    congrArg (fun (s : Y) => s.val) hf
  have hstep (i : ℕ) (hi : i < 2*m) : stepUp p i ↔ stepUp q i := by
    have he := Finset.ext_iff.mp hf' ⟨i,hi⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using he
  have hshift (i : ℕ) (hi : i ≤ 2*m) :
      (↑(p.getVert i).val : ℤ) - ↑(q.getVert i).val = (v.val : ℤ) - w.val := by
    induction i with
    | zero => simp only [Walk.getVert_zero]
    | succ i ih =>
      have h := hstep i (by omega)
      have hh := step_eq_signed p (i := i) (by omega)
      have hh' := step_eq_signed q (i := i) (by omega)
      by_cases hu : stepUp p i
      · rw [ite_eq_left hu] at hh
        rw [ite_eq_left (h.mp hu)] at hh'
        omega
      · rw [ite_eq_right hu] at hh
        rw [ite_eq_right (fun hq' => hu (h.mpr hq'))] at hh'
        omega
  obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  obtain ⟨j, hj, hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  change i ≤ p.length at hil
  change j ≤ q.length at hjl
  change p.getVert i = Fin.last n at hi
  change q.getVert j = Fin.last n at hj
  have hsi := hshift i (hil.trans_eq hp)
  have hsj := hshift j (hjl.trans_eq hq)
  simp only [hi, Fin.val_last] at hsi
  simp only [hj, Fin.val_last] at hsj
  have hval : v.val = w.val := by
    have hb₁ := (q.getVert i).isLt
    have hb₂ := (p.getVert j).isLt
    omega
  have he : v = w := Fin.ext hval
  subst w
  have hpq : p = q := by
    apply Walk.ext_getVert_le_length (hp.trans hq.symm)
    intro k hk
    apply Fin.ext
    have he := hshift k (by omega)
    omega
  subst q
  rfl

private def pathInitEmbedding (n : ℕ) : pathGraph n ↪g pathGraph (n+1) where
  toEmbedding := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  map_rel_iff' := by intro i j; simp only [pathGraph_adj]; rfl

private theorem card_path_closedWalks_avoiding_last (n k : ℕ) : by
    classical
    exact Fintype.card {x : (Σ v : Fin (n+1), {p : (pathGraph (n+1)).Walk v v // p.length = k}) //
      Fin.last n ∉ x.2.val.support} =
      Fintype.card (Σ v : Fin n, {p : (pathGraph n).Walk v v // p.length = k}) := by
  classical
  let e := pathInitEmbedding n
  let X := Σ v : Fin n, {p : (pathGraph n).Walk v v // p.length = k}
  let Y := {x : (Σ v : Fin (n+1), {p : (pathGraph (n+1)).Walk v v // p.length = k}) //
    Fin.last n ∉ x.2.val.support}
  have he (v : Fin n) : e v = v.castSucc := rfl
  let f (x : X) : Y := ⟨⟨e x.1, ⟨x.2.val.map e.toHom, (x.2.val.length_map e.toHom).trans x.2.property⟩⟩, by
    change Fin.last n ∉ (x.2.val.map e.toHom).support
    rw [Walk.support_map]
    rintro h
    obtain ⟨v, _, hv⟩ := List.mem_map.mp h
    change e v = Fin.last n at hv
    rw [he] at hv
    exact Fin.castSucc_ne_last _ hv⟩
  have hfinj : Function.Injective f := by
    rintro ⟨v,p,hp⟩ ⟨w,q,hq⟩ h
    have heq : (⟨e v, ⟨p.map e.toHom, _⟩⟩ : Σ v : Fin (n+1),
        {p : (pathGraph (n+1)).Walk v v // p.length = k}) = ⟨e w, ⟨q.map e.toHom, _⟩⟩ :=
      congrArg (fun x : Y => x.val) h
    have hvw : v = w := e.injective (congrArg Sigma.fst heq)
    subst w
    have hmap : p.map e.toHom = q.map e.toHom := congrArg Subtype.val (Sigma.mk.inj_iff.mp heq).2.eq
    have hpq := Walk.map_injective_of_injective (f := e.toHom) e.injective v v hmap
    subst q
    rfl
  have hfsurj : Function.Surjective f := by
    rintro ⟨⟨v,p,hp⟩, havoid⟩
    change Fin.last n ∉ p.support at havoid
    let s : Set (Fin (n+1)) := {i | i.val < n}
    have hs (i : Fin (n+1)) (hi : i ∈ p.support) : i ∈ s := by
      change i.val < n
      by_contra! h
      exact havoid ((Fin.ext (show i.val = (Fin.last n).val by simp; omega) : i = Fin.last n) ▸ hi)
    let iso : (pathGraph (n+1)).induce s ≃g pathGraph n :=
      { toEquiv := ⟨fun i => ⟨i.val.val,i.property⟩, fun i => ⟨i.castSucc,i.isLt⟩,
          fun _ => rfl, fun _ => rfl⟩
        map_rel_iff' := by intro i j; simp only [induce_adj, pathGraph_adj]; rfl }
    let P := p.induce s hs
    let q := P.map iso.toHom
    have hP : P.length = k := by
      have h := Walk.length_map (Embedding.induce s).toHom P
      change (P.map (Embedding.induce s).toHom).length = _ at h
      rw [show P.map (Embedding.induce s).toHom = p from Walk.map_induce p hs] at h
      exact h.symm.trans hp
    refine ⟨⟨iso ⟨v,hs v p.start_mem_support⟩,⟨q,(Walk.length_map iso.toHom P).trans hP⟩⟩,?_⟩
    let H : (pathGraph (n+1)).induce s →g pathGraph (n+1) := (Embedding.induce s).toHom
    have hh (i : s) : (e.toHom.comp iso.toHom) i = H i := Fin.ext rfl
    have hv : e (iso ⟨v,hs v p.start_mem_support⟩) = v := Fin.ext rfl
    apply Subtype.ext
    apply Sigma.ext hv
    cases hv
    apply heq_of_eq
    apply Subtype.ext
    change (P.map iso.toHom).map e.toHom = p
    rw [Walk.map_map]
    apply Walk.ext_getVert_le_length ((Walk.length_map _ P).trans (hP.trans hp.symm))
    intro i _
    rw [Walk.getVert_map, hh]
    have hmap : P.map H = p := Walk.map_induce p hs
    exact (Walk.getVert_map H P i).symm.trans (congrArg (fun w => w.getVert i) hmap)
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hfinj,hfsurj⟩)).symm

private theorem path_trace_eq_card_closedWalks (n k : ℕ) : by
    classical
    exact (((pathGraph n).adjMatrix ℝ)^k).trace =
      (Fintype.card (Σ v : Fin n, {p : (pathGraph n).Walk v v // p.length = k}) : ℝ) := by
  classical
  rw [Matrix.trace, Fintype.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => (pathGraph n).adjMatrix_pow_apply_eq_card_walk k i i)

/-- Appending an endpoint creates at most as many closed even walks as there are
balanced sign words. This gives the trace estimate used in Lemma 6.3. -/
theorem path_energy_even_endpoint_bound (n m : ℕ) :
    pathEnergy (n+1) (↑(2*m) : ℝ) - pathEnergy n (↑(2*m) : ℝ) ≤ ((2*m).choose m : ℝ) := by
  classical
  let W (a : ℕ) := Σ v : Fin a, {p : (pathGraph a).Walk v v // p.length = 2*m}
  let P (x : W (n+1)) := Fin.last n ∈ x.2.val.support
  have hf : Fintype.card {x : W (n+1) // P x} ≤ (2*m).choose m :=
    card_path_closedWalks_visiting_last n m
  have he : Fintype.card {x : W (n+1) // ¬ P x} = Fintype.card (W n) :=
    card_path_closedWalks_avoiding_last n (2*m)
  have hc := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum, he] at hc
  have hn : Fintype.card (W (n+1)) ≤ Fintype.card (W n) + (2*m).choose m := by omega
  have henergy (j : ℕ) : energy (pathGraph j) (↑(2*m) : ℝ) = (Fintype.card (W j) : ℝ) := by
    have h₁ := energy_even_eq_trace (pathGraph j) m
    have h₂ := path_trace_eq_card_closedWalks j (2*m)
    refine h₁.trans ?_
    refine Eq.trans ?_ h₂
    congr 2
    ext i j'
    simp only [SimpleGraph.adjMatrix_apply]
    by_cases h : (pathGraph j).Adj i j' <;> simp [h]
  unfold pathEnergy
  rw [henergy, henergy]
  exact sub_le_iff_le_add.mpr (by exact_mod_cast (show Fintype.card (W (n+1)) ≤ (2*m).choose m + Fintype.card (W n) by omega))

end PathEnergy
