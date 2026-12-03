import OMAStatements.S_mo_323164
import Mathlib

open OMA.S_mo_323164
open scoped symmDiff

namespace OMA.P_mo_323164

private def single : State Bool :=
  ⟨blockAnt, ∅⟩

-- A translating block fits in four consecutive columns on each row.
private def leftBoundary (row : ℤ) : ℤ :=
  if row ≤ 0 then -2 else if row ≤ 1 then -1 else if row ≤ 3 then 0 else 1

private def fits (p : Cell) : Prop :=
  leftBoundary p.2 ≤ p.1 ∧ p.1 ≤ leftBoundary p.2 + 3

private instance (p : Cell) : Decidable (fits p) := by
  unfold fits
  infer_instance

private def fitsState (s : State Bool) : Prop :=
  (∀ b, fits (s.ants b).cell) ∧ ∀ p ∈ s.black, fits p

private instance (s : State Bool) : Decidable (fitsState s) := by
  unfold fitsState
  infer_instance

-- Check the isolated block for every time up to its first return.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem blockFits : ∀ t : Fin 44, fitsState (run t.val single) := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem blockFirstReturn :
    ∀ t : Fin 44, 0 < t.val →
      (run t.val single).black ≠ ∅ ∨ ∀ b, (run t.val single).ants b ≠ blockAnt false := by
  decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem blockReturns : run 44 single = single := by
  have ha : (run 44 single).ants = single.ants := by
    funext b
    cases b <;> decide
  have hb : (run 44 single).black = single.black := by
    decide
  exact State.mk.injEq .. |>.mpr ⟨ha, hb⟩

private theorem translate_injective (i : ℕ) : Function.Injective (translate i) := by
  intro p q hpq
  have hx := congrArg Prod.fst hpq
  have hy := congrArg Prod.snd hpq
  change p.1 + 4 * (i : ℤ) = q.1 + 4 * (i : ℤ) at hx
  exact Prod.ext (add_right_cancel hx) hy

private theorem translateAnt_injective (i : ℕ) : Function.Injective (translateAnt i) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩ h
  simp only [translateAnt, Ant.mk.injEq] at h ⊢
  exact ⟨translate_injective i h.1, h.2⟩

private theorem eq_block_of_translate_eq {i j : ℕ} {p q : Cell}
    (hp : fits p) (hq : fits q) (h : translate i p = translate j q) : i = j := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change p.1 + 4 * (i : ℤ) = q.1 + 4 * (j : ℤ) at hx
  change p.2 = q.2 at hy
  have hy' : leftBoundary p.2 = leftBoundary q.2 := congrArg leftBoundary hy
  rcases hp with ⟨hp₁, hp₂⟩
  rcases hq with ⟨hq₁, hq₂⟩
  omega

private theorem advance_translate (i : ℕ) (black : Bool) (a : Ant) :
    advance black (translateAnt i a) = translateAnt i (advance black a) := by
  simp [advance, translateAnt, OMA.S_mo_323164.translate, add_assoc, add_left_comm, add_comm]

private def assemble (n : ℕ) (s : State Bool) : State (Fin n × Bool) :=
  ⟨fun i => translateAnt i.1.val (s.ants i.2),
    (Finset.univ : Finset (Fin n)).biUnion fun i => s.black.image (translate i.val)⟩

private theorem assemble_single (n : ℕ) : assemble n single = initial n := by
  have hb : (assemble n single).black = (initial n).black := by
    ext p
    simp [assemble, single, initial]
  exact State.mk.injEq .. |>.mpr ⟨rfl, hb⟩

private theorem mem_assemble_black {n : ℕ} {s : State Bool} {x : Cell} :
    x ∈ (assemble n s).black ↔ ∃ (i : Fin n) (p : Cell), p ∈ s.black ∧ translate i.val p = x := by
  simp [assemble, Finset.mem_image]

private theorem mem_occupied {ι : Type} [Fintype ι] {s : State ι} {p : Cell} :
    p ∈ occupied s ↔ ∃ i, (s.ants i).cell = p := by
  simp [occupied, Finset.mem_image]

private theorem mem_assemble_occupied {n : ℕ} {s : State Bool} {x : Cell} :
    x ∈ occupied (assemble n s) ↔ ∃ (i : Fin n) (p : Cell), p ∈ occupied s ∧ translate i.val p = x := by
  simp only [mem_occupied, assemble, translateAnt]
  constructor
  · rintro ⟨⟨i, b⟩, hb⟩
    exact ⟨i, _, ⟨b, rfl⟩, hb⟩
  · rintro ⟨i, _, ⟨b, rfl⟩, hp⟩
    exact ⟨(i, b), hp⟩

private theorem translated_mem_iff {n : ℕ} {i : Fin n} {p : Cell} (hp : fits p)
    {cells : Finset Cell} (hcells : ∀ q ∈ cells, fits q) :
    (∃ (j : Fin n) (q : Cell), q ∈ cells ∧ translate j.val q = translate i.val p) ↔ p ∈ cells := by
  constructor
  · rintro ⟨j, q, hq, h⟩
    have hji : j = i := Fin.ext (eq_block_of_translate_eq (hcells q hq) hp h)
    subst j
    simpa only [translate_injective i.val h] using hq
  · intro h
    exact ⟨i, p, h, rfl⟩

private theorem step_assemble (n : ℕ) (s : State Bool) (hs : fitsState s) :
    step (assemble n s) = assemble n (step s) := by
  have hocc : ∀ q ∈ occupied s, fits q := by
    intro q hq
    obtain ⟨b, rfl⟩ := mem_occupied.mp hq
    exact hs.1 b
  have hb (i : Fin n) (p : Cell) (hp : fits p) :
      translate i.val p ∈ (assemble n s).black ↔ p ∈ s.black :=
    mem_assemble_black.trans (translated_mem_iff hp hs.2)
  have ho (i : Fin n) (p : Cell) (hp : fits p) :
      translate i.val p ∈ occupied (assemble n s) ↔ p ∈ occupied s :=
    mem_assemble_occupied.trans (translated_mem_iff hp hocc)
  have hstep (i : Fin n) (p : Cell) (hp : fits p) :
      translate i.val p ∈ (step (assemble n s)).black ↔ p ∈ (step s).black := by
    simp only [step, Finset.mem_symmDiff, hb i p hp, ho i p hp]
  have hants : (step (assemble n s)).ants = (assemble n (step s)).ants := by
    funext x
    rcases x with ⟨i, b⟩
    change advance (decide (translate i.val (s.ants b).cell ∈ (assemble n s).black))
        (translateAnt i.val (s.ants b)) =
      translateAnt i.val (advance (decide ((s.ants b).cell ∈ s.black)) (s.ants b))
    rw [decide_eq_decide.mpr (hb i (s.ants b).cell (hs.1 b)), advance_translate]
  have hblack : (step (assemble n s)).black = (assemble n (step s)).black := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ (assemble n s).black ∨ x ∈ occupied (assemble n s) := by
        rcases Finset.mem_symmDiff.mp hx with h | h
        · exact Or.inl h.1
        · exact Or.inr h.1
      obtain ⟨i, p, hp, rfl⟩ :
          ∃ (i : Fin n) (p : Cell), fits p ∧ translate i.val p = x := by
        rcases hx' with h | h
        · obtain ⟨i, p, hp, he⟩ := mem_assemble_black.mp h
          exact ⟨i, p, hs.2 p hp, he⟩
        · obtain ⟨i, p, hp, he⟩ := mem_assemble_occupied.mp h
          exact ⟨i, p, hocc p hp, he⟩
      exact mem_assemble_black.mpr ⟨i, p, (hstep i p hp).mp hx, rfl⟩
    · intro hx
      obtain ⟨i, p, hp, rfl⟩ := mem_assemble_black.mp hx
      have hfit : fits p := by
        rcases Finset.mem_symmDiff.mp hp with h | h
        · exact hs.2 p h.1
        · exact hocc p h.1
      exact (hstep i p hfit).mpr hp
  exact State.mk.injEq .. |>.mpr ⟨hants, hblack⟩

private theorem run_succ {ι : Type} [Fintype ι] (t : ℕ) (s : State ι) :
    run (t + 1) s = step (run t s) :=
  Function.iterate_succ_apply' _ _ _

private theorem run_add {ι : Type} [Fintype ι] (a b : ℕ) (s : State ι) :
    run (a + b) s = run a (run b s) :=
  Function.iterate_add_apply _ _ _ _

private theorem run_assembled (n t : ℕ) (ht : t ≤ 44) :
    run t (initial n) = assemble n (run t single) := by
  induction t with
  | zero => exact (assemble_single n).symm
  | succ t ih =>
    rw [run_succ, run_succ, ih (by omega)]
    exact step_assemble n (run t single) (blockFits ⟨t, by omega⟩)

private theorem colonyReturns (n : ℕ) : run 44 (initial n) = initial n := by
  rw [run_assembled n 44 le_rfl, blockReturns, assemble_single]

private theorem run_mod_period {ι : Type} [Fintype ι] (s : State ι)
    (hs : run 44 s = s) (t : ℕ) : run t s = run (t % 44) s := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < 44
    · rw [Nat.mod_eq_of_lt ht]
    · have he : t - 44 + 44 = t := by omega
      calc
        run t s = run (t - 44 + 44) s := by rw [he]
        _ = run (t - 44) s := by rw [run_add, hs]
        _ = run ((t - 44) % 44) s := ih _ (by omega)
        _ = run (t % 44) s := by rw [← Nat.mod_eq_sub_mod (by omega : 44 ≤ t)]

private theorem colonyDoesNotReturn (n t : ℕ) (hn : 0 < n) (ht₀ : 0 < t) (ht₄₄ : t < 44) :
    ¬ sameConfiguration (run t (initial n)) (initial n) := by
  rw [run_assembled n t (by omega)]
  intro h
  let i : Fin n := ⟨0, hn⟩
  rcases blockFirstReturn ⟨t, ht₄₄⟩ ht₀ with hblack | hpose
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hblack
    have hx : translate i.val p ∈ (assemble n (run t single)).black :=
      mem_assemble_black.mpr ⟨i, p, hp, rfl⟩
    simp [h.1, initial] at hx
  · have hi : translateAnt i.val (blockAnt false) ∈ Finset.univ.image (initial n).ants :=
      Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _, rfl⟩
    rw [← h.2] at hi
    obtain ⟨⟨j, b⟩, _, hj⟩ := Finset.mem_image.mp hi
    change translateAnt j.val ((run t single).ants b) = translateAnt i.val (blockAnt false) at hj
    have hcells := congrArg Ant.cell hj
    have hjp := (blockFits ⟨t, ht₄₄⟩).1 b
    have hip : fits (blockAnt false).cell := by decide
    have hji : j = i := Fin.ext (eq_block_of_translate_eq hjp hip hcells)
    subst j
    exact hpose b (translateAnt_injective i.val hj)

end OMA.P_mo_323164

open OMA.P_mo_323164

theorem OMA.solution : type_of% @OMA.S_mo_323164.main := by
  intro n hn
  have hreturn := colonyReturns n
  refine ⟨⟨⟨by decide, ?_⟩, ?_⟩, ?_⟩
  · rw [hreturn]
    exact ⟨rfl, rfl⟩
  · intro t ht
    by_contra! hlt
    exact colonyDoesNotReturn n t hn ht.1 hlt ht.2
  · intro i j hij a b t u
    rw [run_mod_period _ hreturn t, run_mod_period _ hreturn u]
    have ht : t % 44 < 44 := Nat.mod_lt _ (by decide)
    have hu : u % 44 < 44 := Nat.mod_lt _ (by decide)
    rw [run_assembled n _ ht.le, run_assembled n _ hu.le]
    intro h
    exact hij (Fin.ext (eq_block_of_translate_eq ((blockFits ⟨_, ht⟩).1 a)
      ((blockFits ⟨_, hu⟩).1 b) h))
