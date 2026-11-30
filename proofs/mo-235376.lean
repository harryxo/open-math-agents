import OMAStatements.S_mo_235376
import Mathlib

namespace OMA.P_mo_235376

abbrev C4 := Multiplicative (ZMod 4)

abbrev G := ℕ → C4

def P (i j : ℕ) (a : C4) : Prop :=
  (2 * j + 2 ≤ i → a = 1) ∧ (2 * j + 1 = i → a ^ 2 = 1)

def H (i : ℕ) : Subgroup G where
  carrier := {f | ∀ j, P i j (f j)}
  mul_mem' := by
    intro a b ha hb j
    obtain ⟨h1, h2⟩ := ha j
    obtain ⟨h3, h4⟩ := hb j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [Pi.mul_apply, h1 h, h3 h]
    · rw [Pi.mul_apply, mul_pow, h2 h, h4 h, one_mul]
  one_mem' := by
    intro j
    exact ⟨fun _ => rfl, fun _ => one_pow 2⟩
  inv_mem' := by
    intro a ha j
    obtain ⟨h1, h2⟩ := ha j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [Pi.inv_apply, h1 h]
    · rw [Pi.inv_apply, inv_pow, h2 h, inv_one]

theorem mem_H (i : ℕ) (f : G) : f ∈ H i ↔ ∀ j, P i j (f j) := Iff.rfl

def Sq (K : Type) [Group K] : Prop := ∀ x : K, x ^ 2 = 1 → ∃ y : K, y ^ 2 = x

theorem sq_transfer {A B : Type} [Group A] [Group B] (e : A ≃* B) (hB : Sq B) : Sq A := by
  intro x hx
  obtain ⟨y, hy⟩ := hB (e x) (by rw [← map_pow, hx, map_one])
  refine ⟨e.symm y, ?_⟩
  rw [← map_pow, hy, MulEquiv.symm_apply_apply]

theorem c4_root : ∀ a : C4, a ^ 2 = 1 → (if a = 1 then (1 : C4) else Multiplicative.ofAdd 1) ^ 2 = a := by
  decide

theorem c4_ne : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ≠ 1 := by decide

theorem c4_two_sq : (Multiplicative.ofAdd (2 : ZMod 4)) ^ 2 = 1 := by decide

theorem c4_two_ne : (Multiplicative.ofAdd (2 : ZMod 4)) ≠ 1 := by decide

theorem sq_even (m : ℕ) : Sq (H (2 * m)) := by
  intro x hx
  let y : G := fun j => if (x : G) j = 1 then (1 : C4) else Multiplicative.ofAdd 1
  have hx' : ∀ j, ((x : G) j) ^ 2 = 1 := by
    intro j
    have := congrArg (fun z : H (2 * m) => (z : G) j) hx
    simpa using this
  have hy : y ∈ H (2 * m) := by
    intro j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : (x : G) j = 1 := ((x.2 j).1 h)
      simp [y, this]
    · omega
  refine ⟨⟨y, hy⟩, ?_⟩
  apply Subtype.ext
  funext j
  simp only [SubgroupClass.coe_pow, Pi.pow_apply]
  exact c4_root _ (hx' j)

theorem not_sq_odd (m : ℕ) : ¬ Sq (H (2 * m + 1)) := by
  intro hS
  have hmem : (Pi.mulSingle m (Multiplicative.ofAdd (2 : ZMod 4)) : G) ∈ H (2 * m + 1) := by
    intro j
    by_cases hj : j = m
    · subst hj
      refine ⟨fun h => by omega, fun _ => ?_⟩
      simp [c4_two_sq]
    · refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simp [Pi.mulSingle_apply, hj]
      · simp [Pi.mulSingle_apply, hj]
  obtain ⟨y, hy⟩ := hS ⟨_, hmem⟩ (by
    apply Subtype.ext
    funext j
    by_cases hj : j = m
    · subst hj
      simp [c4_two_sq]
    · simp [Pi.mulSingle_apply, hj])
  have h1 := congrArg (fun z : H (2 * m + 1) => (z : G) m) hy
  simp only [SubgroupClass.coe_pow, Pi.pow_apply, Pi.mulSingle_eq_same] at h1
  have h2 : ((y : G) m) ^ 2 = 1 := (y.2 m).2 rfl
  rw [h2] at h1
  exact c4_two_ne h1.symm

theorem H_le (i : ℕ) : H (i + 1) ≤ H i := by
  intro f hf j
  obtain ⟨h1, h2⟩ := hf j
  refine ⟨fun h => h1 (by omega), fun h => ?_⟩
  rw [h1 (by omega), one_pow]

theorem H_lt (i : ℕ) : H (i + 1) < H i := by
  refine lt_of_le_of_ne (H_le i) ?_
  intro heq
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmem : (Pi.mulSingle m (Multiplicative.ofAdd (1 : ZMod 4)) : G) ∈ H i := by
      intro j
      by_cases hj : j = m
      · subst hj
        exact ⟨fun h => by omega, fun h => by omega⟩
      · exact ⟨fun _ => by simp [Pi.mulSingle_apply, hj],
          fun _ => by simp [Pi.mulSingle_apply, hj]⟩
    rw [← heq] at hmem
    have := (hmem m).2 (by omega)
    simp only [Pi.mulSingle_eq_same] at this
    exact c4_ne this
  · have hmem : (Pi.mulSingle m (Multiplicative.ofAdd (2 : ZMod 4)) : G) ∈ H i := by
      intro j
      by_cases hj : j = m
      · subst hj
        exact ⟨fun h => by omega, fun _ => by simp [c4_two_sq]⟩
      · exact ⟨fun _ => by simp [Pi.mulSingle_apply, hj],
          fun _ => by simp [Pi.mulSingle_apply, hj]⟩
    rw [← heq] at hmem
    have := (hmem m).1 (by omega)
    simp only [Pi.mulSingle_eq_same] at this
    exact c4_two_ne this

def shiftBack (g : G) : G := fun j => Nat.casesOn j 1 (fun k => g k)

def shiftIso (i : ℕ) : H (i + 2) ≃* H i where
  toFun f := ⟨fun j => (f : G) (j + 1), by
    intro j
    obtain ⟨h1, h2⟩ := f.2 (j + 1)
    exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩⟩
  invFun g := ⟨shiftBack (g : G), by
    intro j
    cases j with
    | zero => exact ⟨fun _ => rfl, fun _ => one_pow 2⟩
    | succ k =>
      obtain ⟨h1, h2⟩ := g.2 k
      exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext j
    cases j with
    | zero =>
      exact ((f.2 0).1 (by omega)).symm
    | succ k => rfl
  right_inv g := by
    apply Subtype.ext
    funext j
    rfl
  map_mul' a b := by
    apply Subtype.ext
    funext j
    rfl

end OMA.P_mo_235376

open OMA.P_mo_235376 in
theorem OMA.solution : type_of% @OMA.S_mo_235376.main := by
  refine ⟨G, inferInstance, H, 2, by norm_num, ?_, H_lt, ?_, fun i => ⟨shiftIso i⟩, ?_⟩
  · rw [eq_top_iff]
    intro f _ j
    exact ⟨fun h => by omega, fun h => by omega⟩
  · intro i
    exact Subgroup.normal_of_comm _
  · intro i
    refine ⟨fun φ => ?_⟩
    rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : i = 2 * m := by omega
      subst h1
      exact not_sq_odd m (sq_transfer φ (sq_even m))
    · have h1 : i = 2 * m + 1 := by omega
      subst h1
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [h2] at φ
      exact not_sq_odd m (sq_transfer φ.symm (sq_even (m + 1)))
