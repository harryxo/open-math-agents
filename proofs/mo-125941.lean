import OMAStatements.S_mo_125941
import Mathlib

namespace OMA.P_mo_125941

open OMA.S_mo_125941

noncomputable def e : Fin 6 → ℝ := ![42, 40, 38, 32, 22, 0]

lemma capped_zero (s : Fin 6) : capped 0 s = 0 := by
  simp [capped]

lemma capped_succ (n : ℕ) (s : Fin 6) : capped (n + 1) s = if s = 5 then 0 else
    1 + (capped n (afterHead s) + capped n (afterTail s)) / 2 := by
  simp [capped]

lemma e_nonneg (s : Fin 6) : 0 ≤ e s := by
  fin_cases s <;> simp [e]

lemma e_eq (s : Fin 6) (hs : s ≠ 5) : e s = 1 + (e (afterHead s) + e (afterTail s)) / 2 := by
  fin_cases s <;> simp [e, afterHead, afterTail] at hs ⊢ <;> norm_num

lemma capped_le (n : ℕ) : ∀ s, capped n s ≤ e s := by
  induction n with
  | zero => intro s; rw [capped_zero]; exact e_nonneg s
  | succ n ih =>
    intro s
    rw [capped_succ]
    split_ifs with hs
    · exact e_nonneg s
    · rw [e_eq s hs]
      have h1 := ih (afterHead s)
      have h2 := ih (afterTail s)
      linarith

lemma capped_mono (n : ℕ) : ∀ s, capped n s ≤ capped (n + 1) s := by
  induction n with
  | zero =>
    intro s
    rw [capped_zero, capped_succ]
    split_ifs
    · exact le_refl _
    · rw [capped_zero, capped_zero]; norm_num
  | succ n ih =>
    intro s
    rw [capped_succ n, capped_succ (n + 1)]
    split_ifs
    · exact le_refl _
    · have h1 := ih (afterHead s)
      have h2 := ih (afterTail s)
      linarith

noncomputable def L (s : Fin 6) : ℝ := ⨆ n, capped n s

lemma tendsto_L (s : Fin 6) : Filter.Tendsto (fun n => capped n s) Filter.atTop (nhds (L s)) := by
  apply tendsto_atTop_ciSup
  · exact monotone_nat_of_le_succ (fun n => capped_mono n s)
  · exact ⟨e s, by rintro _ ⟨n, rfl⟩; exact capped_le n s⟩

lemma L_eq (s : Fin 6) (hs : s ≠ 5) : L s = 1 + (L (afterHead s) + L (afterTail s)) / 2 := by
  have h1 : Filter.Tendsto (fun n => capped (n + 1) s) Filter.atTop (nhds (L s)) :=
    (tendsto_L s).comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun n => capped (n + 1) s) Filter.atTop
      (nhds (1 + (L (afterHead s) + L (afterTail s)) / 2)) := by
    have h3 : (fun n => capped (n + 1) s) =
        fun n => 1 + (capped n (afterHead s) + capped n (afterTail s)) / 2 := by
      funext n; rw [capped_succ]; simp [hs]
    rw [h3]
    exact ((tendsto_L _).add (tendsto_L _)).div_const 2 |>.const_add 1
  exact tendsto_nhds_unique h1 h2

lemma L_five : L 5 = 0 := by
  have h1 : Filter.Tendsto (fun n => capped (n + 1) 5) Filter.atTop (nhds (L 5)) :=
    (tendsto_L 5).comp (Filter.tendsto_add_atTop_nat 1)
  have h3 : (fun n => capped (n + 1) (5 : Fin 6)) = fun _ => (0 : ℝ) := by
    funext n; rw [capped_succ]; simp
  rw [h3] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma L_zero : L 0 = 42 := by
  have e0 := L_eq 0 (by decide)
  have e1 := L_eq 1 (by decide)
  have e2 := L_eq 2 (by decide)
  have e3 := L_eq 3 (by decide)
  have e4 := L_eq 4 (by decide)
  have e5 := L_five
  simp only [afterHead, afterTail] at e0 e1 e2 e3 e4
  simp at e0 e1 e2 e3 e4
  linarith

end OMA.P_mo_125941

theorem OMA.solution : type_of% @OMA.S_mo_125941.main := by
  have h := OMA.P_mo_125941.tendsto_L 0
  rw [OMA.P_mo_125941.L_zero] at h
  exact h
