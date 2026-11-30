import OMAStatements.S_mo_357453
import Mathlib

namespace OMA.P_mo_357453

open OMA.S_mo_357453

theorem dihedral_nonab : NonAbelian (DihedralGroup 4) := by
  unfold NonAbelian
  decide

theorem dihedral_P : PropP (DihedralGroup 4) := by
  unfold PropP
  decide

theorem quat_nonab : NonAbelian (QuaternionGroup 2) := by
  unfold NonAbelian
  decide

theorem quat_P : PropP (QuaternionGroup 2) := by
  unfold PropP
  decide

theorem swap_not_P {α : Type} [DecidableEq α] (a0 a1 a2 a3 a4 : α)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4) :
    ¬ PropP (Equiv.Perm α) := by
  intro h
  have hxnc : ∃ w : Equiv.Perm α, w * Equiv.swap a0 a1 ≠ Equiv.swap a0 a1 * w := by
    refine ⟨Equiv.swap a0 a2, fun e => ?_⟩
    have := congrArg (fun f : Equiv.Perm α => f a0) e
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at this
    rw [Equiv.swap_apply_of_ne_of_ne h01.symm h12, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm] at this
    exact h12 this
  have hync : ∃ w : Equiv.Perm α, w * Equiv.swap a2 a3 ≠ Equiv.swap a2 a3 * w := by
    refine ⟨Equiv.swap a2 a4, fun e => ?_⟩
    have := congrArg (fun f : Equiv.Perm α => f a2) e
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at this
    rw [Equiv.swap_apply_of_ne_of_ne h23.symm h34, Equiv.swap_apply_of_ne_of_ne h24.symm h34.symm] at this
    exact h34 this
  have hcomm : Equiv.swap a2 a3 * Equiv.swap a0 a1 = Equiv.swap a0 a1 * Equiv.swap a2 a3 := by
    ext i
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp_all
  have hzx : Equiv.swap a2 a4 * Equiv.swap a0 a1 = Equiv.swap a0 a1 * Equiv.swap a2 a4 := by
    ext i
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp_all
  have hzy := (h _ _ hxnc hync hcomm (Equiv.swap a2 a4)).mpr hzx
  have := congrArg (fun f : Equiv.Perm α => f a2) hzy
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at this
  rw [Equiv.swap_apply_of_ne_of_ne h23.symm h34, Equiv.swap_apply_of_ne_of_ne h24.symm h34.symm] at this
  exact h34 this

theorem perm_not_P (n : ℕ) (hn : 5 ≤ n) : ¬ PropP (Equiv.Perm (Fin n)) :=
  swap_not_P (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])

end OMA.P_mo_357453

theorem OMA.solution : type_of% @OMA.S_mo_357453.main := by
  exact ⟨⟨OMA.P_mo_357453.dihedral_nonab, OMA.P_mo_357453.dihedral_P⟩,
    ⟨OMA.P_mo_357453.quat_nonab, OMA.P_mo_357453.quat_P⟩,
    fun n hn => OMA.P_mo_357453.perm_not_P n hn⟩
