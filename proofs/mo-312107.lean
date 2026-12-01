import OMAStatements.S_mo_312107
import Mathlib

namespace OMA.P_mo_312107

open OMA.S_mo_312107

private theorem lineDifference_zero_iff {n : ℕ} (p : Placement n) (color : Fin 3)
    (i j : Fin n) :
    lineDifference color i j p = 0 ↔ lineValue color (p i) = lineValue color (p j) := by
  simp [lineDifference, sub_eq_zero]

private theorem satisfies_withinBlockSpan {n : ℕ} (parts : Fin 3 → Setoid (Fin n))
    (p : Placement n) :
    p ∈ (withinBlockSpan parts).dualCoannihilator ↔
      ∀ color i j, (parts color).r i j → lineValue color (p i) = lineValue color (p j) := by
  change p ∈ ((withinBlockSpan parts).dualCoannihilator : Set (Placement n)) ↔ _
  rw [withinBlockSpan, Submodule.coe_dualCoannihilator_span]
  constructor
  · intro hp color i j hij
    exact (lineDifference_zero_iff p color i j).mp (hp _ ⟨color, i, j, hij, rfl⟩)
  · rintro hp _ ⟨color, i, j, hij, rfl⟩
    exact (lineDifference_zero_iff p color i j).mpr (hp color i j hij)

private theorem faithful_iff {n : ℕ} (parts : Fin 3 → Setoid (Fin n)) :
    (∃ p : Placement n, Faithful parts p) ↔
      ∀ color i j, ¬ (parts color).r i j → lineDifference color i j ∉ withinBlockSpan parts := by
  constructor
  · rintro ⟨p, hp⟩ color i j hdifferent hspan
    have hp' := (satisfies_withinBlockSpan parts p).mpr
      (fun c k l hkl => (hp c k l).mp hkl)
    have hzero := (Submodule.mem_dualCoannihilator p).mp hp' _ hspan
    exact hdifferent ((hp color i j).mpr ((lineDifference_zero_iff p color i j).mp hzero))
  · intro hspan
    let Separated := {t : Fin 3 × Fin n × Fin n // ¬ (parts t.1).r t.2.1 t.2.2}
    let row (t : Separated) : Module.Dual ℝ (Placement n) :=
      lineDifference t.val.1 t.val.2.1 t.val.2.2
    have hsep (t : Separated) :
        ∃ p ∈ (withinBlockSpan parts).dualCoannihilator, row t p ≠ 0 := by
      by_contra! h
      have hrow : row t ∈ (withinBlockSpan parts).dualCoannihilator.dualAnnihilator :=
        (Submodule.mem_dualAnnihilator _).mpr h
      rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hrow
      exact hspan _ _ _ t.property hrow
    obtain ⟨p, hp, hnonzero⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
      (withinBlockSpan parts).dualCoannihilator row hsep
    refine ⟨p, fun color i j => ⟨(satisfies_withinBlockSpan parts p).mp hp color i j, ?_⟩⟩
    intro heq
    by_contra hdifferent
    exact hnonzero ⟨(color, i, j), hdifferent⟩ ((lineDifference_zero_iff p color i j).mpr heq)

end OMA.P_mo_312107

theorem OMA.solution : type_of% @OMA.S_mo_312107.main := by
  intro n _ parts _
  exact OMA.P_mo_312107.faithful_iff parts
