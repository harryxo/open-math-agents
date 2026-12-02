import OMAStatements.S_mo_336313
import Mathlib

namespace OMA.P_mo_336313

open Cardinal Matrix
open scoped Cardinal

private theorem padic_card_le_continuum (p : ℕ) [Fact p.Prime] :
    Cardinal.mk (Padic p) ≤ 𝔠 := by
  have hsurj : Function.Surjective (Padic.mk (p := p)) := by
    intro z
    induction z using Quotient.inductionOn with
    | h s => exact ⟨s, rfl⟩
  calc
    Cardinal.mk (Padic p) ≤ Cardinal.mk (PadicSeq p) :=
      Cardinal.mk_le_of_surjective hsurj
    _ ≤ Cardinal.mk (ℕ → ℚ) := Cardinal.mk_subtype_le _
    _ = 𝔠 := by
      simpa only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_nat, Cardinal.mkRat]
        using Cardinal.aleph0_power_aleph0

private noncomputable def embed_generated_fields {K E F ι : Type}
    [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F]
    {x : ι → E} {y : ι → F}
    (hx : AlgebraicIndependent K x) (hy : AlgebraicIndependent K y) :
    IntermediateField.adjoin K (Set.range x) →ₐ[K] F :=
  (IntermediateField.adjoin K (Set.range y)).val.comp
    (hy.aevalEquivField.toAlgHom.comp hx.aevalEquivField.symm.toAlgHom)

private theorem padic_embeds_complex (p : ℕ) [Fact p.Prime] :
    Nonempty (Padic p →+* ℂ) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ (Padic p)
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have htcard : Cardinal.mk t = 𝔠 := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      (fun x : t => (x : ℂ)) ht (le_of_eq Cardinal.mkRat)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)]
    exact Cardinal.mk_complex
  have hcard : Cardinal.mk s ≤ Cardinal.mk t :=
    (Cardinal.mk_subtype_le _).trans ((padic_card_le_continuum p).trans_eq htcard.symm)
  have ⟨e⟩ : Nonempty (s ↪ t) := (Cardinal.le_def s t).mp hcard
  let y : s → ℂ := fun a => (e a : ℂ)
  have hy : AlgebraicIndependent ℚ y := ht.1.comp e e.injective
  let L := IntermediateField.adjoin ℚ (Set.range ((↑) : s → Padic p))
  let liftBasis : L →ₐ[ℚ] ℂ := embed_generated_fields hs.1 hy
  letI : Algebra.IsAlgebraic L (Padic p) := hs.isAlgebraic_field
  obtain ⟨f, _⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ℚ) (L := L) (E := Padic p) liftBasis
  exact ⟨f.toRingHom⟩

private noncomputable def standardRepresentation {p : ℕ} [Fact p.Prime]
    (f : Padic p →+* ℂ) :
    Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) (Padic p)) (Fin 2 → ℂ) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (Matrix.SpecialLinearGroup.toLin'.comp (Matrix.SpecialLinearGroup.map f))

private theorem transvection_difference {p : ℕ} [Fact p.Prime] (f : Padic p →+* ℂ)
    {i j : Fin 2} (hij : i ≠ j) (v : Fin 2 → ℂ) :
    standardRepresentation f (Matrix.SpecialLinearGroup.transvection hij 1) v - v =
      v j • Pi.single i 1 := by
  have hmap : (Matrix.SpecialLinearGroup.map f)
      (Matrix.SpecialLinearGroup.transvection hij 1) =
        Matrix.SpecialLinearGroup.transvection hij (1 : ℂ) := by
    apply Subtype.ext
    apply Matrix.ext
    intro a b
    change f (((1 + Matrix.single i j 1) : Matrix (Fin 2) (Fin 2) (Padic p)) a b) =
      ((1 + Matrix.single i j 1) : Matrix (Fin 2) (Fin 2) ℂ) a b
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply,
      map_add, apply_ite, map_one, map_zero]
    by_cases h : i = a ∧ j = b <;> simp [h]
  change Matrix.SpecialLinearGroup.toLin'
    (Matrix.SpecialLinearGroup.map f (Matrix.SpecialLinearGroup.transvection hij 1)) v - v = _
  rw [hmap, Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.single_mulVec_eq]
  simp

private theorem standard_irreducible {p : ℕ} [Fact p.Prime] (f : Padic p →+* ℂ) :
    (standardRepresentation f).IsIrreducible := by
  classical
  letI : Nontrivial (Subrepresentation (standardRepresentation f)) :=
    ⟨⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  have extract {i j : Fin 2} (hij : i ≠ j) {v : Fin 2 → ℂ}
      (hv : v ∈ W.toSubmodule) (hj : v j ≠ 0) : Pi.single i 1 ∈ W.toSubmodule := by
    have hscaled : v j • Pi.single i 1 ∈ W.toSubmodule := by
      rw [← transvection_difference f hij v]
      exact W.toSubmodule.sub_mem
        (W.apply_mem_toSubmodule (Matrix.SpecialLinearGroup.transvection hij 1) hv) hv
    simpa [smul_smul, hj] using W.toSubmodule.smul_mem (v j)⁻¹ hscaled
  obtain ⟨v, hv, hvne⟩ : ∃ v ∈ W.toSubmodule, v ≠ 0 := by
    by_contra! h
    apply hW
    apply Subrepresentation.toSubmodule_injective
    exact (Submodule.eq_bot_iff W.toSubmodule).mpr h
  have hcoord : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h
    apply hvne
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hbasis : Pi.single 0 (1 : ℂ) ∈ W.toSubmodule ∧
      Pi.single 1 (1 : ℂ) ∈ W.toSubmodule := by
    rcases hcoord with h0 | h1
    · have h := extract (i := 1) (j := 0) (by decide) hv h0
      exact ⟨extract (i := 0) (j := 1) (by decide) h (by simp), h⟩
    · have h := extract (i := 0) (j := 1) (by decide) hv h1
      exact ⟨h, extract (i := 1) (j := 0) (by decide) h (by simp)⟩
  apply Subrepresentation.toSubmodule_injective
  change W.toSubmodule = ⊤
  apply top_unique
  intro z _
  have hdecomp : z 0 • Pi.single 0 (1 : ℂ) + z 1 • Pi.single 1 (1 : ℂ) = z := by
    funext i
    fin_cases i <;> simp
  rw [← hdecomp]
  exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem (z 0) hbasis.1)
    (W.toSubmodule.smul_mem (z 1) hbasis.2)

end OMA.P_mo_336313

theorem OMA.solution : type_of% @OMA.S_mo_336313.main := by
  intro p hp
  obtain ⟨f⟩ := OMA.P_mo_336313.padic_embeds_complex p
  exact ⟨OMA.P_mo_336313.standardRepresentation f, OMA.P_mo_336313.standard_irreducible f⟩
