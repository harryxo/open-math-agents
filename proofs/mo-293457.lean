import OMAStatements.S_mo_293457
import Mathlib

open scoped BigOperators MonoidAlgebra Classical

namespace OMA.P_mo_293457

open OMA.S_mo_293457

variable {G : Type} [Group G] [Fintype G]
variable {W : Type} [AddCommGroup W] [Module ℂ W]

private noncomputable def ofMeasure (Q : G → ℝ) : ℂ[G] :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => (Q g : ℂ))

omit [Group G] in
private theorem coeff_measure (Q : G → ℝ) (g : G) :
    (ofMeasure Q).coeff g = (Q g : ℂ) := rfl

private theorem measure_conv (P Q : G → ℝ) :
    ofMeasure (conv P Q) = ofMeasure P * ofMeasure Q := by
  apply MonoidAlgebra.ext
  ext g
  rw [coeff_measure, MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  simp only [coeff_measure, conv, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem measure_pow (Q : G → ℝ) (k : ℕ) :
    ofMeasure (convPow Q k) = ofMeasure Q ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply MonoidAlgebra.ext
    ext g
    by_cases hg : g = 1 <;>
      simp [coeff_measure, convPow, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, hg]
  | succ k ih => rw [pow_succ, ← ih, ← measure_conv]; rfl

private theorem lift_eq_op (ρ : Representation ℂ G W) (Q : G → ℝ) :
    ρ.asAlgebraHom (ofMeasure Q) = fourierOp ρ Q := by
  rw [ρ.asAlgebraHom_def, MonoidAlgebra.lift_apply]
  exact Finsupp.sum_fintype _ _ (fun _ => zero_smul _ _)

omit [Fintype G] in
private theorem irreducible (ρ : Representation ℂ G W) (hρ : OMA.S_mo_293457.IsIrreducible ρ) :
    Representation.IsIrreducible ρ := by
  have : Nontrivial W := hρ.1
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
  · intro h
    have he : (⊥ : Submodule ℂ W) = ⊤ :=
      congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top he
  · rcases hρ.2 U.toSubmodule (fun g => Submodule.map_le_iff_le_comap.mpr
      fun v hv => U.apply_mem_toSubmodule g hv) with hbot | htop
    · left
      apply (Subrepresentation.toSubmodule_injective (ρ := ρ))
      exact hbot
    · right
      apply (Subrepresentation.toSubmodule_injective (ρ := ρ))
      exact htop

omit [Fintype G] in
private theorem single_comm (x : ℂ[G])
    (hx : ∀ g h : G, x.coeff (h * g * h⁻¹) = x.coeff g) (h : G) :
    x * MonoidAlgebra.single h 1 = MonoidAlgebra.single h 1 * x := by
  apply MonoidAlgebra.ext
  ext g
  simp only [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply,
    mul_one, one_mul]
  simpa [mul_assoc] using hx (h⁻¹ * g) h

omit [Fintype G] in
private theorem exists_scalar (ρ : Representation ℂ G W) [FiniteDimensional ℂ W]
    [Representation.IsIrreducible ρ] (x : ℂ[G])
    (hx : ∀ g h : G, x.coeff (h * g * h⁻¹) = x.coeff g) :
    ∃ z : ℂ, ρ.asAlgebraHom x = algebraMap ℂ (Module.End ℂ W) z := by
  let A : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := ρ.asAlgebraHom x
      isIntertwining' := fun g => by
        change ρ.asAlgebraHom x * ρ g = ρ g * ρ.asAlgebraHom x
        simpa only [map_mul, Representation.asAlgebraHom_single_one] using
          congrArg ρ.asAlgebraHom (single_comm x hx g) }
  obtain ⟨z, hz⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 A
  refine ⟨z, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact (congrArg Representation.IntertwiningMap.toLinearMap hz).symm

private theorem trace_op (ρ : Representation ℂ G W) (Q : G → ℝ) :
    LinearMap.trace ℂ W (fourierOp ρ Q) = ∑ g : G, character ρ g * (Q g : ℂ) := by
  simp only [fourierOp, map_sum, map_smul, character, smul_eq_mul, mul_comm]

omit [Fintype G] in
private theorem trace_scalar [FiniteDimensional ℂ W] (z : ℂ) :
    LinearMap.trace ℂ W (z • (LinearMap.id : W →ₗ[ℂ] W)) =
      z * (Module.finrank ℂ W : ℂ) := by
  rw [map_smul, ← Module.End.one_eq_id, LinearMap.trace_one, smul_eq_mul]

private theorem op_scalar [FiniteDimensional ℂ W] (ρ : Representation ℂ G W)
    (hρ : OMA.S_mo_293457.IsIrreducible ρ) {Q : G → ℝ} (hQ : IsClassFunction Q) :
    fourierOp ρ Q = fourierEigenvalue ρ Q • LinearMap.id := by
  have : Nontrivial W := hρ.1
  have : Representation.IsIrreducible ρ := irreducible ρ hρ
  have hcoeff (g h : G) :
      (ofMeasure Q).coeff (h * g * h⁻¹) = (ofMeasure Q).coeff g := by
    simp only [coeff_measure, hQ g h]
  obtain ⟨z, hz⟩ := exists_scalar ρ (ofMeasure Q) hcoeff
  rw [lift_eq_op, Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id] at hz
  have hd : (Module.finrank ℂ W : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := W)).ne'
  have hsum : (∑ g : G, (Q g : ℂ) * character ρ g) =
      LinearMap.trace ℂ W (fourierOp ρ Q) := by
    rw [trace_op]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  have he : fourierEigenvalue ρ Q = z := by
    rw [fourierEigenvalue, hsum, hz, trace_scalar, mul_comm z, inv_mul_cancel_left₀ hd]
  rw [he, hz]

private theorem op_pow (ρ : Representation ℂ G W) (Q : G → ℝ) (k : ℕ) :
    fourierOp ρ (convPow Q k) = (fourierOp ρ Q) ^ k := by
  rw [← lift_eq_op, measure_pow, map_pow, lift_eq_op]

private theorem char_diff (ρ : Representation ℂ G W) (P Q : G → ℝ) :
    (∑ g : G, character ρ g * ((P g - Q g : ℝ) : ℂ)) =
      LinearMap.trace ℂ W (fourierOp ρ P - fourierOp ρ Q) := by
  simp only [map_sub, trace_op, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]

private theorem uniform_mass (G : Type) [Group G] [Fintype G] :
    ∑ g : G, (uniformMeasure G g : ℂ) = 1 := by
  simp [uniformMeasure, Fintype.card_ne_zero]

private theorem op_trivial (ρ : Representation ℂ G W) (hρ : IsTrivialRep ρ)
    (Q : G → ℝ) (hmass : ∑ g : G, (Q g : ℂ) = 1) :
    fourierOp ρ Q = 1 := by
  calc
    fourierOp ρ Q = ∑ g : G, (Q g : ℂ) • (LinearMap.id : W →ₗ[ℂ] W) := by
      exact Finset.sum_congr rfl fun g _ => by rw [hρ g]
    _ = 1 := by rw [← Finset.sum_smul, hmass, one_smul, Module.End.one_eq_id]

private theorem uniform_zero [FiniteDimensional ℂ W] (ρ : Representation ℂ G W)
    (hρ : OMA.S_mo_293457.IsIrreducible ρ) (hnt : ¬ IsTrivialRep ρ) :
    fourierOp ρ (uniformMeasure G) = 0 := by
  have hscalar := op_scalar ρ hρ (Q := uniformMeasure G) (by intro g h; rfl)
  let z := fourierEigenvalue ρ (uniformMeasure G)
  have hz : z = 0 := by
    by_contra hne
    apply hnt
    intro g
    have hu : MonoidAlgebra.single g 1 * ofMeasure (uniformMeasure G) =
        ofMeasure (uniformMeasure G) := by
      apply MonoidAlgebra.ext
      ext h
      simp only [MonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_measure, uniformMeasure]
    have hfix := congrArg ρ.asAlgebraHom hu
    rw [map_mul, Representation.asAlgebraHom_single_one, lift_eq_op, hscalar] at hfix
    ext v
    have hv := LinearMap.congr_fun hfix v
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at hv
    change z • ρ g v = z • v at hv
    simpa [smul_smul, hne] using congrArg (fun w : W => z⁻¹ • w) hv
  rw [hscalar, show fourierEigenvalue ρ (uniformMeasure G) = 0 from hz, zero_smul]

private theorem character_norm [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) (g : G) :
    ‖character ρ g‖ ≤ (Module.finrank ℂ W : ℝ) := by
  let A : Module.End ℂ W := ρ g
  have hA : A ^ Fintype.card G = 1 := by
    rw [← show ρ (g ^ Fintype.card G) = A ^ Fintype.card G from map_pow ρ g _,
      pow_card_eq_one, map_one]
  have hs := IsAlgClosed.splits A.charpoly
  have hroot (z : ℂ) (hz : z ∈ A.charpoly.roots) : ‖z‖ = 1 := by
    have he := (A.hasEigenvalue_iff_isRoot_charpoly z).2
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).1 hz)
    obtain ⟨v, hv⟩ := he.exists_hasEigenvector
    have hp := hv.pow_apply (Fintype.card G)
    rw [hA, Module.End.one_apply] at hp
    have hzpow : z ^ Fintype.card G = 1 := by
      exact smul_left_injective ℂ hv.2 (hp.symm.trans (one_smul ℂ v).symm)
    exact (isOfFinOrder_iff_pow_eq_one.2
      ⟨Fintype.card G, Fintype.card_pos, hzpow⟩).norm_eq_one
  change ‖LinearMap.trace ℂ W A‖ ≤ _
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits hs]
  refine (norm_multiset_sum_le _).trans_eq ?_
  have hm : A.charpoly.roots.map (fun z : ℂ => ‖z‖) =
      A.charpoly.roots.map (fun _ => (1 : ℝ)) :=
    Multiset.map_congr rfl hroot
  rw [hm, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one,
    ← hs.natDegree_eq_card_roots, A.charpoly_natDegree]

private theorem eigenvalue_norm [FiniteDimensional ℂ W] (ρ : Representation ℂ G W)
    (hρ : OMA.S_mo_293457.IsIrreducible ρ) {Q : G → ℝ} (hQ : IsProbMeasure Q) :
    ‖fourierEigenvalue ρ Q‖ ≤ 1 := by
  have : Nontrivial W := hρ.1
  have hd : 0 < (Module.finrank ℂ W : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := W))
  have hsum : ‖∑ g : G, (Q g : ℂ) * character ρ g‖ ≤ (Module.finrank ℂ W : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ g : G, Q g * (Module.finrank ℂ W : ℝ) := by
        refine Finset.sum_le_sum fun g _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hQ.1 g)]
        exact mul_le_mul_of_nonneg_left (character_norm ρ g) (hQ.1 g)
      _ = _ := by rw [← Finset.sum_mul, hQ.2, one_mul]
  rw [fourierEigenvalue, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
  exact (div_le_iff₀ hd).2 (by simpa using hsum)

private theorem fourier_facts [FiniteDimensional ℂ W] (ρ : Representation ℂ G W)
    (hρ : OMA.S_mo_293457.IsIrreducible ρ)
    {Q : G → ℝ} (hQ : IsProbMeasure Q) (hQc : IsClassFunction Q) :
    fourierOp ρ Q = fourierEigenvalue ρ Q • LinearMap.id ∧
    (∀ k : ℕ, fourierOp ρ (convPow Q k) = (fourierEigenvalue ρ Q) ^ k • LinearMap.id) ∧
    (∀ k : ℕ, ∑ g : G, character ρ g * (convPow Q k g : ℂ) =
      (fourierEigenvalue ρ Q) ^ k * (Module.finrank ℂ W : ℂ)) ∧
    (IsTrivialRep ρ → ∀ k : ℕ,
      ∑ g : G, character ρ g * ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ) = 0) ∧
    (¬ IsTrivialRep ρ → ∑ g : G, character ρ g * (uniformMeasure G g : ℂ) = 0) ∧
    ‖fourierEigenvalue ρ Q‖ ≤ 1 := by
  have hs := op_scalar ρ hρ hQc
  have hp (k : ℕ) :
      fourierOp ρ (convPow Q k) = (fourierEigenvalue ρ Q) ^ k • LinearMap.id := by
    rw [op_pow, hs, ← Module.End.one_eq_id, smul_pow, one_pow]
  refine ⟨hs, hp, ?_, ?_, ?_, eigenvalue_norm ρ hρ hQ⟩
  · intro k
    rw [← trace_op, hp, trace_scalar]
  · intro ht k
    have hmass : ∑ g : G, (Q g : ℂ) = 1 := by exact_mod_cast hQ.2
    rw [char_diff, op_pow, op_trivial ρ ht Q hmass,
      op_trivial ρ ht _ (uniform_mass G), one_pow, sub_self, map_zero]
  · intro hnt
    rw [← trace_op, uniform_zero ρ hρ hnt, map_zero]

private theorem conj_mem_iff (c g h : G) :
    h * g * h⁻¹ ∈ conjClass c ↔ g ∈ conjClass c := by
  simp only [conjClass, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨h⁻¹ * u, ?_⟩
    calc
      _ = h⁻¹ * (u * c * u⁻¹) * h := by simp [mul_assoc]
      _ = g := by simp [hu, mul_assoc]
  · rintro ⟨u, rfl⟩
    exact ⟨h * u, by simp [mul_assoc]⟩

private theorem conj_facts (c : G) (ρ : Representation ℂ G W) :
    IsProbMeasure (conjClassMeasure c) ∧ IsClassFunction (conjClassMeasure c) ∧
      fourierEigenvalue ρ (conjClassMeasure c) = character ρ c / (Module.finrank ℂ W : ℂ) := by
  have hc : c ∈ conjClass c := by
    simp only [conjClass, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, by simp⟩
  have hd : (conjClass c).card ≠ 0 := (Finset.card_pos.mpr ⟨c, hc⟩).ne'
  refine ⟨⟨fun g => ?_, ?_⟩, ?_, ?_⟩
  · unfold conjClassMeasure
    split_ifs <;> positivity
  · unfold conjClassMeasure
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
    simp [hd]
  · intro g h
    simp only [conjClassMeasure, conj_mem_iff]
  · have hχ (g : G) (hg : g ∈ conjClass c) : character ρ g = character ρ c := by
      simp only [conjClass, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      obtain ⟨h, rfl⟩ := hg
      unfold character
      simp only [map_mul]
      rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul ρ,
        inv_mul_cancel, map_one, one_mul]
    rw [fourierEigenvalue]
    simp only [conjClassMeasure, apply_ite Complex.ofReal, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_zero, ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
    trans (Module.finrank ℂ W : ℂ)⁻¹ *
        (∑ _g ∈ conjClass c, ((conjClass c).card : ℂ)⁻¹ * character ρ c)
    · congr 1
      exact Finset.sum_congr rfl fun g hg => by rw [hχ g hg]
    · have hd' : ((conjClass c).card : ℂ) ≠ 0 := by exact_mod_cast hd
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc ((conjClass c).card : ℂ),
        mul_inv_cancel₀ hd', one_mul,
        div_eq_mul_inv, mul_comm]

end OMA.P_mo_293457

open OMA.S_mo_293457 OMA.P_mo_293457

theorem OMA.solution : type_of% @OMA.S_mo_293457.main := by
  intro G _ _
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ hQc W _ _ _ ρ hρ
    exact fourier_facts ρ hρ hQ hQc
  · intro Q hQ hQc I _ V _ _ _ ρ hρ a f hf k
    have hterm (i : I) :
        (∑ g : G, character (ρ i) g * ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ)) =
          if IsTrivialRep (ρ i) then 0 else
            (fourierEigenvalue (ρ i) Q) ^ k * (Module.finrank ℂ (V i) : ℂ) := by
      obtain ⟨_, _, hp, ht, hu, _⟩ := fourier_facts (ρ i) (hρ i) hQ hQc
      split_ifs with h
      · exact ht h k
      · simp only [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, hp k, hu h, sub_zero]
    have hex :
        (∑ g : G, f g * ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ)) =
          ∑ i ∈ Finset.univ.filter (fun i => ¬ IsTrivialRep (ρ i)),
              a i * (fourierEigenvalue (ρ i) Q) ^ k * (Module.finrank ℂ (V i) : ℂ) := by
      simp_rw [hf, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hterm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : IsTrivialRep (ρ i) <;> simp [hi]
    refine ⟨hex, ?_⟩
    rw [hex]
    simpa only [norm_mul, norm_pow, Complex.norm_natCast] using
      norm_sum_le (Finset.univ.filter (fun i => ¬ IsTrivialRep (ρ i)))
        (fun i => a i * (fourierEigenvalue (ρ i) Q) ^ k * (Module.finrank ℂ (V i) : ℂ))
  · intro c W _ _ _ ρ _
    exact conj_facts c ρ
