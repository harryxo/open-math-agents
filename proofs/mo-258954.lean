import OMAStatements.S_mo_258954
import Mathlib

namespace OMA.P_mo_258954

open NumberField InfinitePlace QuadraticAlgebra
open scoped ComplexConjugate

noncomputable section

private abbrev Gaussian := QuadraticAlgebra ℚ (-1) 0

private instance : Fact (∀ x : ℚ, x ^ 2 ≠ -1 + 0 * x) :=
  ⟨fun x hx => by nlinarith [sq_nonneg x]⟩

private def gaussianI : Gaussian := ω

private theorem gaussianI_sq : gaussianI ^ 2 = -1 := by
  ext <;> norm_num [gaussianI, pow_two]

private theorem rat_sq_ne_two (x : ℚ) : x ^ 2 ≠ 2 := by
  intro hx
  have hcast : (↑(|x| : ℚ) : ℝ) ^ 2 = 2 := by
    exact_mod_cast (show |x| ^ 2 = (2 : ℚ) by simpa only [sq_abs] using hx)
  have hpos : (0 : ℝ) ≤ (↑(|x| : ℚ) : ℝ) := by positivity
  exact irrational_sqrt_two ⟨|x|, by rw [← hcast, Real.sqrt_sq hpos]⟩

private def radicand : Gaussian := 1 + gaussianI

private theorem norm_radicand : QuadraticAlgebra.norm radicand = 2 := by
  norm_num [QuadraticAlgebra.norm_def, radicand, gaussianI]

private instance : Fact (∀ x : Gaussian, x ^ 2 ≠ radicand + 0 * x) :=
  ⟨fun x hx => by
    rw [zero_mul, add_zero] at hx
    have hn := congrArg (QuadraticAlgebra.norm : Gaussian →* ℚ) hx
    exact rat_sq_ne_two _ (by simpa only [map_pow, norm_radicand] using hn)⟩

private abbrev Quartic := QuadraticAlgebra Gaussian radicand 0

private instance : NumberField Gaussian := NumberField.of_module_finite ℚ Gaussian
private instance : NumberField Quartic := NumberField.of_module_finite Gaussian Quartic

private def alpha : Quartic := ω
private def baseI : Quartic := algebraMap Gaussian Quartic gaussianI

private theorem baseI_sq : baseI ^ 2 = -1 := by
  simp [baseI, ← map_pow, gaussianI_sq]

private theorem alpha_sq : alpha ^ 2 = 1 + baseI := by
  calc
    alpha ^ 2 = algebraMap Gaussian Quartic radicand := by
      rw [alpha, pow_two, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
    _ = 1 + baseI := by
      change algebraMap Gaussian Quartic (1 + gaussianI) =
        1 + algebraMap Gaussian Quartic gaussianI
      rw [map_add, map_one]

private theorem gaussian_sq_ne_two (z : Gaussian) : z ^ 2 ≠ 2 := by
  intro h
  have hre : z.re * z.re - z.im * z.im = 2 := by
    simpa [pow_two, sub_eq_add_neg] using congrArg QuadraticAlgebra.re h
  have him : z.re * z.im + z.im * z.re = 0 := by
    simpa [pow_two] using congrArg QuadraticAlgebra.im h
  have hz : z.re * z.im = 0 := by rw [mul_comm z.im z.re] at him; linarith
  rcases mul_eq_zero.mp hz with hr | hi
  · rw [hr] at hre
    nlinarith [sq_nonneg z.im]
  · apply rat_sq_ne_two z.re
    simpa [hi, pow_two] using hre

private theorem quartic_sq_ne_two (z : Quartic) : z ^ 2 ≠ 2 := by
  intro h
  have hre : z.re * z.re + radicand * z.im * z.im = 2 := by
    simpa [pow_two] using congrArg QuadraticAlgebra.re h
  have him : z.re * z.im + z.im * z.re = 0 := by
    simpa [pow_two] using congrArg QuadraticAlgebra.im h
  rw [mul_comm z.im z.re, ← two_mul, mul_eq_zero, or_iff_right two_ne_zero] at him
  rcases mul_eq_zero.mp him with hr | hi
  · simp only [hr, zero_mul, zero_add] at hre
    apply rat_sq_ne_two (QuadraticAlgebra.norm z.im)
    have hn := congrArg (QuadraticAlgebra.norm : Gaussian →* ℚ) hre
    have htwo : QuadraticAlgebra.norm (2 : Gaussian) = 4 := by
      norm_num [QuadraticAlgebra.norm_def]
    simp only [map_mul, norm_radicand, htwo] at hn
    nlinarith
  · apply gaussian_sq_ne_two z.re
    simpa [hi, pow_two] using hre

private def gaussianEmbedding : Gaussian →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨Complex.I, by simp [Complex.I_mul_I]⟩

private theorem gaussianEmbedding_I : gaussianEmbedding gaussianI = Complex.I := by
  change (0 : ℚ) • (1 : ℂ) + (1 : ℚ) • Complex.I = Complex.I
  simp

private instance : Algebra Gaussian ℂ := gaussianEmbedding.toRingHom.toAlgebra

private def embeddingOverGaussian (a : ℂ) (ha : a ^ 2 = 1 + Complex.I) :
    Quartic →ₐ[Gaussian] ℂ :=
  QuadraticAlgebra.lift ⟨a, by
    rw [← pow_two, ha, ← Algebra.algebraMap_eq_smul_one]
    change 1 + Complex.I = gaussianEmbedding radicand + (0 : Gaussian) • a
    simp [radicand, gaussianEmbedding_I]⟩

private abbrev embedding (a : ℂ) (ha : a ^ 2 = 1 + Complex.I) : Quartic →+* ℂ :=
  (embeddingOverGaussian a ha).toRingHom

private theorem embedding_alpha (a : ℂ) (ha : a ^ 2 = 1 + Complex.I) :
    embedding a ha alpha = a := by
  change embeddingOverGaussian a ha alpha = a
  simp [embeddingOverGaussian, alpha]

private theorem embedding_baseI (a : ℂ) (ha : a ^ 2 = 1 + Complex.I) :
    embedding a ha baseI = Complex.I := by
  change embeddingOverGaussian a ha (algebraMap Gaussian Quartic gaussianI) = Complex.I
  rw [AlgHom.commutes]
  exact gaussianEmbedding_I

private theorem quartic_not_real (φ : Quartic →+* ℂ) : ¬ ComplexEmbedding.IsReal φ := by
  intro h
  have hs : (h.embedding baseI) ^ 2 = -1 := by simp [← map_pow, baseI_sq]
  nlinarith [sq_nonneg (h.embedding baseI)]

private instance : IsTotallyComplex Quartic where
  isComplex w := by
    rw [← not_isReal_iff_isComplex, isReal_iff]
    exact quartic_not_real _

private theorem quartic_complex_places : nrComplexPlaces Quartic = 2 := by
  have h : Module.finrank ℚ Quartic = 4 := by
    rw [← Module.finrank_mul_finrank ℚ Gaussian Quartic,
      QuadraticAlgebra.finrank_eq_two, QuadraticAlgebra.finrank_eq_two]
  rw [IsTotallyComplex.finrank] at h
  omega

private theorem quartic_rank : Units.rank Quartic = 1 := by
  rw [Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero, quartic_complex_places]

private theorem quartic_not_CM (a : ℂ) (ha : a ^ 2 = 1 + Complex.I) :
    ¬ IsCMField Quartic := by
  intro h
  letI : IsCMField Quartic := h
  let φ := embedding a ha
  apply quartic_sq_ne_two (alpha * IsCMField.complexConj Quartic alpha)
  apply φ.injective
  rw [map_pow, map_mul, IsCMField.complexEmbedding_complexConj, embedding_alpha, map_ofNat,
    mul_pow, ← map_pow, ha]
  calc
    (1 + Complex.I) * conj (1 + Complex.I) = 1 - Complex.I ^ 2 := by
      rw [map_add, map_one, Complex.conj_I]
      ring
    _ = 2 := by norm_num

private theorem baseI_integral : IsIntegral ℤ baseI :=
  IsIntegral.of_pow (by decide : 0 < (2 : ℕ)) (by rw [baseI_sq]; exact isIntegral_one.neg)

private theorem alpha_integral : IsIntegral ℤ alpha :=
  IsIntegral.of_pow (by decide : 0 < (2 : ℕ)) (by rw [alpha_sq]; exact isIntegral_one.add baseI_integral)

private def chosenUnit : (𝓞 Quartic)ˣ where
  val := ⟨1 + alpha, isIntegral_one.add alpha_integral⟩
  inv := ⟨baseI * (1 - alpha), baseI_integral.mul (isIntegral_one.sub alpha_integral)⟩
  val_inv := by
    apply Subtype.ext
    change (1 + alpha) * (baseI * (1 - alpha)) = 1
    calc
      _ = baseI * (1 - alpha ^ 2) := by ring
      _ = -(baseI ^ 2) := by rw [alpha_sq]; ring
      _ = 1 := by rw [baseI_sq]; norm_num
  inv_val := by
    apply Subtype.ext
    change (baseI * (1 - alpha)) * (1 + alpha) = 1
    calc
      _ = baseI * (1 - alpha ^ 2) := by ring
      _ = -(baseI ^ 2) := by rw [alpha_sq]; ring
      _ = 1 := by rw [baseI_sq]; norm_num

private theorem chosenUnit_infinite (a : ℂ) (ha : a ^ 2 = 1 + Complex.I) (hre : 0 ≤ a.re)
    (m : ℤ) (hm : chosenUnit ^ m = 1) : m = 0 := by
  let f : (𝓞 Quartic)ˣ →* ℂˣ :=
    Units.map ((embedding a ha).toMonoidHom.comp
      (algebraMap (𝓞 Quartic) Quartic).toMonoidHom)
  have hf : (f chosenUnit : ℂ) = 1 + a := by
    change embedding a ha (1 + alpha) = _
    rw [map_add, map_one, embedding_alpha]
  have hp : (f (chosenUnit ^ m) : ℂ) = (f 1 : ℂ) := congrArg (fun u => (f u : ℂ)) hm
  rw [map_zpow, Units.val_zpow_eq_zpow_val, hf, map_one, Units.val_one] at hp
  have hn : ‖1 + a‖ ^ m = 1 := by
    simpa [Complex.norm_zpow] using congrArg (fun z : ℂ => ‖z‖) hp
  have ha₀ : a ≠ 0 := by
    intro h
    have := congrArg Complex.re ha
    norm_num [h] at this
  have hlt : 1 < ‖1 + a‖ := by
    apply Complex.one_lt_normSq_iff.mp
    have hs : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha₀
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, zero_add] at hs ⊢
    nlinarith
  exact zpow_right_injective₀ (lt_trans zero_lt_one hlt) hlt.ne' (by simpa using hn)

private theorem normalized_arg (z : ℂ) (hz : z ≠ 0) : Complex.arg (z / (‖z‖ : ℂ)) = z.arg := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv]
  exact Complex.arg_mul_real (inv_pos.mpr (norm_pos_iff.mpr hz)) z

private theorem exp_arg (z : ℂ) (hz : z ≠ 0) :
    Complex.exp ((z.arg : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).2
  rw [mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

private theorem arg_relation (x y : ℂ) (hxy : x * y = -Complex.I) :
    ∃ m : ℤ, 2 * Real.pi * (m : ℝ) -
      (4 * Complex.arg (x / (‖x‖ : ℂ)) + 4 * Complex.arg (y / (‖y‖ : ℂ))) = 0 := by
  have hx : x ≠ 0 := by intro h; simp [h, Complex.I_ne_zero] at hxy
  have hy : y ≠ 0 := by intro h; simp [h, Complex.I_ne_zero] at hxy
  rw [normalized_arg x hx, normalized_arg y hy]
  have he : Complex.exp ((x.arg : ℂ) * Complex.I + (y.arg : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_add, exp_arg x hx, exp_arg y hy, div_mul_div_comm, ← Complex.ofReal_mul,
      ← norm_mul, hxy]
    simp
  have h4 : Complex.exp (4 * ((x.arg : ℂ) * Complex.I + (y.arg : ℂ) * Complex.I)) = 1 := by
    rw [show (4 : ℂ) = (↑(4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, he]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    simp
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h4
  refine ⟨m, ?_⟩
  have hi := congrArg Complex.im hm
  norm_num [Complex.mul_im] at hi
  linarith

private def chosenValue : Quartic := ((chosenUnit : 𝓞 Quartic) : Quartic)

private def unitArg (σ : Quartic →+* ℂ) : ℝ :=
  Complex.arg (σ chosenValue / (‖σ chosenValue‖ : ℂ))

private def weight (σ : Quartic →+* ℂ) : ℤ :=
  if σ baseI = Complex.I then 4 else -4

private theorem weighted_unitArg (σ φ : Quartic →+* ℂ)
    (hplace : InfinitePlace.mk φ = InfinitePlace.mk σ)
    (hI : φ baseI = Complex.I) (him : (φ chosenValue).im ≠ 0) :
    (weight σ : ℝ) * unitArg σ = 4 * unitArg φ := by
  classical
  rcases mk_eq_iff.mp hplace with h | h
  · subst σ
    norm_num [weight, hI]
  · subst σ
    have hz : φ chosenValue ≠ 0 := by
      intro hz
      exact him (by simp [hz])
    have hcz : conj (φ chosenValue) ≠ 0 := by simpa using hz
    have hp : (φ chosenValue).arg ≠ Real.pi :=
      fun he => him (Complex.arg_eq_pi_iff.mp he).2
    unfold unitArg weight
    simp only [ComplexEmbedding.conjugate_coe_eq, hI, Complex.conj_I]
    rw [normalized_arg _ hz, normalized_arg _ hcz, Complex.arg_conj, if_neg hp]
    have hnegI : -Complex.I ≠ Complex.I := by
      intro h
      have hi := congrArg Complex.im h
      norm_num at hi
    simp [hnegI] <;> ring

end

end OMA.P_mo_258954

open OMA.P_mo_258954 NumberField InfinitePlace

theorem OMA.solution : type_of% @OMA.S_mo_258954.main := by
  classical
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (1 + Complex.I) (by decide : 0 < (2 : ℕ))
  obtain ⟨a, ha, hare⟩ : ∃ a : ℂ, a ^ 2 = 1 + Complex.I ∧ 0 ≤ a.re := by
    by_cases h : 0 ≤ b.re
    · exact ⟨b, hb, h⟩
    · exact ⟨-b, by simpa using hb, by simpa using le_of_not_ge h⟩
  have hneg : (-a) ^ 2 = 1 + Complex.I := by simpa using ha
  let φ := embedding a ha
  let ψ := embedding (-a) hneg
  have ha₀ : a ≠ 0 := by
    intro h
    have := congrArg Complex.re ha
    norm_num [h] at this
  have hplaces : InfinitePlace.mk φ ≠ InfinitePlace.mk ψ := by
    intro h
    rcases InfinitePlace.mk_eq_iff.mp h with same | conjugate
    · have hval := RingHom.congr_fun same alpha
      change embedding a ha alpha = embedding (-a) hneg alpha at hval
      rw [embedding_alpha, embedding_alpha] at hval
      exact ha₀ (by linear_combination hval / 2)
    · have hval := RingHom.congr_fun conjugate baseI
      change ComplexEmbedding.conjugate (embedding a ha) baseI = embedding (-a) hneg baseI at hval
      rw [ComplexEmbedding.conjugate_coe_eq] at hval
      rw [embedding_baseI, embedding_baseI] at hval
      have := congrArg Complex.im hval
      norm_num at this
  have hφ : φ chosenValue = 1 + a := by
    change embedding a ha (1 + alpha) = _
    rw [map_add, map_one, embedding_alpha]
  have hψ : ψ chosenValue = 1 - a := by
    change embedding (-a) hneg (1 + alpha) = _
    rw [map_add, map_one, embedding_alpha, sub_eq_add_neg]
  have haim : a.im ≠ 0 := by
    intro hz
    have hi := congrArg Complex.im ha
    simp [pow_two, Complex.mul_im, hz] at hi
  have hφim : (φ chosenValue).im ≠ 0 := by simpa [hφ] using haim
  have hψim : (ψ chosenValue).im ≠ 0 := by simpa [hψ] using haim
  obtain ⟨m, hm⟩ := arg_relation (φ chosenValue) (ψ chosenValue) (by
    rw [hφ, hψ, show (1 + a) * (1 - a) = 1 - a ^ 2 by ring, ha]; ring)
  change 2 * Real.pi * (m : ℝ) - (4 * unitArg φ + 4 * unitArg ψ) = 0 at hm
  refine ⟨Quartic, inferInstance, inferInstance, quartic_not_CM a ha,
    quartic_complex_places.symm ▸ (by decide : 0 < 2),
    quartic_rank.symm ▸ (by decide : 1 ≤ 1), ?_⟩
  rw [quartic_rank]
  refine ⟨fun _ => chosenUnit, ?_, ?_⟩
  · intro b hb
    have h := chosenUnit_infinite a ha hare (b 0) (by simpa [Fin.prod_univ_one] using hb)
    funext j
    simpa [Subsingleton.elim j (0 : Fin 1)] using h
  · intro σ hσ
    let C := {w : InfinitePlace Quartic // w.IsComplex}
    let wφ : C := ⟨mk φ, isComplex_mk_iff.mpr (quartic_not_real φ)⟩
    let wψ : C := ⟨mk ψ, isComplex_mk_iff.mpr (quartic_not_real ψ)⟩
    have hne : wφ ≠ wψ := fun h => hplaces (congrArg Subtype.val h)
    have hnotMem : wφ ∉ ({wψ} : Finset C) := by simpa using hne
    have hpair : (Finset.univ : Finset C) = {wφ, wψ} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, Finset.card_insert_of_notMem hnotMem, Finset.card_singleton]
      exact le_of_eq quartic_complex_places
    refine ⟨fun _ => m, fun w => weight (σ w), Or.inr ?_, ?_⟩
    · intro hzero
      have hw : weight (σ wφ) = 0 := congrFun hzero wφ
      unfold weight at hw
      split at hw <;> norm_num at hw
    · intro j
      have hφterm := weighted_unitArg (σ wφ) φ (hσ wφ).symm (embedding_baseI a ha) hφim
      have hψterm := weighted_unitArg (σ wψ) ψ (hσ wψ).symm (embedding_baseI (-a) hneg) hψim
      change 2 * Real.pi * (m : ℝ) - (∑ w : C, (weight (σ w) : ℝ) * unitArg (σ w)) = 0
      rw [hpair, Finset.sum_insert hnotMem, Finset.sum_singleton, hφterm, hψterm]
      exact hm
