import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
# Normalized Monsky descent for the registered Tate–Shafarevich group

The theorem at the end proves the parent reduction's H1. Its normalization,
labelled torsion translations, completion maps and necessary local row equations
are in namespace `MonskyNormalize`. The preceding `MonskyDescent` results are
from the verified partial descent. The merged Sha bridge and its original
attribution are included below. The ordered-root convention and matrix are
those of Shenxing Zhang, *On non-congruent numbers as multiples of non-congruent
numbers*, equations (2.1)–(2.5), https://zhangshenxing.github.io/publications/Zhang2025.pdf.
-/

/-
# `Ш(E)[2]` is finite for every elliptic curve over `ℚ`

Step `H1` of the reduction `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1`: for every elliptic
curve `E` over `ℚ` the subgroup of the registered Tate-Shafarevich group
`WeierstrassCurve.Affine.tateShafarevich` killed by `2` is finite. The proof works over every
number field and is specialised to `ℚ` in the last line. It uses neither the Mordell-Weil theorem
nor any analytic input.

Credit: @carterleffen

## The argument

1. *From continuous cohomology to cocycles* (`DegreeOne`, `ShaBridge`). A class of the registered
   group is represented by a continuous crossed homomorphism `Gal(K̄/K) → E(K̄)` that becomes
   principal over every completion; two classes are equal when the crossed homomorphisms differ
   by a principal one. This gives an injection `shaMap` of the registered group into the explicit
   quotient `sha E` of locally trivial cocycles by coboundaries, compatible with multiplication by
   `n`. So it is enough that the classes of `sha E` killed by `2` form a finite set.
2. *Two-torsion representatives.* Over `K̄` every point is a double (`exists_two_nsmul_eq`, from
   the explicit halving formula `exists_half`), so a class killed by `2` has a representative
   cocycle `d` with values in `E[2]`.
3. *Kummer theory over `F = K(E[2])`* (`exists_descent_radical`). On `Gal(K̄/F)` such a `d` is a
   homomorphism. If `d σ ≠ 0` there is `s` with `s² ∈ F`, `σ s = -s`, fixed by the kernel of `d`.
4. *The radical is unramified outside a finite set* (`radical_even`). Local triviality of `d` at
   a prime `w` of `F`, together with the halving formula, shows that `s²` has even valuation at
   every `w` outside an explicit finite set `S` (`finite_not_goodPrime`).
5. *Finiteness of the Selmer group.* The square classes of `F` with even valuation outside `S`
   form the finite group `F(S, 2)` (`IsDedekindDomain.finite_selmerGroup_of_numberField`, from the
   finiteness of the class group and Dirichlet's unit theorem). Adjoining to `F` a square root of
   a representative of each class gives one finite extension `N` of `K` on whose absolute Galois
   group every `d` as in step 2 vanishes (`exists_common_splitting_field`).
6. *Counting* (`finite_shaMultiple_two`). The cocycle identity makes such a `d` constant on the
   cosets of `Gal(K̄/N)`, so `d` is a function from a finite coset space to the finite set `E[2]`
   (`finite_two_torsion`). There are finitely many of these, hence finitely many classes.

## Provenance

This file is assembled by a script from three sources. Nothing in it is taken from the proof of
any other step of the reduction.

**(a) EllipticCurves**, by Michael Stoll and the other contributors to that repository,
https://github.com/MichaelStollBayreuth/EllipticCurves, commit
c4c72f486112ab61eca3b1a69135ec06789897f8, licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). The four modules

  EllipticCurves/Mathlib/Basic.lean
  EllipticCurves/Mathlib/FractionalIdeal.lean
  EllipticCurves/Mathlib/SIntegers.lean
  EllipticCurves/Mathlib/SelmerGroup.lean

are the general-purpose part of that project (described there as support material intended for
Mathlib; the project itself grew out of the same author's Heights project). They supply step 5:
the ring of `S`-integers is a Dedekind domain with finite class group, the `S`-units are finitely
generated, and the Selmer group `K(S, n)` is finite. Mathlib defines `IsDedekindDomain.selmerGroup`
and records its finiteness as a TODO; no Mathlib lemma could be used in its place. The module
comment at the head of each of the four blocks is the original one and describes the whole
source module, of which only the declarations needed here are kept.

**(b) A local library on the Birch and Swinnerton-Dyer conjecture** by @carterleffen (not
published; namespace `BSDResearch`), modules

  statements/wp-birch-and-swinnerton-dyer-conjecture.lean   (the three cocycle definitions)
  BSD/ShaTorsion.lean, BSD/ShaDescent.lean, BSD/ShaKummer.lean
  BSD/LocalKummerRestriction.lean, BSD/UnramifiedKummer.lean
  BSD/TwoDescentLocal.lean, BSD/ShaTwoDescentFinite.lean      (steps 3 to 5)
  DegreeOne.lean, ShaBridge.lean                              (step 1)

The head comment of the `statements` module is kept as it stands; the declarations it says are
adapted from formal-conjectures (period, Tamagawa factors, height pairing) are not among the
three definitions kept here.

**(c) Written for this file**: the one-line instance under `glue`, and the last block
(`exists_two_nsmul_eq`, `finite_two_torsion`, `finite_shaMultiple_two`, the four-line transfer to
the registered group, and `OMA.solution`). In the local library the count of step 6 went through
the Mordell-Weil theorem over the splitting field, and step 2 through the cardinality of `E[n]`;
both are replaced here by the elementary statements about `E[2]`, which is why neither appears.

## Changes made to the sources

All changes are made by the assembling script; all are mechanical except the proof edits listed
last. No kept declaration changes its statement (one is re-spelled, see the composition sign).

* Each source module becomes one block between `begin` / `end` marker comments, in dependency
  order. `module`, `import` and `@[expose] public section` lines are dropped (the latter becomes a
  plain `section`); a module of the local library is wrapped in a `section`, so that `open`,
  `variable` and local instances stay inside their block.
* Only the declarations the final theorem depends on are kept (for the four EllipticCurves
  modules, 91 of 298). With them go the sections, section headings, `variable` and `open` lines
  that no longer contain or affect anything. Three declarations the proof terms do not mention are
  kept because elaboration needs them: `Units.modPow`, `FractionalIdeal.coe_unitOfPrime`,
  `IsDedekindDomain.sUnitValuation_apply`.
* Constructs the registry does not admit in a submission are removed or written out:
  linter `set_option` lines; `to_additive` attributes (the additive copies are not used);
  `@[reducible] def` is written `abbrev`; the local notation `A` of `ShaBridge` is expanded to
  `Affine.galoisRepresentation E`; the `attribute [local reducible]` line of `DegreeOne` is
  dropped (the kept proofs do not need it); section-level module docstrings become plain comments.
* The private abbreviations `C` and `V` occur with identical definitions in several modules of
  the local library; the repeated definitions are dropped.
* The composition sign of category theory in three statements of `DegreeOne` is written
  `CategoryStruct.comp`, because formal-conjectures declares a global notation with the same
  symbol for functions `ℕ → ℝ`.
* Proof edits. The local library was compiled with the file-level option
  `backward.isDefEq.respectTransparency false`, which is not admitted here. Without it, rewriting
  does not identify the group structure of `Gal(K̄/K)` with that of `Field.absoluteGaloisGroup K`.
  Six proof steps are adjusted for this, all inside proofs: in `exists_descent_radical` three
  local `have` statements carry a type ascription `(_ : G K)`, one `rw` is replaced by the
  equivalent `refine (_).trans ?_`, and one `rw [hd, hd, add_zero]` by the term it stood for; in
  `local_kummer_point` one `simp only` step is replaced by the three equations it produced.

The portions of this file taken from EllipticCurves are licensed under the Apache License,
Version 2.0 (the "License"); you may not use them except in compliance with the License. You may
obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0. Unless required by
applicable law or agreed to in writing, software distributed under the License is distributed on
an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the
License for the specific language governing permissions and limitations under the License.
-/

/- ===== begin EllipticCurves/Mathlib/Basic.lean (EllipticCurves @ c4c72f486112) ===== -/
section

/-
# Material for Mathlib

This file collects the general-purpose results developed for `EllipticCurves.WeakMordellWeil`
that have nothing to do with elliptic curves and look like candidates for Mathlib.

* `MonoidHom.ofMapMulMulEqOne`: build a `MonoidHom` from `f 1 = 1` and
  `a * b * c = 1 → f a * f b * f c = 1`.
* `Valuation.map_eval_eq_of_one_lt` and `Valuation.le_one_of_root_monic`: dominance of the
  leading term of a monic polynomial with integral coefficients, and integrality of its roots.
  `Valuation.eq_one_of_mul_eq_one`: a factor of a unit is a unit, provided both factors are
  integral.
* `IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one`,
  `.below` (the prime lying below a prime of an integral extension), `.primesAbove` and its
  finiteness `.primesAbove_finite`,
  `IsDedekindDomain.selmerGroupAbove`, `.valuationOfNeZero_eq_iff`,
  `.dvd_toAdd_valuationOfNeZero`, `.valuationOfNeZeroMod_mk` and
  `.valuationOfNeZeroMod_mk_eq_one_iff`, which turns the Selmer condition into a
  divisibility of valuations; `Set.integer_mono` and `Set.unit_mono`, monotonicity of the
  `S`-integers and `S`-units in `S`. (`Mathlib.RingTheory.DedekindDomain.SelmerGroup` has a
  `TODO` about the `Multiplicative`/`Additive` defeq abuse in `valuationOfNeZeroMod`
  and provides no API for it.)
* `Units.modPow`, the group of `n`-th power classes of units, which
  `Mathlib.RingTheory.DedekindDomain.SelmerGroup` has only as a local notation, together
  with `map`, `congr` and `piEquiv`.
* Division with remainder by a monic polynomial: `Polynomial.Monic.divByMonic_mul_add`,
  `.modByMonic_mul_add`, `modByMonic_mem_degreeLT`, `divByMonic_mem_degreeLT`.
* `isIntegralClosure_int_integralClosure`, `NumberField.finite_classGroup_integralClosure` and
  `NumberField.fg_units_integralClosure`: the class number theorem and the finite generation of
  the unit group for the integral closure of `𝓞 K` in a finite extension of a number field `K`;
  `NumberField.subsingleton_classGroup_integralClosure` and
  `NumberField.finrank_additive_units_integralClosure` transport triviality of the class
  group and the unit rank from `𝓞 L`.
* `AdjoinRoot.discr_powerBasis_eq_discr`, `NumberField.exists_eq_discr_mul_sq`,
  `RingOfIntegers.isPrincipalIdealRing_of_finrank_eq_three_of_abs_discr_le` and
  `RingOfIntegers.finrank_additive_units_of_discr_neg`/`_pos`: the discriminant of the power
  basis of `K[X]/(f)` is `f.discr`; the field discriminant is any integral power-basis
  discriminant divided by a square; a cubic field with `|discr| ≤ 49` has trivial class group
  (Minkowski bound), and the sign of its discriminant determines the unit rank (Dirichlet).
* `AdjoinRoot.norm_mk_eq_resultant`: for monic `g`, the norm of `AdjoinRoot.mk g p` is the
  resultant of `g` and `p`. This links `Polynomial.resultant` to `Algebra.norm`.
* `AdjoinRoot.equivPiFactors`: for nonzero squarefree `f`, `K[X]/(f)` is the product of the
  fields `K[X]/(p)` over the monic irreducible factors `p` of `f`, and the induced
  `AdjoinRoot.modPowEquivPiFactors` on `n`-th power classes of units.
* `Polynomial.discr_X_sub_C_mul`: splitting off a linear factor multiplies the discriminant
  by the square of the evaluation, `((X - C x) * g).discr = g.discr * g.eval x ^ 2`.
* `Matrix.det_blockDiagonal'`, `LinearMap.det_pi'`, `Algebra.norm_prod`, `Algebra.norm_pi`:
  determinants and norms on (dependent) products decompose as products; together with
  `AdjoinRoot.norm_eq_prod_norm_projFactor`, the norm on `K[X]/(f)` as the product of the
  norms on the field factors.
* General helpers extracted from the rank example: `Squarefree.map` (transport along a
  `MulEquiv`), `Polynomial.Monic.irreducible_map_fraction_map_of_irreducible_map`
  (irreducibility over the fraction field via reduction modulo a prime),
  `Polynomial.Factors.coe_eq`, `AdjoinRoot.isIntegralElem_root_of_map`,
  `AdjoinRoot.finrank_eq_natDegree`, and the `IsPrincipalIdealRing (𝓞 ℚ)` instance.
-/

section modPow

/-- The group of `n`-th power classes of units of `α`. This is the group underlying the
Selmer groups of `Mathlib.RingTheory.DedekindDomain.SelmerGroup`, where it only exists
as a local notation. -/
abbrev Units.modPow (α : Type*) [CommMonoid α] (n : ℕ) : Type _ :=
  αˣ ⧸ (powMonoidHom n : αˣ →* αˣ).range

end modPow

section DedekindDomain

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A nonzero element of the fraction field of a Dedekind domain has trivial valuation at all
but finitely many primes. -/
lemma IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv ↦ ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rw [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact h
  · exact .inl h

lemma Set.unit_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) : S.unit K ≤ T.unit K :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)

/-- Ideal-level divisibility characterization of `Associates.count`: the multiplicity of `v` in
`J` is at least `k` iff `v ^ k` divides `J`. -/
lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff_le {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {J : Ideal A} (hJ : J ≠ ⊥) (k : ℕ) :
    k ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors ↔ J ≤ v.asIdeal ^ k := by
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]

/-- Divisibility characterization of `Associates.count` for a height one prime: the `v`-adic
valuation of `x` is at least `k` iff `x ∈ v ^ k`. -/
lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {x : A} (hx : x ≠ 0) (k : ℕ) :
    k ≤ Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {x})).factors ↔
      x ∈ v.asIdeal ^ k := by
  rw [v.le_count_iff_le (fun h ↦ hx (Ideal.span_singleton_eq_bot.mp h)) k,
    Ideal.span_singleton_le_iff_mem]

/-- The `Multiplicative ℤ`-valued valuation of a unit is determined by the `ℤᵐ⁰`-valued one. -/
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff (v : HeightOneSpectrum R)
    (u : Kˣ) (m : Multiplicative ℤ) :
    v.valuationOfNeZero u = m ↔ v.valuation K (u : K) = (m : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]

/-- The image of the class of a unit `u` under the `v`-adic valuation mod `n` is the class in
`ZMod n` of the `v`-adic order of `u`. This is the computation rule that
`Mathlib.RingTheory.DedekindDomain.SelmerGroup` lacks; it holds by definition, but the
`Multiplicative`/`Additive` defeq abuse in `valuationOfNeZeroMod` blocks unfolding it by hand. -/
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk (v : HeightOneSpectrum R)
    (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero u) : ℤ) : ZMod n) :=
  rfl

/-- The class of a unit `u` in `Units.modPow K n` has trivial image under the `v`-adic valuation
mod `n` exactly when the `v`-adic valuation of `u` is divisible by `n`. -/
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff
    (v : HeightOneSpectrum R) (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) = 1 ↔
      (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  rw [valuationOfNeZeroMod_mk, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]

end DedekindDomain

end
/- ===== end EllipticCurves/Mathlib/Basic.lean ===== -/

/- ===== begin EllipticCurves/Mathlib/FractionalIdeal.lean (EllipticCurves @ c4c72f486112) ===== -/
section

/-
# The group of fractional ideals is free abelian on the primes

Let `R` be a Dedekind domain with fraction field `K`. The nonzero fractional ideals of `R` form a
group `(FractionalIdeal R⁰ K)ˣ` (every nonzero fractional ideal is invertible), and unique
factorization says this group is free abelian on the height one primes. Mathlib has all the
valuation bookkeeping (`IsDedekindDomain.HeightOneSpectrum.count` and the factorization lemmas in
`Mathlib.RingTheory.DedekindDomain.Factorization`) but does not package the isomorphism itself;
this file does.

## Main definitions and results

* `FractionalIdeal.factorization`: the isomorphism
  `(FractionalIdeal R⁰ K)ˣ ≃* Multiplicative (HeightOneSpectrum R →₀ ℤ)`, sending a fractional
  ideal to its tuple of valuations.
* `FractionalIdeal.exists_pow_eq`: **`n`-th roots** — a fractional ideal all of whose valuations
  are divisible by `n` is an `n`-th power. This is the key input to the fundamental exact sequence
  of the Selmer group.
* `FractionalIdeal.prod_count`, `count_injective`: a nonzero fractional ideal is the product of
  `v ^ (count v)` over the primes, and is determined by its valuations.

This is general material, candidate for upstreaming to Mathlib.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors Classical

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace FractionalIdeal

/-
### The kernel of the principal-ideal map

The principal fractional ideal `(x)` is trivial exactly when `x` comes from a unit of `R`. This
identifies `ker toPrincipalIdeal` with the units of `R`, the left end of the ideal class exact
sequence. This part needs `R` to be a domain only.
-/

section PrincipalIdeal

variable [IsDomain R]

lemma spanSingleton_eq_one_iff {x : K} (hx : x ≠ 0) :
    spanSingleton R⁰ x = 1 ↔ ∃ a : Rˣ, algebraMap R K a = x := by
  constructor
  · intro h
    have hinv : spanSingleton R⁰ x⁻¹ = 1 := by rw [← spanSingleton_inv, h, inv_one]
    obtain ⟨a, ha⟩ := (mem_one_iff R⁰).mp (h ▸ mem_spanSingleton_self R⁰ x)
    obtain ⟨b, hb⟩ := (mem_one_iff R⁰).mp (hinv ▸ mem_spanSingleton_self R⁰ x⁻¹)
    have hab : a * b = 1 := IsFractionRing.injective R K (by
      rw [map_mul, ha, hb, mul_inv_cancel₀ hx, map_one])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr a.isUnit, coeIdeal_top]

/-- `toPrincipalIdeal x = 1` exactly when `x` is a unit of `R`: the kernel of the principal-ideal
map is the image of `Rˣ`. -/
lemma toPrincipalIdeal_eq_one_iff (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, spanSingleton_eq_one_iff u.ne_zero]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩

/-- `ClassGroup.mk I = 1` exactly when the unit fractional ideal `I` is principal, with the
generator provided as a unit of `K`. Variant of `ClassGroup.mk_eq_one_iff` avoiding
`Submodule.IsPrincipal`. -/
lemma _root_.ClassGroup.mk_eq_one_iff_exists {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff]
  constructor
  · intro hI
    obtain ⟨x, hx⟩ := hI.principal
    have hx' : (I : FractionalIdeal R⁰ K) = spanSingleton R⁰ x := by
      apply Subtype.coe_injective
      simp only [val_eq_coe, hx, coe_spanSingleton]
    have hx0 : x ≠ 0 := fun h ↦ Units.ne_zero I (by rw [hx', h, spanSingleton_zero])
    exact ⟨Units.mk0 x hx0, by rw [← Units.val_inj, coe_toPrincipalIdeal, hx']; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(x : K), by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩

end PrincipalIdeal

variable [IsDedekindDomain R]

/-- A nonzero fractional ideal is the product `∏ v ^ (count v)` over the height one primes. -/
theorem prod_count {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ count K v I = I := by
  obtain ⟨a, J, ha, haJ⟩ := exists_eq_spanSingleton_mul I
  simp_rw [fun v ↦ count_well_defined K v hI haJ]
  exact finprod_heightOneSpectrum_factorization hI haJ

/-- The prime `v` as a unit of the group of fractional ideals. -/
noncomputable def unitOfPrime (v : HeightOneSpectrum R) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (coeIdeal_ne_zero.mpr v.ne_bot)

@[simp] lemma coe_unitOfPrime (v : HeightOneSpectrum R) :
    ((unitOfPrime v : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = v.asIdeal := rfl

/-- The finitely-supported tuple of valuations of a unit fractional ideal. -/
noncomputable def toFinsupp (I : (FractionalIdeal R⁰ K)ˣ) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v ↦ count K v (I : FractionalIdeal R⁰ K)) (by
    have := finite_factors (I : FractionalIdeal R⁰ K)
    simpa [Function.support, Filter.eventually_cofinite] using this)

@[simp] lemma toFinsupp_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    toFinsupp I v = count K v (I : FractionalIdeal R⁰ K) := rfl

/-- The unit fractional ideal `∏ v ^ (g v)`. -/
noncomputable def ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) : (FractionalIdeal R⁰ K)ˣ :=
  g.prod (fun v e ↦ unitOfPrime v ^ e)

lemma coe_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) :
    ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)
      = g.prod (fun v e ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ e) := by
  rw [ofFinsupp, ← Units.coeHom_apply, map_finsuppProd]
  simp [Units.coeHom]

lemma count_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) (v : HeightOneSpectrum R) :
    count K v ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = g v := by
  rw [coe_ofFinsupp, count_finsuppProd]

/-- A unit fractional ideal is determined by its valuations. -/
lemma count_injective {I J : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v, count K v (I : FractionalIdeal R⁰ K) = count K v (J : FractionalIdeal R⁰ K)) :
    I = J := by
  apply Units.ext
  rw [← prod_count (Units.ne_zero I), ← prod_count (Units.ne_zero J)]
  exact finprod_congr fun v ↦ by rw [h v]

/-- The `v`-adic valuation of `x : K` is `exp (- count v (x))`: the `count` of the principal
fractional ideal generated by `x` recovers the adic valuation. -/
theorem valuation_eq_exp_neg_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (- count K v (spanSingleton R⁰ x)) := by
  have key (r : R) (hr : r ≠ 0) : v.valuation K (algebraMap R K r) =
      WithZero.exp (- count K v (spanSingleton R⁰ (algebraMap R K r))) := by
    rw [valuation_of_algebraMap, intValuation_apply, v.intValuationDef_if_neg hr,
      ← coeIdeal_span_singleton, count_coe K v (by simpa using hr)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hsa : spanSingleton R⁰ (algebraMap R K a) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hsb : spanSingleton R⁰ (algebraMap R K (b:R)) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hcount : count K v (spanSingleton R⁰ (algebraMap R K a / algebraMap R K (b:R))) =
      count K v (spanSingleton R⁰ (algebraMap R K a)) -
        count K v (spanSingleton R⁰ (algebraMap R K (b:R))) := by
    rw [← spanSingleton_div_spanSingleton, div_eq_mul_inv, count_mul K v hsa (inv_ne_zero hsb),
      count_inv, sub_eq_add_neg]
  rw [map_div₀, key a ha0, key (b:R) hb0, hcount, div_eq_mul_inv, ← WithZero.exp_neg,
    ← WithZero.exp_add]
  congr 1
  ring

/-- The `v`-adic order of a unit `x : Kˣ` is `- count v (x)`: the additive form of
`valuation_eq_exp_neg_count`. -/
theorem toAdd_valuationOfNeZero (v : HeightOneSpectrum R) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) =
      - count K v (spanSingleton R⁰ (x : K)) := by
  have h : (v.valuationOfNeZero x : WithZero (Multiplicative ℤ)) =
      WithZero.exp (- count K v (spanSingleton R⁰ (x : K))) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, valuation_eq_exp_neg_count v x.ne_zero]
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.coe_inj] at h
  rw [h, toAdd_ofAdd]

/-
### The `n`-th root as a homomorphism

On the subgroup of fractional ideals all of whose valuations are divisible by `n`, the `n`-th
root is a genuine group homomorphism (not merely an existence statement): dividing every
valuation by `n` is additive there.
-/

section NthRoot

variable (R K)

/-- The subgroup of fractional ideals whose valuations are all divisible by `n`. -/
def nDivisible (n : ℕ) : Subgroup (FractionalIdeal R⁰ K)ˣ where
  carrier := {I | ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K)}
  one_mem' v := by rw [Units.val_one, count_one]; exact dvd_zero _
  mul_mem' {I J} hI hJ v := by
    rw [Units.val_mul, count_mul K v (Units.ne_zero I) (Units.ne_zero J)]
    exact dvd_add (hI v) (hJ v)
  inv_mem' {I} hI v := by
    rw [Units.val_inv_eq_inv_val, count_inv]; exact (hI v).neg_right

/-- The `n`-th root ideal of `I`: its valuations divided by `n`. -/
noncomputable def nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) : (FractionalIdeal R⁰ K)ˣ :=
  ofFinsupp (Finsupp.mapRange (· / (n:ℤ)) (by simp) (toFinsupp I))

lemma count_nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    count K v (nthRootFun R K n I : FractionalIdeal R⁰ K) =
      count K v (I : FractionalIdeal R⁰ K) / n := by
  rw [nthRootFun, count_ofFinsupp, Finsupp.mapRange_apply, toFinsupp_apply]

/-- The `n`-th root as a group homomorphism on the `n`-divisible subgroup. -/
noncomputable def nthRootHom (n : ℕ) : nDivisible R K n →* (FractionalIdeal R⁰ K)ˣ where
  toFun I := nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ)
  map_one' := count_injective fun v ↦ by
    simp only [count_nthRootFun, Subgroup.coe_one, Units.val_one, count_one, Int.zero_ediv]
  map_mul' I J := count_injective fun v ↦ by
    rw [count_nthRootFun, Units.val_mul, count_mul K v (Units.ne_zero _) (Units.ne_zero _),
      count_nthRootFun, count_nthRootFun, Subgroup.coe_mul, Units.val_mul,
      count_mul K v (Units.ne_zero _) (Units.ne_zero _), Int.add_ediv_of_dvd_left (I.2 v)]

variable {R K} in
@[simp] lemma nthRootHom_apply (n : ℕ) (I : nDivisible R K n) :
    nthRootHom R K n I = nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ) := rfl

/-- The `n`-th root homomorphism is a genuine `n`-th root. -/
lemma nthRootHom_pow (n : ℕ) (I : nDivisible R K n) :
    (nthRootHom R K n I) ^ n = (I : (FractionalIdeal R⁰ K)ˣ) := by
  apply count_injective
  intro v
  rw [Units.val_pow_eq_pow_val, count_pow, nthRootHom_apply,
    count_nthRootFun, Int.mul_ediv_cancel' (I.2 v)]

end NthRoot

/-
### The `n`-th-root class map and its kernel

For a unit `u : Kˣ` whose principal ideal has all valuations divisible by `n`, the `n`-th root
`𝔞` of `(u)` has a well-defined class in `ClassGroup R`. The class vanishes exactly when `u` is
a unit of `R` times an `n`-th power in `Kˣ` — the exactness of the fundamental sequence
`1 → Rˣ/(Rˣ)ⁿ → K(∅,n) → Cl(R)[n]` at the middle spot, stated here before any quotients are
taken.
-/

section NthRootClass

variable (R K)

/-- The units of `K` whose principal fractional ideal has all valuations divisible by `n`. -/
def unitsNDivisible (n : ℕ) : Subgroup Kˣ :=
  Subgroup.comap (toPrincipalIdeal R K) (nDivisible R K n)

/-- The restriction of `toPrincipalIdeal` to `unitsNDivisible`, into the `n`-divisible
subgroup. -/
noncomputable def unitsNDivisibleToNDivisible (n : ℕ) :
    unitsNDivisible R K n →* nDivisible R K n :=
  ((toPrincipalIdeal R K).comp (unitsNDivisible R K n).subtype).codRestrict _ (fun x ↦ x.2)

@[simp] lemma coe_unitsNDivisibleToNDivisible (n : ℕ) (u : unitsNDivisible R K n) :
    (unitsNDivisibleToNDivisible R K n u : (FractionalIdeal R⁰ K)ˣ) =
      toPrincipalIdeal R K (u : Kˣ) := rfl

/-- The `n`-th-root class map: the class of the `n`-th root of the principal ideal `(u)`. -/
noncomputable def nthRootClass (n : ℕ) : unitsNDivisible R K n →* ClassGroup R :=
  (ClassGroup.mk K).comp ((nthRootHom R K n).comp (unitsNDivisibleToNDivisible R K n))

@[simp]
lemma nthRootClass_apply (n : ℕ) (u : unitsNDivisible R K n) :
    nthRootClass R K n u =
      ClassGroup.mk K (nthRootHom R K n (unitsNDivisibleToNDivisible R K n u)) :=
  rfl

/-- **Exactness of the fundamental sequence at the middle spot**: the `n`-th-root class of `u`
vanishes exactly when `u` is a unit of `R` times an `n`-th power. -/
lemma nthRootClass_eq_one_iff {n : ℕ} (hn : n ≠ 0) (u : unitsNDivisible R K n) :
    nthRootClass R K n u = 1 ↔
      ∃ (a : Rˣ) (w : Kˣ), Units.map (algebraMap R K : R →* K) a * w ^ n = (u : Kˣ) := by
  rw [nthRootClass_apply, ClassGroup.mk_eq_one_iff_exists]
  constructor
  · intro ⟨w, hw⟩
    -- the `n`-th power of the found generator `w` generates `(u)`, so `u / wⁿ` is a unit of `R`
    have hpow : toPrincipalIdeal R K (w ^ n) = toPrincipalIdeal R K (u : Kˣ) := by
      rw [map_pow, hw, nthRootHom_pow, coe_unitsNDivisibleToNDivisible]
    have h1 : toPrincipalIdeal R K ((u : Kˣ) * (w ^ n)⁻¹) = 1 := by
      rw [map_mul, map_inv, hpow, mul_inv_cancel]
    obtain ⟨a, ha⟩ := (toPrincipalIdeal_eq_one_iff _).mp h1
    exact ⟨a, w, by rw [ha]; group⟩
  · intro ⟨a, w, hw⟩
    -- `w` generates the `n`-th root: its valuations are `count (u) / n`
    refine ⟨w, count_injective fun v ↦ ?_⟩
    have hcu : count K v ((toPrincipalIdeal R K (u : Kˣ) : (FractionalIdeal R⁰ K)ˣ) :
        FractionalIdeal R⁰ K) = n * count K v
          ((toPrincipalIdeal R K w : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) := by
      rw [← hw, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        count_mul K v (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)), count_pow,
        (toPrincipalIdeal_eq_one_iff _).mpr ⟨a, rfl⟩, Units.val_one, count_one, zero_add]
    rw [nthRootHom_apply, count_nthRootFun, coe_unitsNDivisibleToNDivisible, hcu,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hn)]

end NthRootClass

end FractionalIdeal

end
/- ===== end EllipticCurves/Mathlib/FractionalIdeal.lean ===== -/

/- ===== begin EllipticCurves/Mathlib/SIntegers.lean (EllipticCurves @ c4c72f486112) ===== -/
section

/-
# The ring of `S`-integers is a Dedekind domain

Let `R` be a Dedekind domain with fraction field `K` and let `S` be a set of primes of `R`.
`Mathlib.RingTheory.DedekindDomain.SInteger` defines the subalgebra `Set.integer S K` of
`S`-integers, `𝒪_S = {x : K | ∀ v ∉ S, v x ≤ 1} = ⋂_{v ∉ S} R_v`, but proves nothing about its
ring structure. This file develops it. The goal is:

* `𝒪_S` is a Dedekind domain with fraction field `K`;
* its height one primes are exactly the `v ∉ S`, via `v ↦ 𝒪_S ∩ v`;
* its class group is `Cl(R)` modulo the subgroup generated by the classes of the `v ∈ S`.

These are the facts needed in `EllipticCurves.Mathlib.SelmerGroup` to construct the right-hand
map of the fundamental exact sequence, and they reduce the whole exact sequence to the case
`S = ∅`, where the map to the class group is simply `x ↦ [𝔞]` for the ideal with `𝔞 ^ n = (x)`.
They are of independent interest, and Mathlib has none of them.

## A warning

`𝒪_S` is **not** in general a localization of `R`. Localizing at
`M = {r : R | r ≠ 0 ∧ ∀ v ∉ S, v r = 1}` gives a subring of `𝒪_S`, but it can be strictly
smaller: if `Cl(R) ≅ ℤ` is generated by the class of a single prime `v` and `S = {v}`, then
`M = Rˣ`, because no power `v ^ k` with `k ≠ 0` is principal; yet `𝒪_S ⊋ R`, since for any
integral ideal `𝔞` in the class of `v` the fractional ideal `𝔞 * v⁻¹` is principal, generated by
some `x` with `v x < 1` and `w x ≤ 1` for `w ≠ v`. So `𝒪_S` has to be handled as a general
overring of `R`, not as a ring of fractions.

The classical statement in the appropriate generality is that *every* overring of a Dedekind
domain (i.e. every ring between `R` and `K`) is a Dedekind domain. The proofs below use the
`S`-integer description directly (via the denominator-ideal argument in `map_comap_eq`), which
keeps them short; upstreaming to Mathlib might instead aim for the general overring statement.

## Implementation notes

`Set.integer S K` is a `Subalgebra R K`. Since it sits between `R` and `K`, the instance
`Localization.subalgebra.instIsFractionRingSubtypeMemSubalgebra` already makes `K` its fraction
field, so `HeightOneSpectrum`-style valuation theory applies as soon as we know it is a Dedekind
domain.

## Main statements

* `IsDedekindDomain.SInteger.isIntegrallyClosed`: `𝒪_S` is integrally closed.
* `IsDedekindDomain.SInteger.isDedekindDomain`: `𝒪_S` is a Dedekind domain.
* `IsDedekindDomain.SInteger.heightOneSpectrumEquiv`: the primes of `𝒪_S` are the `v ∉ S`, and
  `valuation_heightOneSpectrumEquiv`: the valuations restrict those of `R`.
* `IsDedekindDomain.SInteger.extendedHom_surjective` and `finite_classGroup`: extension of ideals
  `Cl(R) → Cl(𝒪_S)` is surjective, so `Cl(𝒪_S)` is finite whenever `Cl(R)` is.
* `IsDedekindDomain.SInteger.classGroupEquiv`: `Cl(𝒪_S) ≃* Cl(R) ⧸ ⟨[v] : v ∈ S⟩`.

-/

open IsDedekindDomain FractionalIdeal

open scoped nonZeroDivisors Classical

section DenomIdeal

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]

/-- The denominator ideal of `x : K`: the colon ideal `(R : x) = {r : R | r • x ∈ R}`. -/
abbrev IsDedekindDomain.SInteger.denomIdeal (x : K) : Ideal R := (1 : Submodule R K).colon {x}

lemma IsDedekindDomain.SInteger.mem_denomIdeal_iff {x : K} {r : R} :
    r ∈ denomIdeal K x ↔ ∃ s : R, algebraMap R K r * x = algebraMap R K s := by
  rw [Submodule.mem_colon_singleton, Algebra.smul_def, Submodule.mem_one]
  exact exists_congr fun s ↦ eq_comm

end DenomIdeal

namespace IsDedekindDomain.SInteger

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

lemma toSubring_le_valuationSubring {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (S.integer K).toSubring ≤ (v.valuation K).valuationSubring.toSubring :=
  fun _ hx ↦ hx v hv

/-- The fraction field of the ring of `S`-integers is `K`. This is already an instance, as
`Set.integer S K` is a subalgebra of `K` over `R`. -/
example : IsFractionRing (S.integer K) K := inferInstance

/-- The ring of `S`-integers is integrally closed: it is an intersection of valuation subrings
of `K`, each of which is integrally closed in `K`. -/
instance isIntegrallyClosed : IsIntegrallyClosed (S.integer K) := by
  rw [isIntegrallyClosed_iff K]
  intro x hx
  refine ⟨⟨x, fun v hv ↦ ?_⟩, rfl⟩
  -- work inside the valuation subring `V` of `v`, which contains `𝒪_S`
  set V := (v.valuation K).valuationSubring with hV
  let _ : Algebra (S.integer K) V :=
    (Subring.inclusion (toSubring_le_valuationSubring K S hv)).toAlgebra
  have _ : IsScalarTower (S.integer K) V K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp inferInstance (hx.tower_top (A := V))
  rw [← hy]
  exact y.property

/-
### Primes in `S` become the unit ideal

For `v ∈ S` the inverse `v⁻¹` of `v` as a fractional ideal consists of `S`-integers, because an
element `y` with `y * v ⊆ R` can have a pole only at `v`. As `v * v⁻¹ = 1`, the extension of `v`
to `𝒪_S` is therefore the unit ideal. This is the one place where the Dedekind property of `R`
enters, and it is what makes `𝒪_S` bigger than `R`.
-/

/-- A height one prime is not contained in any other one. -/
lemma exists_mem_notMem {v w : HeightOneSpectrum R} (h : w ≠ v) :
    ∃ a ∈ v.asIdeal, a ∉ w.asIdeal := by
  by_contra! hc
  exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)

/-- For `v ∈ S`, the fractional ideal `v⁻¹` consists of `S`-integers. -/
lemma mem_integer_of_mem_inv {v : HeightOneSpectrum R} (hv : v ∈ S) {y : K}
    (hy : y ∈ (v.asIdeal : FractionalIdeal R⁰ K)⁻¹) : y ∈ S.integer K := by
  intro w hw
  obtain ⟨a, ha, haw⟩ := exists_mem_notMem (show w ≠ v by rintro rfl; exact hw hv)
  have h1 : y * algebraMap R K a ∈ (1 : FractionalIdeal R⁰ K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)).mp hy _
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ ha)
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp h1
  have h2 : w.valuation K (y * algebraMap R K a) ≤ 1 := hr ▸ w.valuation_le_one r
  rwa [map_mul, w.valuation_eq_one_iff_notMem.mpr haw, mul_one] at h2

/-- For `v ∈ S`, the extension of `v` to the ring of `S`-integers is the unit ideal. -/
lemma map_asIdeal_eq_top {v : HeightOneSpectrum R} (hv : v ∈ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal = ⊤ := by
  set A := S.integer K with hA
  set M := Ideal.map (algebraMap R A) v.asIdeal with hM
  -- `1 ∈ v * v⁻¹`, as a submodule of `K`
  have h1 : (1 : K) ∈
      (v.asIdeal : FractionalIdeal R⁰ K) * (v.asIdeal : FractionalIdeal R⁰ K)⁻¹ := by
    rw [FractionalIdeal.coe_ideal_mul_inv _ v.ne_bot]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at h1
  -- every element of the product that is an `S`-integer lies in `M`
  refine Ideal.eq_top_iff_one M |>.mpr ?_
  suffices H : ∀ x ∈ (v.asIdeal : FractionalIdeal R⁰ K) * (v.asIdeal : FractionalIdeal R⁰ K)⁻¹,
      ∃ hx : x ∈ A, (⟨x, hx⟩ : A) ∈ M by
    obtain ⟨hx, hx'⟩ := H 1 (by rwa [← FractionalIdeal.coe_mul, FractionalIdeal.mem_coe] at h1)
    exact (show (⟨1, hx⟩ : A) = 1 from rfl) ▸ hx'
  intro x hx
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at hx
  refine Submodule.mul_induction_on hx (fun a ha y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · obtain ⟨a, ha', rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp
      ((FractionalIdeal.mem_coe (I := (v.asIdeal : FractionalIdeal R⁰ K))).mpr ha)
    have hyA : y ∈ A := mem_integer_of_mem_inv K S hv
      ((FractionalIdeal.mem_coe (I := (v.asIdeal : FractionalIdeal R⁰ K)⁻¹)).mpr hy)
    have haA : algebraMap R K a ∈ A := A.algebraMap_mem a
    refine ⟨mul_mem haA hyA, ?_⟩
    have he : (⟨algebraMap R K a * y, mul_mem haA hyA⟩ : A) = algebraMap R A a * ⟨y, hyA⟩ := rfl
    rw [he]
    exact Ideal.mul_mem_right _ M (Ideal.mem_map_of_mem _ ha')
  · obtain ⟨hx, hx'⟩ := hx
    obtain ⟨hy, hy'⟩ := hy
    exact ⟨add_mem hx hy, add_mem hx' hy'⟩

/-
### Ideals of `𝒪_S` are extended from `R`

Let `I` be an ideal of `𝒪_S` and `J = I ∩ R` its contraction. For `x ∈ I` the denominator ideal
`𝔡 x = {r : R | r * x ∈ R}` is divisible only by primes in `S`, because `x` is `w`-integral for
`w ∉ S`. Hence `𝔡 x * 𝒪_S = ⊤` by `map_asIdeal_eq_top`, so `1 = ∑ dᵢ cᵢ` with `dᵢ ∈ 𝔡 x` and
`cᵢ ∈ 𝒪_S`, and `x = ∑ (dᵢ * x) * cᵢ` exhibits `x` as an element of `J * 𝒪_S`, since
`dᵢ * x ∈ R ∩ I = J`.

Noetherianity is immediate from this: `J` is finitely generated as `R` is Noetherian, hence so
is its extension `I`.
-/

/-- The denominator ideal of an `S`-integer is not contained in any prime off `S`: at such a
prime `x` is integral, so it has a denominator away from the prime. -/
lemma denomIdeal_not_le {x : K} (hx : x ∈ S.integer K) {w : HeightOneSpectrum R} (hw : w ∉ S) :
    ¬ denomIdeal K x ≤ w.asIdeal := by
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x (hx w hw)
  refine fun hle ↦ d.property (hle ?_)
  rw [mem_denomIdeal_iff]
  exact ⟨n, by rw [mul_comm]; exact hnd⟩

/-- The denominator ideal of any `x : K` is nonzero: a common denominator lies in it. -/
lemma denomIdeal_ne_bot (x : K) : denomIdeal K x ≠ (⊥ : Ideal R) := by
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj R⁰ x
  refine fun h0 ↦ nonZeroDivisors.ne_zero hb ?_
  have : b ∈ denomIdeal K x := by rw [mem_denomIdeal_iff]; exact ⟨a, by rw [mul_comm]; exact hab⟩
  simpa [h0] using this

/-- The denominator ideal of an `S`-integer extends to the unit ideal of `𝒪_S`: all its prime
factors lie in `S`, and each of those extends to the unit ideal by `map_asIdeal_eq_top`. -/
lemma map_denomIdeal_eq_top {x : K} (hx : x ∈ S.integer K) :
    Ideal.map (algebraMap R (S.integer K)) (denomIdeal K x) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  have h𝔭le : denomIdeal K x ≤ M.comap (algebraMap R (S.integer K)) :=
    (Ideal.le_comap_map).trans (Ideal.comap_mono hle)
  have h𝔭ne : M.comap (algebraMap R (S.integer K)) ≠ ⊥ :=
    fun h0 ↦ denomIdeal_ne_bot K x (le_bot_iff.mp (h0 ▸ h𝔭le))
  have hprime : (M.comap (algebraMap R (S.integer K))).IsPrime := hM.isPrime.comap _
  have hwS : (⟨_, hprime, h𝔭ne⟩ : HeightOneSpectrum R) ∈ S :=
    by_contra fun hwn ↦ denomIdeal_not_le K S hx hwn h𝔭le
  have htop := map_asIdeal_eq_top K S hwS
  exact hM.ne_top (top_le_iff.mp (htop.ge.trans Ideal.map_comap_le))

/-- **Every ideal of `𝒪_S` is extended from `R`.** -/
theorem map_comap_eq (I : Ideal (S.integer K)) :
    Ideal.map (algebraMap R (S.integer K)) (I.comap (algebraMap R (S.integer K))) = I := by
  refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
  set f := algebraMap R (S.integer K) with hf
  set J' := Ideal.map f (I.comap f) with hJ'
  have coeval (r : R) : ((f r : S.integer K) : K) = algebraMap R K r := by
    rw [IsScalarTower.algebraMap_apply R (S.integer K) K]; rfl
  -- for a denominator `d` of `x`, the product `f d * x` is extended from `R` and lies in `I`
  have key (d : R) (hd : d ∈ denomIdeal K (x : K)) : f d * x ∈ J' := by
    rw [mem_denomIdeal_iff] at hd
    obtain ⟨s, hs⟩ := hd
    have hfx : f d * x = f s := by
      apply Subtype.val_injective
      rw [Subalgebra.coe_mul, coeval d, coeval s, hs]
    rw [hfx]
    exact Ideal.mem_map_of_mem f (show f s ∈ I from hfx ▸ I.mul_mem_left _ hx)
  -- the elements `r` with `r * x ∈ J'` form an ideal containing the extension of `denomIdeal`
  let K' : Ideal (S.integer K) :=
    { carrier := {r | r * x ∈ J'}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by simpa [add_mul] using J'.add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        simpa only [smul_eq_mul, Set.mem_ofPred_eq, mul_assoc] using J'.mul_mem_left c ha }
  have hsub : Ideal.map f (denomIdeal K (x : K)) ≤ K' := Ideal.map_le_iff_le_comap.mpr key
  have hmtop : Ideal.map f (denomIdeal K (x : K)) = ⊤ := map_denomIdeal_eq_top K S x.property
  have h1 : (1 : S.integer K) * x ∈ J' := hsub (hmtop.ge Submodule.mem_top)
  simpa using h1

/-
### The Dedekind property
-/

/-- The ring of `S`-integers is Noetherian: every ideal is extended from the Noetherian
ring `R` by `map_comap_eq`. -/
instance isNoetherianRing : IsNoetherianRing (S.integer K) := by
  refine (isNoetherianRing_iff_ideal_fg _).mpr fun I ↦ ?_
  rw [← map_comap_eq K S I]
  exact Ideal.FG.map (IsNoetherian.noetherian (R := R) (I.comap (algebraMap R (S.integer K))))
    (algebraMap R (S.integer K))

/-- The contraction to `R` of a nonzero prime of `𝒪_S` is a nonzero prime: if it were zero, the
prime would be `map ⊥ = ⊥` by `map_comap_eq`. -/
lemma comap_ne_bot {P : Ideal (S.integer K)} (hP : P ≠ ⊥) :
    P.comap (algebraMap R (S.integer K)) ≠ ⊥ := by
  intro h0
  exact hP (by rw [← map_comap_eq K S P, h0, Ideal.map_bot])

/-- The ring of `S`-integers has Krull dimension at most `1`: the contraction to `R` of a
nonzero prime is maximal, and equalities of ideals lift back through `map_comap_eq`. -/
instance dimensionLEOne : Ring.DimensionLEOne (S.integer K) := by
  refine ⟨fun {P} hP hPp ↦ ?_⟩
  set f := algebraMap R (S.integer K) with hf
  -- pass to a maximal ideal `M` above `P` and compare contractions in `R`
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hPp.ne_top
  have hcP : P.comap f ≠ ⊥ := comap_ne_bot K S hP
  have hMne : M ≠ ⊥ := fun h ↦ hP (le_bot_iff.mp (h ▸ hPM))
  have hcM : M.comap f ≠ ⊥ := comap_ne_bot K S hMne
  -- both contractions are maximal in `R`, and one contains the other, so they are equal
  have hcPmax : (P.comap f).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime hcP (hPp.comap f)
  have hcMprime : (M.comap f).IsPrime := hM.isPrime.comap f
  have heq : P.comap f = M.comap f :=
    hcPmax.eq_of_le hcMprime.ne_top (Ideal.comap_mono hPM)
  -- lift the equality back through `map_comap_eq`
  rwa [← map_comap_eq K S P, heq, map_comap_eq K S M]

/-- **The ring of `S`-integers of a Dedekind domain is a Dedekind domain.** -/
instance isDedekindDomain : IsDedekindDomain (S.integer K) where

/-
### The height one spectrum

The primes of `𝒪_S` are the primes `v ∉ S`, via `v ↦ 𝒪_S ∩ v`. Under this correspondence the
`v`-adic valuation of `𝒪_S` is the restriction of the `v`-adic valuation of `R`, so the Selmer
group of `𝒪_S` relative to `∅` is the Selmer group of `R` relative to `S`.
-/

/-- For `v ∉ S`, the extension of `v` to `𝒪_S` is a proper ideal: it is contained in the proper
ideal of `S`-integers with `v`-valuation `< 1` (which does not contain `1`). -/
lemma map_asIdeal_ne_top {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊤ := by
  set f := algebraMap R (S.integer K) with hf
  have coeval (r : R) : ((f r : S.integer K) : K) = algebraMap R K r := by
    rw [IsScalarTower.algebraMap_apply R (S.integer K) K]; rfl
  let 𝔪 : Ideal (S.integer K) :=
    { carrier := {x | v.valuation K (x : K) < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, Subalgebra.coe_add]
        exact lt_of_le_of_lt ((v.valuation K).map_add _ _) (max_lt ha hb)
      smul_mem' := fun c {a} ha ↦ by
        have hc : v.valuation K (c : K) ≤ 1 := c.property v hv
        rw [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul]
        calc v.valuation K (c : K) * v.valuation K (a : K)
            ≤ 1 * v.valuation K (a : K) := by gcongr
          _ = v.valuation K (a : K) := one_mul _
          _ < 1 := ha }
  have hle : Ideal.map f v.asIdeal ≤ 𝔪 :=
    Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      show v.valuation K ((f a : S.integer K) : K) < 1
      rw [coeval]; exact (v.valuation_lt_one_iff_mem a).mpr ha
  intro htop
  have h1 : v.valuation K ((1 : S.integer K) : K) < 1 := le_trans htop.ge hle Submodule.mem_top
  simp at h1

lemma comap_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).comap (algebraMap R (S.integer K)) =
      v.asIdeal := by
  set f := algebraMap R (S.integer K) with hf
  refine (v.isMaximal.eq_of_le ?_ Ideal.le_comap_map).symm
  rw [Ne, Ideal.comap_eq_top_iff]
  exact map_asIdeal_ne_top K S hv

lemma isMaximal_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).IsMaximal := by
  set f := algebraMap R (S.integer K) with hf
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (map_asIdeal_ne_top K S hv)
  have hcle : v.asIdeal ≤ M.comap f := (comap_map_asIdeal K S hv).ge.trans (Ideal.comap_mono hle)
  have hceq : M.comap f = v.asIdeal :=
    (v.isMaximal.eq_of_le (hM.isPrime.comap f).ne_top hcle).symm
  rwa [← map_comap_eq K S M, hceq] at hM

/-- The extension of `v` to `𝒪_S` is a nonzero ideal: `v` is nonzero and the map is injective. -/
lemma map_asIdeal_ne_bot {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊥ := by
  intro h
  refine v.ne_bot ?_
  rw [← comap_map_asIdeal K S hv, h,
    Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R (S.integer K))]

/-- The prime of `𝒪_S` above a prime `v ∉ S` of `R`: the extension of `v`. -/
noncomputable def primeOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    HeightOneSpectrum (S.integer K) where
  asIdeal := Ideal.map (algebraMap R (S.integer K)) v.asIdeal
  isPrime := (isMaximal_map_asIdeal K S hv).isPrime
  ne_bot := map_asIdeal_ne_bot K S hv

@[simp] lemma primeOfNotMem_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (primeOfNotMem K S hv).asIdeal = Ideal.map (algebraMap R (S.integer K)) v.asIdeal :=
  rfl

/-- The prime of `R` below a prime `P` of `𝒪_S`. -/
noncomputable def primeBelow (P : HeightOneSpectrum (S.integer K)) : HeightOneSpectrum R where
  asIdeal := P.asIdeal.comap (algebraMap R (S.integer K))
  isPrime := P.isPrime.comap _
  ne_bot := comap_ne_bot K S P.ne_bot

@[simp] lemma primeBelow_asIdeal (P : HeightOneSpectrum (S.integer K)) :
    (primeBelow K S P).asIdeal = P.asIdeal.comap (algebraMap R (S.integer K)) :=
  rfl

lemma primeBelow_notMem (P : HeightOneSpectrum (S.integer K)) : primeBelow K S P ∉ S := by
  intro hv
  have h1 := map_asIdeal_eq_top K S hv
  rw [primeBelow_asIdeal, map_comap_eq] at h1
  exact P.isPrime.ne_top h1

/-- The primes of `𝒪_S` are exactly the primes of `R` not in `S`. -/
noncomputable def heightOneSpectrumEquiv :
    {v : HeightOneSpectrum R // v ∉ S} ≃ HeightOneSpectrum (S.integer K) where
  toFun v := primeOfNotMem K S v.property
  invFun P := ⟨primeBelow K S P, primeBelow_notMem K S P⟩
  left_inv v := Subtype.ext <| HeightOneSpectrum.ext <| comap_map_asIdeal K S v.property
  right_inv P := HeightOneSpectrum.ext <| map_comap_eq K S P.asIdeal

/-- For `v ∉ S`, the contraction of the extension of `v ^ n` is `v ^ n`: the contraction divides
`v ^ n`, so it is `v ^ j`; extending back gives `Pⱼ = Pₙ`, whence `j = n`. -/
lemma comap_map_pow {v : HeightOneSpectrum R} (hv : v ∉ S) (n : ℕ) :
    (Ideal.map (algebraMap R (S.integer K)) (v.asIdeal ^ n)).comap
        (algebraMap R (S.integer K)) = v.asIdeal ^ n := by
  set f := algebraMap R (S.integer K) with hf
  have hP0 : Ideal.map f v.asIdeal ≠ 0 := map_asIdeal_ne_bot K S hv
  have hPnu : ¬ IsUnit (Ideal.map f v.asIdeal) :=
    fun h ↦ map_asIdeal_ne_top K S hv (Ideal.isUnit_iff.mp h)
  refine le_antisymm ?_ Ideal.le_comap_map
  have hdvd : (Ideal.map f (v.asIdeal ^ n)).comap f ∣ v.asIdeal ^ n :=
    Ideal.dvd_iff_le.mpr Ideal.le_comap_map
  obtain ⟨j, -, hassoc⟩ := (dvd_prime_pow v.prime n).mp hdvd
  rw [associated_iff_eq] at hassoc
  have hmapQ : Ideal.map f ((Ideal.map f (v.asIdeal ^ n)).comap f) =
      Ideal.map f (v.asIdeal ^ n) := map_comap_eq K S _
  rw [hassoc, Ideal.map_pow, Ideal.map_pow] at hmapQ
  rw [hassoc, (pow_inj_of_not_isUnit hPnu hP0).mp hmapQ]

/-- For `v ∉ S`, the `Pᵥ`-adic valuation on `R` (computed in `𝒪_S`) is the `v`-adic valuation:
the two chains of prime powers `v ^ k` and `Pᵥ ^ k` have matching membership. -/
lemma intValuationDef_map {v : HeightOneSpectrum R} (hv : v ∉ S) (a : R) :
    (primeOfNotMem K S hv).intValuationDef (algebraMap R (S.integer K) a) =
      v.intValuationDef a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hfa : algebraMap R (S.integer K) a ≠ 0 := fun h ↦ ha
    (FaithfulSMul.algebraMap_injective R (S.integer K)
      (h.trans (map_zero (algebraMap R (S.integer K))).symm))
  have hmem (k : ℕ) : a ∈ v.asIdeal ^ k ↔
      algebraMap R (S.integer K) a ∈ (primeOfNotMem K S hv).asIdeal ^ k := by
    rw [primeOfNotMem_asIdeal, ← Ideal.map_pow, ← Ideal.mem_comap, comap_map_pow K S hv]
  suffices h : Associates.count (Associates.mk (primeOfNotMem K S hv).asIdeal)
        (Associates.mk (Ideal.span {algebraMap R (S.integer K) a})).factors =
      Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {a})).factors by
    rw [v.intValuationDef_if_neg ha, (primeOfNotMem K S hv).intValuationDef_if_neg hfa, h]
  refine Nat.le_antisymm ?_ ?_
  · exact (v.le_count_iff ha _).mpr
      ((hmem _).mpr (((primeOfNotMem K S hv).le_count_iff hfa _).mp le_rfl))
  · exact ((primeOfNotMem K S hv).le_count_iff hfa _).mpr
      ((hmem _).mp ((v.le_count_iff ha _).mp le_rfl))

/-- The valuation of `𝒪_S` at the prime above `v` is the valuation of `R` at `v`. -/
lemma valuation_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S}) (x : K) :
    (heightOneSpectrumEquiv K S v).valuation K x = (v : HeightOneSpectrum R).valuation K x := by
  have hR (a : R) : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
      (v : HeightOneSpectrum R).valuation K (algebraMap R K a) := by
    have e1 : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
        (primeOfNotMem K S v.property).intValuationDef (algebraMap R (S.integer K) a) := by
      rw [IsScalarTower.algebraMap_apply R (S.integer K) K a,
        HeightOneSpectrum.valuation_of_algebraMap]; rfl
    rw [e1, intValuationDef_map K S v.property a, HeightOneSpectrum.valuation_of_algebraMap]; rfl
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, map_div₀, hR a, hR b]

/-
### The class group
-/

/-- `𝒪_S` is torsion-free over `R`, as `R` embeds into it. -/
instance : Module.IsTorsionFree R (S.integer K) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  exact FaithfulSMul.algebraMap_injective R (S.integer K)

/-- Extension of ideals `Cl(R) → Cl(𝒪_S)` is surjective: every ideal of `𝒪_S` is extended from
`R` (`map_comap_eq`). -/
lemma extendedHom_surjective :
    Function.Surjective (ClassGroup.extendedHom R (S.integer K)) := by
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hI : (I : Ideal (S.integer K)) ≠ ⊥ := by
    have := I.2; rwa [mem_nonZeroDivisors_iff_ne_zero] at this
  refine ⟨ClassGroup.mk0 ⟨(I : Ideal (S.integer K)).comap (algebraMap R (S.integer K)),
    mem_nonZeroDivisors_iff_ne_zero.mpr (comap_ne_bot K S hI)⟩, ?_⟩
  rw [ClassGroup.extendedHom_mk0]
  exact congrArg _ (Subtype.ext (map_comap_eq K S _))

/-- The class group of `𝒪_S` is finite as soon as that of `R` is, being a quotient of it. -/
instance finite_classGroup [Finite (ClassGroup R)] : Finite (ClassGroup (S.integer K)) :=
  .of_surjective _ (extendedHom_surjective K S)

end IsDedekindDomain.SInteger

end
/- ===== end EllipticCurves/Mathlib/SIntegers.lean ===== -/

/- ===== begin EllipticCurves/Mathlib/SelmerGroup.lean (EllipticCurves @ c4c72f486112) ===== -/
section

/-
# Finiteness of Selmer groups

Let `R` be a Dedekind domain with fraction field `K`, let `S` be a set of primes of `R` and let
`n` be a positive integer. `Mathlib.RingTheory.DedekindDomain.SelmerGroup` defines the Selmer
group `K(S,n) ≤ Kˣ/(Kˣ)ⁿ` as the classes whose `v`-adic valuation is divisible by `n` for all
`v ∉ S`, and records as a `TODO` both the maps in the fundamental exact sequence and the
finiteness of `K(S,n)`. This file supplies them, and deduces the finiteness of the Selmer group
of a finite étale `K`-algebra, which is what the proof of the Weak Mordell-Weil theorem
(`EllipticCurves.WeakMordellWeil`, Step 7) needs.

## The hypotheses

The finiteness of `K(S,n)` is *not* automatic for a general Dedekind domain: it fails already for
`R = K` a field with `Kˣ` not `n`-divisible-of-finite-index. The fundamental exact sequence
```
1 → 𝒪_S(K)ˣ / (𝒪_S(K)ˣ)ⁿ → K(S,n) → Cl_S(R)[n] → 1
```
shows that the two things one needs are

* the `S`-unit group `Set.unit S K` is finitely generated, and
* the `S`-class group `Cl_S(R)` is finite.

Each of these follows from the corresponding statement for `S = ∅` together with `S` being finite:
`Cl_S(R)` is by construction a quotient of `Cl(R)`, and `𝒪_S(K)ˣ` is an extension of a subgroup
of the free abelian group `ℤ^S` by `Rˣ`. So the weakest reasonable hypotheses, and the ones used
below, are

* `[Finite (ClassGroup R)]`,
* `[Group.FG Rˣ]`,
* `S.Finite`, and
* `[NeZero n]`.

For `R` the ring of integers of a number field, the first is the class number theorem
(`Fintype (ClassGroup (𝓞 K))`) and the second is Dirichlet's unit theorem
(`Monoid.FG (𝓞 K)ˣ`), both in Mathlib; see the section `NumberField` at the end. Nothing here
needs `R` to be of *arithmetic* type beyond these two properties, and in particular the results
apply verbatim to the ring of integers of a function field.

Note that `[NeZero n]` cannot be dropped: `K(S,0) = Kˣ`.

## Implementation

The `S`-class group is realized as `ClassGroup (S.integer K)`, the class group of the ring
`𝒪_S = Set.integer S K` of `S`-integers, which `EllipticCurves.Mathlib.SIntegers` shows to be a
Dedekind domain
with fraction field `K`, height one spectrum `{v | v ∉ S}` (valuation-compatibly) and finite
class group whenever `Cl(R)` is finite. Via this dictionary the Selmer condition on a class
`u(Kˣ)ⁿ ∈ K(S,n)` says exactly that the principal fractional ideal `(u)` of `𝒪_S` has all its
valuations divisible by `n` (`mem_selmerGroup_iff_unitsNDivisible`), so the `n`-th-root class
map of `EllipticCurves.Mathlib.FractionalIdeal` (`FractionalIdeal.nthRootClass`, built from the
isomorphism of
the group of fractional ideals with the free abelian group on the primes) descends to the
right-hand map `toSClassGroup : K(S,n) →* Cl(𝒪_S)` of the fundamental exact sequence.

Note that `toSClassGroup` is *not* surjective onto `Cl(𝒪_S)` in general: its image is the
`n`-torsion subgroup (`range_toSClassGroup`), as the sequence above says.

## Main definitions

* `IsDedekindDomain.sUnitValuation`: the tuple of `v`-adic valuations of an `S`-unit,
  for `v ∈ S`.
* `IsDedekindDomain.sUnitToSelmer` and `IsDedekindDomain.sUnitModPowToSelmer`: the left-hand map
  of the fundamental exact sequence.
* `IsDedekindDomain.toSClassGroup`: the right-hand map of the fundamental exact sequence.
* `IsDedekindDomain.selmerGroupPi` and `IsDedekindDomain.selmerGroupOfEquiv`: the Selmer group of
  a finite étale algebra, presented through a decomposition into fields.

## Main statements

* `IsDedekindDomain.fg_sUnit`: finite generation of the `S`-unit group, and `finrank_sUnit`:
  its rank is `rank Rˣ + |S|` when moreover the class group of `R` is finite.
* `IsDedekindDomain.ker_toSClassGroup`: exactness of the fundamental sequence in the middle.
* `IsDedekindDomain.range_toSClassGroup`: exactness on the right; the image is the `n`-torsion
  of the class group.
* `IsDedekindDomain.finite_selmerGroup`: **the main result**, `K(S,n)` is finite.
* `IsDedekindDomain.finite_selmerGroupOfEquiv`: the Selmer group of a finite étale algebra is
  finite.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal

open scoped nonZeroDivisors

/-
### Quotients of finitely generated commutative groups
-/

/-- A commutative group is finitely generated iff it is finitely generated as a `ℤ`-module. -/
theorem Module.finite_int_additive (G : Type*) [CommGroup G] [Group.FG G] :
    Module.Finite ℤ (Additive G) :=
  Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr ‹_›)

/-- A commutative group that is finitely generated as a `ℤ`-module is finitely generated as a
group; converse direction of `Module.finite_int_additive`. -/
theorem Group.fg_of_module_finite_int {G : Type*} [CommGroup G]
    (h : Module.Finite ℤ (Additive G)) : Group.FG G :=
  AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp h)

/-- A subgroup of a finitely generated commutative group is finitely generated, as `ℤ` is a
Noetherian ring. (The proof passes through `Additive G`, so `to_additive` cannot translate it;
an additive version would have to be stated by hand.) -/
theorem Subgroup.fg_of_commGroup_fg {G : Type*} [CommGroup G] [Group.FG G] (H : Subgroup G) :
    Group.FG H :=
  have : Module.Finite ℤ (Additive G) := Module.finite_int_additive G
  Group.fg_of_module_finite_int <| Module.Finite.iff_fg.mpr <|
    IsNoetherian.noetherian (R := ℤ) (AddSubgroup.toIntSubmodule H.toAddSubgroup)

/-- An extension of finitely generated groups is finitely generated: if the kernel and the range
of `φ : G →* H` are finitely generated, then so is `G`. Generators: preimages of generators of
the range together with generators of the kernel. -/
theorem Group.fg_of_fg_ker_of_fg_range {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hker : Group.FG φ.ker) (hrange : Group.FG φ.range) : Group.FG G := by
  obtain ⟨T, hT, hTfin⟩ := Group.fg_iff.mp hrange
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hker
  set σ : φ.range → G := Function.surjInv φ.rangeRestrict_surjective with hσ
  set U : Set G := σ '' T ∪ (φ.ker.subtype '' S) with hU
  refine Group.fg_iff.mpr ⟨U, ?_, (hTfin.image σ).union (hSfin.image _)⟩
  -- the kernel is contained in the closure of `U`
  have hkerle : φ.ker ≤ Subgroup.closure U := by
    calc φ.ker = (⊤ : Subgroup φ.ker).map φ.ker.subtype := by
          rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
      _ = (Subgroup.closure S).map φ.ker.subtype := by rw [hS]
      _ = Subgroup.closure (φ.ker.subtype '' S) := MonoidHom.map_closure ..
      _ ≤ Subgroup.closure U := Subgroup.closure_mono Set.subset_union_right
  -- the closure of `U` surjects onto the range
  have hmap : (Subgroup.closure U).map φ.rangeRestrict = ⊤ := by
    rw [eq_top_iff, ← hT]
    refine (Subgroup.closure_mono ?_).trans_eq (MonoidHom.map_closure ..).symm
    intro t ht
    exact ⟨σ t, Set.mem_union_left _ ⟨t, ht, rfl⟩, Function.surjInv_eq _ t⟩
  -- conclude via `comap_map_eq`
  have h := Subgroup.comap_map_eq φ.rangeRestrict (Subgroup.closure U)
  rw [hmap, Subgroup.comap_top, MonoidHom.ker_rangeRestrict,
    sup_eq_left.mpr hkerle] at h
  exact h.symm

/-- A finitely generated commutative group of finite exponent is finite. -/
theorem CommGroup.finite_of_fg_of_pow_eq_one {G : Type*} [CommGroup G] [Group.FG G] (n : ℕ)
    [NeZero n] (hn : ∀ x : G, x ^ n = 1) : Finite G := by
  let _ : Module (ZMod n) (Additive G) := AddCommGroup.zmodModule (n := n) hn
  have h₁ : Module.Finite ℤ (Additive G) :=
    Module.Finite.iff_addGroup_fg.mpr (by rwa [AddGroup.fg_iff_mul_fg])
  have h₂ : Module.Finite (ZMod n) (Additive G) :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod n) (Additive G)
  have := Module.finite_of_finite (ZMod n) (M := Additive G)
  exact Finite.of_equiv _ (Additive.toMul (α := G))

/-- The group of `n`-th power classes of a finitely generated commutative group is finite. -/
theorem CommGroup.finite_modPow {G : Type*} [CommGroup G] [Group.FG G] (n : ℕ) [NeZero n] :
    Finite (G ⧸ (powMonoidHom n : G →* G).range) := by
  have : Group.FG (G ⧸ (powMonoidHom n : G →* G).range) :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
  refine finite_of_fg_of_pow_eq_one n fun x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H g => exact (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-
### `S`-units

`Set.unit S K` is the subgroup of `x : Kˣ` with `v x = 1` for all `v ∉ S`. Sending `x` to its
tuple of valuations at the primes *in* `S` gives a homomorphism to `ℤ^S` whose kernel is the
group of `∅`-units, i.e. `Rˣ`. When `S` is finite this exhibits `Set.unit S K` as an extension
of a subgroup of a free abelian group of finite rank by `Rˣ`.
-/

variable (S : Set (HeightOneSpectrum R))

/-- The tuple of `v`-adic valuations of an `S`-unit at the primes `v ∈ S`. -/
noncomputable def sUnitValuation : S.unit K →* (S → Multiplicative ℤ) where
  toFun x v := (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ)
  map_one' := funext fun _ ↦ map_one _
  map_mul' x y := by simp only [Subgroup.coe_mul, map_mul]; rfl

@[simp]
lemma sUnitValuation_apply (x : S.unit K) (v : S) :
    sUnitValuation K S x v = (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ) :=
  rfl

/-- The kernel of `sUnitValuation` consists of the `∅`-units, i.e. of the units of `R`. -/
theorem ker_sUnitValuation :
    (sUnitValuation K S).ker =
      ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, sUnitValuation_apply,
    Subgroup.mem_subgroupOf]
  refine ⟨fun hx v _ ↦ ?_, fun hx v ↦ ?_⟩
  · by_cases hv : v ∈ S
    · simpa using (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mp (hx ⟨v, hv⟩)
    · exact x.property v hv
  · exact (v.1.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by
      simpa using hx v.1 (Set.notMem_empty _))

variable (R) in
/-- The `∅`-units of `K` are the units of `R`. -/
noncomputable def unitsEquivEmptyUnit : Rˣ ≃* (∅ : Set (HeightOneSpectrum R)).unit K :=
  let e₁ : R ≃ₐ[R] (⊥ : Subalgebra R K) :=
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).symm
  let e₂ : (⊥ : Subalgebra R K) ≃ₐ[R] (∅ : Set (HeightOneSpectrum R)).integer K :=
    Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K).symm
  (Units.mapEquiv (e₁.trans e₂).toRingEquiv.toMulEquiv).trans (Set.unitEquivUnitsInteger _ K).symm

/-- **Dirichlet's `S`-unit theorem**, weak form: if `Rˣ` is finitely generated and `S` is finite,
then the group of `S`-units is finitely generated.

The map `sUnitValuation` has finitely generated image (a subgroup of the free abelian group
`ℤ^S` of finite rank) and kernel isomorphic to `Rˣ` (`ker_sUnitValuation`,
`unitsEquivEmptyUnit`), and an extension of a finitely generated group by a finitely generated
group is finitely generated. -/
theorem fg_sUnit [Group.FG Rˣ] (hS : S.Finite) : Group.FG (S.unit K) := by
  have : Finite S := hS.to_subtype
  refine Group.fg_of_fg_ker_of_fg_range (sUnitValuation K S) ?_ (Subgroup.fg_of_commGroup_fg _)
  rw [ker_sUnitValuation]
  have : Group.FG ((∅ : Set (HeightOneSpectrum R)).unit K) :=
    Group.fg_of_surjective (f := (unitsEquivEmptyUnit R K).toMonoidHom)
      (unitsEquivEmptyUnit R K).surjective
  have hle : (∅ : Set (HeightOneSpectrum R)).unit K ≤ S.unit K := Set.unit_mono S.empty_subset
  exact Group.fg_of_surjective
    (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hle).symm.surjective

/-
### The fundamental exact sequence
-/

variable (S : Set (HeightOneSpectrum R)) (n : ℕ)

/-- The class of an `S`-unit lies in the Selmer group `K(S,n)`. -/
noncomputable def sUnitToSelmer : S.unit K →* selmerGroup (K := K) (S := S) (n := n) where
  toFun x := ⟨QuotientGroup.mk (x : Kˣ), fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    have : v.valuationOfNeZero (x : Kˣ) = 1 :=
      (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by rw [x.property v hv, WithZero.coe_one])
    simp [this]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The left-hand map of the fundamental exact sequence: an `S`-unit modulo `n`-th powers of
`S`-units maps to the Selmer group `K(S,n)`. -/
noncomputable def sUnitModPowToSelmer :
    (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) →*
      selmerGroup (K := K) (S := S) (n := n) :=
  QuotientGroup.lift _ (sUnitToSelmer K S n) <| by
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext ?_
    exact (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩

@[simp]
lemma range_sUnitModPowToSelmer :
    (sUnitModPowToSelmer K S n).range = (sUnitToSelmer K S n).range := by
  ext
  exact ⟨by rintro ⟨y, rfl⟩; induction y using QuotientGroup.induction_on with
    | H y => exact ⟨y, rfl⟩, fun ⟨y, hy⟩ ↦ ⟨QuotientGroup.mk y, hy⟩⟩

/-- Transport of the integer-valued valuation along the spectrum correspondence between the
primes of `R` off `S` and the primes of `𝒪_S`. -/
lemma SInteger.valuationOfNeZero_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S})
    (u : Kˣ) : (SInteger.heightOneSpectrumEquiv K S v).valuationOfNeZero u
      = (v : HeightOneSpectrum R).valuationOfNeZero u := by
  rw [← WithZero.coe_inj,
    show ((_ : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = _ from
      HeightOneSpectrum.valuationOfNeZero_eq _ u, HeightOneSpectrum.valuationOfNeZero_eq,
    SInteger.valuation_heightOneSpectrumEquiv K S v (u : K)]

/-- The class of `u` lies in the Selmer group `K(S,n)` exactly when
the principal fractional ideal `(u)` of the `S`-integers is `n`-divisible. -/
lemma mem_selmerGroup_iff_unitsNDivisible (u : Kˣ) :
    (QuotientGroup.mk u : Units.modPow K n) ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      u ∈ unitsNDivisible (S.integer K) K n := by
  have lhs : (QuotientGroup.mk u : Units.modPow K n) ∈
        selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      ∀ v ∉ S, (n : ℤ) ∣ Multiplicative.toAdd
        ((v : HeightOneSpectrum R).valuationOfNeZero u) :=
    forall₂_congr fun v _ ↦ HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff v n u
  have rhs : u ∈ unitsNDivisible (S.integer K) K n ↔
      ∀ w : HeightOneSpectrum (S.integer K),
        (n : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
    refine forall_congr' fun w ↦ ?_
    rw [toAdd_valuationOfNeZero, Int.dvd_neg]
    show (n : ℤ) ∣ count K w ((toPrincipalIdeal (S.integer K) K u :
      (FractionalIdeal (S.integer K)⁰ K)ˣ) : FractionalIdeal (S.integer K)⁰ K) ↔ _
    rw [coe_toPrincipalIdeal]
  rw [lhs, rhs]
  constructor
  · intro h w
    rw [show w = SInteger.heightOneSpectrumEquiv K S
        ((SInteger.heightOneSpectrumEquiv K S).symm w) from
        ((SInteger.heightOneSpectrumEquiv K S).apply_symm_apply w).symm,
      SInteger.valuationOfNeZero_heightOneSpectrumEquiv]
    exact h _ ((SInteger.heightOneSpectrumEquiv K S).symm w).property
  · intro h v hv
    have := h (SInteger.heightOneSpectrumEquiv K S ⟨v, hv⟩)
    rwa [SInteger.valuationOfNeZero_heightOneSpectrumEquiv] at this

/-- The surjection from the `n`-divisible units onto the Selmer group. -/
noncomputable def selmerGroupFromUnits :
    unitsNDivisible (S.integer K) K n →* selmerGroup (R := R) (K := K) (S := S) (n := n) :=
  ((QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).comp
    (unitsNDivisible (S.integer K) K n).subtype).codRestrict _
      (fun u ↦ (mem_selmerGroup_iff_unitsNDivisible K S n (u : Kˣ)).mpr u.2)

lemma selmerGroupFromUnits_surjective :
    Function.Surjective (selmerGroupFromUnits K S n) := by
  intro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u =>
    exact ⟨⟨u, (mem_selmerGroup_iff_unitsNDivisible K S n u).mp hc⟩, rfl⟩

/-- The kernel of `selmerGroupFromUnits` is contained in that of the `n`-th-root class map:
an `n`-th power has principal `n`-th root. -/
lemma ker_selmerGroupFromUnits_le [NeZero n] :
    (selmerGroupFromUnits K S n).ker ≤ (nthRootClass (S.integer K) K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have : (QuotientGroup.mk (u : Kˣ) : Units.modPow K n) = 1 := congrArg Subtype.val hu
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp this
  exact (nthRootClass_eq_one_iff _ _ (NeZero.ne n) u).mpr ⟨1, w, by
    rw [map_one, one_mul]; exact hw⟩

/-- The right-hand map of the fundamental exact sequence: a Selmer class is sent to the ideal
class of the `n`-th root of the principal ideal `(u)` of any representative `u`, in the class
group of the ring of `S`-integers. Obtained by descending `FractionalIdeal.nthRootClass` along
`selmerGroupFromUnits`. -/
noncomputable def toSClassGroup [NeZero n] :
    selmerGroup (R := R) (K := K) (S := S) (n := n) →* ClassGroup (S.integer K) :=
  (QuotientGroup.lift _ (nthRootClass (S.integer K) K n)
      (ker_selmerGroupFromUnits_le K S n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm.toMonoidHom

lemma toSClassGroup_selmerGroupFromUnits [NeZero n] (u : unitsNDivisible (S.integer K) K n) :
    toSClassGroup K S n (selmerGroupFromUnits K S n u) =
      nthRootClass (S.integer K) K n u := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm (selmerGroupFromUnits K S n u) =
        QuotientGroup.mk u := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [toSClassGroup, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, QuotientGroup.lift_mk']

lemma coe_unitEquivUnitsInteger_symm (a : (S.integer K)ˣ) :
    ((S.unitEquivUnitsInteger K).symm a : Kˣ) =
      Units.map (algebraMap (S.integer K) K : S.integer K →* K) a := by
  apply Units.ext
  rw [Set.unitEquivUnitsInteger_symm_apply_coe]
  rfl

/-- Exactness of the fundamental exact sequence in the middle: a Selmer class has trivial
`n`-th-root ideal class exactly when it is represented by an `S`-unit. -/
theorem ker_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).ker = (sUnitToSelmer K S n).range := by
  ext x
  obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
  rw [MonoidHom.mem_ker, toSClassGroup_selmerGroupFromUnits,
    nthRootClass_eq_one_iff _ _ (NeZero.ne n)]
  constructor
  · intro ⟨a, w, hw⟩
    refine ⟨(S.unitEquivUnitsInteger K).symm a, Subtype.ext ?_⟩
    show (QuotientGroup.mk _ : Units.modPow K n) = QuotientGroup.mk (u : Kˣ)
    have hwn : (QuotientGroup.mk (w ^ n) : Units.modPow K n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
    rw [coe_unitEquivUnitsInteger_symm, ← hw, QuotientGroup.mk_mul, hwn]
    exact (mul_one _).symm
  · intro ⟨s, hs⟩
    have hcoe : (QuotientGroup.mk (s : Kˣ) : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) :=
      congrArg Subtype.val hs
    obtain ⟨w, hw⟩ := QuotientGroup.eq.mp hcoe
    refine ⟨S.unitEquivUnitsInteger K s, w, ?_⟩
    have hmap : Units.map (algebraMap (S.integer K) K : S.integer K →* K)
        (S.unitEquivUnitsInteger K s) = (s : Kˣ) := by
      rw [← coe_unitEquivUnitsInteger_symm, MulEquiv.symm_apply_apply]
    rw [powMonoidHom_apply] at hw
    rw [hmap, hw]
    group

/-
### Finiteness
-/

variable (R) in
/-- **The Selmer group `K(S,n)` is finite**, provided that the class group of `R` is finite, that
`Rˣ` is finitely generated, that `S` is finite and that `n ≠ 0`.

The image of `sUnitModPowToSelmer` is finite, since its source is the quotient of a finitely
generated commutative group (`fg_sUnit`) by its `n`-th powers (`CommGroup.finite_modPow`).
By `ker_toSClassGroup` that image is the kernel of `toSClassGroup`, whose target
`ClassGroup (S.integer K)` is finite by `SInteger.finite_classGroup`. -/
theorem finite_selmerGroup [Finite (ClassGroup R)] [Group.FG Rˣ] (hS : S.Finite) [NeZero n] :
    Finite (selmerGroup (K := K) (S := S) (n := n)) := by
  have := fg_sUnit K S hS
  have hker : Finite (toSClassGroup K S n).ker := by
    rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    have := CommGroup.finite_modPow (G := S.unit K) n
    exact Finite.Set.finite_range _
  have hquot : Finite (selmerGroup (K := K) (S := S) (n := n) ⧸ (toSClassGroup K S n).ker) :=
    .of_injective _ (QuotientGroup.kerLift_injective (toSClassGroup K S n))
  exact Finite.of_subgroup_quotient (toSClassGroup K S n).ker

/-
### Number fields

For the ring of integers of a number field both hypotheses are theorems of Mathlib, so the
finiteness of `K(S,n)` holds for every finite `S` and every `n ≠ 0`.
-/

section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ)

/-- **Dirichlet's unit theorem**, `Group.FG` version: the unit group of the ring of integers of
a number field is finitely generated. -/
instance instGroupFGUnitsRingOfIntegers : Group.FG (𝓞 F)ˣ :=
  Group.fg_iff_monoid_fg.mpr inferInstance

/-- The Selmer group `K(S,n)` of a number field is finite for `S` finite and `n ≠ 0`. -/
theorem finite_selmerGroup_of_numberField [NeZero n] (hS : S.Finite) :
    Finite (selmerGroup (K := F) (S := S) (n := n)) :=
  finite_selmerGroup (𝓞 F) F S n hS

end NumberField

end IsDedekindDomain

end
/- ===== end EllipticCurves/Mathlib/SelmerGroup.lean ===== -/

/- ===== glue (written for this file) ===== -/

/-- The base change of an elliptic curve is elliptic. Mathlib states this for `W.map f`;
`W.baseChange A` is `W.map (algebraMap R A)` by definition. -/
instance WeierstrassCurve.isElliptic_baseChange_of_isElliptic {R : Type*} {A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] (W : WeierstrassCurve R) [W.IsElliptic] :
    (W.baseChange A).IsElliptic :=
  inferInstanceAs (W.map (algebraMap R A)).IsElliptic

/- ===== begin statements/wp-birch-and-swinnerton-dyer-conjecture.lean (local BSD library) ===== -/
section

/-
# Birch and Swinnerton-Dyer conjecture

Source: https://en.wikipedia.org/wiki/Birch_and_Swinnerton-Dyer_conjecture
Credit: @carterleffen

We use the strong form for elliptic curves over number fields from the introduction.
The displayed formula in the article is its specialization to the rationals.
For a general number field we use the relative height and discriminant conventions of
Dokchitser and Dokchitser, Ann. of Math. 172 (2010), Conjecture 2.1.

The period, Tamagawa factors and height pairing are adapted from google-deepmind/formal-conjectures
at 9097e2f90e66, copyright 2026 The Formal Conjectures Authors and The Tau Ceti contributors,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

namespace OMA.S_wp_birch_and_swinnerton_dyer_conjecture

open WeierstrassCurve NumberField IsDedekindDomain
open scoped Classical

noncomputable section

variable {K : Type*} [Field K]

/-- A global 1-cocycle becomes a coboundary with coefficients in the geometric points
over the completion V. The compatibility equation expresses restriction of a local
Galois automorphism along the chosen embedding of algebraic closures. -/
def locallyTrivial (E : Affine K)
    (c : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)))
    (V : Type*) [Field V] [Algebra K V] : Prop :=
  ∀ j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V,
    ∃ P : Affine.Point (E⁄(AlgebraicClosure V)),
      ∀ (τ : Field.absoluteGaloisGroup V) (σ : Field.absoluteGaloisGroup K),
        (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Affine.Point.map (W' := E) j (c σ) =
            Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom P - P

/-- Continuous cocycles that split at every place. Continuity into the discrete
group of geometric points means that each fibre is open. -/
def locallyTrivialCocycles [NumberField K] (E : Affine K) :=
  {c : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)) //
    (∀ P, IsOpen {σ | c σ = P}) ∧
    (∀ σ τ, c (σ * τ) = c σ + Affine.Point.map (W' := E) σ.toAlgHom (c τ)) ∧
    (∀ v : InfinitePlace K, locallyTrivial E c v.Completion) ∧
    (∀ v : HeightOneSpectrum (𝓞 K), locallyTrivial E c (v.adicCompletion K))}

/-- The underlying set of the Tate–Shafarevich group. Two locally trivial cocycles
represent the same class precisely when their difference is a global coboundary. -/
def sha [NumberField K] (E : Affine K) :=
  Quot fun c d : locallyTrivialCocycles E ↦ ∃ P : Affine.Point (E⁄(AlgebraicClosure K)),
    ∀ σ, c.val σ - d.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P

end

end OMA.S_wp_birch_and_swinnerton_dyer_conjecture

end
/- ===== end statements/wp-birch-and-swinnerton-dyer-conjecture.lean ===== -/

/- ===== begin BSD/ShaTorsion.lean (local BSD library) ===== -/
section

/-
# Torsion of the locally trivial Galois cohomology classes

A continuous cocycle into the discrete geometric point group has finite image.
The twisted Galois action permutes that image. Summing its elements produces a
coboundary witness for the multiple of the cocycle by its image cardinality.
-/

namespace BSDResearch

noncomputable section

open scoped Classical
open WeierstrassCurve NumberField
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

/-- Multiplication of a cocycle, retaining its trivializations over every completion. -/
def multipleCocycle (n : ℕ) (c : locallyTrivialCocycles E) : locallyTrivialCocycles E := by
  refine ⟨fun σ ↦ n • c.val σ, ?_, ?_, ?_, ?_⟩
  · exact ((IsLocallyConstant.iff_isOpen_fiber.mpr c.property.1).comp (n • ·)).isOpen_fiber
  · intro σ τ
    simp [c.property.2.1, nsmul_add]
  · intro v j
    obtain ⟨P, hP⟩ := c.property.2.2.1 v j
    exact ⟨n • P, fun τ σ h ↦ by simp [hP τ σ h, nsmul_sub]⟩
  · intro v j
    obtain ⟨P, hP⟩ := c.property.2.2.2 v j
    exact ⟨n • P, fun τ σ h ↦ by simp [hP τ σ h, nsmul_sub]⟩

def zeroCocycle (E : Affine K) : locallyTrivialCocycles E := by
  refine ⟨fun _ ↦ 0, (IsLocallyConstant.const _).isOpen_fiber, by simp, ?_, ?_⟩
  all_goals exact fun _ _ ↦ ⟨0, by simp⟩

def shaZero (E : Affine K) : sha E := Quot.mk _ (zeroCocycle E)

/-- The operation on the submitted quotient induced by pointwise multiplication. -/
def shaMultiple (n : ℕ) : sha E → sha E := by
  refine Quot.map (multipleCocycle n) ?_
  rintro c d ⟨P, hP⟩
  refine ⟨n • P, fun σ ↦ ?_⟩
  change n • c.val σ - n • d.val σ = _
  rw [← nsmul_sub, hP, nsmul_sub, map_nsmul]

end

end BSDResearch

end
/- ===== end BSD/ShaTorsion.lean ===== -/

/- ===== begin BSD/ShaDescent.lean (local BSD library) ===== -/
section

/- # Prime-order descent on the actual locally trivial cocycle quotient -/

namespace BSDResearch
open WeierstrassCurve NumberField
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

/-- Equality in the public quotient has an actual global coboundary witness. -/
theorem sha_eq_iff (c d : locallyTrivialCocycles E) :
    (Quot.mk _ c : sha E) = Quot.mk _ d ↔
      ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ,
        c.val σ - d.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P := by
  let S : Setoid (locallyTrivialCocycles E) := {
    r c d := ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      c.val σ - d.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P
    iseqv := {
      refl c := ⟨0,by simp⟩
      symm := by
        rintro c d ⟨P,h⟩
        exact ⟨-P,fun σ ↦ by rw [map_neg]; linear_combination (norm := abel) -(h σ)⟩
      trans := by
        rintro c d e ⟨P,hP⟩ ⟨Q,hQ⟩
        exact ⟨P+Q,fun σ ↦ by rw [map_add]; linear_combination (norm := abel) hP σ+hQ σ⟩ } }
  exact ⟨@Quotient.exact _ S c d,fun h ↦ Quot.sound h⟩

end BSDResearch

end
/- ===== end BSD/ShaDescent.lean ===== -/

/- ===== begin BSD/ShaKummer.lean (local BSD library) ===== -/
section

/- # Two-torsion representatives for locally trivial Galois cohomology -/

namespace BSDResearch
noncomputable section
open WeierstrassCurve NumberField
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

omit [NumberField K] in
private theorem coordinate_locallyConstant (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) := continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

omit [NumberField K] in
theorem geometricOrbit_locallyConstant (P : Affine.Point (E⁄(AlgebraicClosure K))) :
    IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦ Affine.Point.map (W' := E) σ.toAlgHom P) := by
  cases P with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(coordinate_locallyConstant x).eventually_eq σ,(coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

private theorem shift_local (c : locallyTrivialCocycles E) (Q : Affine.Point (E⁄(AlgebraicClosure K)))
    (V : Type*) [Field V] [Algebra K V] (hc : locallyTrivial E c.val V) :
    locallyTrivial E (fun σ ↦ c.val σ - (Affine.Point.map (W' := E) σ.toAlgHom Q - Q)) V := by
  intro j
  obtain ⟨P,hP⟩ := hc j
  refine ⟨P - Affine.Point.map (W' := E) j Q,fun τ σ h ↦ ?_⟩
  have he : j.comp σ.toAlgHom = (τ.restrictScalars K).toAlgHom.comp j := AlgHom.ext fun x ↦ (h x).symm
  simp only [map_sub,hP τ σ h,Affine.Point.map_map,he]
  abel

/-- Subtract a global coboundary, transporting the witnesses at every place. -/
def shiftCocycle (c : locallyTrivialCocycles E) (Q : Affine.Point (E⁄(AlgebraicClosure K))) :
    locallyTrivialCocycles E := by
  refine ⟨fun σ ↦ c.val σ - (Affine.Point.map (W' := E) σ.toAlgHom Q - Q), ?_, ?_, ?_, ?_⟩
  · exact ((IsLocallyConstant.iff_isOpen_fiber.mpr c.property.1).comp₂
      (geometricOrbit_locallyConstant Q) (fun a b ↦ a - (b-Q))).isOpen_fiber
  · intro σ τ
    simp only [c.property.2.1,map_sub,Affine.Point.map_map]
    change _ - (Affine.Point.map (W' := E) (σ.toAlgHom.comp τ.toAlgHom) Q - Q) = _
    abel
  · exact fun v ↦ shift_local c Q _ (c.property.2.2.1 v)
  · exact fun v ↦ shift_local c Q _ (c.property.2.2.2 v)

end
end BSDResearch

end
/- ===== end BSD/ShaKummer.lean ===== -/

/- ===== begin BSD/LocalKummerRestriction.lean (local BSD library) ===== -/
section

/- # A vanishing local Kummer condition at divisible places -/
namespace BSDResearch
open WeierstrassCurve OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {E : Affine K} [E.IsElliptic] {V : Type*} [Field V] [Algebra K V]
private abbrev C (K : Type*) [Field K] := AlgebraicClosure K
private abbrev pts (E : Affine K) (F : Type*) [Field F] [Algebra K F] := Affine.Point (E⁄F)
private abbrev gmap {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra K B] (j : A →ₐ[K] B) :=
  Affine.Point.map (W' := E) j

omit [E.IsElliptic] in
private theorem local_fixed_descends (P : pts E (C V))
    (hf : ∀ τ : Gal(C V/V), gmap (τ.restrictScalars K).toAlgHom P=P) :
    ∃ Q : pts E V, gmap (IsScalarTower.toAlgHom K V (C V)) Q=P := by
  have : CharZero V := charZero_of_injective_algebraMap (algebraMap K V).injective
  have : IsGalois V (C V) := IsGalois.mk
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y H =>
    have h (τ : Gal(C V/V)) : τ x=x ∧ τ y=y := Affine.Point.some.inj (hf τ)
    obtain ⟨u,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun τ ↦ (h τ).1
    obtain ⟨v,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun τ ↦ (h τ).2
    let j := IsScalarTower.toAlgHom K V (C V)
    exact ⟨.some u v ((E.baseChange_nonsingular j.injective u v).mp H),rfl⟩

omit [E.IsElliptic] in
/-- A local coboundary witness for a torsion-valued representative is a division
point of a rational point over the completion. -/
theorem local_kummer_point {n : ℕ} (d : locallyTrivialCocycles E)
    (hd : ∀ σ, n • d.val σ=0) (hl : locallyTrivial E d.val V) (j : C K →ₐ[K] C V) :
    ∃ (P : pts E (C V)) (R : pts E V), gmap (IsScalarTower.toAlgHom K V (C V)) R=n • P ∧
      ∀ (τ : Gal(C V/V)) (σ : Gal(C K/K)), (∀ x, τ (j x)=j (σ x)) →
        gmap j (d.val σ)=gmap (τ.restrictScalars K).toAlgHom P-P := by
  have : CharZero V := charZero_of_injective_algebraMap (algebraMap K V).injective
  obtain ⟨P,hP⟩ := hl j
  have compat (τ : Gal(C V/V)) : ∃ σ : Gal(C K/K), ∀ x, τ (j x)=j (σ x) := by
    let : Algebra (C K) (C V) := j.toRingHom.toAlgebra
    let : IsScalarTower K (C K) (C V) := IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
    exact ⟨(τ.restrictScalars K).restrictNormal (C K),fun x ↦ ((τ.restrictScalars K).restrictNormal_commutes (C K) x).symm⟩
  have hf (τ : Gal(C V/V)) : gmap (τ.restrictScalars K).toAlgHom (n • P)=n • P := by
    obtain ⟨σ,hσ⟩ := compat τ
    have hz : n • gmap j (d.val σ) = 0 :=
      (map_nsmul (gmap j) n (d.val σ)).symm.trans
        ((congrArg (gmap j) (hd σ)).trans (map_zero (gmap j)))
    have hh : n • gmap j (d.val σ) = n • (gmap (τ.restrictScalars K).toAlgHom P - P) :=
      congrArg (n • ·) (hP τ σ hσ)
    rw [hz, nsmul_sub, ← map_nsmul] at hh
    exact sub_eq_zero.mp hh.symm
  obtain ⟨R,hR⟩ := local_fixed_descends (n • P) hf
  exact ⟨P,R,hR,hP⟩

end
end BSDResearch

end
/- ===== end BSD/LocalKummerRestriction.lean ===== -/

/- ===== begin BSD/UnramifiedKummer.lean (local BSD library) ===== -/
section

/- # Unramifiedness of locally soluble torsion cocycles at good places -/
namespace BSDResearch
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section

/-- Extension of a valuation subring to an arbitrary extension field. -/
theorem exists_valuation_extension {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (R : ValuationSubring K) : ∃ A : ValuationSubring L, A.comap f=R := by
  let g := f.comp R.subtype
  obtain ⟨A,hA,hg⟩ := IsLocalRing.exists_factor_valuationRing g
  let e := g.codRestrict A.toSubring hA
  refine ⟨A,SetLike.ext fun x ↦ ?_⟩
  change f x ∈ A ↔ x ∈ R
  refine ⟨fun hx ↦ ?_,fun hx ↦ hA ⟨x,hx⟩⟩
  by_contra hn
  have h₀ : x≠0 := fun h ↦ hn (h ▸ R.zero_mem)
  let z : R := ⟨x⁻¹,(R.mem_or_inv_mem x).resolve_left hn⟩
  have hu : IsUnit (e z) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨f x,hx⟩,Subtype.ext ?_⟩
    change f x⁻¹*f x=1
    rw [← map_mul,inv_mul_cancel₀ h₀,map_one]
  have hz := IsUnit.of_map e z hu
  obtain ⟨u,hu'⟩ := hz
  have he : ((↑u⁻¹ : R) : K)=x := by
    apply mul_left_cancel₀ (inv_ne_zero h₀)
    have hh := congrArg (fun t : R ↦ (t:K)) u.mul_inv
    change ((↑u : R):K)*((↑u⁻¹:R):K)=1 at hh
    rw [hu'] at hh
    exact hh.trans (inv_mul_cancel₀ h₀).symm
  exact hn (he ▸ (↑u⁻¹ : R).property)

variable {K : Type*} [Field K] [NumberField K] {E : Affine K} [E.IsElliptic]
variable (v : HeightOneSpectrum (𝓞 K))
private abbrev V := v.adicCompletion K
private abbrev R := v.adicCompletionIntegers K

theorem exists_adic_valuation_extension : ∃ A : ValuationSubring (C (V v)),
    (A.comap (algebraMap (V v) (C (V v)))).toSubring = (algebraMap (R v) (V v)).range := by
  obtain ⟨A,hA⟩ := exists_valuation_extension (algebraMap (V v) (C (V v))) Valued.v.valuationSubring
  refine ⟨A,?_⟩
  rw [hA]
  ext x
  exact ⟨fun hx ↦ ⟨⟨x,hx⟩,rfl⟩,fun ⟨y,hy⟩ ↦ hy ▸ y.property⟩

end
end BSDResearch

end
/- ===== end BSD/UnramifiedKummer.lean ===== -/

/- ===== begin BSD/TwoDescentLocal.lean (local BSD library) ===== -/
section

/-
# Algebraic input for the finiteness of `Sha[2]`

Curve-level, field-level and valuation-level statements used by `BSD.ShaTwoDescentFinite`.
Nothing here mentions cocycles.

* `exists_half`: the explicit halving formula on a Weierstrass curve whose two-division
  polynomial splits, valid in every characteristic different from two and for arbitrary
  `a₁`, `a₃`.
* `two_torsion_cases`: the points killed by two.
* `sq_mem_triple`: an element of a triquadratic extension with square in the base is a base
  multiple of a product of the adjoined square roots.
* `val_radicand`: the valuations of `x - eᵢ` at a point are squares of valuations of elements
  of the field of definition, when the `eᵢ` are integral with unit differences.
* `two_dvd_valuation_of_sq`: comparison of an arbitrary valuation centred at a height one
  prime of a Dedekind domain with the normalized valuation of that prime.
-/

namespace BSDResearch.TwoDescent

open WeierstrassCurve IsDedekindDomain
open scoped Classical WithZero

noncomputable section

/- ### Halving -/

section Halving

variable {Ω : Type*} [Field Ω]

/-- The two-division polynomial `4X³ + b₂X² + 2b₄X + b₆` equals `4(X-e₁)(X-e₂)(X-e₃)`. -/
structure TwoDivRoots (W : Affine Ω) (e₁ e₂ e₃ : Ω) : Prop where
  b₂ : W.b₂ = -4 * (e₁ + e₂ + e₃)
  b₄ : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃)
  b₆ : W.b₆ = -4 * (e₁ * e₂ * e₃)

variable {W : Affine Ω} {e₁ e₂ e₃ : Ω}

theorem four_ne_zero_of_two (h2 : (2 : Ω) ≠ 0) : (4 : Ω) ≠ 0 := by
  have : (4 : Ω) = 2 * 2 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h2

theorem TwoDivRoots.equation_iff (he : TwoDivRoots W e₁ e₂ e₃) (h2 : (2 : Ω) ≠ 0) (x y : Ω) :
    W.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * ((x - e₁) * (x - e₂) * (x - e₃)) := by
  have hb2 := he.b₂
  have hb4 := he.b₄
  have hb6 := he.b₆
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hb2 hb4 hb6
  rw [Affine.equation_iff]
  constructor
  · intro h
    linear_combination 4 * h + x ^ 2 * hb2 + 2 * x * hb4 + hb6
  · intro h
    apply mul_left_cancel₀ (four_ne_zero_of_two h2)
    linear_combination h - x ^ 2 * hb2 - 2 * x * hb4 - hb6

theorem TwoDivRoots.Δ_eq (he : TwoDivRoots W e₁ e₂ e₃) :
    W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  have h8 := W.b_relation
  rw [WeierstrassCurve.Δ, he.b₂, he.b₄, he.b₆] at *
  linear_combination (-4 * (e₁ + e₂ + e₃) ^ 2) * h8

/-- The `x`-coordinate of the half determined by the three square roots. -/
def halfX (x s₁ s₂ s₃ : Ω) : Ω := x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃

/-- The `y`-coordinate of the half determined by the three square roots. -/
def halfY (W : Affine Ω) (x s₁ s₂ s₃ : Ω) : Ω :=
  (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * halfX x s₁ s₂ s₃ + W.a₃) / 2

/-- **Explicit halving.** If `x - eᵢ = sᵢ²` and the signs are normalized by
`2y + a₁x + a₃ = 2s₁s₂s₃`, then `(halfX, halfY)` is a point whose double is `(x, y)`. -/
theorem exists_half [W.IsElliptic] (he : TwoDivRoots W e₁ e₂ e₃) (h2 : (2 : Ω) ≠ 0)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) {x y : Ω} (h : W.Nonsingular x y)
    {s₁ s₂ s₃ : Ω} (hs₁ : s₁ ^ 2 = x - e₁) (hs₂ : s₂ ^ 2 = x - e₂) (hs₃ : s₃ ^ 2 = x - e₃)
    (hy : 2 * y + W.a₁ * x + W.a₃ = 2 * (s₁ * s₂ * s₃)) :
    ∃ hQ : W.Nonsingular (halfX x s₁ s₂ s₃) (halfY W x s₁ s₂ s₃),
      2 • Affine.Point.some _ _ hQ = Affine.Point.some x y h := by
  obtain rfl : e₁ = x - s₁ ^ 2 := by rw [hs₁]; ring
  obtain rfl : e₂ = x - s₂ ^ 2 := by rw [hs₂]; ring
  obtain rfl : e₃ = x - s₃ ^ 2 := by rw [hs₃]; ring
  have h4 := four_ne_zero_of_two h2
  obtain ⟨α, hα⟩ : ∃ α, W.a₁ = 2 * α := ⟨W.a₁ / 2, by field_simp⟩
  obtain ⟨β, hβ⟩ : ∃ β, W.a₃ = 2 * β := ⟨W.a₃ / 2, by field_simp⟩
  have hb2 := he.b₂
  have hb4 := he.b₄
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hb2 hb4
  rw [hα] at hb2
  rw [hα, hβ] at hb4
  have ha2 : W.a₂ = -(x - s₁ ^ 2 + (x - s₂ ^ 2) + (x - s₃ ^ 2)) - α ^ 2 :=
    mul_left_cancel₀ h4 (by linear_combination hb2)
  have ha4 : W.a₄ = (x - s₁ ^ 2) * (x - s₂ ^ 2) + (x - s₁ ^ 2) * (x - s₃ ^ 2) +
      (x - s₂ ^ 2) * (x - s₃ ^ 2) - 2 * α * β :=
    mul_left_cancel₀ h2 (by linear_combination hb4)
  have hyv : y = s₁ * s₂ * s₃ - α * x - β := by
    rw [hα, hβ] at hy
    exact mul_left_cancel₀ h2 (by linear_combination hy)
  set xQ := halfX x s₁ s₂ s₃ with hxQ
  have hYQ : halfY W x s₁ s₂ s₃ = (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - α * xQ - β := by
    rw [halfY, hα, hβ, ← hxQ]
    field_simp
    ring
  set yQ := halfY W x s₁ s₂ s₃ with hyQ
  have hsum : ∀ {a b : Ω}, a ^ 2 ≠ b ^ 2 → a + b ≠ 0 := by
    intro a b hab h0
    apply hab
    rw [eq_neg_of_add_eq_zero_left h0]
    ring
  have hP : (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (hsum fun hh ↦ h12 ?_) (hsum fun hh ↦ h13 ?_))
      (hsum fun hh ↦ h23 ?_) <;> rw [hh]
  have hEq : W.Equation xQ yQ := by
    rw [he.equation_iff h2, hYQ, hα, hβ, hxQ, halfX]
    ring
  have hQ : W.Nonsingular xQ yQ :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp hEq
  have hD : yQ - W.negY xQ yQ = 2 * ((s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃)) := by
    rw [Affine.negY, hYQ, hα, hβ]
    ring
  have hne : yQ ≠ W.negY xQ yQ := fun hh ↦ by
    have h0 : yQ - W.negY xQ yQ = 0 := sub_eq_zero.mpr hh
    rw [hD] at h0
    exact mul_ne_zero h2 hP h0
  have hL : W.slope xQ xQ yQ yQ = s₁ + s₂ + s₃ - α := by
    rw [Affine.slope_of_Y_ne rfl hne, div_eq_iff (sub_ne_zero.mpr hne), hD, ha2, ha4, hYQ, hα,
      hxQ, halfX]
    ring
  refine ⟨hQ, ?_⟩
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne]
  simp only [Affine.Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, hL]
  constructor
  · rw [ha2, hα, hxQ, halfX]
    ring
  · rw [ha2, hYQ, hyv, hα, hβ, hxQ, halfX]
    ring

/-- The points killed by two are the origin and the three points over the `eᵢ`. -/
theorem two_torsion_cases (he : TwoDivRoots W e₁ e₂ e₃) (h2 : (2 : Ω) ≠ 0) (P : W.Point)
    (hP : 2 • P = 0) :
    P = 0 ∨ ∃ x y h, P = Affine.Point.some x y h ∧ (x = e₁ ∨ x = e₂ ∨ x = e₃) ∧
      2 * y + W.a₁ * x + W.a₃ = 0 := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    have hneg : Affine.Point.some x y h = -Affine.Point.some x y h := by
      rw [two_nsmul] at hP
      exact eq_neg_of_add_eq_zero_left hP
    rw [Affine.Point.neg_some] at hneg
    have hy : y = W.negY x y := (Affine.Point.some.inj hneg).2
    have hz : 2 * y + W.a₁ * x + W.a₃ = 0 := by
      rw [Affine.negY] at hy
      linear_combination hy
    have heq := (he.equation_iff h2 x y).mp ((Affine.nonsingular_iff x y).mp h).1
    rw [hz] at heq
    have h0 : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by
      have heq' : 4 * ((x - e₁) * (x - e₂) * (x - e₃)) = 0 := by
        rw [← heq]
        ring
      exact (mul_eq_zero.mp heq').resolve_left (four_ne_zero_of_two h2)
    refine ⟨x, y, h, rfl, ?_, hz⟩
    rcases mul_eq_zero.mp h0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact Or.inl (sub_eq_zero.mp h0)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h0))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h0))

/-- Over each root there is a point of order two. -/
theorem exists_two_torsion [W.IsElliptic] (he : TwoDivRoots W e₁ e₂ e₃) (h2 : (2 : Ω) ≠ 0)
    {e : Ω} (hroot : e = e₁ ∨ e = e₂ ∨ e = e₃) :
    ∃ (y : Ω) (h : W.Nonsingular e y), 2 * y + W.a₁ * e + W.a₃ = 0 ∧
      2 • Affine.Point.some e y h = 0 := by
  have hz : 2 * (-(W.a₁ * e + W.a₃) / 2) + W.a₁ * e + W.a₃ = 0 := by
    field_simp
    ring
  have hEq : W.Equation e (-(W.a₁ * e + W.a₃) / 2) := by
    rw [he.equation_iff h2, hz]
    rcases hroot with rfl | rfl | rfl <;> ring
  refine ⟨_, (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp hEq, hz, ?_⟩
  rw [two_nsmul]
  apply Affine.Point.add_of_Y_eq rfl
  rw [Affine.negY]
  linear_combination hz

end Halving

/- ### Square roots in multiquadratic extensions -/

section Kummer

variable {F₀ Ω : Type*} [Field F₀] [Field Ω] [Algebra F₀ Ω]

theorem mem_adjoin_sqrt (k : IntermediateField F₀ Ω) {t : Ω} (ht : t ^ 2 ∈ k) {z : Ω}
    (hz : z ∈ IntermediateField.adjoin F₀ ((k : Set Ω) ∪ {t})) :
    ∃ p ∈ k, ∃ q ∈ k, z = p + q * t := by
  by_cases htk : t ∈ k
  · refine ⟨z, ?_, 0, k.zero_mem, by simp⟩
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hz
    rintro x (hx | hx)
    · exact hx
    · rw [Set.mem_singleton_iff.mp hx]
      exact htk
  · induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨x, hx, 0, k.zero_mem, by simp⟩
      · exact ⟨0, k.zero_mem, 1, k.one_mem, by rw [Set.mem_singleton_iff.mp hx]; simp⟩
    | algebraMap x => exact ⟨_, k.algebraMap_mem x, 0, k.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp, q, hq, rfl⟩ := hx
      obtain ⟨p', hp', q', hq', rfl⟩ := hy
      exact ⟨p + p', k.add_mem hp hp', q + q', k.add_mem hq hq', by ring⟩
    | inv x _ hx =>
      obtain ⟨p, hp, q, hq, rfl⟩ := hx
      by_cases hq0 : q = 0
      · subst hq0
        exact ⟨p⁻¹, k.inv_mem hp, 0, k.zero_mem, by simp⟩
      · have hN : p ^ 2 - q ^ 2 * t ^ 2 ≠ 0 := by
          intro h0
          apply htk
          have hprod : (t - p / q) * (t + p / q) = 0 := by
            field_simp
            linear_combination -h0
          rcases mul_eq_zero.mp hprod with hh | hh
          · rw [sub_eq_zero.mp hh]
            exact k.div_mem hp hq
          · rw [eq_neg_of_add_eq_zero_left hh]
            exact k.neg_mem (k.div_mem hp hq)
        have hN' : p ^ 2 - q ^ 2 * t ^ 2 ∈ k :=
          k.sub_mem (pow_mem hp 2) (k.mul_mem (pow_mem hq 2) ht)
        have hne : p + q * t ≠ 0 := by
          intro hh
          apply hN
          linear_combination (p - q * t) * hh
        refine ⟨p / (p ^ 2 - q ^ 2 * t ^ 2), k.div_mem hp hN', -q / (p ^ 2 - q ^ 2 * t ^ 2),
          k.div_mem (k.neg_mem hq) hN', ?_⟩
        field_simp
        ring
    | mul x y _ _ hx hy =>
      obtain ⟨p, hp, q, hq, rfl⟩ := hx
      obtain ⟨p', hp', q', hq', rfl⟩ := hy
      exact ⟨p * p' + q * q' * t ^ 2, k.add_mem (k.mul_mem hp hp') (k.mul_mem (k.mul_mem hq hq') ht),
        p * q' + q * p', k.add_mem (k.mul_mem hp hq') (k.mul_mem hq hp'), by ring⟩

theorem sq_mem_cases (h2 : (2 : Ω) ≠ 0) (k : IntermediateField F₀ Ω) {t : Ω} (ht : t ^ 2 ∈ k)
    {z : Ω} (hz : z ∈ IntermediateField.adjoin F₀ ((k : Set Ω) ∪ {t})) (hz2 : z ^ 2 ∈ k) :
    z ∈ k ∨ (t ≠ 0 ∧ ∃ c ∈ k, z = c * t) := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_adjoin_sqrt k ht hz
  by_cases hq0 : q = 0
  · left
    rw [hq0, zero_mul, add_zero]
    exact hp
  by_cases hp0 : p = 0
  · by_cases ht0 : t = 0
    · left
      rw [hp0, ht0, mul_zero, add_zero]
      exact k.zero_mem
    · exact Or.inr ⟨ht0, q, hq, by rw [hp0, zero_add]⟩
  left
  have hmem : (p + q * t) ^ 2 - p ^ 2 - q ^ 2 * t ^ 2 ∈ k :=
    k.sub_mem (k.sub_mem hz2 (pow_mem hp 2)) (k.mul_mem (pow_mem hq 2) ht)
  have ht' : t = ((p + q * t) ^ 2 - p ^ 2 - q ^ 2 * t ^ 2) / (2 * p * q) := by
    field_simp
    ring
  have htk : t ∈ k := by
    rw [ht']
    refine k.div_mem hmem (k.mul_mem (k.mul_mem ?_ hp) hq)
    have : (2 : Ω) = algebraMap F₀ Ω 2 := by rw [map_ofNat]
    rw [this]
    exact k.algebraMap_mem 2
  exact k.add_mem hp (k.mul_mem hq htk)

/-- An element of `k(s₁,s₂,s₃)` whose square lies in `k` is an element of `k` times a
monomial in the `sᵢ`. -/
theorem sq_mem_triple (h2 : (2 : Ω) ≠ 0) (k : IntermediateField F₀ Ω) {s₁ s₂ s₃ : Ω}
    (h₁ : s₁ ^ 2 ∈ k) (h₂ : s₂ ^ 2 ∈ k) (h₃ : s₃ ^ 2 ∈ k) {z : Ω}
    (hz : z ∈ IntermediateField.adjoin F₀ ((k : Set Ω) ∪ {s₁, s₂, s₃})) (hz2 : z ^ 2 ∈ k) :
    ∃ c ∈ k, ∃ i₁ i₂ i₃ : ℕ, z = c * s₁ ^ i₁ * s₂ ^ i₂ * s₃ ^ i₃ := by
  let k₁ := IntermediateField.adjoin F₀ ((k : Set Ω) ∪ {s₁})
  let k₂ := IntermediateField.adjoin F₀ ((k₁ : Set Ω) ∪ {s₂})
  have hk₁ : k ≤ k₁ := fun x hx ↦ IntermediateField.subset_adjoin F₀ _ (Or.inl hx)
  have hk₂ : k₁ ≤ k₂ := fun x hx ↦ IntermediateField.subset_adjoin F₀ _ (Or.inl hx)
  have hz₃ : z ∈ IntermediateField.adjoin F₀ ((k₂ : Set Ω) ∪ {s₃}) := by
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hz
    rintro x (hx | hx)
    · exact IntermediateField.subset_adjoin F₀ _ (Or.inl (hk₂ (hk₁ hx)))
    · rcases hx with rfl | rfl | hx
      · exact IntermediateField.subset_adjoin F₀ _ (Or.inl (hk₂
          (IntermediateField.subset_adjoin F₀ _ (Or.inr rfl))))
      · exact IntermediateField.subset_adjoin F₀ _ (Or.inl
          (IntermediateField.subset_adjoin F₀ _ (Or.inr rfl)))
      · exact IntermediateField.subset_adjoin F₀ _ (Or.inr hx)
  have A₁ : ∀ y ∈ k₁, y ^ 2 ∈ k → ∃ c ∈ k, ∃ i₁ : ℕ, y = c * s₁ ^ i₁ := by
    intro y hy hy2
    rcases sq_mem_cases h2 k h₁ hy hy2 with hh | ⟨-, c, hc, rfl⟩
    · exact ⟨y, hh, 0, by simp⟩
    · exact ⟨c, hc, 1, by simp⟩
  have quot : ∀ {c t : Ω}, t ≠ 0 → (c * t) ^ 2 ∈ k → t ^ 2 ∈ k → c ^ 2 ∈ k := by
    intro c t ht hct ht2
    have : c ^ 2 = (c * t) ^ 2 / t ^ 2 := by
      field_simp
    rw [this]
    exact k.div_mem hct ht2
  have A₂ : ∀ y ∈ k₂, y ^ 2 ∈ k → ∃ c ∈ k, ∃ i₁ i₂ : ℕ, y = c * s₁ ^ i₁ * s₂ ^ i₂ := by
    intro y hy hy2
    rcases sq_mem_cases h2 k₁ (hk₁ h₂) hy (hk₁ hy2) with hh | ⟨ht, c, hc, rfl⟩
    · obtain ⟨c, hc, i₁, rfl⟩ := A₁ y hh hy2
      exact ⟨c, hc, i₁, 0, by simp⟩
    · obtain ⟨c', hc', i₁, rfl⟩ := A₁ c hc (quot ht hy2 h₂)
      exact ⟨c', hc', i₁, 1, by simp⟩
  rcases sq_mem_cases h2 k₂ (hk₂ (hk₁ h₃)) hz₃ (hk₂ (hk₁ hz2)) with hh | ⟨ht, c, hc, rfl⟩
  · obtain ⟨c, hc, i₁, i₂, rfl⟩ := A₂ z hh hz2
    exact ⟨c, hc, i₁, i₂, 0, by simp⟩
  · obtain ⟨c', hc', i₁, i₂, rfl⟩ := A₂ c hc (quot ht hz2 h₃)
    exact ⟨c', hc', i₁, i₂, 1, by simp⟩

end Kummer

/- ### Valuations of the radicands -/

section Val

variable {Ω Γ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ] (val : Valuation Ω Γ)

theorem val_root_le_one {c₂ c₁ c₀ e : Ω} (h₂ : val c₂ ≤ 1) (h₁ : val c₁ ≤ 1) (h₀ : val c₀ ≤ 1)
    (he : e ^ 3 + c₂ * e ^ 2 + c₁ * e + c₀ = 0) : val e ≤ 1 := by
  by_contra hcon
  have hlt : 1 < val e := not_le.mp hcon
  have h3 : e ^ 3 = -(c₂ * e ^ 2 + c₁ * e + c₀) := by linear_combination he
  have hpow : val e ^ 2 < val e ^ 3 := pow_lt_pow_right₀ hlt (by norm_num)
  have hle : val (-(c₂ * e ^ 2 + c₁ * e + c₀)) ≤ val e ^ 2 := by
    rw [Valuation.map_neg]
    refine val.map_add_le (val.map_add_le ?_ ?_) ?_
    · rw [map_mul, map_pow]
      exact (mul_le_mul' h₂ le_rfl).trans_eq (one_mul _)
    · rw [map_mul]
      exact ((mul_le_mul' h₁ le_rfl).trans_eq (one_mul _)).trans
        (le_self_pow₀ hlt.le (by norm_num))
    · exact h₀.trans (one_le_pow₀ hlt.le)
  rw [← h3, map_pow] at hle
  exact absurd hle (not_le.mpr hpow)

private theorem eq_one_of_mul {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ (mul_le_mul' le_rfl hb).trans_eq (mul_one a))

theorem val_diff_eq_one {e₁ e₂ e₃ : Ω} (h₁ : val e₁ ≤ 1) (h₂ : val e₂ ≤ 1) (h₃ : val e₃ ≤ 1)
    (hD : val (((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2) = 1) :
    val (e₁ - e₂) = 1 ∧ val (e₁ - e₃) = 1 ∧ val (e₂ - e₃) = 1 := by
  have a := val.map_sub_le h₁ h₂
  have b := val.map_sub_le h₁ h₃
  have c := val.map_sub_le h₂ h₃
  rw [map_pow, map_mul, map_mul, sq] at hD
  have hab : val (e₁ - e₂) * val (e₁ - e₃) ≤ 1 := (mul_le_mul' a b).trans_eq (one_mul 1)
  have habc : val (e₁ - e₂) * val (e₁ - e₃) * val (e₂ - e₃) ≤ 1 :=
    (mul_le_mul' hab c).trans_eq (one_mul 1)
  have h1 := eq_one_of_mul habc habc hD
  have h2 := eq_one_of_mul hab c h1
  have h3 := eq_one_of_mul a b h2
  refine ⟨h3, ?_, ?_⟩
  · rw [h3, one_mul] at h2
    exact h2
  · rw [h2, one_mul] at h1
    exact h1

/-- If the `eᵢ` are integral with unit differences and `y'² = (x-e₁)(x-e₂)(x-e₃)`, then the
valuation of a nonzero `x - e₁` is the square of the valuation of one of `1`, `y'`, `y'/x`. -/
theorem val_radicand {e₁ e₂ e₃ : Ω} (h₁ : val e₁ ≤ 1) (h₂ : val e₂ ≤ 1) (h₃ : val e₃ ≤ 1)
    (d₁₂ : val (e₁ - e₂) = 1) (d₁₃ : val (e₁ - e₃) = 1)
    {x y' : Ω} (hy : y' ^ 2 = (x - e₁) * (x - e₂) * (x - e₃)) (hne : x - e₁ ≠ 0) :
    ∃ c, (c = 1 ∨ c = y' ∨ c = y' / x) ∧ c ≠ 0 ∧ val (x - e₁) = val c ^ 2 := by
  by_cases hA : x - e₂ = 0
  · refine ⟨1, Or.inl rfl, one_ne_zero, ?_⟩
    rw [sub_eq_zero.mp hA, Valuation.map_sub_swap, d₁₂, map_one, one_pow]
  by_cases hB : x - e₃ = 0
  · refine ⟨1, Or.inl rfl, one_ne_zero, ?_⟩
    rw [sub_eq_zero.mp hB, Valuation.map_sub_swap, d₁₃, map_one, one_pow]
  have hy0 : y' ≠ 0 := by
    intro h0
    rw [h0] at hy
    exact mul_ne_zero (mul_ne_zero hne hA) hB (by simpa using hy.symm)
  have hvy : val y' ^ 2 = val (x - e₁) * val (x - e₂) * val (x - e₃) := by
    rw [← map_pow, hy, map_mul, map_mul]
  by_cases hx : 1 < val x
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have e (e' : Ω) (he' : val e' ≤ 1) : val (x - e') = val x :=
      val.map_sub_eq_of_lt_left (he'.trans_lt hx)
    refine ⟨y' / x, Or.inr (Or.inr rfl), div_ne_zero hy0 hx0, ?_⟩
    rw [e e₁ h₁, e e₂ h₂, e e₃ h₃] at hvy
    rw [e e₁ h₁, map_div₀, div_pow, hvy]
    have hvx : val x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
    field_simp
  · have hx1 : val x ≤ 1 := not_lt.mp hx
    have hr₁ : val (x - e₁) ≤ 1 := val.map_sub_le hx1 h₁
    by_cases hu : val (x - e₁) = 1
    · exact ⟨1, Or.inl rfl, one_ne_zero, by rw [hu, map_one, one_pow]⟩
    · have hlt : val (x - e₁) < 1 := lt_of_le_of_ne hr₁ hu
      have e2 : val (x - e₂) = 1 := by
        have : x - e₂ = (e₁ - e₂) + (x - e₁) := by ring
        rw [this, val.map_add_eq_of_lt_left (by rw [d₁₂]; exact hlt), d₁₂]
      have e3 : val (x - e₃) = 1 := by
        have : x - e₃ = (e₁ - e₃) + (x - e₁) := by ring
        rw [this, val.map_add_eq_of_lt_left (by rw [d₁₃]; exact hlt), d₁₃]
      refine ⟨y', Or.inr (Or.inl rfl), hy0, ?_⟩
      rw [hvy, e2, e3, mul_one, mul_one]

/-- In an algebraic extension every value is bounded by the value of a nonzero element of
the base field. -/
theorem exists_base_bound {V : Type*} [Field V] [Algebra V Ω] [Algebra.IsAlgebraic V Ω] (y : Ω) :
    ∃ t : V, t ≠ 0 ∧ val y ≤ val (algebraMap V Ω t) := by
  by_contra hcon
  push Not at hcon
  have h1 : 1 < val y := by simpa using hcon 1 one_ne_zero
  have h0 : (0 : Γ) < val y := (zero_lt_iff.mpr one_ne_zero).trans h1
  have hc : ∀ t : V, val (algebraMap V Ω t) < val y := fun t ↦ by
    by_cases ht : t = 0
    · rw [ht, map_zero, map_zero]
      exact h0
    · exact hcon t ht
  have hint : IsIntegral V y := Algebra.IsIntegral.isIntegral y
  set p := minpoly V y with hp
  have hm : p.Monic := minpoly.monic hint
  set n := p.natDegree with hn
  have hroot : Polynomial.aeval y (Polynomial.X ^ n +
      ∑ i ∈ Finset.range n, Polynomial.C (p.coeff i) * Polynomial.X ^ i) = 0 := by
    rw [hn, ← hm.as_sum]
    exact minpoly.aeval V y
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at hroot
  have hy : y ^ n = -∑ i ∈ Finset.range n, algebraMap V Ω (p.coeff i) * y ^ i :=
    eq_neg_of_add_eq_zero_left hroot
  have hlt : val (∑ i ∈ Finset.range n, algebraMap V Ω (p.coeff i) * y ^ i) < val y ^ n := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ h0.ne')
    intro i hi
    rw [map_mul, map_pow]
    calc val (algebraMap V Ω (p.coeff i)) * val y ^ i < val y * val y ^ i :=
          mul_lt_mul_of_pos_right (hc _) (pow_pos h0 i)
      _ = val y ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ val y ^ n := pow_le_pow_right₀ h1.le (Finset.mem_range.mp hi)
  rw [← Valuation.map_neg, ← hy, map_pow] at hlt
  exact lt_irrefl _ hlt

end Val

/- ### Comparison with the normalized valuation of a Dedekind prime -/

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (w : HeightOneSpectrum R)

/-- An element that is integral at `w` is a fraction whose denominator is a unit at `w`. -/
theorem exists_frac_of_valuation_le_one {z : K} (hz : w.valuation K z ≤ 1) :
    ∃ α β : R, β ∉ w.asIdeal ∧ z * algebraMap R K β = algebraMap R K α := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
  have hvb0 : w.intValuation b ≠ 0 := w.intValuation_ne_zero' ⟨b, hb⟩
  set m : ℕ := (-(WithZero.log (w.intValuation b))).toNat with hm
  have hlog : WithZero.log (w.intValuation b) ≤ 0 := by
    rw [← WithZero.log_one]
    exact (WithZero.log_le_log hvb0 one_ne_zero).mpr (w.intValuation_le_one b)
  have hvb : w.intValuation b = WithZero.exp (-(m : ℤ)) := by
    rw [hm, Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log hvb0]
  have hva : w.intValuation a ≤ WithZero.exp (-(m : ℤ)) := by
    rw [map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap,
      div_le_one₀ (zero_lt_iff.mpr hvb0)] at hz
    exact hz.trans_eq hvb
  obtain ⟨𝔟, h𝔟⟩ := (w.intValuation_le_pow_iff_dvd b m).mp hvb.le
  have hnot : ¬ 𝔟 ≤ w.asIdeal := by
    intro hle
    obtain ⟨𝔠, rfl⟩ := Ideal.dvd_iff_le.mpr hle
    have hdvd : w.asIdeal ^ (m + 1) ∣ Ideal.span {b} := ⟨𝔠, by rw [h𝔟, pow_succ, mul_assoc]⟩
    have := (w.intValuation_le_pow_iff_dvd b (m + 1)).mpr hdvd
    rw [hvb, WithZero.exp_le_exp] at this
    push_cast at this
    omega
  obtain ⟨x, hx𝔟, hxw⟩ := Set.not_subset.mp hnot
  have ha : a ∈ w.asIdeal ^ m :=
    Ideal.dvd_iff_le.mp ((w.intValuation_le_pow_iff_dvd a m).mp hva)
      (Ideal.mem_span_singleton_self a)
  have hmem : a * x ∈ Ideal.span {b} := by
    rw [h𝔟]
    exact Ideal.mul_mem_mul ha hx𝔟
  obtain ⟨δ, hδ⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨δ, x, hxw, ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hbK, ← map_mul, ← map_mul, hδ, mul_comm]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)

/-- A valuation that is integral on `R` with centre `w` has the same integers as `w`. -/
theorem le_one_of_valuation_le_one (hint : ∀ r : R, u (algebraMap R K r) ≤ 1)
    (hlt : ∀ r : R, u (algebraMap R K r) < 1 ↔ r ∈ w.asIdeal) {z : K}
    (hz : w.valuation K z ≤ 1) : u z ≤ 1 ∧ (w.valuation K z < 1 → u z < 1) ∧
      (w.valuation K z = 1 → u z = 1) := by
  obtain ⟨α, β, hβ, hzβ⟩ := exists_frac_of_valuation_le_one w hz
  have huβ : u (algebraMap R K β) = 1 :=
    le_antisymm (hint β) (not_lt.mp (mt (hlt β).mp hβ))
  have hwβ : w.valuation K (algebraMap R K β) = 1 :=
    le_antisymm (w.valuation_le_one β) (not_lt.mp (mt (w.valuation_lt_one_iff_mem β).mp hβ))
  have huz : u z = u (algebraMap R K α) := by
    rw [← hzβ, map_mul, huβ, mul_one]
  have hwz : w.valuation K z = w.valuation K (algebraMap R K α) := by
    rw [← hzβ, map_mul, hwβ, mul_one]
  refine ⟨huz ▸ hint α, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [huz, hlt, ← w.valuation_lt_one_iff_mem (K := K), ← hwz]
    exact h
  · rw [huz]
    refine le_antisymm (hint α) (not_lt.mp fun hh ↦ ?_)
    have := (w.valuation_lt_one_iff_mem (K := K) α).mpr ((hlt α).mp hh)
    rw [← hwz, h] at this
    exact lt_irrefl _ this

/-- **Parity transfer.** If `u a = (u b)²` for a valuation `u` centred at `w`, then the
normalized `w`-adic valuation of `a` is even. -/
theorem two_dvd_valuation_of_sq (hint : ∀ r : R, u (algebraMap R K r) ≤ 1)
    (hlt : ∀ r : R, u (algebraMap R K r) < 1 ↔ r ∈ w.asIdeal) (a b : Kˣ)
    (h : u a = u b ^ 2) : (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero a) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hπlt : w.valuation K π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  set γ := u π with hγ
  have hγ1 : γ < 1 := (le_one_of_valuation_le_one w u hint hlt hπlt.le).2.1 hπlt
  have hγ0 : γ ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ0
  have key : ∀ z : Kˣ, u z = γ ^ (-(Multiplicative.toAdd (w.valuationOfNeZero z))) := by
    intro z
    set n := Multiplicative.toAdd (w.valuationOfNeZero z) with hn
    have hwz : w.valuation K (z : K) = WithZero.exp n := (w.valuationOfNeZero_eq z).symm
    have hone : w.valuation K ((z : K) * π ^ n) = 1 := by
      rw [map_mul, map_zpow₀, hwz, hπ, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    have := (le_one_of_valuation_le_one w u hint hlt hone.le).2.2 hone
    rw [map_mul, map_zpow₀] at this
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left this
  rw [key a, key b, ← zpow_natCast, ← zpow_mul] at h
  have hinj := zpow_right_injective₀ (zero_lt_iff.mpr hγ0) hγ1.ne h
  exact ⟨Multiplicative.toAdd (w.valuationOfNeZero b), by push_cast at hinj; omega⟩

end Dedekind

end

end BSDResearch.TwoDescent

end
/- ===== end BSD/TwoDescentLocal.lean ===== -/

/- ===== begin BSD/ShaTwoDescentFinite.lean (local BSD library) ===== -/
section

/-
# Unconditional finiteness of `Sha(E)[2]` over a number field

The classes of the public quotient `sha E` killed by two form a finite set, for every
elliptic curve over every number field and with no hypothesis on the Weierstrass equation.

Let `F = K(E[2])`. A two-torsion valued locally trivial cocycle restricts to a homomorphism
on `Gal(K̄/F)`. Whenever it is nonzero at `σ`, there is `s` with `s² ∈ F`, `σ s = -s`, fixed by
the kernel of the restricted homomorphism (`exists_descent_radical`). Local triviality and
explicit halving on the curve show that `s²` has even valuation at every prime of `F` outside
an explicit finite set (`radical_even`). The squareclasses with that property form the finite
Selmer group `F(S, 2)`, so all these cocycles vanish on the absolute Galois group of one
finite extension `N`, and `finite_shaSplitBy` concludes.
-/

namespace BSDResearch

open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open TwoDescent
open scoped Classical Pointwise

noncomputable section

theorem exists_vieta {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (c₂ c₁ c₀ : Ω) :
    ∃ e₁ e₂ e₃ : Ω, c₂ = -(e₁ + e₂ + e₃) ∧ c₁ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ ∧
      c₀ = -(e₁ * e₂ * e₃) := by
  obtain ⟨e₁, h₁⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀)
    (by rw [Polynomial.degree_cubic one_ne_zero]; norm_num)
  obtain ⟨e₂, h₂⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 2 + Polynomial.C (c₂ + e₁) * Polynomial.X +
      Polynomial.C (c₁ + e₁ * c₂ + e₁ ^ 2))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at h₁ h₂
  refine ⟨e₁, e₂, -c₂ - e₁ - e₂, by ring, ?_, ?_⟩
  · linear_combination h₂
  · linear_combination h₁ - e₁ * h₂

theorem two_torsion_eq_of_x {A : Type*} [Field A] {W : Affine A} {x y y' : A} (h2 : (2 : A) ≠ 0)
    {h : W.Nonsingular x y} {h' : W.Nonsingular x y'} (hy : 2 * y + W.a₁ * x + W.a₃ = 0)
    (hy' : 2 * y' + W.a₁ * x + W.a₃ = 0) :
    Affine.Point.some x y h = Affine.Point.some x y' h' := by
  have hyy : y = y' := mul_left_cancel₀ h2 (by linear_combination hy - hy')
  subst hyy
  rfl

private theorem pigeon {α : Type*} {e₁ e₂ e₃ a b c d : α} (ha : a = e₁ ∨ a = e₂ ∨ a = e₃)
    (hb : b = e₁ ∨ b = e₂ ∨ b = e₃) (hc : c = e₁ ∨ c = e₂ ∨ c = e₃)
    (hd : d = e₁ ∨ d = e₂ ∨ d = e₃) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a)
    (hdb : d ≠ b) : c = d := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> simp_all

variable {K : Type*} [Field K] [NumberField K]

private abbrev G (K : Type*) [Field K] := Gal(C K/K)

local instance : IsGalois K (C K) := IsGalois.mk

variable (E : Affine K)

/- ### Roots of the two-division polynomial -/

section Roots

variable {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra K B]

omit [NumberField K] in
theorem bc_b₂ : (E⁄A).b₂ = algebraMap K A E.b₂ := E.map_b₂ _

omit [NumberField K] in
theorem bc_b₄ : (E⁄A).b₄ = algebraMap K A E.b₄ := E.map_b₄ _

omit [NumberField K] in
theorem bc_b₆ : (E⁄A).b₆ = algebraMap K A E.b₆ := E.map_b₆ _

omit [NumberField K] in
theorem bc_Δ : (E⁄A).Δ = algebraMap K A E.Δ := E.map_Δ _

theorem two_ne_zero_of_algebra (K : Type*) [Field K] [NumberField K] {A : Type*} [Field A]
    [Algebra K A] : (2 : A) ≠ 0 := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  exact two_ne_zero

omit [NumberField K] in
theorem twoDivRoots_map (j : A →ₐ[K] B) {e₁ e₂ e₃ : A} (h : TwoDivRoots (E⁄A) e₁ e₂ e₃) :
    TwoDivRoots (E⁄B) (j e₁) (j e₂) (j e₃) := by
  have hb2 := congrArg j h.b₂
  have hb4 := congrArg j h.b₄
  have hb6 := congrArg j h.b₆
  rw [bc_b₂] at hb2
  rw [bc_b₄] at hb4
  rw [bc_b₆] at hb6
  simp only [AlgHom.commutes, map_mul, map_add, map_neg, map_ofNat] at hb2 hb4 hb6
  exact ⟨(bc_b₂ E).trans hb2, (bc_b₄ E).trans hb4, (bc_b₆ E).trans hb6⟩

omit [NumberField K] in
theorem exists_twoDivRoots [IsAlgClosed A] (h2 : (2 : A) ≠ 0) :
    ∃ e₁ e₂ e₃ : A, TwoDivRoots (E⁄A) e₁ e₂ e₃ := by
  obtain ⟨e₁, e₂, e₃, h₂, h₁, h₀⟩ := exists_vieta ((E⁄A).b₂ / 4) ((E⁄A).b₄ / 2) ((E⁄A).b₆ / 4)
  have h4 := four_ne_zero_of_two h2
  rw [div_eq_iff h4] at h₂ h₀
  rw [div_eq_iff h2] at h₁
  exact ⟨e₁, e₂, e₃, by linear_combination h₂, by linear_combination h₁, by linear_combination h₀⟩

omit [NumberField K] in
/-- An automorphism fixing the three roots fixes every point killed by two. -/
theorem torsion_fixed {e₁ e₂ e₃ : A} (he : TwoDivRoots (E⁄A) e₁ e₂ e₃) (h2 : (2 : A) ≠ 0)
    (f : A →ₐ[K] A) (h₁ : f e₁ = e₁) (h₂ : f e₂ = e₂) (h₃ : f e₃ = e₃)
    (P : Affine.Point (E⁄A)) (hP : 2 • P = 0) : Affine.Point.map (W' := E) f P = P := by
  rcases two_torsion_cases he h2 P hP with rfl | ⟨x, y, h, rfl, hx, hy⟩
  · exact map_zero _
  · have hfx : f x = x := by rcases hx with rfl | rfl | rfl <;> assumption
    have ha1 : f (E⁄A).a₁ = (E⁄A).a₁ := f.commutes E.a₁
    have ha3 : f (E⁄A).a₃ = (E⁄A).a₃ := f.commutes E.a₃
    have hfy : f y = y := by
      have hh := congrArg f hy
      simp only [map_add, map_mul, map_ofNat, map_zero, ha1, ha3, hfx] at hh
      exact mul_left_cancel₀ h2 (by linear_combination hh - hy)
    rw [Affine.Point.map_some]
    simp only [Affine.Point.some.injEq]
    exact ⟨hfx, hfy⟩

end Roots

/- ### The two-division field -/

/-- The field generated by the `x`-coordinates of the points of order two. -/
def divField (e₁ e₂ e₃ : C K) : IntermediateField K (C K) :=
  IntermediateField.adjoin K {e₁, e₂, e₃}

variable {e₁ e₂ e₃ : C K}

omit [NumberField K] in
theorem mem_divField₁ : e₁ ∈ divField e₁ e₂ e₃ :=
  IntermediateField.subset_adjoin K _ (by simp)

omit [NumberField K] in
theorem mem_divField₂ : e₂ ∈ divField e₁ e₂ e₃ :=
  IntermediateField.subset_adjoin K _ (by simp)

omit [NumberField K] in
theorem mem_divField₃ : e₃ ∈ divField e₁ e₂ e₃ :=
  IntermediateField.subset_adjoin K _ (by simp)

instance divField_finite : FiniteDimensional K (divField e₁ e₂ e₃) :=
  IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x

local instance intermediateNumberField (F : IntermediateField K (C K)) [FiniteDimensional K F] :
    NumberField F :=
  NumberField.of_module_finite K F

variable {E}

theorem divField_normal (he : TwoDivRoots (E⁄(C K)) e₁ e₂ e₃) : Normal K (divField e₁ e₂ e₃) := by
  have h4 : (4 : C K) ≠ 0 := four_ne_zero_of_two (two_ne_zero_of_algebra K)
  have cubic (z : C K) : 4 * ((z - e₁) * (z - e₂) * (z - e₃)) =
      4 * z ^ 3 + algebraMap K (C K) E.b₂ * z ^ 2 + 2 * algebraMap K (C K) E.b₄ * z +
        algebraMap K (C K) E.b₆ := by
    have hb2 : algebraMap K (C K) E.b₂ = -4 * (e₁ + e₂ + e₃) := (bc_b₂ E).symm.trans he.b₂
    have hb4 : algebraMap K (C K) E.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) :=
      (bc_b₄ E).symm.trans he.b₄
    have hb6 : algebraMap K (C K) E.b₆ = -4 * (e₁ * e₂ * e₃) := (bc_b₆ E).symm.trans he.b₆
    rw [hb2, hb4, hb6]
    ring
  rw [IntermediateField.normal_iff_forall_map_le']
  intro σ
  rw [divField, IntermediateField.adjoin_map]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hroot : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by
    rcases hx with rfl | rfl | rfl <;> simp
  have h0 := cubic x
  rw [hroot, mul_zero] at h0
  have h1 := congrArg σ h0
  simp only [map_zero, map_add, map_mul, map_pow, map_ofNat, AlgEquiv.commutes] at h1
  have h3 : (σ x - e₁) * (σ x - e₂) * (σ x - e₃) = 0 := by
    apply mul_left_cancel₀ h4
    rw [mul_zero, cubic]
    exact h1.symm
  apply IntermediateField.subset_adjoin
  rcases mul_eq_zero.mp h3 with h3 | h3
  · rcases mul_eq_zero.mp h3 with h3 | h3
    · exact Or.inl (sub_eq_zero.mp h3)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

/- ### The Kummer generator attached to a nonzero value -/

/-- If a two-torsion valued cocycle is nonzero at `σ ∈ Gal(K̄/F)`, some `s` with `s² ∈ F`
is negated by `σ` and fixed by the kernel of the cocycle on `Gal(K̄/F)`. -/
theorem exists_descent_radical [E.IsElliptic] (he : TwoDivRoots (E⁄(C K)) e₁ e₂ e₃)
    (h12 : e₁ ≠ e₂) (d : locallyTrivialCocycles E) (hd : ∀ σ, 2 • d.val σ = 0) (σ : G K)
    (hσ : σ ∈ (divField e₁ e₂ e₃).fixingSubgroup) (hne : d.val σ ≠ 0) :
    ∃ s : C K, s ≠ 0 ∧ s ^ 2 ∈ divField e₁ e₂ e₃ ∧ σ s = -s ∧
      ∀ τ ∈ (divField e₁ e₂ e₃).fixingSubgroup, d.val τ = 0 → τ s = s := by
  set F := divField e₁ e₂ e₃ with hF
  have h2 : (2 : C K) ≠ 0 := two_ne_zero_of_algebra K
  have hom : ∀ τ₁ : G K, τ₁ ∈ F.fixingSubgroup → ∀ τ₂ : G K,
      d.val (τ₁ * τ₂ : G K) = d.val τ₁ + d.val τ₂ := by
    intro τ₁ h₁ τ₂
    refine (d.property.2.1 τ₁ τ₂).trans ?_
    congr 1
    rw [IntermediateField.mem_fixingSubgroup_iff] at h₁
    exact torsion_fixed E he h2 τ₁.toAlgHom (h₁ e₁ mem_divField₁) (h₁ e₂ mem_divField₂)
      (h₁ e₃ mem_divField₃) _ (hd τ₂)
  have hd1 : d.val (1 : G K) = 0 := by
    have hh := hom 1 (one_mem _) 1
    rw [mul_one] at hh
    exact add_left_cancel (a := d.val 1) (by rw [add_zero]; exact hh.symm)
  have hnegP : ∀ P : Affine.Point (E⁄(C K)), 2 • P = 0 → -P = P := fun P hP ↦ by
    rw [two_nsmul] at hP
    exact neg_eq_of_add_eq_zero_left hP
  have hinv : ∀ τ ∈ F.fixingSubgroup, d.val (τ⁻¹ : G K) = d.val τ := by
    intro τ hτ
    have hh := hom τ⁻¹ (inv_mem hτ) τ
    rw [inv_mul_cancel, hd1] at hh
    rw [← hnegP _ (hd τ)]
    exact eq_neg_of_add_eq_zero_left hh.symm
  rcases two_torsion_cases he h2 (d.val σ) (hd σ) with h0 | ⟨xg, yg, hg, hgeq, hxg, hyg⟩
  · exact absurd h0 hne
  obtain ⟨e, hemem, hene⟩ : ∃ e, (e = e₁ ∨ e = e₂ ∨ e = e₃) ∧ e ≠ xg := by
    by_cases h : xg = e₁
    · exact ⟨e₂, Or.inr (Or.inl rfl), fun hh ↦ h12 (h.symm.trans hh.symm)⟩
    · exact ⟨e₁, Or.inl rfl, fun hh ↦ h hh.symm⟩
  obtain ⟨yT, hT, hyT, hT2⟩ := exists_two_torsion he h2 hemem
  set T := Affine.Point.some e yT hT with hTdef
  have hTT : T + T = 0 := (two_nsmul T).symm.trans hT2
  let H' : Subgroup (G K) :=
    { carrier := {τ | τ ∈ F.fixingSubgroup ∧ (d.val τ = 0 ∨ d.val τ = T)}
      mul_mem' := by
        rintro a b ⟨ha, hBa⟩ ⟨hb, hBb⟩
        refine ⟨mul_mem ha hb, ?_⟩
        rw [hom a ha]
        rcases hBa with h | h <;> rcases hBb with h' | h' <;> rw [h, h']
        · exact Or.inl (add_zero _)
        · exact Or.inr (zero_add _)
        · exact Or.inr (add_zero _)
        · exact Or.inl hTT
      one_mem' := ⟨one_mem _, Or.inl hd1⟩
      inv_mem' := by
        rintro a ⟨ha, hBa⟩
        exact ⟨inv_mem ha, by rw [hinv a ha]; exact hBa⟩ }
  have hH'mem : ∀ τ, τ ∈ H' ↔ τ ∈ F.fixingSubgroup ∧ (d.val τ = 0 ∨ d.val τ = T) :=
    fun τ ↦ Iff.rfl
  have hσH : σ ∉ H' := by
    rintro ⟨-, h | h⟩
    · exact hne h
    · exact hene (Affine.Point.some.inj (hgeq.symm.trans h)).1.symm
  have dich : ∀ τ ∈ F.fixingSubgroup, τ ∈ H' ∨ σ⁻¹ * τ ∈ H' := by
    intro τ hτ
    by_cases h0 : d.val τ = 0
    · exact Or.inl ⟨hτ, Or.inl h0⟩
    by_cases hT' : d.val τ = T
    · exact Or.inl ⟨hτ, Or.inr hT'⟩
    right
    refine ⟨mul_mem (inv_mem hσ) hτ, ?_⟩
    rw [hom _ (inv_mem hσ), hinv σ hσ]
    by_cases hg' : d.val τ = d.val σ
    · left
      rw [hg', ← two_nsmul]
      exact hd σ
    right
    rcases two_torsion_cases he h2 (d.val τ) (hd τ) with h0' | ⟨xt, yt, ht, hteq, hxt, hyt⟩
    · exact absurd h0' h0
    have hu2 : 2 • (d.val σ + d.val τ) = 0 := by
      rw [nsmul_add]
      exact (congrArg₂ (· + ·) (hd σ) (hd τ)).trans (add_zero 0)
    rcases two_torsion_cases he h2 _ hu2 with h0' | ⟨xu, yu, hu, hueq, hxu, hyu⟩
    · exfalso
      apply hg'
      rw [← hnegP _ (hd σ)]
      exact eq_neg_of_add_eq_zero_right h0'
    have hgt : xg ≠ xt := by
      rintro rfl
      exact hg' (hteq.trans ((two_torsion_eq_of_x h2 hyt hyg).trans hgeq.symm))
    have hug : xu ≠ xg := by
      rintro rfl
      apply h0
      have hh := hueq.trans ((two_torsion_eq_of_x h2 hyu hyg).trans hgeq.symm)
      exact add_left_cancel (a := d.val σ) (by rw [add_zero]; exact hh)
    have hut : xu ≠ xt := by
      rintro rfl
      apply hne
      have hh := hueq.trans ((two_torsion_eq_of_x h2 hyu hyt).trans hteq.symm)
      exact add_right_cancel (b := d.val τ) (by rw [zero_add]; exact hh)
    have het : e ≠ xt := by
      rintro rfl
      exact hT' (hteq.trans (two_torsion_eq_of_x h2 hyt hyT))
    have hxe : xu = e := pigeon hxg hxt hxu hemem hgt hug hut hene het
    subst hxe
    exact hueq.trans (two_torsion_eq_of_x h2 hyu hyT)
  have ho : IsOpen (H' : Set (G K)) := by
    have hset : (H' : Set (G K)) =
        (F.fixingSubgroup : Set (G K)) ∩ ({τ | d.val τ = 0} ∪ {τ | d.val τ = T}) :=
      Set.ext fun τ ↦ Iff.rfl
    rw [hset]
    exact (IntermediateField.fixingSubgroup_isOpen F).inter
      ((d.property.1 0).union (d.property.1 T))
  have hL : (IntermediateField.fixedField H').fixingSubgroup = H' :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨H', H'.isClosed_of_isOpen ho⟩ : ClosedSubgroup (G K))
  have hσL : σ ∉ (IntermediateField.fixedField H').fixingSubgroup := by rwa [hL]
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσL
  push Not at hσL
  obtain ⟨x, hx, hxne⟩ := hσL
  rw [IntermediateField.mem_fixedField_iff] at hx
  have hσσ : σ * σ ∈ H' := ⟨mul_mem hσ hσ, Or.inl (by rw [hom σ hσ, ← two_nsmul]; exact hd σ)⟩
  have hconj : ∀ τ ∈ H', σ⁻¹ * τ * σ ∈ H' := by
    rintro τ ⟨hτ, hB⟩
    refine ⟨mul_mem (mul_mem (inv_mem hσ) hτ) hσ, ?_⟩
    rw [hom _ (mul_mem (inv_mem hσ) hτ), hom _ (inv_mem hσ), hinv σ hσ]
    have hcomm : d.val σ + d.val τ + d.val σ = d.val τ := by
      rw [add_comm (d.val σ) (d.val τ), add_assoc, ← two_nsmul, hd σ, add_zero]
    rw [hcomm]
    exact hB
  have hsH : ∀ τ ∈ H', τ (x - σ x) = x - σ x := by
    intro τ hτ
    have h1 := hx τ hτ
    have h2' := hx _ (hconj τ hτ)
    have h3 : τ (σ x) = σ x := by
      have hh := congrArg σ h2'
      simpa [mul_assoc] using hh
    rw [map_sub, h1, h3]
  have hσs : σ (x - σ x) = -(x - σ x) := by
    have hh : σ (σ x) = x := hx _ hσσ
    rw [map_sub, hh]
    ring
  have hall : ∀ τ ∈ F.fixingSubgroup, τ (x - σ x) = x - σ x ∨ τ (x - σ x) = -(x - σ x) := by
    intro τ hτ
    rcases dich τ hτ with h | h
    · exact Or.inl (hsH τ h)
    · right
      have hh := congrArg σ (hsH _ h)
      rw [hσs] at hh
      simpa using hh
  refine ⟨x - σ x, sub_ne_zero.mpr (Ne.symm hxne), ?_, hσs, fun τ hτ h0 ↦ hsH τ ⟨hτ, Or.inl h0⟩⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
  intro τ hτ
  rw [map_pow]
  rcases hall τ hτ with h | h <;> rw [h]
  ring

/- ### Valuation rings of `K̄ᵥ` over the completed integers -/

section Local

private abbrev Rv (v : HeightOneSpectrum (𝓞 K)) := v.adicCompletionIntegers K

variable (v : HeightOneSpectrum (𝓞 K)) (A : ValuationSubring (C (V v)))
  (hA : (A.comap (algebraMap (V v) (C (V v)))).toSubring = (algebraMap (Rv v) (V v)).range)

include hA

theorem valA_le_one_iff (y : V v) :
    A.valuation (algebraMap (V v) (C (V v)) y) ≤ 1 ↔ Valued.v y ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff]
  have h : y ∈ (A.comap (algebraMap (V v) (C (V v)))).toSubring ↔
      y ∈ (algebraMap (Rv v) (V v)).range := by rw [hA]
  constructor
  · intro hy
    obtain ⟨r, rfl⟩ := h.mp hy
    exact r.property
  · intro hy
    exact h.mpr ⟨⟨y, hy⟩, rfl⟩

theorem valA_lt_one_iff (y : V v) :
    A.valuation (algebraMap (V v) (C (V v)) y) < 1 ↔ Valued.v y < 1 := by
  by_cases hy : y = 0
  · subst hy
    simp
  · have h := valA_le_one_iff v A hA y⁻¹
    have hy' : algebraMap (V v) (C (V v)) y ≠ 0 := (map_ne_zero _).mpr hy
    have h1 : A.valuation (algebraMap (V v) (C (V v)) y⁻¹) ≤ 1 ↔
        1 ≤ A.valuation (algebraMap (V v) (C (V v)) y) := by
      rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy'))]
    have h2 : Valued.v y⁻¹ ≤ 1 ↔ 1 ≤ Valued.v y := by
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy))]
    rw [← not_le, ← not_le, ← h1, ← h2, h]

omit hA in
theorem valued_algebraMap (x : K) : Valued.v (algebraMap K (V v) x) = v.valuation K x :=
  v.valuedAdicCompletion_eq_valuation' x

theorem valA_global_lt_one_iff (x : K) :
    A.valuation (algebraMap K (C (V v)) x) < 1 ↔ v.valuation K x < 1 := by
  rw [IsScalarTower.algebraMap_apply K (V v) (C (V v)), valA_lt_one_iff v A hA,
    valued_algebraMap]

omit hA in
theorem exists_approx (x : V v) : ∃ z : K, Valued.v (x - algebraMap K (V v) z) ≤ 1 := by
  have hball : {y | Valued.v (y - x) < 1} ∈ nhds x := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (HeightOneSpectrum.denseRange_algebraMap K v x) _ hball
  have hw : Valued.v (algebraMap K (V v) z - x) < 1 := hwball
  exact ⟨z, by rw [Valuation.map_sub_swap]; exact hw.le⟩

/-- **Density.** A nonzero element of the compositum `Kᵥ · j(F)` has the valuation of an
element of `j(F)`. -/
theorem exists_global_same_valuation (j : C K →ₐ[K] C (V v)) (F : IntermediateField K (C K))
    {c : C (V v)}
    (hc : c ∈ IntermediateField.adjoin (V v) (Set.range fun z : F ↦ j (z : C K))) (hc0 : c ≠ 0) :
    ∃ b : F, b ≠ 0 ∧ A.valuation c = A.valuation (j (b : C K)) := by
  set S : Set (C (V v)) := Set.range fun z : F ↦ j (z : C K) with hS
  have hSmul : S * S ⊆ S := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a * b, by simp⟩
  have hone : (1 : C (V v)) ∈ S := ⟨1, by simp⟩
  have halg : (IntermediateField.adjoin (V v) S).toSubalgebra = Algebra.adjoin (V v) S :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ ↦
      Algebra.IsAlgebraic.isAlgebraic x
  have hc' : c ∈ Algebra.adjoin (V v) S := by
    rw [← halg]
    exact hc
  have hspan : c ∈ Submodule.span (V v) S := by
    refine Algebra.adjoin_induction (p := fun x _ ↦ x ∈ Submodule.span (V v) S)
      (fun x hx ↦ Submodule.subset_span hx) (fun r ↦ ?_) (fun x y _ _ hx hy ↦ add_mem hx hy)
      (fun x y _ _ hx hy ↦ ?_) hc'
    · rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hone)
    · have hxy := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at hxy
      exact Submodule.span_mono hSmul hxy
  obtain ⟨n, f, g, hsum⟩ := Submodule.mem_span_set'.mp hspan
  have hg : ∀ i, ∃ z : F, j (z : C K) = (g i : C (V v)) := fun i ↦ (g i).property
  choose z hz using hg
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  set ϖV : V v := algebraMap K (V v) π with hϖV
  have hϖVv : Valued.v ϖV = WithZero.exp (-1 : ℤ) := (valued_algebraMap v π).trans hπ
  have hϖV0 : ϖV ≠ 0 := (map_ne_zero _).mpr hπ0
  set ϖ : C (V v) := algebraMap (V v) (C (V v)) ϖV with hϖ
  have hϖ0 : ϖ ≠ 0 := (map_ne_zero _).mpr hϖV0
  have hϖ1 : A.valuation ϖ < 1 := by
    rw [hϖ, valA_lt_one_iff v A hA, hϖVv, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have arch : ∀ y : C (V v), ∃ N : ℕ, A.valuation (ϖ ^ N * y) < 1 := by
    intro y
    obtain ⟨t, ht0, hty⟩ := exists_base_bound A.valuation (V := V v) y
    have hvt : Valued.v t ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
    set N := (WithZero.log (Valued.v t) + 1).toNat with hN
    refine ⟨N, ?_⟩
    have hNt : A.valuation (ϖ ^ N * algebraMap (V v) (C (V v)) t) < 1 := by
      rw [hϖ, ← map_pow, ← map_mul, valA_lt_one_iff v A hA, map_mul, map_pow, hϖVv,
        ← WithZero.exp_log hvt, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero,
        WithZero.exp_lt_exp]
      have := Int.self_le_toNat (WithZero.log (Valued.v t) + 1)
      simp only [nsmul_eq_mul, mul_neg, mul_one]
      omega
    rw [map_mul] at hNt ⊢
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hty) hNt
  choose N hN using fun i ↦ arch (j (z i : C K) / c)
  set M := ∑ i, N i with hM
  have hMi : ∀ i, A.valuation (ϖ ^ M * (j (z i : C K) / c)) < 1 := by
    intro i
    have hle : N i ≤ M := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hsplit : ϖ ^ M * (j (z i : C K) / c) =
        ϖ ^ (M - N i) * (ϖ ^ N i * (j (z i : C K) / c)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit, map_mul]
    have h1 : A.valuation (ϖ ^ (M - N i)) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one' hϖ1.le _
    exact lt_of_le_of_lt ((mul_le_mul' h1 le_rfl).trans_eq (one_mul _)) (hN i)
  choose k hk using fun i ↦ exists_approx v (f i / ϖV ^ M)
  set b : F := ∑ i, (π ^ M * k i) • z i with hb
  have hjb : j (b : C K) = ∑ i, algebraMap K (C (V v)) (π ^ M * k i) * j (z i : C K) := by
    have hcoe : (b : C K) = ∑ i, (π ^ M * k i) • (z i : C K) := by
      rw [hb]
      push_cast
      rfl
    rw [hcoe, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Algebra.smul_def]
  have hdiff : (c - j (b : C K)) / c =
      ∑ i, algebraMap (V v) (C (V v)) (f i / ϖV ^ M - algebraMap K (V v) (k i)) *
        (ϖ ^ M * (j (z i : C K) / c)) := by
    rw [hjb, ← hsum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hz i, Algebra.smul_def, IsScalarTower.algebraMap_apply K (V v) (C (V v)), hϖ]
    simp only [map_sub, map_mul, map_pow, map_div₀]
    rw [← hϖV]
    have hne : (algebraMap (V v) (C (V v))) ϖV ≠ 0 := hϖ0
    field_simp
  have hsmall : A.valuation ((c - j (b : C K)) / c) < 1 := by
    rw [hdiff]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i _
    rw [map_mul]
    exact lt_of_le_of_lt ((mul_le_mul' ((valA_le_one_iff v A hA _).mpr (hk i)) le_rfl).trans_eq
      (one_mul _)) (hMi i)
  have hquot : A.valuation (j (b : C K) / c) = 1 := by
    have h1 := Valuation.map_one_sub_of_lt _ hsmall
    rwa [show 1 - (c - j (b : C K)) / c = j (b : C K) / c by field_simp; ring] at h1
  have hc0' : A.valuation c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hval : A.valuation c = A.valuation (j (b : C K)) := by
    rw [map_div₀, div_eq_one_iff_eq hc0'] at hquot
    exact hquot.symm
  refine ⟨b, fun h0 ↦ hc0' ?_, hval⟩
  rw [hval, h0]
  simp

end Local

/-- Every prime of a finite Galois extension `F` of `K` inside `K̄` is the centre on `F` of a
valuation ring of `K̄ᵥ` lying over the completed integers, for some prime `v` of `K` and some
embedding of `K̄` into `K̄ᵥ`. -/
theorem exists_centred_valuation (F : IntermediateField K (C K)) [FiniteDimensional K F]
    [IsGalois K F] (w : HeightOneSpectrum (𝓞 F)) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (j : C K →ₐ[K] C (V v)) (A : ValuationSubring (C (V v))),
      (A.comap (algebraMap (V v) (C (V v)))).toSubring = (algebraMap (Rv v) (V v)).range ∧
      (∀ r : 𝓞 F, A.valuation (j (algebraMap F (C K) (algebraMap (𝓞 F) F r))) ≤ 1) ∧
      ∀ r : 𝓞 F, A.valuation (j (algebraMap F (C K) (algebraMap (𝓞 F) F r))) < 1 ↔
        r ∈ w.asIdeal := by
  let p : Ideal (𝓞 K) := w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F))
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hp0 : p ≠ ⊥ := fun h ↦ w.ne_bot (Ideal.eq_bot_of_comap_eq_bot h)
  let v : HeightOneSpectrum (𝓞 K) := ⟨p, hp, hp0⟩
  obtain ⟨A, hA⟩ := exists_adic_valuation_extension v
  let j₀ : C K →ₐ[K] C (V v) := IsAlgClosed.lift
  have hmemA : ∀ (f : C K →ₐ[K] C (V v)) (r : 𝓞 F),
      f (algebraMap F (C K) (algebraMap (𝓞 F) F r)) ∈ A := by
    intro f r
    have h1 : IsIntegral ℤ (algebraMap (𝓞 F) F r) := RingOfIntegers.isIntegral_coe r
    have h3 : IsIntegral A (f (algebraMap F (C K) (algebraMap (𝓞 F) F r))) :=
      h1.map_of_comp_eq (Int.castRingHom A) ((f : C K →+* C (V v)).comp (algebraMap F (C K)))
        (RingHom.ext_int _ _)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
    rw [← hy]
    exact y.property
  let ι : 𝓞 F →+* C (V v) :=
    (j₀ : C K →+* C (V v)).comp ((algebraMap F (C K)).comp (algebraMap (𝓞 F) F))
  have hι : ∀ r, A.valuation (ι r) ≤ 1 := fun r ↦
    (ValuationSubring.valuation_le_one_iff A _).mpr (hmemA j₀ r)
  let 𝔮 : Ideal (𝓞 F) :=
    { carrier := {r | A.valuation (ι r) < 1}
      add_mem' := fun {a b} ha hb ↦ by
        change A.valuation (ι (a + b)) < 1
        rw [map_add]
        exact Valuation.map_add_lt _ ha hb
      zero_mem' := by
        change A.valuation (ι 0) < 1
        rw [map_zero, map_zero]
        exact zero_lt_iff.mpr one_ne_zero
      smul_mem' := fun c x hx ↦ by
        change A.valuation (ι (c * x)) < 1
        rw [map_mul, map_mul]
        exact lt_of_le_of_lt ((mul_le_mul' (hι c) le_rfl).trans_eq (one_mul _)) hx }
  have h𝔮mem : ∀ r, r ∈ 𝔮 ↔ A.valuation (ι r) < 1 := fun r ↦ Iff.rfl
  have h𝔮prime : 𝔮.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).mpr fun h ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · rw [h𝔮mem, map_one, map_one] at h
      exact lt_irrefl _ h
    · by_contra hcon
      push Not at hcon
      have hx1 : A.valuation (ι x) = 1 :=
        le_antisymm (hι x) (not_lt.mp ((h𝔮mem x).not.mp hcon.1))
      have hy1 : A.valuation (ι y) = 1 :=
        le_antisymm (hι y) (not_lt.mp ((h𝔮mem y).not.mp hcon.2))
      rw [h𝔮mem, map_mul, map_mul, hx1, hy1, one_mul] at hxy
      exact lt_irrefl _ hxy
  have h𝔮over : 𝔮.comap (algebraMap (𝓞 K) (𝓞 F)) = p := by
    ext x
    rw [Ideal.mem_comap, h𝔮mem]
    have hx : ι (algebraMap (𝓞 K) (𝓞 F) x) = algebraMap K (C (V v)) (algebraMap (𝓞 K) K x) := by
      change j₀ (algebraMap F (C K) (algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) x))) = _
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F,
        IsScalarTower.algebraMap_apply (𝓞 K) K F, ← IsScalarTower.algebraMap_apply K F (C K),
        j₀.commutes]
    rw [hx, valA_global_lt_one_iff v A hA]
    exact v.valuation_lt_one_iff_mem x
  have h𝔮P : 𝔮 ∈ p.primesOver (𝓞 F) := ⟨h𝔮prime, ⟨h𝔮over.symm⟩⟩
  have hwP : w.asIdeal ∈ p.primesOver (𝓞 F) := ⟨w.isPrime, ⟨rfl⟩⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 K) K F (𝓞 F) h𝔮P hwP
  let g : G K := σ.liftNormal (C K)
  let j : C K →ₐ[K] C (V v) := j₀.comp (g : C K →ₐ[K] C K)
  have hj : ∀ r : 𝓞 F, j (algebraMap F (C K) (algebraMap (𝓞 F) F r)) =
      ι (galRestrict (𝓞 K) K F (𝓞 F) σ r) := by
    intro r
    change j₀ (g (algebraMap F (C K) (algebraMap (𝓞 F) F r))) =
      j₀ (algebraMap F (C K) (algebraMap (𝓞 F) F (galRestrict (𝓞 K) K F (𝓞 F) σ r)))
    rw [algebraMap_galRestrict_apply]
    exact congrArg j₀ (σ.liftNormal_commutes (C K) _)
  refine ⟨v, j, A, hA, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [hj]
    exact hι _
  · rw [hj, ← h𝔮mem, ← hσ, Ideal.mem_comap]

/- ### Parity at the good primes of the two-division field -/

/-- The primes of `F` at which the monic two-division cubic is integral with unit
discriminant. No condition is imposed at the primes above two. -/
def GoodPrime (E : Affine K) (F : IntermediateField K (C K)) [FiniteDimensional K F]
    (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  w.valuation F (algebraMap K F (E.b₂ / 4)) ≤ 1 ∧ w.valuation F (algebraMap K F (E.b₄ / 2)) ≤ 1 ∧
    w.valuation F (algebraMap K F (E.b₆ / 4)) ≤ 1 ∧ w.valuation F (algebraMap K F (E.Δ / 16)) = 1

theorem finite_not_goodPrime (E : Affine K) [E.IsElliptic] (F : IntermediateField K (C K))
    [FiniteDimensional K F] : {w : HeightOneSpectrum (𝓞 F) | ¬ GoodPrime E F w}.Finite := by
  have hle : ∀ x : F, {w : HeightOneSpectrum (𝓞 F) | ¬ w.valuation F x ≤ 1}.Finite := by
    intro x
    by_cases hx : x = 0
    · subst hx
      refine Set.finite_empty.subset fun w hw ↦ hw ?_
      rw [map_zero]
      exact zero_le
    · exact (HeightOneSpectrum.finite_setOf_valuation_ne_one hx).subset fun w hw h1 ↦ hw h1.le
  have hΔ : algebraMap K F (E.Δ / 16) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero E.isUnit_Δ.ne_zero (by norm_num))
  refine ((((hle (algebraMap K F (E.b₂ / 4))).union (hle (algebraMap K F (E.b₄ / 2)))).union
    (hle (algebraMap K F (E.b₆ / 4)))).union
    (HeightOneSpectrum.finite_setOf_valuation_ne_one hΔ)).subset fun w hw ↦ ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  exact hw ⟨hcon.1.1.1, hcon.1.1.2, hcon.1.2, hcon.2⟩

/-- **Parity.** A Kummer generator fixed by the kernel of a locally trivial two-torsion
valued cocycle has even valuation at every good prime of the two-division field. -/
theorem radical_even [E.IsElliptic] (he : TwoDivRoots (E⁄(C K)) e₁ e₂ e₃)
    (F : IntermediateField K (C K)) [FiniteDimensional K F] [IsGalois K F]
    (he₁F : e₁ ∈ F) (he₂F : e₂ ∈ F) (he₃F : e₃ ∈ F)
    (d : locallyTrivialCocycles E) (hd : ∀ σ, 2 • d.val σ = 0)
    {s : C K} (a : F) (ha : (a : C K) = s ^ 2) (ha0 : a ≠ 0)
    (hfix : ∀ τ ∈ F.fixingSubgroup, d.val τ = 0 → τ s = s)
    (w : HeightOneSpectrum (𝓞 F)) (hgood : GoodPrime E F w) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero (Units.mk0 a ha0)) := by
  obtain ⟨v, j, A, hA, hint, hlt⟩ := exists_centred_valuation F w
  set val := A.valuation with hval
  let u : Valuation F A.ValueGroup :=
    val.comap ((j : C K →+* C (V v)).comp (algebraMap F (C K)))
  have hu : ∀ z : F, u z = val (j (z : C K)) := fun z ↦ rfl
  have hw := fun (z : F) (hz : w.valuation F z ≤ 1) ↦
    le_one_of_valuation_le_one w u hint hlt hz
  have hK : ∀ x : K, u (algebraMap K F x) = val (algebraMap K (C (V v)) x) := by
    intro x
    rw [hu]
    change val (j (algebraMap F (C K) (algebraMap K F x))) = _
    rw [← IsScalarTower.algebraMap_apply K F (C K), j.commutes]
  have h2Ω : (2 : C (V v)) ≠ 0 := two_ne_zero_of_algebra K
  have h4Ω : (4 : C (V v)) ≠ 0 := four_ne_zero_of_two h2Ω
  have h16Ω : (16 : C (V v)) ≠ 0 := by
    have : (16 : C (V v)) = 4 * 4 := by norm_num
    rw [this]
    exact mul_ne_zero h4Ω h4Ω
  have he' := twoDivRoots_map E j he
  set e₁' := j e₁ with he₁'
  set e₂' := j e₂ with he₂'
  set e₃' := j e₃ with he₃'
  have hc2 : algebraMap K (C (V v)) (E.b₂ / 4) = -(e₁' + e₂' + e₃') := by
    rw [map_div₀, ← bc_b₂, he'.b₂, map_ofNat]
    field_simp
  have hc1 : algebraMap K (C (V v)) (E.b₄ / 2) = e₁' * e₂' + e₁' * e₃' + e₂' * e₃' := by
    rw [map_div₀, ← bc_b₄, he'.b₄, map_ofNat]
    field_simp
  have hc0 : algebraMap K (C (V v)) (E.b₆ / 4) = -(e₁' * e₂' * e₃') := by
    rw [map_div₀, ← bc_b₆, he'.b₆, map_ofNat]
    field_simp
  have hcΔ : algebraMap K (C (V v)) (E.Δ / 16) =
      ((e₁' - e₂') * (e₁' - e₃') * (e₂' - e₃')) ^ 2 := by
    rw [map_div₀, ← bc_Δ, he'.Δ_eq, map_ofNat]
    field_simp
  have hv2 : val (algebraMap K (C (V v)) (E.b₂ / 4)) ≤ 1 := hK _ ▸ (hw _ hgood.1).1
  have hv1 : val (algebraMap K (C (V v)) (E.b₄ / 2)) ≤ 1 := hK _ ▸ (hw _ hgood.2.1).1
  have hv0 : val (algebraMap K (C (V v)) (E.b₆ / 4)) ≤ 1 := hK _ ▸ (hw _ hgood.2.2.1).1
  have hvΔ : val (algebraMap K (C (V v)) (E.Δ / 16)) = 1 :=
    hK _ ▸ (hw _ hgood.2.2.2.le).2.2 hgood.2.2.2
  have hr₁ : val e₁' ≤ 1 := val_root_le_one val hv2 hv1 hv0 (by rw [hc2, hc1, hc0]; ring)
  have hr₂ : val e₂' ≤ 1 := val_root_le_one val hv2 hv1 hv0 (by rw [hc2, hc1, hc0]; ring)
  have hr₃ : val e₃' ≤ 1 := val_root_le_one val hv2 hv1 hv0 (by rw [hc2, hc1, hc0]; ring)
  rw [hcΔ] at hvΔ
  obtain ⟨d12, d13, d23⟩ := val_diff_eq_one val hr₁ hr₂ hr₃ hvΔ
  have hdist : ∀ {x y : C (V v)}, val (x - y) = 1 → x ≠ y := by
    rintro x y h rfl
    rw [sub_self, map_zero] at h
    exact zero_ne_one h
  have h12 := hdist d12
  have h13 := hdist d13
  have h23 := hdist d23
  have : CharZero (V v) := charZero_of_injective_algebraMap (algebraMap K (V v)).injective
  have : IsGalois (V v) (C (V v)) := IsGalois.mk
  obtain ⟨P, R, hR, hP⟩ := local_kummer_point d hd (d.property.2.2.2 v) j
  set k₀ : IntermediateField (V v) (C (V v)) :=
    IntermediateField.adjoin (V v) (Set.range fun z : F ↦ j (z : C K)) with hk₀
  have hjF : ∀ z : F, j (z : C K) ∈ k₀ := fun z ↦ IntermediateField.subset_adjoin _ _ ⟨z, rfl⟩
  have hke₁ : e₁' ∈ k₀ := hjF ⟨e₁, he₁F⟩
  have hke₂ : e₂' ∈ k₀ := hjF ⟨e₂, he₂F⟩
  have hke₃ : e₃' ∈ k₀ := hjF ⟨e₃, he₃F⟩
  have hKk : ∀ t : K, algebraMap K (C (V v)) t ∈ k₀ := fun t ↦ by
    rw [IsScalarTower.algebraMap_apply K (V v) (C (V v))]
    exact k₀.algebraMap_mem _
  have h2k : (2 : C (V v)) ∈ k₀ := by
    have h : (2 : C (V v)) = algebraMap (V v) (C (V v)) 2 := by rw [map_ofNat]
    rw [h]
    exact k₀.algebraMap_mem 2
  have compat : ∀ τ : Gal(C (V v)/V v), ∃ σ : G K, ∀ x, τ (j x) = j (σ x) := by
    intro τ
    let _ : Algebra (C K) (C (V v)) := j.toRingHom.toAlgebra
    let _ : IsScalarTower K (C K) (C (V v)) :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
    exact ⟨(τ.restrictScalars K).restrictNormal (C K),
      fun x ↦ ((τ.restrictScalars K).restrictNormal_commutes (C K) x).symm⟩
  have hGal : ∀ τ : Gal(C (V v)/V v), τ ∈ k₀.fixingSubgroup →
      Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom P = P → τ (j s) = j s := by
    intro τ hτ hτP
    obtain ⟨σ, hσ⟩ := compat τ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    have hσF : σ ∈ F.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      apply j.injective
      change j (σ z) = j z
      rw [← hσ]
      exact hτ _ (hjF ⟨z, hz⟩)
    have hdσ : d.val σ = 0 := by
      apply Affine.Point.map_injective j
      rw [map_zero, hP τ σ hσ, hτP, sub_self]
    rw [hσ, hfix σ hσF hdσ]
  have hfixe : ∀ τ : Gal(C (V v)/V v), τ ∈ k₀.fixingSubgroup →
      ∀ Q : Affine.Point (E⁄(C (V v))), 2 • Q = 0 →
        Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom Q = Q := by
    intro τ hτ Q hQ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    exact torsion_fixed E he' h2Ω (τ.restrictScalars K).toAlgHom (hτ _ hke₁) (hτ _ hke₂)
      (hτ _ hke₃) Q hQ
  have haj : j (a : C K) = j s ^ 2 := by rw [ha, map_pow]
  have ha0' : j (a : C K) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact fun h ↦ ha0 (Subtype.ext h)
  have main : ∃ c ∈ k₀, c ≠ 0 ∧ val (j (a : C K)) = val c ^ 2 := by
    cases R with
    | zero =>
      have hR0 : 2 • P = 0 := hR.symm.trans
        (map_zero (Affine.Point.map (W' := E) (IsScalarTower.toAlgHom K (V v) (C (V v)))))
      have hjs : j s ∈ k₀ := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup k₀, IntermediateField.mem_fixedField_iff]
        exact fun τ hτ ↦ hGal τ hτ (hfixe τ hτ P hR0)
      exact ⟨j s, hjs, fun h ↦ ha0' (by rw [haj, h]; ring), by rw [haj, map_pow]⟩
    | some x₀ y₀ h₀ =>
      rw [Affine.Point.map_some] at hR
      set x : C (V v) := algebraMap (V v) (C (V v)) x₀ with hx
      set y : C (V v) := algebraMap (V v) (C (V v)) y₀ with hy
      obtain ⟨hxy, hR'⟩ : ∃ hxy : (E⁄(C (V v))).toAffine.Nonsingular x y,
          Affine.Point.some x y hxy = 2 • P := ⟨_, hR⟩
      have hxk : x ∈ k₀ := k₀.algebraMap_mem x₀
      have hyk : y ∈ k₀ := k₀.algebraMap_mem y₀
      have ha1 : (E⁄(C (V v))).a₁ ∈ k₀ := hKk E.a₁
      have ha3 : (E⁄(C (V v))).a₃ ∈ k₀ := hKk E.a₃
      set y' : C (V v) := y + ((E⁄(C (V v))).a₁ * x + (E⁄(C (V v))).a₃) / 2 with hy'
      have hy'k : y' ∈ k₀ :=
        k₀.add_mem hyk (k₀.div_mem (k₀.add_mem (k₀.mul_mem ha1 hxk) ha3) h2k)
      have heqn := (he'.equation_iff h2Ω x y).mp ((Affine.nonsingular_iff x y).mp hxy).1
      have hy'2 : y' ^ 2 = (x - e₁') * (x - e₂') * (x - e₃') := by
        apply mul_left_cancel₀ h4Ω
        rw [← heqn, hy']
        field_simp
        ring
      obtain ⟨s₁, hs₁⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₁') (n := 2) two_pos
      obtain ⟨s₂, hs₂⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₂') (n := 2) two_pos
      obtain ⟨s₃₀, hs₃₀⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₃') (n := 2) two_pos
      obtain ⟨s₃, hs₃, hsign⟩ : ∃ s₃, s₃ ^ 2 = x - e₃' ∧
          2 * y + (E⁄(C (V v))).a₁ * x + (E⁄(C (V v))).a₃ = 2 * (s₁ * s₂ * s₃) := by
        have hsq : (2 * y + (E⁄(C (V v))).a₁ * x + (E⁄(C (V v))).a₃) ^ 2 =
            (2 * (s₁ * s₂ * s₃₀)) ^ 2 := by
          rw [heqn, ← hs₁, ← hs₂, ← hs₃₀]
          ring
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
        · exact ⟨s₃₀, hs₃₀, h⟩
        · exact ⟨-s₃₀, by rw [neg_sq]; exact hs₃₀, by rw [h]; ring⟩
      obtain ⟨hQ, hQ2⟩ := exists_half he' h2Ω h12 h13 h23 hxy hs₁ hs₂ hs₃ hsign
      set Q := Affine.Point.some _ _ hQ with hQdef
      have hT : 2 • (P - Q) = 0 := by rw [nsmul_sub, hQ2, hR', sub_self]
      set k₃ : IntermediateField (V v) (C (V v)) :=
        IntermediateField.adjoin (V v) ((k₀ : Set (C (V v))) ∪ {s₁, s₂, s₃}) with hk₃
      have hk₀₃ : k₀ ≤ k₃ := fun z hz ↦ IntermediateField.subset_adjoin _ _ (Or.inl hz)
      have hs₁k : s₁ ∈ k₃ := IntermediateField.subset_adjoin _ _ (Or.inr (by simp))
      have hs₂k : s₂ ∈ k₃ := IntermediateField.subset_adjoin _ _ (Or.inr (by simp))
      have hs₃k : s₃ ∈ k₃ := IntermediateField.subset_adjoin _ _ (Or.inr (by simp))
      have hjs : j s ∈ k₃ := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup k₃, IntermediateField.mem_fixedField_iff]
        intro τ hτ
        have hτ₀ : τ ∈ k₀.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hk₀₃ hτ
        rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
        refine hGal τ hτ₀ ?_
        set f := (τ.restrictScalars K).toAlgHom with hf
        have hfx : f x = x := τ.commutes x₀
        have hf1 : f s₁ = s₁ := hτ _ hs₁k
        have hf2 : f s₂ = s₂ := hτ _ hs₂k
        have hf3 : f s₃ = s₃ := hτ _ hs₃k
        have hfa1 : f (E⁄(C (V v))).a₁ = (E⁄(C (V v))).a₁ := f.commutes E.a₁
        have hfa3 : f (E⁄(C (V v))).a₃ = (E⁄(C (V v))).a₃ := f.commutes E.a₃
        have hτQ : Affine.Point.map (W' := E) f Q = Q := by
          rw [hQdef, Affine.Point.map_some]
          simp only [halfX, halfY, map_sub, map_add, map_mul, map_div₀, map_ofNat, hfx, hf1, hf2,
            hf3, hfa1, hfa3]
        have hτT := hfixe τ hτ₀ (P - Q) hT
        have hPQ : P = Q + (P - Q) := by abel
        rw [hPQ, map_add, hτQ, hτT]
      have hs₁0 : s₁ ^ 2 ∈ k₀ := hs₁ ▸ k₀.sub_mem hxk hke₁
      have hs₂0 : s₂ ^ 2 ∈ k₀ := hs₂ ▸ k₀.sub_mem hxk hke₂
      have hs₃0 : s₃ ^ 2 ∈ k₀ := hs₃ ▸ k₀.sub_mem hxk hke₃
      obtain ⟨c, hc, i₁, i₂, i₃, hcs⟩ :=
        sq_mem_triple h2Ω k₀ hs₁0 hs₂0 hs₃0 hjs (haj ▸ hjF a)
      have hexp : j (a : C K) = c ^ 2 * (x - e₁') ^ i₁ * (x - e₂') ^ i₂ * (x - e₃') ^ i₃ := by
        rw [haj, hcs, ← hs₁, ← hs₂, ← hs₃]
        ring
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact ha0' (by rw [hexp]; ring)
      have hp₁ : (x - e₁') ^ i₁ ≠ 0 := fun h ↦ ha0' (by rw [hexp, h]; ring)
      have hp₂ : (x - e₂') ^ i₂ ≠ 0 := fun h ↦ ha0' (by rw [hexp, h]; ring)
      have hp₃ : (x - e₃') ^ i₃ ≠ 0 := fun h ↦ ha0' (by rw [hexp, h]; ring)
      have hrad : ∀ (r : C (V v)) (i : ℕ), r ^ i ≠ 0 →
          (r ≠ 0 → ∃ c, (c = 1 ∨ c = y' ∨ c = y' / x) ∧ c ≠ 0 ∧ val r = val c ^ 2) →
          ∃ c ∈ k₀, c ≠ 0 ∧ val (r ^ i) = val c ^ 2 := by
        intro r i hri hr
        by_cases hi : i = 0
        · exact ⟨1, k₀.one_mem, one_ne_zero, by rw [hi, pow_zero, map_one, one_pow]⟩
        · obtain ⟨c, hcc, hc0, hvc⟩ := hr fun h ↦ hri (by rw [h, zero_pow hi])
          refine ⟨c ^ i, pow_mem ?_ i, pow_ne_zero i hc0, ?_⟩
          · rcases hcc with rfl | rfl | rfl
            · exact k₀.one_mem
            · exact hy'k
            · exact k₀.div_mem hy'k hxk
          · rw [map_pow, hvc, map_pow, ← pow_mul, ← pow_mul, mul_comm]
      have d21 : val (e₂' - e₁') = 1 := by rw [Valuation.map_sub_swap]; exact d12
      have d31 : val (e₃' - e₁') = 1 := by rw [Valuation.map_sub_swap]; exact d13
      have d32 : val (e₃' - e₂') = 1 := by rw [Valuation.map_sub_swap]; exact d23
      obtain ⟨c₁, hc₁, hc₁0, hv₁⟩ := hrad _ i₁ hp₁ fun h ↦
        val_radicand val hr₁ hr₂ hr₃ d12 d13 hy'2 h
      obtain ⟨c₂, hc₂, hc₂0, hv₂⟩ := hrad _ i₂ hp₂ fun h ↦
        val_radicand val hr₂ hr₁ hr₃ d21 d23 (hy'2.trans (by ring)) h
      obtain ⟨c₃, hc₃, hc₃0, hv₃⟩ := hrad _ i₃ hp₃ fun h ↦
        val_radicand val hr₃ hr₁ hr₂ d31 d32 (hy'2.trans (by ring)) h
      refine ⟨c * c₁ * c₂ * c₃, k₀.mul_mem (k₀.mul_mem (k₀.mul_mem hc hc₁) hc₂) hc₃,
        mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hc₁0) hc₂0) hc₃0, ?_⟩
      rw [hexp, map_mul, map_mul, map_mul, hv₁, hv₂, hv₃, map_pow, map_mul, map_mul, map_mul]
      simp only [mul_pow]
  obtain ⟨c, hc, hc0, hvc⟩ := main
  obtain ⟨b, hb0, hb⟩ := exists_global_same_valuation v A hA j F hc hc0
  refine two_dvd_valuation_of_sq w u hint hlt (Units.mk0 a ha0) (Units.mk0 b hb0) ?_
  change val (j (a : C K)) = val (j (b : C K)) ^ 2
  rw [hvc, hb]

/- ### Finiteness -/

/-- All two-torsion valued locally trivial cocycles vanish on the absolute Galois group of a
single finite extension: the two-division field with the square roots of representatives of
the finite Selmer group `F(S, 2)` adjoined. -/
theorem exists_common_splitting_field (E : Affine K) [E.IsElliptic] :
    ∃ N : IntermediateField K (C K), FiniteDimensional K N ∧
      ∀ d : locallyTrivialCocycles E, (∀ σ, 2 • d.val σ = 0) →
        ∀ σ ∈ N.fixingSubgroup, d.val σ = 0 := by
  have h2 : (2 : C K) ≠ 0 := two_ne_zero_of_algebra K
  obtain ⟨e₁, e₂, e₃, he⟩ := exists_twoDivRoots E (A := C K) h2
  have hΔ : (E⁄(C K)).Δ ≠ 0 := by
    rw [bc_Δ]
    exact (map_ne_zero _).mpr E.isUnit_Δ.ne_zero
  have h12 : e₁ ≠ e₂ := by
    rintro rfl
    apply hΔ
    rw [he.Δ_eq]
    ring
  have hnormal : Normal K (divField e₁ e₂ e₃) := divField_normal he
  have hgal : IsGalois K (divField e₁ e₂ e₃) := IsGalois.mk
  let S : Set (HeightOneSpectrum (𝓞 (divField e₁ e₂ e₃))) :=
    {w | ¬ GoodPrime E (divField e₁ e₂ e₃) w}
  have hS : S.Finite := finite_not_goodPrime E (divField e₁ e₂ e₃)
  let Sel := selmerGroup (R := 𝓞 (divField e₁ e₂ e₃)) (K := divField e₁ e₂ e₃) (S := S) (n := 2)
  have hfin : Finite Sel := finite_selmerGroup_of_numberField (divField e₁ e₂ e₃) S 2 hS
  let rep : Sel → (divField e₁ e₂ e₃)ˣ := fun m ↦ Quotient.out m.val
  have hrep : ∀ m : Sel, (QuotientGroup.mk (rep m) :
      (divField e₁ e₂ e₃)ˣ ⧸ (powMonoidHom 2 : (divField e₁ e₂ e₃)ˣ →* _).range) = m.val :=
    fun m ↦ QuotientGroup.out_eq' _
  have hroot : ∀ m : Sel, ∃ r : C K, r ^ 2 = (((rep m : (divField e₁ e₂ e₃)ˣ) :
      divField e₁ e₂ e₃) : C K) := fun m ↦ IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose r hr using hroot
  have hfinr : FiniteDimensional K (IntermediateField.adjoin K (Set.range r)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  refine ⟨divField e₁ e₂ e₃ ⊔ IntermediateField.adjoin K (Set.range r), inferInstance,
    fun d hd σ hσ ↦ ?_⟩
  by_contra hne
  have hσF : σ ∈ (divField e₁ e₂ e₃).fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone le_sup_left hσ
  obtain ⟨s, hs0, hs2, hσs, hfix⟩ := exists_descent_radical he h12 d hd σ hσF hne
  let a : divField e₁ e₂ e₃ := ⟨s ^ 2, hs2⟩
  have ha0 : a ≠ 0 := fun h ↦ hs0 (pow_eq_zero_iff two_ne_zero |>.mp (congrArg Subtype.val h))
  have hmem : (QuotientGroup.mk (Units.mk0 a ha0) :
      (divField e₁ e₂ e₃)ˣ ⧸ (powMonoidHom 2 : (divField e₁ e₂ e₃)ˣ →* _).range) ∈ Sel := by
    refine fun w hw ↦ ?_
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    exact_mod_cast radical_even he (divField e₁ e₂ e₃) mem_divField₁ mem_divField₂ mem_divField₃
      d hd a rfl ha0 hfix w (not_not.mp hw)
  have heq := hrep ⟨_, hmem⟩
  rw [QuotientGroup.eq] at heq
  obtain ⟨q, hq⟩ := heq
  set m : Sel := ⟨_, hmem⟩ with hm
  have hq' : ((q : divField e₁ e₂ e₃) : C K) ^ 2 * (((rep m : (divField e₁ e₂ e₃)ˣ) :
      divField e₁ e₂ e₃) : C K) = s ^ 2 := by
    have h1 := congrArg (fun t : (divField e₁ e₂ e₃)ˣ ↦ ((t : divField e₁ e₂ e₃) : C K)) hq
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0, IntermediateField.coe_pow, IntermediateField.coe_mul,
      IntermediateField.coe_inv] at h1
    have hne' : (((rep m : (divField e₁ e₂ e₃)ˣ) : divField e₁ e₂ e₃) : C K) ≠ 0 :=
      fun h ↦ Units.ne_zero (rep m) (Subtype.ext h)
    rw [h1]
    field_simp
    rfl
  have hsN : s ∈ divField e₁ e₂ e₃ ⊔ IntermediateField.adjoin K (Set.range r) := by
    have hrN : r m ∈ divField e₁ e₂ e₃ ⊔ IntermediateField.adjoin K (Set.range r) :=
      (le_sup_right : _ ≤ divField e₁ e₂ e₃ ⊔ _) (IntermediateField.subset_adjoin K _ ⟨m, rfl⟩)
    have hqN : ((q : divField e₁ e₂ e₃) : C K) ∈
        divField e₁ e₂ e₃ ⊔ IntermediateField.adjoin K (Set.range r) :=
      (le_sup_left : divField e₁ e₂ e₃ ≤ _) (q : divField e₁ e₂ e₃).property
    have hsq : s ^ 2 = (((q : divField e₁ e₂ e₃) : C K) * r m) ^ 2 := by
      rw [mul_pow, hr m, hq']
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
    · rw [h]
      exact mul_mem hqN hrN
    · rw [h]
      exact neg_mem (mul_mem hqN hrN)
  have hfixs : σ s = s := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ s hsN
  rw [hσs] at hfixs
  apply hs0
  have h2s : 2 * s = 0 := by linear_combination -hfixs
  exact (mul_eq_zero.mp h2s).resolve_left h2

end

end BSDResearch

end
/- ===== end BSD/ShaTwoDescentFinite.lean ===== -/

/- ===== begin DegreeOne.lean (local BSD library) ===== -/
section

/-
# Degree-one continuous cohomology in terms of inhomogeneous cocycles

Mathlib's `continuousCohomology 1 X` is the homology of the complex of homogeneous cochains
in `TopModuleCat`. This file unwinds it: every class is represented by a cycle `z`, and
`inhom X z : G → X`, `σ ↦ F(1)(σ)` is a continuous crossed homomorphism; the class of `z`
vanishes exactly when `inhom X z` is a principal crossed homomorphism `σ ↦ σ a - a`.
Restriction along a continuous group homomorphism is precomposition.
-/

open CategoryTheory Limits

namespace BSDResearch.ShaBridge

universe u v w

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private noncomputable def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

section Rep

open TopRep ContRepresentation ContinuousCohomology

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (X : TopRep k G)

theorem inv₀ (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

theorem inv₁ (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

/-- The inhomogeneous cocycle `σ ↦ F(1)(σ)` attached to a degree-one cycle. -/
noncomputable def inhom (z : cocycles X 1) : G → X :=
  fun σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ

variable {X}

theorem continuous_inhom (z : cocycles X 1) : Continuous (inhom X z) :=
  (((homogeneousCochains X).iCycles 1 z).1 1).continuous

theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact (sub_eq_zero.mp h2.symm)

/-- `inhom z` is a crossed homomorphism. -/
theorem inhom_mul (z : cocycles X 1) (σ τ : G) :
    inhom X z (σ * τ) = inhom X z σ + X.ρ σ (inhom X z τ) := by
  have h1 := cochain_eq z σ (σ * τ)
  have h2 := inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  show _ = _ + X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ)
  rw [h2]
  abel

theorem inhom_sub (z z' : cocycles X 1) (σ : G) :
    inhom X (z - z') σ = inhom X z σ - inhom X z' σ := by
  show ((homogeneousCochains X).iCycles 1 (z - z')).1 1 σ = _
  rw [map_sub]
  rfl

theorem inhom_zero (σ : G) : inhom X (0 : cocycles X 1) σ = 0 := by
  show ((homogeneousCochains X).iCycles 1 0).1 1 σ = _
  rw [map_zero]
  rfl

theorem inhom_nsmul (n : ℕ) (z : cocycles X 1) (σ : G) :
    inhom X (n • z) σ = n • inhom X z σ := by
  show ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ = _
  rw [map_nsmul]
  rfl

/-- A cycle whose class vanishes has a principal inhomogeneous cocycle. -/
theorem inhom_of_π_eq_zero (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, inhom X z σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact iCycles_toCycles _ 0 b
  have h2 := inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  show ((homogeneousCochains X).iCycles 1 z).1 1 σ = _
  rw [h1, h2]
  exact d₀_apply X b 1 σ

/-- A cycle with principal inhomogeneous cocycle has vanishing class. The degree-zero cochain
`σ ↦ σ a` is continuous because it equals `inhom z + a`. -/
theorem π_eq_zero_of_inhom (z : cocycles X 1) (a : X) (h : ∀ σ, inhom X z σ = X.ρ σ a - a) :
    π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show inhom X z σ + a = _
    rw [h σ]
    abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply iCycles_injective
    rw [iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [cochain_eq z x y, h, h]
    refine (d₀_apply X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact homologyπ_toCycles _ 0 b

theorem π_one_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective (homogeneousCochains X) 0 x

variable (φ : H →ₜ* G)

theorem map_π (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) =
      π (res (φ : H →* G) X) 1 (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) :=
  ConcreteCategory.congr_hom (π_map φ (𝟙 (res (φ : H →* G) X)) 1) z

/-- Restriction is precomposition on inhomogeneous cocycles. -/
theorem inhom_cocyclesMap (z : cocycles X 1) (τ : H) :
    inhom (res (φ : H →* G) X) (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) τ =
      inhom X z (φ τ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 (res (φ : H →* G) X))) 1) z
  show ((homogeneousCochains (res (φ : H →* G) X)).iCycles 1
    (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z)).1 1 τ = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show ((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ) = _
  rw [map_one]
  rfl

/-- If the restriction of the class of `z` along `φ` vanishes, then `inhom z ∘ φ` is principal. -/
theorem inhom_of_map_eq_zero (z : cocycles X 1)
    (h : ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0) :
    ∃ a : X, ∀ τ : H, inhom X z (φ τ) = X.ρ (φ τ) a - a := by
  rw [map_π] at h
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h
  exact ⟨a, fun τ ↦ (inhom_cocyclesMap φ z τ).symm.trans (ha τ)⟩

end Rep

end BSDResearch.ShaBridge

end
/- ===== end DegreeOne.lean ===== -/

/- ===== begin ShaBridge.lean (local BSD library) ===== -/
section

/-
# Injection of the registry Tate–Shafarevich group into the explicit cocycle quotient

`WeierstrassCurve.Affine.tateShafarevich` (registry, continuous cohomology) is mapped
injectively into `OMA.S_wp_birch_and_swinnerton_dyer_conjecture.sha` (explicit cocycles modulo
global coboundaries), compatibly with multiplication by natural numbers.
-/

open CategoryTheory WeierstrassCurve NumberField IsDedekindDomain ContinuousCohomology
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

namespace BSDResearch.ShaBridge

noncomputable section

/- ### Two embeddings of a normal algebraic extension differ by an automorphism -/

theorem exists_algEquiv_of_ringHom {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
    [Normal K L] (f g : L →+* M) (hfg : ∀ r : K, g (algebraMap K L r) = f (algebraMap K L r)) :
    ∃ ρ : L ≃ₐ[K] L, ∀ x, g x = f (ρ x) := by
  let _ : Algebra K M := (f.comp (algebraMap K L)).toAlgebra
  let f' : L →ₐ[K] M := { f with commutes' := fun _ ↦ rfl }
  let g' : L →ₐ[K] M := { g with commutes' := fun r ↦ hfg r }
  let e : L ≃ₐ[K] f'.fieldRange := AlgEquiv.ofInjectiveField f'
  have : Normal K f'.fieldRange := Normal.of_algEquiv e
  have hr : (g'.comp e.symm.toAlgHom).fieldRange = f'.fieldRange :=
    AlgHom.fieldRange_of_normal (E := f'.fieldRange) _
  have hmem (x : L) : g' x ∈ f'.range := by
    have h1 : g' x ∈ (g'.comp e.symm.toAlgHom).fieldRange := ⟨e x, by simp⟩
    rw [hr] at h1
    exact h1
  let ρ' : L →ₐ[K] L := e.symm.toAlgHom.comp
    ((g'.codRestrict f'.range hmem).comp (AlgHom.id K L))
  have hρ' (x : L) : f (ρ' x) = g x := by
    have h1 : e (ρ' x) = ⟨g' x, hmem x⟩ := e.apply_symm_apply ⟨g' x, hmem x⟩
    exact congrArg Subtype.val h1
  exact ⟨AlgEquiv.ofBijective ρ' (Algebra.IsAlgebraic.algHom_bijective ρ'), fun x ↦ (hρ' x).symm⟩

/- ### Conjugating a principal crossed homomorphism -/

theorem crossed_conj {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m)) (hone : ∀ m, act 1 m = m)
    (c : G → M) (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (t r s : G) (hrs : t * r = r * s) (Q : M) (hQ : c t = act t Q - Q) :
    c s = act s (act r⁻¹ (Q + c r)) - act r⁻¹ (Q + c r) := by
  have hs : s = r⁻¹ * (t * r) := by rw [hrs, inv_mul_cancel_left]
  have h1 : c 1 = 0 := by
    have := hc 1 1
    rw [mul_one, hone] at this
    exact left_eq_add.mp this
  have hinv : c r⁻¹ = -act r⁻¹ (c r) := by
    have := hc r⁻¹ r
    rw [inv_mul_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have h2 : act s (act r⁻¹ (Q + c r)) = act r⁻¹ (act t (Q + c r)) := by
    rw [← hmul, ← hmul, hs, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  rw [h2, hs, hc, hc, hinv, hQ]
  simp only [map_add, map_sub]
  abel

/- ### The restriction map of absolute Galois groups -/

universe u

/-- `Field.absoluteGaloisGroup.map f` is restriction along some embedding of algebraic closures
extending `f`. -/
theorem absoluteGaloisGroup_map_spec {K V : Type u} [Field K] [Field V] (f : K →+* V) :
    ∃ g₀ : AlgebraicClosure K →+* AlgebraicClosure V,
      (∀ r : K, g₀ (algebraMap K (AlgebraicClosure K) r) =
        algebraMap V (AlgebraicClosure V) (f r)) ∧
      ∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
        g₀ ((Field.absoluteGaloisGroup.map f τ).toAlgHom x) = τ.toAlgHom (g₀ x) := by
  let _ : Algebra K V := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure V) := g.toAlgebra
  refine ⟨g, fun r ↦ g.commutes r, fun τ x ↦ ?_⟩
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (AlgebraicClosure K) x

variable {K : Type u} [Field K] (E : Affine K)

/-- Degree-one cycles of the registry Galois representation, with universes pinned to those of
`WeierstrassCurve.Affine.tateShafarevich`. -/
abbrev Z1 : Type u := ContinuousCohomology.cocycles.{0, u, u} (Affine.galoisRepresentation E) 1

/-- The projection from cycles to `H¹`. -/
abbrev cls (z : Z1 E) : continuousCohomology.{0, u, u} 1 (Affine.galoisRepresentation E) :=
  ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1 z

/-- The explicit cocycle of a cycle. -/
abbrev coc (z : Z1 E) : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)) :=
  inhom.{0, u, u} (Affine.galoisRepresentation E) z

theorem cls_sub (z z' : Z1 E) : cls E (z - z') = cls E z - cls E z' :=
  map_sub (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1)) z z'

theorem cls_zero : cls E 0 = 0 :=
  map_zero (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1))

theorem cls_nsmul (n : ℕ) (z : Z1 E) : cls E (n • z) = n • cls E z :=
  map_nsmul (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1)) n z

/-- **Easy direction of the local condition.** If the class of `z` restricts to zero in
`H¹(G_V, E(K̄))`, then `inhom z` is locally trivial at `V` in the sense of the explicit
statement: a witness among global algebraic points is pushed into the local geometric points,
for *every* embedding `j` of algebraic closures. -/
theorem locallyTrivial_of_restriction (z : Z1 E) (V : Type u) [Field V] [Algebra K V]
    (h : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (cls E z) = 0) :
    locallyTrivial E (coc E z) V := by
  intro j
  obtain ⟨(Q : Affine.Point (E⁄(AlgebraicClosure K))), hQ⟩ := inhom_of_map_eq_zero (Field.absoluteGaloisGroup.map (algebraMap K V)) z h
  obtain ⟨g₀, hg₀K, hg₀⟩ := absoluteGaloisGroup_map_spec (algebraMap K V)
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_of_ringHom (K := K) g₀ j.toRingHom (fun r ↦ by
    rw [hg₀K]
    exact (j.commutes r).trans
      (IsScalarTower.algebraMap_apply K V (AlgebraicClosure V) r))
  let ρ' : Field.absoluteGaloisGroup K := ρ
  refine ⟨Affine.Point.map (W' := E) j
    (Affine.Point.map (W' := E) (ρ'⁻¹).toAlgHom (Q + coc E z ρ')), fun τ σ hτσ ↦ ?_⟩
  have hrs : Field.absoluteGaloisGroup.map (algebraMap K V) τ * ρ' = ρ' * σ := by
    apply AlgEquiv.ext
    intro x
    apply g₀.injective
    show g₀ ((Field.absoluteGaloisGroup.map (algebraMap K V) τ).toAlgHom (ρ x)) = g₀ (ρ (σ.toAlgHom x))
    rw [hg₀, ← hρ, ← hρ]
    exact hτσ x
  have key := crossed_conj (fun a : Field.absoluteGaloisGroup K ↦
      Affine.Point.map (W' := E) a.toAlgHom)
    (fun a b m ↦ (Affine.Point.map_map (W' := E) b.toAlgHom a.toAlgHom m).symm)
    (fun m ↦ Affine.Point.map_id' m)
    (coc E z) (fun a b ↦ inhom_mul z a b)
    (Field.absoluteGaloisGroup.map (algebraMap K V) τ) ρ' σ hrs Q (hQ τ)
  have hcomp : j.comp σ.toAlgHom = (τ.restrictScalars K).toAlgHom.comp j :=
    AlgHom.ext fun x ↦ (hτσ x).symm
  have e1 (R : Affine.Point (E⁄(AlgebraicClosure K))) :
      Affine.Point.map (W' := E) j (Affine.Point.map (W' := E) σ.toAlgHom R) =
        Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom
          (Affine.Point.map (W' := E) j R) := by
    rw [Affine.Point.map_map, Affine.Point.map_map, hcomp]
  rw [key, map_sub, e1]

theorem sub_coboundary (z z' : Z1 E) (h : cls E z = cls E z') :
    ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      coc E z σ - coc E z' σ = Affine.Point.map (W' := E) σ.toAlgHom P - P := by
  have h0 : cls E (z - z') = 0 := by rw [cls_sub, h, sub_self]
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h0
  exact ⟨a, fun σ ↦ (inhom_sub z z' σ).symm.trans (ha σ)⟩

theorem π_surjective (x : continuousCohomology.{0, u, u} 1 (Affine.galoisRepresentation E)) :
    ∃ z : Z1 E, cls E z = x :=
  π_one_surjective.{0, u, u} (Affine.galoisRepresentation E) x

variable [NumberField K]

/-- The explicit locally trivial cocycle of a cycle whose class is in the registry group. -/
def toCocycle (z : Z1 E) (hz : cls E z ∈ E.tateShafarevich) :
    locallyTrivialCocycles E := by
  refine ⟨coc E z, fun P ↦ ?_, fun σ τ ↦ inhom_mul z σ τ, fun v ↦ ?_, fun v ↦ ?_⟩
  · have : DiscreteTopology (Affine.galoisRepresentation E).V :=
      ⟨(Affine.galoisRepresentation E).hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
    exact (continuous_inhom z).isOpen_preimage {P} (isOpen_discrete _)
  · exact locallyTrivial_of_restriction E z _ ((mem_tateShafarevich _ _ _ _).mp hz.1 v)
  · exact locallyTrivial_of_restriction E z _ ((mem_tateShafarevich _ _ _ _).mp hz.2 v)

/-- **The comparison map** from the registry Tate–Shafarevich group to the explicit quotient. -/
def shaMap (x : E.tateShafarevich) : sha E :=
  Quot.mk _ (toCocycle E (π_surjective E x.1).choose
    ((π_surjective E x.1).choose_spec.symm ▸ x.2))

theorem shaMap_mk (z : Z1 E) (hz : cls E z ∈ E.tateShafarevich) :
    shaMap E ⟨cls E z, hz⟩ = Quot.mk _ (toCocycle E z hz) :=
  Quot.sound (sub_coboundary E _ _ (π_surjective E (cls E z)).choose_spec)

/-- **Injectivity.** If two registry classes have explicit cocycles differing by a global
coboundary `σ P - P`, they are equal in continuous cohomology. -/
theorem shaMap_injective : Function.Injective (shaMap E) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  obtain ⟨z, rfl⟩ := π_surjective E x
  obtain ⟨z', rfl⟩ := π_surjective E y
  rw [shaMap_mk, shaMap_mk] at h
  obtain ⟨P, hP⟩ := (sha_eq_iff _ _).mp h
  apply Subtype.ext
  have h0 : cls E (z - z') = 0 :=
    π_eq_zero_of_inhom _ P (fun σ ↦ (inhom_sub z z' σ).trans (hP σ))
  rw [cls_sub] at h0
  exact sub_eq_zero.mp h0

theorem shaMap_zero : shaMap E 0 = shaZero E := by
  have h1 : (0 : E.tateShafarevich) =
      ⟨cls E 0, by rw [cls_zero]; exact zero_mem _⟩ := Subtype.ext (cls_zero E).symm
  rw [h1, shaMap_mk]
  exact congrArg (Quot.mk _) (Subtype.ext (funext fun σ ↦ inhom_zero σ))

theorem shaMap_nsmul (n : ℕ) (x : E.tateShafarevich) :
    shaMap E (n • x) = shaMultiple n (shaMap E x) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨z, rfl⟩ := π_surjective E x
  have h1 : n • (⟨cls E z, hx⟩ : E.tateShafarevich) =
      ⟨cls E (n • z), by rw [cls_nsmul]; exact nsmul_mem hx n⟩ :=
    Subtype.ext (cls_nsmul E n z).symm
  rw [h1, shaMap_mk, shaMap_mk]
  exact congrArg (Quot.mk _) (Subtype.ext (funext fun σ ↦ inhom_nsmul n z σ))

end

end BSDResearch.ShaBridge

end
/- ===== end ShaBridge.lean ===== -/

/- ===== the end of the argument (written for this file) ===== -/
section

namespace BSDResearch

open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open TwoDescent
open scoped Classical

noncomputable section

/-- On a curve over an algebraically closed field of characteristic different from two whose
two-division polynomial has the three distinct roots `e₁ e₂ e₃`, every point is a double: take
square roots of the three `x - eᵢ`, fix the sign of one of them, and apply `exists_half`. -/
theorem exists_two_nsmul_eq {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {W : Affine Ω} [W.IsElliptic]
    {e₁ e₂ e₃ : Ω} (he : TwoDivRoots W e₁ e₂ e₃) (h2 : (2 : Ω) ≠ 0) (h12 : e₁ ≠ e₂)
    (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (P : W.Point) : ∃ Q : W.Point, 2 • Q = P := by
  cases P with
  | zero => exact ⟨0, smul_zero 2⟩
  | some x y h =>
    obtain ⟨s₁, hs₁⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₁) two_pos
    obtain ⟨s₂, hs₂⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₂) two_pos
    obtain ⟨s₃, hs₃⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₃) two_pos
    have heq := (he.equation_iff h2 x y).mp ((Affine.nonsingular_iff x y).mp h).1
    have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = (2 * (s₁ * s₂ * s₃)) ^ 2 := by
      rw [heq, ← hs₁, ← hs₂, ← hs₃]
      ring
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hy | hy
    · obtain ⟨hQ, hQ2⟩ := exists_half he h2 h12 h13 h23 h hs₁ hs₂ hs₃ hy
      exact ⟨_, hQ2⟩
    · have hs₁' : (-s₁) ^ 2 = x - e₁ := by rw [neg_sq, hs₁]
      obtain ⟨hQ, hQ2⟩ := exists_half he h2 h12 h13 h23 h hs₁' hs₂ hs₃ (by rw [hy]; ring)
      exact ⟨_, hQ2⟩

/-- The points killed by two form a finite set: the origin and at most one point over each
root of the two-division polynomial. -/
theorem finite_two_torsion {Ω : Type*} [Field Ω] {W : Affine Ω} {e₁ e₂ e₃ : Ω}
    (he : TwoDivRoots W e₁ e₂ e₃) (h2 : (2 : Ω) ≠ 0) : {P : W.Point | 2 • P = 0}.Finite := by
  have hsub (e : Ω) : {P : W.Point | ∃ y h, P = Affine.Point.some e y h ∧
      2 * y + W.a₁ * e + W.a₃ = 0}.Subsingleton := by
    rintro _ ⟨y, h, rfl, hy⟩ _ ⟨y', h', rfl, hy'⟩
    exact two_torsion_eq_of_x h2 hy hy'
  refine ((Set.finite_singleton (0 : W.Point)).union (((hsub e₁).finite.union
    (hsub e₂).finite).union (hsub e₃).finite)).subset fun P hP ↦ ?_
  rcases two_torsion_cases he h2 P hP with rfl | ⟨x, y, h, rfl, hx | hx | hx, hy⟩
  · exact Or.inl rfl
  · subst hx
    exact Or.inr (Or.inl (Or.inl ⟨y, h, rfl, hy⟩))
  · subst hx
    exact Or.inr (Or.inl (Or.inr ⟨y, h, rfl, hy⟩))
  · subst hx
    exact Or.inr (Or.inr ⟨y, h, rfl, hy⟩)

variable {K : Type*} [Field K] [NumberField K]

/-- **The classes of the explicit cocycle quotient killed by two form a finite set**, for every
elliptic curve over every number field.

Every such class has a representative with values in `E[2]` (halve the coboundary witness).
By `exists_common_splitting_field` all these representatives vanish on the fixing subgroup `H`
of one finite extension, so the cocycle identity makes each of them constant on the cosets of
`H`: it is a function from the finite coset space to the finite set `E[2]`. -/
theorem finite_shaMultiple_two (E : Affine K) [E.IsElliptic] :
    Finite {a : sha E // shaMultiple 2 a = shaZero E} := by
  have h2 : (2 : AlgebraicClosure K) ≠ 0 := two_ne_zero_of_algebra K
  obtain ⟨e₁, e₂, e₃, he⟩ := exists_twoDivRoots E (A := AlgebraicClosure K) h2
  have hΔ : (E⁄(AlgebraicClosure K)).Δ ≠ 0 := by
    rw [bc_Δ]
    exact (map_ne_zero _).mpr E.isUnit_Δ.ne_zero
  have h12 : e₁ ≠ e₂ := by
    rintro rfl
    apply hΔ
    rw [he.Δ_eq]
    ring
  have h13 : e₁ ≠ e₃ := by
    rintro rfl
    apply hΔ
    rw [he.Δ_eq]
    ring
  have h23 : e₂ ≠ e₃ := by
    rintro rfl
    apply hΔ
    rw [he.Δ_eq]
    ring
  obtain ⟨N, hN, hvanish⟩ := exists_common_splitting_field E
  have hfinQ : Finite (Field.absoluteGaloisGroup K ⧸ N.fixingSubgroup) :=
    Nat.finite_of_card_ne_zero (by
      change N.fixingSubgroup.index ≠ 0
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
      exact Module.finrank_pos.ne')
  have hfinT : Finite {P : Affine.Point (E⁄(AlgebraicClosure K)) // 2 • P = 0} :=
    Set.finite_coe_iff.mpr (finite_two_torsion he h2)
  -- the representatives with values in `E[2]` are determined by their values on one
  -- representative of each coset
  have hfinD : Finite {d : locallyTrivialCocycles E // ∀ σ, 2 • d.val σ = 0} := by
    refine Finite.of_injective (β := Field.absoluteGaloisGroup K ⧸ N.fixingSubgroup →
        {P : Affine.Point (E⁄(AlgebraicClosure K)) // 2 • P = 0})
      (fun d q ↦ ⟨d.val.val q.out, d.property q.out⟩) fun d d' hdd ↦ ?_
    have key (d : {d : locallyTrivialCocycles E // ∀ σ, 2 • d.val σ = 0})
        (σ : Field.absoluteGaloisGroup K) :
        d.val.val (QuotientGroup.mk σ : Field.absoluteGaloisGroup K ⧸ N.fixingSubgroup).out =
          d.val.val σ := by
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul N.fixingSubgroup σ
      have h := d.val.property.2.1 σ k.val
      rw [hvanish d.val d.property k.val k.property, map_zero, add_zero] at h
      exact (congrArg d.val.val hk).trans h
    apply Subtype.ext
    apply Subtype.ext
    funext σ
    rw [← key d σ, ← key d' σ]
    exact congrArg Subtype.val (congrFun hdd (QuotientGroup.mk σ))
  refine Set.finite_coe_iff.mpr ((Set.finite_range fun d : {d : locallyTrivialCocycles E //
    ∀ σ, 2 • d.val σ = 0} ↦ (Quot.mk _ d.val : sha E)).subset fun a ha ↦ ?_)
  -- every class killed by two has such a representative
  change shaMultiple 2 a = shaZero E at ha
  revert ha
  refine Quot.inductionOn a fun c ha ↦ ?_
  obtain ⟨P, hP⟩ := (sha_eq_iff (multipleCocycle 2 c) (zeroCocycle E)).mp ha
  obtain ⟨Q, rfl⟩ := exists_two_nsmul_eq he h2 h12 h13 h23 P
  refine ⟨⟨shiftCocycle c Q, fun σ ↦ ?_⟩, (sha_eq_iff _ _).mpr ⟨-Q, fun σ ↦ ?_⟩⟩
  · change 2 • (c.val σ - (_ - Q)) = 0
    have hp : 2 • c.val σ = Affine.Point.map (W' := E) σ.toAlgHom (2 • Q) - 2 • Q := by
      simpa [multipleCocycle, zeroCocycle] using hP σ
    simp only [nsmul_sub, hp, map_nsmul, sub_self]
  · change c.val σ - (_ - Q) - c.val σ = _
    rw [map_neg]
    abel

end

namespace ShaBridge

universe u

variable {K : Type u} [Field K] [NumberField K] (E : Affine K)

/-- The comparison map sends registry classes killed by `n` to explicit classes killed by `n`. -/
theorem shaMultiple_shaMap_of_nsmul {n : ℕ} (x : E.tateShafarevich) (hx : n • x = 0) :
    shaMultiple n (shaMap E x) = shaZero E := by
  rw [← shaMap_nsmul, hx, shaMap_zero]

/-- The injection of `n`-torsion: registry `Ш(E)[n]` into the explicit cocycle quotient's `[n]`. -/
noncomputable def torsionMap (n : ℕ) (x : {x : E.tateShafarevich // n • x = 0}) :
    {a : sha E // shaMultiple n a = shaZero E} :=
  ⟨shaMap E x.1, shaMultiple_shaMap_of_nsmul E x.1 x.2⟩

theorem torsionMap_injective (n : ℕ) : Function.Injective (torsionMap E n) :=
  fun _ _ h ↦ Subtype.ext (shaMap_injective E (congrArg Subtype.val h))

/-- **Finiteness transfer.** If the classes of the explicit locally trivial cocycle quotient
killed by `n` form a finite set, so do the classes of the registry Tate-Shafarevich group killed
by `n`. No hypothesis on `E` (not even that it is elliptic). -/
theorem finite_registry_torsion_of_explicit (n : ℕ)
    (h : Finite {a : sha E // shaMultiple n a = shaZero E}) :
    Finite {x : E.tateShafarevich // n • x = 0} :=
  Finite.of_injective (torsionMap E n) (torsionMap_injective E n)

end ShaBridge

end BSDResearch

end

/- Local points on the normalized congruent-number coverings. -/

namespace MonskyDescent

abbrev Row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
  ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0

def Extend {S : Finset ℕ} (u : S → ZMod 2) (i : ℕ) :=
  if h : i ∈ S then u ⟨i,h⟩ else 0

/-- Definitionally the domain of the surjection in the parent's H1. -/
abbrev Kernel (S : Finset ℕ) := {w : (S → ZMod 2) × (S → ZMod 2) //
  ∀ p : S, w.2 p = Row S (Extend w.1) p ∧ w.1 p = Row S (Extend w.2) p + w.2 p}

def Divisor (S : Finset ℕ) (x : ℕ → ZMod 2) : ℕ := ∏ p ∈ S, if x p = 1 then p else 1

private theorem sum_rows (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3)
    (x : ℕ → ZMod 2) :
    ∑ p ∈ S, Row S x p = ((S.card - 1 : ℕ) : ZMod 2) * ∑ p ∈ S, x p := by
  classical
  let a (q p : ℕ) : ZMod 2 := if jacobiSym q p = -1 then 1 else 0
  have flip (p q : ℕ) (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
      a q p + a p q = 1 := by
    obtain ⟨pp,hp8⟩ := hs p hp
    obtain ⟨pq,hq8⟩ := hs q hq
    have reci := jacobiSym.quadratic_reciprocity_three_mod_four
      (a := p) (b := q) (by omega) (by omega)
    have cop := (Nat.coprime_primes pp pq).mpr hne
    have hpm : (p : ℤ).gcd q = 1 := by simpa using cop.gcd_eq_one
    rcases jacobiSym.eq_one_or_neg_one hpm with h | h
    · have h' : jacobiSym q p = -1 := by omega
      simp [a,h,h']
    · have h' : jacobiSym q p = 1 := by omega
      simp [a,h,h']
  have expand (p : ℕ) : Row S x p =
      (∑ q ∈ S, a q p * x p) + ∑ q ∈ S, a q p * x q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by by_cases h : jacobiSym q p = -1 <;> simp [a,h]
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun p q ↦ a q p * x q),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_add_distrib, ← Finset.card_erase_of_mem hp, ← nsmul_eq_mul, ← Finset.sum_const]
  rw [← Finset.sum_erase_add _ _ hp]
  have dbl : ∀ t : ZMod 2, t + t = 0 := by decide
  simp only [dbl, add_zero]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← add_mul, flip p q hp (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq).symm, one_mul]

/-- Both supports have even cardinality, including when the indexing set is empty. -/
theorem kernel_parity (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3)
    (w : Kernel S) :
    ∑ p ∈ S, Extend w.val.1 p = 0 ∧ ∑ p ∈ S, Extend w.val.2 p = 0 := by
  let x := Extend w.val.1
  let y := Extend w.val.2
  let c : ZMod 2 := (S.card - 1 : ℕ)
  have eqs (p : ℕ) (hp : p ∈ S) : y p = Row S x p ∧ x p = Row S y p + y p := by
    simpa only [x,y,Extend,dif_pos hp] using w.property ⟨p,hp⟩
  have h : ∑ p ∈ S, y p = c * ∑ p ∈ S, x p :=
    (Finset.sum_congr rfl fun p hp ↦ (eqs p hp).1).trans (sum_rows S hs x)
  have k : ∑ p ∈ S, x p = c * (∑ p ∈ S, y p) + ∑ p ∈ S, y p := by
    calc
      _ = ∑ p ∈ S, (Row S y p + y p) := Finset.sum_congr rfl fun p hp ↦ (eqs p hp).2
      _ = _ := by rw [Finset.sum_add_distrib, sum_rows S hs y]
  exact (by decide : ∀ a b c : ZMod 2, b = c*a → a = c*b+b → a=0 ∧ b=0) _ _ c h k

private theorem divisor_mod (S : Finset ℕ) (hs : ∀ p ∈ S, p % 8 = 3) (x : ℕ → ZMod 2) :
    Divisor S x % 8 = if ∑ p ∈ S, x p = 0 then 1 else 3 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Divisor]
  | @insert p S hp ih =>
    have hg := ih (fun q hq ↦ hs q (Finset.mem_insert_of_mem hq))
    have hm := hs p (Finset.mem_insert_self p S)
    rw [Divisor, Finset.prod_insert hp, Nat.mul_mod, Finset.sum_insert hp]
    change _ * (Divisor S x % 8) % 8 = _
    rw [hg]
    have cases2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases cases2 (x p) with h | h <;> rcases cases2 (∑ q ∈ S, x q) with k | k <;>
      simp [h,k,hm] <;> decide

private theorem padic_square (d : ℕ) (hd : d % 8 = 1) : ∃ s : ℤ_[2], s^2 = d := by
  let F : Polynomial ℤ_[2] := Polynomial.X^2 - Polynomial.C (d : ℤ_[2])
  have ev (a : ℤ_[2]) : Polynomial.aeval a F = a^2 - d := by norm_num [F]
  have der : Polynomial.aeval (1 : ℤ_[2]) F.derivative = 2 := by norm_num [F]
  have decomp : d = 1 + 8*(d/8) := by omega
  have e : (1 : ℤ_[2])^2 - d = -(2^3 * ((d/8 : ℕ) : ℤ_[2])) := by
    conv_lhs => arg 2; rw [decomp]
    push_cast
    ring
  have norm2 : ‖(2 : ℤ_[2])‖ = (2:ℝ)⁻¹ := PadicInt.norm_p
  have small : ‖Polynomial.aeval (1 : ℤ_[2]) F‖ < ‖Polynomial.aeval (1 : ℤ_[2]) F.derivative‖^2 := by
    rw [der, ev, e, norm_neg, norm_mul, norm_pow, norm2]
    have := PadicInt.norm_le_one ((d/8 : ℕ) : ℤ_[2])
    linarith
  obtain ⟨s, H, _⟩ := hensels_lemma small
  exact ⟨s,sub_eq_zero.mp ((ev s).symm.trans H)⟩

/-- The two normalized covering equations, with d₃ represented by d₁d₂. -/
def Cover {F : Type*} [CommRing F] (n a b t u v z : F) : Prop :=
  a*u^2 + n*t^2 = a*b*z^2 ∧ b*v^2 - n*t^2 = a*b*z^2

/-- A projective point at t=0, z=1 exists at both exceptional places for
every vector in the actual Monsky kernel. The cover is defined over ℤ₂ at 2. -/
theorem kernel_at_two_and_infinity (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3)
    (w : Kernel S) :
    let n := ∏ p ∈ S, p
    let a := Divisor S (Extend w.val.1)
    let b := Divisor S (Extend w.val.2)
    (∃ u v : ℤ_[2], Cover (n : ℤ_[2]) a b 0 u v 1) ∧
    (∃ u v : ℝ, Cover (n : ℝ) a b 0 u v 1) := by
  intro n a b
  obtain ⟨hx,hy⟩ := kernel_parity S hs w
  obtain ⟨v,hv⟩ := padic_square a (by simpa [a,divisor_mod S (fun p hp ↦ (hs p hp).2),hx])
  obtain ⟨u,hu⟩ := padic_square b (by simpa [b,divisor_mod S (fun p hp ↦ (hs p hp).2),hy])
  constructor
  · exact ⟨u,v,by simp [Cover,hu,hv,mul_comm]⟩
  · exact ⟨Real.sqrt b, Real.sqrt a, by simp [Cover,Real.sq_sqrt,mul_comm]⟩

end MonskyDescent

/- Changing two signs in the explicit halving formula translates by the
two-torsion point at the root whose sign was retained. -/

namespace MonskyDescent
open WeierstrassCurve BSDResearch.TwoDescent
open scoped Classical
noncomputable section

/-- This identity holds in general Weierstrass coordinates, including
nonzero a₁ and a₃. No nonvanishing assumption on the individual radicals is needed. -/
theorem half_flip {F : Type*} [Field F] {W : Affine F} {e f g x a b c yt : F}
    (roots : TwoDivRoots W e f g) (htwo : (2 : F) ≠ 0) (hef : e ≠ f) (heg : e ≠ g)
    (ha : a^2 = x-e) (hb : b^2 = x-f) (hc : c^2 = x-g)
    (t : W.Nonsingular e yt) (ht : 2*yt + W.a₁*e + W.a₃ = 0)
    (q : W.Nonsingular (halfX x a b c) (halfY W x a b c))
    (q' : W.Nonsingular (halfX x a (-b) (-c)) (halfY W x a (-b) (-c))) :
    Affine.Point.some _ _ q + Affine.Point.some _ _ t = Affine.Point.some _ _ q' := by
  obtain rfl : e = x-a^2 := by linear_combination ha
  obtain rfl : f = x-b^2 := by linear_combination hb
  obtain rfl : g = x-c^2 := by linear_combination hc
  have hab : a+b ≠ 0 := by intro h; apply hef; rw [eq_neg_of_add_eq_zero_left h]; ring
  have hac : a+c ≠ 0 := by intro h; apply heg; rw [eq_neg_of_add_eq_zero_left h]; ring
  have diff : halfX x a b c - (x-a^2) = (a+b)*(a+c) := by unfold halfX; ring
  have ne : halfX x a b c ≠ x-a^2 := sub_ne_zero.mp (diff ▸ mul_ne_zero hab hac)
  obtain ⟨α,hα⟩ : ∃ α, W.a₁ = 2*α := ⟨W.a₁/2,by field_simp⟩
  obtain ⟨β,hβ⟩ : ∃ β, W.a₃ = 2*β := ⟨W.a₃/2,by field_simp⟩
  have hB := roots.b₂
  rw [WeierstrassCurve.b₂,hα] at hB
  have ha2 : W.a₂ = -(x-a^2 + (x-b^2) + (x-c^2)) - α^2 :=
    mul_left_cancel₀ (four_ne_zero_of_two htwo) (by linear_combination hB)
  rw [hα,hβ] at ht
  have hyt : yt = -(α*(x-a^2)+β) := mul_left_cancel₀ htwo (by linear_combination ht)
  have hy (r s : F) : halfY W x a r s =
      (a+r)*(a+s)*(r+s) - α*halfX x a r s - β := by
    rw [halfY,hα,hβ]
    field_simp
    ring
  have slope : W.slope (halfX x a b c) (x-a^2) (halfY W x a b c) yt = b+c-α := by
    rw [Affine.slope_of_X_ne ne,div_eq_iff (sub_ne_zero.mpr ne),hy,hyt,halfX]
    ring
  rw [Affine.Point.add_of_X_ne ne, Affine.Point.some.injEq]
  simp only [slope]
  simp only [Affine.addY,Affine.negAddY,Affine.negY,Affine.addX,hy,hα,hβ,ha2,halfX]
  constructor <;> ring

end
end MonskyDescent

/- The Kummer lift of a registered class and its two labelled quadratic radicals.
The labelling uses the order (n,-n,0) in the short congruent-number model. -/

namespace MonskyDescent

open WeierstrassCurve BSDResearch BSDResearch.TwoDescent BSDResearch.ShaBridge
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section

abbrev C (K : Type*) [Field K] := AlgebraicClosure K
abbrev G (K : Type*) [Field K] := Gal(C K/K)

def bit {K : Type*} [Field K] (r : C K) (σ : G K) : ZMod 2 := if σ r = r then 0 else 1

/-- A locally constant quadratic character is the sign of a radical. In the
nontrivial case subtract its conjugate from a moved element of the fixed field. -/
theorem radical_of_character {K : Type*} [Field K] [CharZero K] (χ : G K → ZMod 2)
    (hm : ∀ σ τ, χ (σ*τ) = χ σ + χ τ) (ho : IsOpen {σ | χ σ = 0}) :
    ∃ (a : K) (r : C K), r ≠ 0 ∧ r^2 = algebraMap K (C K) a ∧ bit r = χ := by
  letI : IsGalois K (C K) := IsGalois.mk
  have h1 : χ 1 = 0 := by have h := hm 1 1; simpa using h
  have inv (τ : G K) : χ τ⁻¹ = χ τ := by
    have h := hm τ⁻¹ τ
    rw [inv_mul_cancel,h1] at h
    exact (by decide : ∀ x y : ZMod 2, 0 = x+y → x=y) _ _ h
  by_cases zero : ∀ τ, χ τ = 0
  · exact ⟨1,1,one_ne_zero,by simp,funext fun τ ↦ by simp [bit,zero]⟩
  obtain ⟨σ, hσ⟩ := not_forall.mp zero
  let H : Subgroup (G K) := {
    carrier := {τ | χ τ = 0}
    mul_mem' := fun ha hb ↦ (hm _ _).trans (by rw [ha,hb,add_zero])
    one_mem' := h1
    inv_mem' := fun {τ} h ↦ (inv τ).trans h }
  have hc : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨H,H.isClosed_of_isOpen ho⟩ : ClosedSubgroup (G K))
  have hn : σ ∉ (IntermediateField.fixedField H).fixingSubgroup := by rw [hc]; exact hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hn
  push Not at hn
  obtain ⟨z,hz,hmoved⟩ := hn
  rw [IntermediateField.mem_fixedField_iff] at hz
  let r := z - σ z
  have hr : r ≠ 0 := sub_ne_zero.mpr hmoved.symm
  have fixed (τ : G K) (ht : χ τ = 0) : τ r = r := by
    have hconj : σ⁻¹ * τ * σ ∈ H := by
      change χ _ = 0
      rw [hm,hm,inv,ht,add_zero]
      exact (by decide : ∀ x : ZMod 2, x+x=0) _
    have hh := congrArg σ (hz _ hconj)
    have h' : τ (σ z) = σ z := by simpa [mul_assoc] using hh
    exact (map_sub τ z (σ z)).trans (by rw [hz τ ht,h'])
  have flip : σ r = -r := by
    have hmem : σ * σ ∈ H := (hm _ _).trans ((by decide : ∀ x : ZMod 2, x+x=0) _)
    have hh : σ (σ z) = z := hz _ hmem
    dsimp [r]
    rw [map_sub,hh]
    abel
  have moved (τ : G K) (ht : χ τ ≠ 0) : τ r = -r := by
    have same : χ σ + χ τ = 0 :=
      (by decide : ∀ x y : ZMod 2, x≠0 → y≠0 → x+y=0) _ _ hσ ht
    have hh := congrArg σ (fixed (σ⁻¹ * τ) (by rw [hm,inv,same]))
    simpa [flip] using hh
  have hf : ∀ τ : G K, τ (r^2) = r^2 := by
    intro τ
    by_cases ht : χ τ = 0
    · rw [map_pow,fixed τ ht]
    · rw [map_pow,moved τ ht,neg_sq]
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (r^2)).mpr hf
  refine ⟨a,r,hr,ha.symm,funext fun τ ↦ ?_⟩
  by_cases ht : χ τ = 0
  · simp [bit,fixed τ ht,ht]
  have ne : -r ≠ r := by intro h; apply hr; linear_combination -h/2
  have hχ := (by decide : ∀ x : ZMod 2, x≠0 → x=1) _ ht
  simp [bit,moved τ ht,ne,hχ]

/-- A registered class killed by two has an everywhere locally trivial
representative with values in the geometric two-torsion. -/
theorem torsion_representative {K : Type*} [Field K] [NumberField K] (E : Affine K) [E.IsElliptic]
    {e f g : C K} (he : TwoDivRoots (E⁄(C K)) e f g) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (X : E.tateShafarevich) (hX : 2 • X = 0) :
    ∃ d : locallyTrivialCocycles E, (Quot.mk _ d : sha E) = shaMap E X ∧ ∀ σ, 2 • d.val σ = 0 := by
  have hh := shaMultiple_shaMap_of_nsmul E X hX
  generalize ha : shaMap E X = a at hh ⊢
  revert hh
  refine Quot.inductionOn a fun c hc ↦ ?_
  obtain ⟨P,hP⟩ := (sha_eq_iff (multipleCocycle 2 c) (zeroCocycle E)).mp hc
  obtain ⟨Q,rfl⟩ := exists_two_nsmul_eq he (two_ne_zero_of_algebra K) hef heg hfg P
  refine ⟨shiftCocycle c Q,(sha_eq_iff _ _).mpr ⟨-Q,fun σ ↦ ?_⟩,fun σ ↦ ?_⟩
  · change c.val σ - (_ - Q) - c.val σ = _
    rw [map_neg]
    abel
  · change 2 • (c.val σ - (_ - Q)) = 0
    have hp : 2 • c.val σ = Affine.Point.map (W' := E) σ.toAlgHom (2 • Q) - 2 • Q := by
      simpa [multipleCocycle, zeroCocycle] using hP σ
    simp only [nsmul_sub,hp,map_nsmul,sub_self]

/-- A sign flip on the first radical contributes the point at the second
root; a sign flip on the second radical contributes the point at the first. -/
def decode {A : Type*} [AddCommGroup A] (T U : A) (b : ZMod 2 × ZMod 2) : A :=
  (if b.1 = 0 then 0 else U) + (if b.2 = 0 then 0 else T)

private theorem decode_add {A : Type*} [AddCommGroup A] {T U : A} (hT : 2 • T = 0)
    (hU : 2 • U = 0) (b c : ZMod 2 × ZMod 2) :
    decode T U (b+c) = decode T U b + decode T U c := by
  have lin (V : A) (hV : 2 • V = 0) (x y : ZMod 2) :
      (if x+y=0 then 0 else V) = (if x=0 then 0 else V) + (if y=0 then 0 else V) := by
    rw [two_nsmul] at hV
    have cases2 : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
    rcases cases2 x with rfl | rfl <;> rcases cases2 y with rfl | rfl <;> simp [hV, show (1+1 : ZMod 2)=0 by decide]
  simp only [decode,Prod.fst_add,Prod.snd_add,lin U hU,lin T hT]
  abel

private theorem decode_inj {A : Type*} [AddCommGroup A] {T U : A} (hT : T ≠ 0)
    (hU : U ≠ 0) (htu : T ≠ U) (h2 : 2 • U = 0) : Function.Injective (decode T U) := by
  have hsum : U + T ≠ 0 := by
    intro h
    apply htu
    exact (eq_neg_of_add_eq_zero_right h).trans (neg_eq_of_add_eq_zero_left (by simpa [two_nsmul] using h2))
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have cases2 : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;>
    rcases cases2 c with rfl|rfl <;> rcases cases2 d with rfl|rfl <;>
    simp_all [decode,Ne.symm hT,Ne.symm hU,Ne.symm htu,Ne.symm hsum]

/-- Given ordered base-field roots, the points above the first two are an ordered
basis of geometric two-torsion. -/
private theorem ordered_basis {F : Type*} [Field F] (W : Affine F) [W.IsElliptic]
    {e f g : F} (roots : TwoDivRoots W e f g) (h2 : (2:F) ≠ 0)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    ∃ (yt yu : F) (t : W.Nonsingular e yt) (u : W.Nonsingular f yu),
      let T := Affine.Point.some _ _ t
      let U := Affine.Point.some _ _ u
      2 • T = 0 ∧ 2 • U = 0 ∧ Function.Injective (decode T U) ∧
      ∀ P : W.Point, 2 • P = 0 → ∃ b, decode T U b = P := by
  obtain ⟨yt,t,hyt,ht⟩ := exists_two_torsion roots h2 (Or.inl rfl)
  obtain ⟨yu,u,hyu,hu⟩ := exists_two_torsion roots h2 (Or.inr (Or.inl rfl))
  let T := Affine.Point.some _ _ t
  let U := Affine.Point.some _ _ u
  have htu : T ≠ U := fun h ↦ hef (Affine.Point.some.inj h).1
  have ht0 : T ≠ 0 := Affine.Point.some_ne_zero _
  have hu0 : U ≠ 0 := Affine.Point.some_ne_zero _
  have inj := decode_inj ht0 hu0 htu hu
  refine ⟨yt,yu,t,u,ht,hu,inj,?_⟩
  have hsum : 2 • (U + T) = 0 := by rw [nsmul_add,ht,hu,zero_add]
  have H (a b : ZMod 2 × ZMod 2) (h : a ≠ b) : decode T U a ≠ decode T U b := fun eq ↦ h (inj eq)
  have hs0 : U + T ≠ 0 := by simpa [decode] using H (1,1) (0,0) (by decide)
  have hsT : U + T ≠ T := by simpa [decode] using H (1,1) (0,1) (by decide)
  have hsU : U + T ≠ U := by simpa [decode] using H (1,1) (1,0) (by decide)
  obtain h | ⟨z,y,v,hs,hz,hy⟩ := two_torsion_cases roots h2 _ hsum
  · exact (hs0 h).elim
  have zg : z = g := by
    rcases hz with rfl | rfl | h
    · exact (hsT (hs.trans (two_torsion_eq_of_x h2 hy hyt))).elim
    · exact (hsU (hs.trans (two_torsion_eq_of_x h2 hy hyu))).elim
    · exact h
  subst z
  intro P hP
  rcases two_torsion_cases roots h2 P hP with rfl | ⟨x,yp,hp,rfl,hx,hyp⟩
  · exact ⟨(0,0),by simp [decode]⟩
  rcases hx with rfl | rfl | rfl
  · exact ⟨(0,1), by simp only [decode,if_pos rfl,if_neg one_ne_zero,zero_add]; exact two_torsion_eq_of_x h2 hyt hyp⟩
  · exact ⟨(1,0), by simp only [decode,if_pos rfl,if_neg one_ne_zero,add_zero]; exact two_torsion_eq_of_x h2 hyu hyp⟩
  · exact ⟨(1,1), by simpa [decode,T,U] using hs.trans (two_torsion_eq_of_x h2 hy hyp)⟩

/-- For any ordered split roots, every registered Sha[2] class has a pair of
global radical coordinates. The decoded cocycle itself satisfies the local
coboundary conditions at every finite and infinite place. -/
theorem registered_radicals {K : Type*} [Field K] [NumberField K] (E : Affine K) [E.IsElliptic]
    (e f g : K) (roots : TwoDivRoots (E⁄(C K)) (algebraMap K (C K) e)
        (algebraMap K (C K) f) (algebraMap K (C K) g))
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    ∃ (yt yu : C K) (t : Affine.Nonsingular (E⁄(C K)) (algebraMap K (C K) e) yt)
      (u : Affine.Nonsingular (E⁄(C K)) (algebraMap K (C K) f) yu),
    ∀ X : E.tateShafarevich, 2 • X = 0 →
    ∃ (a b : K) (r s : C K) (d : locallyTrivialCocycles E),
      r ≠ 0 ∧ s ≠ 0 ∧ r^2 = algebraMap K (C K) a ∧ s^2 = algebraMap K (C K) b ∧
      (Quot.mk _ d : sha E) = shaMap E X ∧
      (∀ σ, d.val σ = decode (.some _ _ t) (.some _ _ u) (bit r σ, bit s σ)) ∧
      (∀ σ, 2 • d.val σ = 0) ∧ ∀ σ : G K, d.val σ = 0 → σ r = r ∧ σ s = s := by
  let ι := algebraMap K (C K)
  have h₁ := ι.injective.ne hef
  have h₂ := ι.injective.ne heg
  have h₃ := ι.injective.ne hfg
  have htwo : (2 : C K) ≠ 0 := two_ne_zero_of_algebra K
  obtain ⟨yt,yu,t,u,hT,hU,inj,onto⟩ := ordered_basis _ roots htwo h₁ h₂ h₃
  refine ⟨yt,yu,t,u,fun X hX ↦ ?_⟩
  obtain ⟨d,hclass,hd⟩ := torsion_representative E roots h₁ h₂ h₃ X hX
  let T := Affine.Point.some _ _ t
  let U := Affine.Point.some _ _ u
  let coords (P : Affine.Point (E⁄(C K))) : ZMod 2 × ZMod 2 :=
    if hp : 2 • P = 0 then (onto P hp).choose else 0
  let χ (σ : G K) := coords (d.val σ)
  have spec (σ : G K) : decode T U (χ σ) = d.val σ := by
    simpa only [χ,coords,dif_pos (hd σ)] using (onto _ (hd σ)).choose_spec
  have law (σ τ : G K) : χ (σ*τ) = χ σ + χ τ := by
    apply inj
    rw [decode_add hT hU,spec,spec,spec]
    exact (d.property.2.1 σ τ).trans (congrArg (d.val σ + ·) (torsion_fixed E roots htwo σ.toAlgHom (σ.commutes e) (σ.commutes f) (σ.commutes g) _ (hd τ)))
  have lc := (IsLocallyConstant.iff_isOpen_fiber.mpr d.property.1).comp coords
  obtain ⟨a,r,hr,hr2,hχ⟩ := radical_of_character (fun σ ↦ (χ σ).1)
    (fun σ τ ↦ congrArg Prod.fst (law σ τ)) ((lc.comp Prod.fst).isOpen_fiber 0)
  obtain ⟨b,s,hs,hs2,hψ⟩ := radical_of_character (fun σ ↦ (χ σ).2)
    (fun σ τ ↦ congrArg Prod.snd (law σ τ)) ((lc.comp Prod.snd).isOpen_fiber 0)
  refine ⟨a,b,r,s,d,hr,hs,hr2,hs2,hclass,(fun σ ↦ ?_),hd,fun σ hz ↦ ?_⟩
  · rw [hχ,hψ]; exact (spec σ).symm
  · have h0 : χ σ = (0,0) := inj ((spec σ).trans (hz.trans (by simp [decode])))
    have h0r : bit r σ = 0 := (congrFun hχ σ).trans (congrArg Prod.fst h0)
    have h0s : bit s σ = 0 := (congrFun hψ σ).trans (congrArg Prod.snd h0)
    simpa [bit] using And.intro h0r h0s

end
end MonskyDescent

/- Squareclass coordinates over the splitting field in the exact parent target. -/
namespace MonskyDescent
open WeierstrassCurve BSDResearch BSDResearch.ShaBridge BSDResearch.TwoDescent
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section

def Model (n : ℕ) : Affine ℚ := ⟨0,0,0,-(n : ℚ)^2,0⟩
def root (v : VariableChange ℚ) (x : ℚ) := (↑v.u⁻¹ : ℚ)^2 * (x-v.r)

theorem transformed_roots (v : VariableChange ℚ) (n : ℕ) :
    TwoDivRoots (v • Model n) (root v n) (root v (-(n:ℚ))) (root v 0) := by
  constructor <;> first | rw [variableChange_b₂] | rw [variableChange_b₄] | rw [variableChange_b₆]
  all_goals simp only [Model,root,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆] <;> ring

private theorem roots_baseChange {k F : Type*} [Field k] [Field F] [Algebra k F] {W : Affine k}
    {e f g : k} (h : TwoDivRoots W e f g) :
    TwoDivRoots (W⁄F) (algebraMap k F e) (algebraMap k F f) (algebraMap k F g) := by
  constructor
  · rw [bc_b₂,h.b₂]; simp only [map_neg,map_mul,map_add,map_ofNat]
  · rw [bc_b₄,h.b₄]; simp only [map_mul,map_add,map_ofNat]
  · rw [bc_b₆,h.b₆]; simp only [map_mul,map_neg,map_ofNat]

/-- Multiplying the radicand by a base-field square preserves its sign character. -/
theorem bit_eq_of_squareclass_eq {K : Type*} [Field K] [CharZero K]
    {a b : Kˣ} {r s : C K} (hr : r^2 = algebraMap K (C K) (a : K))
    (hs : s^2 = algebraMap K (C K) (b : K))
    (h : (QuotientGroup.mk a : Units.modPow K 2) = QuotientGroup.mk b) : bit r = bit s := by
  obtain ⟨u,hu⟩ := QuotientGroup.eq_iff_div_mem.mp h
  change u^2 = a/b at hu
  have hmul : a = u^2*b := div_eq_iff_eq_mul.mp hu.symm
  let c := algebraMap K (C K) (u : K)
  have hc : c ≠ 0 := (map_ne_zero _).mpr u.ne_zero
  have eq : r^2 = (c*s)^2 := by rw [hr,hmul,mul_pow,hs]; simp [c]
  funext σ
  have fixed : σ c = c := σ.commutes _
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with h | h <;> rw [h] <;>
    simp [bit,map_mul,fixed,hc]

/-- Realized pairs of squareclasses remember the registered Sha class uniquely.
The choices below give an injection of sets; they need not be additive. -/
theorem registered_squareclass_embedding {K : Type*} [Field K] [NumberField K]
    (E : Affine K) [E.IsElliptic] {e f g : K}
    (roots : TwoDivRoots (E⁄(C K)) (algebraMap K (C K) e)
        (algebraMap K (C K) f) (algebraMap K (C K) g))
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    Nonempty ({x : E.tateShafarevich // 2 • x = 0} ↪ (Units.modPow K 2 × Units.modPow K 2)) := by
  obtain ⟨yt,yu,t,u,allX⟩ := registered_radicals E e f g roots hef heg hfg
  let A := {x : E.tateShafarevich // 2 • x = 0}
  have lift (X : A) : ∃ (a b : Kˣ) (r s : C K) (d : locallyTrivialCocycles E),
      r^2 = algebraMap K (C K) (a:K) ∧ s^2 = algebraMap K (C K) (b:K) ∧
      (Quot.mk _ d : sha E) = shaMap E X.val ∧
      ∀ σ, d.val σ = decode (.some _ _ t) (.some _ _ u) (bit r σ, bit s σ) := by
    obtain ⟨a,b,r,s,d,hr,hs,ha,hb,hc,hh,_,_⟩ := allX X.val X.property
    have na : a ≠ 0 := fun h ↦ (pow_ne_zero 2 hr) (ha.trans (by rw [h,map_zero]))
    have nb : b ≠ 0 := fun h ↦ (pow_ne_zero 2 hs) (hb.trans (by rw [h,map_zero]))
    exact ⟨Units.mk0 a na,Units.mk0 b nb,r,s,d,ha,hb,hc,hh⟩
  choose a b r s d ha hb hc hh using lift
  refine ⟨⟨fun X ↦ (QuotientGroup.mk (a X),QuotientGroup.mk (b X)),fun X Y h ↦ ?_⟩⟩
  have hr := bit_eq_of_squareclass_eq (ha X) (ha Y) (congrArg Prod.fst h)
  have hs := bit_eq_of_squareclass_eq (hb X) (hb Y) (congrArg Prod.snd h)
  have hd : d X = d Y := Subtype.ext (funext fun σ ↦ by rw [hh,hh,hr,hs])
  apply Subtype.ext
  apply shaMap_injective E
  rw [← hc,← hc,hd]

/-- Specializes the squareclass embedding to every variable change, over the
splitting field and with the exact registered Sha used by H1. -/
theorem twist_squareclass_embedding (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3) (v : VariableChange ℚ)
    (E : Affine ℚ) [E.IsElliptic] (shape : E = v • Model (∏ p ∈ S, p)) :
    let K := E.twoTorsionPolynomial.toPoly.SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ _
    let A := (E.baseChange K).toAffine.tateShafarevich
    Nonempty ({x : A // 2 • x = 0} ↪ (Units.modPow K 2 × Units.modPow K 2)) := by
  let n := ∏ p ∈ S, p
  have hn : 0 < n := Finset.prod_pos fun p hp ↦ (hs p hp).1.pos
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  let K := E.twoTorsionPolynomial.toPoly.SplittingField
  letI : NumberField K := NumberField.of_module_finite ℚ _
  have roots : TwoDivRoots E (root v n) (root v (-(n:ℚ))) (root v 0) := shape ▸ transformed_roots v n
  have inj : Function.Injective (root v) := fun x y hh ↦ by
    have h := mul_left_cancel₀ (pow_ne_zero 2 v.u⁻¹.ne_zero) hh
    exact sub_left_inj.mp h
  apply registered_squareclass_embedding (E⁄K).toAffine (roots_baseChange (F := C K) (roots_baseChange (F := K) roots))
  · exact (algebraMap ℚ K).injective.ne (inj.ne (by linarith))
  · exact (algebraMap ℚ K).injective.ne (inj.ne (by linarith))
  · exact (algebraMap ℚ K).injective.ne (inj.ne (by linarith))

end
end MonskyDescent

/- Support of the two ordered radical squareclasses of a registered torsion class. -/
namespace MonskyDescent
open WeierstrassCurve BSDResearch BSDResearch.ShaBridge BSDResearch.TwoDescent
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section

abbrev Base (K : Type*) [Field K] := (⊥ : IntermediateField K (C K))

local instance baseFinite (K : Type*) [Field K] : FiniteDimensional K (Base K) :=
  (IntermediateField.botEquiv K (C K)).symm.toLinearEquiv.finiteDimensional

local instance baseNumberField (K : Type*) [Field K] [NumberField K] : NumberField (Base K) :=
  NumberField.of_module_finite K _

/-- The restricted squareclasses live over the original field, realized as
the bottom intermediate field of the chosen algebraic closure. -/
abbrev Restricted {K : Type*} [Field K] [NumberField K] (E : Affine K) :=
  selmerGroup (R := 𝓞 (Base K)) (K := Base K) (n := 2)
    (S := {w | ¬ GoodPrime E (Base K) w})

/-- Both coordinates of a single labelled cocycle are restricted at all good
primes simultaneously. Their signs reconstruct that very representative. -/
theorem registered_selmer_coordinates {K : Type*} [Field K] [NumberField K]
    (E : Affine K) [E.IsElliptic] {e f g : K}
    (roots : TwoDivRoots (E⁄(C K)) (algebraMap K (C K) e) (algebraMap K (C K) f)
      (algebraMap K (C K) g)) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    ∃ (yt yu : C K) (t : Affine.Nonsingular (E⁄(C K)) (algebraMap K (C K) e) yt)
      (u : Affine.Nonsingular (E⁄(C K)) (algebraMap K (C K) f) yu),
    ∀ X : E.tateShafarevich, 2 • X = 0 →
    ∃ (a b : (Base K)ˣ) (r s : C K) (d : locallyTrivialCocycles E),
      QuotientGroup.mk a ∈ Restricted E ∧ QuotientGroup.mk b ∈ Restricted E ∧
      r^2 = ((a : Base K) : C K) ∧ s^2 = ((b : Base K) : C K) ∧
      (Quot.mk _ d : sha E) = shaMap E X ∧
      ∀ σ, d.val σ = decode (.some _ _ t) (.some _ _ u) (bit r σ,bit s σ) := by
  obtain ⟨yt,yu,t,u,h⟩ := registered_radicals E e f g roots hef heg hfg
  refine ⟨yt,yu,t,u,fun X hX ↦ ?_⟩
  obtain ⟨a,b,r,s,d,hr,hs,ha,hb,hclass,rep,hd,fixes⟩ := h X hX
  have lift (z : C K) (v : K) (nz : z ≠ 0) (hz : z^2 = algebraMap K (C K) v)
      (fixed : ∀ τ : G K, d.val τ = 0 → τ z = z) :
      ∃ q : (Base K)ˣ, QuotientGroup.mk q ∈ Restricted E ∧ z^2 = ((q : Base K) : C K) := by
    let V := algebraMap K (Base K) v
    have hV : z^2 = (V : C K) := hz
    have nv : V ≠ 0 := fun hh ↦ pow_ne_zero 2 nz (hV.trans (by rw [hh]; rfl))
    refine ⟨Units.mk0 V nv,fun w hw ↦ ?_,hV⟩
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    exact_mod_cast radical_even roots (Base K) ((Base K).algebraMap_mem e)
      ((Base K).algebraMap_mem f) ((Base K).algebraMap_mem g) d hd V hV.symm nv
      (fun τ _ ↦ fixed τ) w (not_not.mp hw)
  obtain ⟨a',ha',hra⟩ := lift r a hr ha (fun τ hτ ↦ (fixes τ hτ).1)
  obtain ⟨b',hb',hsb⟩ := lift s b hs hb (fun τ hτ ↦ (fixes τ hτ).2)
  exact ⟨a',b',r,s,d,ha',hb',hra,hsb,hclass,rep⟩

/-- On the displayed short integral equation, every prime where 2 and n
are units passes the good-prime test. -/
theorem short_good {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (w : HeightOneSpectrum (𝓞 (Base K)))
    (h2 : w.valuation (Base K) (2 : Base K) = 1)
    (hn : w.valuation (Base K) (n : Base K) = 1) :
    GoodPrime ((Model n).baseChange K).toAffine (Base K) w := by
  let E := ((Model n).baseChange K).toAffine
  have b2 : E.b₂ / 4 = 0 := by simp [E,Model,WeierstrassCurve.b₂,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have b4 : E.b₄ / 2 = -(n:K)^2 := by
    simp [E,Model,WeierstrassCurve.b₄,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    ring
  have b6 : E.b₆ / 4 = 0 := by simp [E,Model,WeierstrassCurve.b₆,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have disc : E.Δ / 16 = (2:K)^2*(n:K)^6 := by
    simp [E,Model,WeierstrassCurve.baseChange,WeierstrassCurve.map,WeierstrassCurve.Δ,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  change GoodPrime E _ _
  unfold GoodPrime
  rw [b2,b4,b6,disc]
  simp [map_ofNat,h2,hn]

end
end MonskyDescent

/- Bad odd primes of normalized congruent-number two-coverings. -/
namespace MonskyDescent
open scoped Classical
noncomputable section

def sign (t : ZMod 2) : ℤ := if t = 0 then 1 else -1
private theorem sign_add : ∀ x y : ZMod 2, sign (x+y) = sign x * sign y := by decide

def Other (S : Finset ℕ) (x : ℕ → ZMod 2) := ∏ q ∈ S, if x q = 1 then 1 else q
private theorem factor (S : Finset ℕ) (x : ℕ → ZMod 2) :
    Divisor S x * Other S x = ∏ p ∈ S, p := by
  rw [Divisor,Other,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by by_cases h : x p=1 <;> simp [h]

/-- Reading a row as a single Legendre symbol. When p divides the selected
divisor, use its complementary divisor, so the local argument is always a unit. -/
theorem row_symbol (S : Finset ℕ) (hp : Nat.Prime p) (hS : ∀ q ∈ S, Nat.Prime q)
    (x : ℕ → ZMod 2) :
    jacobiSym (if x p = 0 then (Divisor S x : ℤ) else (Other S x : ℤ)) p = sign (Row S x p) := by
  classical
  have cases2 : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  induction S using Finset.induction_on with
  | empty => simp [Divisor,Other,Row,sign]
  | @insert q S hq ih =>
    have ih' := ih (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
    have hh : jacobiSym q p = 1 ∨ jacobiSym q p = -1 ∨ q = p := by
      by_cases heq : q=p
      · exact Or.inr (Or.inr heq)
      obtain h|h := jacobiSym.eq_one_or_neg_one (a := (q:ℤ)) (b := p) (by
        simpa using ((Nat.coprime_primes (hS q (Finset.mem_insert_self _ _)) hp).mpr heq).gcd_eq_one)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hd : Divisor (insert q S) x = (if x q = 1 then q else 1) * Divisor S x := by simp [Divisor,hq]
    have ho : Other (insert q S) x = (if x q = 1 then 1 else q) * Other S x := by simp [Other,hq]
    have rwrow : Row (insert q S) x p = (if jacobiSym q p = -1 then x p + x q else 0) + Row S x p := by simp [Row,hq]
    rw [hd,ho,rwrow,sign_add]
    rcases hh with hj | hj | heq
    all_goals
      rcases cases2 (x p) with hp0 | hp1
      all_goals rcases cases2 (x q) with hq0 | hq1
      all_goals simp_all [jacobiSym.mul_left,sign,show (1+1:ZMod 2)=0 by decide]

/-- Hensel lifting of a nonzero square residue at an odd prime. -/
private theorem padic_root {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (D : ℤ)
    (hs : jacobiSym D p = 1) : ∃ z : ℚ_[p], z^2 = D := by
  obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hs
  have hn : (D : ZMod p) ≠ 0 := by
    intro h
    have h0 := (legendreSym.eq_zero_iff p D).mpr h
    rw [jacobiSym.legendreSym.to_jacobiSym,hs] at h0
    exact one_ne_zero h0
  have hr0 : r ≠ 0 := by intro h; apply hn; simpa [h] using hr
  let a : ℤ_[p] := r.val
  let F : Polynomial ℤ_[p] := Polynomial.X^2 - Polynomial.C (D : ℤ_[p])
  have ev (z : ℤ_[p]) : Polynomial.aeval z F = z^2 - D := by simp [F]
  have der : Polynomial.aeval a F.derivative = 2*a := by simp [F,two_mul,add_mul]
  have hnorm : ‖a‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr
    (by intro h; apply hr0; simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h))
  have hn2 : ‖(2 : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff (n := 2) |>.mpr
    ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2)
  have small : ‖Polynomial.aeval a F‖ < ‖Polynomial.aeval a F.derivative‖^2 := by
    rw [der,norm_mul,hnorm,hn2,one_mul,one_pow,ev]
    have dvd : (p : ℤ) ∣ (r.val:ℤ)^2-D :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; simp [hr,sq])
    simpa [a] using (PadicInt.norm_intCast_lt_one_iff (p := p)).mpr dvd
  obtain ⟨z,hz,_⟩ := hensels_lemma small
  refine ⟨z,?_⟩
  exact congrArg (fun u : ℤ_[p] ↦ (u : ℚ_[p])) (sub_eq_zero.mp ((ev z).symm.trans hz))

private theorem int_supplements (p : ℕ) (h : p % 8 = 3) :
    jacobiSym (-1) p = -1 ∧ jacobiSym 2 p = -1 ∧ jacobiSym (-2) p = 1 := by
  have odd : Odd p := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_neg_one odd,jacobiSym.at_two odd,jacobiSym.at_neg_two odd,
    ZMod.χ₄_nat_three_mod_four (by omega), ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₈'_nat_eq_if_mod_eight,h]
  norm_num [show p%2=1 by omega]

/-- Every vector in the parent's kernel gives a point over ℚₚ at each p|n.
For bits (0,0), (0,1), (1,0), (1,1) the points lie above O, (n,0), (−n,0), (0,0). -/
theorem kernel_at_odd_factor (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3)
    (w : Kernel S) (p : ℕ) (hp : p ∈ S) :
    letI : Fact p.Prime := ⟨(hs p hp).1⟩
    let n := ∏ q ∈ S, q
    let a := Divisor S (Extend w.val.1)
    let b := Divisor S (Extend w.val.2)
    ∃ t u v z : ℚ_[p], (t = 1 ∨ z = 1) ∧ Cover (n : ℚ_[p]) a b t u v z := by
  letI : Fact p.Prime := ⟨(hs p hp).1⟩
  let x := Extend w.val.1
  let y := Extend w.val.2
  let a := Divisor S x
  let b := Divisor S y
  let A := Other S x
  let B := Other S y
  let n := ∏ q ∈ S, q
  have ha : (a:ℚ_[p])*A = n := by exact_mod_cast factor S x
  have hb : (b:ℚ_[p])*B = n := by exact_mod_cast factor S y
  have pos : 0 < n := Finset.prod_pos fun q hq ↦ (hs q hq).1.pos
  have nn : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast pos.ne'
  have na : (a : ℚ_[p]) ≠ 0 := fun h ↦ nn (ha.symm.trans (by rw [h,zero_mul]))
  have nb : (b : ℚ_[p]) ≠ 0 := fun h ↦ nn (hb.symm.trans (by rw [h,zero_mul]))
  have hx : y p = Row S x p := by simpa [x,y,Extend,hp] using (w.property ⟨p,hp⟩).1
  have hy : x p = Row S y p + y p := by simpa [x,y,Extend,hp] using (w.property ⟨p,hp⟩).2
  have hy' : Row S y p = x p + y p :=
    (by decide : ∀ a b c : ZMod 2, a=b+c → b=a+c) _ _ _ hy
  have sx := row_symbol S (hs p hp).1 (fun q hq ↦ (hs q hq).1) x
  have sy := row_symbol S (hs p hp).1 (fun q hq ↦ (hs q hq).1) y
  rw [← hx] at sx
  rw [hy'] at sy
  change jacobiSym (if x p = 0 then (a:ℤ) else A) p = _ at sx
  change jacobiSym (if y p = 0 then (b:ℤ) else B) p = _ at sy
  have h8 := (hs p hp).2
  have hn2 : p ≠ 2 := by omega
  obtain ⟨jneg,jtwo,jn2⟩ := int_supplements p h8
  have cases2 : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide
  change ∃ t u v z : ℚ_[p], (t=1 ∨ z=1) ∧ Cover (n:ℚ_[p]) a b t u v z
  rcases cases2 (x p) with i | i <;> rcases cases2 (y p) with j | j <;>
    simp [i,j,sign,show (1+1 : ZMod 2)=0 by decide] at sx sy
  · obtain ⟨u,hu⟩ := padic_root hn2 _ sy
    obtain ⟨v,hv⟩ := padic_root hn2 _ sx
    exact ⟨0,u,v,1,Or.inr rfl,by simp [Cover,hu,hv,mul_comm]⟩
  · obtain ⟨v,hv⟩ := padic_root hn2 (2*B) (by rw [jacobiSym.mul_left,jtwo,sy]; decide)
    obtain ⟨s,hz⟩ := padic_root hn2 ((B:ℤ)*a) (by rw [jacobiSym.mul_left,sy,sx]; decide)
    push_cast at hv hz
    refine ⟨1,0,v,s/a,Or.inl rfl,?_⟩
    have z : (a:ℚ_[p])*b*(s/a)^2 = n := by field_simp; rw [hz,← hb]; ring
    simp only [Cover,z,zero_pow,one_pow,mul_zero,zero_add,mul_one,hv]
    rw [← hb]
    constructor <;> ring
  · obtain ⟨u,hu⟩ := padic_root hn2 (-2*A) (by rw [jacobiSym.mul_left,jn2,sx]; decide)
    obtain ⟨s,hz⟩ := padic_root hn2 (-1*(A:ℤ)*b) (by rw [jacobiSym.mul_left,jacobiSym.mul_left,jneg,sx,sy]; decide)
    push_cast at hu hz
    refine ⟨1,u,0,s/b,Or.inl rfl,?_⟩
    have z : (a:ℚ_[p])*b*(s/b)^2 = -n := by field_simp; rw [hz,← ha]; ring
    simp only [Cover,z,zero_pow,one_pow,mul_zero,zero_sub,mul_one,hu]
    rw [← ha]
    constructor <;> ring
  · obtain ⟨u,hu⟩ := padic_root hn2 (-1*A) (by rw [jacobiSym.mul_left,jneg,sx]; decide)
    obtain ⟨v,hv⟩ := padic_root hn2 _ sy
    push_cast at hu hv
    refine ⟨1,u,v,0,Or.inl rfl,?_⟩
    simp only [Cover,zero_pow,one_pow,mul_zero,mul_one,hu,hv]
    exact ⟨by linear_combination -ha,by linear_combination hb⟩

end
end MonskyDescent

namespace MonskyDescent

/-- The two verified ends of H1, on its exact family and exact kernel. -/
theorem partial_descent (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3)
    (v : WeierstrassCurve.VariableChange ℚ) (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (shape : E = v • Model (∏ p ∈ S, p)) :
    let K := E.twoTorsionPolynomial.toPoly.SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ _
    let A := (E.baseChange K).toAffine.tateShafarevich
    Nonempty ({x : A // 2 • x = 0} ↪ (Units.modPow K 2 × Units.modPow K 2)) ∧
      ∀ w : Kernel S,
        let n := ∏ q ∈ S, q
        let a := Divisor S (Extend w.val.1)
        let b := Divisor S (Extend w.val.2)
        (∃ u v : ℤ_[2], Cover (n : ℤ_[2]) a b 0 u v 1) ∧
        (∃ u v : ℝ, Cover (n : ℝ) a b 0 u v 1) ∧
        ∀ (p : ℕ) (hp : p ∈ S), letI : Fact p.Prime := ⟨(hs p hp).1⟩
          ∃ t u v z : ℚ_[p], (t=1 ∨ z=1) ∧ Cover (n : ℚ_[p]) a b t u v z := by
  refine ⟨twist_squareclass_embedding S hs v E shape,fun w ↦ ?_⟩
  obtain ⟨dyadic,real⟩ := kernel_at_two_and_infinity S hs w
  exact ⟨dyadic,real,kernel_at_odd_factor S hs w⟩

end MonskyDescent

/- Labelled halves and global torsion translations for Monsky descent. -/
namespace MonskyNormalize
open MonskyDescent WeierstrassCurve BSDResearch BSDResearch.ShaBridge BSDResearch.TwoDescent
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
abbrev ι (K : Type*) [Field K] := algebraMap K (MonskyDescent.C K)
def act {F : Type*} [Neg F] (i : ZMod 2) (a : F) := if i = 0 then a else -a
theorem bit_action {a : MonskyDescent.C K} {d : K} (ha : a^2 = ι K d) (σ : MonskyDescent.G K) :
    σ a = act (bit a σ) a := by
  have h : (σ a)^2 = a^2 := by rw [← map_pow,ha]; exact σ.commutes d
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h | h
  · simp [bit,act,h]
  · by_cases k : σ a = a <;> simp [bit,act,k] <;> assumption

private theorem cases_bit (a : ZMod 2) : a=0 ∨ a=1 := (by decide : ∀ i : ZMod 2, i=0 ∨ i=1) a
theorem bit_mul {a b : MonskyDescent.C K} {A B : K} (ha : a^2 = ι K A) (hb : b^2 = ι K B)
    (na : a ≠ 0) (nb : b ≠ 0) (σ : MonskyDescent.G K) :
    bit (a*b) σ = bit a σ + bit b σ := by
  have hh := bit_action ha σ
  have hk := bit_action hb σ
  have nn : -(a*b) ≠ a*b := by intro h; apply mul_ne_zero na nb; linear_combination -h/2
  rcases cases_bit (bit a σ) with h|h <;> rcases cases_bit (bit b σ) with k|k <;>
    rw [h,k] <;> simp only [h,k,act,if_pos,if_neg,one_ne_zero] at hh hk <;>
    simp [bit,map_mul,hh,hk,nn] <;> decide

section
variable {F : Type*} [Field F] {W : Affine F} {e f g x a b c yt yu : F}
private theorem swap_roots (h : TwoDivRoots W e f g) : TwoDivRoots W f e g := by
  constructor <;> first | rw [h.b₂]; ring | rw [h.b₄]; ring | rw [h.b₆]; ring

private theorem flip_second (roots : TwoDivRoots W e f g) (h2 : (2:F) ≠ 0)
    (hef : e ≠ f) (hfg : f ≠ g)
    (ha : a^2 = x-e) (hb : b^2 = x-f) (hc : c^2 = x-g)
    (u : W.Nonsingular f yu) (hu : 2*yu + W.a₁*f + W.a₃ = 0)
    (q : W.Nonsingular (halfX x a b c) (halfY W x a b c))
    (q' : W.Nonsingular (halfX x (-a) b (-c)) (halfY W x (-a) b (-c))) :
    Affine.Point.some _ _ q + Affine.Point.some _ _ u = Affine.Point.some _ _ q' := by
  have sx (m n l : F) : halfX x m n l = halfX x n m l := by unfold halfX; ring
  have sy (m n l : F) : halfY W x m n l = halfY W x n m l := by unfold halfY; rw [sx m n l]; ring
  have q₁ := q
  have q₂ := q'
  rw [sx a b c,sy a b c] at q₁
  rw [sx (-a) b (-c),sy (-a) b (-c)] at q₂
  have h := half_flip (swap_roots roots) h2 hef.symm hfg hb ha hc u hu q₁ q₂
  rw [show Affine.Point.some _ _ q = Affine.Point.some _ _ q₁ by simp only [Affine.Point.some.injEq]; exact ⟨sx _ _ _,sy _ _ _⟩, h]
  simp only [Affine.Point.some.injEq]
  exact ⟨sx _ _ _,sy _ _ _⟩

end

variable {E : Affine K} [E.IsElliptic]
variable {e f g : K}
structure Frame (E : Affine K) (e f g : K) where
  roots : TwoDivRoots (E⁄(MonskyDescent.C K)) (ι K e) (ι K f) (ι K g)
  ef : e ≠ f
  eg : e ≠ g
  fg : f ≠ g
  yt : MonskyDescent.C K
  yu : MonskyDescent.C K
  t : Affine.Nonsingular (E⁄(MonskyDescent.C K)) (ι K e) yt
  u : Affine.Nonsingular (E⁄(MonskyDescent.C K)) (ι K f) yu
  ht : 2*yt + (E⁄(MonskyDescent.C K)).a₁*(ι K e) + (E⁄(MonskyDescent.C K)).a₃ = 0
  hu : 2*yu + (E⁄(MonskyDescent.C K)).a₁*(ι K f) + (E⁄(MonskyDescent.C K)).a₃ = 0

variable (B : Frame E e f g)
abbrev Frame.T := Affine.Point.some _ _ B.t
abbrev Frame.U := Affine.Point.some _ _ B.u

/-- The two independent even sign flips in the explicit half, including zero radicals. -/
theorem half_orbit {x y a b c : MonskyDescent.C K} (p : Affine.Nonsingular (E⁄(MonskyDescent.C K)) x y)
    (ha : a^2 = x-ι K e) (hb : b^2 = x-ι K f) (hc : c^2 = x-ι K g)
    (hy : 2*y+(E⁄(MonskyDescent.C K)).a₁*x+(E⁄(MonskyDescent.C K)).a₃ = 2*(a*b*c)) :
    ∃ Q : Affine.Point (E⁄(MonskyDescent.C K)), 2 • Q = Affine.Point.some _ _ p ∧ ∀ (i j : ZMod 2),
      ∃ h : Affine.Nonsingular (E⁄(MonskyDescent.C K)) (halfX x (act i a) (act j b) (act (i+j) c))
        (halfY (E⁄(MonskyDescent.C K)) x (act i a) (act j b) (act (i+j) c)),
        Q + decode B.T B.U (i,j) = Affine.Point.some _ _ h := by
  have h2 : (2 : MonskyDescent.C K) ≠ 0 := by norm_num
  have ef := (ι K).injective.ne B.ef
  have eg := (ι K).injective.ne B.eg
  have fg := (ι K).injective.ne B.fg
  have halves := @exists_half _ _ (E⁄(MonskyDescent.C K)) _ _ _ _ B.roots h2 ef eg fg x y p
  obtain ⟨q,hq⟩ := halves ha hb hc hy
  obtain ⟨qt,_⟩ := halves (s₁ := a) (s₂ := -b) (s₃ := -c) ha (by simpa using hb)
    (by simpa using hc) (by simpa using hy)
  obtain ⟨qu,_⟩ := halves (s₁ := -a) (s₂ := b) (s₃ := -c) (by simpa using ha) hb
    (by simpa using hc) (by simpa using hy)
  obtain ⟨qtu,_⟩ := halves (s₁ := -a) (s₂ := -b) (s₃ := c) (by simpa using ha)
    (by simpa using hb) hc (by simpa using hy)
  have ft := half_flip B.roots h2 ef eg ha hb hc B.t B.ht q qt
  have fu := flip_second B.roots h2 ef fg ha hb hc B.u B.hu q qu
  have ft' := half_flip B.roots h2 ef eg (a := -a) (b := b) (c := -c)
    (by simpa using ha) hb (by simpa using hc) B.t B.ht qu (by simpa using qtu)
  refine ⟨_,hq,fun i j ↦ ?_⟩
  rcases cases_bit i with rfl|rfl <;> rcases cases_bit j with rfl|rfl <;>
    simp only [act,decode,if_pos,if_false,one_ne_zero,zero_add,add_zero,show (1+1:ZMod 2)=0 by decide]
  · exact ⟨q,trivial⟩
  · exact ⟨qt,ft⟩
  · exact ⟨qu,fu⟩
  · refine ⟨qtu,?_⟩
    rw [← add_assoc,show Affine.Point.some _ _ q + B.U = _ from fu]
    simpa using ft'

/-- Galois action on a half with prescribed signs of the three radicals. -/
theorem half_boundary {x y a b c : MonskyDescent.C K} (p : Affine.Nonsingular (E⁄(MonskyDescent.C K)) x y)
    (hx : ∀ σ : MonskyDescent.G K, σ x = x)
    (ha : a^2 = x-ι K e) (hb : b^2 = x-ι K f) (hc : c^2 = x-ι K g)
    (hy : 2*y+(E⁄(MonskyDescent.C K)).a₁*x+(E⁄(MonskyDescent.C K)).a₃ = 2*(a*b*c))
    (i j : MonskyDescent.G K → ZMod 2)
    (hσ : ∀ σ : MonskyDescent.G K, σ a = act (i σ) a ∧ σ b = act (j σ) b ∧ σ c = act (i σ+j σ) c) :
    ∃ Q : Affine.Point (E⁄(MonskyDescent.C K)), 2 • Q = .some _ _ p ∧ ∀ σ : MonskyDescent.G K,
      Affine.Point.map (W' := E) σ.toAlgHom Q - Q = decode B.T B.U (i σ,j σ) := by
  obtain ⟨Q,hQ,orbit⟩ := half_orbit B p ha hb hc hy
  refine ⟨Q,hQ,fun σ ↦ ?_⟩
  obtain ⟨q₀,zero⟩ := orbit 0 0
  obtain ⟨q,H⟩ := orbit (i σ) (j σ)
  simp only [act,zero_add,if_pos,decode,add_zero] at zero
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm, H,zero,Affine.Point.map_some,Affine.Point.some.injEq]
  have h1 : σ ((E⁄(MonskyDescent.C K)).a₁) = (E⁄(MonskyDescent.C K)).a₁ := σ.commutes _
  have h3 : σ ((E⁄(MonskyDescent.C K)).a₃) = (E⁄(MonskyDescent.C K)).a₃ := σ.commutes _
  simp only [AlgEquiv.coe_toAlgHom,halfY,halfX,map_sub,map_add,map_mul,map_div₀,map_ofNat,
    h1,h3,hx σ,(hσ σ).1,(hσ σ).2.1,(hσ σ).2.2,and_self]

/-- Kummer coordinates at the first and third roots. Together these points
generate the rational two-torsion used for normalization. -/
theorem torsion_boundaries :
    (∃ (r s : MonskyDescent.C K) (Q : Affine.Point (E⁄(MonskyDescent.C K))), r^2 = ι K ((e-f)*(e-g)) ∧
      s^2 = ι K (e-f) ∧ 2 • Q = B.T ∧ ∀ σ : MonskyDescent.G K,
        Affine.Point.map (W' := E) σ.toAlgHom Q - Q = decode B.T B.U (bit r σ,bit s σ)) ∧
    (∃ (r s : MonskyDescent.C K) (Q : Affine.Point (E⁄(MonskyDescent.C K))) (y : MonskyDescent.C K) (p : Affine.Nonsingular (E⁄(MonskyDescent.C K)) (ι K g) y),
      r^2 = ι K (g-e) ∧ s^2 = ι K (g-f) ∧ 2 • Q = .some _ _ p ∧ ∀ σ : MonskyDescent.G K,
        Affine.Point.map (W' := E) σ.toAlgHom Q - Q = decode B.T B.U (bit r σ,bit s σ)) := by
  constructor
  · obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (ι K (e-f)) (n := 2) two_pos
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (ι K (e-g)) (n := 2) two_pos
    have nb : b ≠ 0 := fun h ↦ (map_ne_zero (ι K)).mpr (sub_ne_zero.mpr B.ef) (by simpa [h] using hb.symm)
    have nc : c ≠ 0 := fun h ↦ (map_ne_zero (ι K)).mpr (sub_ne_zero.mpr B.eg) (by simpa [h] using hc.symm)
    obtain ⟨Q,hQ,l⟩ := half_boundary B B.t (fun σ ↦ σ.commutes _) (a := 0) (by simp)
      (by simpa using hb) (by simpa using hc) (by simpa using B.ht) (bit (b*c)) (bit b) (fun σ ↦ by
        refine ⟨by simp [act],bit_action hb σ,?_⟩
        rw [bit_mul hb hc nb nc,show ∀ x y : ZMod 2, x+y+x=y by decide]
        exact bit_action hc σ)
    exact ⟨b*c,b,Q,by rw [mul_pow,hb,hc,map_mul],hb,hQ,l⟩
  · obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (ι K (g-e)) (n := 2) two_pos
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (ι K (g-f)) (n := 2) two_pos
    obtain ⟨y,p,hy,_⟩ := exists_two_torsion B.roots (by norm_num) (Or.inr (Or.inr rfl))
    obtain ⟨Q,hQ,l⟩ := half_boundary B p (fun σ ↦ σ.commutes _) (by simpa using ha)
      (by simpa using hb) (c := 0) (by simp) (by simpa using hy) (bit a) (bit b)
      (fun σ ↦ ⟨bit_action ha σ,bit_action hb σ,by simp [act]⟩)
    exact ⟨a,b,Q,y,p,ha,hb,hQ,l⟩

end
end MonskyNormalize

/- Squareclass representatives of the registered group and the two torsion translations. -/
namespace MonskyNormalize
open MonskyDescent WeierstrassCurve BSDResearch BSDResearch.ShaBridge BSDResearch.TwoDescent
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {E : Affine K} [E.IsElliptic] {e f g : K}
variable (B : Frame E e f g)

/-- A single pair of radicands, with the locally trivial representative and its global class. -/
def Rep (X : E.tateShafarevich) (a b : K) : Prop :=
  ∃ (r s : MonskyDescent.C K) (d : locallyTrivialCocycles E), r ≠ 0 ∧ s ≠ 0 ∧
    r^2 = ι K a ∧ s^2 = ι K b ∧ (Quot.mk _ d : sha E) = shaMap E X ∧
    ∀ σ, d.val σ = decode B.T B.U (bit r σ,bit s σ)

theorem frame_reps (E : Affine K) [E.IsElliptic] {e f g : K}
    (roots : TwoDivRoots (E⁄(MonskyDescent.C K)) (ι K e) (ι K f) (ι K g))
    (ef : e≠f) (eg : e≠g) (fg : f≠g) :
    ∃ B : Frame E e f g, ∀ X : E.tateShafarevich, 2 • X = 0 → ∃ a b, Rep B X a b := by
  obtain ⟨yt,yu,t,u,h⟩ := registered_radicals E e f g roots ef eg fg
  have zeroY {x y : MonskyDescent.C K} (p : Affine.Nonsingular (E⁄(MonskyDescent.C K)) x y)
      (hroot : x=ι K e ∨ x=ι K f) : 2*y+(E⁄(MonskyDescent.C K)).a₁*x+(E⁄(MonskyDescent.C K)).a₃ = 0 := by
    have he := (roots.equation_iff (by norm_num) x y).mp ((Affine.nonsingular_iff _ _).mp p).1
    rcases hroot with rfl|rfl <;> simpa using he
  refine ⟨⟨roots,ef,eg,fg,yt,yu,t,u,zeroY t (.inl rfl),zeroY u (.inr rfl)⟩,fun X hX ↦ ?_⟩
  obtain ⟨a,b,r,s,d,nr,ns,hr,hs,hc,dec,_,_⟩ := h X hX
  exact ⟨a,b,r,s,d,nr,ns,hr,hs,hc,dec⟩

theorem rep_separates {X Y : E.tateShafarevich} {a b : K}
    (h : Rep B X a b) (k : Rep B Y a b) : X = Y := by
  obtain ⟨r,s,d,nr,ns,hr,hs,hX,dx⟩ := h
  obtain ⟨r',s',d',_,_,hr',hs',hY,dy⟩ := k
  have eqbit {z z' : MonskyDescent.C K} (hz : z^2=z'^2) : bit z = bit z' := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hz with h|h <;> rw [h]
    funext σ
    simp [bit]
  have dd : d = d' := Subtype.ext (funext fun σ ↦ by
    rw [dx,dy,eqbit (hr.trans hr'.symm),eqbit (hs.trans hs'.symm)])
  exact shaMap_injective E (hX.symm.trans (dd ▸ hY))

theorem rep_scale {X : E.tateShafarevich} {a b : K} (h : Rep B X a b)
    (u v : K) (nu : u≠0) (nv : v≠0) : Rep B X (a*u^2) (b*v^2) := by
  obtain ⟨r,s,d,nr,ns,hr,hs,hX,dx⟩ := h
  have bit' (z : MonskyDescent.C K) (w : K) (nw : w ≠ 0) : bit (z*ι K w) = bit z := by
    funext σ
    simp [bit,map_mul,σ.commutes w,(map_ne_zero (ι K)).mpr nw]
  exact ⟨_,_,d,mul_ne_zero nr ((map_ne_zero (ι K)).mpr nu),mul_ne_zero ns ((map_ne_zero (ι K)).mpr nv),
    by rw [mul_pow,hr,map_mul,map_pow],by rw [mul_pow,hs,map_mul,map_pow],hX,by
      rw [bit' r u nu,bit' s v nv]; exact dx⟩

private theorem frame_double {x y : MonskyDescent.C K} (p : Affine.Nonsingular (E⁄(MonskyDescent.C K)) x y)
    (hy : 2*y+(E⁄(MonskyDescent.C K)).a₁*x+(E⁄(MonskyDescent.C K)).a₃=0) : 2 • Affine.Point.some _ _ p = 0 := by
  rw [two_nsmul]
  apply Affine.Point.add_of_Y_eq rfl
  rw [Affine.negY]
  linear_combination hy

private theorem decode_sum {A : Type*} [AddCommGroup A] {T U : A} (ht : 2 • T=0)
    (hu : 2 • U=0) (i j k l : ZMod 2) :
    decode T U (i+k,j+l) = decode T U (i,j) + decode T U (k,l) := by
  have lin (V : A) (hV : 2 • V = 0) (x y : ZMod 2) :
      (if x+y=0 then 0 else V) = (if x=0 then 0 else V) + (if y=0 then 0 else V) := by
    rw [two_nsmul] at hV
    have cases2 : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
    rcases cases2 x with rfl | rfl <;> rcases cases2 y with rfl | rfl <;>
      simp [hV, show (1+1 : ZMod 2)=0 by decide]
  simp only [decode,lin U hu,lin T ht]
  abel

private theorem rep_boundary {X : E.tateShafarevich} {a b A D : K} (h : Rep B X a b)
    {r s : MonskyDescent.C K} (hr : r^2=ι K A) (hs : s^2=ι K D) (na : A≠0) (nd : D≠0)
    (Q : Affine.Point (E⁄(MonskyDescent.C K))) (hq : ∀ σ : MonskyDescent.G K, Affine.Point.map (W' := E) σ.toAlgHom Q-Q =
       decode B.T B.U (bit r σ,bit s σ)) : Rep B X (a*A) (b*D) := by
  obtain ⟨m,n,d,nm,nn,hm,hn,hX,dx⟩ := h
  have nr : r ≠ 0 := fun h ↦ na ((ι K).injective (by simpa [h] using hr.symm))
  have ns : s ≠ 0 := fun h ↦ nd ((ι K).injective (by simpa [h] using hs.symm))
  let d' := shiftCocycle d (-Q)
  refine ⟨m*r,n*s,d',mul_ne_zero nm nr,mul_ne_zero nn ns,by rw [mul_pow,hm,hr,map_mul],
    by rw [mul_pow,hn,hs,map_mul],?_,fun σ ↦ ?_⟩
  · apply Eq.trans _ hX
    apply (sha_eq_iff _ _).mpr
    refine ⟨Q,fun σ ↦ ?_⟩
    change d.val σ - (_ - -Q) - d.val σ = _
    rw [map_neg]
    abel
  · rw [bit_mul hm hr nm nr σ,bit_mul hn hs nn ns σ,
        decode_sum (frame_double B.t B.ht) (frame_double B.u B.hu),← dx σ,← hq σ]
    change d.val σ - (_ - -Q) = _
    rw [map_neg]
    abel

/-- Translating by either generator changes the coordinates while preserving
the globally registered Sha class and all local trivializations. -/
theorem rep_translate {X : E.tateShafarevich} {a b : K} (h : Rep B X a b) :
    Rep B X (a*((e-f)*(e-g))) (b*(e-f)) ∧ Rep B X (a*(g-e)) (b*(g-f)) := by
  obtain ⟨⟨r,s,Q,hr,hs,_,hq⟩,⟨r',s',Q',_,_,hr',hs',_,hq'⟩⟩ := torsion_boundaries B
  exact ⟨rep_boundary B h hr hs (mul_ne_zero (sub_ne_zero.mpr B.ef) (sub_ne_zero.mpr B.eg))
    (sub_ne_zero.mpr B.ef) Q hq,rep_boundary B h hr' hs' (sub_ne_zero.mpr B.eg.symm)
    (sub_ne_zero.mpr B.fg.symm) Q' hq'⟩

end
end MonskyNormalize

/- Necessity of the Monsky rows from a nonzero projective local point. -/
namespace MonskyNormalize
open MonskyDescent
open scoped Classical
noncomputable section

def Sol {F : Type*} [Field F] (n a b : F) : Prop :=
  ∃ t u v z : F, (t≠0 ∨ u≠0 ∨ v≠0 ∨ z≠0) ∧ Cover n a b t u v z

theorem primitive {p : ℕ} [Fact p.Prime] {n a b : ℤ}
    (h : Sol (n:ℚ_[p]) a b) :
    ∃ t u v z : ℤ_[p], (t=1 ∨ u=1 ∨ v=1 ∨ z=1) ∧ Cover (n:ℤ_[p]) a b t u v z := by
  obtain ⟨t,u,v,z,non,H,J⟩ := h
  let S : Finset ℚ_[p] := {t,u,v,z}
  have mt : t∈S := by simp [S]
  have mu : u∈S := by simp [S]
  have mv : v∈S := by simp [S]
  have mz : z∈S := by simp [S]
  obtain ⟨d,hd,le⟩ := Finset.exists_max_image S norm ⟨t,mt⟩
  have nz : d≠0 := by
    intro h
    have zero (w) (hw : w∈S) : w=0 := norm_le_zero_iff.mp (by simpa [h] using le w hw)
    simp [zero t mt,zero u mu,zero v mv,zero z mz] at non
  let atD (w : ℚ_[p]) (hw : w∈S) : ℤ_[p] := ⟨w/d,by
    change ‖w/d‖ ≤ 1
    rw [norm_div,div_le_one (norm_pos_iff.mpr nz)]
    exact le w hw⟩
  refine ⟨atD t mt,atD u mu,atD v mv,atD z mz,?_,?_,?_⟩
  · simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact .inl (Subtype.ext (div_self nz))
    · exact .inr (.inl (Subtype.ext (div_self nz)))
    · exact .inr (.inr (.inl (Subtype.ext (div_self nz))))
    · exact .inr (.inr (.inr (Subtype.ext (div_self nz))))
  · apply Subtype.ext
    change (a:ℚ_[p])*(u/d)^2+n*(t/d)^2=a*b*(z/d)^2
    field_simp; exact H
  · apply Subtype.ext
    change (b:ℚ_[p])*(v/d)^2-n*(t/d)^2=a*b*(z/d)^2
    field_simp; simpa [mul_comm] using J

/-- When both coefficients are units at a prime exactly dividing n, both
are squares in the residue field. This uses both orders of reduction. -/
theorem unit_symbols {p : ℕ} [Fact p.Prime] (m a b : ℤ)
    (hm : (m : ZMod p) ≠ 0) (ha : (a : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0)
    (h : Sol ((p:ℚ_[p])*m) a b) : jacobiSym a p = 1 ∧ jacobiSym b p = 1 := by
  obtain ⟨t,u,v,z,non,h1,h2⟩ := primitive (n := (p:ℤ)*m) (a := a) (b := b) (by simpa using h)
  let R := (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  have hU : (R u)^2 = b*(R z)^2 := by
    apply mul_left_cancel₀ ha
    simpa [R,mul_assoc] using congrArg R h1
  have hV : (R v)^2 = a*(R z)^2 := by
    apply mul_left_cancel₀ hb
    simpa [R,mul_assoc,mul_left_comm,mul_comm] using congrArg R h2
  have nz : R z ≠ 0 := by
    intro hz
    have hu : R u=0 := by simpa [hz] using hU
    have hv : R v=0 := by simpa [hz] using hV
    have ht : t=1 := by
      rcases non with h|h|h|h
      · exact h
      all_goals simp_all [R]
    have dvd (w : ℤ_[p]) (hw : R w = 0) : (p:ℤ_[p]) ∣ w := by
      change w ∈ RingHom.ker PadicInt.toZMod at hw
      simpa only [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] using hw
    obtain ⟨U,hU'⟩ := dvd u hu
    obtain ⟨Z,hZ'⟩ := dvd z hz
    rw [ht,hU',hZ'] at h1
    push_cast at h1
    have eq : (m:ℤ_[p]) = p*(a*b*Z^2-a*U^2) := by
      apply mul_left_cancel₀ (show (p:ℤ_[p])≠0 by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
      linear_combination h1
    apply hm
    simpa [R] using congrArg R eq
  have symbol (k : ℤ) (nk : (k : ZMod p)≠0) (w : ZMod p) (hw : w^2=k*(R z)^2) :
      jacobiSym k p=1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_one_iff p nk]
    exact ⟨w/R z,by rw [← sq,div_pow,hw]; field_simp⟩
  exact ⟨symbol a ha _ hV,symbol b hb _ hU⟩

/-- Three projective coordinate substitutions move a cover to one with local
unit coefficients; A and B are the complementary divisors. -/
theorem sol_permute {F : Type*} [Field F] [CharZero F] {a A b B n : F}
    (na : a≠0) (nb : b≠0) (nn : n≠0) (fa : a*A=n) (fb : b*B=n) (h : Sol n a b) :
    Sol n (2*a) (2*B) ∧ Sol n (-2*A) (2*b) ∧ Sol n (-A) B := by
  obtain ⟨t,u,v,z,non,h1,h2⟩ := h
  have nA : A≠0 := fun k ↦ nn (by simpa [k] using fa.symm)
  have nB : B≠0 := fun k ↦ nn (by simpa [k] using fb.symm)
  constructor
  · refine ⟨u,A*t,b*z,b*v/(2*a),?_,?_,?_⟩
    · simp_all [mul_ne_zero_iff,div_ne_zero_iff]; tauto
    all_goals field_simp <;> grobner
  constructor
  · refine ⟨v,a*z,B*t,a*u/(2*b),?_,?_,?_⟩
    · simp_all [mul_ne_zero_iff,div_ne_zero_iff]; tauto
    all_goals field_simp
    all_goals grobner
  · refine ⟨z,v,u,t,by tauto,?_,?_⟩
    all_goals grobner

/-- Converse to the local-point construction, at an arbitrary odd factor. -/
theorem rows_of_local_point (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3)
    (x y : ℕ → ZMod 2) (p : ℕ) (hp : p ∈ S)
    (localPt : letI : Fact p.Prime := ⟨(hs p hp).1⟩
               Sol ((∏ q ∈ S, q : ℕ):ℚ_[p]) (Divisor S x) (Divisor S y)) :
    y p = Row S x p ∧ x p = Row S y p + y p := by
  letI : Fact p.Prime := ⟨(hs p hp).1⟩
  let n := ∏ q ∈ S, q
  let m := ∏ q ∈ S.erase p, q
  let a := Divisor S x
  let A := Other S x
  let b := Divisor S y
  let B := Other S y
  have prime := (hs p hp).1
  have h8 := (hs p hp).2
  have odd : Odd p := Nat.odd_iff.mpr (by omega)
  have j1 : jacobiSym (-1) p = -1 := by rw [jacobiSym.at_neg_one odd,ZMod.χ₄_nat_three_mod_four (by omega)]
  have j2 : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two odd,ZMod.χ₈_nat_eq_if_mod_eight,h8]; norm_num [show p%2=1 by omega]
  have j3 : jacobiSym (-2) p = 1 := by
    rw [jacobiSym.at_neg_two odd,ZMod.χ₈'_nat_eq_if_mod_eight,h8]; norm_num [show p%2=1 by omega]
  have fac (i : ℕ → ZMod 2) : Divisor S i * Other S i = n := by
    rw [Divisor,Other,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ ↦ by by_cases h : i q=1 <;> simp [h]
  have nm : p*m=n := Finset.mul_prod_erase S (fun q ↦ q) hp
  have notp (q) (hq : q∈S) (ne : q≠p) : (q:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ ne ((Nat.prime_dvd_prime_iff_eq prime (hs q hq).1).mp hd).symm
  have np : (m:ZMod p) ≠ 0 := by
    simp only [m,Nat.cast_prod,Finset.prod_ne_zero_iff]
    exact fun q hq ↦ notp q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
  have sel (i : ℕ → ZMod 2) : (if i p=0 then (Divisor S i:ZMod p) else Other S i)≠0 := by
    by_cases hi : i p=0
    · simp only [hi,if_true,Divisor,Nat.cast_prod,Finset.prod_ne_zero_iff]
      intro q hq
      split_ifs with h
      · exact notp q hq (by rintro rfl; simp [hi] at h)
      · simp
    · have hi' := (by decide : ∀ i : ZMod 2, i≠0 → i=1) _ hi
      simp only [hi,if_false,Other,Nat.cast_prod,Finset.prod_ne_zero_iff]
      intro q hq
      split_ifs with h
      · simp
      · exact notp q hq (by rintro rfl; exact h hi')
  have nn : (n:ℚ_[p])≠0 := by exact_mod_cast (Finset.prod_pos fun q hq ↦ (hs q hq).1.pos).ne'
  have fa : (a:ℚ_[p])*A=n := by exact_mod_cast fac x
  have fb : (b:ℚ_[p])*B=n := by exact_mod_cast fac y
  have perm := sol_permute (a := (a:ℚ_[p])) (b := (b:ℚ_[p]))
    (fun k ↦ nn (by simpa [k] using fa.symm)) (fun k ↦ nn (by simpa [k] using fb.symm)) nn fa fb localPt
  have unit (c d : ℤ) (nc : (c : ZMod p)≠0) (nd : (d : ZMod p)≠0)
      (h : Sol (n:ℚ_[p]) c d) : jacobiSym c p=1 ∧ jacobiSym d p=1 :=
    unit_symbols (m:ℤ) c d (by exact_mod_cast np) nc nd (by simpa only [← nm,Nat.cast_mul,Int.cast_natCast] using h)
  have ntwo : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p)≠0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro h
    have := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h
    omega
  have sx := row_symbol S prime (fun q hq ↦ (hs q hq).1) x
  have sy := row_symbol S prime (fun q hq ↦ (hs q hq).1) y
  change jacobiSym (if x p=0 then (a:ℤ) else A) p = _ at sx
  change jacobiSym (if y p=0 then (b:ℤ) else B) p = _ at sy
  have ux := sel x
  have uy := sel y
  change (if x p=0 then (a:ZMod p) else A)≠0 at ux
  change (if y p=0 then (b:ZMod p) else B)≠0 at uy
  have cases2 : ∀ i : ZMod 2, i=0 ∨ i=1 := by decide
  rcases cases2 (x p) with ix|ix <;> rcases cases2 (y p) with iy|iy <;>
    simp only [ix,iy,if_pos,one_ne_zero,if_false] at sx sy ux uy
  · obtain ⟨l,r⟩ := unit a b (by exact_mod_cast ux) (by exact_mod_cast uy) (by exact_mod_cast localPt)
    simp_all [sign]
  · obtain ⟨l,r⟩ := unit (2*a) (2*B) (by push_cast; exact mul_ne_zero ntwo ux)
      (by push_cast; exact mul_ne_zero ntwo uy) (by simpa using perm.1)
    rw [jacobiSym.mul_left,j2,sx] at l
    rw [jacobiSym.mul_left,j2,sy] at r
    rcases cases2 (Row S x p) with hx|hx <;> rcases cases2 (Row S y p) with hy|hy <;> simp_all [sign] <;> decide
  · obtain ⟨l,r⟩ := unit (-2*A) (2*b) (by push_cast; exact mul_ne_zero (neg_ne_zero.mpr ntwo) ux)
      (by push_cast; exact mul_ne_zero ntwo uy) (by simpa using perm.2.1)
    rw [jacobiSym.mul_left,j3,sx] at l
    rw [jacobiSym.mul_left,j2,sy] at r
    rcases cases2 (Row S x p) with hx|hx <;> rcases cases2 (Row S y p) with hy|hy <;> simp_all [sign] <;> decide
  · obtain ⟨l,r⟩ := unit (-1*A) B (by push_cast; simpa using ux)
      (by exact_mod_cast uy) (by simpa using perm.2.2)
    rw [jacobiSym.mul_left,j1,sx] at l
    rw [sy] at r
    rcases cases2 (Row S x p) with hx|hx <;> rcases cases2 (Row S y p) with hy|hy <;> simp_all [sign] <;> decide

end
end MonskyNormalize

/- Descent of the three normalized radical quotients to a locally trivializing field. -/
namespace MonskyNormalize
open MonskyDescent WeierstrassCurve BSDResearch BSDResearch.TwoDescent
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {E : Affine K} [E.IsElliptic] {e f g : K}
variable (B : Frame E e f g)
private theorem double_frame {x y : MonskyDescent.C K} (p : Affine.Nonsingular (E⁄(MonskyDescent.C K)) x y)
    (h : 2*y+(E⁄(MonskyDescent.C K)).a₁*x+(E⁄(MonskyDescent.C K)).a₃=0) : 2 • Affine.Point.some _ _ p = 0 := by
  rw [two_nsmul]
  apply Affine.Point.add_of_Y_eq rfl
  rw [Affine.negY]
  linear_combination h

private theorem decode_injective : Function.Injective (decode B.T B.U) := by
  have nt : B.T≠0 := Affine.Point.some_ne_zero _
  have nu : B.U≠0 := Affine.Point.some_ne_zero _
  have tu : B.T ≠ B.U := fun h ↦ B.ef ((ι K).injective (Affine.Point.some.inj h).1)
  have dbl := double_frame B.u B.hu
  rw [two_nsmul] at dbl
  have uns : B.U + B.T ≠ 0 := fun h ↦ tu ((eq_neg_of_add_eq_zero_right h).trans
    (neg_eq_of_add_eq_zero_left dbl))
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have cases2 : ∀ i : ZMod 2, i=0 ∨ i=1 := by decide
  rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;>
    rcases cases2 c with rfl|rfl <;> rcases cases2 d with rfl|rfl <;>
    simp_all [decode,Ne.symm nt,Ne.symm nu,Ne.symm tu,Ne.symm uns,Frame.T,Frame.U]

/-- Sign choices for a triple with fixed product, even when one radical is zero. -/
private theorem signs {F : Type*} [Field F] [CharZero F] (τ : F ≃+* F) {a b c : F}
    (ha : (τ a)^2=a^2) (hb : (τ b)^2=b^2) (hc : (τ c)^2=c^2)
    (hp : τ (a*b*c)=a*b*c) :
    ∃ i j : ZMod 2, τ a = act i a ∧ τ b = act j b ∧ τ c = act (i+j) c := by
  have dich (z : F) (h : (τ z)^2=z^2) := eq_or_eq_neg_of_sq_eq_sq _ _ h
  simp only [map_mul] at hp
  rcases dich a ha with h|h <;> rcases dich b hb with k|k <;> rcases dich c hc with l|l <;>
    rw [h,k,l] at hp
  all_goals first
    | exact ⟨0,0,h,k,l⟩
    | exact ⟨1,0,h,k,l⟩
    | exact ⟨0,1,h,k,l⟩
    | exact ⟨1,1,h,k,l⟩
    | have zero : a*b*c=0 := by linear_combination -hp/2
      rcases mul_eq_zero.mp zero with ab|rfl
      · rcases mul_eq_zero.mp ab with rfl|rfl
        all_goals first
          | (refine ⟨0,0,?_⟩; simp_all [act]; done)
          | (refine ⟨1,0,?_⟩; simp_all [act]; done)
          | (refine ⟨0,1,?_⟩; simp_all [act]; done)
          | (refine ⟨1,1,?_⟩; simp_all [act,show (1+1:ZMod 2)=0 by decide]; done)
      · first
          | (refine ⟨0,0,?_⟩; simp_all [act]; done)
          | (refine ⟨1,0,?_⟩; simp_all [act]; done)
          | (refine ⟨0,1,?_⟩; simp_all [act]; done)
          | (refine ⟨1,1,?_⟩; simp_all [act,show (1+1:ZMod 2)=0 by decide]; done)

private theorem act_div {F : Type*} [Field F] (i : ZMod 2) (x y : F) :
    act i x / act i y = x/y := by by_cases h : i=0 <;> simp [act,h]

private theorem act_prod {F : Type*} [Field F] (i j : ZMod 2) (x y : F) :
    act i x * act j y = act (i+j) (x*y) := by
  have cases2 : ∀ i : ZMod 2, i=0 ∨ i=1 := by decide
  rcases cases2 i with rfl|rfl <;> rcases cases2 j with rfl|rfl <;>
    simp [act,show (1+1:ZMod 2)=0 by decide]

/-- An explicit local coboundary produces simultaneous quadratic equations,
including torsion points of the curve and the point at infinity. -/
theorem local_equations {a b : K} {r s : MonskyDescent.C K}
    (nr : r≠0) (ns : s≠0) (hr : r^2=ι K a) (hs : s^2=ι K b)
    (P : Affine.Point (E⁄(MonskyDescent.C K))) (bound : ∀ σ : MonskyDescent.G K, Affine.Point.map (W' := E) σ.toAlgHom P-P =
      decode B.T B.U (bit r σ,bit s σ)) :
    (∃ u v : K, a*u^2=1 ∧ b*v^2=1) ∨
      ∃ x u v z : K, a*u^2=x-e ∧ b*v^2=x-f ∧ a*b*z^2=x-g := by
  letI : IsGalois K (MonskyDescent.C K) := IsGalois.mk
  have tors (σ : MonskyDescent.G K) := torsion_fixed E B.roots (by norm_num) σ.toAlgHom
    (σ.commutes e) (σ.commutes f) (σ.commutes g)
  have fixed (σ : MonskyDescent.G K) : Affine.Point.map (W' := E) σ.toAlgHom (2 • P) = 2 • P := by
    have kill : 2 • decode B.T B.U (bit r σ,bit s σ) = 0 := by
      simp only [decode,nsmul_add]
      split_ifs <;> simp [Frame.T,Frame.U,double_frame B.t B.ht,double_frame B.u B.hu]
    rw [← bound,nsmul_sub,← map_nsmul] at kill
    exact sub_eq_zero.mp kill
  have descend (z : MonskyDescent.C K) (h : ∀ σ : MonskyDescent.G K, σ z=z) := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr h
  generalize hD : 2 • P = D
  cases D with
  | zero =>
    left
    have bits (σ : MonskyDescent.G K) : (bit r σ,bit s σ) = (0,0) := decode_injective B (by
      rw [← bound,tors σ P hD,sub_self]; simp [decode])
    obtain ⟨u,hu⟩ := descend r fun σ ↦ by have := congrArg Prod.fst (bits σ); simpa [bit] using this
    obtain ⟨v,hv⟩ := descend s fun σ ↦ by have := congrArg Prod.snd (bits σ); simpa [bit] using this
    refine ⟨u⁻¹,v⁻¹,(ι K).injective ?_,(ι K).injective ?_⟩ <;>
      simp only [map_mul,map_pow,map_inv₀,map_one,← hr,← hs,hu,hv] <;> field_simp
  | some X Y point =>
    right
    have fix (σ : MonskyDescent.G K) : σ X=X ∧ σ Y=Y := Affine.Point.some.inj (hD ▸ fixed σ)
    obtain ⟨x,hx⟩ := descend X fun σ ↦ (fix σ).1
    obtain ⟨A,hA⟩ := IsAlgClosed.exists_pow_nat_eq (X-ι K e) (n:=2) two_pos
    obtain ⟨D,hB⟩ := IsAlgClosed.exists_pow_nat_eq (X-ι K f) (n:=2) two_pos
    obtain ⟨Z,hZ⟩ := IsAlgClosed.exists_pow_nat_eq (X-ι K g) (n:=2) two_pos
    let y := 2*Y+(E⁄(MonskyDescent.C K)).a₁*X+(E⁄(MonskyDescent.C K)).a₃
    have eq := (B.roots.equation_iff (by norm_num) X Y).mp ((Affine.nonsingular_iff _ _).mp point).1
    have eq' : y^2=(2*(A*D*Z))^2 := by dsimp [y]; rw [eq,← hA,← hB,← hZ]; ring
    obtain ⟨Z,hZ,hy⟩ : ∃ c : MonskyDescent.C K, c^2=X-ι K g ∧ y=2*(A*D*c) := by
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq' with h|h
      · exact ⟨Z,hZ,h⟩
      · exact ⟨-Z,by simpa using hZ,by rw [h]; ring⟩
    have chooseSigns (σ : MonskyDescent.G K) : ∃ i j : ZMod 2,
        σ A=act i A ∧ σ D=act j D ∧ σ Z=act (i+j) Z := by
      apply signs σ.toRingEquiv
      all_goals change _ = _
      · change (σ A)^2=_; rw [← map_pow,hA,map_sub,(fix σ).1,σ.commutes]
      · change (σ D)^2=_; rw [← map_pow,hB,map_sub,(fix σ).1,σ.commutes]
      · change (σ Z)^2=_; rw [← map_pow,hZ,map_sub,(fix σ).1,σ.commutes]
      · have fy : σ y=y := by
          simp only [y,map_add,map_mul,map_ofNat,(fix σ).1,(fix σ).2,
            show σ ((E⁄(MonskyDescent.C K)).a₁)=(E⁄(MonskyDescent.C K)).a₁ from σ.commutes E.a₁,show σ ((E⁄(MonskyDescent.C K)).a₃)=(E⁄(MonskyDescent.C K)).a₃ from σ.commutes E.a₃]
        rw [hy,map_mul,map_ofNat] at fy
        exact mul_left_cancel₀ (by norm_num : (2:MonskyDescent.C K)≠0) fy
    choose i j hσ using chooseSigns
    obtain ⟨Q,hQ,hc⟩ := half_boundary B point (fun σ ↦ (fix σ).1) hA hB hZ hy i j hσ
    have equalSigns (σ : MonskyDescent.G K) : (bit r σ,bit s σ)=(i σ,j σ) := by
      apply decode_injective B
      rw [← bound,← hc]
      have same := tors σ (P-Q) (by rw [nsmul_sub,hD,hQ,sub_self])
      rw [map_sub] at same
      abel_nf at same ⊢
      linear_combination (norm := abel) same
    have qa (σ : MonskyDescent.G K) : σ (A/r)=A/r := by
      rw [map_div₀,(hσ σ).1,bit_action hr σ,show bit r σ = i σ from congrArg Prod.fst (equalSigns σ)]
      exact act_div _ _ _
    have qb (σ : MonskyDescent.G K) : σ (D/s)=D/s := by
      rw [map_div₀,(hσ σ).2.1,bit_action hs σ,show bit s σ = j σ from congrArg Prod.snd (equalSigns σ)]
      exact act_div _ _ _
    have qz (σ : MonskyDescent.G K) : σ (Z/(r*s))=Z/(r*s) := by
      rw [map_div₀,map_mul,(hσ σ).2.2,bit_action hr σ,bit_action hs σ,act_prod,
        show bit r σ = i σ from congrArg Prod.fst (equalSigns σ),show bit s σ = j σ from congrArg Prod.snd (equalSigns σ)]
      exact act_div _ _ _
    obtain ⟨u,hu⟩ := descend _ qa
    obtain ⟨v,hv⟩ := descend _ qb
    obtain ⟨z,hz⟩ := descend _ qz
    exact ⟨x,u,v,z,(ι K).injective (by rw [map_mul,map_pow,map_sub,hx,hu,← hr,← hA]; field_simp),
      (ι K).injective (by rw [map_mul,map_pow,map_sub,hx,hv,← hs,← hB]; field_simp),
      (ι K).injective (by rw [map_mul,map_mul,map_pow,map_sub,hx,hz,← hr,← hs,← hZ]; field_simp)⟩

end
end MonskyNormalize

/- Transport of a registered representative to its local equations. -/
namespace MonskyNormalize
open MonskyDescent WeierstrassCurve BSDResearch BSDResearch.TwoDescent
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {E : Affine K} [E.IsElliptic] {e f g : K}
variable (B : Frame E e f g) (V : Type*) [Field V] [Algebra K V]

/-- Transporting the frame and comparing the restricted Galois characters uses
an embedding of algebraic closures. No inverse to the Sha bridge is needed. -/
theorem rep_at_place {X : E.tateShafarevich} {a b : K} (rep : Rep B X a b)
    (place : ∀ d : locallyTrivialCocycles E, locallyTrivial E d.val V) :
    let k := algebraMap K V
    (∃ u v : V, k a*u^2=1 ∧ k b*v^2=1) ∨
      ∃ x u v z : V, k a*u^2=x-k e ∧ k b*v^2=x-k f ∧ k a*k b*z^2=x-k g := by
  letI : CharZero V := charZero_of_injective_algebraMap (algebraMap K V).injective
  let k := algebraMap K V
  let j : MonskyDescent.C K →ₐ[K] MonskyDescent.C V := IsAlgClosed.lift
  have comm (q : K) : j (ι K q) = ι V (k q) := j.commutes q
  let EV := (E⁄V).toAffine
  have roots : TwoDivRoots (EV⁄(MonskyDescent.C V)) (ι V (k e)) (ι V (k f)) (ι V (k g)) := by
    rw [← comm,← comm,← comm]
    exact twoDivRoots_map E j B.roots
  have tt : Affine.Nonsingular (EV⁄(MonskyDescent.C V)) (ι V (k e)) (j B.yt) := by
    rw [← comm]
    exact (E.baseChange_nonsingular j.injective _ _).mpr B.t
  have uu : Affine.Nonsingular (EV⁄(MonskyDescent.C V)) (ι V (k f)) (j B.yu) := by
    rw [← comm]
    exact (E.baseChange_nonsingular j.injective _ _).mpr B.u
  have coeff1 : j ((E⁄(MonskyDescent.C K)).a₁)=(EV⁄(MonskyDescent.C V)).a₁ := j.commutes _
  have coeff3 : j ((E⁄(MonskyDescent.C K)).a₃)=(EV⁄(MonskyDescent.C V)).a₃ := j.commutes _
  let BV : Frame EV (k e) (k f) (k g) := ⟨roots,k.injective.ne B.ef,k.injective.ne B.eg,
    k.injective.ne B.fg,_,_,tt,uu,by
      simpa only [map_add,map_mul,map_ofNat,map_zero,comm,coeff1,coeff3] using congrArg j B.ht,by
      simpa only [map_add,map_mul,map_ofNat,map_zero,comm,coeff1,coeff3] using congrArg j B.hu⟩
  obtain ⟨r,s,d,nr,ns,hr,hs,_,hd⟩ := rep
  obtain ⟨P,hP⟩ := place d j
  apply local_equations BV (r := j r) (s := j s) ((map_ne_zero j).mpr nr) ((map_ne_zero j).mpr ns)
    (by rw [← map_pow,hr,comm]) (by rw [← map_pow,hs,comm]) P
  intro τ
  letI : Algebra (MonskyDescent.C K) (MonskyDescent.C V) := j.toRingHom.toAlgebra
  letI : IsScalarTower K (MonskyDescent.C K) (MonskyDescent.C V) := IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
  let σ := (τ.restrictScalars K).restrictNormal (MonskyDescent.C K)
  have hτσ (x : MonskyDescent.C K) : τ (j x)=j (σ x) := ((τ.restrictScalars K).restrictNormal_commutes (MonskyDescent.C K) x).symm
  have h := (hP τ σ hτσ).symm
  rw [hd σ] at h
  have mapP : Affine.Point.map (W' := EV) τ.toAlgHom P =
      Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom P := by cases P <;> rfl
  refine Eq.trans ((congrArg (· - P) mapP).trans h) ?_
  have bb (z : MonskyDescent.C K) : bit (j z) τ = bit z σ := by
    unfold bit
    rw [hτσ]
    by_cases H : σ z=z
    · rw [H]; simp
    · simp [H]; exact fun h ↦ H (j.injective h)
  have ht : Affine.Point.map (W' := E) j B.T = BV.T := by
    apply (Affine.Point.some.injEq ..).mpr
    exact ⟨comm _,rfl⟩
  have hu : Affine.Point.map (W' := E) j B.U = BV.U := by
    apply (Affine.Point.some.injEq ..).mpr
    exact ⟨comm _,rfl⟩
  rw [bb,bb]
  unfold decode
  split_ifs <;> simp only [map_add,map_zero,ht,hu] <;> rfl

end
end MonskyNormalize

/- Completion maps in the required direction for rational splitting fields. -/
namespace MonskyNormalize
open WeierstrassCurve NumberField IsDedekindDomain
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem padic_place (e : K ≃ₐ[ℚ] ℚ) (p : ℕ) [hp : Fact p.Prime] :
    ∃ v : HeightOneSpectrum (𝓞 K), Nonempty (v.adicCompletion K →+* ℚ_[p]) := by
  letI : Algebra K ℚ := e.toRingEquiv.toRingHom.toAlgebra
  letI : IsScalarTower ℚ K ℚ := .of_algebraMap_eq fun q ↦ (e.commutes q).symm
  letI : Module.Finite K ℚ := Module.Finite.of_surjective (Algebra.linearMap K ℚ) e.surjective
  let w := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p,hp.out⟩
  let v := w.under (𝓞 K)
  letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let j := UniformSpace.Completion.mapRingHom _
    (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver K ℚ v w).continuous
  let f := ((HeightOneSpectrum.adicCompletion.equiv ℚ w).symm.toRingHom.comp j).comp
    (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom
  have H : (Rat.HeightOneSpectrum.primesEquiv w).val=p :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p,hp.out⟩)
  have g : Nonempty (w.adicCompletion ℚ →+* ℚ_[p]) := by
    have cast {q p' : ℕ} [Fact q.Prime] [Fact p'.Prime] (h : q=p') : ℚ_[q] →+* ℚ_[p'] := by
      subst p'; exact RingHom.id _
    letI : Fact (Rat.HeightOneSpectrum.primesEquiv w).val.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩
    exact ⟨(cast H).comp (Rat.HeightOneSpectrum.adicCompletion.padicEquiv w).toRingEquiv.toRingHom⟩
  exact ⟨v,⟨g.some.comp f⟩⟩

theorem real_place (e : K ≃ₐ[ℚ] ℚ) :
    ∃ v : InfinitePlace K, Nonempty (v.Completion →+* ℝ) := by
  let j := (algebraMap ℚ ℝ).comp e.toRingEquiv.toRingHom
  let v := InfinitePlace.mk (Complex.ofRealHom.comp j)
  have real : v.IsReal := InfinitePlace.isReal_mk_iff.mpr (by
    rw [ComplexEmbedding.isReal_iff]
    ext x
    simp)
  exact ⟨v,⟨(InfinitePlace.Completion.ringEquivRealOfIsReal real).toRingHom⟩⟩

end
end MonskyNormalize

/- A family of rational representatives over the actual splitting field. -/
namespace MonskyNormalize
open MonskyDescent WeierstrassCurve BSDResearch BSDResearch.TwoDescent
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section

structure DescentData (A : Type*) (n : ℕ) where
  rep : A → ℚ → ℚ → Prop
  total : ∀ X, ∃ a b, rep X a b
  nonzero : ∀ {X a b}, rep X a b → a≠0 ∧ b≠0
  separate : ∀ {X Y a b}, rep X a b → rep Y a b → X=Y
  scale : ∀ {X a b}, rep X a b → ∀ u v : ℚ, u≠0 → v≠0 → rep X (a*u^2) (b*v^2)
  translate : ∀ {X a b}, rep X a b → rep X (2*a) (2*n*b) ∧ rep X (-n*a) (n*b)
  real : ∀ {X a b}, rep X a b → Sol (n:ℝ) a b
  padic : ∀ {X a b}, rep X a b → ∀ (p : ℕ) [Fact p.Prime], Sol (n:ℚ_[p]) a b

private theorem transport_cover {V F : Type*} [Field V] [Field F] [CharZero V] [CharZero F]
    (j : V →+* F) {a b : ℚ} {e f g : ℚ} (n : ℕ) (c : ℚ) (nc : c≠0)
    (eg : g-e= -c^2*n) (fg : g-f=c^2*n)
    (h : (∃ u v : V, (a:V)*u^2=1 ∧ (b:V)*v^2=1) ∨
      ∃ x u v z : V, (a:V)*u^2=x-e ∧ (b:V)*v^2=x-f ∧ (a:V)*b*z^2=x-g) :
    Sol (n:F) a b := by
  rcases h with ⟨u,v,hu,hv⟩|⟨x,u,v,z,hu,hv,hz⟩
  · have f1 := congrArg j hu
    have f2 := congrArg j hv
    simp only [map_mul,map_pow,map_ratCast,map_one] at f1 f2
    refine ⟨0,j u,j v,j u*j v,?_,?_,?_⟩
    · right; left; intro h; simp [h] at f1
    all_goals simp [mul_pow] <;> grobner
  · have f1 := congrArg j hu
    have f2 := congrArg j hv
    have f3 := congrArg j hz
    simp only [map_mul,map_pow,map_ratCast,map_sub] at f1 f2 f3
    have egg : (g:F)-e= -(c:F)^2*n := by exact_mod_cast eg
    have fgg : (g:F)-f= (c:F)^2*n := by exact_mod_cast fg
    exact ⟨c,j u,j v,j z,.inl (by exact_mod_cast nc),by grobner,by grobner⟩

private theorem base {L M : Type*} [Field L] [Field M] [Algebra L M] {D : Affine L} {i j l : L}
      (h : TwoDivRoots D i j l) :
      TwoDivRoots (D⁄M) (algebraMap L M i) (algebraMap L M j) (algebraMap L M l) := by
    constructor
    · rw [bc_b₂,h.b₂]; simp only [map_neg,map_mul,map_add,map_ofNat]
    · rw [bc_b₄,h.b₄]; simp only [map_mul,map_add,map_ofNat]
    · rw [bc_b₆,h.b₆]; simp only [map_mul,map_neg,map_ofNat]

theorem twist_data (v : VariableChange ℚ) (n : ℕ) (hn : 0<n) (E : Affine ℚ) [E.IsElliptic]
    (shape : E=v • Model n) :
    let K := E.twoTorsionPolynomial.toPoly.SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ _
    let A := (E.baseChange K).toAffine.tateShafarevich
    (K ≃ₐ[ℚ] ℚ) → Nonempty (DescentData {X : A // 2 • X=0} n) := by
  intro K
  letI : NumberField K := NumberField.of_module_finite ℚ _
  intro A eqv
  let k := algebraMap ℚ K
  let e := root v n
  let f := root v (-(n:ℚ))
  let g := root v 0
  let c : ℚ := ↑v.u⁻¹
  have nc : c≠0 := v.u⁻¹.ne_zero
  have nq : (n:ℚ)≠0 := by exact_mod_cast hn.ne'
  have ef : e-f=2*c^2*n := by dsimp [e,f,c,root]; ring
  have eg : e-g=c^2*n := by dsimp [e,g,c,root]; ring
  have fg : f-g= -c^2*n := by dsimp [f,g,c,root]; ring
  have roots : TwoDivRoots E e f g := shape ▸ transformed_roots v n
  obtain ⟨B,all⟩ := frame_reps (E⁄K).toAffine (base (M:=MonskyDescent.C K) (base (M:=K) roots))
    (k.injective.ne (sub_ne_zero.mp (ef ▸ by positivity)))
    (k.injective.ne (sub_ne_zero.mp (eg ▸ mul_ne_zero (pow_ne_zero 2 nc) nq)))
    (k.injective.ne (sub_ne_zero.mp (fg ▸ mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 nc)) nq)))
  let R (X : {X : A // 2 • X=0}) (a b : ℚ) := Rep B X.val (k a) (k b)
  have scale {X a b} (h : R X a b) (u w : ℚ) (nu : u≠0) (nw : w≠0) :
      R X (a*u^2) (b*w^2) := by
    simpa only [R,map_mul,map_pow] using rep_scale B h (k u) (k w) ((map_ne_zero k).mpr nu) ((map_ne_zero k).mpr nw)
  have sol {X a b} (h : R X a b) (V : Type) [Field V] [Algebra K V] [CharZero V]
      (pl : ∀ d : locallyTrivialCocycles (E⁄K).toAffine, locallyTrivial _ d.val V)
      (F : Type) [Field F] [CharZero F] (j : V →+* F) : Sol (n:F) a b := by
    apply transport_cover j (e:=e) (f:=f) (g:=g) n c nc (by linear_combination -eg) (by linear_combination -fg)
    have eq (q : ℚ) : algebraMap K V (k q) = (q:V) := map_ratCast (algebraMap K V) q
    simpa only [show algebraMap ℚ K = k from rfl,eq] using rep_at_place B V h pl
  refine ⟨⟨R,fun X ↦ ?_,fun {X a b} h ↦ ?_,fun h h' ↦ Subtype.ext (rep_separates B h h'),
    @scale,fun {X a b} h ↦ ?_,fun h ↦ ?_,fun h p _ ↦ ?_⟩⟩
  · obtain ⟨a,b,H⟩ := all X.val X.property
    exact ⟨eqv a,eqv b,by simpa only [R,k,← eqv.symm.commutes, RingHom.id_apply,
      Algebra.algebraMap_self_apply,eqv.symm_apply_apply] using H⟩
  · obtain ⟨r,s,_,nr,ns,hr,hs,_⟩ := h
    constructor <;> rintro rfl
    · apply pow_ne_zero 2 nr; simpa using hr
    · apply pow_ne_zero 2 ns; simpa using hs
  · obtain ⟨h₁,h₂⟩ := rep_translate B h
    have h1 : R X (a*((e-f)*(e-g))) (b*(e-f)) := by simpa only [R,map_mul,map_sub] using h₁
    have h2 : R X (a*(g-e)) (b*(g-f)) := by simpa only [R,map_mul,map_sub] using h₂
    refine ⟨?_,?_⟩
    · have H := scale h1 (c^2*n)⁻¹ c⁻¹ (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 nc) nq)) (inv_ne_zero nc)
      convert H using 1 <;> rw [ef] <;> try rw [eg]
      all_goals field_simp <;> ring
    · have H := scale h2 c⁻¹ c⁻¹ (inv_ne_zero nc) (inv_ne_zero nc)
      convert H using 1 <;> first | rw [show g-e= -c^2*n by linear_combination -eg]
                                   | rw [show g-f=c^2*n by linear_combination -fg]
      all_goals field_simp <;> ring
  · obtain ⟨w,⟨j⟩⟩ := real_place eqv
    letI := charZero_of_injective_algebraMap (algebraMap K w.Completion).injective
    exact sol h w.Completion (fun d ↦ d.property.2.2.1 w) ℝ j
  · obtain ⟨w,⟨j⟩⟩ := padic_place eqv p
    letI := charZero_of_injective_algebraMap (algebraMap K (w.adicCompletion K)).injective
    exact sol h (w.adicCompletion K) (fun d ↦ d.property.2.2.2 w) ℚ_[p] j

end
end MonskyNormalize

/- Primes outside the support and the dyadic obstruction for squarefree coordinates. -/
namespace MonskyNormalize
open MonskyDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]
private abbrev rho := (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
private theorem extract_p {x : ℤ_[p]} (hx : rho x=0) : ∃ y : ℤ_[p], x=p*y := by
  change (p:ℤ_[p]) ∣ x
  change x ∈ RingHom.ker PadicInt.toZMod at hx
  simpa only [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] using hx

private theorem obstruction (n a b : ℤ) (hn : (n:ZMod p)≠0) (ha : (a:ZMod p)≠0)
    (hb : (b:ZMod p)≠0) :
    ¬Sol (n:ℚ_[p]) ((p:ℚ_[p])*a) b ∧
    ((2 : ZMod p)≠0 → ¬Sol (n:ℚ_[p]) ((p:ℚ_[p])*a) ((p:ℚ_[p])*b)) := by
  have np : (p:ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have red (w : ℤ_[p]) : rho ((p:ℤ_[p])*w) = 0 := by simp [rho]
  constructor
  · intro h
    obtain ⟨t,u,v,z,non,L,M⟩ := primitive (n:=n) (a:=(p:ℤ)*a) (b:=b) (by simpa using h)
    push_cast at L M
    have ht : rho t=0 := by simpa [rho,hn] using congrArg rho L
    have hv : rho v=0 := by simpa [rho,ht,hb] using congrArg rho M
    obtain ⟨T,rfl⟩ := extract_p ht
    obtain ⟨V,rfl⟩ := extract_p hv
    have D : (p:ℤ_[p])*(b*V^2-n*T^2)=a*b*z^2 := by
      apply mul_left_cancel₀ np
      linear_combination M
    have hz : rho z=0 := by simpa [rho,ha,hb] using (congrArg rho D).symm
    obtain ⟨Z,rfl⟩ := extract_p hz
    have J : (a:ℤ_[p])*u^2=p*(p*a*b*Z^2-n*T^2) := by
      apply mul_left_cancel₀ np
      linear_combination L
    have hu : rho u=0 := by simpa [rho,ha] using congrArg rho J
    rcases non with k|k|k|k <;> first
      | simpa [k,rho] using ht
      | simpa [k,rho] using hu
      | simpa [k,rho] using hv
      | simpa [k,rho] using hz
  · intro h2 h
    obtain ⟨t,u,v,z,non,L,M⟩ := primitive (n:=n) (a:=(p:ℤ)*a) (b:=(p:ℤ)*b) (by simpa using h)
    push_cast at L M
    have ht : rho t=0 := by simpa [rho,hn] using congrArg rho L
    obtain ⟨T,rfl⟩ := extract_p ht
    have J : (a:ℤ_[p])*u^2=p*(a*b*z^2-n*T^2) := by
      apply mul_left_cancel₀ np; linear_combination L
    have D : (b:ℤ_[p])*v^2=p*(a*b*z^2+n*T^2) := by
      apply mul_left_cancel₀ np; linear_combination M
    have hu : rho u=0 := by simpa [rho,ha] using congrArg rho J
    have hv : rho v=0 := by simpa [rho,hb] using congrArg rho D
    obtain ⟨U,rfl⟩ := extract_p hu
    obtain ⟨V,rfl⟩ := extract_p hv
    have Z : (p:ℤ_[p])*(a*U^2+b*V^2)=2*a*b*z^2 := by
      apply mul_left_cancel₀ np; linear_combination J+D
    have hz : rho z=0 := by simpa [rho,ha,hb,h2,map_ofNat] using (congrArg rho Z).symm
    rcases non with k|k|k|k <;> first
      | simpa [k,rho] using ht
      | simpa [k,rho] using hu
      | simpa [k,rho] using hv
      | simpa [k,rho] using hz

private theorem sol_swap {F : Type*} [Field F] {n a b : F} (h : Sol n a b) : Sol (-n) b a := by
  obtain ⟨t,u,v,z,non,L,M⟩ := h
  exact ⟨t,v,u,z,by tauto,by linear_combination M,by linear_combination L⟩

/-- For squarefree integral coordinates with the first odd, every prime in
either support divides n. The prime two is included. -/
theorem primes_in_support {n a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (odd : ¬2∣a) (hn : ¬p∣n) (sol : Sol (n:ℚ_[p]) a b) : ¬p∣a ∧ ¬p∣b := by
  have prime := (Fact.out : p.Prime)
  have nz (x : ℕ) (h : ¬p∣x) : (x:ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h
  have factor {x : ℕ} (s : Squarefree x) (h : p∣x) : ∃ d, x=p*d ∧ ¬p∣d := by
    obtain ⟨d,rfl⟩ := h
    exact ⟨d,rfl,fun k ↦ Nat.squarefree_iff_prime_squarefree.mp s p prime (Nat.mul_dvd_mul_left p k)⟩
  by_cases hA : p∣a
  · obtain ⟨A,rfl,ns⟩ := factor ha hA
    have h2 : (2:ZMod p)≠0 := by
      apply nz 2
      intro hd
      have h := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp hd
      exact odd (h ▸ hA)
    exfalso
    by_cases hB : p∣b
    · obtain ⟨B,rfl,nt⟩ := factor hb hB
      apply (obstruction (n:ℤ) (A:ℤ) (B:ℤ) (by exact_mod_cast nz n hn) (by exact_mod_cast nz A ns)
        (by exact_mod_cast nz B nt)).2 h2
      simpa using sol
    · apply (obstruction (n:ℤ) (A:ℤ) (b:ℤ) (by exact_mod_cast nz n hn) (by exact_mod_cast nz A ns)
        (by exact_mod_cast nz b hB)).1
      simpa using sol
  · refine ⟨hA,fun hB ↦ ?_⟩
    obtain ⟨B,rfl,nt⟩ := factor hb hB
    apply (obstruction (-(n:ℤ)) (B:ℤ) (a:ℤ) (by push_cast; exact neg_ne_zero.mpr (nz n hn))
      (by exact_mod_cast nz B nt) (by exact_mod_cast nz a hA)).1
    simpa using sol_swap sol

end
end MonskyNormalize

/- Positive odd normalization, support, and the surjection to registered Sha[2]. -/
namespace MonskyNormalize
open MonskyDescent WeierstrassCurve
open scoped Classical
noncomputable section

private theorem squarefree_rep {q : ℚ} (hq : 0<q) :
    ∃ (a : ℕ) (u : ℚ), Squarefree a ∧ u≠0 ∧ q*u^2=a := by
  have nq := Rat.num_pos.mpr hq
  have na : (q.num.natAbs : ℤ)=q.num := Int.natAbs_of_nonneg nq.le
  have npos : 0 < q.num.natAbs := Int.natAbs_pos.mpr nq.ne'
  obtain ⟨a,b,_,hb,fac,sq⟩ := Nat.sq_mul_squarefree_of_pos (mul_pos npos q.pos)
  have eq : (b:ℚ)^2*a=(q.num:ℚ)*q.den := by
    have h : (b:ℤ)^2*a=(q.num.natAbs:ℤ)*q.den := by exact_mod_cast fac
    rw [na] at h
    exact_mod_cast h
  have qden : q*(q.den:ℚ)=q.num := (eq_div_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℚ)≠0)).mp q.num_div_den.symm
  refine ⟨a,(q.den:ℚ)/b,sq,by positivity,?_⟩
  field_simp
  grobner

private theorem positive_right {n a b : ℝ} (hn : 0<n) (ha : 0<a) (nb : b≠0) (sol : Sol n a b) :
    0<b := by
  by_contra! neg
  obtain ⟨t,u,v,z,non,L,M⟩ := sol
  have right : a*b*z^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha.le neg) (sq_nonneg _)
  have au := mul_nonneg ha.le (sq_nonneg u)
  have nt := mul_nonneg hn.le (sq_nonneg t)
  have tu : a*u^2=0 := by linarith
  have tt : n*t^2=0 := by linarith
  have UU : u=0 := by simpa [ha.ne'] using tu
  have TT : t=0 := by simpa [hn.ne'] using tt
  have ZZ : z=0 := by simpa [UU,TT,ha.ne',nb] using L.symm
  have VV : v=0 := by simpa [ZZ,TT,nb] using M
  tauto

/-- The sign and dyadic translations yield a squarefree odd first coordinate
without losing the registered class. The real place then fixes the second sign. -/
theorem normalized_integers {A : Type*} {n : ℕ} (D : DescentData A n) (hn : 0<n) (X : A) :
    ∃ a b : ℕ, Squarefree a ∧ Squarefree b ∧ ¬2∣a ∧ D.rep X a b := by
  obtain ⟨a,b,h⟩ := D.total X
  obtain ⟨a,b,ap,h⟩ : ∃ a b : ℚ, 0<a ∧ D.rep X a b := by
    rcases lt_or_gt_of_ne (D.nonzero h).1 with neg|pos
    · exact ⟨_,_,by exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by exact_mod_cast hn)) neg,(D.translate h).2⟩
    · exact ⟨a,b,pos,h⟩
  obtain ⟨m,u,sqm,nu,mu⟩ := squarefree_rep ap
  have hm : D.rep X m b := by simpa [mu] using D.scale h u 1 nu one_ne_zero
  obtain ⟨d,c,sqd,odd,hd⟩ : ∃ (d : ℕ) (c : ℚ), Squarefree d ∧ ¬2∣d ∧ D.rep X d c := by
    by_cases even : 2∣m
    · obtain ⟨d,rfl⟩ := even
      have od : ¬2∣d := fun k ↦ Nat.squarefree_iff_prime_squarefree.mp sqm 2 Nat.prime_two (Nat.mul_dvd_mul_left 2 k)
      have h' := D.scale (D.translate hm).1 (1/2) 1 (by norm_num) one_ne_zero
      refine ⟨d,2*(n:ℚ)*b,sqm.squarefree_of_dvd (dvd_mul_left _ _),od,?_⟩
      convert h' using 1 <;> push_cast <;> ring
    · exact ⟨m,b,sqm,even,hm⟩
  have nz := D.nonzero hd
  have dp : 0<d := Nat.pos_of_ne_zero (fun eq ↦ nz.1 (by simp [eq]))
  have cp : (0:ℝ)<c := positive_right (n:=(n:ℝ)) (a:=(d:ℝ)) (by exact_mod_cast hn) (by exact_mod_cast dp)
    (by exact_mod_cast nz.2) (by simpa using D.real hd)
  obtain ⟨b,v,sqb,nv,bv⟩ := squarefree_rep (q:=c) (by exact_mod_cast cp)
  exact ⟨d,b,sqd,sqb,odd,by simpa [bv] using D.scale hd 1 v one_ne_zero nv⟩

private theorem index_divisor (S : Finset ℕ) (m : ℕ) (sq : Squarefree m) (sub : m.primeFactors ⊆ S) :
    ∃ x : S → ZMod 2, Divisor S (Extend x)=m := by
  let x (q : S) : ZMod 2 := if q.val∈m.primeFactors then 1 else 0
  refine ⟨x,?_⟩
  rw [Divisor,← Nat.prod_primeFactors_of_squarefree sq]
  calc
    _ = ∏ q ∈ S, if q∈m.primeFactors then q else 1 := by
      apply Finset.prod_congr rfl
      intro q hq
      by_cases h : q∈m.primeFactors <;> simp only [Extend,dif_pos hq,x,h,if_true,if_false,zero_ne_one]
    _ = _ := by rw [← Finset.prod_filter]; congr 1; ext q; simp only [Finset.mem_filter]; exact ⟨And.right,fun h ↦ ⟨sub h,h⟩⟩

theorem kernel_representative (S : Finset ℕ) (hS : ∀ p∈S, Nat.Prime p ∧ p%8=3)
    {A : Type*} (D : DescentData A (∏ p∈S,p)) (X : A) :
    ∃ w : Kernel S, D.rep X (Divisor S (Extend w.val.1)) (Divisor S (Extend w.val.2)) := by
  let n := ∏ q∈S,q
  have pos : 0<n := Finset.prod_pos fun q hq ↦ (hS q hq).1.pos
  obtain ⟨a,b,sa,sb,odd,h⟩ := normalized_integers D pos X
  have sub : a.primeFactors ⊆ S ∧ b.primeFactors ⊆ S := by
    have all (p : ℕ) (prime : p.Prime) (out : p∉S) : ¬p∣a ∧ ¬p∣b := by
      letI : Fact p.Prime := ⟨prime⟩
      have nn : ¬p∣n := by
        intro dvd
        obtain ⟨q,hq,hpq⟩ := (prime.prime.dvd_finsetProd_iff id).mp dvd
        exact out ((Nat.prime_dvd_prime_iff_eq prime (hS q hq).1).mp hpq ▸ hq)
      apply primes_in_support sa sb odd nn
      simpa [n] using D.padic h p
    constructor <;> intro q hq <;> by_contra out
    · exact (all q (Nat.prime_of_mem_primeFactors hq) out).1 (Nat.dvd_of_mem_primeFactors hq)
    · exact (all q (Nat.prime_of_mem_primeFactors hq) out).2 (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨x,hx⟩ := index_divisor S a sa sub.1
  obtain ⟨y,hy⟩ := index_divisor S b sb sub.2
  refine ⟨⟨(x,y),fun p ↦ ?_⟩,by simpa [hx,hy] using h⟩
  have eq := rows_of_local_point S hS (Extend x) (Extend y) p.val p.property (by
    letI : Fact p.val.Prime := ⟨(hS _ p.property).1⟩
    simpa [hx,hy] using D.padic h p.val)
  simpa only [Extend,dif_pos p.property] using eq

theorem surjection (S : Finset ℕ) (hS : ∀ p∈S, Nat.Prime p ∧ p%8=3)
    {A : Type*} [Nonempty A] (D : DescentData A (∏ p∈S,p)) :
    ∃ f : Kernel S → A, Function.Surjective f := by
  choose g hg using kernel_representative S hS D
  have inj : Function.Injective g := fun X Y h ↦ D.separate (hg X) (h ▸ hg Y)
  exact ⟨Function.invFun g, (Function.leftInverse_invFun inj).surjective⟩

end
end MonskyNormalize

/- The exact normalized comparison and the empty-support consequence. -/
open WeierstrassCurve MonskyDescent MonskyNormalize

theorem MonskyNormalize.trivial_twist_one (v : VariableChange ℚ) (E : Affine ℚ) [E.IsElliptic]
    (shape : E=v • Model 1) :
    let K := E.twoTorsionPolynomial.toPoly.SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ _
    let A := (E.baseChange K).toAffine.tateShafarevich
    ∀ a : A, 2 • a=0 → a=0 := by
  intro K
  letI : NumberField K := NumberField.of_module_finite ℚ _
  intro A a ha
  have rational : Nonempty (K ≃ₐ[ℚ] ℚ) := by
    change Nonempty (E.twoTorsionPolynomial.toPoly.SplittingField ≃ₐ[ℚ] ℚ)
    rw [shape]
    exact OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R1.congruent_splitting_field 1 v
  obtain ⟨D⟩ := twist_data v 1 (by decide) E shape rational.some
  let Z := {a : A // 2 • a=0}
  have reps (X : Z) : D.rep X 1 1 := by
    have h := kernel_representative ∅ (by simp) (A:=Z) (by simpa using D) X
    obtain ⟨w,hw⟩ := h
    simpa [Divisor] using hw
  exact congrArg Subtype.val (D.separate (reps ⟨a,ha⟩) (reps ⟨0,smul_zero _⟩))

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro S hs v E inst shape K A rational
  letI : NumberField K := NumberField.of_module_finite ℚ _
  let Z := {a : A // 2 • a=0}
  letI : Nonempty Z := ⟨⟨0,smul_zero _⟩⟩
  have pos : 0 < ∏ p ∈ S,p := Finset.prod_pos fun p hp ↦ (hs p hp).1.pos
  obtain ⟨D⟩ := twist_data v _ pos E shape rational.some
  exact surjection S hs D
