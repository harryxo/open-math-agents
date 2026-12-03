import OMAStatements.S_mo_499500
import Mathlib

/-!
MathOverflow 499500. Credit: @harryxo.

Every candidate greatest sentence must hold in every prime field, because a one-variable
sentence can require each element to be one of the residues of the integers. For a sufficiently
large prime, the free associative algebra on two generators over that field realizes the same
vanishing patterns for the finitely many polynomials in the candidate. A nonscalar element
has the pattern of a field element avoiding the roots of all nonzero polynomials in that list.
-/

namespace OMA.P_mo_499500

open OMA.S_mo_499500
open Polynomial MonoidAlgebra
open scoped Pointwise

private noncomputable def integerChoices : List ℕ → Formula
  | [] => .falsum
  | n :: ns => .implies (.implies (.vanishes (X - C (n : ℤ))) .falsum)
      (integerChoices ns)

private lemma integerChoices_holds {R : Type} [Ring R] (ns : List ℕ) (x : R) :
    (integerChoices ns).Holds x ↔ ∃ n ∈ ns, x = (n : R) := by
  classical
  induction ns with
  | nil => simp [integerChoices, Formula.Holds]
  | cons n ns ih =>
    simp only [integerChoices, Formula.Holds, eval₂_sub, eval₂_X, eval₂_C,
      Int.coe_castRingHom, Int.cast_natCast, sub_eq_zero, imp_false, ih, List.mem_cons,
      or_and_right, exists_or, exists_eq_left]
    tauto

private noncomputable def primeFieldSentence (q : ℕ) : Sentence :=
  ⟨.forallX (integerChoices (List.range q)), trivial⟩

private lemma primeFieldSentence_forces (q : ℕ) :
    ForcesCommutativity (primeFieldSentence q) := by
  intro R _ h x y
  change ∀ a : R, (integerChoices (List.range q)).Holds a at h
  obtain ⟨n, _, rfl⟩ := (integerChoices_holds _ _).mp (h x)
  exact (Nat.cast_commute n y).eq

private lemma primeFieldSentence_holds (q : ℕ) [NeZero q] :
    (primeFieldSentence q).val.Holds (0 : ZMod q) := by
  intro x
  exact (integerChoices_holds _ _).mpr
    ⟨x.val, List.mem_range.mpr (ZMod.val_lt x), (ZMod.natCast_zmod_val x).symm⟩

private def atoms : Formula → Finset (Polynomial ℤ)
  | .falsum => ∅
  | .vanishes p => {p}
  | .implies f g => atoms f ∪ atoms g
  | .forallX f => atoms f

private lemma eval₂_ringHom {R S : Type} [Ring R] [Ring S] (i : R →+* S)
    (p : Polynomial ℤ) (x : R) :
    p.eval₂ (Int.castRingHom S) (i x) = i (p.eval₂ (Int.castRingHom R) x) := by
  rw [Polynomial.hom_eval₂ p (Int.castRingHom R) i x,
    RingHom.ext_int (i.comp (Int.castRingHom R)) (Int.castRingHom S)]

private lemma holds_transfer {R S : Type} [Ring R] [Ring S] (i : R →+* S)
    (hi : Function.Injective i) (P : Finset (Polynomial ℤ))
    (hw : ∀ y : S, ∃ x : R, ∀ p ∈ P,
      p.eval₂ (Int.castRingHom R) x = 0 ↔ p.eval₂ (Int.castRingHom S) y = 0)
    (f : Formula) (hf : atoms f ⊆ P) (x : R) (y : S)
    (hm : ∀ p ∈ P,
      p.eval₂ (Int.castRingHom R) x = 0 ↔ p.eval₂ (Int.castRingHom S) y = 0) :
    f.Holds x ↔ f.Holds y := by
  induction f generalizing x y with
  | falsum => rfl
  | vanishes p => exact hm p (hf (Finset.mem_singleton_self p))
  | implies a b ia ib =>
    exact imp_congr
      (ia (fun _ hp => hf (Finset.mem_union_left _ hp)) _ _ hm)
      (ib (fun _ hp => hf (Finset.mem_union_right _ hp)) _ _ hm)
  | forallX a ih =>
    change (∀ u : R, a.Holds u) ↔ (∀ v : S, a.Holds v)
    constructor
    · intro h v
      obtain ⟨u, huv⟩ := hw v
      exact (ih hf u v huv).mp (h u)
    · intro h u
      refine (ih hf u (i u) (fun p _ => ?_)).mpr (h (i u))
      rw [eval₂_ringHom, ← i.map_zero, hi.eq_iff]

private abbrev Word := FreeMonoid Bool
private abbrev WordRing (K : Type) [Semiring K] := MonoidAlgebra K Word

private def bounded {K : Type} [Semiring K] (x : WordRing K) (d : ℕ) : Prop :=
  ∀ w ∈ x.coeff.support, w.length ≤ d

private lemma bounded_one (K : Type) [Semiring K] : bounded (1 : WordRing K) 0 := by
  intro w hw
  have h : w = 1 := by simpa using (Finsupp.support_single_subset hw)
  simp [h]

private lemma bounded_mul {K : Type} [Semiring K] {x y : WordRing K} {d e : ℕ}
    (hx : bounded x d) (hy : bounded y e) : bounded (x * y) (d + e) := by
  classical
  intro w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset x y hw)
  simpa only [FreeMonoid.length_mul] using Nat.add_le_add (hx a ha) (hy b hb)

-- A word of maximal length in a product has a unique split at the maximal
-- length of the first factor once the word itself and both lengths are fixed.
private lemma top_coeff_mul {K : Type} [Semiring K] {x y : WordRing K} {a b : Word}
    (hx : bounded x a.length) (hy : bounded y b.length)
    (ha : a ∈ x.coeff.support) (hb : b ∈ y.coeff.support) :
    (x * y).coeff (a * b) = x.coeff a * y.coeff b := by
  classical
  have unique (u : Word) (hu : u ∈ x.coeff.support) (v : Word) (hv : v ∈ y.coeff.support)
      (h : u * v = a * b) : u = a ∧ v = b := by
    have hlen := congrArg FreeMonoid.length h
    simp only [FreeMonoid.length_mul] at hlen
    have hu' := hx u hu
    have hv' := hy v hv
    have hfirst : u.length = a.length := by omega
    have hlist : u.toList ++ v.toList = a.toList ++ b.toList :=
      congrArg FreeMonoid.toList h
    obtain ⟨h₁, h₂⟩ := List.append_inj hlist hfirst
    exact ⟨FreeMonoid.toList.injective h₁, FreeMonoid.toList.injective h₂⟩
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  rw [Finset.sum_eq_single_of_mem a ha]
  · rw [Finsupp.sum, Finset.sum_eq_single_of_mem b hb]
    · simp
    · intro v hv hne
      exact if_neg (fun e => hne (unique a ha v hv e).2)
  · intro u hu hne
    rw [Finsupp.sum]
    exact Finset.sum_eq_zero fun v hv => if_neg (fun e => hne (unique u hu v hv e).1)

private lemma length_pow (w : Word) (n : ℕ) : (w ^ n).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, FreeMonoid.length_mul, ih, Nat.succ_mul]

private lemma bounded_pow {K : Type} [Semiring K] {x : WordRing K} {d : ℕ}
    (hx : bounded x d) (n : ℕ) : bounded (x ^ n) (n * d) := by
  induction n with
  | zero => simpa using bounded_one K
  | succ n ih => simpa only [pow_succ, Nat.succ_mul] using bounded_mul ih hx

private lemma power_coeff {K : Type} [Field K] {x : WordRing K} {w : Word}
    (hx : bounded x w.length) (hw : w ∈ x.coeff.support) (n : ℕ) :
    (x ^ n).coeff (w ^ n) = x.coeff w ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : w ^ n ∈ (x ^ n).coeff.support := by
      rw [Finsupp.mem_support_iff, ih]
      exact pow_ne_zero _ (Finsupp.mem_support_iff.mp hw)
    rw [pow_succ x, pow_succ w, pow_succ (x.coeff w), ← ih]
    exact top_coeff_mul (by simpa only [length_pow] using bounded_pow hx n) hx hmem hw

-- The coefficient of the leading power of a maximal-length word survives evaluation,
-- since the lower powers of the input cannot contain that word.
private lemma nonscalar_eval_ne_zero {K : Type} [Field K] (x : WordRing K)
    (hx : ∀ a : K, x ≠ algebraMap K (WordRing K) a)
    (p : Polynomial K) (hp : p ≠ 0) :
    p.eval₂ (algebraMap K (WordRing K)) x ≠ 0 := by
  classical
  have hword : ∃ w ∈ x.coeff.support, 0 < w.length := by
    by_contra! h
    apply hx (x.coeff 1)
    ext w
    by_cases hw : w = 1
    · subst w
      simp
    · have hz : x.coeff w = 0 := by
        by_contra hn
        exact hw (FreeMonoid.length_eq_zero.mp (Nat.eq_zero_of_le_zero
          (h w (Finsupp.mem_support_iff.mpr hn))))
      simpa [hw, Ne.symm hw] using hz
  obtain ⟨u, hu, hu'⟩ := hword
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image x.coeff.support FreeMonoid.length ⟨u, hu⟩
  have hpos : 0 < w.length := hu'.trans_le (hmax u hu)
  intro h
  have hs := congrArg (fun y : WordRing K => y.coeff (w ^ p.natDegree)) h
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum] at hs
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hs
  rw [Finset.sum_eq_single_of_mem p.natDegree (Polynomial.natDegree_mem_support_of_nonzero hp)] at hs
  · have hlead : p.coeff p.natDegree ≠ 0 := by simpa using leadingCoeff_ne_zero.mpr hp
    have hw' := Finsupp.mem_support_iff.mp hw
    rw [show (algebraMap K (WordRing K) (p.coeff p.natDegree) *
        x ^ p.natDegree).coeff (w ^ p.natDegree) =
        p.coeff p.natDegree * (x ^ p.natDegree).coeff (w ^ p.natDegree) by
      exact MonoidAlgebra.coeff_single_one_mul _ _ _,
      power_coeff hmax hw] at hs
    exact (mul_ne_zero hlead (pow_ne_zero _ hw')) hs
  · intro n hn hne
    have hlt : n < p.natDegree :=
      lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp n hn) hne
    change (MonoidAlgebra.single 1 (p.coeff n) * x ^ n).coeff (w ^ p.natDegree) = 0
    rw [MonoidAlgebra.coeff_single_one_mul]
    have hz : (x ^ n).coeff (w ^ p.natDegree) = 0 := by
      by_contra hzero
      have hb := bounded_pow hmax n _ (Finsupp.mem_support_iff.mpr hzero)
      rw [length_pow] at hb
      exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hlt hpos)) hb
    rw [hz, mul_zero]

private lemma wordRing_not_commutative (K : Type) [Field K] :
    ∃ x y : WordRing K, x * y ≠ y * x := by
  let a := FreeMonoid.of false
  let b := FreeMonoid.of true
  refine ⟨MonoidAlgebra.single a 1, MonoidAlgebra.single b 1, ?_⟩
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul]
  intro h
  have hab : a * b = b * a := (MonoidAlgebra.single_left_inj one_ne_zero).mp h
  have hlist := congrArg FreeMonoid.toList hab
  simp [a, b] at hlist

private lemma avoiding_roots (P : Finset (Polynomial ℤ)) (q : ℕ) [Fact q.Prime]
    (hq : (∑ p ∈ P, p.natDegree) < q) :
    ∃ x : ZMod q, ∀ p ∈ P, (p.map (Int.castRingHom (ZMod q))).eval x = 0 ↔
      p.map (Int.castRingHom (ZMod q)) = 0 := by
  classical
  let roots (p : Polynomial ℤ) := (p.map (Int.castRingHom (ZMod q))).roots.toFinset
  have hcard : (P.biUnion roots).card < Fintype.card (ZMod q) := by
    rw [ZMod.card]
    refine lt_of_le_of_lt (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ?_)) hq
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots_map_le_natDegree p)
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := P.biUnion roots) (t := Finset.univ) (by simpa only [Finset.card_univ] using hcard)
  refine ⟨x, fun p hp => ⟨fun he => ?_, fun he => by simp [he]⟩⟩
  by_contra hn
  exact hx (Finset.mem_biUnion.mpr ⟨p, hp, Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hn).mpr he)⟩)

private lemma prime_field_transfer (f : Formula) (q : ℕ) [Fact q.Prime]
    (hq : (∑ p ∈ atoms f, p.natDegree) < q) :
    f.Holds (0 : ZMod q) → f.Holds (0 : WordRing (ZMod q)) := by
  let K := ZMod q
  let i := algebraMap K (WordRing K)
  have hi : Function.Injective i := RingHom.injective i
  obtain ⟨generic, hgeneric⟩ := avoiding_roots (atoms f) q hq
  have hw (y : WordRing K) : ∃ x : K, ∀ p ∈ atoms f,
      p.eval₂ (Int.castRingHom K) x = 0 ↔
        p.eval₂ (Int.castRingHom (WordRing K)) y = 0 := by
    by_cases hc : ∃ x : K, y = i x
    · obtain ⟨x, rfl⟩ := hc
      exact ⟨x, fun p _ => by rw [eval₂_ringHom, ← i.map_zero, hi.eq_iff]⟩
    · refine ⟨generic, fun p hp => ?_⟩
      have heval : (p.map (Int.castRingHom K)).eval₂ i y =
          p.eval₂ (Int.castRingHom (WordRing K)) y := by
        rw [Polynomial.eval₂_map, RingHom.ext_int (i.comp (Int.castRingHom K))
          (Int.castRingHom (WordRing K))]
      calc
        p.eval₂ (Int.castRingHom K) generic = 0 ↔ p.map (Int.castRingHom K) = 0 := by
          simpa only [Polynomial.eval_map] using hgeneric p hp
        _ ↔ (p.map (Int.castRingHom K)).eval₂ i y = 0 := by
          constructor
          · intro hz
            rw [hz, Polynomial.eval₂_zero]
          · intro hz
            by_contra hn
            exact nonscalar_eval_ne_zero y (fun x h => hc ⟨x, h⟩) _ hn hz
        _ ↔ p.eval₂ (Int.castRingHom (WordRing K)) y = 0 := by rw [heval]
  have ht := holds_transfer i hi (atoms f) hw f (fun _ h => h) 0 (i 0)
    (fun p _ => by rw [eval₂_ringHom, ← i.map_zero, hi.eq_iff])
  simpa only [map_zero] using ht.mp

end OMA.P_mo_499500

open OMA.S_mo_499500 OMA.P_mo_499500

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499500.main) := by
  rintro ⟨p, hforce, hgreat⟩
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (1 + ∑ g ∈ atoms p.val, g.natDegree)
  let : Fact q.Prime := ⟨hprime⟩
  have hp : p.val.Holds (0 : ZMod q) :=
    hgreat (primeFieldSentence q) (primeFieldSentence_forces q) (ZMod q)
      (primeFieldSentence_holds q)
  have hp' : p.val.Holds (0 : WordRing (ZMod q)) :=
    prime_field_transfer _ q (by omega) hp
  obtain ⟨x, y, hxy⟩ := wordRing_not_commutative (ZMod q)
  exact hxy (hforce (WordRing (ZMod q)) hp' x y)
