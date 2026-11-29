import OMAStatements.S_oeis_a263626
import Mathlib

/-!
The identity compares complement-fixed switching classes with the signed count of even graphs.
A character sum over the binary edge space converts the number of affine fixed points for each
vertex permutation into the signed count of its fixed even graphs. Orbit-stabilizer then gives
the two unlabelled counts in the statement.
-/

open scoped BigOperators

namespace OMA.P_oeis_a263626

private abbrev Bits (ι : Type*) := ι → ZMod 2

private def sign (b : ZMod 2) : ℚ := if b = 0 then 1 else -1

private theorem sign_zero : sign 0 = 1 := rfl

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [sign, show (1 : ZMod 2) + 1 = 0 by decide]

private def dot {ι : Type*} [Fintype ι] (x y : Bits ι) : ZMod 2 := ∑ i, x i * y i

private theorem dot_add {ι : Type*} [Fintype ι] (x y z : Bits ι) :
    dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private theorem dot_comm {ι : Type*} [Fintype ι] (x y : Bits ι) : dot x y = dot y x := by
  simp [dot, mul_comm]

private theorem dot_zero {ι : Type*} [Fintype ι] (x : Bits ι) : dot x 0 = 0 := by
  simp [dot]

private theorem dot_single {ι : Type*} [Fintype ι] [DecidableEq ι] (x : Bits ι) (i : ι) :
    dot x (Pi.single i 1) = x i := by
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem dot_all_zero {ι : Type*} [Fintype ι] (x : Bits ι) :
    (∀ y, dot x y = 0) ↔ x = 0 := by
  classical
  constructor
  · intro h
    funext i
    simpa [dot_single] using h (Pi.single i 1)
  · rintro rfl y
    rw [dot_comm, dot_zero]

private theorem char_sum {A : Type*} [AddGroup A] [Fintype A] (f : A →+ ZMod 2) :
    (∑ x : A, sign (f x)) = if ∀ x, f x = 0 then (Fintype.card A : ℚ) else 0 := by
  classical
  split_ifs with h
  · simp [h, sign_zero]
  · push Not at h
    obtain ⟨t, ht⟩ := h
    have ht' : sign (f t) = -1 := if_neg ht
    have he := Fintype.sum_equiv (Equiv.addRight t) (fun x => sign (f (x + t)))
      (fun x => sign (f x)) (fun _ => rfl)
    simp only [map_add, sign_add, ht', mul_neg, mul_one, Finset.sum_neg_distrib] at he
    linarith

private def dotHom {ι : Type*} [Fintype ι] (x : Bits ι) : Bits ι →+ ZMod 2 where
  toFun := dot x
  map_zero' := dot_zero x
  map_add' := dot_add x

private theorem dot_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (x : Bits ι) :
    (∑ y : Bits ι, sign (dot y x)) = if x = 0 then (Fintype.card (Bits ι) : ℚ) else 0 := by
  classical
  simp_rw [dot_comm _ x]
  simpa only [dotHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dot_all_zero] using char_sum (dotHom x)

private def reindex {ι : Type*} (p : Equiv.Perm ι) (x : Bits ι) : Bits ι := x ∘ p.symm

private theorem dot_reindex {ι : Type*} [Fintype ι] (p : Equiv.Perm ι) (x y : Bits ι) :
    dot x (reindex p y) = dot (reindex p.symm x) y := by
  unfold dot reindex
  apply Fintype.sum_equiv p.symm
  intro i
  simp

private theorem bit_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem bits_add_self {ι : Type*} (x : Bits ι) : x + x = 0 := by
  funext i
  exact bit_add_self (x i)

private def displacement {ι : Type*} (p : Equiv.Perm ι) : Bits ι →+ Bits ι where
  toFun x := x + reindex p x
  map_zero' := by funext i; exact add_zero (0 : ZMod 2)
  map_add' x y := by
    ext i
    change (x i + y i) + (x (p.symm i) + y (p.symm i)) = _
    exact add_add_add_comm _ _ _ _

private theorem displacement_char_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Equiv.Perm ι) (w : Bits ι) :
    (∑ x : Bits ι, sign (dot w (displacement p x))) =
      if reindex p w = w then (Fintype.card (Bits ι) : ℚ) else 0 := by
  classical
  have h : (∀ x, dot w (displacement p x) = 0) ↔ reindex p w = w := by
    change (∀ x, dot w (x + reindex p x) = 0) ↔ _
    have hh (x : Bits ι) : dot w (x + reindex p x) = dot (w + reindex p.symm w) x := by
      rw [dot_add, dot_reindex, dot_comm (_ + _) x, dot_add, dot_comm x w,
        dot_comm x (reindex p.symm w)]
    simp_rw [hh]
    rw [dot_all_zero]
    constructor
    · intro hz
      have hq := congrArg (fun z => reindex p z) hz
      have hq' : reindex p w + w = 0 := by
        funext i
        simpa [reindex, Function.comp_def] using congrFun hq i
      rw [← bits_add_self w] at hq'
      exact add_right_cancel hq'
    · intro hw
      have hw' : reindex p.symm w = w := by
        funext i
        simpa [reindex, Function.comp_def] using congrFun hw (p i) |>.symm
      rw [hw', bits_add_self]
  simpa only [AddMonoidHom.comp_apply, dotHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h] using
    char_sum ((dotHom w).comp (displacement p))


/- Character orthogonality counts the solutions of the affine fixed-point equation. -/

private theorem bits_neg {ι : Type*} (x : Bits ι) : -x = x :=
  neg_eq_of_add_eq_zero_right (bits_add_self x)

private theorem affine_count {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : Equiv.Perm ι) (C : Bits κ →+ Bits ι) (u : Bits ι) :
    (∑ v : Bits κ, ∑ x : Bits ι, if C v + reindex p x = u + x then (1 : ℚ) else 0) =
      (Fintype.card (Bits κ) : ℚ) *
        ∑ w : Bits ι, if reindex p w = w ∧ (∀ v, dot w (C v) = 0) then sign (dot w u) else 0 := by
  classical
  have hcard : (Fintype.card (Bits ι) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  let B := (Fintype.card (Bits ι) : ℚ)
  let D := (Fintype.card (Bits κ) : ℚ)
  apply mul_left_cancel₀ hcard
  change B * _ = B * _
  calc
    B * (∑ v : Bits κ, ∑ x : Bits ι, if C v + reindex p x = u + x then (1 : ℚ) else 0) =
        ∑ v : Bits κ, ∑ x : Bits ι, ∑ w : Bits ι,
          sign (dot w (displacement p x + C v + u)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
      rw [dot_sum]
      have heq : displacement p x + C v + u = 0 ↔ C v + reindex p x = u + x := by
        change x + reindex p x + C v + u = 0 ↔ _
        rw [show x + reindex p x + C v + u = (C v + reindex p x) + (u + x) by abel,
          add_eq_zero_iff_eq_neg, bits_neg]
      simp [heq, B, mul_ite]
    _ = ∑ w : Bits ι, (∑ v : Bits κ, sign (dot w (C v))) *
          (∑ x : Bits ι, sign (dot w (displacement p x))) * sign (dot w u) := by
      simp_rw [dot_add, sign_add]
      conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = B * (D * ∑ w : Bits ι,
          if reindex p w = w ∧ (∀ v, dot w (C v) = 0) then sign (dot w u) else 0) := by
      simp only [Finset.mul_sum, displacement_char_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hv := char_sum ((dotHom w).comp C)
      change (∑ v : Bits κ, sign (dot w (C v))) = if ∀ v, dot w (C v) = 0 then D else 0 at hv
      rw [hv]
      by_cases hp : reindex p w = w <;> by_cases hc : ∀ v, dot w (C v) = 0 <;>
        simp [hp, hc, B, mul_comm, mul_left_comm]

/- A weighted form of the orbit-counting lemma, with an equivariant twist. -/

open MulAction

open Classical in
private theorem sum_fixed_weight {G X : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X]
    [MulAction G X] (c : X → X) (w : X → ℚ) (x : X) :
    (∑ g : G, if g • x = c x then w x else 0) =
      if c x ∈ orbit G x then (Nat.card (stabilizer G x) : ℚ) * w x else 0 := by
  classical
  by_cases h : c x ∈ orbit G x
  · obtain ⟨g, hg⟩ := mem_orbit_iff.mp h
    have e : stabilizer G x ≃ {a : G // a • x = c x} :=
      (Equiv.mulLeft g).subtypeEquiv (fun a => by
        change a • x = x ↔ (g * a) • x = c x
        rw [mul_smul, ← hg]
        exact ⟨congrArg (g • ·), fun h' => by simpa using congrArg (g⁻¹ • ·) h'⟩)
    letI : Fintype (stabilizer G x) := Fintype.ofFinite _
    have hc : Fintype.card {a : G // a • x = c x} = Nat.card (stabilizer G x) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr e]
    rw [if_pos h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, hc]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun g _ => if_neg fun hg => h (mem_orbit_iff.mpr ⟨g, hg⟩)

open Classical in
private theorem weighted_orbit_count {G X : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X]
    [MulAction G X] [Fintype (orbitRel.Quotient G X)]
    (c : X → X) (hc : ∀ (g : G) x, c (g • x) = g • c x)
    (w : X → ℚ) (hw : ∀ (g : G) x, w (g • x) = w x) :
    (∑ g : G, ∑ x : X, if g • x = c x then w x else 0) =
      (Fintype.card G : ℚ) * ∑ q : orbitRel.Quotient G X,
        if c q.out ∈ q.orbit then w q.out else 0 := by
  classical
  letI (q : orbitRel.Quotient G X) : Fintype q.orbit := Fintype.ofFinite _
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    (∑ x : X, ∑ g : G, if g • x = c x then w x else 0) =
        ∑ q : orbitRel.Quotient G X, ∑ x : q.orbit, ∑ g : G,
          if g • (x : X) = c x then w x else 0 := by
      conv_rhs => rw [← Fintype.sum_sigma']
      apply Fintype.sum_equiv (selfEquivSigmaOrbits' G X)
      intro x
      rfl
    _ = ∑ q : orbitRel.Quotient G X, (Fintype.card G : ℚ) *
          (if c q.out ∈ q.orbit then w q.out else 0) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      have ho : q.orbit = orbit G q.out := orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq'
      have hsum (x : q.orbit) :
          (∑ g : G, if g • (x : X) = c x then w x else 0) =
            (∑ g : G, if g • q.out = c q.out then w q.out else 0) := by
        have hx : (x : X) ∈ orbit G q.out :=
          (congrArg (fun s : Set X => (x : X) ∈ s) ho).mp x.property
        obtain ⟨t, ht⟩ := mem_orbit_iff.mp hx
        refine Fintype.sum_equiv (((Equiv.mulLeft t⁻¹).trans (Equiv.mulRight t)) : G ≃ G) _ _ ?_
        intro g
        have hiff : g • (x : X) = c x ↔ (t⁻¹ * g * t) • q.out = c q.out := by
          rw [← ht, hc, mul_smul, mul_smul]
          exact ⟨fun h => by simp [h], fun h => by simpa using congrArg (t • ·) h⟩
        simp [← hiff, ← ht, hw]
      simp_rw [hsum]
      rw [sum_fixed_weight, Finset.sum_const, nsmul_eq_mul]
      have hcard : Fintype.card q.orbit * Nat.card (stabilizer G q.out) = Fintype.card G := by
        letI : Fintype (orbit G q.out) := Fintype.ofFinite _
        letI : Fintype (stabilizer G q.out) := Fintype.ofFinite _
        rw [Fintype.card_congr (Equiv.setCongr ho), Nat.card_eq_fintype_card,
          card_orbit_mul_card_stabilizer_eq_card_group]
      have hcq : c q.out ∈ q.orbit ↔ c q.out ∈ orbit G q.out := by
        rw [ho]
      rw [hcq]
      split_ifs
      · rw [← mul_assoc, ← Nat.cast_mul]
        change (↑(Fintype.card q.orbit * Nat.card (stabilizer G q.out)) : ℚ) * _ = _
        rw [hcard]
      · ring

/- Vertex permutations and cut translations act on binary edge vectors. -/

open Sym2

private abbrev Edge (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}

private def edgePerm {V : Type*} (p : Equiv.Perm V) : Equiv.Perm (Edge V) where
  toFun e := ⟨e.1.map p, fun h => e.2 ((Sym2.isDiag_map p.injective).mp h)⟩
  invFun e := ⟨e.1.map p.symm, fun h => e.2 ((Sym2.isDiag_map p.symm.injective).mp h)⟩
  left_inv e := by
    apply Subtype.ext
    change (e.1.map p).map p.symm = e.1
    rw [Sym2.map_map, p.symm_comp_self, Sym2.map_id]
    rfl
  right_inv e := by
    apply Subtype.ext
    change (e.1.map p.symm).map p = e.1
    rw [Sym2.map_map, p.self_comp_symm, Sym2.map_id]
    rfl

private def relabel {V : Type*} (p : Equiv.Perm V) (x : Bits (Edge V)) : Bits (Edge V) :=
  reindex (edgePerm p) x

private theorem relabel_one {V : Type*} (x : Bits (Edge V)) : relabel 1 x = x := by
  funext e
  apply congrArg x
  apply Subtype.ext
  change e.1.map id = e.1
  rw [Sym2.map_id]
  rfl

private theorem relabel_mul {V : Type*} (p q : Equiv.Perm V) (x : Bits (Edge V)) :
    relabel (p * q) x = relabel p (relabel q x) := by
  funext e
  apply congrArg x
  apply Subtype.ext
  change e.1.map ((p * q).symm : V → V) = (e.1.map p.symm).map q.symm
  rw [Sym2.map_map]
  rfl

private theorem relabel_add {V : Type*} (p : Equiv.Perm V) (x y : Bits (Edge V)) :
    relabel p (x + y) = relabel p x + relabel p y := rfl

private instance edgeAct (V : Type*) : MulAction (Equiv.Perm V) (Bits (Edge V)) where
  smul := relabel
  one_smul := relabel_one
  mul_smul := relabel_mul

private def cutValue {V : Type*} (v : Bits V) : Sym2 V → ZMod 2 :=
  Sym2.lift ⟨fun a b => v a + v b, fun a b => add_comm (v a) (v b)⟩

private def cut {V : Type*} : Bits V →+ Bits (Edge V) where
  toFun v e := cutValue v e.1
  map_zero' := by
    funext e
    change cutValue 0 e.1 = 0
    induction e.1 using Sym2.ind with
    | h a b => simp [cutValue]
  map_add' x y := by
    funext e
    change cutValue (x + y) e.1 = cutValue x e.1 + cutValue y e.1
    induction e.1 using Sym2.ind with
    | h a b => simp [cutValue, add_add_add_comm]

private theorem cut_relabel {V : Type*} (p : Equiv.Perm V) (v : Bits V) :
    cut (reindex p v) = relabel p (cut v) := by
  funext e
  change cutValue (reindex p v) e.1 = cutValue v (e.1.map p.symm)
  induction e.1 using Sym2.ind with
  | h a b => simp [cutValue, reindex]

private def switchHom (V : Type*) : Equiv.Perm V →* MulAut (Multiplicative (Bits V)) where
  toFun p :=
    { toFun := fun v => Multiplicative.ofAdd (reindex p v.toAdd)
      invFun := fun v => Multiplicative.ofAdd (reindex p.symm v.toAdd)
      left_inv := by intro v; apply Multiplicative.toAdd.injective; funext i; simp [reindex]
      right_inv := by intro v; apply Multiplicative.toAdd.injective; funext i; simp [reindex]
      map_mul' := fun _ _ => rfl }
  map_one' := by ext v; rfl
  map_mul' := by intros p q; ext v; rfl

private abbrev SwitchGroup (V : Type*) :=
  SemidirectProduct (Multiplicative (Bits V)) (Equiv.Perm V) (switchHom V)

private def switchEquiv (V : Type*) : SwitchGroup V ≃ Bits V × Equiv.Perm V where
  toFun a := (a.left.toAdd, a.right)
  invFun a := ⟨Multiplicative.ofAdd a.1, a.2⟩
  left_inv := by intro a; cases a; rfl
  right_inv := by intro a; cases a; rfl

private noncomputable instance switchFintype (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype (SwitchGroup V) := Fintype.ofEquiv _ (switchEquiv V).symm

private instance switchAct (V : Type*) : MulAction (SwitchGroup V) (Bits (Edge V)) where
  smul g x := cut g.left.toAdd + relabel g.right x
  one_smul x := by
    change cut 0 + relabel 1 x = x
    rw [map_zero, zero_add, relabel_one]
  mul_smul g h x := by
    change cut (g.left.toAdd + reindex g.right h.left.toAdd) + relabel (g.right * h.right) x = _
    simp only [map_add, cut_relabel, relabel_mul]
    change _ = cut g.left.toAdd + relabel g.right (cut h.left.toAdd + relabel h.right x)
    rw [relabel_add, add_assoc]

private def allEdges (V : Type*) : Bits (Edge V) := fun _ => 1

private theorem complement_commutes {V : Type*} (g : SwitchGroup V) (x : Bits (Edge V)) :
    allEdges V + g • x = g • (allEdges V + x) := by
  change allEdges V + (cut g.left.toAdd + relabel g.right x) =
    cut g.left.toAdd + relabel g.right (allEdges V + x)
  rw [relabel_add, show relabel g.right (allEdges V) = allEdges V by rfl]
  abel

/- These vectors represent Seidel matrices or simple graphs. -/

private def edgePair {V : Type*} (i j : V) (h : i ≠ j) : Edge V :=
  ⟨s(i, j), by simpa using h⟩

private theorem edge_ind {V : Type*} {P : Edge V → Prop}
    (h : ∀ i j (hij : i ≠ j), P (edgePair i j hij)) (e : Edge V) : P e := by
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.ind (fun i j he => ?_) e
  exact h i j (by simpa using he)

private def isign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private theorem isign_add (a b : ZMod 2) : isign (a + b) = isign a * isign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [isign, show (1 : ZMod 2) + 1 = 0 by decide]

private theorem isign_injective : Function.Injective isign := by
  intro a b h
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp_all [isign]

private noncomputable def seidelOf {n : ℕ} (x : Bits (Edge (Fin n))) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if h : i ≠ j then isign (x (edgePair i j h)) else 0

private theorem seidel_injective {n : ℕ} : Function.Injective (seidelOf (n := n)) := by
  intro x y h
  funext e
  refine edge_ind (P := fun e => x e = y e) (fun i j hij => ?_) e
  exact isign_injective (by simpa [seidelOf, hij] using congrFun (congrFun h i) j)

open OMA.S_oeis_a263626

private theorem seidel_valid {n : ℕ} (x : Bits (Edge (Fin n))) : IsSeidel (seidelOf x) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp [seidelOf]
  have hji : j ≠ i := Ne.symm hij
  have he : edgePair i j hij = edgePair j i hji := Subtype.ext Sym2.eq_swap
  simp [seidelOf, hij, hji, he, isign]
  exact em _

private theorem seidel_surj {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ} (hS : IsSeidel S) :
    ∃ x, seidelOf x = S := by
  let x : Bits (Edge (Fin n)) := fun e => Sym2.lift
    ⟨fun i j => if S i j = 1 then 0 else 1, fun i j => by simp only [(hS i j).1]⟩ e.1
  refine ⟨x, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [seidelOf] using ((hS i i).2.1 rfl).symm
  rcases (hS i j).2.2 hij with hs | hs <;>
    simp [seidelOf, hij, x, edgePair, hs, isign]

private theorem seidel_complement {n : ℕ} (x : Bits (Edge (Fin n))) :
    seidelOf (allEdges _ + x) = -seidelOf x := by
  ext i j
  by_cases hij : i = j
  · simp [seidelOf, hij]
  · simp only [seidelOf, dif_pos hij, Pi.add_apply, allEdges, Matrix.neg_apply]
    rw [isign_add]
    by_cases h : x (edgePair i j hij) = 0 <;> simp [isign, h]

private theorem seidel_switch {n : ℕ} (g : SwitchGroup (Fin n)) (x : Bits (Edge (Fin n)))
    (i j : Fin n) : seidelOf (g • x) i j = isign (g.left.toAdd i) * isign (g.left.toAdd j) *
        seidelOf x (g.right.symm i) (g.right.symm j) := by
  by_cases hij : i = j
  · subst j
    simp [seidelOf]
  have hp : g.right.symm i ≠ g.right.symm j := fun h => hij (g.right.symm.injective h)
  simp only [seidelOf, dif_pos hij, dif_pos hp]
  change isign (cutValue g.left.toAdd s(i, j) + x (edgePair (g.right.symm i) (g.right.symm j) hp)) = _
  rw [isign_add, cutValue, Sym2.lift_mk, isign_add]

private theorem seidel_eqv {n : ℕ} (x y : Bits (Edge (Fin n))) :
    SEquiv (seidelOf x) (seidelOf y) ↔ x ∈ orbit (SwitchGroup (Fin n)) y := by
  constructor
  · rintro ⟨p, eps, heps, h⟩
    let v : Bits (Fin n) := fun i => if eps i = 1 then 0 else 1
    let g : SwitchGroup (Fin n) := ⟨Multiplicative.ofAdd v, p.symm⟩
    refine mem_orbit_iff.mpr ⟨g, seidel_injective ?_⟩
    have hsign (i) : isign (v i) = eps i := by
      rcases heps i with hi | hi <;> simp [v, hi, isign]
    ext i j
    rw [seidel_switch]
    change isign (v i) * isign (v j) * seidelOf y (p i) (p j) = _
    rw [hsign, hsign, h]
  · rintro ⟨g, rfl⟩
    refine ⟨g.right.symm, fun i => isign (g.left.toAdd i), ?_, seidel_switch g y⟩
    intro i
    change isign (g.left.toAdd i) = 1 ∨ isign (g.left.toAdd i) = -1
    unfold isign
    split <;> simp

private def graphOf {V : Type*} (x : Bits (Edge V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ h : ¬ e.IsDiag, x ⟨e, h⟩ = 1}

private theorem graph_edge {V : Type*} (x : Bits (Edge V)) (e : Edge V) :
    e.1 ∈ (graphOf x).edgeSet ↔ x e = 1 := by
  simp [graphOf, e.2]

private theorem graph_adj {V : Type*} (x : Bits (Edge V)) {i j : V} (h : i ≠ j) :
    (graphOf x).Adj i j ↔ x (edgePair i j h) = 1 := by
  rw [← SimpleGraph.mem_edgeSet]
  exact graph_edge x (edgePair i j h)

private theorem bit_eq_iff {a b : ZMod 2} : a = b ↔ (a = 1 ↔ b = 1) := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp

private theorem graph_injective {V : Type*} : Function.Injective (graphOf (V := V)) := by
  intro x y h
  funext e
  rw [bit_eq_iff, ← graph_edge, ← graph_edge, h]

private theorem graph_surj {V : Type*} (G : SimpleGraph V) : ∃ x, graphOf x = G := by
  classical
  let x : Bits (Edge V) := fun e => if e.1 ∈ G.edgeSet then 1 else 0
  refine ⟨x, ?_⟩
  ext i j
  by_cases h : i = j
  · subst j
    simp
  · simp [graph_adj x h, x, edgePair, SimpleGraph.mem_edgeSet]

private theorem graph_iso_iff {V : Type*} (x y : Bits (Edge V)) :
    Nonempty (graphOf x ≃g graphOf y) ↔ x ∈ orbit (Equiv.Perm V) y := by
  constructor
  · rintro ⟨e⟩
    refine mem_orbit_iff.mpr ⟨e.toEquiv.symm, ?_⟩
    funext a
    refine edge_ind (P := fun a => (e.toEquiv.symm • y) a = x a) (fun i j hij => ?_) a
    change y (edgePair (e i) (e j) (fun h => hij (e.toEquiv.injective h))) = x (edgePair i j hij)
    rw [bit_eq_iff, ← graph_adj, ← graph_adj, e.map_rel_iff]
  · rintro ⟨p, rfl⟩
    refine ⟨{ toEquiv := p.symm, map_rel_iff' := ?_ }⟩
    intro i j
    by_cases hij : i = j
    · subst j
      simp
    · have hp : p.symm i ≠ p.symm j := fun h => hij (p.symm.injective h)
      rw [graph_adj _ hp, graph_adj _ hij]
      rfl

/- Vectors orthogonal to all cuts represent graphs of even degree. -/

private theorem cut_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (v : Bits V) (e : Edge V) :
    cut v e = ∑ i : V, if i ∈ e.1 then v i else 0 := by
  refine edge_ind (P := fun e => cut v e = ∑ i : V, if i ∈ e.1 then v i else 0)
    (fun i j hij => ?_) e
  change cutValue v s(i, j) = ∑ a : V, if a ∈ s(i, j) then v a else 0
  rw [cutValue, Sym2.lift_mk, ← Finset.sum_filter]
  have h : (Finset.univ.filter fun a : V => a ∈ s(i, j)) = {i, j} := by
    ext a
    simp
  rw [h, Finset.sum_insert (by simp [hij]), Finset.sum_singleton]

private def degreeBits {V : Type*} [Fintype V] [DecidableEq V] (x : Bits (Edge V)) : Bits V :=
  fun i => ∑ e : Edge V, if i ∈ e.1 then x e else 0

private theorem dot_cut {V : Type*} [Fintype V] [DecidableEq V] (x : Bits (Edge V)) (v : Bits V) :
    dot x (cut v) = dot (degreeBits x) v := by
  simp only [dot, cut_eq_sum, Finset.mul_sum, degreeBits, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  split <;> simp_all

private theorem edge_indicator_sum {V : Type*} [Fintype V] [DecidableEq V] (S : Set (Sym2 V))
    [DecidablePred (· ∈ S)] (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    (∑ e : Edge V, if e.1 ∈ S then (1 : ZMod 2) else 0) = (S.ncard : ZMod 2) := by
  classical
  let e : {e : Edge V // e.1 ∈ S} ≃ S :=
    { toFun := fun a => ⟨a.1.1, a.2⟩
      invFun := fun a => ⟨⟨a, hS a a.2⟩, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Finset.sum_boole, ← Fintype.card_subtype, Fintype.card_congr e, Set.ncard_eq_toFinset_card',
    Set.toFinset_card]

private theorem degreeBits_count {V : Type*} [Fintype V] [DecidableEq V] (x : Bits (Edge V)) (i : V) :
    degreeBits x i = ((graphOf x).neighborSet i).ncard := by
  classical
  calc
    degreeBits x i = ∑ e : Edge V, if e.1 ∈ (graphOf x).incidenceSet i then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases bit_cases (x e) with he | he <;> by_cases hi : i ∈ e.1 <;>
        simp [SimpleGraph.incidenceSet, graph_edge, he, hi]
    _ = (((graphOf x).incidenceSet i).ncard : ZMod 2) :=
      edge_indicator_sum ((graphOf x).incidenceSet i)
        (fun _ he => (graphOf x).not_isDiag_of_mem_edgeSet he.1)
    _ = (((graphOf x).neighborSet i).ncard : ZMod 2) := by
      rw [Set.ncard_congr' ((graphOf x).incidenceSetEquivNeighborSet i)]

private def EvenBits {V : Type*} [Fintype V] [DecidableEq V] (x : Bits (Edge V)) : Prop :=
  ∀ v : Bits V, dot x (cut v) = 0

private theorem evenBits_iff {V : Type*} [Fintype V] [DecidableEq V] (x : Bits (Edge V)) :
    EvenBits x ↔ ∀ i : V, Even ((graphOf x).neighborSet i).ncard := by
  simp only [EvenBits, dot_cut, dot_all_zero, funext_iff, Pi.zero_apply, degreeBits_count,
    ZMod.natCast_eq_zero_iff_even]

private theorem evenBits_relabel {V : Type*} [Fintype V] [DecidableEq V] (p : Equiv.Perm V)
    {x : Bits (Edge V)} (hx : EvenBits x) : EvenBits (relabel p x) := by
  intro v
  have h := dot_reindex (edgePerm p) (cut v) x
  rw [dot_comm _ (reindex _ _), dot_comm _ x] at h
  change dot (relabel p x) (cut v) = dot x (relabel p.symm (cut v)) at h
  rw [h, ← cut_relabel]
  exact hx (reindex p.symm v)

private abbrev EvenGraphBits (V : Type*) [Fintype V] [DecidableEq V] := {x : Bits (Edge V) // EvenBits x}

private instance evenGraphAct (V : Type*) [Fintype V] [DecidableEq V] :
    MulAction (Equiv.Perm V) (EvenGraphBits V) where
  smul p x := ⟨relabel p x, evenBits_relabel p x.2⟩
  one_smul x := by
    apply Subtype.ext
    exact relabel_one x.1
  mul_smul p q x := by
    apply Subtype.ext
    exact relabel_mul p q x.1

private theorem sign_natCast (k : ℕ) : sign (k : ZMod 2) = (-1 : ℚ) ^ k := by
  induction k with
  | zero => exact sign_zero
  | succ k ih => rw [Nat.cast_succ, sign_add, ih, pow_succ]; rfl

private theorem edge_weight {V : Type*} [Fintype V] [DecidableEq V] (x : Bits (Edge V)) :
    sign (dot x (allEdges V)) = (-1 : ℚ) ^ (graphOf x).edgeSet.ncard := by
  classical
  suffices h : dot x (allEdges V) = ((graphOf x).edgeSet.ncard : ZMod 2) by rw [h, sign_natCast]
  calc
    dot x (allEdges V) = ∑ e : Edge V, if e.1 ∈ (graphOf x).edgeSet then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases bit_cases (x e) with he | he <;> simp [graph_edge, he, allEdges]
    _ = _ := edge_indicator_sum _ (fun _ => (graphOf x).not_isDiag_of_mem_edgeSet)

private theorem edge_weight_relabel {V : Type*} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (x : Bits (Edge V)) :
    sign (dot (relabel p x) (allEdges V)) = sign (dot x (allEdges V)) := by
  rw [dot_comm, relabel, dot_reindex, show reindex (edgePerm p).symm (allEdges V) = allEdges V by rfl, dot_comm]

/- The equivalence classes in the statement are images of the orbit quotients. -/

private theorem orbit_image_injective {G X Y : Type*} [Group G] [MulAction G X]
    (f : X → Y) (hf : Function.Injective f) :
    Function.Injective (fun q : orbitRel.Quotient G X => f '' q.orbit) := by
  intro p q h
  apply orbitRel.Quotient.orbit_injective
  apply (Set.image_injective.mpr hf)
  exact h

private theorem image_count {X Y : Type*} [Fintype X] (f : X → Y) (hf : Function.Injective f)
    (P : X → Prop) [DecidablePred P] :
    ((f '' {x | P x}).ncard : ℚ) = ∑ x : X, if P x then (1 : ℚ) else 0 := by
  classical
  rw [Set.ncard_image_of_injective _ hf, Finset.sum_boole, ← Fintype.card_subtype,
    Set.ncard_eq_toFinset_card', Set.toFinset_card]
  congr 1

private theorem seidel_class {n : ℕ} (x : Bits (Edge (Fin n))) :
    seidelOf '' orbit (SwitchGroup (Fin n)) x = {T | IsSeidel T ∧ SEquiv (seidelOf x) T} := by
  ext T
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨seidel_valid y, (seidel_eqv x y).mpr (mem_orbit_symm.mp hy)⟩
  · rintro ⟨hT, h⟩
    obtain ⟨y, rfl⟩ := seidel_surj hT
    exact ⟨y, mem_orbit_symm.mp ((seidel_eqv x y).mp h), rfl⟩

private theorem complement_mem_orbit {V : Type*} {x y : Bits (Edge V)}
    (hxy : x ∈ orbit (SwitchGroup V) y) :
    allEdges V + x ∈ orbit (SwitchGroup V) x ↔ allEdges V + y ∈ orbit (SwitchGroup V) y := by
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hxy
  rw [complement_commutes, orbit_smul]
  exact ⟨fun h => by simpa using mapsTo_smul_orbit g⁻¹ y h, fun h => mapsTo_smul_orbit g y h⟩

private abbrev SwitchClasses (n : ℕ) := orbitRel.Quotient (SwitchGroup (Fin n)) (Bits (Edge (Fin n)))

open Classical in
private theorem seidel_count (n : ℕ) [Fintype (SwitchClasses n)] :
    (a n : ℚ) = ∑ q : SwitchClasses n, if allEdges (Fin n) + q.out ∈ q.orbit then 1 else 0 := by
  classical
  let f (q : SwitchClasses n) := seidelOf '' q.orbit
  have hf : Function.Injective f := orbit_image_injective seidelOf seidel_injective
  rw [← image_count f hf (fun q => allEdges (Fin n) + q.out ∈ q.orbit)]
  unfold a
  apply congrArg (fun s : Set (Set (Matrix (Fin n) (Fin n) ℤ)) => (s.ncard : ℚ))
  ext C
  constructor
  · rintro ⟨S, hS, hc, rfl⟩
    obtain ⟨x, rfl⟩ := seidel_surj hS
    let q : SwitchClasses n := Quotient.mk'' x
    refine ⟨q, ?_, seidel_class x⟩
    have hxo : x ∈ orbit (SwitchGroup (Fin n)) q.out := Quotient.exact (Quotient.out_eq' q).symm
    change allEdges (Fin n) + q.out ∈ q.orbit
    rw [orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq', ← complement_mem_orbit hxo]
    have hc' : SEquiv (seidelOf x) (seidelOf (allEdges (Fin n) + x)) := by
      simpa only [seidel_complement] using hc
    exact mem_orbit_symm.mp ((seidel_eqv _ _).mp hc')
  · rintro ⟨q, hq, rfl⟩
    change allEdges (Fin n) + q.out ∈ q.orbit at hq
    rw [orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq'] at hq
    refine ⟨seidelOf q.out, seidel_valid _, ?_, ?_⟩
    · rw [← seidel_complement, seidel_eqv]
      exact mem_orbit_symm.mp hq
    · exact (congrArg (fun S => seidelOf '' S)
        (orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq')).trans (seidel_class _)

private def evenGraph {V : Type*} [Fintype V] [DecidableEq V] (x : EvenGraphBits V) : SimpleGraph V :=
  graphOf x.1

private theorem evenGraph_injective {V : Type*} [Fintype V] [DecidableEq V] :
    Function.Injective (evenGraph (V := V)) := fun _ _ h => Subtype.ext (graph_injective h)

private theorem evenGraph_iso {V : Type*} [Fintype V] [DecidableEq V] (x y : EvenGraphBits V) :
    Nonempty (evenGraph x ≃g evenGraph y) ↔ x ∈ orbit (Equiv.Perm V) y := by
  rw [evenGraph, evenGraph, graph_iso_iff]
  constructor
  · rintro ⟨p, hp⟩
    change relabel p y.1 = x.1 at hp
    refine mem_orbit_iff.mpr ⟨p, Subtype.ext ?_⟩
    exact hp
  · rintro ⟨p, hp⟩
    have h := congrArg (fun r : EvenGraphBits V => r.1) hp
    change relabel p y.1 = x.1 at h
    exact mem_orbit_iff.mpr ⟨p, h⟩

private theorem graph_class {V : Type*} [Fintype V] [DecidableEq V] (x : EvenGraphBits V) :
    evenGraph '' orbit (Equiv.Perm V) x = {H | Nonempty (evenGraph x ≃g H)} := by
  ext H
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (evenGraph_iso x y).mpr (mem_orbit_symm.mp hy)
  · rintro ⟨e⟩
    obtain ⟨y, rfl⟩ := graph_surj H
    have hy : EvenBits y := (evenBits_iff y).mpr fun i => by
      have h₁ := (evenBits_iff x.1).mp x.2 (e.symm i)
      change Even ((evenGraph x).neighborSet (e.symm i)).ncard at h₁
      rw [Set.ncard_congr' (e.mapNeighborSet (e.symm i)), e.apply_symm_apply] at h₁
      exact h₁
    exact ⟨⟨y, hy⟩, mem_orbit_symm.mp ((evenGraph_iso x ⟨y, hy⟩).mp ⟨e⟩), rfl⟩

private abbrev GraphClasses (n : ℕ) := orbitRel.Quotient (Equiv.Perm (Fin n)) (EvenGraphBits (Fin n))

private noncomputable def numEdges {n : ℕ} (q : GraphClasses n) : ℕ := (evenGraph q.out).edgeSet.ncard

open Classical in
private theorem graph_count (n k : ℕ) [Fintype (GraphClasses n)] :
    (T n k : ℚ) = ∑ q : GraphClasses n, if numEdges q = k then 1 else 0 := by
  classical
  let f (q : GraphClasses n) := evenGraph '' q.orbit
  have hf : Function.Injective f := orbit_image_injective evenGraph evenGraph_injective
  rw [← image_count f hf (fun q => numEdges q = k)]
  unfold T
  apply congrArg (fun s : Set (Set (SimpleGraph (Fin n))) => (s.ncard : ℚ))
  ext C
  constructor
  · rintro ⟨G, hG, hk, rfl⟩
    obtain ⟨x, rfl⟩ := graph_surj G
    let y : EvenGraphBits (Fin n) := ⟨x, (evenBits_iff x).mpr hG⟩
    let q : GraphClasses n := Quotient.mk'' y
    refine ⟨q, ?_, graph_class y⟩
    have hyo : y ∈ orbit (Equiv.Perm (Fin n)) q.out := Quotient.exact (Quotient.out_eq' q).symm
    obtain ⟨iso⟩ := (evenGraph_iso y q.out).mpr hyo
    change (evenGraph q.out).edgeSet.ncard = k
    rw [← Set.ncard_congr' iso.mapEdgeSet]
    exact hk
  · rintro ⟨q, hq, rfl⟩
    refine ⟨evenGraph q.out, (evenBits_iff q.out.1).mp q.out.2, hq, ?_⟩
    exact (congrArg (fun S => evenGraph '' S)
      (orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq')).trans (graph_class _)

private theorem numEdges_le {n : ℕ} (q : GraphClasses n) : numEdges q ≤ n * (n - 1) / 2 := by
  classical
  unfold numEdges
  rw [Set.ncard_eq_toFinset_card' _]
  change (evenGraph q.out).edgeFinset.card ≤ _
  simpa [Nat.choose_two_right] using (evenGraph q.out).card_edgeFinset_le_card_choose_two

/- Compare the two weighted orbit counts and group even graphs by edge count. -/

open Classical in
private theorem compare_fixed_sums (n : ℕ) [Fintype (EvenGraphBits (Fin n))] :
    (∑ g : SwitchGroup (Fin n), ∑ x : Bits (Edge (Fin n)),
        if g • x = allEdges (Fin n) + x then (1 : ℚ) else 0) =
      (Fintype.card (Bits (Fin n)) : ℚ) *
        ∑ p : Equiv.Perm (Fin n), ∑ y : EvenGraphBits (Fin n),
          if p • y = y then sign (dot y.1 (allEdges (Fin n))) else 0 := by
  classical
  calc
    _ = ∑ p : Equiv.Perm (Fin n), ∑ v : Bits (Fin n), ∑ x : Bits (Edge (Fin n)),
          if cut v + relabel p x = allEdges (Fin n) + x then (1 : ℚ) else 0 := by
      let f (v : Bits (Fin n)) (p : Equiv.Perm (Fin n)) :=
        ∑ x : Bits (Edge (Fin n)), if cut v + relabel p x = allEdges (Fin n) + x then (1 : ℚ) else 0
      calc
        _ = ∑ z : Bits (Fin n) × Equiv.Perm (Fin n), f z.1 z.2 :=
          Fintype.sum_equiv (switchEquiv _) _ _ fun _ => rfl
        _ = ∑ v, ∑ p, f v p := Fintype.sum_prod_type' f
        _ = _ := Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [show (∑ v : Bits (Fin n), ∑ x : Bits (Edge (Fin n)),
            if cut v + relabel p x = allEdges (Fin n) + x then (1 : ℚ) else 0) = _ from
        affine_count (edgePerm p) cut (allEdges (Fin n))]
      congr 1
      let f (y : Bits (Edge (Fin n))) :=
        if relabel p y = y then sign (dot y (allEdges (Fin n))) else 0
      have hf : (∑ y ∈ Finset.univ.filter EvenBits, f y) =
          ∑ y : EvenGraphBits (Fin n), f y.1 := Finset.sum_subtype _ (by simp) f
      have he (y : EvenGraphBits (Fin n)) : (p • y = y) ↔ relabel p y.1 = y.1 := Subtype.ext_iff
      simp_rw [he]
      change _ = ∑ y : EvenGraphBits (Fin n), f y.1
      rw [← hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : ∀ v : Bits (Fin n), dot y (cut v) = 0 <;>
        by_cases hp : reindex (edgePerm p) y = y <;> simp [f, relabel, EvenBits, hp, hy]

private theorem alternating_count (n : ℕ) [Fintype (GraphClasses n)] :
    (∑ q : GraphClasses n, (-1 : ℚ) ^ numEdges q) =
      ∑ k ∈ Finset.range (n * (n - 1) / 2 + 1), (-1 : ℚ) ^ k * (T n k : ℚ) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset (GraphClasses n)))
      (t := Finset.range (n * (n - 1) / 2 + 1)) (g := numEdges)
      (fun q _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (numEdges_le q))) (fun k => (-1 : ℚ) ^ k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [graph_count, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem solution_eq (n : ℕ) :
    (a n : ℤ) = ∑ k ∈ Finset.range (n * (n - 1) / 2 + 1), (-1) ^ k * (T n k : ℤ) := by
  classical
  letI : Fintype (SwitchClasses n) := Fintype.ofFinite _
  letI : Fintype (EvenGraphBits (Fin n)) := Fintype.ofFinite _
  letI : Fintype (GraphClasses n) := Fintype.ofFinite _
  have hs := weighted_orbit_count (G := SwitchGroup (Fin n))
    (fun x => allEdges (Fin n) + x) complement_commutes (fun _ => 1) (fun _ _ => rfl)
  have hg := weighted_orbit_count (G := Equiv.Perm (Fin n)) (X := EvenGraphBits (Fin n)) id
    (fun _ _ => rfl) (fun x => sign (dot x.1 (allEdges (Fin n))))
    (fun p x => edge_weight_relabel p x.1)
  have hmem (q : GraphClasses n) : q.out ∈ q.orbit :=
    orbitRel.Quotient.mem_orbit.mpr (Quotient.out_eq' q)
  simp only [id_eq, hmem, if_true] at hg
  rw [← seidel_count n] at hs
  have hcard : Fintype.card (SwitchGroup (Fin n)) =
      Fintype.card (Bits (Fin n)) * Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_congr (switchEquiv _), Fintype.card_prod]
  rw [compare_fixed_sums n, hg, hcard, Nat.cast_mul, ← mul_assoc] at hs
  have hpos : (0 : ℚ) < (Fintype.card (Bits (Fin n)) : ℚ) * (Fintype.card (Equiv.Perm (Fin n)) : ℚ) :=
    mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)
  have h := mul_left_cancel₀ hpos.ne' hs.symm
  simp only [edge_weight] at h
  change (a n : ℚ) = ∑ q : GraphClasses n, (-1 : ℚ) ^ numEdges q at h
  rw [alternating_count] at h
  exact_mod_cast h

end OMA.P_oeis_a263626

theorem OMA.solution : type_of% @OMA.S_oeis_a263626.main := by
  intro n _
  exact OMA.P_oeis_a263626.solution_eq n
