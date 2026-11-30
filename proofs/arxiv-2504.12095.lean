import OMAStatements.S_arxiv_2504_12095
import Mathlib

namespace OMA.P_arxiv_2504_12095

open OMA.S_arxiv_2504_12095

private def hasBit (seen i : ℕ) : Bool := decide (seen / 2 ^ i % 2 = 1)

private theorem hasBit_eq (seen i : ℕ) : hasBit seen i = seen.testBit i :=
  Nat.testBit_eq_decide_div_mod_eq.symm

private def mark (seen : ℕ) (v : Fin 54) : ℕ := seen + 2 ^ v.val

private theorem add_eq_or (x y : ℕ) (h : x &&& y = 0) : x + y = x ||| y := by
  let width := x + y + 1
  have hx : x < 2 ^ width := by
    have hpow := Nat.lt_two_pow_self (n := width)
    dsimp [width] at *
    omega
  have hy : y < 2 ^ width := by
    have hpow := Nat.lt_two_pow_self (n := width)
    dsimp [width] at *
    omega
  let a := BitVec.ofNat width x
  let b := BitVec.ofNat width y
  have ha : a.toNat = x := Nat.mod_eq_of_lt hx
  have hb : b.toNat = y := Nat.mod_eq_of_lt hy
  have hab : a &&& b = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [ha, hb, h]
  have e := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero a b hab)
  rw [BitVec.toNat_add_of_and_eq_zero hab, BitVec.toNat_or, ha, hb] at e
  exact e

private theorem testBit_mark (seen : ℕ) (v w : Fin 54) (hfree : seen.testBit v.val ≠ true) :
    (mark seen v).testBit w.val = true ↔ seen.testBit w.val = true ∨ v = w := by
  have hand : seen &&& 2 ^ v.val = 0 := by
    simp [Nat.and_two_pow, Bool.eq_false_of_not_eq_true hfree]
  rw [mark, add_eq_or _ _ hand, Nat.testBit_lor, Bool.or_eq_true]
  by_cases h : v = w
  · simp [h]
  · simp [Nat.testBit_two_pow_of_ne (show v.val ≠ w.val from fun he => h (Fin.ext he)), h]

-- Pack the omitted line indices as base-64 digits, one per point.
private def store (matching p : ℕ) (line : Fin 54) : ℕ :=
  matching + 64 ^ p * line.val

private def omitted (matching p : ℕ) : ℕ := matching / 64 ^ p % 64

private theorem store_lt (matching p : ℕ) (line : Fin 54) (h : matching < 64 ^ p) :
    store matching p line < 64 ^ (p + 1) := by
  have hb := Nat.mul_le_mul_left (64 ^ p) (show line.val + 1 ≤ 64 by
    have := line.isLt
    omega)
  rw [Nat.mul_add, Nat.mul_one] at hb
  rw [store, pow_succ]
  omega

private theorem omitted_store_same (matching p : ℕ) (line : Fin 54)
    (h : matching < 64 ^ p) : omitted (store matching p line) p = line.val := by
  rw [omitted, store, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add,
    Nat.mod_eq_of_lt (show line.val < 64 from line.isLt.trans (by decide))]

private theorem omitted_store_earlier (matching p q : ℕ) (line : Fin 54) (hq : q < p) :
    omitted (store matching p line) q = omitted matching q := by
  have hp : p = q + 1 + (p - q - 1) := by omega
  have he : 64 ^ p = 64 ^ q * (64 * 64 ^ (p - q - 1)) := by
    conv_lhs => rw [hp]
    rw [pow_add, pow_succ]
    ring
  rw [omitted, omitted, store, he, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  rw [show 64 * 64 ^ (p - q - 1) * line.val = 64 * (64 ^ (p - q - 1) * line.val) by ring,
    Nat.add_mul_mod_self_left]

private def keptNeighbors (m : ℕ) (v : Fin 54) : List (Fin 54) :=
  (grayNeighbors v).filter fun w =>
    if v.val < 27 then omitted m v.val != w.val else omitted m w.val != v.val

-- Explore one component. The stack starts with one vertex and a two-factor can add
-- at most two neighbors for each of 54 vertices. Exhausting fuel returns no certificate.
private def flood (m : ℕ) : ℕ → List (Fin 54) → ℕ → Option ℕ
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, v :: todo, seen =>
    if hasBit seen v.val then flood m fuel todo seen
    else flood m fuel (keptNeighbors m v ++ todo) (mark seen v)

private def countComponents (m : ℕ) :
    List (Fin 54) → ℕ → ℕ → Option ℕ
  | [], _, count => some count
  | v :: todo, seen, count =>
    if hasBit seen v.val then countComponents m todo seen count
    else
      match flood m 109 [v] 0 with
      | none => none
      | some piece => countComponents m todo (seen ||| piece) (count + 1)

private def checkMatching (m : ℕ) : Bool :=
  match countComponents m (List.finRange 54) 0 0 with
  | none => false
  | some c => c % 2 == 1

-- Each line must be used before its last incident point has been processed.
private def deadlines (p : ℕ) : List (Fin 54) :=
  (pointLines p).filter fun l => (grayNeighbors l).all fun v => decide (v.val ≤ p)

private def branchAllowed (p used : ℕ) (line : Fin 54) : Bool :=
  !hasBit used line.val && (deadlines p).all (fun w => w == line || hasBit used w.val)

private def checkAll : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, m, _ => checkMatching m
  | fuel + 1, p, m, used =>
    (pointLines p).all fun l =>
      if branchAllowed p used l then checkAll fuel (p + 1) (store m p l) (mark used l)
      else true

private def axisLine (p : ℕ) (axis : Fin 3) : Fin 54 :=
  (pointLines p)[axis.val]?.getD 0

private def checkPrefix (remaining : ℕ) : List (Fin 3) → ℕ → ℕ → ℕ → Bool
  | [], p, m, used => checkAll remaining p m used
  | axis :: axes, p, m, used =>
    let l := axisLine p axis
    if branchAllowed p used l then
      checkPrefix remaining axes (p + 1) (store m p l) (mark used l)
    else true

private theorem checkAll_of_prefix (split : ℕ) :
    ∀ remaining p m used,
      (∀ axes : List (Fin 3), axes.length = split →
        checkPrefix remaining axes p m used = true) →
      checkAll (split + remaining) p m used = true := by
  induction split with
  | zero =>
    intro remaining p m used h
    simpa only [zero_add, checkPrefix] using h [] rfl
  | succ split ih =>
    intro remaining p m used h
    rw [Nat.succ_add, checkAll, List.all_eq_true]
    intro l hl
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hl
    let axis : Fin 3 := ⟨i, by simpa [pointLines] using hi⟩
    have ha : axisLine p axis = l := by
      unfold axisLine
      change (pointLines p)[i]?.getD 0 = l
      simp only [getElem?_pos (pointLines p) i hi, hget, Option.getD_some]
    by_cases hbranch : branchAllowed p used l = true
    · rw [if_pos hbranch]
      apply ih
      intro axes haxes
      have hlen : (axis :: axes).length = split + 1 := by simp [haxes]
      simpa only [checkPrefix, ha, if_pos hbranch] using h (axis :: axes) hlen
    · rw [if_neg hbranch]

private def covered (seen : ℕ) (todo : List (Fin 54)) (v : Fin 54) : Prop :=
  seen.testBit v.val = true ∨ v ∈ todo

private structure FloodInvariant (H : SimpleGraph (Fin 54)) (root : Fin 54)
    (seen : ℕ) (todo : List (Fin 54)) : Prop where
  root_covered : covered seen todo root
  reachable : ∀ v, covered seen todo v → H.Reachable root v
  frontier : ∀ v, seen.testBit v.val = true → ∀ w, H.Adj v w → covered seen todo w

private theorem flood_invariant {H : SimpleGraph (Fin 54)} {m : ℕ}
    (hAdj : ∀ v w, w ∈ keptNeighbors m v ↔ H.Adj v w) (root : Fin 54) :
    ∀ fuel todo seen result, FloodInvariant H root seen todo →
      flood m fuel todo seen = some result → FloodInvariant H root result [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro todo seen result hinv hresult
    cases todo with
    | nil =>
      simp [flood] at hresult
      simpa [hresult] using hinv
    | cons v todo => simp [flood] at hresult
  | succ fuel ih =>
    intro todo seen result hinv hresult
    cases todo with
    | nil =>
      simp [flood] at hresult
      simpa [hresult] using hinv
    | cons v todo =>
      by_cases hv : seen.testBit v.val = true
      · rw [flood, hasBit_eq, if_pos hv] at hresult
        have preserve (w : Fin 54) : covered seen (v :: todo) w → covered seen todo w := by
          simp only [covered, List.mem_cons]
          rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hv
          · exact Or.inr h
        refine ih _ _ _ ⟨preserve _ hinv.root_covered, ?_, ?_⟩ hresult
        · intro w hw
          exact hinv.reachable w (by simpa [covered] using Or.imp_right (List.mem_cons_of_mem v) hw)
        · intro w hw u hu
          exact preserve u (hinv.frontier w hw u hu)
      · rw [flood, hasBit_eq, if_neg hv] at hresult
        have preserve (w : Fin 54) :
            covered seen (v :: todo) w →
              covered (mark seen v) (keptNeighbors m v ++ todo) w := by
          simp only [covered, testBit_mark _ _ _ hv, List.mem_cons, List.mem_append]
          rintro (h | rfl | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inr h)
        have hrv := hinv.reachable v (Or.inr (List.mem_cons_self))
        refine ih _ _ _ ⟨preserve _ hinv.root_covered, ?_, ?_⟩ hresult
        · intro w hw
          simp only [covered, testBit_mark _ _ _ hv, List.mem_append] at hw
          rcases hw with (h | rfl) | (h | h)
          · exact hinv.reachable w (Or.inl h)
          · exact hrv
          · exact hrv.trans ((hAdj v w).mp h).reachable
          · exact hinv.reachable w (Or.inr (List.mem_cons_of_mem v h))
        · intro w hw u hu
          rcases (testBit_mark seen v w hv).mp hw with h | rfl
          · exact preserve u (hinv.frontier w h u hu)
          · exact Or.inr (List.mem_append_left _ ((hAdj v u).mpr hu))

private theorem flood_sound {H : SimpleGraph (Fin 54)} {m : ℕ}
    (hAdj : ∀ v w, w ∈ keptNeighbors m v ↔ H.Adj v w) {root : Fin 54} {result : ℕ}
    (h : flood m 109 [root] 0 = some result) :
    ∀ v : Fin 54, result.testBit v.val = true ↔
      H.connectedComponentMk root = H.connectedComponentMk v := by
  have hi := flood_invariant hAdj root 109 [root] 0 result (by
    constructor
    · exact Or.inr (by simp)
    · intro v hv
      have : v = root := by simpa [covered] using hv
      subst v
      exact SimpleGraph.Reachable.rfl
    · intro v hv
      simp at hv) h
  have hroot : result.testBit root.val = true := by simpa [covered] using hi.root_covered
  have closed {v w : Fin 54} (hv : result.testBit v.val = true) (ha : H.Adj v w) :
      result.testBit w.val = true := by
    simpa [covered] using hi.frontier v hv w ha
  have walk_closed {v w : Fin 54} (p : H.Walk v w) :
      result.testBit v.val = true → result.testBit w.val = true := by
    induction p with
    | nil => exact id
    | cons ha _ ih => exact fun hv => ih (closed hv ha)
  intro v
  rw [SimpleGraph.ConnectedComponent.eq]
  constructor
  · exact fun hv => hi.reachable v (Or.inl hv)
  · rintro ⟨p⟩
    exact walk_closed p hroot

private theorem count_sound {H : SimpleGraph (Fin 54)} {m : ℕ}
    (hAdj : ∀ v w, w ∈ keptNeighbors m v ↔ H.Adj v w) :
    ∀ todo seen count result, countComponents m todo seen count = some result →
      ∀ components : Finset H.ConnectedComponent,
        (∀ v : Fin 54, seen.testBit v.val = true ↔ H.connectedComponentMk v ∈ components) →
        count = components.card →
        ∃ final : Finset H.ConnectedComponent, components ⊆ final ∧
          (∀ v ∈ todo, H.connectedComponentMk v ∈ final) ∧ result = final.card := by
  classical
  intro todo
  induction todo with
  | nil =>
    intro seen count result hr components _ hc
    simp [countComponents] at hr
    exact ⟨components, Finset.Subset.rfl, by simp, hr.symm.trans hc⟩
  | cons v todo ih =>
    intro seen count result hr components hs hc
    rw [countComponents, hasBit_eq] at hr
    by_cases hv : seen.testBit v.val = true
    · rw [if_pos hv] at hr
      obtain ⟨final, hle, htodo, hcount⟩ := ih _ _ _ hr components hs hc
      refine ⟨final, hle, ?_, hcount⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hle ((hs w).mp hv)
      · exact htodo w hw
    · rw [if_neg hv] at hr
      cases hp : flood m 109 [v] 0 with
      | none => simp [hp] at hr
      | some piece =>
        rw [hp] at hr
        have hout : H.connectedComponentMk v ∉ components := fun h => hv ((hs v).mpr h)
        have hmark (w : Fin 54) : (seen ||| piece).testBit w.val = true ↔
            H.connectedComponentMk w ∈ insert (H.connectedComponentMk v) components := by
          rw [Nat.testBit_lor, Bool.or_eq_true, hs w, flood_sound hAdj hp w,
            Finset.mem_insert]
          exact or_comm.trans (or_congr (eq_comm) Iff.rfl)
        have hcard : count + 1 = (insert (H.connectedComponentMk v) components).card := by
          rw [Finset.card_insert_of_notMem hout, hc]
        obtain ⟨final, hle, htodo, hcount⟩ := ih _ _ _ hr _ hmark hcard
        refine ⟨final, (Finset.subset_insert _ _).trans hle, ?_, hcount⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hle (Finset.mem_insert_self _ _)
        · exact htodo w hw

private theorem matching_sound {H : SimpleGraph (Fin 54)} {m : ℕ}
    (hAdj : ∀ v w, w ∈ keptNeighbors m v ↔ H.Adj v w)
    (h : checkMatching m = true) : Odd (Nat.card H.ConnectedComponent) := by
  classical
  cases hc : countComponents m (List.finRange 54) 0 0 with
  | none => simp [checkMatching, hc] at h
  | some count =>
    have ho : count % 2 = 1 := by simpa [checkMatching, hc] using h
    obtain ⟨final, _, hfinal, hcount⟩ :=
      count_sound hAdj _ _ _ _ hc ∅ (by simp) (by simp)
    letI := Fintype.ofFinite H.ConnectedComponent
    have hfull : final = Finset.univ := by
      ext component
      induction component using SimpleGraph.ConnectedComponent.ind with
      | h v => simpa using hfinal v (List.mem_finRange v)
    rw [hfull, Finset.card_univ] at hcount
    rw [Nat.card_eq_fintype_card, ← hcount]
    exact Nat.odd_iff.mpr ho

private theorem enumerate_sound (M : Fin 54 → Fin 54)
    (hEdge : ∀ v : Fin 54, v.val < 27 → M v ∈ pointLines v.val)
    (hInv : Function.Involutive M)
    (hDue : ∀ p l, l ∈ deadlines p → (M l).val ≤ p) :
    ∀ fuel p m used,
      p + fuel = 27 → m < 64 ^ p →
      (∀ v : Fin 54, v.val < p → omitted m v.val = (M v).val) →
      (∀ w : Fin 54, used.testBit w.val = true ↔ ∃ v : Fin 54, v.val < p ∧ M v = w) →
      checkAll fuel p m used = true →
      ∃ full : ℕ,
        (∀ v : Fin 54, v.val < 27 → omitted full v.val = (M v).val) ∧
        checkMatching full = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro p m used hp _ hm _ h
    simp only [Nat.add_zero] at hp
    exact ⟨m, hp ▸ hm, h⟩
  | succ fuel ih =>
    intro p m used hp hs hm hu h
    let v : Fin 54 := ⟨p, by omega⟩
    have hv : v.val < 27 := by change p < 27; omega
    have hfree : used.testBit (M v).val ≠ true := by
      intro ht
      obtain ⟨w, hw, heq⟩ := (hu (M v)).mp ht
      have he := hInv.injective heq
      subst w
      exact (Nat.lt_irrefl p) hw
    have hok : (deadlines p).all (fun w => w == M v || hasBit used w.val) = true := by
      apply List.all_eq_true.mpr
      intro w hw
      have hle := hDue p w hw
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hbit := (hu w).mpr ⟨M w, hlt, hInv w⟩
        simp [hasBit_eq, hbit]
      · have he : M w = v := Fin.ext heq
        have hwv : w = M v := by rw [← hInv w, he]
        simp [hwv]
    rw [checkAll, List.all_eq_true] at h
    have hn := h (M v) (hEdge v hv)
    have hbranch : checkAll fuel (p + 1) (store m p (M v)) (mark used (M v)) = true := by
      have hb : hasBit used (M v).val = false := by
        rw [hasBit_eq]
        exact Bool.eq_false_of_not_eq_true hfree
      have allowed : branchAllowed p used (M v) = true := by simp [branchAllowed, hb, hok]
      simpa only [if_pos allowed] using hn
    refine ih _ _ _ (by omega) (store_lt _ _ _ hs) ?_ ?_ hbranch
    · intro w hw
      by_cases he : w.val = p
      · have he' : w = v := Fin.ext he
        subst w
        exact omitted_store_same _ _ _ hs
      · rw [omitted_store_earlier _ _ _ _ (by omega)]
        exact hm w (by omega)
    · intro w
      rw [testBit_mark _ _ _ hfree, hu]
      constructor
      · rintro (⟨u, hlt, he⟩ | he)
        · exact ⟨u, by omega, he⟩
        · exact ⟨v, Nat.lt_succ_self p, he⟩
      · rintro ⟨u, hlt, he⟩
        by_cases hup : u.val = p
        · have huv : u = v := Fin.ext hup
          subst u
          exact Or.inr he
        · exact Or.inl ⟨u, by omega, he⟩

private instance : DecidableRel gray.Adj :=
  fun v w => inferInstanceAs (Decidable (w ∈ grayNeighbors v))

private theorem gray_degree (v : Fin 54) : gray.degree v = 3 := by
  have h : ∀ w : Fin 54, (grayNeighbors w).toFinset.card = 3 := by decide +kernel
  have hn : gray.neighborFinset v = (grayNeighbors v).toFinset := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset]
    rfl
  rw [SimpleGraph.degree, hn, h]

private theorem gray_cross (v w : Fin 54) (h : gray.Adj v w) :
    v.val < 27 ↔ 27 ≤ w.val := by
  have hall : ∀ u : Fin 54,
      (grayNeighbors u).all (fun z => decide (u.val < 27 ↔ 27 ≤ z.val)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (hall v) w h)

private theorem omitted_unique (H : SimpleGraph (Fin 54)) [DecidableRel H.Adj]
    (hHG : H ≤ gray) (h2 : H.IsRegularOfDegree 2) :
    ∀ v : Fin 54, ∃! w : Fin 54, (gray \ H).Adj v w := by
  intro v
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
  have hsub : H.neighborFinset v ⊆ gray.neighborFinset v := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hHG hw
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_sdiff,
    Finset.card_sdiff_of_subset hsub, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree, gray_degree, h2 v]

-- The initial matching stores lines 27 and 37, and the initial mask marks both.
private theorem verify_gray (H : SimpleGraph (Fin 54)) [DecidableRel H.Adj]
    (hHG : H ≤ gray) (h2 : H.IsRegularOfDegree 2)
    (hfirst : ¬ H.Adj 0 27) (hsecond : ¬ H.Adj 1 37)
    (hchecked : checkAll 25 2 2395 137573171200 = true) :
    Odd (Nat.card H.ConnectedComponent) := by
  classical
  choose M hM hUnique using omitted_unique H hHG h2
  have hgray (v : Fin 54) : gray.Adj v (M v) := (hM v).1
  have hmiss (v : Fin 54) : ¬ H.Adj v (M v) := (hM v).2
  have hEdge (v : Fin 54) (hv : v.val < 27) : M v ∈ pointLines v.val := by
    have hg : M v ∈ grayNeighbors v := hgray v
    simpa [grayNeighbors, hv] using hg
  have hInv : Function.Involutive M := by
    intro v
    exact (hUnique (M v) v (SimpleGraph.Adj.symm (G := gray \ H) (hM v))).symm
  have hDue (p : ℕ) (l : Fin 54) (hl : l ∈ deadlines p) : (M l).val ≤ p := by
    have h := (List.mem_filter.mp hl).2
    exact of_decide_eq_true (List.all_eq_true.mp h (M l) (hgray l))
  have hzero : M 0 = 27 := (hUnique 0 27 ⟨by decide, hfirst⟩).symm
  have hone : M 1 = 37 := (hUnique 1 37 ⟨by decide, hsecond⟩).symm
  have hstored (v : Fin 54) (hv : v.val < 2) :
      omitted 2395 v.val = (M v).val := by
    have he : v = 0 ∨ v = 1 := by
      have : v.val = 0 ∨ v.val = 1 := by omega
      exact this.imp Fin.ext Fin.ext
    rcases he with rfl | rfl
    · rw [hzero]; rfl
    · rw [hone]; rfl
  have hused (w : Fin 54) : (137573171200 : ℕ).testBit w.val = true ↔
      ∃ v : Fin 54, v.val < 2 ∧ M v = w := by
    have h : ∀ u : Fin 54, (137573171200 : ℕ).testBit u.val = true ↔
        u = 27 ∨ u = 37 := by decide +kernel
    rw [h]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, hzero⟩
      · exact ⟨1, by decide, hone⟩
    · rintro ⟨v, hv, rfl⟩
      have he : v.val = 0 ∨ v.val = 1 := by omega
      rcases he with he | he
      · exact Or.inl ((congrArg M (Fin.ext he)).trans hzero)
      · exact Or.inr ((congrArg M (Fin.ext he)).trans hone)
  obtain ⟨m, hm, hc⟩ :=
    enumerate_sound M hEdge hInv hDue 25 2 2395 137573171200
      (by decide) (by decide) hstored hused hchecked
  apply matching_sound _ hc
  have hkeep (v w : Fin 54) (hg : gray.Adj v w) : M v ≠ w ↔ H.Adj v w := by
    constructor
    · intro hne
      by_contra hw
      exact hne (hUnique v w ⟨hg, hw⟩).symm
    · intro hw he
      exact hmiss v (he ▸ hw)
  intro v w
  simp only [keptNeighbors, List.mem_filter]
  change (gray.Adj v w ∧ _) ↔ H.Adj v w
  by_cases hg : gray.Adj v w
  · by_cases hv : v.val < 27
    · simpa [hg, hv, hm v hv, Fin.ext_iff] using hkeep v w hg
    · have hw : w.val < 27 := by
        have := gray_cross v w hg
        omega
      simpa [hg, hv, hm w hw, Fin.ext_iff, H.adj_comm w v] using hkeep w v (SimpleGraph.Adj.symm (G := gray) hg)
  · have hh : ¬ H.Adj v w := fun h => hg (hHG h)
    simp [hg, hh]

-- Rotate the three coordinate axes, or exchange the first two axes.
private def rotate (v : Fin 54) : Fin 54 :=
  let n := v.val
  if n < 27 then Fin.ofNat 54 (n % 9 * 3 + n / 9)
  else if n < 36 then Fin.ofNat 54 (36 + (n - 27) % 3 * 3 + (n - 27) / 3)
  else if n < 45 then Fin.ofNat 54 (45 + (n - 36) % 3 * 3 + (n - 36) / 3)
  else Fin.ofNat 54 (27 + (n - 45))

private def swapAxes (v : Fin 54) : Fin 54 :=
  let n := v.val
  if n < 27 then Fin.ofNat 54 (n % 9 / 3 * 9 + n / 9 * 3 + n % 3)
  else if n < 36 then Fin.ofNat 54 (27 + (n - 27) % 3 * 3 + (n - 27) / 3)
  else if n < 45 then Fin.ofNat 54 (45 + (n - 36))
  else Fin.ofNat 54 (36 + (n - 45))

private theorem rotate_order : ∀ v : Fin 54, rotate (rotate (rotate v)) = v := by decide +kernel

private theorem swap_order : ∀ v : Fin 54, swapAxes (swapAxes v) = v := by decide +kernel

private theorem rotate_preserves {v w : Fin 54} (h : gray.Adj v w) :
    gray.Adj (rotate v) (rotate w) := by
  have hc : ∀ a : Fin 54,
      (grayNeighbors a).all (fun b => decide (gray.Adj (rotate a) (rotate b))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (hc v) w h)

private theorem swap_preserves {v w : Fin 54} (h : gray.Adj v w) :
    gray.Adj (swapAxes v) (swapAxes w) := by
  have hc : ∀ a : Fin 54,
      (grayNeighbors a).all (fun b => decide (gray.Adj (swapAxes a) (swapAxes b))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (hc v) w h)

private def rotation : gray ≃g gray where
  toFun := rotate
  invFun v := rotate (rotate v)
  left_inv := rotate_order
  right_inv := rotate_order
  map_rel_iff' := by
    intro v w
    constructor
    · intro h
      change gray.Adj (rotate v) (rotate w) at h
      simpa only [rotate_order] using rotate_preserves (rotate_preserves h)
    · exact rotate_preserves

private def axisSwap : gray ≃g gray where
  toFun := swapAxes
  invFun := swapAxes
  left_inv := swap_order
  right_inv := swap_order
  map_rel_iff' := by
    intro v w
    constructor
    · intro h
      change gray.Adj (swapAxes v) (swapAxes w) at h
      simpa only [swap_order] using swap_preserves h
    · exact swap_preserves

private theorem via_relabeling (H : SimpleGraph (Fin 54)) [DecidableRel H.Adj]
    (hHG : H ≤ gray) (h2 : H.IsRegularOfDegree 2) (e : gray ≃g gray)
    (h : ∀ (K : SimpleGraph (Fin 54)) [DecidableRel K.Adj],
      K ≤ gray → K.IsRegularOfDegree 2 →
      (∀ v w, K.Adj v w ↔ H.Adj (e v) (e w)) → Odd (Nat.card K.ConnectedComponent)) :
    Odd (Nat.card H.ConnectedComponent) := by
  let iso := SimpleGraph.Iso.comap e.toEquiv H
  have hKG : H.comap e.toEquiv ≤ gray := fun _ _ hw => e.map_adj_iff.mp (hHG hw)
  have hK2 : (H.comap e.toEquiv).IsRegularOfDegree 2 := fun v =>
    (iso.degree_eq v).symm.trans (h2 (e v))
  rw [← Nat.card_congr iso.connectedComponentEquiv]
  exact h (H.comap e.toEquiv) hKG hK2 (fun _ _ => Iff.rfl)

-- Normalize the omitted edges at points zero and one before checking any components.
private theorem verify_first (H : SimpleGraph (Fin 54)) [DecidableRel H.Adj]
    (hHG : H ≤ gray) (h2 : H.IsRegularOfDegree 2) (hfirst : ¬ H.Adj 0 27)
    (hchecked : checkAll 25 2 2395 137573171200 = true) :
    Odd (Nat.card H.ConnectedComponent) := by
  obtain ⟨l, hl, _⟩ := omitted_unique H hHG h2 1
  have hline : l = 27 ∨ l = 37 ∨ l = 46 := by
    have hp : gray.Adj 1 l := hl.1
    change l ∈ ([27, 37, 46] : List (Fin 54)) at hp
    simpa using hp
  rcases hline with rfl | rfl | rfl
  · obtain ⟨p, _, hp⟩ := omitted_unique H hHG h2 27
    have h₀ : (gray \ H).Adj 27 0 := SimpleGraph.Adj.symm (G := gray \ H) ⟨by decide, hfirst⟩
    have h₁ : (gray \ H).Adj 27 1 := SimpleGraph.Adj.symm (G := gray \ H) hl
    have heq : (0 : Fin 54) = 1 := (hp 0 h₀).trans (hp 1 h₁).symm
    exact False.elim ((by decide : (0 : Fin 54) ≠ 1) heq)
  · exact verify_gray H hHG h2 hfirst hl.2 hchecked
  · apply via_relabeling H hHG h2 axisSwap
    intro K _ hKG hK2 ha
    exact verify_gray K hKG hK2
      (fun h => hfirst ((ha 0 27).mp h)) (fun h => hl.2 ((ha 1 37).mp h)) hchecked

private theorem verify_all (H : SimpleGraph (Fin 54)) [DecidableRel H.Adj]
    (hHG : H ≤ gray) (h2 : H.IsRegularOfDegree 2)
    (hchecked : checkAll 25 2 2395 137573171200 = true) :
    Odd (Nat.card H.ConnectedComponent) := by
  obtain ⟨l, hl, _⟩ := omitted_unique H hHG h2 0
  have hline : l = 27 ∨ l = 36 ∨ l = 45 := by
    have hp : gray.Adj 0 l := hl.1
    change l ∈ ([27, 36, 45] : List (Fin 54)) at hp
    simpa using hp
  rcases hline with rfl | rfl | rfl
  · exact verify_first H hHG h2 hl.2 hchecked
  · apply via_relabeling H hHG h2 rotation
    intro K _ hKG hK2 ha
    exact verify_first K hKG hK2 (fun h => hl.2 ((ha 0 27).mp h)) hchecked
  · apply via_relabeling H hHG h2 (rotation.trans rotation)
    intro K _ hKG hK2 ha
    exact verify_first K hKG hK2 (fun h => hl.2 ((ha 0 27).mp h)) hchecked

-- Separate the kernel computations by the next three choices.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked_prefixes (a b c : Fin 3) :
    checkPrefix 22 [a, b, c] 2 2395 137573171200 = true := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide +kernel

private theorem checked : checkAll 25 2 2395 137573171200 = true := by
  apply checkAll_of_prefix 3 22
  intro axes hlen
  rcases axes with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩ <;> simp at hlen
  exact checked_prefixes a b c

end OMA.P_arxiv_2504_12095

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_12095.main := by
  intro H K _ _ hHG hH hKG hK
  have checked := OMA.P_arxiv_2504_12095.checked
  exact (Nat.odd_iff.mp (OMA.P_arxiv_2504_12095.verify_all H hHG hH checked)).trans
    (Nat.odd_iff.mp (OMA.P_arxiv_2504_12095.verify_all K hKG hK checked)).symm
