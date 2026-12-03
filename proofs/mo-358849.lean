import OMAStatements.S_mo_358849
import Mathlib

namespace OMA.P_mo_358849

open S_mo_358849 Equiv

section Swaps

variable {I C : Type*} [DecidableEq I]

private def permOf (p : List (I × I)) : Perm I :=
  (p.map fun e => swap e.1 e.2).prod

private theorem perm_append (p q : List (I × I)) :
    permOf (p ++ q) = permOf p * permOf q := by
  simp [permOf]

private theorem exec_perm (s : I → C) (p : List (I × I)) : Exec s p = s ∘ permOf p := by
  induction p generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    rw [Exec, ih]
    rfl

private theorem exec_fixed (s : I → C) (p : List (I × I)) (x : I)
    (h : ∀ e ∈ p, e.1 ≠ x ∧ e.2 ≠ x) : Exec s p x = s x := by
  induction p generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have he := h (a,b) (by simp)
    rw [Exec, ih _ (fun e he => h e (List.mem_cons_of_mem _ he))]
    exact congrArg s (swap_apply_of_ne_of_ne he.1.symm he.2.symm)

private theorem permutation_swaps [Fintype I] (f : Perm I) :
    ∃ p : List (I × I), p.length ≤ f.support.card ∧ permOf p = f := by
  induction hn : f.support.card using Nat.strongRecOn generalizing f with
  | ind n ih =>
    by_cases hf : f = 1
    · exact ⟨[], by simp, by simp [permOf, hf]⟩
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ x := by
      by_contra! h
      exact hf (Equiv.ext h)
    let g := swap x (f x) * f
    have hg : g.support.card < f.support.card := by
      have hsub : g.support ⊆ f.support.erase x := by
        intro y hy
        have hne := Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self
          (Equiv.Perm.mem_support.mp hy)
        exact Finset.mem_erase.mpr ⟨hne.2, Equiv.Perm.mem_support.mpr hne.1⟩
      exact (Finset.card_le_card hsub).trans_lt
        (Finset.card_erase_lt_of_mem (Equiv.Perm.mem_support.mpr hx))
    have hg' : g.support.card < n := hn ▸ hg
    obtain ⟨p, hp, heq⟩ := ih _ hg' g rfl
    refine ⟨(x, f x) :: p, by simpa using Nat.succ_le_of_lt (hp.trans_lt hg'), ?_⟩
    change swap x (f x) * permOf p = f
    rw [heq]
    simp [g]

/-- Move the swap that tracks the omitted position past the next swap. -/
private theorem move_swap (A : Set I) (x y a b : I)
    (hx : x ∈ A) (hy : y ∈ A) (ha : a ∈ A) (hb : b ∈ A) :
    ∃ (p : List (I × I)) (z : I), p.length ≤ 1 ∧ z ∈ A ∧
      (∀ e ∈ p, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ≠ x ∧ e.2 ≠ x) ∧
      swap x y * swap a b = permOf p * swap x z := by
  have hit (u : I) (hu : u ∈ A) :
      ∃ (p : List (I × I)) (z : I), p.length ≤ 1 ∧ z ∈ A ∧
        (∀ e ∈ p, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ≠ x ∧ e.2 ≠ x) ∧
        swap x y * swap y u = permOf p * swap x z := by
    by_cases hxy : x = y
    · subst y
      exact ⟨[], u, by simp, hu, by simp, by simp [permOf, Perm.one_def]⟩
    by_cases hxu : x = u
    · subst u
      refine ⟨[], x, by simp, hx, by simp, ?_⟩
      rw [swap_comm y x]
      simp [permOf, Perm.one_def]
    refine ⟨[(y,u)], u, by simp, hu, by simp [hy, hu, Ne.symm hxy, Ne.symm hxu], ?_⟩
    change swap x y * swap y u = swap y u * 1 * swap x u
    rw [mul_one]
    calc
      swap x y * swap y u = swap y u * (swap y u * swap x y * swap y u) := by
        rw [← mul_assoc (swap y u) (swap y u * swap x y), swap_mul_self_mul]
      _ = swap y u * swap x u := by
        rw [swap_mul_swap_mul_swap hxy hxu, swap_comm u x]
  by_cases hya : y = a
  · subst a
    exact hit b hb
  by_cases hyb : y = b
  · subst b
    rw [swap_comm a y]
    exact hit a ha
  let σ := swap x y
  have stays (w : I) (hw : w ∈ A) : σ w ∈ A := by
    by_cases h1 : w = x
    · simpa [σ, h1] using hy
    by_cases h2 : w = y
    · simpa [σ, h2] using hx
    rwa [show σ w = w from swap_apply_of_ne_of_ne h1 h2]
  have away (w : I) (hw : y ≠ w) : σ w ≠ x := by
    intro he
    exact hw ((σ.injective ((swap_apply_right x y).trans he.symm)))
  refine ⟨[(σ a, σ b)], y, by simp, hy,
    by simp [stays a ha, stays b hb, away a hya, away b hyb], ?_⟩
  change σ * swap a b = swap (σ a) (σ b) * 1 * σ
  simpa using mul_swap_eq_swap_mul σ a b

private theorem compress (A : Set I) (x : I) (hx : x ∈ A) (p : List (I × I))
    (h : ∀ e ∈ p, e.1 ∈ A ∧ e.2 ∈ A) :
    ∃ (q : List (I × I)) (y : I), q.length ≤ p.length ∧ y ∈ A ∧
      (∀ e ∈ q, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ≠ x ∧ e.2 ≠ x) ∧
      permOf p = permOf q * swap x y := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨[], x, le_rfl, hx, by simp, by simp [permOf, Perm.one_def]⟩
  | append_singleton p e ih =>
    obtain ⟨q, y, hq, hy, ha, hp⟩ := ih (fun f hf => h f (by simp [hf]))
    have he := h e (by simp)
    obtain ⟨r, z, hr, hz, hb, hswap⟩ := move_swap A x y e.1 e.2 hx hy he.1 he.2
    refine ⟨q ++ r, z, ?_, hz, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      omega
    · intro f hf
      exact (List.mem_append.mp hf).elim (ha f) (hb f)
    · rw [perm_append, perm_append, hp]
      change (permOf q * swap x y) * (swap e.1 e.2 * 1) =
        (permOf q * permOf r) * swap x z
      rw [mul_one, mul_assoc, hswap, ← mul_assoc]

/-- Once a position already has its final color, it can be kept fixed throughout. -/
private theorem avoid_positions (s t : I → C) (p : List (I × I)) (ht : Exec s p = t)
    (D : Finset I) (hD : ∀ x ∈ D, s x = t x) :
    ∃ q : List (I × I), q.length ≤ p.length ∧ Exec s q = t ∧
      ∀ e ∈ q, e.1 ∉ D ∧ e.2 ∉ D := by
  induction D using Finset.induction_on with
  | empty => exact ⟨p, le_rfl, ht, by simp⟩
  | @insert x D hx ih =>
    obtain ⟨q, hq, hqt, havoid⟩ := ih (fun y hy => hD y (Finset.mem_insert_of_mem hy))
    obtain ⟨r, y, hr, _, hA, hperm⟩ := compress {z | z ∉ D} x hx q havoid
    have hfix : Exec s r x = s x := exec_fixed s r x (fun e he =>
      ⟨(hA e he).2.2.1, (hA e he).2.2.2⟩)
    have hEq : t = Exec s r ∘ swap x y := by
      rw [← hqt, exec_perm, exec_perm, hperm]
      rfl
    have hsame : t y = t x := by
      calc
        t y = Exec s r x := by rw [hEq]; simp
        _ = s x := hfix
        _ = t x := hD x (Finset.mem_insert_self x D)
    refine ⟨r, hr.trans hq, ?_, ?_⟩
    · funext w
      have hw := congrFun hEq (swap x y w)
      have he : t (swap x y w) = t w := by
        rcases eq_or_ne w x with rfl | hwx
        · simpa only [swap_apply_left] using hsame
        rcases eq_or_ne w y with rfl | hwy
        · simpa only [swap_apply_right] using hsame.symm
        · rw [swap_apply_of_ne_of_ne hwx hwy]
      simpa [Function.comp_apply, swap_swap, he] using hw.symm
    · intro e he
      obtain ⟨h1, h2, h3, h4⟩ := hA e he
      exact ⟨fun hf => (Finset.mem_insert.mp hf).elim h3 h1,
        fun hf => (Finset.mem_insert.mp hf).elim h4 h2⟩

private theorem exec_map (f : I → C) {J : Type*} [DecidableEq J] (ι : J ↪ I)
    (p : List (J × J)) :
    ∀ j, Exec f (p.map fun e => (ι e.1, ι e.2)) (ι j) = Exec (f ∘ ι) p j := by
  induction p generalizing f with
  | nil => intro j; rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    intro j
    have hc : (f ∘ swap (ι a) (ι b)) ∘ ι = (f ∘ ι) ∘ swap a b := by
      funext z
      change f (swap (ι a) (ι b) (ι z)) = f (ι (swap a b z))
      rcases eq_or_ne z a with rfl | ha
      · simp only [swap_apply_left]
      rcases eq_or_ne z b with rfl | hb
      · simp only [swap_apply_right]
      rw [swap_apply_of_ne_of_ne (ι.injective.ne ha) (ι.injective.ne hb),
        swap_apply_of_ne_of_ne ha hb]
    rw [List.map_cons, Exec, Exec, ih, hc]

end Swaps

section Minimum

variable {n m : ℕ}

private theorem search_spec (k : ℕ) (w : Fin n → Fin m) :
    search w k = true ↔ ∃ p : List (Fin n × Fin n), p.length ≤ k ∧ Grouped (Exec w p) := by
  induction k generalizing w with
  | zero => simp [search, Exec]
  | succ k ih =>
    simp only [search, decide_eq_true_eq, ih]
    constructor
    · rintro (hw | ⟨a,b,p,hp,hg⟩)
      · exact ⟨[], by simp, hw⟩
      · exact ⟨(a,b) :: p, by simpa using Nat.succ_le_succ hp, hg⟩
    · rintro ⟨p,hp,hg⟩
      cases p with
      | nil => exact Or.inl hg
      | cons e es =>
        obtain ⟨a,b⟩ := e
        exact Or.inr ⟨a,b,es,by simpa using hp,hg⟩

private theorem grouped_budget (w : Fin n → Fin m) :
    ∃ p : List (Fin n × Fin n), p.length ≤ n ∧ Grouped (Exec w p) := by
  obtain ⟨p,hp,he⟩ := permutation_swaps (Tuple.sort w)
  refine ⟨p, hp.trans (by simpa using Finset.card_le_univ (Tuple.sort w).support), ?_⟩
  rw [exec_perm, he]
  intro i j l hij hjl hel
  have hm := Tuple.monotone_sort w
  exact le_antisymm ((hm hjl).trans_eq hel.symm) (hm hij)

private theorem minimum_spec (w : Fin n → Fin m) :
    IsLeast {k : ℕ | ∃ p : List (Fin n × Fin n), p.length ≤ k ∧ Grouped (Exec w p)}
      (minimum w) := by
  let good := (Finset.range n).filter fun k => search w k = true
  let S := insert n good
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  change IsLeast _ (S.min' hS)
  constructor
  · have hp := S.min'_mem hS
    rcases Finset.mem_insert.mp hp with he | he
    · rw [he]
      exact grouped_budget w
    · exact (search_spec _ w).mp (Finset.mem_filter.mp he).2
  · intro b hb
    change ∃ p : List (Fin n × Fin n), p.length ≤ b ∧ Grouped (Exec w p) at hb
    by_cases hbn : b < n
    · exact S.min'_le b (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hbn, (search_spec _ w).mpr hb⟩))
    · exact (S.min'_le n (Finset.mem_insert_self n good)).trans (Nat.le_of_not_gt hbn)

end Minimum

section Reduction

variable {n m : ℕ}

private def active (t : Fin n → Fin m) : Fin n ↪ Cell n m where
  toFun i := (t i, Sum.inl i)
  inj' _ _ h := Sum.inl.inj (congrArg Prod.snd h)

private theorem active_color (s t : Fin n → Fin m) (i : Fin n) :
    padded s t (active t i) = s i := by
  change padded s t (t i, Sum.inl i) = s i
  simp [padded]

private theorem inactive_color (s t : Fin n → Fin m) (x : Cell n m)
    (hx : x ∉ Set.range (active t)) : padded s t x = x.1 := by
  obtain ⟨c, i | j⟩ := x
  · have hn : t i ≠ c := by
      intro he
      refine hx ⟨i, ?_⟩
      change (t i, Sum.inl i) = (c, Sum.inl i)
      rw [he]
    simp [padded, hn]
  · rfl

private def coord (x : Cell n m) : ℕ := x.1.val * (3*n+1) + cellRank n x.2

private theorem col_bound (j : Fin n ⊕ Fin (2*n+1)) : cellRank n j < 3*n+1 := by
  rcases j with i | i
  · have := i.isLt
    simp [cellRank]
    omega
  · have := i.isLt
    simp [cellRank]
    omega

private theorem row_lt {x y : Cell n m} (h : x.1 < y.1) : coord x < coord y := by
  have hx := col_bound x.2
  have h1 : x.1.val + 1 ≤ y.1.val := h
  have h2 := Nat.mul_le_mul_right (3*n+1) h1
  unfold coord
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

private theorem coord_le {x y : Cell n m} :
    coord x ≤ coord y ↔ RowLE (cellRank n) x y := by
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · exact iff_of_true (row_lt h).le (Or.inl h)
  · simp [RowLE, coord, h]
  · exact iff_of_false (not_le.mpr (row_lt h)) (by
      rintro (hh | hh)
      · exact (not_lt_of_ge h.le) hh
      · exact h.ne hh.1.symm)

private theorem row_word_grouped : RowGrouped (cellRank n) (Prod.fst : Cell n m → Fin m) := by
  intro x y z hxy hyz hxz
  have le_row {a b : Cell n m} (h : RowLE (cellRank n) a b) : a.1 ≤ b.1 :=
    h.elim le_of_lt (fun he => le_of_eq he.1)
  exact le_antisymm ((le_row hyz).trans_eq hxz.symm) (le_row hxy)

private def touched {I : Type*} [DecidableEq I] : List (I × I) → Finset I
  | [] => ∅
  | e :: p => insert e.1 (insert e.2 (touched p))

private theorem touched_card {I : Type*} [DecidableEq I] (p : List (I × I)) :
    (touched p).card ≤ 2 * p.length := by
  induction p with
  | nil => simp [touched]
  | cons e es ih =>
    have ha := Finset.card_insert_le e.1 (insert e.2 (touched es))
    have hb := Finset.card_insert_le e.2 (touched es)
    simp only [touched, List.length_cons]
    omega

private theorem not_touched {I : Type*} [DecidableEq I] {p : List (I × I)} {x : I}
    (hx : x ∉ touched p) : ∀ e ∈ p, e.1 ≠ x ∧ e.2 ≠ x := by
  induction p with
  | nil => simp
  | cons e es ih =>
    simp only [touched, Finset.mem_insert, not_or] at hx
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨Ne.symm hx.1, Ne.symm hx.2.1⟩
    · exact ih hx.2.2 f hf

private theorem guard (s t : Fin n → Fin m) (p : List (Cell n m × Cell n m))
    (hp : p.length ≤ n) (c : Fin m) :
    ∃ j : Fin (2*n+1), Exec (padded s t) p (c, Sum.inr j) = c := by
  let g : Fin (2*n+1) ↪ Cell n m := ⟨fun j => (c, Sum.inr j), fun _ _ h =>
    Sum.inr.inj (congrArg Prod.snd h)⟩
  have h : ∃ j, g j ∉ touched p := by
    by_contra! hall
    have hincl : Finset.univ.map g ⊆ touched p := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
      exact hall j
    have hcard := Finset.card_le_card hincl
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
    have hBound := touched_card p
    omega
  obtain ⟨j, hj⟩ := h
  exact ⟨j, exec_fixed _ _ _ (not_touched hj)⟩

private theorem guarded_order (w : Cell n m → Fin m) (hg : RowGrouped (cellRank n) w)
    (h : ∀ c : Fin m, ∃ j : Fin (2*n+1), w (c, Sum.inr j) = c)
    {x y : Cell n m} (hxy : coord x ≤ coord y) : w x ≤ w y := by
  by_contra! hlt
  obtain ⟨jc, hc⟩ := h (w y)
  obtain ⟨jd, hd⟩ := h (w x)
  let a : Cell n m := (w y, Sum.inr jc)
  let b : Cell n m := (w x, Sum.inr jd)
  have hab : coord a < coord b := row_lt hlt
  rcases le_total (coord x) (coord a) with hxa | hax
  · have he := hg x a b (coord_le.mp hxa) (coord_le.mp hab.le) hd.symm
    exact hlt.ne (hc.symm.trans he)
  · have he := hg a x y (coord_le.mp hax) (coord_le.mp hxy) hc
    exact hlt.ne (hc.symm.trans he.symm)

private theorem sorted_uniq {I C : Type*} [Fintype I] [LinearOrder C]
    (rank : I → ℕ) (u v : I → C) (π : Perm I) (he : u ∘ π = v)
    (hu : ∀ {a b}, rank a ≤ rank b → u a ≤ u b)
    (hv : ∀ {a b}, rank a ≤ rank b → v a ≤ v b) : u = v := by
  classical
  have counts (c : C) : (Finset.univ.filter fun i => u i < c).card =
      (Finset.univ.filter fun i => v i < c).card := by
    apply Finset.card_bij (fun i _ => π.symm i)
    · intro i hi
      simpa [← he] using (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij
      exact π.symm.injective hij
    · intro i hi
      refine ⟨π i, ?_, π.symm_apply_apply i⟩
      simpa [← he, Function.comp_def] using (Finset.mem_filter.mp hi).2
  have no_lt (s t : I → C)
      (hst : ∀ c, (Finset.univ.filter fun i => s i < c).card =
        (Finset.univ.filter fun i => t i < c).card)
      (hs : ∀ {a b}, rank a ≤ rank b → s a ≤ s b)
      (ht : ∀ {a b}, rank a ≤ rank b → t a ≤ t b) (i : I) : ¬ s i < t i := by
    intro hlt
    let A := Finset.univ.filter fun j => t j < t i
    let B := Finset.univ.filter fun j => s j < t i
    have hsub : A ⊂ B := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro j hj
        have hjt : t j < t i := (Finset.mem_filter.mp hj).2
        have hr : rank j ≤ rank i :=
          le_of_not_gt (fun h => (not_lt_of_ge (ht h.le)) hjt)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs hr).trans_lt hlt⟩
      · intro hab
        have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hiA : i ∈ A := hab.symm ▸ hiB
        have htlt : t i < t i := (Finset.mem_filter.mp hiA).2
        exact (lt_irrefl (t i)) htlt
    exact (ne_of_lt (Finset.card_lt_card hsub)) (hst (t i)).symm
  funext i
  exact le_antisymm (le_of_not_gt (no_lt v u (fun c => (counts c).symm) hv hu i))
    (le_of_not_gt (no_lt u v counts hu hv i))

private theorem padded_perm (s t : Fin n → Fin m) (π : Perm (Fin n)) (h : s = t ∘ π) :
    ∃ ρ : Perm (Cell n m), (Prod.fst : Cell n m → Fin m) ∘ ρ = padded s t := by
  refine ⟨π.viaFintypeEmbedding (active t), ?_⟩
  funext x
  by_cases hx : x ∈ Set.range (active t)
  · obtain ⟨i, rfl⟩ := hx
    rw [Function.comp_apply, active_color, Equiv.Perm.viaFintypeEmbedding_apply_image]
    exact (congrFun h i).symm
  · rw [Function.comp_apply, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hx,
      inactive_color s t x hx]

private theorem lift_path (s t : Fin n → Fin m) (p : List (Fin n × Fin n))
    (hp : Exec s p = t) :
    Exec (padded s t) (p.map fun e => (active t e.1, active t e.2)) = Prod.fst := by
  have hactive : padded s t ∘ active t = s := funext (active_color s t)
  funext x
  by_cases hx : x ∈ Set.range (active t)
  · obtain ⟨i, rfl⟩ := hx
    rw [exec_map, hactive, hp]
    rfl
  · rw [exec_fixed, inactive_color s t x hx]
    intro e he
    obtain ⟨⟨i,j⟩, _, rfl⟩ := List.mem_map.mp he
    exact ⟨fun hi => hx ⟨i, hi⟩, fun hj => hx ⟨j, hj⟩⟩

private theorem restrict_path (s t : Fin n → Fin m) (p : List (Cell n m × Cell n m))
    (hp : Exec (padded s t) p = Prod.fst) :
    ∃ q : List (Fin n × Fin n), q.length ≤ p.length ∧ Exec s q = t := by
  classical
  let D := (Finset.univ : Finset (Cell n m)).filter fun x => x ∉ Set.range (active t)
  obtain ⟨r, hr, hExec, hAvoid⟩ := avoid_positions (padded s t) Prod.fst p hp D
    (fun x hx => inactive_color s t x (Finset.mem_filter.mp hx).2)
  have inside (x : Cell n m) (hx : x ∉ D) : x ∈ Set.range (active t) := by
    by_contra h
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have pull (r : List (Cell n m × Cell n m)) (h : ∀ e ∈ r, e.1 ∉ D ∧ e.2 ∉ D) :
      ∃ q : List (Fin n × Fin n), q.map (fun e => (active t e.1, active t e.2)) = r := by
    induction r with
    | nil => exact ⟨[], rfl⟩
    | cons e es ih =>
      have he := h e (by simp)
      obtain ⟨i, hi⟩ := inside e.1 he.1
      obtain ⟨j, hj⟩ := inside e.2 he.2
      obtain ⟨q, hq⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
      refine ⟨(i,j) :: q, ?_⟩
      simp [hi, hj, hq]
  obtain ⟨q, rfl⟩ := pull r hAvoid
  refine ⟨q, ?_, ?_⟩
  · simpa using hr
  · funext i
    have hi := congrFun hExec (active t i)
    rw [exec_map, show padded s t ∘ active t = s from funext (active_color s t)] at hi
    exact hi

private theorem reduction (s t : Fin n → Fin m) (h : ∃ π : Perm (Fin n), s = t ∘ π)
    (k : ℕ) (hk : k ≤ n) :
    (∃ p : List (Cell n m × Cell n m), p.length ≤ k ∧
      RowGrouped (cellRank n) (Exec (padded s t) p)) ↔ Within s t k := by
  constructor
  · rintro ⟨p,hp,hg⟩
    let w := Exec (padded s t) p
    have hw : ∀ {x y}, coord x ≤ coord y → w x ≤ w y :=
      guarded_order w hg (guard s t p (hp.trans hk))
    obtain ⟨ρ, hρ⟩ := padded_perm s t h.choose h.choose_spec
    have hperm : (Prod.fst : Cell n m → Fin m) ∘ (ρ * permOf p) = w := by
      rw [show w = padded s t ∘ permOf p from exec_perm _ _, ← hρ]
      rfl
    have hs : Exec (padded s t) p = Prod.fst := (sorted_uniq coord _ _ _ hperm
      (fun hab => (coord_le.mp hab).elim le_of_lt (fun he => he.1.le)) hw).symm
    obtain ⟨q, hq, hqt⟩ := restrict_path s t p hs
    exact ⟨q, hq.trans hp, hqt⟩
  · rintro ⟨p,hp,ht⟩
    refine ⟨p.map (fun e => (active t e.1, active t e.2)), by simpa using hp, ?_⟩
    rw [lift_path s t p ht]
    exact row_word_grouped

end Reduction

end OMA.P_mo_358849

open OMA.S_mo_358849 OMA.P_mo_358849

theorem OMA.solution : type_of% @OMA.S_mo_358849.main := by
  refine ⟨fun {_ _} w => minimum_spec w, fun {n m} s t h k hk => ⟨?_, reduction s t h k hk⟩⟩
  simp [Cell]
  omega
