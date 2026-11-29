import OMAStatements.S_oeis_a341742
import Mathlib

namespace OMA.P_oeis_a341742

open OMA.S_oeis_a341742

-- Each child is mapped back to its parent, including both parity cases of
-- the optional left edge.
private theorem of_mem_children {x n : ℕ} (h : x ∈ children n) : parent x = n := by
  simp only [children, List.mem_append, List.mem_singleton] at h
  rcases h with h | rfl
  · by_cases he : n % 2 = 0
    · by_cases hp : (n + 1).Prime
      · simp [he, hp] at h
      · simp [he, hp] at h
        subst x
        have ho : (n + 1) % 2 ≠ 0 := by omega
        simp [parent, ho, hp]
    · by_cases hp : (n + 2).sqrt.Prime ∧ (n + 2).sqrt ^ 2 = n + 2
      · simp [he, hp] at h
        subst x
        have ho : (n + 2).sqrt % 2 ≠ 0 := by
          rcases hp.1.eq_two_or_odd with htwo | hodd
          · have hs := hp.2
            rw [htwo] at hs
            norm_num at hs
            omega
          · omega
        simp [parent, ho, hp.1, hp.2]
      · simp [he, hp] at h
  · have he : (2 * n) % 2 = 0 := by omega
    rw [parent, if_pos he]
    omega

-- The three branches of the map give precisely the listed inverse edges.
private theorem mem_children_parent (x : ℕ) : x ∈ children (parent x) := by
  by_cases he : x % 2 = 0
  · rw [parent, if_pos he]
    simp only [children, List.mem_append, List.mem_singleton]
    exact Or.inr (by omega)
  · by_cases hp : x.Prime
    · rw [parent, if_neg he, if_pos hp]
      have hle : 2 ≤ x ^ 2 := by nlinarith [hp.two_le]
      have hs : x ^ 2 - 2 + 2 = x ^ 2 := Nat.sub_add_cancel hle
      have hmod : x ^ 2 % 2 = 1 := by
        rw [Nat.pow_mod, show x % 2 = 1 by omega]
      have ho : (x ^ 2 - 2) % 2 ≠ 0 := by omega
      simp [children, ho, hs, Nat.sqrt_eq', hp]
    · rw [parent, if_neg he, if_neg hp]
      have hn : (x - 1) % 2 = 0 := by omega
      have hs : x - 1 + 1 = x := by omega
      simp [children, hn, hs, hp]

private theorem children_nodup (n : ℕ) : (children n).Nodup := by
  by_cases he : n % 2 = 0
  · have hne : n + 1 ≠ 2 * n := by omega
    by_cases hp : (n + 1).Prime <;> simp [children, he, hp, hne]
  · by_cases hp : (n + 2).sqrt.Prime ∧ (n + 2).sqrt ^ 2 = n + 2
    · have hne : (n + 2).sqrt ≠ 2 * n := by
        intro h
        have hs := hp.2
        rw [h] at hs
        have hprime : (2 * n).Prime := h ▸ hp.1
        rcases hprime.eq_two_or_odd with htwo | hodd
        · have hn : n = 1 := by omega
          subst n
          norm_num at hs
        · omega
      simp [children, he, hp, hne]
    · simp [children, he, hp]

private theorem level_nodup (d : ℕ) : (level d).Nodup := by
  induction d with
  | zero => simp [level]
  | succ d ih =>
    rw [level, List.nodup_flatMap]
    refine ⟨fun n _ => children_nodup n, ih.imp ?_⟩
    intro x y hne z hx hy
    exact hne ((of_mem_children hx).symm.trans (of_mem_children hy))

private theorem mem_level (d n : ℕ) : n ∈ level d ↔ (parent^[d]) n = 1 := by
  induction d generalizing n with
  | zero => simp [level]
  | succ d ih =>
    rw [level, List.mem_flatMap, Function.iterate_succ_apply, ← ih]
    constructor
    · rintro ⟨x, hx, hn⟩
      rwa [of_mem_children hn]
    · intro h
      exact ⟨parent n, h, mem_children_parent n⟩

private theorem zero_iterate (d : ℕ) : (parent^[d]) 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    decide

-- After reaching the root, the next iterate is zero and remains zero.
private theorem no_later_root {n a b : ℕ} (hab : a < b)
    (ha : (parent^[a]) n = 1) (hb : (parent^[b]) n = 1) : False := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show b - a ≠ 0 by omega)
  have hsum : b = (k + 1) + a := by omega
  rw [hsum, Function.iterate_add_apply, ha, Function.iterate_succ_apply,
    show parent 1 = 0 by decide, zero_iterate] at hb
  exact Nat.zero_ne_one hb

theorem enumeration
    (h : ∀ n : ℕ, 0 < n → ∃ d : ℕ, (parent^[d]) n = 1) :
    (∀ d : ℕ, (level d).Nodup) ∧
      (∀ n : ℕ, 0 < n → ∃! d : ℕ, n ∈ level d) := by
  refine ⟨level_nodup, ?_⟩
  intro n hn
  obtain ⟨d, hd⟩ := h n hn
  refine ⟨d, (mem_level d n).2 hd, ?_⟩
  intro e he
  have he' := (mem_level e n).1 he
  rcases lt_trichotomy e d with hlt | heq | hgt
  · exact (no_later_root hlt he' hd).elim
  · exact heq
  · exact (no_later_root hgt hd he').elim

end OMA.P_oeis_a341742

theorem OMA.solution : type_of% @OMA.S_oeis_a341742.main := by
  intro _ reachesRoot
  exact OMA.P_oeis_a341742.enumeration reachesRoot
