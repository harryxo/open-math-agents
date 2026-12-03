import OMAStatements.S_oeis_a372287
import Mathlib

namespace OMA.P_oeis_a372287

open Function OMA.S_oeis_a372287

private def Reaches (x y : ℕ) : Prop :=
  ∃ t : ℕ, (collatzStep^[t]) x = y

private theorem reachesRefl (x : ℕ) : Reaches x x :=
  ⟨0, rfl⟩

private theorem reachesStep (x : ℕ) : Reaches x (collatzStep x) :=
  ⟨1, by simp⟩

private theorem reachesTrans {x y z : ℕ} (hxy : Reaches x y) (hyz : Reaches y z) :
    Reaches x z := by
  obtain ⟨u, hu⟩ := hxy
  obtain ⟨v, hv⟩ := hyz
  exact ⟨v + u, by rw [iterate_add_apply, hu, hv]⟩

private theorem oddPartOfOdd {x : ℕ} (hx : x % 2 = 1) : oddPart x = x := by
  rw [oddPart]
  exact if_neg (by omega)

private theorem oddPartOfEven {x : ℕ} (hx : x % 2 = 0) :
    oddPart x = oddPart (x / 2) := by
  by_cases h : 0 < x
  · rw [oddPart, dif_pos ⟨h, hx⟩]
  · have hx0 : x = 0 := by omega
    subst x
    rfl

private theorem oddPartOdd (x : ℕ) (hx : 0 < x) : oddPart x % 2 = 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases he : x % 2 = 0
    · have halfPos : 0 < x / 2 := by omega
      have halfLt : x / 2 < x := by omega
      exact oddPartOfEven he ▸ ih (x / 2) halfLt halfPos
    · have ho : x % 2 = 1 := by omega
      rwa [oddPartOfOdd ho]

private theorem oddPartReachable (x : ℕ) : Reaches x (oddPart x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases he : x % 2 = 0
    · by_cases hx : 0 < x
      · have hstep : collatzStep x = x / 2 := if_pos he
        have halfLt : x / 2 < x := by omega
        rw [oddPartOfEven he]
        apply reachesTrans (reachesStep x)
        simpa only [hstep] using ih (x / 2) halfLt
      · have hx0 : x = 0 := by omega
        subst x
        rw [oddPart]
        exact reachesRefl 0
    · rw [oddPartOfOdd (by omega : x % 2 = 1)]
      exact reachesRefl x

-- An ordinary step either removes a factor of two or advances the reduced orbit.
private theorem projectStep (x : ℕ) :
    oddPart (collatzStep x) = oddPart x ∨
      oddPart (collatzStep x) = reduced (oddPart x) := by
  by_cases he : x % 2 = 0
  · exact Or.inl (by rw [collatzStep, if_pos he, ← oddPartOfEven he])
  · right
    rw [collatzStep, if_neg he, oddPartOfOdd (by omega : x % 2 = 1)]
    rfl

private theorem projectOrbit (x t : ℕ) :
    ∃ s : ℕ, (reduced^[s]) (oddPart x) = oddPart ((collatzStep^[t]) x) := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨s, hs⟩ := ih
    rw [iterate_succ_apply']
    rcases projectStep ((collatzStep^[t]) x) with h | h
    · exact ⟨s, hs.trans h.symm⟩
    · exact ⟨s + 1, by rw [iterate_succ_apply', hs, ← h]⟩

private theorem reducedOdd (x : ℕ) : reduced x % 2 = 1 :=
  oddPartOdd (3 * x + 1) (by omega)

private theorem reducedReachable {x : ℕ} (hx : x % 2 = 1) : Reaches x (reduced x) := by
  have hs : collatzStep x = 3 * x + 1 := if_neg (by omega)
  apply reachesTrans (reachesStep x)
  simpa only [hs, reduced] using oddPartReachable (3 * x + 1)

private theorem reducedOrbitReachable {x : ℕ} (hx : x % 2 = 1) (t : ℕ) :
    Reaches x ((reduced^[t]) x) ∧ ((reduced^[t]) x) % 2 = 1 := by
  induction t with
  | zero => exact ⟨reachesRefl x, hx⟩
  | succ t ih =>
    rw [iterate_succ_apply']
    exact ⟨reachesTrans ih.1 (reducedReachable ih.2), reducedOdd _⟩

private theorem entryIterate {n k : ℕ} (hn : 0 < n) :
    entry n k = ((reduced^[n]) (2 * k - 1) + 5) / 6 := by
  have h : (n - 1).succ = n := by omega
  simp only [entry, ← iterate_succ_apply', h]

private theorem reducedOne : reduced 1 = 1 := by
  change oddPart 4 = 1
  rw [oddPartOfEven (by decide : 4 % 2 = 0)]
  change oddPart 2 = 1
  rw [oddPartOfEven (by decide : 2 % 2 = 0)]
  exact oddPartOfOdd (by decide : 1 % 2 = 1)

private theorem smallOddReachesOne {x : ℕ} (hx : x % 2 = 1) (hl : (x + 5) / 6 = 1) :
    Reaches x 1 := by
  have h : x = 1 ∨ x = 3 ∨ x = 5 := by omega
  rcases h with rfl | rfl | rfl
  · exact reachesRefl 1
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩

theorem equivalence : CollatzConjecture ↔ ColumnCondition := by
  constructor
  · intro h k hk
    let x := 2 * k - 1
    have hx : 0 < x := by dsimp [x]; omega
    have ho : x % 2 = 1 := by dsimp [x]; omega
    obtain ⟨t, ht⟩ := h x hx
    obtain ⟨s, hs⟩ := projectOrbit x t
    rw [oddPartOfOdd ho, ht, oddPartOfOdd (by decide : 1 % 2 = 1)] at hs
    refine ⟨s + 1, by omega, ?_⟩
    rw [entryIterate (by omega), iterate_succ_apply']
    change (reduced ((reduced^[s]) x) + 5) / 6 = 1
    rw [hs, reducedOne]
  · intro h x hx
    let y := oddPart x
    let k := (y + 1) / 2
    have hy : y % 2 = 1 := oddPartOdd x hx
    have hk : 0 < k := by dsimp [k]; omega
    have heq : 2 * k - 1 = y := by dsimp [k]; omega
    obtain ⟨n, hn, he⟩ := h k hk
    rw [entryIterate hn, heq] at he
    obtain ⟨hreach, hodd⟩ := reducedOrbitReachable hy n
    exact reachesTrans (oddPartReachable x) (reachesTrans hreach (smallOddReachesOne hodd he))

end OMA.P_oeis_a372287

theorem OMA.solution : type_of% @OMA.S_oeis_a372287.main := by
  exact OMA.P_oeis_a372287.equivalence
