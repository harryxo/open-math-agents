import Mathlib

/-!
# Winning hands in the two-player climbing game

Source: https://mathoverflow.net/questions/456035

For an integer $n>1$, Alice and Bob partition the integers from $1$ through $n$ into
two nonempty hands. Alice starts
with zero on the table. A player either passes, resetting the table to zero, or removes a
number from their hand that strictly exceeds the table number and writes it on the table.
The first player to empty their hand wins. Which initial hands win for Alice, and how many
are there for each $n$?

Formalization notes:
* `CanWin a b x turn` describes a finite strategy tree for Alice to force her hand to
  become empty. A true turn belongs to Alice. Her nodes choose a legal move, and at each
  Bob node all legal responses must lead to winning trees. The pass is legal at zero too.
  Since each position has finitely many legal moves, a strategy that forces an eventual win
  against every opponent play has a finite tree by König's lemma.
* The two outputs of `winTable` are Boolean functions of the table number, one for each
  player to move. For nonterminal hands, the recurrence examines smaller hands only. At
  zero, two consecutive passes repeat the position, so a pass cannot create a first-player
  win there if all plays lose or draw.
* `winningHands n` enumerates the winning initial hands by an explicit finite computation.
  `main` gives the membership test and its cardinality as the exact count. A disproof
  would give an initial hand with the wrong classification or a wrong count for some $n$.
-/

namespace OMA.S_mo_456035

inductive CanWin : Finset ℕ → Finset ℕ → ℕ → Bool → Prop
  | emptyHand (b : Finset ℕ) (x : ℕ) (turn : Bool) : CanWin ∅ b x turn
  | alicePass {a b : Finset ℕ} {x : ℕ}
      (ha : a.Nonempty) (hb : b.Nonempty) (next : CanWin a b 0 false) : CanWin a b x true
  | alicePlay {a b : Finset ℕ} {x y : ℕ}
      (hy : y ∈ a) (hxy : x < y) (hb : b.Nonempty)
      (next : CanWin (a.erase y) b y false) : CanWin a b x true
  | bobTurn {a b : Finset ℕ} {x : ℕ}
      (ha : a.Nonempty) (hb : b.Nonempty)
      (afterPass : CanWin a b 0 true)
      (afterPlay : ∀ y ∈ b, x < y → CanWin a (b.erase y) y true) : CanWin a b x false

def winTable : ℕ → Finset ℕ → Finset ℕ → (ℕ → Bool) × (ℕ → Bool)
  | 0, a, _ => (fun _ => decide (a = ∅), fun _ => decide (a = ∅))
  | fuel + 1, a, b =>
      if a = ∅ then (fun _ => true, fun _ => true)
      else if b = ∅ then (fun _ => false, fun _ => false)
      else
        let play (x : ℕ) :=
          decide (∃ y ∈ a, x < y ∧ (winTable fuel (a.erase y) b).2 y = true)
        let reply (x : ℕ) :=
          play 0 && decide (∀ y ∈ b, x < y → (winTable fuel a (b.erase y)).1 y = true)
        (fun x => if x = 0 then play 0 else play x || reply 0, reply)

def winningHands (n : ℕ) : Finset (Finset ℕ) :=
  let cards := Finset.Icc 1 n
  cards.powerset.filter fun a =>
    a.Nonempty ∧ (cards \ a).Nonempty ∧ (winTable n a (cards \ a)).1 0 = true

theorem main : ∀ n : ℕ, 1 < n →
    let cards := Finset.Icc 1 n
    (∀ a : Finset ℕ, a ∈ winningHands n ↔
      a ⊆ cards ∧ a.Nonempty ∧ (cards \ a).Nonempty ∧ CanWin a (cards \ a) 0 true) ∧
    (winningHands n).card =
      Nat.card {a : Finset ℕ // a ⊆ cards ∧ a.Nonempty ∧
        (cards \ a).Nonempty ∧ CanWin a (cards \ a) 0 true} := by
  sorry

end OMA.S_mo_456035
