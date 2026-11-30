import Mathlib

/-!
# Tensor powers of 1-dimensional semilinear representations of a finite group

Source: https://mathoverflow.net/questions/139422
Credit: Lennart Meier

Let $G$ be a finite group acting on a commutative ring $R$ via ring maps. Let $P$ be a
$1$-dimensional free $R$-module with a $G$-action satisfying $g(r\cdot x) = g(r)\cdot g(x)$
for $r\in R$ and $x\in P$, i.e. an $R$-semilinear $G$-action.

Question: Is there always some tensor power $P^{\otimes_R n}$ (with diagonal action) which is
trivial, i.e. isomorphic to $R$ as an $R$-module with semilinear $G$-action? Can $n$ be chosen
to be $|G|$?

The accepted answer: yes, $n = |G|$ always works.

`main` states that for every such $G$, $R$, $P$, the tensor power $P^{\otimes_R |G|}$ is
trivial (this answers both parts of the question positively). A disproof would exhibit a finite
group, a ring and a free rank one module with semilinear action whose $|G|$-th tensor power is
not trivial.

Formalization notes:
* The action of `G` on `R` by ring maps is `MulSemiringAction G R`; `G` is a `Group` with
  `Fintype G`, and `Fintype.card G` is $|G|$.
* `P` is an `R`-module with a `G`-action (`MulAction G P`) that is additive
  (`g • (x + y) = g • x + g • y`) and semilinear (`g • (r • x) = (g • r) • (g • x)`).
* `P` is free of rank one: there is `b : P` such that every `x : P` is `r • b` for a unique
  `r : R`.
* Translation of the tensor power: `P^{⊗n}` is free of rank one on `b ⊗ ⋯ ⊗ b`. Writing
  `g • b = c_g • b`, the diagonal action gives `g(b ⊗ ⋯ ⊗ b) = c_g ^ n • (b ⊗ ⋯ ⊗ b)`, hence
  `g (u • b^{⊗n}) = ((g • u) * c_g ^ n) • b^{⊗n}`. An isomorphism of `R`-modules with semilinear
  `G`-action `R ≅ P^{⊗n}` is determined by the image `u • b^{⊗n}` of `1`, which must be a
  generator (`u` a unit) and `G`-invariant (as `1 ∈ R` is invariant). Conversely such an element
  defines an equivariant isomorphism. So `P^{⊗n}` is trivial iff there is a unit `u : R` with
  `(g • u) * c_g ^ n = u` for all `g`; `main` states this for `n = Fintype.card G`, where `c_g` is
  any (equivalently, the unique) `c` with `g • b = c • b`.
-/

namespace OMA.S_mo_139422

universe u v w

theorem main : ∀ (G : Type u) [Group G] [Fintype G] (R : Type v) [CommRing R]
    [MulSemiringAction G R] (P : Type w) [AddCommGroup P] [Module R P] [MulAction G P],
    (∀ (g : G) (x y : P), g • (x + y) = g • x + g • y) →
    (∀ (g : G) (r : R) (x : P), g • (r • x) = (g • r) • (g • x)) →
    ∀ b : P, (∀ x : P, ∃! r : R, r • b = x) →
    ∃ u : R, IsUnit u ∧
      ∀ (g : G) (c : R), g • b = c • b → (g • u) * c ^ Fintype.card G = u := by
  sorry

end OMA.S_mo_139422
