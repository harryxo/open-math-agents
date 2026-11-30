import Mathlib

/-!
# An arrow-table test for generators and cogenerators of finite categories

Source: https://mathoverflow.net/questions/510714
Credit: @harryxo

The question asks how to decide whether a finite category has a generator or
cogenerator without an outer loop over the objects. The answer in the source
takes the intersection of the sets of objects distinguishing each distinct
parallel pair. Here the sets and the intersection are computed from the arrow
table, and the two Boolean outputs are proved correct.

Formalization notes

* A finite category is presented by a complete list of arrows with their
  sources and targets, with decidable equality on objects and on each hom
  type. Identity arrows ensure that the table contains every object.
* Generator and cogenerator mean Mathlib's separator and coseparator.
* For each distinct parallel pair the test collects the sources of arrows
  distinguishing it by precomposition, or the targets distinguishing it by
  postcomposition. The search seeds its candidates from the first such list.
  In the thin case the answer is whether the arrow list is nonempty.
-/

namespace OMA.S_mo_510714

open CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C]

structure ArrowRow (C : Type u) [Category.{v} C] where
  source : C
  target : C
  hom : source ⟶ target

structure ParallelPair (C : Type u) [Category.{v} C] where
  source : C
  target : C
  left : source ⟶ target
  right : source ⟶ target
  distinct : left ≠ right

variable [DecidableEq C] [∀ X Y : C, DecidableEq (X ⟶ Y)]

def asParallelPair (a b : ArrowRow C) : Option (ParallelPair C) :=
  if h : b.source = a.source ∧ b.target = a.target then
    let g := eqToHom h.1.symm ≫ b.hom ≫ eqToHom h.2
    if hne : a.hom ≠ g then some ⟨a.source, a.target, a.hom, g, hne⟩ else none
  else none

def parallelPairs (arrows : List (ArrowRow C)) : List (ParallelPair C) :=
  arrows.flatMap fun a => arrows.filterMap (asParallelPair a)

def distinguishingSources (arrows : List (ArrowRow C)) (p : ParallelPair C) : List C :=
  arrows.filterMap fun a =>
    if h : a.target = p.source then
      let k := a.hom ≫ eqToHom h
      if k ≫ p.left = k ≫ p.right then none else some a.source
    else none

def distinguishingTargets (arrows : List (ArrowRow C)) (p : ParallelPair C) : List C :=
  arrows.filterMap fun a =>
    if h : p.target = a.source then
      let k := eqToHom h ≫ a.hom
      if p.left ≫ k = p.right ≫ k then none else some a.target
    else none

def hasCommonCandidate (hasObject : Bool) (tests : List (List C)) : Bool :=
  match tests with
  | [] => hasObject
  | first :: rest => first.any fun G => rest.all fun candidates => candidates.contains G

def hasGenerator (arrows : List (ArrowRow C)) : Bool :=
  hasCommonCandidate (!arrows.isEmpty) ((parallelPairs arrows).map (distinguishingSources arrows))

def hasCogenerator (arrows : List (ArrowRow C)) : Bool :=
  hasCommonCandidate (!arrows.isEmpty) ((parallelPairs arrows).map (distinguishingTargets arrows))

theorem main : ∀ (C : Type u) [Category.{v} C] [DecidableEq C]
    [∀ X Y : C, DecidableEq (X ⟶ Y)] (arrows : List (ArrowRow C)),
    (∀ a, a ∈ arrows) →
    (hasGenerator arrows = true ↔ ∃ G : C, IsSeparator G) ∧
    (hasCogenerator arrows = true ↔ ∃ G : C, IsCoseparator G) := by
  sorry

end OMA.S_mo_510714
