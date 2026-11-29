import OMAStatements.S_mo_490911
import Mathlib

namespace OMA.P_mo_490911

private inductive Point
  | fork
  | left
  | right

private instance forkTopology : TopologicalSpace Point where
  IsOpen s := Point.fork ∈ s → Point.left ∈ s ∧ Point.right ∈ s
  isOpen_univ := fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
  isOpen_inter := by
    intro U V hU hV h
    exact ⟨⟨(hU h.1).1, (hV h.2).1⟩, ⟨(hU h.1).2, (hV h.2).2⟩⟩
  isOpen_sUnion := by
    intro S hS h
    obtain ⟨U, hU, hfork⟩ := Set.mem_sUnion.mp h
    obtain ⟨hl, hr⟩ := hS U hU hfork
    exact ⟨Set.mem_sUnion.mpr ⟨U, hU, hl⟩, Set.mem_sUnion.mpr ⟨U, hU, hr⟩⟩

private theorem isOpen_iff {s : Set Point} :
    IsOpen s ↔ (Point.fork ∈ s → Point.left ∈ s ∧ Point.right ∈ s) := Iff.rfl

private theorem leaf_mem_closure {p : Point} (hp : p ≠ Point.fork) {s : Set Point} :
    p ∈ closure s ↔ p ∈ s := by
  refine ⟨?_, fun hpMem => subset_closure hpMem⟩
  intro h
  have hopen : IsOpen ({p} : Set Point) := isOpen_iff.mpr (by simp [Ne.symm hp])
  obtain ⟨q, hq, hqs⟩ := mem_closure_iff.mp h {p} hopen (by simp)
  rwa [Set.mem_singleton_iff.mp hq] at hqs

private theorem fork_mem_closure {s : Set Point} :
    Point.fork ∈ closure s ↔ s.Nonempty := by
  rw [mem_closure_iff]
  constructor
  · intro h
    simpa using h Set.univ isOpen_univ (Set.mem_univ _)
  · rintro ⟨p, hp⟩ U hU hfork
    obtain ⟨hl, hr⟩ := isOpen_iff.mp hU hfork
    cases p with
    | fork => exact ⟨_, hfork, hp⟩
    | left => exact ⟨_, hl, hp⟩
    | right => exact ⟨_, hr, hp⟩

private theorem fork_mem_closure_of_open {s : Set Point} (hs : IsOpen s) :
    Point.fork ∈ closure s ↔ Point.left ∈ s ∨ Point.right ∈ s := by
  rw [fork_mem_closure]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | fork => exact Or.inl (isOpen_iff.mp hs hp).1
    | left => exact Or.inl hp
    | right => exact Or.inr hp
  · rintro (h | h)
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

private theorem leaf_intersections {p : Point} (hp : p ≠ Point.fork) {U V W : Set Point}
    (hVW : p ∈ closure (V ∩ W)) (hUW : p ∈ closure (U ∩ W)) :
    p ∈ closure (U ∩ V ∩ W) := by
  rw [leaf_mem_closure hp] at hVW hUW ⊢
  exact ⟨⟨hUW.1, hVW.1⟩, hVW.2⟩

theorem triple_intersection (U V W : Set Point) (hU : IsOpen U) (hV : IsOpen V)
    (hW : IsOpen W) :
    closure (V ∩ W) ∩ closure (U ∩ W) ∩ closure (U ∩ V) ⊆
      closure (U ∩ V ∩ W) := by
  rintro p ⟨⟨hVW, hUW⟩, hUV⟩
  cases p with
  | fork =>
      rw [fork_mem_closure_of_open (hV.inter hW)] at hVW
      rw [fork_mem_closure_of_open (hU.inter hW)] at hUW
      rw [fork_mem_closure_of_open (hU.inter hV)] at hUV
      rw [fork_mem_closure_of_open ((hU.inter hV).inter hW)]
      simp only [Set.mem_inter_iff] at hVW hUW hUV ⊢
      tauto
  | left => exact leaf_intersections (by simp) hVW hUW
  | right => exact leaf_intersections (by simp) hVW hUW

theorem not_extremallyDisconnected : ¬ ExtremallyDisconnected Point := by
  intro h
  have hopen : IsOpen ({Point.left} : Set Point) := isOpen_iff.mpr (by simp)
  have hfork : Point.fork ∈ closure ({Point.left} : Set Point) :=
    fork_mem_closure.mpr ⟨Point.left, by simp⟩
  have hright := (isOpen_iff.mp (h.open_closure _ hopen) hfork).2
  have hmem := (leaf_mem_closure (p := Point.right) (by simp)).mp hright
  simp at hmem

theorem example_space :
    ∃ (X : Type) (_ : TopologicalSpace X),
      (∀ U V W : Set X, IsOpen U → IsOpen V → IsOpen W →
        closure (V ∩ W) ∩ closure (U ∩ W) ∩ closure (U ∩ V) ⊆
          closure (U ∩ V ∩ W)) ∧ ¬ ExtremallyDisconnected X :=
  ⟨Point, forkTopology, triple_intersection, not_extremallyDisconnected⟩

end OMA.P_mo_490911

theorem OMA.solution : type_of% @OMA.S_mo_490911.main := by
  exact OMA.P_mo_490911.example_space
