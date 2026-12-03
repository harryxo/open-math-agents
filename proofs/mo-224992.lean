import OMAStatements.S_mo_224992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224992.main := by
  let M := {n : ℕ // 0 < n}
  let cat (x y : M) : M := ⟨x.val + y.val, Nat.add_pos_left x.property _⟩
  let one : M := ⟨1, by decide⟩
  refine ⟨M, cat, one, one, fun x y => y.val ≤ x.val, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    apply Subtype.ext
    exact (Nat.add_assoc x.val y.val z.val).symm
  · intro x y z w h
    have hs : x.val + y.val = z.val + w.val := congrArg Subtype.val h
    rcases lt_trichotomy x.val z.val with hlt | heq | hgt
    · let u : M := ⟨z.val - x.val, by omega⟩
      refine Or.inr ⟨u, Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
      · change x.val + (z.val - x.val) = z.val
        omega
      · change y.val = z.val - x.val + w.val
        omega
    · exact Or.inl ⟨Subtype.ext heq, Subtype.ext (by omega)⟩
    · let u : M := ⟨x.val - z.val, by omega⟩
      refine Or.inr ⟨u, Or.inr ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
      · change x.val = z.val + (x.val - z.val)
        omega
      · change x.val - z.val + y.val = w.val
        omega
  · intro x y h
    have hs : 1 = x.val + y.val := congrArg Subtype.val h
    have hx := x.property
    have hy := y.property
    omega
  · intro x y h
    have hs : 1 = x.val + y.val := congrArg Subtype.val h
    have hx := x.property
    have hy := y.property
    omega
  · intro x y
    constructor
    · intro h
      rcases lt_or_eq_of_le h with hlt | heq
      · let z : M := ⟨x.val - y.val, by omega⟩
        refine Or.inr ⟨z, one, Or.inl (Subtype.ext ?_)⟩
        change x.val = y.val + (x.val - y.val)
        omega
      · exact Or.inl (Subtype.ext heq)
    · rintro (rfl | ⟨z, w, h | h | h⟩)
      · exact le_rfl
      · have hs : x.val = y.val + z.val := congrArg Subtype.val h
        omega
      · have hs : x.val = z.val + y.val := congrArg Subtype.val h
        omega
      · have hs : x.val = z.val + y.val + w.val := congrArg Subtype.val h
        omega
