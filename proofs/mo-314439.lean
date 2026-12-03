import OMAStatements.S_mo_314439
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314439.main := by
  intro X d d' A B r p hA hB h
  constructor
  · intro x hx
    calc
      d' p x ≤ B * d p x := (h p x).2
      _ = d p x * B := mul_comm _ _
      _ < r := (lt_div_iff₀ hB).mp hx
  · intro x hx
    show d p x < r / A
    apply (lt_div_iff₀ hA).mpr
    calc
      d p x * A = A * d p x := mul_comm _ _
      _ ≤ d' p x := (h p x).1
      _ < r := hx
