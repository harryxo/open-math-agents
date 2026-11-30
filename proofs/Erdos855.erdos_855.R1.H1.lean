import OMAReductions.R_Erdos855_erdos_855_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos855_erdos_855_R1.H1 := by
  rintro ⟨N, hN⟩
  have key : ∀ x y : ℕ, N ≤ x → N ≤ y →
      Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
    intro x y hx hy
    have h := hN x y hx hy
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have h1 : (Finset.range (x + y + 1)).filter Nat.Prime ⊆
        (Finset.range (x + 1)).filter Nat.Prime ∪ (Finset.Ioc x (x + y)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp ⊢
      rcases Nat.lt_or_ge p (x + 1) with h | h
      · exact Or.inl ⟨h, hp.2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp.2⟩
    have h2 : (Finset.Icc 1 y).filter Nat.Prime ⊆ (Finset.range (y + 1)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have h3 := Finset.card_le_card h1
    have h4 := Finset.card_union_le ((Finset.range (x + 1)).filter Nat.Prime)
      ((Finset.Ioc x (x + y)).filter Nat.Prime)
    have h5 := Finset.card_le_card h2
    have h6 : ((Finset.range (x + y + 1)).filter Nat.Prime).card ≤
        ((Finset.range (x + 1)).filter Nat.Prime).card +
        ((Finset.range (y + 1)).filter Nat.Prime).card := by omega
    convert h6 using 3
  have hev := (Filter.eventually_ge_atTop N).prod_mk (Filter.eventually_ge_atTop N)
  filter_upwards [hev] with xy hxy
  exact key xy.1 xy.2 hxy.1 hxy.2
