import OMAStatements.S_mo_507151
import Mathlib

namespace OMA.P_mo_507151

open Set

private theorem infinite_color_class {β : Type*} [Finite β] (f : ℕ → β)
    {s : Set ℕ} (hs : s.Infinite) : ∃ c, {n ∈ s | f n = c}.Infinite := by
  letI : Infinite s := infinite_coe_iff.mpr hs
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber (fun n : s => f n)
  have hfiber : ((fun n : s => f n) ⁻¹' {c}).Infinite := infinite_coe_iff.mp hc
  refine ⟨c, (hfiber.image Subtype.val_injective.injOn).mono ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  exact ⟨n.property, by simpa using hn⟩

private theorem homogeneous_pairs {β : Type*} [Finite β] (k : ℕ → ℕ → β) :
    ∃ I : Set ℕ, I.Infinite ∧ ∃ d, ∀ n ∈ I, ∀ m ∈ I, n < m → k n m = d := by
  classical
  have step (s : {s : Set ℕ // s.Infinite}) :
      ∃ (a : ℕ) (c : β) (t : {s : Set ℕ // s.Infinite}),
        a ∈ s.val ∧ t.val ⊆ s.val ∧ ∀ b ∈ t.val, a < b ∧ k a b = c := by
    obtain ⟨a, ha⟩ := s.property.nonempty
    have htail : (s.val \ Iic a).Infinite := s.property.sdiff (finite_Iic a)
    obtain ⟨c, hc⟩ := infinite_color_class (k a) htail
    refine ⟨a, c, ⟨_, hc⟩, ha, fun b hb => hb.1.1, ?_⟩
    intro b hb
    exact ⟨lt_of_not_ge hb.1.2, hb.2⟩
  choose point color next hpoint hnext hcolor using step
  let sets : ℕ → {s : Set ℕ // s.Infinite} :=
    Nat.rec ⟨univ, infinite_univ⟩ (fun _ s => next s)
  let a (n : ℕ) := point (sets n)
  let colors (n : ℕ) := color (sets n)
  have hanti : Antitone (fun n => (sets n).val) :=
    antitone_nat_of_succ_le fun n => hnext (sets n)
  have hpair (i j : ℕ) (hij : i < j) : a i < a j ∧ k (a i) (a j) = colors i := by
    have hj : a j ∈ (sets (i + 1)).val :=
      hanti (Nat.succ_le_of_lt hij) (hpoint (sets j))
    exact hcolor (sets i) (a j) hj
  have hmono : StrictMono a :=
    strictMono_nat_of_lt_succ fun i => (hpair i (i + 1) (Nat.lt_succ_self i)).1
  obtain ⟨d, hd⟩ := infinite_color_class colors (s := univ) infinite_univ
  refine ⟨a '' {n ∈ univ | colors n = d}, hd.image hmono.injective.injOn, d, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, _, rfl⟩ hij
  exact (hpair i j (hmono.lt_iff_lt.mp hij)).2.trans hi.2

end OMA.P_mo_507151

open OMA.S_mo_507151 OMA.P_mo_507151

theorem OMA.solution : type_of% @OMA.S_mo_507151.main := by
  intro E _ _ _ _ ε _ x _ hsym M hM k _
  obtain ⟨I, hI, d, hd⟩ := homogeneous_pairs k
  let zero : Fin M := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hM⟩
  have hzero : phase M zero = 1 := by simp [phase, zero]
  refine ⟨I, hI, d, fun _ => zero, ?_, ?_⟩
  · intro n hn m hm hlt
    simp [hd n hn m hm hlt, hzero]
  · intro n _ m _ hne
    simpa [hzero] using hsym n m hne
