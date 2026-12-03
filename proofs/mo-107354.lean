import OMAStatements.S_mo_107354
import Mathlib

open Set OMA.S_mo_107354

namespace OMA.P_mo_107354

/-- A dense open set contains a cylinder above each prefix with a common suffix. -/
private theorem uniform_suffix {U : Set (ℕ → Bool)} (hopen : IsOpen U) (hdense : Dense U)
    (a : ℕ) : ∃ b > a, ∃ word : ℕ → Bool,
      ∀ z : ℕ → Bool, (∀ i, a ≤ i → i < b → z i = word i) → z ∈ U := by
  classical
  have extend (P : Finset (Fin a → Bool)) :
      ∃ b > a, ∃ word : ℕ → Bool, ∀ z : ℕ → Bool,
        (fun i : Fin a => z i) ∈ P →
        (∀ i, a ≤ i → i < b → z i = word i) → z ∈ U := by
    induction P using Finset.induction_on with
    | empty =>
        exact ⟨a + 1, Nat.lt_succ_self _, fun _ => false, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert headBits P _ ih =>
        obtain ⟨b, hab, word, hword⟩ := ih
        let base (i : ℕ) : Bool := if h : i < a then headBits ⟨i, h⟩ else word i
        obtain ⟨y, hyU, hybase⟩ := hdense.exists_mem_open
          (PiNat.isOpen_cylinder (fun _ => Bool) base b) ⟨base, PiNat.self_mem_cylinder base b⟩
        obtain ⟨_V, ⟨v, n, rfl⟩, hyv, hvU⟩ :=
          (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hyU hopen
        have hycyl : PiNat.cylinder y n ⊆ U := by
          rw [PiNat.mem_cylinder_iff_eq.mp hyv]
          exact hvU
        refine ⟨max b n, hab.trans_le (le_max_left _ _), y, ?_⟩
        intro z hz hzs
        rcases Finset.mem_insert.mp hz with hprefix | hprior
        · apply hycyl
          refine PiNat.mem_cylinder_iff.mpr fun i hi => ?_
          by_cases hia : i < a
          · calc
              z i = headBits ⟨i, hia⟩ := congrFun hprefix ⟨i, hia⟩
              _ = base i := by simp [base, hia]
              _ = y i := (PiNat.mem_cylinder_iff.mp hybase i (hia.trans hab)).symm
          · exact hzs i (Nat.le_of_not_gt hia) (hi.trans_le (le_max_right _ _))
        · refine hword z hprior fun i hia hib => ?_
          calc
            z i = y i := hzs i hia (hib.trans_le (le_max_left _ _))
            _ = base i := PiNat.mem_cylinder_iff.mp hybase i hib
            _ = word i := dif_neg (not_lt_of_ge hia)
  obtain ⟨b, hab, word, hword⟩ := extend Finset.univ
  exact ⟨b, hab, word, fun z hz => hword z (Finset.mem_univ _) hz⟩

private theorem block_index_unique {p : ℕ → ℕ} (hp : StrictMono p) {m n i : ℕ}
    (hm : i ∈ block p m) (hn : i ∈ block p n) : m = n := by
  have aux (j k : ℕ) (hj : i ∈ block p j) (hk : i ∈ block p k) : k ≤ j := by
    by_contra! h
    exact (not_lt_of_ge ((hp.monotone (Nat.succ_le_of_lt h)).trans hk.1)) hj.2
  exact le_antisymm (aux n m hn hm) (aux m n hm hn)

/-- The one-dimensional meagre-ideal partition theorem. -/
private theorem meagre_partition (I : Order.Ideal (Set ℕ)) (hI : IsMeagreIdeal I) :
    ∃ p : ℕ → ℕ, p 0 = 0 ∧ StrictMono p ∧ ∀ A : Set ℕ,
      (∀ N : ℕ, ∃ n ≥ N, block p n ⊆ A) → A ∉ I := by
  classical
  obtain ⟨U, hUopen, hUdense, hUcount, hUsub⟩ :=
    mem_residual_iff.mp (show {f : ℕ → Bool | {i | f i = true} ∈ I}ᶜ ∈ residual _ from hI)
  obtain ⟨V, hV⟩ := (hUcount.insert univ).exists_eq_range (by simp)
  have hVopenDense (n : ℕ) : IsOpen (V n) ∧ Dense (V n) := by
    have hmem : V n ∈ insert univ U := by rw [hV]; exact mem_range_self n
    rcases mem_insert_iff.mp hmem with heq | hU
    · rw [heq]
      exact ⟨isOpen_univ, dense_univ⟩
    · exact ⟨hUopen _ hU, hUdense _ hU⟩
  -- At step n the suffix forces membership in each of the first n + 1 open sets.
  let W (n : ℕ) : Set (ℕ → Bool) := ⋂ i : Fin (n + 1), V i
  have hWopen (n : ℕ) : IsOpen (W n) :=
    isOpen_iInter_of_finite fun i => (hVopenDense i).1
  have hWdense (n : ℕ) : Dense (W n) := by
    change Dense (⋂ i : Fin (n + 1), V i)
    rw [← sInter_range]
    apply (finite_range _).dense_sInter
    · rintro _ ⟨i, rfl⟩
      exact (hVopenDense i).1
    · rintro _ ⟨i, rfl⟩
      exact (hVopenDense i).2
  have hex (n a : ℕ) : ∃ b > a, ∃ word : ℕ → Bool,
      ∀ z : ℕ → Bool, (∀ i, a ≤ i → i < b → z i = word i) → z ∈ W n :=
    uniform_suffix (hWopen n) (hWdense n) a
  choose b hab word hword using hex
  let p : ℕ → ℕ := fun n => Nat.rec 0 (fun n a => b n a) n
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun n => hab n (p n)
  refine ⟨p, rfl, hp, ?_⟩
  intro A hA hAI
  -- Keep the prescribed bits on the blocks contained in A and use zero elsewhere.
  let B : Set ℕ := {i | ∃ m, block p m ⊆ A ∧ i ∈ block p m ∧ word m (p m) i = true}
  let x (i : ℕ) : Bool := decide (i ∈ B)
  have hxtrue (i : ℕ) : x i = true ↔ i ∈ B := by simp [x]
  have hxW (m : ℕ) (hm : block p m ⊆ A) : x ∈ W m := by
    refine hword m (p m) x fun i hi1 hi2 => ?_
    have hi : i ∈ block p m := ⟨hi1, hi2⟩
    cases hbit : word m (p m) i with
    | true =>
        exact (hxtrue i).mpr ⟨m, hm, hi, hbit⟩
    | false =>
        cases hxi : x i with
        | false => rfl
        | true =>
            obtain ⟨k, _, hki, hkbit⟩ := (hxtrue i).mp hxi
            have hkm : k = m := block_index_unique hp hki hi
            subst k
            rw [hbit] at hkbit
            cases hkbit
  have hxu : x ∈ ⋂₀ U := by
    apply mem_sInter.mpr
    intro V' hV'
    have hmem : V' ∈ range V := by
      rw [← hV]
      exact mem_insert_of_mem _ hV'
    obtain ⟨n, rfl⟩ := hmem
    obtain ⟨m, hnm, hm⟩ := hA n
    exact mem_iInter.mp (hxW m hm) ⟨n, Nat.lt_succ_of_le hnm⟩
  have hxnot : {i | x i = true} ∉ I := hUsub hxu
  apply hxnot
  apply I.lower _ hAI
  intro i hi
  obtain ⟨m, hm, hmi, _⟩ := (hxtrue i).mp hi
  exact hm hmi

/-- Merge countably many interval partitions so that late blocks contain a block of each
partition already considered. -/
private def common_endpoints (r : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (common_endpoints r n + 1)
      ((Finset.range (n + 1)).sup fun x => r x (common_endpoints r n + 1))

private theorem common_endpoints_mono (r : ℕ → ℕ → ℕ) : StrictMono (common_endpoints r) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)

private theorem block_subset_common (r : ℕ → ℕ → ℕ) (hr : ∀ x, StrictMono (r x))
    {x n : ℕ} (hxn : x ≤ n) :
    block (r x) (common_endpoints r n) ⊆ block (common_endpoints r) n := by
  intro j hj
  refine ⟨(hr x).le_apply.trans hj.1, hj.2.trans_le ?_⟩
  change r x (common_endpoints r n + 1) ≤ common_endpoints r (n + 1)
  rw [common_endpoints]
  exact (Finset.le_sup (f := fun a => r a (common_endpoints r n + 1))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hxn))).trans (le_max_right _ _)

end OMA.P_mo_107354

open OMA.P_mo_107354

theorem OMA.solution : type_of% @OMA.S_mo_107354.main := by
  classical
  intro I J hI hJ
  obtain ⟨p, hp0, hp, hpI⟩ := meagre_partition I hI
  choose r _hr0 hr hrJ using fun x => meagre_partition (J x) (hJ x)
  let q := common_endpoints r
  have hq := common_endpoints_mono r
  refine ⟨p, q, hp0, rfl, hp, hq, ?_⟩
  intro A hA
  apply hpI
  intro M
  obtain ⟨m, hm, hColumns⟩ := hA M
  refine ⟨m, hm, ?_⟩
  intro x hx
  apply hrJ x
  intro N
  obtain ⟨n, hn, hRect⟩ := hColumns (max N x)
  have hxn : x ≤ n := (le_max_right _ _).trans hn
  have hNq : N ≤ q n := ((le_max_left _ _).trans hn).trans hq.le_apply
  exact ⟨q n, hNq, fun y hy => hRect ⟨hx, block_subset_common r hr hxn hy⟩⟩
