import OMAStatements.S_mo_442553
import Mathlib

namespace OMA.P_mo_442553

open OMA.S_mo_442553
open Set Filter Topology Cardinal Ordinal

private theorem canonical_injective (X : Type*) [TopologicalSpace X] :
    Function.Injective (canonical (X := X)) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  apply Quotient.sound
  change ∀ U : Set X, IsClopen U → (x ∈ U ↔ y ∈ U)
  intro U hU
  have hQ : (DiscreteQuotient.ofIsClopen hU).proj x =
      (DiscreteQuotient.ofIsClopen hU).proj y :=
    congrArg (fun a : ProDiscrete X => a.val (DiscreteQuotient.ofIsClopen hU)) h
  exact Quotient.exact' hQ

private theorem canonical_continuous (X : Type*) [TopologicalSpace X] :
    Continuous (canonical (X := X)) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.2
  change Continuous (pointFamily (X := X))
  exact (continuous_pi fun Q => Q.proj_continuous).subtype_mk _

private theorem compact_homeomorphism (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    ∃ e : Quotient (quasicomponentSetoid X) ≃ₜ ProDiscrete X,
      (e : Quotient (quasicomponentSetoid X) → ProDiscrete X) = canonical := by
  classical
  have hs : Function.Surjective (canonical (X := X)) := by
    intro a
    obtain ⟨x, hx⟩ := DiscreteQuotient.exists_of_compat a.val a.property
    refine ⟨Quotient.mk (quasicomponentSetoid X) x, Subtype.ext (funext hx)⟩
  let e := Equiv.ofBijective canonical ⟨canonical_injective X, hs⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) (canonical_continuous X), rfl⟩

private abbrev CountableOrdinal := (ω₁ : Ordinal.{0}).ToType

private noncomputable def asOrdinal (x : CountableOrdinal) : Ordinal.{0} :=
  x.toOrd.val

noncomputable local instance : TopologicalSpace CountableOrdinal :=
  TopologicalSpace.induced asOrdinal inferInstance

private theorem inducing_asOrdinal : IsInducing asOrdinal := ⟨rfl⟩

private theorem monotone_asOrdinal : Monotone asOrdinal :=
  fun _ _ h => Ordinal.ToType.mk.symm.monotone h

private theorem asOrdinal_mk (x : Set.Iio (ω₁ : Ordinal.{0})) :
    asOrdinal (Ordinal.ToType.mk x) = x.val :=
  congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply x)

/-- A continuous map to a discrete space has a constant value on a tail of the countable ordinals. -/
private theorem constant_on_tail {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    (f : CountableOrdinal → D) (hf : Continuous f) :
    ∃ a : CountableOrdinal, ∀ x ≥ a, f x = f a := by
  classical
  by_contra h
  push Not at h
  choose next hle hne using h
  let a : ℕ → CountableOrdinal :=
    Nat.rec (Ordinal.ToType.mk ⟨0, omega0_pos.trans omega0_lt_omega_one⟩) (fun _ x => next x)
  let b : ℕ → Ordinal := fun n => asOrdinal (a n)
  have hm : Monotone b := monotone_nat_of_le_succ fun n => monotone_asOrdinal (hle (a n))
  have hu : BddAbove (range b) := ⟨ω₁, by rintro _ ⟨n, rfl⟩; exact (a n).toOrd.property.le⟩
  let l : CountableOrdinal :=
    Ordinal.ToType.mk ⟨⨆ n, b n, Ordinal.iSup_lt_omega_one fun n => (a n).toOrd.property⟩
  have ha : Tendsto a atTop (𝓝 l) := by
    apply inducing_asOrdinal.tendsto_nhds_iff.2
    change Tendsto b atTop (𝓝 (asOrdinal l))
    rw [show asOrdinal l = ⨆ n, b n from asOrdinal_mk _]
    exact tendsto_atTop_ciSup hm hu
  have hfa : Tendsto (f ∘ a) atTop (𝓝 (f l)) := hf.continuousAt.tendsto.comp ha
  rw [nhds_discrete] at hfa
  obtain ⟨n, hn⟩ := eventually_atTop.1 (tendsto_pure.1 hfa)
  exact hne (a n) ((hn (n + 1) (Nat.le_succ n)).trans (hn n le_rfl).symm)

/-- The classes on tails give the missing point at the first uncountable ordinal. -/
private theorem countable_ordinals_not_surjective :
    ∃ (X : Type) (_ : TopologicalSpace X), ¬ Function.Surjective (canonical (X := X)) := by
  classical
  refine ⟨CountableOrdinal, inferInstance, ?_⟩
  choose cutoff stable using
    fun Q : DiscreteQuotient CountableOrdinal => constant_on_tail Q.proj Q.proj_continuous
  let a : ProDiscrete CountableOrdinal :=
    ⟨fun Q => Q.proj (cutoff Q), by
      intro A B h
      let x := max (cutoff A) (cutoff B)
      change DiscreteQuotient.ofLE h (A.proj (cutoff A)) = B.proj (cutoff B)
      rw [← stable A x (le_max_left _ _), ← stable B x (le_max_right _ _)]
      exact DiscreteQuotient.ofLE_proj h x⟩
  intro hs
  obtain ⟨q, hq⟩ := hs a
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  let U : Set CountableOrdinal := asOrdinal ⁻¹' Iic (asOrdinal x)
  have hU : IsClopen U := by
    refine ⟨isClosed_Iic.preimage inducing_asOrdinal.continuous, ?_⟩
    change IsOpen (asOrdinal ⁻¹' Iic (asOrdinal x))
    rw [← Order.Iio_succ (asOrdinal x)]
    exact isOpen_Iio.preimage inducing_asOrdinal.continuous
  let Q := DiscreteQuotient.ofIsClopen hU
  have hx : asOrdinal x < (ω₁ : Ordinal.{0}) := x.toOrd.property
  have hyMem : Order.succ (asOrdinal x) < (ω₁ : Ordinal.{0}) :=
    (isSuccLimit_omega (1 : Ordinal.{0})).succ_lt hx
  let y : CountableOrdinal :=
    Ordinal.ToType.mk ⟨Order.succ (asOrdinal x), hyMem⟩
  let z := max y (cutoff Q)
  have hxz : asOrdinal x < asOrdinal z := by
    have hy : asOrdinal x < asOrdinal y := by
      rw [show asOrdinal y = Order.succ (asOrdinal x) from asOrdinal_mk _]
      exact Order.lt_succ _
    exact hy.trans_le (monotone_asOrdinal (show y ≤ z from le_max_left _ _))
  have hQ : Q.proj x = Q.proj z :=
    (congrArg (fun t : ProDiscrete CountableOrdinal => t.val Q) hq).trans
      (stable Q z (le_max_right _ _)).symm
  have hmem : x ∈ U ↔ z ∈ U := Quotient.exact' hQ
  have hxU : x ∈ U := show asOrdinal x ≤ asOrdinal x from le_rfl
  have hzU := hmem.mp hxU
  change asOrdinal z ≤ asOrdinal x at hzU
  exact hxz.not_ge hzU

end OMA.P_mo_442553

open OMA.P_mo_442553

theorem OMA.solution : type_of% @OMA.S_mo_442553.main := by
  exact ⟨compact_homeomorphism, countable_ordinals_not_surjective⟩
