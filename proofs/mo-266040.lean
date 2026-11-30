import OMAStatements.S_mo_266040
import Mathlib

open Filter
open scoped Topology
open OMA.S_mo_266040

namespace OMA.P_mo_266040

private theorem admits_bundled_alphabet (G A : Type*) [Group G] [Fintype A] (n : ℕ) :
    admitsEmbedding G A n (Fintype.card (Fin n → A)) := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  letI : TopologicalSpace (Fin (Fintype.card (Fin n → A))) := ⊥
  let encode := Fintype.equivFin (Fin n → A)
  refine ⟨fun x h => encode (fun i => x i h), ?_, ?_, ?_⟩
  · apply continuous_pi
    intro h
    have hencode : Continuous encode := continuous_of_discreteTopology
    exact hencode.comp (continuous_pi fun i => (continuous_apply h).comp (continuous_apply i))
  · intro x y hxy
    funext i h
    exact congrFun (encode.injective (congrFun hxy h)) i
  · intros
    rfl

private theorem card_le_of_admitsEmbedding (G A : Type*) [Group G] [Fintype A]
    (n k : ℕ) (he : admitsEmbedding G A n k) : Fintype.card (Fin n → A) ≤ k := by
  obtain ⟨f, _, hf, equivariant⟩ := he
  let constant (a : Fin n → A) : Fin n → G → A := fun i _ => a i
  have image_constant (a : Fin n → A) (h : G) :
      f (constant a) h = f (constant a) 1 := by
    simpa [constant] using (equivariant h⁻¹ (constant a) 1).symm
  have hcode : Function.Injective (fun a => f (constant a) 1) := by
    intro a b hab
    have heq : constant a = constant b := hf (funext fun h =>
      (image_constant a h).trans (hab.trans (image_constant b h).symm))
    exact funext fun i => congrFun (congrFun heq i) 1
  simpa using Fintype.card_le_of_injective _ hcode

theorem alphabetSize_eq (G A : Type*) [Group G] [Fintype A] (n : ℕ) :
    alphabetSize G A n = Fintype.card (Fin n → A) := by
  have hmem : Fintype.card (Fin n → A) ∈ {k | admitsEmbedding G A n k} :=
    admits_bundled_alphabet G A n
  unfold alphabetSize
  exact le_antisymm (csInf_le' hmem)
    (le_csInf ⟨_, hmem⟩ fun k hk => card_le_of_admitsEmbedding G A n k hk)

end OMA.P_mo_266040

open OMA.P_mo_266040

theorem OMA.solution : type_of% @OMA.S_mo_266040.main := by
  intro G A _ _ _
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [alphabetSize_eq G A n, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]
