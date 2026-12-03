import OMAStatements.S_mo_488582
import Mathlib

-- Credit: harryxo

namespace OMA.P_mo_488582

open OMA.S_mo_488582

private theorem card_reduction_fiber (p : ℕ) [Fact p.Prime] (n : ℕ) (y : Gn p n) :
    (Finset.univ.filter fun t : Gn p (n + 1) => redG p n t = y).card = p := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ n) := ⟨(pow_pos hp _).ne'⟩
  have : NeZero (p ^ (n + 1)) := ⟨(pow_pos hp _).ne'⟩
  let f := (redG p n).toAddMonoidHom
  have hf : Function.Surjective f := ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ n))
  have hindex : f.ker.index = p ^ n := by
    change Nat.card (Gn p (n + 1) ⧸ f.ker) = p ^ n
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  have hambient : Nat.card (Gn p (n + 1)) = p ^ (n + 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hker := f.ker.card_mul_index
  rw [hindex, hambient] at hker
  have hk : Nat.card f.ker = p :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp _) (hker.trans (pow_succ' p n))
  let F := Finset.univ.filter fun t : Gn p (n + 1) => redG p n t = y
  calc
    F.card = Nat.card F := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card f.ker := Nat.card_congr
      ((Equiv.subtypeEquivRight fun x => by simp [F, f]).trans
        (AddMonoidHom.fiberEquivKerOfSurjective hf y))
    _ = p := hk

private theorem cor_single (p : ℕ) [Fact p.Prime] {X Y : Type}
    [Fintype X] [DecidableEq Y] (f : X → Y) (y : Y) (r : ℤ_[p]) :
    cor p f (AddMonoidAlgebra.single y r) =
      r • ∑ x ∈ Finset.univ.filter (fun x => f x = y),
        AddMonoidAlgebra.single x (1 : ℤ_[p]) := by
  simp [cor]

private theorem transfer (p : ℕ) [Fact p.Prime] (n : ℕ) (x : AddMonoidAlgebra ℤ_[p] (An p n)) :
    proj p (res p (n + 1)) (cor p (redA p n) x) =
      (p : ℤ_[p]) • cor p (redG p n) (proj p (res p n) x) := by
  classical
  let lhs := (proj p (res p (n + 1))).comp (cor p (redA p n))
  let rhs := (p : ℤ_[p]) • (cor p (redG p n)).comp (proj p (res p n))
  have hmap : lhs = rhs := by
    apply AddMonoidAlgebra.lhom_ext'
    intro y
    apply LinearMap.ext_ring
    change proj p (res p (n + 1)) (cor p (redA p n) (AddMonoidAlgebra.single y 1)) =
      (p : ℤ_[p]) • cor p (redG p n) (proj p (res p n) (AddMonoidAlgebra.single y 1))
    let F (a : Gn p n) := Finset.univ.filter fun t : Gn p (n + 1) => redG p n t = a
    have hprod :
        (Finset.univ.filter fun t : An p (n + 1) => redA p n t = y) =
        F y.1 ×ˢ F y.2 := by
      ext t
      simp [F, redA, Prod.ext_iff]
    simp only [cor_single, one_smul, proj, AddMonoidAlgebra.mapDomainLinearMap_single]
    rw [hprod, map_sum, Finset.sum_product]
    simp only [AddMonoidAlgebra.mapDomainLinearMap_single]
    change (∑ u ∈ F y.1, ∑ _v ∈ F y.2, AddMonoidAlgebra.single u (1 : ℤ_[p])) =
      (p : ℤ_[p]) • ∑ u ∈ F y.1, AddMonoidAlgebra.single u (1 : ℤ_[p])
    have hcard : (F y.2).card = p := card_reduction_fiber p n y.2
    simp only [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℤ_[p], Finset.smul_sum]
  exact LinearMap.congr_fun hmap x

end OMA.P_mo_488582

theorem OMA.solution : type_of% @OMA.S_mo_488582.main := by
  intro p hp n x
  exact OMA.P_mo_488582.transfer p n x
