import OMAStatements.S_mo_179540
import Mathlib

open Polynomial Matrix

namespace OMA.P_mo_179540

theorem fb_pow {k l : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (j : ℕ) :
    (fromBlocks B 0 0 (1 : Matrix (Fin l) (Fin l) ℤ)) ^ j = fromBlocks (B ^ j) 0 0 1 := by
  induction j with
  | zero => simp [fromBlocks_one]
  | succ j ih => rw [pow_succ, ih, fromBlocks_multiply, pow_succ]; simp

theorem upper (n p : ℕ) (hp : p.Prime) (A : GL (Fin n) ℤ) (hA : orderOf A = p) :
    p - 1 ≤ n := by
  haveI := Fact.mk hp
  set f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ := (Int.castRingHom ℚ).mapMatrix
  have hinj : Function.Injective f := by
    intro x y h
    ext i j
    have := congrFun (congrFun h i) j
    simpa [f] using this
  set B := f (A : Matrix (Fin n) (Fin n) ℤ)
  have hAp : A ^ p = 1 := by rw [← hA]; exact pow_orderOf_eq_one A
  have hA1 : A ≠ 1 := by
    intro h; rw [h, orderOf_one] at hA; exact hp.one_lt.ne hA
  have hBp : B ^ p = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hAp, Units.val_one, map_one]
  have hB1 : B ≠ 1 := by
    intro h
    apply hA1
    apply Units.ext
    apply hinj
    rw [Units.val_one, map_one]; exact h
  set q := minpoly ℚ B
  have hcyc : X ^ p - 1 = cyclotomic p ℚ * (X - 1) := (cyclotomic_prime_mul_X_sub_one ℚ p).symm
  have hq : q ∣ cyclotomic p ℚ * (X - 1) := by
    rw [← hcyc, minpoly.dvd_iff]; simp [hBp]
  have hqc : q ∣ B.charpoly := Matrix.minpoly_dvd_charpoly B
  have hqn : q.natDegree ≤ n := by
    have := natDegree_le_of_dvd hqc (B.charpoly_monic.ne_zero)
    simpa using this
  by_cases hd : cyclotomic p ℚ ∣ q
  · have hq0 : q ≠ 0 := minpoly.ne_zero (Matrix.isIntegral B)
    have := natDegree_le_of_dvd hd hq0
    rw [natDegree_cyclotomic, Nat.totient_prime hp] at this
    omega
  · exfalso
    have hirr : Irreducible (cyclotomic p ℚ) := cyclotomic.irreducible_rat hp.pos
    have hcop : IsCoprime (cyclotomic p ℚ) q := (hirr.coprime_iff_not_dvd).mpr hd
    have h2 : q ∣ X - 1 := hcop.symm.dvd_of_dvd_mul_left hq
    rw [minpoly.dvd_iff] at h2
    apply hB1
    simpa [sub_eq_zero] using h2

theorem lower (n p : ℕ) (hp : p.Prime) (h : p - 1 ≤ n) :
    ∃ A : GL (Fin n) ℤ, orderOf A = p := by
  haveI := Fact.mk hp
  set g := cyclotomic p ℤ
  have hg : g.Monic := cyclotomic.monic p ℤ
  set pb := AdjoinRoot.powerBasis' hg
  have hdim : pb.dim = p - 1 := by
    show g.natDegree = p - 1
    rw [natDegree_cyclotomic, Nat.totient_prime hp]
  set r := AdjoinRoot.root g
  have hrp : r ^ p = 1 := by
    have : AdjoinRoot.mk g (X ^ p - 1) = 0 := by
      rw [AdjoinRoot.mk_eq_zero, ← cyclotomic_prime_mul_X_sub_one]
      exact dvd_mul_right _ _
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at this
    exact this
  have hr1 : r ≠ 1 := by
    intro hr
    have : AdjoinRoot.mk g (X - 1) = 0 := by
      rw [map_sub, AdjoinRoot.mk_X, map_one, show AdjoinRoot.root g = 1 from hr, sub_self]
    rw [AdjoinRoot.mk_eq_zero] at this
    have hdeg := natDegree_le_of_dvd this (X_sub_C_ne_zero 1)
    have h1 : (X - 1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
    rw [natDegree_cyclotomic, Nat.totient_prime hp, h1] at hdeg
    have hp2 : p = 2 := by have := hp.two_le; omega
    subst hp2
    have h3 := Polynomial.eval_dvd (x := (-1 : ℤ)) this
    simp [g, cyclotomic_two] at h3
  set L := Algebra.leftMulMatrix pb.basis
  have hLinj : Function.Injective L := Algebra.leftMulMatrix_injective pb.basis
  set M0 := L r
  have hM0p : M0 ^ p = 1 := by rw [← map_pow, hrp, map_one]
  have hM01 : M0 ≠ 1 := by
    intro hM; apply hr1; apply hLinj; rw [map_one]; exact hM
  have hn : pb.dim + (n - (p - 1)) = n := by omega
  set e : Fin pb.dim ⊕ Fin (n - (p - 1)) ≃ Fin n := finSumFinEquiv.trans (finCongr hn)
  set R := reindexAlgEquiv ℤ ℤ e
  set M := R (fromBlocks M0 0 0 (1 : Matrix (Fin (n - (p - 1))) (Fin (n - (p - 1))) ℤ))
  have hMp : M ^ p = 1 := by
    rw [← map_pow, fb_pow, hM0p, fromBlocks_one, map_one]
  have hM1 : M ≠ 1 := by
    intro hM
    apply hM01
    rw [← map_one R, ← fromBlocks_one] at hM
    have := R.injective hM
    exact (fromBlocks_inj.mp this).1
  refine ⟨Units.ofPowEqOne M p hMp hp.ne_zero, ?_⟩
  apply orderOf_eq_prime
  · exact Units.pow_ofPowEqOne _ _
  · intro hU
    apply hM1
    have := congrArg Units.val hU
    simpa using this

end OMA.P_mo_179540

theorem OMA.solution : type_of% @OMA.S_mo_179540.main := by
  intro n p hp
  exact ⟨fun ⟨A, hA⟩ => OMA.P_mo_179540.upper n p hp A hA, OMA.P_mo_179540.lower n p hp⟩
