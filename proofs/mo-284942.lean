import OMAStatements.S_mo_284942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284942.main := by
  intro A _ h
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  letI : P.IsPrime := hP
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  letI : M.IsPrime := hM.isPrime
  let S := Localization.AtPrime M
  let f := algebraMap A S
  have hprime : (P.map f).IsPrime :=
    Ideal.isPrime_map_of_isLocalizationAtPrime (S := S) M hPM
  have hrad : (P.map f).jacobson = P.map f :=
    isJacobsonRing_iff_prime_eq.mp (h M) _ hprime
  have hlocal : P.map f = IsLocalRing.maximalIdeal S :=
    hrad.symm.trans (IsLocalRing.jacobson_eq_maximalIdeal _ hprime.ne_top)
  have hEq : P = M := calc
    P = (P.map f).under A :=
      (Ideal.under_map_of_isLocalizationAtPrime (S := S) M hPM).symm
    _ = (IsLocalRing.maximalIdeal S).under A :=
      congrArg (fun J : Ideal S => J.under A) hlocal
    _ = M := Localization.AtPrime.under_maximalIdeal (I := M)
  letI : P.IsMaximal := hEq.symm ▸ hM
  exact Ideal.jacobson_eq_self_of_isMaximal
