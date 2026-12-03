import OMAStatements.S_mo_239351
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q hq hq1
  have hgeom := summable_geometric_of_lt_one hq hq1
  have hmajorant : Summable (fun n : ℕ => q * q ^ n) := hgeom.mul_left q
  have hle (n : ℕ) : q ^ ((n + 1) ^ 2) ≤ q * q ^ n := by
    rw [← pow_succ']
    apply pow_le_pow_of_le_one hq hq1.le
    calc
      n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le n))
      _ = (n + 1) ^ 2 := (pow_two _).symm
  have hsum := Summable.of_nonneg_of_le (fun n => pow_nonneg hq ((n + 1) ^ 2))
    hle hmajorant
  refine ⟨hsum, ?_⟩
  calc
    (∑' n : ℕ, q ^ ((n + 1) ^ 2)) ≤ ∑' n : ℕ, q * q ^ n :=
      hsum.tsum_le_tsum hle hmajorant
    _ = q / (1 - q) := by
      rw [hgeom.tsum_mul_left, tsum_geometric_of_lt_one hq hq1, div_eq_mul_inv]
