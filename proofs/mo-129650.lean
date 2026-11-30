import OMAStatements.S_mo_129650
import Mathlib

namespace OMA.P_mo_129650

open Finset OMA.S_mo_129650

theorem pair_id {n : ℕ} (a b : Fin n → ℝ) :
    ∑ p : Fin n × Fin n, (a p.1 - a p.2) * (b p.1 - b p.2) =
      2 * ((n : ℝ) * ∑ i, a i * b i - (∑ i, a i) * (∑ i, b i)) := by
  have hs : ∑ x, a x * ((n : ℝ) * b x) = (n : ℝ) * ∑ x, a x * b x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [Fintype.sum_prod_type]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hs]; ring

theorem alg (a b c p q r : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hk : (a ^ 2 * r - p * q) ^ 2 ≤ (a ^ 2 * b ^ 2 - p ^ 2) * (a ^ 2 * c ^ 2 - q ^ 2)) :
    p / (a * b) * (q / (a * c)) -
        Real.sqrt ((1 - (p / (a * b)) ^ 2) * (1 - (q / (a * c)) ^ 2)) ≤ r / (b * c) ∧
      r / (b * c) ≤ p / (a * b) * (q / (a * c)) +
        Real.sqrt ((1 - (p / (a * b)) ^ 2) * (1 - (q / (a * c)) ^ 2)) := by
  have hY : 0 < a ^ 2 * b * c := by positivity
  have hprod : (1 - (p / (a * b)) ^ 2) * (1 - (q / (a * c)) ^ 2) =
      ((a ^ 2 * b ^ 2 - p ^ 2) * (a ^ 2 * c ^ 2 - q ^ 2)) / (a ^ 2 * b * c) ^ 2 := by
    rw [eq_div_iff (by positivity)]
    field_simp
  have hsq : Real.sqrt ((1 - (p / (a * b)) ^ 2) * (1 - (q / (a * c)) ^ 2)) =
      Real.sqrt ((a ^ 2 * b ^ 2 - p ^ 2) * (a ^ 2 * c ^ 2 - q ^ 2)) / (a ^ 2 * b * c) := by
    rw [hprod, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hY.le]
  have hdiff : r / (b * c) - p / (a * b) * (q / (a * c)) =
      (a ^ 2 * r - p * q) / (a ^ 2 * b * c) := by
    rw [eq_div_iff hY.ne']
    field_simp
  have habs : |a ^ 2 * r - p * q| ≤
      Real.sqrt ((a ^ 2 * b ^ 2 - p ^ 2) * (a ^ 2 * c ^ 2 - q ^ 2)) :=
    Real.abs_le_sqrt hk
  have hbound : |r / (b * c) - p / (a * b) * (q / (a * c))| ≤
      Real.sqrt ((1 - (p / (a * b)) ^ 2) * (1 - (q / (a * c)) ^ 2)) := by
    rw [hdiff, hsq, abs_div, abs_of_pos hY]
    exact div_le_div_of_nonneg_right habs hY.le
  rw [abs_le] at hbound
  constructor <;> linarith [hbound.1, hbound.2]

theorem key {ι : Type*} [Fintype ι] (f g h : ι → ℝ) (hA : 0 < ∑ i, f i ^ 2) :
    ((∑ i, f i ^ 2) * ∑ i, g i * h i - (∑ i, f i * g i) * ∑ i, f i * h i) ^ 2 ≤
      ((∑ i, f i ^ 2) * ∑ i, g i ^ 2 - (∑ i, f i * g i) ^ 2) *
        ((∑ i, f i ^ 2) * ∑ i, h i ^ 2 - (∑ i, f i * h i) ^ 2) := by
  set A := ∑ i, f i ^ 2 with hAdef
  set p := ∑ i, f i * g i with hp
  set q := ∑ i, f i * h i with hq
  set r := ∑ i, g i * h i with hr
  set B := ∑ i, g i ^ 2 with hB
  set C := ∑ i, h i ^ 2 with hC
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => A * g i - p * f i)
    (fun i => A * h i - q * f i)
  have e1 : ∑ i, (A * g i - p * f i) * (A * h i - q * f i) = A * (A * r - p * q) := by
    have : ∀ i, (A * g i - p * f i) * (A * h i - q * f i) =
        A ^ 2 * (g i * h i) - A * q * (f i * g i) - A * p * (f i * h i) + p * q * f i ^ 2 := by
      intro i; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hp, ← hq, ← hr, ← hAdef]; ring
  have e2 : ∀ (u : ι → ℝ) (s : ℝ), s = ∑ i, f i * u i →
      ∑ i, (A * u i - s * f i) ^ 2 = A * (A * ∑ i, u i ^ 2 - s ^ 2) := by
    intro u s hs
    have : ∀ i, (A * u i - s * f i) ^ 2 =
        A ^ 2 * u i ^ 2 - 2 * A * s * (f i * u i) + s ^ 2 * f i ^ 2 := by
      intro i; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hs, ← hAdef]; ring
  rw [e1, e2 g p hp, e2 h q hq] at cs
  have hA2 : 0 < A ^ 2 := by positivity
  have : A ^ 2 * (A * r - p * q) ^ 2 ≤ A ^ 2 * ((A * B - p ^ 2) * (A * C - q ^ 2)) := by
    nlinarith [cs]
  exact le_of_mul_le_mul_left this hA2

theorem final {n : ℕ} (x₁ x₂ x₃ : Fin n → ℝ)
    (h1 : 0 < (n : ℝ) * ∑ i, x₁ i ^ 2 - (∑ i, x₁ i) ^ 2)
    (h2 : 0 < (n : ℝ) * ∑ i, x₂ i ^ 2 - (∑ i, x₂ i) ^ 2)
    (h3 : 0 < (n : ℝ) * ∑ i, x₃ i ^ 2 - (∑ i, x₃ i) ^ 2) :
    cor x₁ x₂ * cor x₁ x₃ - Real.sqrt ((1 - cor x₁ x₂ ^ 2) * (1 - cor x₁ x₃ ^ 2)) ≤
        cor x₂ x₃ ∧
      cor x₂ x₃ ≤
        cor x₁ x₂ * cor x₁ x₃ + Real.sqrt ((1 - cor x₁ x₂ ^ 2) * (1 - cor x₁ x₃ ^ 2)) := by
  have hD2 : ∀ a : Fin n → ℝ, ∑ s : Fin n × Fin n, (a s.1 - a s.2) ^ 2 =
      2 * ((n : ℝ) * ∑ i, a i ^ 2 - (∑ i, a i) ^ 2) := by
    intro a
    have e := pair_id a a
    simp only [← sq] at e
    exact e
  have hpos : 0 < ∑ s : Fin n × Fin n, (x₁ s.1 - x₁ s.2) ^ 2 := by rw [hD2]; linarith
  have k := key (fun s : Fin n × Fin n => x₁ s.1 - x₁ s.2) (fun s => x₂ s.1 - x₂ s.2)
    (fun s => x₃ s.1 - x₃ s.2) hpos
  rw [hD2 x₁, hD2 x₂, hD2 x₃, pair_id x₁ x₂, pair_id x₁ x₃, pair_id x₂ x₃] at k
  unfold cor
  generalize (n : ℝ) * ∑ i, x₁ i ^ 2 - (∑ i, x₁ i) ^ 2 = A at k h1 ⊢
  generalize (n : ℝ) * ∑ i, x₂ i ^ 2 - (∑ i, x₂ i) ^ 2 = B at k h2 ⊢
  generalize (n : ℝ) * ∑ i, x₃ i ^ 2 - (∑ i, x₃ i) ^ 2 = C at k h3 ⊢
  generalize (n : ℝ) * ∑ i, x₁ i * x₂ i - (∑ i, x₁ i) * (∑ i, x₂ i) = p at k ⊢
  generalize (n : ℝ) * ∑ i, x₁ i * x₃ i - (∑ i, x₁ i) * (∑ i, x₃ i) = q at k ⊢
  generalize (n : ℝ) * ∑ i, x₂ i * x₃ i - (∑ i, x₂ i) * (∑ i, x₃ i) = r at k ⊢
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ A = a ^ 2 :=
    ⟨Real.sqrt A, Real.sqrt_pos.2 h1, (Real.sq_sqrt h1.le).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ B = b ^ 2 :=
    ⟨Real.sqrt B, Real.sqrt_pos.2 h2, (Real.sq_sqrt h2.le).symm⟩
  obtain ⟨c, hc, rfl⟩ : ∃ c, 0 < c ∧ C = c ^ 2 :=
    ⟨Real.sqrt C, Real.sqrt_pos.2 h3, (Real.sq_sqrt h3.le).symm⟩
  rw [Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, Real.sqrt_sq hc.le]
  exact alg a b c p q r ha hb hc (by linarith [k])

end OMA.P_mo_129650

theorem OMA.solution : type_of% @OMA.S_mo_129650.main := by
  intro n x₁ x₂ x₃ h1 h2 h3
  exact OMA.P_mo_129650.final x₁ x₂ x₃ h1 h2 h3
