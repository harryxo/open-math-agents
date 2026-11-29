import OMAStatements.S_mo_463096
import Mathlib

namespace OMA.P_mo_463096

theorem matchPair (a b c d Q : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (Ea : a ^ 2 * (2 + b ^ 2 + c ^ 2 + d ^ 2) + Q = 2 * a * (b + c + d))
    (Eb : b ^ 2 * (2 + a ^ 2 + c ^ 2 + d ^ 2) + Q = 2 * b * (a + c + d))
    (Ec : c ^ 2 * (2 + a ^ 2 + b ^ 2 + d ^ 2) + Q = 2 * c * (a + b + d))
    (Ed : d ^ 2 * (2 + a ^ 2 + b ^ 2 + c ^ 2) + Q = 2 * d * (a + b + c)) :
    a = b ∨ c = d := by
  have e1 : (a - b) * ((a + b) * (2 + c ^ 2 + d ^ 2) - 2 * (c + d)) = 0 := by
    linear_combination Ea - Eb
  have e2 : (c - d) * ((c + d) * (2 + a ^ 2 + b ^ 2) - 2 * (a + b)) = 0 := by
    linear_combination Ec - Ed
  rcases mul_eq_zero.1 e1 with h | h
  · left; linarith
  rcases mul_eq_zero.1 e2 with h' | h'
  · right; linarith
  exfalso
  have p1 : 0 < (a + b) * (c ^ 2 + d ^ 2) := by positivity
  have p2 : 0 < (c + d) * (a ^ 2 + b ^ 2) := by positivity
  nlinarith

theorem three (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (Ea : a ^ 2 * (2 + a ^ 2 + a ^ 2 + b ^ 2) + a ^ 2 * a ^ 2 * a ^ 2 * b ^ 2 = 2 * a * (a + a + b))
    (Eb : b ^ 2 * (2 + a ^ 2 + a ^ 2 + a ^ 2) + a ^ 2 * a ^ 2 * a ^ 2 * b ^ 2 = 2 * b * (a + a + a)) :
    a = 1 ∧ b = 1 := by
  have e1 : (a - b) * ((a + b) * (1 + a ^ 2) - 2 * a) = 0 := by
    linear_combination (Ea - Eb) / 2
  have Eb' : b * (2 + 3 * a ^ 2 + a ^ 6) = 6 * a := by
    have h : b * (b * (2 + 3 * a ^ 2 + a ^ 6) - 6 * a) = 0 := by linear_combination Eb
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith
  rcases mul_eq_zero.1 e1 with h | h
  · have hab : a = b := by linarith
    subst hab
    have h2 : (a ^ 2 - 1) * (a ^ 4 + a ^ 2 + 4) = 0 := by
      have h3 : a * ((a ^ 2 - 1) * (a ^ 4 + a ^ 2 + 4)) = 0 := by linear_combination Eb'
      rcases mul_eq_zero.1 h3 with h3 | h3
      · linarith
      · exact h3
    rcases mul_eq_zero.1 h2 with h2 | h2
    · have : a = 1 := by nlinarith
      exact ⟨this, this⟩
    · nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]
  · exfalso
    have hb1 : b * (1 + a ^ 2) = a * (1 - a ^ 2) := by linarith
    have hlt : a ^ 2 < 1 := by
      have : 0 < a * (1 - a ^ 2) := by rw [← hb1]; positivity
      nlinarith
    have key : a * ((1 - a ^ 2) * (2 + 3 * a ^ 2 + a ^ 6) - 6 * (1 + a ^ 2)) = 0 := by
      linear_combination -(2 + 3 * a ^ 2 + a ^ 6) * hb1 + (1 + a ^ 2) * Eb'
    rcases mul_eq_zero.1 key with k | k
    · linarith
    · have a2 : 0 < a ^ 2 := by positivity
      have a6 : a ^ 6 < 1 := by
        have : a ^ 6 = (a ^ 2) ^ 3 := by ring
        rw [this]; exact pow_lt_one₀ a2.le hlt (by norm_num)
      nlinarith [mul_pos a2 a2, pow_pos ha 6]

theorem fin4 (a b c d : ℝ) (ha : 0 < a) (hd : 0 < d)
    (Ea : a ^ 2 * (2 + b ^ 2 + c ^ 2 + d ^ 2) + a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 = 2 * a * (b + c + d))
    (Ed : d ^ 2 * (2 + a ^ 2 + b ^ 2 + c ^ 2) + a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 = 2 * d * (a + b + c))
    (hab : a = b) (hac : a = c) : a = 1 ∧ d = 1 := by
  subst hab hac
  exact three a d ha hd (by linear_combination Ea) (by linear_combination Ed)

theorem core (y1 y2 y3 y4 : ℝ) (p1 : 0 < y1) (p2 : 0 < y2) (p3 : 0 < y3) (p4 : 0 < y4)
    (E1 : y1 ^ 2 * (2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) + y1 ^ 2 * y2 ^ 2 * y3 ^ 2 * y4 ^ 2
      = 2 * y1 * (y2 + y3 + y4))
    (E2 : y2 ^ 2 * (2 + y1 ^ 2 + y3 ^ 2 + y4 ^ 2) + y1 ^ 2 * y2 ^ 2 * y3 ^ 2 * y4 ^ 2
      = 2 * y2 * (y1 + y3 + y4))
    (E3 : y3 ^ 2 * (2 + y1 ^ 2 + y2 ^ 2 + y4 ^ 2) + y1 ^ 2 * y2 ^ 2 * y3 ^ 2 * y4 ^ 2
      = 2 * y3 * (y1 + y2 + y4))
    (E4 : y4 ^ 2 * (2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) + y1 ^ 2 * y2 ^ 2 * y3 ^ 2 * y4 ^ 2
      = 2 * y4 * (y1 + y2 + y3)) :
    y1 = 1 ∧ y2 = 1 ∧ y3 = 1 ∧ y4 = 1 := by
  have m12 := matchPair y1 y2 y3 y4 _ p1 p2 p3 p4 E1 E2 E3 E4
  have m13 := matchPair y1 y3 y2 y4 (y1 ^ 2 * y2 ^ 2 * y3 ^ 2 * y4 ^ 2) p1 p3 p2 p4
    (by linear_combination E1) (by linear_combination E3) (by linear_combination E2)
    (by linear_combination E4)
  have m14 := matchPair y1 y4 y2 y3 (y1 ^ 2 * y2 ^ 2 * y3 ^ 2 * y4 ^ 2) p1 p4 p2 p3
    (by linear_combination E1) (by linear_combination E4) (by linear_combination E2)
    (by linear_combination E3)
  rcases m12 with h12 | h34 <;> rcases m13 with h13 | h24 <;> rcases m14 with h14 | h23
  · obtain ⟨ha, hd⟩ := fin4 y1 y2 y3 y4 p1 p4 (by linear_combination E1)
      (by linear_combination E4) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨ha, hd⟩ := fin4 y1 y2 y3 y4 p1 p4 (by linear_combination E1)
      (by linear_combination E4) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨ha, hd⟩ := fin4 y1 y2 y4 y3 p1 p3 (by linear_combination E1)
      (by linear_combination E3) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨ha, hd⟩ := fin4 y1 y2 y3 y4 p1 p4 (by linear_combination E1)
      (by linear_combination E4) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨ha, hd⟩ := fin4 y1 y3 y4 y2 p1 p2 (by linear_combination E1)
      (by linear_combination E2) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨ha, hd⟩ := fin4 y1 y2 y3 y4 p1 p4 (by linear_combination E1)
      (by linear_combination E4) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨ha, hd⟩ := fin4 y1 y2 y3 y4 p1 p4 (by linear_combination E1)
      (by linear_combination E4) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨ha, hd⟩ := fin4 y2 y3 y4 y1 p2 p1 (by linear_combination E2)
      (by linear_combination E1) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem sqrtProd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a ^ 2 * b ^ 2) = a * b := by
  rw [← mul_pow, Real.sqrt_sq (by positivity)]

theorem conv (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (e : 2 + b ^ 2 + c ^ 2 + d ^ 2 + b ^ 2 * c ^ 2 * d ^ 2 -
      2 * (b ^ 2 / (a * b) + c ^ 2 / (a * c) + d ^ 2 / (a * d)) = 0) :
    a ^ 2 * (2 + b ^ 2 + c ^ 2 + d ^ 2) + a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2
      = 2 * a * (b + c + d) := by
  have h1 : b ^ 2 / (a * b) = b / a := by field_simp
  have h2 : c ^ 2 / (a * c) = c / a := by field_simp
  have h3 : d ^ 2 / (a * d) = d / a := by field_simp
  rw [h1, h2, h3] at e
  have ha' : a ≠ 0 := ha.ne'
  have key : a ^ 2 * (2 + b ^ 2 + c ^ 2 + d ^ 2 + b ^ 2 * c ^ 2 * d ^ 2 -
      2 * (b / a + c / a + d / a)) = a ^ 2 * (2 + b ^ 2 + c ^ 2 + d ^ 2) +
      a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 - 2 * a * (b + c + d) := by
    field_simp
  rw [e, mul_zero] at key
  linarith

theorem conv2 (a b c d u v w : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hu : u = a * b) (hv : v = a * c) (hw : w = a * d)
    (e : 2 + b ^ 2 + c ^ 2 + d ^ 2 + b ^ 2 * c ^ 2 * d ^ 2 -
      2 * (b ^ 2 / u + c ^ 2 / v + d ^ 2 / w) = 0) :
    a ^ 2 * (2 + b ^ 2 + c ^ 2 + d ^ 2) + a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2
      = 2 * a * (b + c + d) := by
  subst hu hv hw
  exact conv a b c d ha hb hc hd e

theorem posSq (y : ℝ) (hy : 0 < y) (h : y ^ 2 = 1) : y = 1 := by
  nlinarith

end OMA.P_mo_463096

open OMA.P_mo_463096 in
theorem OMA.solution : type_of% @OMA.S_mo_463096.main := by
  intro x1 x2 x3 x4 h1 h2 h3 h4
  obtain ⟨y1, p1, rfl⟩ : ∃ y, 0 < y ∧ x1 = y ^ 2 :=
    ⟨Real.sqrt x1, Real.sqrt_pos.2 h1, (Real.sq_sqrt h1.le).symm⟩
  obtain ⟨y2, p2, rfl⟩ : ∃ y, 0 < y ∧ x2 = y ^ 2 :=
    ⟨Real.sqrt x2, Real.sqrt_pos.2 h2, (Real.sq_sqrt h2.le).symm⟩
  obtain ⟨y3, p3, rfl⟩ : ∃ y, 0 < y ∧ x3 = y ^ 2 :=
    ⟨Real.sqrt x3, Real.sqrt_pos.2 h3, (Real.sq_sqrt h3.le).symm⟩
  obtain ⟨y4, p4, rfl⟩ : ∃ y, 0 < y ∧ x4 = y ^ 2 :=
    ⟨Real.sqrt x4, Real.sqrt_pos.2 h4, (Real.sq_sqrt h4.le).symm⟩
  rw [sqrtProd y1 y2 p1 p2, sqrtProd y1 y3 p1 p3, sqrtProd y1 y4 p1 p4,
    sqrtProd y2 y3 p2 p3, sqrtProd y2 y4 p2 p4, sqrtProd y3 y4 p3 p4]
  constructor
  · rintro ⟨e1, e2, e3, e4⟩
    have E1 := conv2 y1 y2 y3 y4 _ _ _ p1 p2 p3 p4 (by ring) (by ring) (by ring) e1
    have E2 := conv2 y2 y1 y3 y4 _ _ _ p2 p1 p3 p4 (by ring) (by ring) (by ring) e2
    have E3 := conv2 y3 y1 y2 y4 _ _ _ p3 p1 p2 p4 (by ring) (by ring) (by ring) e3
    have E4 := conv2 y4 y1 y2 y3 _ _ _ p4 p1 p2 p3 (by ring) (by ring) (by ring) e4
    obtain ⟨r1, r2, r3, r4⟩ := core y1 y2 y3 y4 p1 p2 p3 p4 (by linear_combination E1)
      (by linear_combination E2) (by linear_combination E3) (by linear_combination E4)
    subst r1 r2 r3 r4
    norm_num
  · rintro ⟨r1, r2, r3, r4⟩
    have q1 := posSq y1 p1 r1
    have q2 := posSq y2 p2 r2
    have q3 := posSq y3 p3 r3
    have q4 := posSq y4 p4 r4
    subst q1 q2 q3 q4
    norm_num
