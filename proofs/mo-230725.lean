import OMAStatements.S_mo_230725
import Mathlib

-- Credit: harryxo

namespace OMA.P_mo_230725

open OMA.S_mo_230725

private abbrev Code (B C : ℕ) :=
  Fin (B + 1) × Fin (C + 1) × Fin (C + 1) × Fin (C + 1) × Fin (C + 1)

private def Fits {B C : ℕ} (a : ℕ) : Code B C → Prop
  | (b, d, e, f, g) =>
      0 < d.val ∧ (a : ℤ) * (d.val : ℤ) ^ 2 =
        (d.val : ℤ) * (b.val : ℤ) ^ 2 - (e.val : ℤ) * (b.val : ℤ) + f.val - g.val

-- The quotients of four products recover the modulus from the first residue.
private theorem encode {a b B C : ℕ} (ha : 0 < a) (hab : a < b ^ 2)
    (hb : b ≤ B) (h₂ : b ^ 2 % a ≤ B) (h₃ : b ^ 3 % a ≤ B)
    (hsize : B * B ≤ a * C) : ∃ w : Code B C, Fits a w := by
  let r := b ^ 2 % a
  let s := b ^ 3 % a
  let d := b ^ 2 / a
  let e := (b * r) / a
  let f := r ^ 2 / a
  let g := (b * s) / a
  have bound {x y : ℕ} (hx : x ≤ B) (hy : y ≤ B) : x * y / a ≤ C := by
    calc
      x * y / a ≤ (a * C) / a :=
        Nat.div_le_div_right ((Nat.mul_le_mul hx hy).trans hsize)
      _ = C := by rw [Nat.mul_comm a C, Nat.mul_div_cancel _ ha]
  have hd : d ≤ C := by simpa only [d, pow_two] using bound hb hb
  have he : e ≤ C := bound hb h₂
  have hf : f ≤ C := by simpa only [f, pow_two] using bound (x := r) (y := r) h₂ h₂
  have hg : g ≤ C := bound hb h₃
  have hleft : r ^ 2 ≡ b ^ 4 [MOD a] := by
    change r ^ 2 ≡ b ^ (2 * 2) [MOD a]
    rw [pow_mul]
    exact (Nat.mod_modEq (b ^ 2) a).pow 2
  have hright : b * s ≡ b ^ 4 [MOD a] := by
    change b * s ≡ b ^ (3 + 1) [MOD a]
    rw [pow_succ']
    exact (Nat.mod_modEq (b ^ 3) a).mul_left b
  have hmod : r ^ 2 % a = (b * s) % a := hleft.trans hright.symm
  have hbr : (b * r) % a = s := by
    change b * r ≡ b ^ (2 + 1) [MOD a]
    rw [pow_succ']
    exact (Nat.mod_modEq (b ^ 2) a).mul_left b
  have hdecomp : (a : ℤ) * (d : ℤ) + r = (b : ℤ) ^ 2 := by
    exact_mod_cast Nat.div_add_mod (b ^ 2) a
  have hecomp : (a : ℤ) * (e : ℤ) + s = (b : ℤ) * r := by
    have h := Nat.div_add_mod (b * r) a
    rw [hbr] at h
    exact_mod_cast h
  have hfcomp : (a : ℤ) * (f : ℤ) + ((r ^ 2 % a : ℕ) : ℤ) = (r : ℤ) ^ 2 := by
    exact_mod_cast Nat.div_add_mod (r ^ 2) a
  have hgcomp : (a : ℤ) * (g : ℤ) + (((b * s) % a : ℕ) : ℤ) = (b : ℤ) * s := by
    exact_mod_cast Nat.div_add_mod (b * s) a
  rw [hmod] at hfcomp
  have hz : (a : ℤ) * ((d : ℤ) * r - (e : ℤ) * b + f - g) = 0 := by
    linear_combination (r : ℤ) * hdecomp - (b : ℤ) * hecomp + hfcomp - hgcomp
  have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hlin := (mul_eq_zero.mp hz).resolve_left haZ
  refine ⟨(⟨b, by omega⟩, ⟨d, by omega⟩, ⟨e, by omega⟩, ⟨f, by omega⟩, ⟨g, by omega⟩),
    Nat.div_pos hab.le ha, ?_⟩
  change (a : ℤ) * (d : ℤ) ^ 2 =
    (d : ℤ) * (b : ℤ) ^ 2 - (e : ℤ) * b + f - g
  linear_combination (d : ℤ) * hdecomp - hlin

private theorem window_le {u a : ℕ} (hu : 100 ≤ u) (ha : 0 < a) (hau : a ≤ 2 * u ^ 40)
    {x : ℕ} (hx : InWindow a x) : x % a ≤ 2 * u ^ 22 := by
  have huR : (100 : ℝ) ≤ u := by exact_mod_cast hu
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hauR : (a : ℝ) ≤ 2 * (u : ℝ) ^ 40 := by exact_mod_cast hau
  have hu_pos : 0 < (u : ℝ) := by linarith
  have hlog : Real.log (a : ℝ) ≤ (u : ℝ) ^ 2 := by
    calc
      _ ≤ Real.log (2 * (u : ℝ) ^ 40) := Real.log_le_log haR hauR
      _ = Real.log 2 + 40 * Real.log (u : ℝ) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hu_pos.ne'), Real.log_pow]
        norm_num
      _ ≤ _ := by
        have h₂ := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
        have hu' := Real.log_le_sub_one_of_pos hu_pos
        nlinarith [mul_nonneg hu_pos.le (sub_nonneg.mpr huR)]
  have hroot : Real.sqrt (a : ℝ) ≤ 2 * (u : ℝ) ^ 20 := by
    have heq : (2 * (u : ℝ) ^ 20) ^ 2 = 4 * (u : ℝ) ^ 40 := by ring
    have hbound : (a : ℝ) ≤ (2 * (u : ℝ) ^ 20) ^ 2 := by
      rw [heq]
      linarith [pow_nonneg hu_pos.le 40]
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 2 * (u : ℝ) ^ 20)] using
      Real.sqrt_le_sqrt hbound
  have hlog₀ : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have hB : Real.sqrt (a : ℝ) * Real.log (a : ℝ) ≤ 2 * (u : ℝ) ^ 22 := by
    calc
      _ ≤ (2 * (u : ℝ) ^ 20) * (u : ℝ) ^ 2 :=
        mul_le_mul hroot hlog hlog₀ (by positivity)
      _ = _ := by ring
  exact_mod_cast (hx.2.le.trans hB)

private theorem code_count {u : ℕ} (hu : 100 ≤ u) :
    Fintype.card (Code (2 * u ^ 22) (4 * u ^ 4)) < u ^ 40 + 1 := by
  simp only [Code, Fintype.card_prod, Fintype.card_fin]
  have hb : 2 * u ^ 22 + 1 ≤ 3 * u ^ 22 := by
    have : 1 ≤ u ^ 22 := Nat.succ_le_of_lt (pow_pos (by omega) _)
    omega
  have hc : 4 * u ^ 4 + 1 ≤ 5 * u ^ 4 := by
    have : 1 ≤ u ^ 4 := Nat.succ_le_of_lt (pow_pos (by omega) _)
    omega
  calc
    _ ≤ (3 * u ^ 22) * ((5 * u ^ 4) * ((5 * u ^ 4) * ((5 * u ^ 4) * (5 * u ^ 4)))) := by
      gcongr
    _ = u ^ 38 * 1875 := by ring
    _ < u ^ 38 * u ^ 2 := by
      apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
      calc
        1875 < 100 ^ 2 := by decide
        _ ≤ u ^ 2 := Nat.pow_le_pow_left hu 2
    _ = u ^ 40 := by rw [← pow_add]
    _ < _ := Nat.lt_succ_self _

private theorem obstruction (a₀ : ℕ) :
    ¬ ∀ a > a₀, ∃ b c : ℕ, 0 < b ∧ b < c ∧ c < a ∧
        ∀ i ∈ Finset.Icc 1 3, InWindow a (b ^ i) ∧ InWindow a (c ^ i) := by
  classical
  intro h
  let u := a₀ + 100
  let A := u ^ 40
  let B := 2 * u ^ 22
  let C := 4 * u ^ 4
  have hu : 100 ≤ u := by dsimp [u]; omega
  have ha₀ : a₀ < A := by
    have huA : u ≤ A := by
      calc
        u = u ^ 1 := (pow_one u).symm
        _ ≤ A := Nat.pow_le_pow_right (by omega) (by decide)
    dsimp [u] at huA
    omega
  have hw (i : Fin (A + 1)) : ∃ w : Code B C, Fits (A + i.val) w := by
    let a := A + i.val
    have ha_lt : a₀ < a := by dsimp [a]; omega
    have ha : 0 < a := by omega
    have hau : a ≤ 2 * u ^ 40 := by
      have hi := i.isLt
      change A + i.val ≤ 2 * A
      omega
    obtain ⟨b, c, -, hbc, hca, hwin⟩ := h a ha_lt
    have hba : b < a := hbc.trans hca
    have h1 : InWindow a b := by simpa only [pow_one] using (hwin 1 (by decide)).1
    have h2 := (hwin 2 (by decide)).1
    have h3 := (hwin 3 (by decide)).1
    have hb : b ≤ B := by
      simpa only [Nat.mod_eq_of_lt hba] using window_le hu ha hau h1
    have hab : a < b ^ 2 := by
      have hroot := h1.1
      rw [Nat.mod_eq_of_lt hba] at hroot
      have hh := pow_lt_pow_left₀ hroot (Real.sqrt_nonneg (a : ℝ)) (by decide : 2 ≠ 0)
      rw [Real.sq_sqrt (Nat.cast_nonneg a)] at hh
      exact_mod_cast hh
    have hsize : B * B ≤ a * C := by
      calc
        B * B = A * C := by dsimp [A, B, C]; ring
        _ ≤ a * C := Nat.mul_le_mul_right C (Nat.le_add_right _ _)
    exact encode ha hab hb (window_le hu ha hau h2) (window_le hu ha hau h3) hsize
  let enc : Fin (A + 1) → Code B C := fun i => (hw i).choose
  have hinj : Function.Injective enc := by
    intro i j hij
    have hi : Fits (A + i.val) (enc i) := (hw i).choose_spec
    have hj : Fits (A + j.val) (enc j) := (hw j).choose_spec
    rw [hij] at hi
    have hdval : 0 < (enc j).2.1.val := hi.1
    have hd : ((enc j).2.1.val : ℤ) ≠ 0 := by exact_mod_cast hdval.ne'
    have heq := mul_right_cancel₀ (pow_ne_zero 2 hd) (hi.2.trans hj.2.symm)
    have heqNat : A + i.val = A + j.val := by exact_mod_cast heq
    apply Fin.ext
    exact Nat.add_left_cancel heqNat
  have hle := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_fin] at hle
  exact (not_lt_of_ge hle) (code_count hu)

end OMA.P_mo_230725

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230725.main) := by
  intro h
  obtain ⟨a₀, ha₀⟩ := h 3
  exact OMA.P_mo_230725.obstruction a₀ ha₀
