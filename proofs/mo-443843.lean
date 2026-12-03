import OMAStatements.S_mo_443843
import Mathlib

open scoped OMA.S_mo_443843

namespace OMA.P_mo_443843

open LieAlgebra.SpecialLinear

noncomputable section

private abbrev S := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
private abbrev G := S × S

private def mat (a b c : ℂ) : S :=
  ⟨!![a, b; c, -a], by
    change Matrix.trace (!![a, b; c, -a] : Matrix (Fin 2) (Fin 2) ℂ) = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

private theorem mat_exists (x : S) : ∃ a b c : ℂ, x = mat a b c := by
  have h := x.property
  change Matrix.trace x.val = 0 at h
  rw [Matrix.trace, Fin.sum_univ_two] at h
  refine ⟨x.val 0 0, x.val 0 1, x.val 1 0, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]
  change x.val 0 0 + x.val 1 1 = 0 at h
  linear_combination h

private theorem mat_add (a b c d e f : ℂ) :
    mat a b c + mat d e f = mat (a + d) (b + e) (c + f) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat] <;> ring

private theorem mat_smul (r a b c : ℂ) :
    r • mat a b c = mat (r * a) (r * b) (r * c) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat] <;> ring

private theorem mat_zero : mat 0 0 0 = 0 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

private theorem mat_bracket (a b c d e f : ℂ) :
    ⁅mat a b c, mat d e f⁆ = mat (b * f - e * c)
      (2 * (a * e - d * b)) (2 * (c * d - a * f)) := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat] <;> ring

private def upper (b : ℂ) : S := mat 0 b 0

private theorem upper_zero : upper 0 = 0 := mat_zero

private theorem upper_one_ne : upper 1 ≠ 0 := by
  intro h
  have hh := congrArg (fun x : S => x.val 0 1) h
  simpa [upper, mat] using hh

private theorem component_zero (x : S) (h : ∀ y : S, ⁅x, ⁅x, y⁆⁆ = 0) : x = 0 := by
  obtain ⟨a, b, c, rfl⟩ := mat_exists x
  have hb := congrArg (fun x : S => x.val 0 1) (h (mat 0 0 1))
  have hc := congrArg (fun x : S => x.val 1 0) (h (upper 1))
  simp only [upper, mat_bracket] at hb hc
  simp [mat] at hb hc
  subst b c
  have ha := congrArg (fun x : S => x.val 0 1) (h (upper 1))
  simp only [upper, mat_bracket] at ha
  simp [mat] at ha
  simpa [ha] using mat_zero

private theorem semisimple : LieAlgebra.radical ℂ G = ⊥ := by
  have h : LieAlgebra.HasTrivialRadical ℂ G := by
    apply (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals ℂ G).mpr
    intro I hI
    apply le_antisymm ?_ bot_le
    intro x hx
    have double (y : G) : ⁅x, ⁅x, y⁆⁆ = 0 := by
      have hy := lie_mem_left ℂ G I x y hx
      have hh := hI.trivial (⟨x, hx⟩ : I) ⟨⁅x, y⁆, hy⟩
      exact congrArg Subtype.val hh
    have h1 := component_zero x.1 (fun y => congrArg Prod.fst (double (y, 0)))
    have h2 := component_zero x.2 (fun y => congrArg Prod.snd (double (0, y)))
    simpa only [LieSubmodule.mem_bot] using (Prod.ext h1 h2 : x = 0)
  exact h.radical_eq_bot

private def upperPair : LieSubalgebra ℂ G where
  carrier := {x | ∃ b d : ℂ, x = (upper b, upper d)}
  zero_mem' := ⟨0, 0, by rw [upper_zero]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨b, d, rfl⟩ ⟨e, f, rfl⟩
    exact ⟨b + e, d + f, Prod.ext
      (by simp [upper, mat_add]) (by simp [upper, mat_add])⟩
  smul_mem' := by
    rintro t _ ⟨b, d, rfl⟩
    exact ⟨t * b, t * d, Prod.ext
      (by simp [upper, mat_smul]) (by simp [upper, mat_smul])⟩
  lie_mem' := by
    rintro _ _ ⟨b, d, rfl⟩ ⟨e, f, rfl⟩
    exact ⟨0, 0, Prod.ext (by simp [upper, mat_bracket]) (by simp [upper, mat_bracket])⟩

private def e₁ : G := (upper 1, 0)
private def e₂ : G := (0, upper 1)
private def h₁ : G := (mat 1 0 0, 0)

private theorem e₁_mem : e₁ ∈ upperPair := ⟨1, 0, by simp [e₁, upper_zero]⟩
private theorem e₂_mem : e₂ ∈ upperPair := ⟨0, 1, by simp [e₂, upper_zero]⟩

private theorem e₁_ne : e₁ ≠ 0 := fun h => upper_one_ne (congrArg Prod.fst h)
private theorem e₂_ne : e₂ ≠ 0 := fun h => upper_one_ne (congrArg Prod.snd h)

private theorem he₁ : ⁅h₁, e₁⁆ = (2 : ℂ) • e₁ := by
  exact Prod.ext (by simp [h₁, e₁, upper, mat_bracket, mat_smul]) (by simp [h₁, e₁])
private theorem he₂ : ⁅h₁, e₂⁆ = 0 := by
  exact Prod.ext (by simp [h₁, e₂]) (by simp [h₁, e₂])

private theorem upper_ad_cube (b : ℂ) (x : S) :
    ⁅upper b, ⁅upper b, ⁅upper b, x⁆⁆⁆ = 0 := by
  obtain ⟨a, d, c, rfl⟩ := mat_exists x
  simp [upper, mat_bracket, mat_zero]

private theorem upper_unipotent : OMA.S_mo_443843.Unipotent upperPair := by
  rintro ⟨x, hx⟩
  obtain ⟨b, d, rfl⟩ := hx
  refine ⟨3, ?_⟩
  apply LinearMap.ext
  intro y
  change ⁅(upper b, upper d), ⁅(upper b, upper d), ⁅(upper b, upper d), y⁆⁆⁆ = 0
  exact Prod.ext (upper_ad_cube b y.1) (upper_ad_cube d y.2)

private theorem nil_eigenvalue (x v : G) (c : ℂ)
    (hn : IsNilpotent (LieModule.toEnd ℂ G G x))
    (hv : v ≠ 0) (he : ⁅x, v⁆ = c • v) : c = 0 := by
  let A := LieModule.toEnd ℂ G G x
  have hpower (k : ℕ) : (A ^ k) v = c ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul]
      change c ^ k • ⁅x, v⁆ = c ^ (k + 1) • v
      rw [he, smul_smul, pow_succ]
  obtain ⟨k, hk⟩ := hn
  have hz := hpower k
  rw [show A ^ k = 0 from hk, LinearMap.zero_apply] at hz
  exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hz.symm).resolve_right hv)

private theorem lower_test (a b c : ℂ) :
    ⁅⁅mat a b c, upper 1⁆, upper 1⁆ = (-2 * c) • upper 1 := by
  simp only [upper, mat_bracket, mat_smul]
  congr 1 <;> ring

private theorem diagonal_test (a b : ℂ) :
    ⁅mat a b 0, upper 1⁆ = (2 * a) • upper 1 := by
  simp only [upper, mat_bracket, mat_smul]
  congr 1 <;> ring

private theorem upper_maximal : Maximal OMA.S_mo_443843.Unipotent upperPair := by
  refine ⟨upper_unipotent, ?_⟩
  intro B hB hle x hx
  obtain ⟨a, b, c, hL⟩ := mat_exists x.1
  obtain ⟨d, e, f, hR⟩ := mat_exists x.2
  have hn (y : G) (hy : y ∈ B) : IsNilpotent (LieModule.toEnd ℂ G G y) := hB ⟨y, hy⟩
  have hn₁ := hn _ (B.lie_mem hx (hle e₁_mem))
  have hn₂ := hn _ (B.lie_mem hx (hle e₂_mem))
  have hc : -2 * c = 0 := nil_eigenvalue _ _ _ hn₁ e₁_ne (Prod.ext
    (by
      change ⁅⁅x.1, upper 1⁆, upper 1⁆ = _
      rw [hL]
      exact lower_test a b c)
    (by change ⁅⁅x.2, (0 : S)⁆, (0 : S)⁆ = (-2 * c) • (0 : S)
        simp only [lie_zero, smul_zero]))
  have hf : -2 * f = 0 := nil_eigenvalue _ _ _ hn₂ e₂_ne (Prod.ext
    (by change ⁅⁅x.1, (0 : S)⁆, (0 : S)⁆ = (-2 * f) • (0 : S)
        simp only [lie_zero, smul_zero])
    (by
      change ⁅⁅x.2, upper 1⁆, upper 1⁆ = _
      rw [hR]
      exact lower_test d e f))
  have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_left (by norm_num)
  have hf0 : f = 0 := (mul_eq_zero.mp hf).resolve_left (by norm_num)
  have ha : 2 * a = 0 := nil_eigenvalue _ _ _ (hn x hx) e₁_ne (Prod.ext
    (by
      change ⁅x.1, upper 1⁆ = _
      rw [hL, hc0]
      exact diagonal_test a b)
    (by change ⁅x.2, (0 : S)⁆ = (2 * a) • (0 : S)
        simp only [lie_zero, smul_zero]))
  have hd : 2 * d = 0 := nil_eigenvalue _ _ _ (hn x hx) e₂_ne (Prod.ext
    (by change ⁅x.1, (0 : S)⁆ = (2 * d) • (0 : S)
        simp only [lie_zero, smul_zero])
    (by
      change ⁅x.2, upper 1⁆ = _
      rw [hR, hf0]
      exact diagonal_test d e))
  have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_left (by norm_num)
  have hd0 : d = 0 := (mul_eq_zero.mp hd).resolve_left (by norm_num)
  exact ⟨b, e, Prod.ext (by simpa [ha0, hc0, upper] using hL)
    (by simpa [hd0, hf0, upper] using hR)⟩

private abbrev V := ℂ × ℂ

private def shift : Module.End ℂ V :=
  (LinearMap.id.prod (0 : ℂ →ₗ[ℂ] ℂ)).comp (LinearMap.snd ℂ ℂ ℂ)

private theorem shift_apply (v : V) : shift v = (v.2, 0) := rfl

private def coord : upperPair →ₗ[ℂ] ℂ where
  toFun x := x.val.1.val 0 1 + x.val.2.val 0 1
  map_add' x y := by simp; ring
  map_smul' r x := by simp [mul_add]

private def rep : upperPair →ₗ⁅ℂ⁆ Module.End ℂ V where
  toLinearMap := (LinearMap.toSpanSingleton ℂ (Module.End ℂ V) shift).comp coord
  map_lie' {x y} := by
    obtain ⟨b, d, hx⟩ := x.property
    obtain ⟨e, f, hy⟩ := y.property
    change coord ⁅x, y⁆ • shift = ⁅coord x • shift, coord y • shift⁆
    have hz : ⁅x, y⁆ = 0 := by
      apply Subtype.ext
      exact Prod.ext (by simp [hx, hy, upper, mat_bracket, mat_zero])
        (by simp [hx, hy, upper, mat_bracket, mat_zero])
    rw [hz, map_zero, zero_smul]
    change 0 = (coord x • shift) * (coord y • shift) -
      (coord y • shift) * (coord x • shift)
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_comm (coord x) (coord y), sub_self]

private theorem rep_nil (x : upperPair) : IsNilpotent (rep x) := by
  refine ⟨2, ?_⟩
  apply LinearMap.ext
  intro v
  change (coord x • shift) ((coord x • shift) v) = 0
  simp [LinearMap.smul_apply, shift_apply, Prod.smul_mk]

private theorem rep_e₁ : rep ⟨e₁, e₁_mem⟩ = shift := by
  change (coord ⟨e₁, e₁_mem⟩ : ℂ) • shift = shift
  simp [coord, e₁, upper, mat]
private theorem rep_e₂ : rep ⟨e₂, e₂_mem⟩ = shift := by
  change (coord ⟨e₂, e₂_mem⟩ : ℂ) • shift = shift
  simp [coord, e₂, upper, mat]

end

end OMA.P_mo_443843

open OMA.P_mo_443843 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443843.main) := by
  intro H
  obtain ⟨M, hA, hB, hD, σ, j, p, hsplit, hcomm⟩ :=
    H G semisimple upperPair upper_maximal V rep rep_nil
  let := hA
  let := hB
  have compress (x : upperPair) (v : V) :
      p ((σ ⁅h₁, x.val⁆) (j v)) =
        p ((σ h₁) (j (rep x v))) - rep x (p ((σ h₁) (j v))) := by
    rw [LieHom.map_lie]
    change p ((σ h₁) ((σ x.val) (j v)) - (σ x.val) ((σ h₁) (j v))) = _
    have hleft := LinearMap.congr_fun (hcomm x).1 v
    have hright := LinearMap.congr_fun (hcomm x).2 ((σ h₁) (j v))
    rw [map_sub]
    change (σ x.val) (j v) = j (rep x v) at hleft
    change p ((σ x.val) ((σ h₁) (j v))) = rep x (p ((σ h₁) (j v))) at hright
    rw [hleft, hright]
  let v : V := (0, 1)
  have ha := compress ⟨e₁, e₁_mem⟩ v
  have hb := compress ⟨e₂, e₂_mem⟩ v
  change p ((σ ⁅h₁, e₁⁆) (j v)) = _ at ha
  change p ((σ ⁅h₁, e₂⁆) (j v)) = _ at hb
  rw [he₁, rep_e₁] at ha
  rw [he₂, rep_e₂, map_zero, LinearMap.zero_apply, map_zero] at hb
  have hj := LinearMap.congr_fun (hcomm ⟨e₁, e₁_mem⟩).1 v
  change (σ e₁) (j v) = j (rep ⟨e₁, e₁_mem⟩ v) at hj
  rw [rep_e₁] at hj
  have hp := LinearMap.congr_fun hsplit (shift v)
  change p (j (shift v)) = shift v at hp
  rw [map_smul, LinearMap.smul_apply, hj, map_smul, hp, ← hb] at ha
  have bad := congrArg Prod.fst ha
  norm_num [v, shift_apply, Prod.smul_mk] at bad
