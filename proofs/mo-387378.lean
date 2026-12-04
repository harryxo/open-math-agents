import OMAStatements.S_mo_387378
import Mathlib

open OMA.S_mo_387378

namespace OMA.P_mo_387378

theorem sub_projection_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (U : Submodule ℂ E) (x : E) :
    x - (Uᗮ.orthogonalProjectionOnto x : E) ∈ U := by
  simpa only [Submodule.starProjection_apply, Submodule.orthogonal_orthogonal] using
    Submodule.sub_starProjection_mem_orthogonal (K := Uᗮ) x

theorem laplacian_zero_iff {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    (d : E →ₗ[ℂ] F) (p : G →ₗ[ℂ] E) (x : E) :
    ((d.adjoint ∘ₗ d) + (p ∘ₗ p.adjoint)) x = 0 ↔ d x = 0 ∧ p.adjoint x = 0 := by
  constructor
  · intro hx
    have h := congrArg (fun y : E => inner ℂ x y) hx
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_right, inner_zero_right,
      d.adjoint_inner_right, ← p.adjoint_inner_left] at h
    have hd := norm_sq_eq_re_inner (𝕜 := ℂ) (d x)
    have hp := norm_sq_eq_re_inner (𝕜 := ℂ) (p.adjoint x)
    change ‖d x‖ ^ 2 = (inner ℂ (d x) (d x)).re at hd
    change ‖p.adjoint x‖ ^ 2 = (inner ℂ (p.adjoint x) (p.adjoint x)).re at hp
    have hnorm := congrArg Complex.re h
    rw [Complex.add_re, Complex.zero_re, ← hd, ← hp] at hnorm
    exact ⟨norm_eq_zero.mp (by nlinarith [sq_nonneg ‖p.adjoint x‖]),
      norm_eq_zero.mp (by nlinarith [sq_nonneg ‖d x‖])⟩
  · rintro ⟨hd, hp⟩
    simp [hd, hp]

theorem unique_harmonic {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    (d : E →ₗ[ℂ] F) (p : G →ₗ[ℂ] E) (hcomp : d ∘ₗ p = 0)
    (x : E) (hx : d x = 0) :
    ∃! y : E, ((d.adjoint ∘ₗ d) + (p ∘ₗ p.adjoint)) y = 0 ∧ x - y ∈ p.range := by
  let y := p.rangeᗮ.orthogonalProjectionOnto x
  have hxy : x - (y : E) ∈ p.range := sub_projection_mem p.range x
  have hdy : d (y : E) = 0 := by
    have hzero : d (x - (y : E)) = 0 := by
      obtain ⟨u, hu⟩ := hxy
      rw [← hu]
      exact LinearMap.congr_fun hcomp u
    simpa only [map_sub, hx, zero_sub, neg_eq_zero] using hzero
  have hpy : p.adjoint (y : E) = 0 := by
    rw [← LinearMap.mem_ker, ← p.orthogonal_range]
    exact y.property
  refine ⟨(y : E), ⟨(laplacian_zero_iff d p _).2 ⟨hdy, hpy⟩, hxy⟩, ?_⟩
  rintro z ⟨hz, hxz⟩
  have hzo : z ∈ p.rangeᗮ := by
    rw [p.orthogonal_range, LinearMap.mem_ker]
    exact ((laplacian_zero_iff d p z).1 hz).2
  have hdiff : z - (y : E) ∈ p.range := by
    convert p.range.sub_mem hxy hxz using 1
    abel
  have horth : z - (y : E) ∈ p.rangeᗮ := p.rangeᗮ.sub_mem hzo y.property
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp
    (Submodule.inner_right_of_mem_orthogonal hdiff horth))

end OMA.P_mo_387378

open OMA.P_mo_387378

theorem OMA.solution : type_of% @OMA.S_mo_387378.main := by
  intro V _ _ _ Q W hQ hW
  let φ (i : ℕ) : (V i ⧸ W i) ≃ₗ[ℂ] (W i)ᗮ :=
    (W i).quotientEquivOfIsCompl _ (W i).isCompl_orthogonal
  have hφ (i : ℕ) (x : V i) :
      φ i ((W i).mkQ x) = (W i)ᗮ.orthogonalProjectionOnto x := by
    let y := (W i)ᗮ.orthogonalProjectionOnto x
    have hq : (W i).mkQ x = (W i).mkQ (y : V i) :=
      (Submodule.Quotient.eq (W i)).2 (sub_projection_mem (W i) x)
    rw [hq]
    exact Submodule.quotientEquivOfIsCompl_apply_mk_right (W i).isCompl_orthogonal y
  have hfactor (i : ℕ) (x : V i) : (W (i + 1))ᗮ.orthogonalProjectionOnto (Q i x) =
      compressedDiff Q W i ((W i)ᗮ.orthogonalProjectionOnto x) := by
    change _ = (W (i + 1))ᗮ.orthogonalProjectionOnto
      (Q i ((W i)ᗮ.orthogonalProjectionOnto x : V i))
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub]
    exact Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
      (K := W (i + 1)) (hW i (sub_projection_mem (W i) x))
  have hnext (i : ℕ) : compressedDiff Q W (i + 1) ∘ₗ compressedDiff Q W i = 0 := by
    apply LinearMap.ext
    intro y
    change compressedDiff Q W (i + 1)
      ((W (i + 1))ᗮ.orthogonalProjectionOnto (Q i (y : V i))) = 0
    rw [← hfactor]
    have hz := LinearMap.congr_fun (hQ i) (y : V i)
    change Q (i + 1) (Q i (y : V i)) = 0 at hz
    rw [hz, map_zero]
  have hcomp (i : ℕ) : compressedDiff Q W i ∘ₗ incomingDiff Q W i = 0 := by
    cases i with
    | zero => simp [incomingDiff]
    | succ i => simpa only [incomingDiff] using hnext i
  refine ⟨φ, hφ, ?_, ?_, hcomp, ?_⟩
  · intro i x
    obtain ⟨v, rfl⟩ := (W i).mkQ_surjective x
    change φ (i + 1) ((W (i + 1)).mkQ (Q i v)) =
      compressedDiff Q W i (φ i ((W i).mkQ v))
    rw [hφ, hφ]
    exact hfactor i v
  · intro i y
    have hz : (Q i).adjoint (y : V (i + 1)) ∈ (W i)ᗮ := by
      apply ((W i).mem_orthogonal _).2
      intro x hx
      rw [(Q i).adjoint_inner_right]
      exact Submodule.inner_right_of_mem_orthogonal
        (K := W (i + 1)) (hW i hx) y.property
    let z : (W i)ᗮ := ⟨(Q i).adjoint (y : V (i + 1)), hz⟩
    have he : (compressedDiff Q W i).adjoint y = z := by
      apply ext_inner_right ℂ
      intro x
      rw [(compressedDiff Q W i).adjoint_inner_left]
      change inner ℂ y ((W (i + 1))ᗮ.orthogonalProjectionOnto (Q i (x : V i))) =
        inner ℂ ((Q i).adjoint (y : V (i + 1))) (x : V i)
      rw [(Q i).adjoint_inner_left]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left y _
    exact congrArg Subtype.val he
  · intro i x hx
    exact unique_harmonic (compressedDiff Q W i) (incomingDiff Q W i) (hcomp i) x hx
