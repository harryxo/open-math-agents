import OMAStatements.S_mo_503899
import Mathlib

open OMA.S_mo_503899

theorem OMA.solution : type_of% @OMA.S_mo_503899.main := by
  intro A _ _ _ θ L _ ι _ K w hContinuous hLeft hComm hw _
  let G : Set A := {x | ∃ z ∈ L, x = θ z * z}
  let S : AddSubmonoid A := AddSubmonoid.closure G
  have hterm (i : ι) {x : A} (hx : x ∈ S) : w i • K i x ∈ S := by
    change x ∈ AddSubmonoid.closure G at hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
        obtain ⟨z, hz, rfl⟩ := hx
        apply AddSubmonoid.subset_closure
        refine ⟨Real.sqrt (w i) • K i z, L.smul_mem (hLeft i z hz) _, ?_⟩
        rw [map_mul, map_smul, ← hComm i z hz, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, smul_smul, Real.mul_self_sqrt (hw i)]
    | zero =>
        simpa using S.zero_mem
    | add x y _ _ hx hy =>
        simpa only [map_add, smul_add] using S.add_mem hx hy
  have hmaps : Set.MapsTo (fun x => ∑ i, w i • K i x) (S : Set A) (S : Set A) :=
    fun _ hx => S.sum_mem fun i _ => hterm i hx
  have hcont : Continuous (fun x => ∑ i, w i • K i x) :=
    continuous_finsetSum _ fun i _ => (hContinuous i).const_smul (w i)
  exact hmaps.closure hcont
