import OMAStatements.S_mo_327662
import Mathlib

open Filter MeasureTheory OMA.S_mo_327662
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_327662.main := by
  intro Ω _ μ _ p _ _ a b X P _ h
  let leftTags (n : ℕ) : (P n).Tags := fun i =>
    ⟨(P n).endpoint i.castSucc,
      ⟨le_rfl, (P n).increasing.monotone (Fin.castSucc_le_succ i)⟩⟩
  obtain ⟨I, hI⟩ := h leftTags
  refine ⟨I, fun tags => ?_⟩
  obtain ⟨J, hJ⟩ := h tags
  let mixed (n : ℕ) : (P n).Tags := if n % 2 = 0 then leftTags n else tags n
  obtain ⟨M, hM⟩ := h mixed
  have heven : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by
      change n ≤ 2 * n
      omega) tendsto_id
  have hodd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by
      change n ≤ 2 * n + 1
      omega) tendsto_id
  have he (n : ℕ) : (2 * n) % 2 = 0 := by omega
  have ho (n : ℕ) : ¬ (2 * n + 1) % 2 = 0 := by omega
  have hMleft : Tendsto (fun n : ℕ => riemannSum X (P (2 * n)) (leftTags (2 * n)))
      atTop (𝓝 M) := by
    simpa only [Function.comp_def, mixed, he, if_true] using hM.comp heven
  have hMright : Tendsto (fun n : ℕ => riemannSum X (P (2 * n + 1)) (tags (2 * n + 1)))
      atTop (𝓝 M) := by
    simpa only [Function.comp_def, mixed, ho, if_false] using hM.comp hodd
  have hMI : M = I := tendsto_nhds_unique hMleft (hI.comp heven)
  have hMJ : M = J := tendsto_nhds_unique hMright (hJ.comp hodd)
  simpa only [hMJ.symm.trans hMI] using hJ
