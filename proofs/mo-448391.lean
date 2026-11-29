import OMAStatements.S_mo_448391
import Mathlib

open Set Polynomial

namespace OMA.P_mo_448391

private noncomputable abbrev complexOrder : LinearOrder ℂ :=
  LinearOrder.lift' (fun z : ℂ => toLex (z.re, z.im)) <| by
    intro z w h
    have h' : (z.re, z.im) = (w.re, w.im) := congrArg ofLex h
    exact Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

noncomputable local instance : LinearOrder ℂ := complexOrder

private theorem complex_le_iff (z w : ℂ) :
    z ≤ w ↔ z.re < w.re ∨ z.re = w.re ∧ z.im ≤ w.im :=
  Prod.Lex.toLex_le_toLex

private def sortedTuples (n : ℕ) : Set (Fin n → ℂ) := {z | Monotone z}

private theorem measurable_sortedTuples (n : ℕ) : MeasurableSet (sortedTuples n) := by
  change MeasurableSet {z : Fin n → ℂ | ∀ i j, i ≤ j → z i ≤ z j}
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => ?_
  have reCoord (i : Fin n) : Measurable fun z : Fin n → ℂ => (z i).re :=
    Complex.continuous_re.measurable.comp (measurable_pi_apply i)
  have imCoord (i : Fin n) : Measurable fun z : Fin n → ℂ => (z i).im :=
    Complex.continuous_im.measurable.comp (measurable_pi_apply i)
  simpa only [complex_le_iff, Set.ofPred_or, Set.ofPred_and] using
    (measurableSet_lt (reCoord i) (reCoord j)).union
      ((measurableSet_eq_fun (reCoord i) (reCoord j)).inter
        (measurableSet_le (imCoord i) (imCoord j)))

private noncomputable def rootPolynomial {n : ℕ} (z : Fin n → ℂ) : ℂ[X] :=
  ((List.ofFn z : Multiset ℂ).map (fun a => X - C a)).prod

private theorem rootPolynomial_eq_prod {n : ℕ} (z : Fin n → ℂ) :
    rootPolynomial z = ∏ i, (X - C (z i)) := by
  change ((List.ofFn z).map (fun a => X - C a)).prod = _
  rw [← List.ofFn_comp', List.prod_ofFn]

private noncomputable def tupleEvaluations {n : ℕ} (z : Fin n → ℂ) (k : ℕ) : ℂ :=
  (rootPolynomial z).eval (k : ℂ)

private theorem continuous_tupleEvaluations (n : ℕ) :
    Continuous (tupleEvaluations (n := n)) := by
  apply continuous_pi
  intro k
  simp only [tupleEvaluations, rootPolynomial_eq_prod, eval_prod, eval_sub, eval_X, eval_C]
  exact continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_apply i)

private theorem injOn_tupleEvaluations (n : ℕ) :
    InjOn tupleEvaluations (sortedTuples n) := by
  intro z hz w hw he
  have hp : rootPolynomial z = rootPolynomial w := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨k, rfl⟩
    exact congrFun he k
  have hr := congrArg roots hp
  simp only [rootPolynomial, roots_multiset_prod_X_sub_C] at hr
  exact List.ofFn_injective
    ((Multiset.coe_eq_coe.mp hr).eq_of_sortedLE hz.sortedLE_ofFn hw.sortedLE_ofFn)

private theorem sortedEnumeration (s : Multiset ℂ) {n : ℕ} (hcard : s.card = n) :
    ∃ z : Fin n → ℂ, z ∈ sortedTuples n ∧ (List.ofFn z : Multiset ℂ) = s := by
  let l := s.sort
  have hlen : l.length = n := by simpa [l] using hcard
  let z : Fin n → ℂ := fun i => l.get (i.cast hlen.symm)
  have hl : List.ofFn z = l := by
    dsimp only [z]
    cases hlen
    exact List.ofFn_get l
  refine ⟨z, ?_, ?_⟩
  · have hmono : Monotone l.get :=
      (Multiset.pairwise_sort s (fun a b => a ≤ b)).sortedLE.monotone_get
    intro i j hij
    exact hmono hij
  · rw [hl]
    exact Multiset.sort_eq _ _

private abbrev Entries (n : ℕ) := Fin n → Fin n → ℂ

private noncomputable def matrixEvaluations {n : ℕ} (A : Entries n) (k : ℕ) : ℂ :=
  (Matrix.of A).charpoly.eval (k : ℂ)

private theorem continuous_matrixEvaluations (n : ℕ) :
    Continuous (matrixEvaluations (n := n)) := by
  apply continuous_pi
  intro k
  simp only [matrixEvaluations, Matrix.eval_charpoly]
  have hOf : Continuous (Matrix.of : Entries n → Matrix (Fin n) (Fin n) ℂ) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  exact (continuous_const.sub hOf).matrix_det

theorem answer (n : ℕ) :
    ∃ eigenvalues : Entries n → (Fin n → ℂ),
      Measurable eigenvalues ∧ ∀ A,
        (List.ofFn (eigenvalues A) : Multiset ℂ) = (Matrix.of A).charpoly.roots := by
  classical
  have hcard (A : Entries n) : (Matrix.of A).charpoly.roots.card = n := by
    rw [← (IsAlgClosed.splits (Matrix.of A).charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
    exact Fintype.card_fin n
  choose values hsorted hroots using fun A => sortedEnumeration (Matrix.of A).charpoly.roots (hcard A)
  let valuesSorted (A : Entries n) : sortedTuples n :=
    ⟨values A, hsorted A⟩
  have hEmb : MeasurableEmbedding ((sortedTuples n).domRestrict tupleEvaluations) :=
    (continuous_tupleEvaluations n).continuousOn.measurableEmbedding
      (measurable_sortedTuples n) (injOn_tupleEvaluations n)
  have hcomp : (sortedTuples n).domRestrict tupleEvaluations ∘ valuesSorted =
      matrixEvaluations := by
    funext A k
    change (rootPolynomial (values A)).eval (k : ℂ) = (Matrix.of A).charpoly.eval (k : ℂ)
    rw [rootPolynomial, hroots A,
      ← (IsAlgClosed.splits (Matrix.of A).charpoly).eq_prod_roots_of_monic (Matrix.of A).charpoly_monic]
  have hm : Measurable valuesSorted := by
    apply hEmb.measurable_comp_iff.mp
    rw [hcomp]
    exact (continuous_matrixEvaluations n).measurable
  exact ⟨values, measurable_subtype_coe.comp hm, hroots⟩

end OMA.P_mo_448391

theorem OMA.solution : type_of% @OMA.S_mo_448391.main := by
  exact OMA.P_mo_448391.answer
