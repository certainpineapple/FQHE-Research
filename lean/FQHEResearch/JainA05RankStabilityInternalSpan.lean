import FQHEResearch.JainA05RankStabilityInternal

/-! Paper I, §11. All low-weight rows are available in the closed
shell. Ordering the selected rows costs only a permutation sign. -/

open Polynomial
open MvPolynomial (homogeneousComponent)
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA02RelativeIdeal JainA02OperatorDeterminant

variable {n p q : ℕ}

private theorem ordinary_low (p : ℕ) (b : Bool × ℕ) (h : ordinaryWeight b < n) :
    ∃ i : Fin (2*n), clearedPair p (2*n-1) 0 i = ordinary b := by
  obtain ⟨b,j⟩ := b
  cases b
  · simp only [ordinaryWeight, Bool.false_eq_true, if_false] at h
    exact ⟨⟨j,by omega⟩,by simp [clearedPair, ordinary, h]⟩
  · simp only [ordinaryWeight, if_true] at h
    refine ⟨⟨n-1+j,by omega⟩,?_⟩
    have he : n-1+j+1-n = j := by omega
    simp only [clearedPair, ordinary, if_neg (show ¬n-1+j+1 < n by omega),
      if_neg (show n-1+j+1 ≠ 2*n by omega), he, if_true]
    cases j <;> simp [shiftedD, derivative_X_pow]

theorem localDet_labels_injective (p : ℕ) {I : Type*} (f : I → Row)
    (r : Fin (q+1) → I) (hne : localDet p (f ∘ r) ≠ 0) : Function.Injective r := by
  intro i j he
  by_contra hij
  apply hne
  exact duplicate_rows_zero _ _ _ i j hij (by simp [Function.comp_apply, he])

private theorem reorder (r : Fin (q+1) → Fin (2*n)) (hr : Function.Injective r) :
    ∃ T : Wedge n (q+1), ∃ σ : Equiv.Perm (Fin (q+1)), ∀ i, r i = pick T (σ i) := by
  let S := Finset.univ.image r
  have hs : S.card = q+1 := by simp [S, Finset.card_image_of_injective _ hr]
  let T : Wedge n (q+1) := ⟨S,hs⟩
  have he (i) : ∃ j, r i = pick T j := by
    have hm : r i ∈ Set.range (pick T) := by
      rw [pick, Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
    exact ⟨hm.choose,hm.choose_spec.symm⟩
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j hij
    exact hr ((hf i).trans ((congrArg (pick T) hij).trans (hf j).symm))
  exact ⟨T,Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), hf⟩

theorem internal_span (hp : 1 ≤ p) (t : ℕ) (hn : t+(q+1)-p*(q+1).choose 2 < n) :
    Submodule.span ℂ (Set.range (internal n q p t)) = Ugrade q p t := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨S,rfl⟩
    exact internal_mem n q p t S
  rw [Ugrade_ordinary hp]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b,rfl⟩
  change homogeneousComponent t (localDet p (ordinary ∘ b)) ∈
    Submodule.span ℂ (Set.range (internal n q p t))
  by_cases hz : homogeneousComponent t (localDet p (ordinary ∘ b)) = 0
  · rw [hz]
    exact Submodule.zero_mem _
  have hg := localDet_grade p t _ (ordinaryWeight ∘ b) (fun i => ordinary_grade (b i)) hz
  have hw (i) : ordinaryWeight (b i) < n := by
    have hi : ordinaryWeight (b i) ≤ ∑ j, (ordinaryWeight ∘ b) j :=
      Finset.single_le_sum (f := ordinaryWeight ∘ b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  choose r hr using fun i => ordinary_low p (b i) (hw i)
  have he : ordinary ∘ b = clearedPair p (2*n-1) 0 ∘ r := funext fun i => (hr i).symm
  rw [he] at hz ⊢
  have hi := localDet_labels_injective p _ _ (show localDet p (clearedPair p (2*n-1) 0 ∘ r) ≠ 0 by
    intro h
    rw [h,map_zero] at hz
    exact hz rfl)
  obtain ⟨T,σ,hσ⟩ := reorder r hi
  rw [show r = pick T ∘ σ from funext hσ, ← Function.comp_assoc, localDet_row_perm, map_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨T.val,by rw [internal, dif_pos T.property]; rfl⟩

end FQHEResearch.JainA05RankStability.Exterior
