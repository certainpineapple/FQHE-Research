import FQHEResearch.JainA05LocalOrdersCenter

/-! A cluster can be put in the inner variables of a split. Ideal
membership of the inner coefficients then gives ideal membership
of the original polynomial. -/

open MvPolynomial
namespace FQHEResearch.JainA05LocalOrders
open JainA02RelativeIdeal JainA05RankStability.Exterior

variable {N q r c : ℕ}

theorem relative_rename (ρ : Fin (q+1) → Fin (N+1)) {S : Finset (Fin (q+1))}
    {T : Finset (Fin (N+1))} (hρ : ∀ i ∈ S, ρ i ∈ T) {o : Fin (q+1)} {f : P q}
    (hf : f ∈ relativeIdeal o S c) :
    rename ρ f ∈ relativeIdeal (ρ o) T c := by
  have H : relativeIdeal o S c ≤
      Ideal.comap (rename (R := ℂ) ρ) (relativeIdeal (ρ o) T c) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨w,rfl⟩
    let u (j : Fin c) : {i // i ∈ T} := ⟨ρ (w j), hρ _ (w j).prop⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have he : rename ρ (relativeGenerator o S w) = relativeGenerator (ρ o) T u := by
      simp [relativeGenerator,diff,u]
    rw [he]
    exact Ideal.subset_span ⟨u,rfl⟩
  exact H hf

theorem recover (e : Split N q r) (J : Ideal (P N)) (f : P N)
    (hf : ∀ d, rename (inIdx e) (coefficient e d f) ∈ J) : f ∈ J := by
  let E : P N ≃ₐ[ℂ] Nested q r :=
    (renameEquiv ℂ e).trans (sumAlgEquiv ℂ (Fin (q+1)) (Fin (r+1)))
  have hc (g : P r) : E.symm (C g) = rename (inIdx e) g := by
    apply E.symm_apply_eq.mpr
    change C g = separate e (rename (inIdx e) g)
    rw [separate,rename_rename,show e ∘ inIdx e = Sum.inr by funext i; simp [inIdx]]
    exact (DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ℂ _ _) g).symm
  have h : f = E.symm (∑ d ∈ (E f).support, monomial d (coeff d (E f))) := by
    rw [support_sum_monomial_coeff,AlgEquiv.symm_apply_apply]
  rw [h,map_sum]
  apply Submodule.sum_mem
  intro d _
  rw [monomial_eq,map_mul,hc,mul_comm]
  exact Ideal.mul_mem_left _ _ (hf d)

theorem exists_split (S : Finset (Fin (N+1))) (hs : S.card = r+1) (hlt : S.card < N+1) :
    ∃ (q : ℕ) (e : Split N q r), (∀ i, inIdx e i ∈ S) ∧ ∀ o ∈ S, ∃ i, inIdx e i = o := by
  classical
  let q := N - S.card
  let a : Fin (r+1) ≃ {i // i ∈ S} := Fintype.equivOfCardEq (by simp [hs])
  let b : Fin (q+1) ≃ {i // i ∉ S} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
    unfold q
    omega)
  let E := ((Equiv.sumCongr b a).trans (Equiv.sumComm _ _)).trans
    (Equiv.sumCompl fun i => i ∈ S)
  refine ⟨q,E.symm,fun i => (a i).prop,?_⟩
  intro o ho
  obtain ⟨i,hi⟩ := a.surjective ⟨o,ho⟩
  exact ⟨i,congrArg Subtype.val hi⟩

end FQHEResearch.JainA05LocalOrders
