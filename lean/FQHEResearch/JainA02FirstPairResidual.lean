import FQHEResearch.JainA02FirstPairPhysical

open MvPolynomial
namespace FQHEResearch.JainA02FirstPairResidual
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02FiveShiftFactors
open FQHEResearch.JainA02FiveResidualActual
open FQHEResearch.JainA02Eq15MixedFactor
open FQHEResearch.JainA02MaximalPairs
open FQHEResearch.JainA02CompactPairing
open FQHEResearch.JainA02CompactEq14
open FQHEResearch.JainA02CompactEq14Degree
open FQHEResearch.JainA02Eq14Symmetry
open FQHEResearch.JainA02CollapseDegree
open FQHEResearch.JainA02FirstPairPhysical
open FQHEResearch.JainA02ResidualDetector
open FQHEResearch.JainA02RestrictionOrbit

theorem compact_singleton_sym {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : I→I) (hρ : validPairing ρ) (k s : ℕ)
    (hk : pairCount ρ=k) (hs : singleCount ρ=s) (P₀ : MvPolynomial I ℂ)
    (hP : ∀ σ : Equiv.Perm I,MvPolynomial.rename σ P₀=P₀)
    (a b : Fin s) :
    MvPolynomial.rename (Equiv.swap (Sum.inr a) (Sum.inr b))
      (MvPolynomial.rename (compactMap ρ hρ k s hk hs) P₀)=
        MvPolynomial.rename (compactMap ρ hρ k s hk hs) P₀ := by
  classical
  let f := compactMap ρ hρ k s hk hs
  let e : Equiv.Perm (Fin k⊕Fin s) := Equiv.sumCongr (Equiv.refl (Fin k)) (Equiv.swap a b)
  have he : (e : Fin k⊕Fin s→Fin k⊕Fin s)=Equiv.swap (Sum.inr a) (Sum.inr b) := by
    funext j
    cases j with
    | inl j=>simp [e,Equiv.swap_apply_of_ne_of_ne]
    | inr j=>
      by_cases ha:j=a
      · subst j; simp [e]
      · by_cases hb:j=b
        · subst j; simp [e]
        · simp [e,Equiv.swap_apply_of_ne_of_ne,ha,hb]
  rw [← he,MvPolynomial.rename_rename]
  apply symmetric_restriction_eq P₀ hP
  intro j
  let E : {i // (e ∘ f) i=j}≃{i // f i=e.symm j} :=
    Equiv.subtypeEquivRight (fun i=>e.apply_eq_iff_eq_symm_apply)
  rw [Fintype.card_congr E]
  cases j with
  | inl j=>rfl
  | inr j=>
    change Fintype.card {i // f i=Sum.inr ((Equiv.swap a b).symm j)}=Fintype.card {i // f i=Sum.inr j}
    have hsize (t : Fin s) : Fintype.card {i // f i=Sum.inr t}=1 := by
      rw [Fintype.card_subtype,compact_fiber,← pairSize,compact_single_size]
    rw [hsize,hsize]

/-- Maximal physical first pairing forces zero upon collapse
of two compact singleton variables. This is descent through
an actual injective relabeling, not a fresh assumption. -/
theorem compact_max_singleton_zero {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : I→I) (hρ : validPairing ρ) (k s : ℕ)
    (hk : pairCount ρ=k) (hs : singleCount ρ=s) (P₀ : MvPolynomial I ℂ)
    (hmax : ∀ τ,validPairing τ→MvPolynomial.rename τ P₀≠0→pairCount τ≤pairCount ρ)
    (a b : Fin s) (hne : a≠b) :
    MvPolynomial.rename (collapseAny (Sum.inr a) (Sum.inr b))
      (MvPolynomial.rename (compactMap ρ hρ k s hk hs) P₀)=0 := by
  classical
  let E:=compactEmbedding ρ hρ k s hk hs
  let f:=compactMap ρ hρ k s hk hs
  have hn : E (Sum.inr a)≠E (Sum.inr b) := E.injective.ne (by simp [hne])
  have hz := maximal_singletons_zero P₀ ρ hρ hmax _ _ hn
    (compact_single_size ρ hρ k s hk hs a) (compact_single_size ρ hρ k s hk hs b)
  apply (MvPolynomial.rename_injective E E.injective)
  rw [map_zero,MvPolynomial.rename_rename,MvPolynomial.rename_rename]
  have he : E ∘ collapseAny (Sum.inr a) (Sum.inr b) ∘ f=
      mergeLabels (E (Sum.inr a)) (E (Sum.inr b)) ∘ ρ := by
    funext i
    have hf := congrFun (compact_factor ρ hρ k s hk hs) i
    change E (f i)=ρ i at hf
    by_cases h : f i=Sum.inr b
    · simp [collapseAny,mergeLabels,Function.comp_apply,h,← hf]
    · have hn : E (f i)≠E (Sum.inr b) := E.injective.ne h
      simp [collapseAny,mergeLabels,Function.comp_apply,h,← hf,hn]
  change (MvPolynomial.rename (E ∘ collapseAny (Sum.inr a) (Sum.inr b) ∘ f)) P₀=0
  rw [he,← MvPolynomial.rename_rename]
  exact hz

/-- The actual compact maximal first-pair restriction factors
as literal Eq14, and the residual meets every condition
required by the independently proved fixed linear detector.
In particular k≥1 and k≥h+1 are conclusions, not hypotheses. -/
theorem compact_max_residual_contract {N n k h : ℕ} (hn : 1≤n) (hnk : n=k+h)
    (ρ : Fin (N+1)→Fin (N+1)) (hρ : validPairing ρ)
    (hk : pairCount ρ=k) (hs : singleCount ρ=2*h)
    (P₀ : P N) (hP : FirstResidual n P₀)
    (hG : MvPolynomial.rename ρ P₀≠0)
    (hmax : ∀ τ,validPairing τ→MvPolynomial.rename τ P₀≠0→pairCount τ≤pairCount ρ) :
    let f := compactMap ρ hρ k (2*h) hk hs
    let F := MvPolynomial.rename f P₀
    ∃ T : RPoly k (2*h),T≠0 ∧ F=Eq14GroupedFactor k (2*h)*T ∧ ResidualContract T := by
  classical
  let f:=compactMap ρ hρ k (2*h) hk hs
  let F:=MvPolynomial.rename f P₀
  have hF : F≠0 := compact_restriction_nonzero ρ hρ k (2*h) hk hs P₀ hG
  obtain ⟨hcenter,hmixed⟩ := compact_pair_center_powers ρ hρ hk hs P₀ hP
  have hmax' := compact_max_singleton_zero ρ hρ k (2*h) hk hs P₀ hmax
  have hsym := compact_singleton_sym ρ hρ k (2*h) hk hs P₀ hP.sym
  obtain ⟨T,hT⟩ := compact_Eq14_product F hcenter hmixed hmax' hsym
  have hTne : T≠0 := by intro hz; apply hF; rw [hT,hz,mul_zero]
  have hfne : Eq14GroupedFactor k (2*h)≠0 := by intro hz; apply hF; rw [hT,hz,zero_mul]
  have hc (a : Fin k) : MvPolynomial.degreeOf (Sum.inl a) F≤6*n-6 := by
    apply center_fiber_bound f P₀ n hP.degree
    unfold f
    rw [compact_fiber,← pairSize,compact_center_size]
  have hz (t : Fin (2*h)) : MvPolynomial.degreeOf (Sum.inr t) F≤3*n-3 := by
    apply singleton_fiber_bound f P₀ n hP.degree
    unfold f
    rw [compact_fiber,← pairSize,compact_single_size]
  have hkpos : 1≤k := by
    by_contra hz'
    have hk0 : k=0 := by omega
    have hh : 0<h := by omega
    let t : Fin (2*h):=⟨0,by omega⟩
    have he:=hz t
    rw [hT,JainA02Eq15Degree.generic_degree_mul _ _ _ hfne hTne,Eq14_singleton_exact_degree] at he
    simp only [hk0,zero_mul,zero_add] at he
    omega
  obtain ⟨hTc,hTz⟩ := compact_residual_bounds (n:=n) (k:=k) (h:=h) hnk hkpos F T hF hT hc hz
  have hallowed : h+1≤k := by
    by_cases hh : h=0
    · omega
    · let t : Fin (2*h):=⟨0,by omega⟩
      exact (hTz t).1
  have hTSym := Eq14_residual_center_sym F T hF hT
    (compact_center_symmetric ρ hρ k (2*h) hk hs P₀ hP.sym)
  have hFive (a b : Fin k) (hne : a≠b) (t : Fin (2*h)) :
      MvPolynomial.rename (collapseCenterPair a b t) T=0 := by
    rcases lt_or_gt_of_ne (fun he=>hne (Fin.ext he)) with hab|hba
    · exact residual_five_zero a b t hab F T hT
        (compact_five_shift ρ hρ hk hs P₀ hP a b t hne)
    · have he : collapseCenterPair a b t=collapseCenterPair b a t := by
        funext i
        cases i <;> simp [collapseCenterPair,or_comm]
      rw [he]
      exact residual_five_zero b a t hba F T hT
        (compact_five_shift ρ hρ hk hs P₀ hP b a t hne.symm)
  exact ⟨T,hTne,hT,⟨hTSym,hTc,fun t=>(hTz t).2,hFive,hallowed⟩⟩

end FQHEResearch.JainA02FirstPairResidual
