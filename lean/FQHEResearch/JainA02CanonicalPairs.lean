import FQHEResearch.JainA02CompactPairing

open MvPolynomial
namespace FQHEResearch.JainA02CanonicalPairs
open FQHEResearch.JainA02MaximalPairs
open FQHEResearch.JainA02RestrictionOrbit
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Two valid ordered pairings with the same number of pairs
have identical cardinalities of all target-size classes. -/
theorem size_class_card (ρ τ : I→I) (hρ : validPairing ρ) (hτ : validPairing τ)
    (h : pairCount ρ=pairCount τ) (u : ℕ) :
    Fintype.card {a : I//pairSize ρ a=u}=Fintype.card {a : I//pairSize τ a=u} := by
  classical
  have hρ' := pairing_count_total ρ hρ
  have hτ' := pairing_count_total τ hτ
  have hs : singleCount ρ=singleCount τ := by omega
  by_cases h0 : u=0
  · subst u
    have he (G : I→I) (hG : validPairing G) :
        (Finset.univ.filter (fun a=>pairSize G a=0)).card+pairCount G+singleCount G=Fintype.card I := by
      let A := Finset.univ.filter (fun a:I=>pairSize G a=0)
      let B := Finset.univ.filter (fun a:I=>pairSize G a=1)
      let C := Finset.univ.filter (fun a:I=>pairSize G a=2)
      have hab : Disjoint A B := by rw [Finset.disjoint_left]; intro a ha hb; simp [A] at ha; simp [B] at hb; omega
      have hc : Disjoint (A∪B) C := by
        rw [Finset.disjoint_left]
        intro a ha hc
        simp [A,B] at ha
        simp [C] at hc
        omega
      have hu : A∪B∪C=Finset.univ := by
        ext a
        have he:=hG a
        simp [A,B,C]
        omega
      have hcard := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hc,Finset.card_union_of_disjoint hab,Finset.card_univ] at hcard
      change A.card+C.card+B.card=Fintype.card I
      omega
    have h1:=he ρ hρ
    have h2:=he τ hτ
    simp only [Fintype.card_subtype]
    omega
  · by_cases h1 : u=1
    · subst u; simpa [Fintype.card_subtype,singleCount] using hs
    · by_cases h2 : u=2
      · subst u; simpa [Fintype.card_subtype,pairCount] using h
      · have hne : 2<u := by omega
        have he (G : I→I) (hG : validPairing G) : IsEmpty {a : I//pairSize G a=u} :=
          ⟨fun a=>by have hh:=hG a.val; have hp:=a.prop; omega⟩
        letI := he ρ hρ
        letI := he τ hτ
        simp

/-- Equal-pair-count physical assignments differ by a target
permutation followed by a source permutation. We only need
nonzero equivalence for the symmetric physical residual. -/
theorem equal_pair_count_nonzero (P : MvPolynomial I ℂ)
    (hP : ∀ σ : Equiv.Perm I,MvPolynomial.rename σ P=P)
    (ρ τ : I→I) (hρ : validPairing ρ) (hτ : validPairing τ)
    (hcount : pairCount ρ=pairCount τ) :
    MvPolynomial.rename ρ P≠0↔MvPolynomial.rename τ P≠0 := by
  classical
  let σ := fiberPermutation (pairSize ρ) (pairSize τ) (size_class_card ρ τ hρ hτ hcount)
  have hσ := fiberPermutation_commutes (pairSize ρ) (pairSize τ) (size_class_card ρ τ hρ hτ hcount)
  have hs (a : I) : pairSize (σ∘ρ) a=pairSize τ a := by
    have he : pairSize (σ∘ρ) a=pairSize ρ (σ.symm a) := by
      unfold pairSize pairFiber
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
      exact σ.apply_eq_iff_eq_symm_apply
    rw [he]
    have h' := congrFun hσ (σ.symm a)
    change pairSize τ (σ (σ.symm a))=pairSize ρ (σ.symm a) at h'
    rw [σ.apply_symm_apply] at h'
    exact h'.symm
  have hc (a : I) : Fintype.card {i : I//(σ∘ρ) i=a}=Fintype.card {i : I//τ i=a} := by
    simpa [Fintype.card_subtype,pairSize,pairFiber] using hs a
  have he := symmetric_restriction_eq P hP (σ∘ρ) τ hc
  rw [← he]
  exact (target_relabel_nonzero P ρ σ).symm

/-- Fixed representative of each pair count k, independent
of the physical polynomial. Existence is witnessed by the
actual maximal assignment for the layer in question. -/
noncomputable def canonicalPairing (k : ℕ) : I→I := by
  classical
  exact if h : ∃ ρ : I→I,validPairing ρ∧pairCount ρ=k then Classical.choose h else id

theorem canonical_pairing_valid (k : ℕ)
    (h : ∃ ρ : I→I,validPairing ρ∧pairCount ρ=k) :
    validPairing (canonicalPairing k : I→I)∧pairCount (canonicalPairing k : I→I)=k := by
  unfold canonicalPairing
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem canonical_maximal_pairing (P : MvPolynomial I ℂ)
    (hP : ∀ σ : Equiv.Perm I,MvPolynomial.rename σ P=P)
    (ρ : I→I) (hρ : validPairing ρ) (hn : MvPolynomial.rename ρ P≠0)
    (hmax : ∀ τ,validPairing τ→MvPolynomial.rename τ P≠0→pairCount τ≤pairCount ρ) :
    let τ : I→I := canonicalPairing (pairCount ρ)
    validPairing τ ∧ MvPolynomial.rename τ P≠0 ∧ pairCount τ=pairCount ρ ∧
    ∀ g,validPairing g→MvPolynomial.rename g P≠0→pairCount g≤pairCount τ := by
  obtain ⟨hv,hc⟩ := canonical_pairing_valid (pairCount ρ) ⟨ρ,hρ,rfl⟩
  have he := equal_pair_count_nonzero P hP ρ _ hρ hv hc.symm
  refine ⟨hv,he.mp hn,hc,?_⟩
  intro g hg hgn
  rw [hc]
  exact hmax g hg hgn

end FQHEResearch.JainA02CanonicalPairs
