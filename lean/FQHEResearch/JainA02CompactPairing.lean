import FQHEResearch.JainA02MaximalPairs
import FQHEResearch.JainA02RestrictionOrbit
import Mathlib.Data.Fintype.EquivFin

open MvPolynomial
namespace FQHEResearch.JainA02CompactPairing
open FQHEResearch.JainA02MaximalPairs
open FQHEResearch.JainA02RestrictionOrbit
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev PairLabel (ρ : I→I) := {a : I//pairSize ρ a=2}
abbrev SingleLabel (ρ : I→I) := {a : I//pairSize ρ a=1}
abbrev ActiveLabel (ρ : I→I) := {a : I//0<pairSize ρ a}

theorem active_source (ρ : I→I) (i : I) : 0<pairSize ρ (ρ i) :=
  Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

/-- Actual active labels are disjointly decomposed into
pairs and singletons, then explicitly numbered. -/
def activeEquiv (ρ : I→I) (hρ : validPairing ρ) :
    ActiveLabel ρ≃PairLabel ρ⊕SingleLabel ρ where
  toFun a:=if h : pairSize ρ a.val=2 then Sum.inl ⟨a.val,h⟩
    else Sum.inr ⟨a.val,by have hp:=a.prop; have hl:=hρ a.val; omega⟩
  invFun a:=match a with
    | Sum.inl a=>⟨a.val,by rw [a.prop]; decide⟩
    | Sum.inr a=>⟨a.val,by rw [a.prop]; decide⟩
  left_inv a:=by by_cases h : pairSize ρ a.val=2 <;> simp [h]
  right_inv a:=by cases a with
    | inl a=>simp [a.prop]
    | inr a=>simp [a.prop]

theorem pairLabel_card (ρ : I→I) : Fintype.card (PairLabel ρ)=pairCount ρ := by
  simp [PairLabel,pairCount,Fintype.card_subtype]

theorem singleLabel_card (ρ : I→I) : Fintype.card (SingleLabel ρ)=singleCount ρ := by
  simp [SingleLabel,singleCount,Fintype.card_subtype]

noncomputable def compactEquiv (ρ : I→I) (hρ : validPairing ρ) (k s : ℕ)
    (hk : pairCount ρ=k) (hs : singleCount ρ=s) :
    ActiveLabel ρ≃Fin k⊕Fin s :=
  (activeEquiv ρ hρ).trans
    (Equiv.sumCongr (Fintype.equivFinOfCardEq ((pairLabel_card ρ).trans hk))
      (Fintype.equivFinOfCardEq ((singleLabel_card ρ).trans hs)))

noncomputable def compactMap (ρ : I→I) (hρ : validPairing ρ) (k s : ℕ)
    (hk : pairCount ρ=k) (hs : singleCount ρ=s) : I→Fin k⊕Fin s :=
  fun i=>compactEquiv ρ hρ k s hk hs ⟨ρ i,active_source ρ i⟩

noncomputable def compactEmbedding (ρ : I→I) (hρ : validPairing ρ) (k s : ℕ)
    (hk : pairCount ρ=k) (hs : singleCount ρ=s) : (Fin k⊕Fin s)↪I :=
  (compactEquiv ρ hρ k s hk hs).symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

theorem compact_factor (ρ : I→I) (hρ : validPairing ρ) (k s : ℕ)
    (hk : pairCount ρ=k) (hs : singleCount ρ=s) :
    compactEmbedding ρ hρ k s hk hs ∘ compactMap ρ hρ k s hk hs=ρ := by
  funext i
  simp [compactMap,compactEmbedding]

theorem compact_center_size (ρ : I→I) (hρ : validPairing ρ) (k s : ℕ)
    (hk : pairCount ρ=k) (hs : singleCount ρ=s) (a : Fin k) :
    pairSize ρ (compactEmbedding ρ hρ k s hk hs (Sum.inl a))=2 := by
  let b := ((Fintype.equivFinOfCardEq ((pairLabel_card ρ).trans hk)).symm a)
  change pairSize ρ b.val=2
  exact b.prop

theorem compact_single_size (ρ : I→I) (hρ : validPairing ρ) (k s : ℕ)
    (hk : pairCount ρ=k) (hs : singleCount ρ=s) (a : Fin s) :
    pairSize ρ (compactEmbedding ρ hρ k s hk hs (Sum.inr a))=1 := by
  let b := ((Fintype.equivFinOfCardEq ((singleLabel_card ρ).trans hs)).symm a)
  change pairSize ρ b.val=1
  exact b.prop

theorem compact_fiber (ρ : I→I) (hρ : validPairing ρ) (k s : ℕ)
    (hk : pairCount ρ=k) (hs : singleCount ρ=s) (a : Fin k⊕Fin s) :
    Finset.univ.filter (fun i=>compactMap ρ hρ k s hk hs i=a)=
      pairFiber ρ (compactEmbedding ρ hρ k s hk hs a) := by
  classical
  ext i
  simp only [pairFiber,Finset.mem_filter,Finset.mem_univ,true_and]
  have he := congrFun (compact_factor ρ hρ k s hk hs) i
  change compactEmbedding ρ hρ k s hk hs (compactMap ρ hρ k s hk hs i)=ρ i at he
  rw [← he]
  constructor
  · intro h; rw [h]
  · intro h
    exact (compactEmbedding ρ hρ k s hk hs).injective h

theorem compact_restriction_nonzero (ρ : I→I) (hρ : validPairing ρ) (k s : ℕ)
    (hk : pairCount ρ=k) (hs : singleCount ρ=s) (P : MvPolynomial I ℂ)
    (hP : MvPolynomial.rename ρ P≠0) :
    MvPolynomial.rename (compactMap ρ hρ k s hk hs) P≠0 := by
  intro hz
  apply hP
  rw [← compact_factor ρ hρ k s hk hs,← MvPolynomial.rename_rename,hz,map_zero]

/-- True compact restriction is symmetric separately in
paired centers and singletons, inherited from all-particle
symmetry and exact fiber cardinalities. -/
theorem compact_center_symmetric (ρ : I→I) (hρ : validPairing ρ) (k s : ℕ)
    (hk : pairCount ρ=k) (hs : singleCount ρ=s)
    (P : MvPolynomial I ℂ) (hP : ∀ σ : Equiv.Perm I,MvPolynomial.rename σ P=P)
    (σ : Equiv.Perm (Fin k)) :
    MvPolynomial.rename (Sum.map σ (id : Fin s→Fin s))
      (MvPolynomial.rename (compactMap ρ hρ k s hk hs) P)=
        MvPolynomial.rename (compactMap ρ hρ k s hk hs) P := by
  classical
  let f := compactMap ρ hρ k s hk hs
  rw [MvPolynomial.rename_rename]
  apply symmetric_restriction_eq P hP
  intro j
  -- match the finite fibers using the target center permutation
  let e := Equiv.sumCongr σ (Equiv.refl (Fin s))
  let E : {i // (Sum.map σ id ∘ f) i=j}≃{i // f i=e.symm j} :=
    Equiv.subtypeEquivRight (fun i=>by change e (f i)=j↔f i=e.symm j; exact e.apply_eq_iff_eq_symm_apply)
  rw [Fintype.card_congr E]
  cases j with
  | inl a =>
    change Fintype.card {i // f i=Sum.inl (σ.symm a)}=Fintype.card {i // f i=Sum.inl a}
    have hsize (b : Fin k) : Fintype.card {i // f i=Sum.inl b}=2 := by
      rw [Fintype.card_subtype,compact_fiber,← pairSize,compact_center_size]
    rw [hsize,hsize]
  | inr t => rfl

end FQHEResearch.JainA02CompactPairing
