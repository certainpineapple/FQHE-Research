import FQHEResearch.JainA02CompactPairing
import FQHEResearch.JainA02Eq15Product
import FQHEResearch.JainA02FiveShiftFactors

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02CompactEq14
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainA02Eq14Factors
open FQHEResearch.JainA02FiveShiftFactors
open FQHEResearch.JainA02RelativeSpecialization
open FQHEResearch.JainDifferencePrime
open FQHEResearch.JainDifferenceParity
open FQHEResearch.JainA02MaximalPairs
open FQHEResearch.JainA02CompactPairing

/-- Coincidence rename on arbitrary finite labels, exactly
the same map as the accepted Fin-index provider. -/
def collapseAny {I : Type*} [DecidableEq I] (a b : I) : I→I := fun i=>if i=b then a else i

theorem generic_singleton_square {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I) (hne : a≠b) (P : MvPolynomial I ℂ)
    (hzero : MvPolynomial.rename (collapseAny a b) P=0)
    (hsym : MvPolynomial.rename (Equiv.swap a b) P=P) :
    (MvPolynomial.X b-MvPolynomial.X a : MvPolynomial I ℂ)^2∣P := by
  classical
  have hc : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨a⟩
  let m:=Fintype.card I-1
  let e : I≃Fin (m+1) := (Fintype.equivFin I).trans (Fin.castOrderIso (by dsimp [m]; omega)).toEquiv
  let E := (MvPolynomial.renameEquiv ℂ e).toRingEquiv
  have hcoll : collapse (e a) (e b) ∘ e=e∘collapseAny a b := by
    funext i
    by_cases h : i=b
    · subst i; simp [collapse,collapseAny]
    · have hn : e i≠e b:=e.injective.ne h
      simp [collapse,collapseAny,h,hn]
  have hswap : (Equiv.swap (e a) (e b) : Fin (m+1)→Fin (m+1))∘e=e∘Equiv.swap a b := by
    funext i
    by_cases ha:i=a
    · subst i; simp
    · by_cases hb:i=b
      · subst i; simp
      · simp [Equiv.swap_apply_of_ne_of_ne ha hb,Equiv.swap_apply_of_ne_of_ne (e.injective.ne ha) (e.injective.ne hb)]
  have h0 : MvPolynomial.rename (collapse (e a) (e b)) (E P)=0 := by
    change MvPolynomial.rename (collapse (e a) (e b)) (MvPolynomial.rename e P)=0
    rw [MvPolynomial.rename_rename,hcoll,← MvPolynomial.rename_rename,hzero,map_zero]
  have hs : MvPolynomial.rename (Equiv.swap (e a) (e b)) (E P)=E P := by
    change MvPolynomial.rename (Equiv.swap (e a) (e b)) (MvPolynomial.rename e P)=MvPolynomial.rename e P
    rw [MvPolynomial.rename_rename,hswap,← MvPolynomial.rename_rename,hsym]
  obtain ⟨Q,hQ⟩ := singleton_square (e a) (e b) (e.injective.ne hne) (E P) h0 hs
  refine ⟨E.symm Q,E.injective ?_⟩
  rw [map_mul,map_pow,E.apply_symm_apply]
  change E P=(MvPolynomial.rename e (MvPolynomial.X b-MvPolynomial.X a))^2*Q
  rw [map_sub,MvPolynomial.rename_X,MvPolynomial.rename_X]
  exact hQ

abbrev Edge14 (k s : ℕ) := GroupEdge k s⊕CenterEdge s

def endpoints14 {k s : ℕ} : Edge14 k s→(Fin k⊕Fin s)×(Fin k⊕Fin s)
  | Sum.inl e=>endpoints e
  | Sum.inr e=>(Sum.inr e.val.1,Sum.inr e.val.2)

def power14 {k s : ℕ} : Edge14 k s→ℕ
  | Sum.inl (Sum.inl _)=>6
  | _=>2

noncomputable def difference14 {k s : ℕ} (e : Edge14 k s) : RPoly k s :=
  MvPolynomial.X (endpoints14 e).2-MvPolynomial.X (endpoints14 e).1

theorem endpoints14_ne {k s : ℕ} (e : Edge14 k s) : (endpoints14 e).1≠(endpoints14 e).2 := by
  cases e with
  | inl e=>exact endpoint_ne e
  | inr e=>intro h; have hl:=e.prop; rw [Sum.inr.inj h] at hl; omega

theorem endpoints14_injective {k s : ℕ} : Function.Injective (@endpoints14 k s) := by
  intro e f h
  rcases e with e|e <;> rcases f with f|f
  · exact congrArg Sum.inl (endpoint_order_injective h)
  · cases e <;> simp [endpoints14,endpoints] at h
  · cases f <;> simp [endpoints14,endpoints] at h
  · congr 1
    apply Subtype.ext
    apply Prod.ext
    · exact Sum.inr.inj (congrArg Prod.fst h)
    · exact Sum.inr.inj (congrArg Prod.snd h)

theorem endpoints14_reverse_ne {k s : ℕ} (e f : Edge14 k s) :
    ¬((endpoints14 e).1=(endpoints14 f).2∧(endpoints14 e).2=(endpoints14 f).1) := by
  rcases e with e|e <;> rcases f with f|f
  · exact endpoint_ne_reverse e f
  · cases e <;> simp [endpoints14,endpoints]
  · cases f <;> simp [endpoints14,endpoints]
  · rintro ⟨h1,h2⟩
    have he:=e.prop
    have hf:=f.prop
    rw [Sum.inr.inj h1,Sum.inr.inj h2] at he
    omega

/-- True complete Eq14 product on the grouped coordinate labels,
with each singleton square actually derived from maximal
pairing and singleton permutation symmetry. -/
theorem compact_Eq14_product {k s : ℕ} (P : RPoly k s)
    (hcenter : ∀ e : CenterEdge k,
      (MvPolynomial.X (Sum.inl e.val.2)-MvPolynomial.X (Sum.inl e.val.1) : RPoly k s)^6∣P)
    (hmix : ∀ a : Fin k,∀ t : Fin s,
      (MvPolynomial.X (Sum.inl a)-MvPolynomial.X (Sum.inr t) : RPoly k s)^2∣P)
    (hmax : ∀ a b : Fin s,a≠b→MvPolynomial.rename (collapseAny (Sum.inr a) (Sum.inr b)) P=0)
    (hsym : ∀ a b : Fin s,MvPolynomial.rename (Equiv.swap (Sum.inr a) (Sum.inr b)) P=P) :
    Eq14GroupedFactor k s∣P := by
  classical
  letI : NoZeroDivisors (RPoly k s) := rpoly_noZeroDivisors k s
  letI : IsDomain (RPoly k s) := (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  have he : (∏ e : Edge14 k s,difference14 e^(power14 e))=Eq14GroupedFactor k s := by
    unfold Eq14GroupedFactor
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type]
    simp [difference14,power14,endpoints14,endpoints,Fintype.prod_prod_type]
  rw [← he]
  apply variable_prime_powers Finset.univ _ _
  · intro e _
    exact generic_diff_prime _ _ (endpoints14_ne e)
  · intro e _ f _ hne
    apply generic_distinct_not_dvd _ _ _ _ (endpoints14_ne e) (endpoints14_ne f)
    · rintro ⟨h1,h2⟩; exact hne (endpoints14_injective (Prod.ext h1 h2))
    · exact endpoints14_reverse_ne e f
  · intro e _
    rcases e with e|e
    · rcases e with e|e
      · exact hcenter e
      · exact hmix e.1 e.2
    · have hn : e.val.1≠e.val.2 := fun h=>by have hl:=e.prop; rw [h] at hl; omega
      exact generic_singleton_square _ _ (fun he=>hn (Sum.inr.inj he)) P
        (hmax e.val.1 e.val.2 hn) (hsym e.val.1 e.val.2)

end FQHEResearch.JainA02CompactEq14
