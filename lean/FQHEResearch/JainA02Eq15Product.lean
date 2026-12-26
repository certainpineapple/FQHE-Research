import FQHEResearch.JainA02Eq15CenterFactor
import FQHEResearch.JainA02Eq15MixedFactor
import FQHEResearch.JainA02CollapseDegree

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainDifferencePrime
open FQHEResearch.JainA02Eq14Factors
open FQHEResearch.JainA02MaximalGrouping
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02Eq15CenterFactor
open FQHEResearch.JainA02Eq15MixedFactor

abbrev CenterEdge (k : ℕ) := {e : Fin k×Fin k//e.1.val<e.2.val}
abbrev GroupEdge (k s : ℕ) := CenterEdge k ⊕ (Fin k×Fin s)

def endpoints {k s : ℕ} : GroupEdge k s→(Fin k⊕Fin s)×(Fin k⊕Fin s)
  | Sum.inl e=>(Sum.inl e.val.1,Sum.inl e.val.2)
  | Sum.inr e=>(Sum.inr e.2,Sum.inl e.1)

noncomputable def groupDifference {k s : ℕ} (e : GroupEdge k s) : RPoly k s :=
  MvPolynomial.X (endpoints e).2-MvPolynomial.X (endpoints e).1

def groupPower {k s : ℕ} (g : Fin k→Fin k) : GroupEdge k s→ℕ
  | Sum.inl e=>2*min (size g e.val.1) (size g e.val.2)
  | Sum.inr e=>size g e.1-1

noncomputable def Eq15Factor {k s : ℕ} (g : Fin k→Fin k) : RPoly k s :=
  ∏ e : GroupEdge k s,groupDifference e^(groupPower g e)

/-- Distinct variables give prime differences in an arbitrary
finite physical variable label type, by exact relabeling to the
already verified finite-index difference theorem. -/
theorem generic_diff_prime {I : Type*} [Fintype I] [DecidableEq I] (a b : I) (hne : a≠b) :
    Prime (MvPolynomial.X b-MvPolynomial.X a : MvPolynomial I ℂ) := by
  classical
  have hc : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨a⟩
  let m := Fintype.card I-1
  let e : I ≃ Fin (m+1) := (Fintype.equivFin I).trans (Fin.castOrderIso (by dsimp [m]; omega)).toEquiv
  let E := (MvPolynomial.renameEquiv ℂ e).toRingEquiv
  apply prime_of_map_prime E
  change Prime (MvPolynomial.rename e (MvPolynomial.X b-MvPolynomial.X a))
  rw [map_sub,MvPolynomial.rename_X,MvPolynomial.rename_X]
  exact difference_prime (e a) (e b) (e.injective.ne hne)

theorem generic_distinct_not_dvd {I : Type*} [Fintype I] [DecidableEq I]
    (a b c d : I) (hab : a≠b) (hcd : c≠d)
    (hord : ¬(a=c∧b=d)) (hrev : ¬(a=d∧b=c)) :
    ¬(MvPolynomial.X b-MvPolynomial.X a : MvPolynomial I ℂ)∣(MvPolynomial.X d-MvPolynomial.X c) := by
  classical
  have hc : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨a⟩
  let m := Fintype.card I-1
  let e : I ≃ Fin (m+1) := (Fintype.equivFin I).trans (Fin.castOrderIso (by dsimp [m]; omega)).toEquiv
  intro h
  obtain ⟨Q,hQ⟩ := h
  have he := congrArg (MvPolynomial.rename e) hQ
  simp only [map_sub,map_mul,MvPolynomial.rename_X] at he
  apply distinct_difference_not_dvd (e a) (e b) (e c) (e d)
    (e.injective.ne hab) (e.injective.ne hcd) _ _ ⟨_,he⟩
  · rintro ⟨h1,h2⟩
    exact hord ⟨e.injective h1,e.injective h2⟩
  · rintro ⟨h1,h2⟩
    exact hrev ⟨e.injective h1,e.injective h2⟩

theorem endpoint_ne {k s : ℕ} (e : GroupEdge k s) : (endpoints e).1≠(endpoints e).2 := by
  rcases e with e|e
  · intro h
    have hh : e.val.1=e.val.2 := Sum.inl.inj h
    have hl:=e.prop
    rw [hh] at hl
    omega
  · simp [endpoints]

theorem endpoint_order_injective {k s : ℕ} : Function.Injective (@endpoints k s) := by
  intro e f h
  rcases e with e|e <;> rcases f with f|f
  · congr 1
    apply Subtype.ext
    apply Prod.ext
    · exact Sum.inl.inj (congrArg Prod.fst h)
    · exact Sum.inl.inj (congrArg Prod.snd h)
  · have he := congrArg Prod.fst h
    simp [endpoints] at he
  · have he := congrArg Prod.fst h
    simp [endpoints] at he
  · congr 1
    apply Prod.ext
    · exact Sum.inl.inj (congrArg Prod.snd h)
    · exact Sum.inr.inj (congrArg Prod.fst h)

theorem endpoint_ne_reverse {k s : ℕ} (e f : GroupEdge k s) :
    ¬((endpoints e).1=(endpoints f).2∧(endpoints e).2=(endpoints f).1) := by
  rcases e with e|e <;> rcases f with f|f
  · rintro ⟨h1,h2⟩
    have ha := Sum.inl.inj h1
    have hb := Sum.inl.inj h2
    have he := e.prop
    have hf := f.prop
    rw [ha,hb] at he
    omega
  · simp [endpoints]
  · simp [endpoints]
  · simp [endpoints]

/-- Actual complete product Eq15, using the physically proved
center-center and mixed divisibility, not pairwise divisibility
as a substitute for the product. -/
theorem Eq15_product_dvd {k s : ℕ} (P : RPoly k s)
    (hSym : ∀ σ : Equiv.Perm (Fin k),MvPolynomial.rename (Sum.map σ id) P=P)
    (hFive : ∀ i j : Fin k,i≠j→∀ t : Fin s,
      MvPolynomial.rename (collapseCenterPair i j t) P=0)
    (g : Fin k→Fin k)
    (hmax : ∀ g',restriction g' P≠0→score g'≤score g) :
    Eq15Factor (s:=s) g∣restriction g P := by
  classical
  letI : NoZeroDivisors (RPoly k s) := rpoly_noZeroDivisors k s
  letI : IsDomain (RPoly k s) := (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  unfold Eq15Factor
  apply variable_prime_powers Finset.univ _ _
  · intro e _
    exact generic_diff_prime _ _ (endpoint_ne e)
  · intro e _ f _ hne
    apply generic_distinct_not_dvd _ _ _ _ (endpoint_ne e) (endpoint_ne f)
    · rintro ⟨h1,h2⟩
      exact hne (endpoint_order_injective (Prod.ext h1 h2))
    · exact endpoint_ne_reverse e f
  · intro e _
    rcases e with e|e
    · have he : e.val.1≠e.val.2 := fun h=>by have hl:=e.prop; rw [h] at hl; omega
      by_cases h : size g e.val.2≤size g e.val.1
      · simpa [groupDifference,groupPower,endpoints,min_eq_right h] using
          Eq15_center_pair_dvd P hSym g hmax e.val.1 e.val.2 he h
      · have h' : size g e.val.1≤size g e.val.2 := by omega
        have hD := Eq15_center_pair_dvd P hSym g hmax e.val.2 e.val.1 he.symm h'
        have heq : (MvPolynomial.X (Sum.inl e.val.2)-MvPolynomial.X (Sum.inl e.val.1) : RPoly k s)^(2*size g e.val.1)=
          (MvPolynomial.X (Sum.inl e.val.1)-MvPolynomial.X (Sum.inl e.val.2) : RPoly k s)^(2*size g e.val.1) := by
            rw [pow_mul,pow_mul]
            congr 1
            ring
        simpa [groupDifference,groupPower,endpoints,min_eq_left h',heq] using hD
    · exact Eq15_mixed_dvd P hFive g e.1 e.2

end FQHEResearch.JainA02Eq15Product
