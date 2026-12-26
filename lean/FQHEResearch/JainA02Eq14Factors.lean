import FQHEResearch.JainDifferenceParity
import FQHEResearch.JainPrimePowersProduct
import FQHEResearch.JainA02RelativeSpecialization

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02Eq14Factors
open FQHEResearch.JainDifferencePrime
open FQHEResearch.JainDifferenceParity
open FQHEResearch.JainPrimePowersProduct
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02RelativeSpecialization

/-- Actual polynomial restriction to coincidence a=b vanishes
iff the literal variable difference divides it. The direction
needed here is derived by the already accepted exact split. -/
theorem collapse_zero_dvd {m : ℕ} (a b : Fin (m+1)) (hne : a≠b)
    (P₀ : MvPolynomial (Fin (m+1)) ℂ)
    (hzero : MvPolynomial.rename (collapse a b) P₀=0) :
    difference (R:=ℂ) a b∣P₀ := by
  classical
  let t := (Equiv.swap (0 : Fin (m+1)) b) a
  have ht : t≠0 := by
    intro ht
    apply hne
    apply (Equiv.swap (0:Fin (m+1)) b).injective
    simpa [t] using ht
  have htv : t.val≠0 := fun h=>ht (Fin.ext h)
  let j : Fin m := ⟨t.val-1,by have hi:=t.isLt; omega⟩
  have hj : j.succ=t := by apply Fin.ext; change t.val-1+1=t.val; omega
  let ρ : Fin (m+1)→Fin m := dropZero j ∘ Equiv.swap 0 b
  have hra : ρ a=j := by change dropZero j t=j; rw [← hj]; rfl
  have hrb : ρ b=j := by simp [ρ,dropZero]
  have hρ : ρ ∘ collapse a b=ρ := by
    funext i
    by_cases h : i=b
    · subst i
      simp [collapse,hra,hrb]
    · simp [collapse,h]
  have h0 := congrArg (MvPolynomial.rename ρ) hzero
  rw [rename_rename,hρ,map_zero] at h0
  let E := splitAt (R:=ℂ) b
  have hE : E (difference (R:=ℂ) a b)=
      (Polynomial.X : Polynomial (MvPolynomial (Fin m) ℂ))-Polynomial.C (MvPolynomial.X j) := by
    unfold E splitAt difference
    simp [MvPolynomial.renameEquiv_apply,MvPolynomial.finSuccEquiv_X_zero,
      MvPolynomial.finSuccEquiv_X_succ,← hj,t]
  have he : Polynomial.eval (MvPolynomial.X j) (E P₀)=0 := by
    change Polynomial.eval (MvPolynomial.X j)
      (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.rename (Equiv.swap 0 b) P₀))=0
    rw [eval_split_zero,rename_rename]
    exact h0
  have hd : E (difference (R:=ℂ) a b)∣E P₀ := by
    rw [hE,Polynomial.dvd_iff_isRoot]
    exact he
  obtain ⟨G,hG⟩ := hd
  exact ⟨E.symm G,E.injective (by rw [map_mul,E.apply_symm_apply]; exact hG)⟩

/-- True singleton symmetry plus inability to create an extra
pair (maximality) forces exactly the Eq14 squared difference. -/
theorem singleton_square {m : ℕ} (a b : Fin (m+1)) (hne : a≠b)
    (P₀ : MvPolynomial (Fin (m+1)) ℂ)
    (hzero : MvPolynomial.rename (collapse a b) P₀=0)
    (hsym : MvPolynomial.rename (Equiv.swap a b) P₀=P₀) :
    (difference (R:=ℂ) a b)^2∣P₀ := by
  apply parity_restore a b hne 3 (by decide) P₀
  · simpa using collapse_zero_dvd a b hne P₀ hzero
  · have h1 : (-1 : MvPolynomial (Fin (m+1)) ℂ)^4=1 := by ring
    change MvPolynomial.rename (Equiv.swap a b) P₀=(-1)^4*P₀
    rw [h1,one_mul]
    exact hsym

/-- The previously accepted independent-prime proof extended
to VARIABLE exponents, as required for Eq14 powers 6 and 2
(and later Eq15 powers varying with partition sizes). -/
theorem variable_prime_powers {R : Type*} [CommRing R] [IsDomain R]
    {I : Type*} [DecidableEq I] (S : Finset I) (f : I→R) (k : I→ℕ) (P₀ : R)
    (hp : ∀ i∈S,Prime (f i))
    (hn : ∀ i∈S,∀ j∈S,i≠j→¬f i∣f j)
    (hd : ∀ i∈S,f i^(k i)∣P₀) :
    (∏ i∈S,f i^(k i))∣P₀ := by
  induction S using Finset.induction_on generalizing P₀ with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨Q,hQ⟩ := hd a (Finset.mem_insert_self _ _)
    have hS (i : I) (hi : i∈S) : f i^(k i)∣Q := by
      apply prime_power_cancel (f i) (f a^(k a)) Q (k i) (hp i (Finset.mem_insert_of_mem hi))
      · exact prime_not_dvd_power (f i) (f a) (k a) (hp i (Finset.mem_insert_of_mem hi))
          (hn i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self _ _) (by intro he; exact ha (he ▸ hi)))
      · rw [← hQ]
        exact hd i (Finset.mem_insert_of_mem hi)
    obtain ⟨T,hT⟩ := ih Q
      (fun i hi=>hp i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij=>hn i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij) hS
    refine ⟨T,?_⟩
    rw [Finset.prod_insert ha,hQ,hT]
    ring

abbrev Edge (m : ℕ) := {e : Fin (m+1)×Fin (m+1) // e.1.val<e.2.val}

def Eq14Power {m : ℕ} (k : ℕ) (e : Edge m) : ℕ :=
  if e.val.2.val<k then 6 else 2

noncomputable def Eq14Factor (m k : ℕ) : MvPolynomial (Fin (m+1)) ℂ :=
  ∏ e : Edge m,(difference e.val.1 e.val.2)^(Eq14Power k e)

/-- Actual complete Eq14 polynomial factorization into all
pair-center and singleton differences. No coprimality of
overlapping pairs assumed: use exact distinct prime theorem. -/
theorem Eq14_exact_factorization (m k : ℕ) (P₀ : MvPolynomial (Fin (m+1)) ℂ)
    (hcenter : ∀ e : Edge m,e.val.2.val<k→(difference e.val.1 e.val.2)^6∣P₀)
    (hmixed : ∀ e : Edge m,e.val.1.val<k→¬e.val.2.val<k→(difference e.val.1 e.val.2)^2∣P₀)
    (hmax : ∀ e : Edge m,¬e.val.1.val<k→MvPolynomial.rename (collapse e.val.1 e.val.2) P₀=0)
    (hsym : ∀ e : Edge m,¬e.val.1.val<k→MvPolynomial.rename (Equiv.swap e.val.1 e.val.2) P₀=P₀) :
    ∃ T, P₀=Eq14Factor m k*T := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin (m+1)) ℂ) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  letI : IsDomain (MvPolynomial (Fin (m+1)) ℂ) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  have hne (e : Edge m) : e.val.1≠e.val.2 := by
    intro he
    have hl:=e.prop
    rw [he] at hl
    omega
  unfold Eq14Factor
  change (∏ e : Edge m,(difference e.val.1 e.val.2)^(Eq14Power k e))∣P₀
  apply variable_prime_powers Finset.univ _ _
  · intro e _
    exact difference_prime _ _ (hne e)
  · intro e _ f _ hef
    apply distinct_difference_not_dvd _ _ _ _ (hne e) (hne f)
    · rintro ⟨h1,h2⟩
      exact hef (Subtype.ext (Prod.ext h1 h2))
    · rintro ⟨h1,h2⟩
      have h1' := e.prop
      have h2' := f.prop
      rw [h1,h2] at h1'
      omega
  · intro e _
    unfold Eq14Power
    split_ifs with hb
    · exact hcenter e hb
    · by_cases ha : e.val.1.val<k
      · exact hmixed e ha hb
      · exact singleton_square _ _ (hne e) P₀ (hmax e ha) (hsym e ha)

end FQHEResearch.JainA02Eq14Factors
