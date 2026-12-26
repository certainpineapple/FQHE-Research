import FQHEResearch.JainA02CenteredCoordinates
import FQHEResearch.JainRowMonomialAction

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainRowDerivativeLoss
open FQHEResearch.JainRowMonomialAction

/-- Existing actual charged derivative laws in the generic
monomial operator interface, not a new derivative assumption. -/
theorem charged_laws (N : ℕ) : PartialLaws (@chargedPartial N) where
  add := chargedPartial_add
  mul := chargedPartial_mul
  c := chargedPartial_C
  x := chargedPartial_X

theorem euler_monomial {N : ℕ} (i : Fin (N+1)) (d : Fin (N+1)→₀ℕ) (c : ℂ) :
    (X i : P N)*chargedPartial i (MvPolynomial.monomial d c)=
      C (d i:ℂ)*MvPolynomial.monomial d c := by
  have h := euler_productTerm (@chargedPartial N) (charged_laws N) (fun j=>d j) c i
  rw [productTerm_monomial] at h
  have he : Finsupp.equivFunOnFinite.symm (fun j=>d j)=d := by ext j; rfl
  rw [he] at h
  exact h

theorem vector_sum {N : ℕ} {J : Type*} (S : Finset (Fin (N+1))) (a : ℕ)
    (T : Finset J) (F : J→P N) :
    vectorField S a (∑ j∈T,F j)=∑ j∈T,vectorField S a (F j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [vector_zero]
  | @insert j T hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj,vector_add,ih]

def subsetDegree {N : ℕ} (S : Finset (Fin (N+1))) (d : Fin (N+1)→₀ℕ) : ℕ :=
  ∑ i∈S,d i

theorem vector_euler_monomial {N : ℕ} (S : Finset (Fin (N+1))) (d : Fin (N+1)→₀ℕ)
    (c : ℂ) :
    vectorField S 1 (MvPolynomial.monomial d c)=
      C (subsetDegree S d:ℂ)*MvPolynomial.monomial d c := by
  unfold vectorField subsetDegree
  simp only [pow_one,euler_monomial,Nat.cast_sum,map_sum,Finset.sum_mul]

theorem vector_euler_coeff {N : ℕ} (S : Finset (Fin (N+1))) (f : P N)
    (d : Fin (N+1)→₀ℕ) :
    MvPolynomial.coeff d (vectorField S 1 f)=(subsetDegree S d:ℂ)*MvPolynomial.coeff d f := by
  classical
  have he : f=∑ e∈f.support,MvPolynomial.monomial e (MvPolynomial.coeff e f) := MvPolynomial.as_sum f
  nth_rewrite 1 [he]
  rw [vector_sum]
  simp only [MvPolynomial.coeff_sum,vector_euler_monomial,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ hne
    simp [hne,Ne.symm hne]
  · intro hn
    have hz : MvPolynomial.coeff d f=0 := not_ne_iff.mp
      (fun h=>hn (MvPolynomial.mem_support_iff.mpr h))
    simp [hz]

/-- Exact angular momentum deficit (twice Lz weight
|S|M−2m) means every nonzero monomial has cluster degree m. -/
theorem euler_eigen_degree {N : ℕ} (S : Finset (Fin (N+1))) (m : ℕ)
    (f : P N) (h : vectorField S 1 f=C (m:ℂ)*f)
    (d : Fin (N+1)→₀ℕ) (hd : MvPolynomial.coeff d f≠0) :
    subsetDegree S d=m := by
  have he := congrArg (MvPolynomial.coeff d) h
  rw [vector_euler_coeff,MvPolynomial.coeff_C_mul] at he
  exact_mod_cast mul_right_cancel₀ hd he

/-- Vanishing ordinary derivative along the common center
forces absence of that variable in every surviving monomial. -/
theorem derivative_zero_exponent {N : ℕ} (o : Fin (N+1)) (f : P N)
    (h : chargedPartial o f=0)
    (d : Fin (N+1)→₀ℕ) (hd : MvPolynomial.coeff d f≠0) : d o=0 := by
  have he : vectorField ({o}:Finset (Fin (N+1))) 1 f=C (0:ℂ)*f := by
    simp [vectorField,h]
  have hz := euler_eigen_degree {o} 0 f (by simpa only [Nat.cast_zero] using he) d hd
  simpa [subsetDegree] using hz

/-- Every nonzero component of a true highest-weight state
of deficit m has EXACT relative offset degree m, with common
center removed by the actual shear. This includes arbitrary
linear combinations in the same highest-weight multiplicity
space, not merely one representative. -/
theorem highest_exact_relative {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (ho : o∈S) (m : ℕ) (f : P N)
    (hR : clusterRaise S f=0)
    (hE : vectorField S 1 f=C (m:ℂ)*f)
    (d : Fin (N+1)→₀ℕ) (hd : MvPolynomial.coeff d (centerMap S o f)≠0) :
    subsetDegree (S.erase o) d=m := by
  have h := centered_highest_weight S o ho m f hR hE
  have hc := derivative_zero_exponent o _ h.1 d hd
  have he := euler_eigen_degree S m _ h.2 d hd
  have hs := Finset.sum_erase_add (s:=S) (f:=fun i=>d i) ho
  unfold subsetDegree at he ⊢
  change (∑ i∈S.erase o,d i)+d o=∑ i∈S,d i at hs
  rw [hc,add_zero] at hs
  rw [hs,he]

/-- A nonzero highest-weight state has at least one nonzero
centered monomial, so its minimum relative order is exactly m,
not merely a lower bound. -/
theorem highest_nonzero_relative_witness {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (ho : o∈S) (m : ℕ) (f : P N) (hf : f≠0)
    (hR : clusterRaise S f=0) (hE : vectorField S 1 f=C (m:ℂ)*f) :
    ∃ d, MvPolynomial.coeff d (centerMap S o f)≠0 ∧ subsetDegree (S.erase o) d=m := by
  classical
  have hn : centerMap S o f≠0 := by
    intro h
    apply hf
    apply center_injective S o
    simpa only [map_zero] using h
  have hne : ∃ d,MvPolynomial.coeff d (centerMap S o f)≠0 := by
    by_contra h
    apply hn
    ext d
    push_neg at h
    rw [h d,MvPolynomial.coeff_zero]
  obtain ⟨d,hd⟩ := hne
  exact ⟨d,hd,highest_exact_relative S o ho m f hR hE d hd⟩

end FQHEResearch.JainA02HighestWeightDegree
