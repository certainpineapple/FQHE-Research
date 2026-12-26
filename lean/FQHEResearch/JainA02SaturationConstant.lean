import FQHEResearch.JainA02DegreeBudget
import FQHEResearch.JainA02PartitionBudget

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02SaturationConstant
open FQHEResearch.JainA02DegreeBudget
variable {K : Type*} [Field K]

/-- Per-variable degree zero is exactly constant polynomial,
proved by support coefficient bounds rather than generic
total-degree rhetoric. -/
theorem all_coordinate_zero_constant {m : ℕ}
    (P : MvPolynomial (Fin (m+1)) K)
    (h : ∀ i,MvPolynomial.degreeOf i P=0) :
    P=MvPolynomial.C (MvPolynomial.coeff 0 P) := by
  classical
  ext d
  by_cases hd : d=0
  · subst d
    simp
  · have hz : MvPolynomial.coeff d P=0 := by
      by_contra hne
      have hs := MvPolynomial.mem_support_iff.mpr hne
      have hd0 : d=0 := by
        ext i
        have hi := MvPolynomial.monomial_le_degreeOf i hs
        rw [h i] at hi
        simp
        omega
      exact hd hd0
    simp [hz,hd,Ne.symm hd,MvPolynomial.coeff_C]

/-- Exact saturation of every available variable-degree budget
by the explicitly known nonzero factor forces the residual
quotient to be constant. This is the final algebraic step of
original A02 maximal partition proof. -/
theorem saturated_factor_constant {m : ℕ}
    (F G T : MvPolynomial (Fin (m+1)) K)
    (hF : F≠0) (hG : G≠0) (h : F=G*T)
    (hb : ∀ i,MvPolynomial.degreeOf i F≤MvPolynomial.degreeOf i G) :
    ∃ r : K,r≠0 ∧ F=MvPolynomial.C r*G := by
  have hT : T≠0 := by intro hz; apply hF; rw [h,hz,mul_zero]
  have h0 (i : Fin (m+1)) : MvPolynomial.degreeOf i T=0 := by
    have he := hb i
    rw [h,degree_mul_exact i G T hG hT] at he
    omega
  let r := MvPolynomial.coeff 0 T
  have hr := all_coordinate_zero_constant T h0
  change T=MvPolynomial.C r at hr
  have hrne : r≠0 := by intro hz; apply hT; rw [hr,hz,map_zero]
  exact ⟨r,hrne,by rw [h,hr,mul_comm]⟩

/-- The actual degree sums from the unique partition: every
center variable spends 2h intergroup degree and 2h(a_i−1)
mixed degree, exhausting 2ha_i. -/
theorem center_exhaustion (h g : ℕ) (a : Fin g→ℕ) (hg : g=h+1)
    (ha : ∀ i,0<a i)
    (hmin : ∀ i j,i≠j→min (a i) (a j)=1) (i : Fin g) :
    2*(∑ j∈Finset.univ.erase i,min (a i) (a j))+2*h*(a i-1)=2*h*a i := by
  classical
  have hs : (∑ j∈Finset.univ.erase i,min (a i) (a j))=h := by
    calc
      _ = ∑ _j∈Finset.univ.erase i,1 := Finset.sum_congr rfl
        (fun j hj=>hmin i j (Finset.mem_erase.mp hj).1.symm)
      _ = h := by simp [hg]
  rw [hs]
  have he : a i-1+1=a i := by have h:=ha i; omega
  have hh := congrArg (fun x : ℕ=>2*h*x) he
  change 2*h*(a i-1+1)=2*h*a i at hh
  rw [Nat.mul_add,Nat.mul_one] at hh
  omega

/-- Singleton mixed contributions spend k−g=k−h−1 degrees,
exhausting the full remaining singleton budget. -/
theorem singleton_exhaustion (k h g : ℕ) (a : Fin g→ℕ)
    (hg : g=h+1) (hs : ∑ i,a i=k) (ha : ∀ i,0<a i) :
    (∑ i,(a i-1))=k-h-1 := by
  have hsum : (∑ i,(a i-1))+g=k := by
    calc
      _ = (∑ i,(a i-1))+(∑ _i : Fin g,1) := by simp
      _ = ∑ i,(a i-1+1) := by
        exact (Finset.sum_add_distrib (s:=Finset.univ) (f:=fun i : Fin g=>a i-1) (g:=fun _=>1)).symm
      _ = k := by
        rw [← hs]
        apply Finset.sum_congr rfl
        intro i _
        have hi:=ha i
        omega
  omega

end FQHEResearch.JainA02SaturationConstant
