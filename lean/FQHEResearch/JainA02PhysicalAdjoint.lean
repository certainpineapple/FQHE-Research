import Mathlib.Algebra.Star.BigOperators
import FQHEResearch.JainA02PhysicalSU2
import FQHEResearch.JainSphereRadial
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Matrix.Basic

open scoped BigOperators
namespace FQHEResearch.JainA02PhysicalAdjoint

/-- The exact unnormalized monomial sphere norm, with common
factor 1/(M+1) omitted as in the paper. -/
noncomputable def orbitalWeight (M : ℕ) (a : Fin (M+1)) : ℂ :=
  1/(Nat.choose M a.val:ℂ)

theorem weight_ne_zero (M : ℕ) (a : Fin (M+1)) : orbitalWeight M a≠0 := by
  unfold orbitalWeight
  apply div_ne_zero one_ne_zero
  exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by have h:=a.isLt; omega : a.val≤M))

theorem weight_pos (M : ℕ) (a : Fin (M+1)) : 0<(orbitalWeight M a).re := by
  have hp : 0<(Nat.choose M a.val:ℝ) := by exact_mod_cast Nat.choose_pos (by have h:=a.isLt; omega : a.val≤M)
  change 0<(1/(Nat.choose M a.val:ℂ)).re
  simpa using (show 0<1/(Nat.choose M a.val:ℝ) by positivity)

/-- Binomial norm recursion exactly matches the LLL ladder
adjoint coefficients, including all allowed boundary-adjacent
levels. -/
theorem orbital_weight_ladder (M : ℕ) (a b : Fin (M+1)) (h : a.val=b.val+1) :
    (a.val:ℂ)*orbitalWeight M b=((M:ℂ)-(b.val:ℂ))*orbitalWeight M a := by
  unfold orbitalWeight
  have ha : (Nat.choose M a.val:ℂ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by have h:=a.isLt; omega : a.val≤M))
  have hb : (Nat.choose M b.val:ℂ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by have h:=b.isLt; omega : b.val≤M))
  have he := Nat.choose_succ_right_eq M b.val
  rw [← h] at he
  have hc : (Nat.choose M a.val:ℂ)*(a.val:ℂ)=
      (Nat.choose M b.val:ℂ)*((M:ℂ)-(b.val:ℂ)) := by
    rw [← Nat.cast_sub (Nat.le_of_lt_succ b.isLt)]
    exact_mod_cast he
  field_simp [ha,hb]
  linear_combination hc

noncomputable def raiseEntry (M : ℕ) (b a : Fin (M+1)) : ℂ :=
  if a.val=b.val+1 then a.val else 0

noncomputable def lowerEntry (M : ℕ) (b a : Fin (M+1)) : ℂ :=
  if b.val=a.val+1 then (M:ℂ)-(a.val:ℂ) else 0

theorem single_adjoint (M : ℕ) (a b : Fin (M+1)) :
    star (raiseEntry M b a)*orbitalWeight M b=
      orbitalWeight M a*lowerEntry M a b := by
  by_cases h : a.val=b.val+1
  · simp only [raiseEntry,lowerEntry,if_pos h,star_natCast]
    rw [orbital_weight_ladder M a b h]
    ring
  · simp [raiseEntry,lowerEntry,h]

abbrev Config (N M : ℕ) := Fin (N+1)→Fin (M+1)

noncomputable def configWeight (N M : ℕ) (a : Config N M) : ℂ :=
  ∏ i,orbitalWeight M (a i)

theorem configWeight_factor {N M : ℕ} (a : Config N M) (i : Fin (N+1)) :
    configWeight N M a=orbitalWeight M (a i)*
      ∏ j∈Finset.univ.erase i,orbitalWeight M (a j) := by
  unfold configWeight
  exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm

def sameOutside {N M : ℕ} (i : Fin (N+1)) (a b : Config N M) : Prop :=
  ∀ j,j≠i→a j=b j

noncomputable def localRaise {N M : ℕ} (i : Fin (N+1)) (b a : Config N M) : ℂ := by
  classical
  exact if sameOutside i a b then raiseEntry M (b i) (a i) else 0

noncomputable def localLower {N M : ℕ} (i : Fin (N+1)) (b a : Config N M) : ℂ := by
  classical
  exact if sameOutside i a b then lowerEntry M (b i) (a i) else 0

/-- Tensor product sphere norm, exact adjoint on arbitrary
particle coordinate i, all other labels retained. -/
theorem local_adjoint {N M : ℕ} (i : Fin (N+1)) (a b : Config N M) :
    star (localRaise i b a)*configWeight N M b=
      configWeight N M a*localLower i a b := by
  classical
  by_cases h : sameOutside i a b
  · have hs : sameOutside i b a := fun j hj=>(h j hj).symm
    rw [localRaise,localLower,if_pos h,if_pos hs,configWeight_factor b i,configWeight_factor a i]
    have he : (∏ j∈Finset.univ.erase i,orbitalWeight M (a j))=
        ∏ j∈Finset.univ.erase i,orbitalWeight M (b j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [h j (Finset.mem_erase.mp hj).1]
    rw [he,← mul_assoc,single_adjoint]
    ring
  · have hs : ¬sameOutside i b a := fun hs=>h (fun j hj=>(hs j hj).symm)
    simp [localRaise,localLower,h,hs]

noncomputable def raiseMatrix {N M : ℕ} (S : Finset (Fin (N+1))) :
    Matrix (Config N M) (Config N M) ℂ := fun b a=>∑ i∈S,localRaise i b a

noncomputable def lowerMatrix {N M : ℕ} (S : Finset (Fin (N+1))) :
    Matrix (Config N M) (Config N M) ℂ := fun b a=>∑ i∈S,localLower i b a

/-- Weighted Hermitian adjoint identity of the genuine
many-particle LLL ladder matrices in any subset, with original
monomial norm. The coefficient basis is not a Fock basis. -/
theorem cluster_matrix_adjoint {N M : ℕ} (S : Finset (Fin (N+1))) (a b : Config N M) :
    star (raiseMatrix S b a)*configWeight N M b=
      configWeight N M a*lowerMatrix S a b := by
  unfold raiseMatrix lowerMatrix
  rw [star_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact local_adjoint i a b

end FQHEResearch.JainA02PhysicalAdjoint
