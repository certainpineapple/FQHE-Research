import FQHEResearch.JainA02ClusterLie
import Mathlib.Tactic.LinearCombination

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02PhysicalSU2
open FQHEResearch
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02ClusterLie

noncomputable def fluxMultiplier {N : ℕ} (M : ℕ) (S : Finset (Fin (N+1))) : P N :=
  C (M:ℂ)*(∑ i∈S,X i)

theorem vector_C {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) (c : ℂ) :
    vectorField S a (C c)=0 := by simp [vectorField,chargedPartial_C]

theorem vector_C_mul {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) (c : ℂ) (f : P N) :
    vectorField S a (C c*f)=C c*vectorField S a f := by
  rw [vector_mul,vector_C,zero_mul,zero_add]

theorem vector_sub {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) (f g : P N) :
    vectorField S a (f-g)=vectorField S a f-vectorField S a g := by
  have h := vector_add S a (f-g) g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem flux_raise {N : ℕ} (M : ℕ) (S : Finset (Fin (N+1))) :
    vectorField S 0 (fluxMultiplier M S)=C ((S.card*M:ℕ):ℂ) := by
  unfold fluxMultiplier
  rw [vector_C_mul,vector_sum]
  have h : (∑ i∈S,vectorField S 0 (X i : P N))=(S.card:P N) := by
    calc
      _ = ∑ _i∈S,(1:P N) := Finset.sum_congr rfl (fun i hi=>by simp [vector_X S 0 i hi])
      _ = _ := by simp
  rw [h,Nat.cast_mul,map_mul]
  have hC : (S.card:P N)=C (S.card:ℂ) := (map_natCast (C : ℂ→+*P N) S.card).symm
  rw [hC]
  ring

theorem flux_euler {N : ℕ} (M : ℕ) (S : Finset (Fin (N+1))) :
    vectorField S 1 (fluxMultiplier M S)=fluxMultiplier M S := by
  unfold fluxMultiplier
  rw [vector_C_mul,vector_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i hi=>by simp [vector_X S 1 i hi])

/-- Actual chart generators satisfy the physical commutator
[L_+,L_-]=2L_z, with flux and cluster cardinal exactly fixed. -/
theorem physical_comm_RL {N : ℕ} (M : ℕ) (S : Finset (Fin (N+1))) (f : P N) :
    clusterRaise S (clusterLower M S f)-clusterLower M S (clusterRaise S f)=
      clusterTwiceZ M S f := by
  change vectorField S 0 (fluxMultiplier M S*f-vectorField S 2 f)-
    (fluxMultiplier M S*vectorField S 0 f-vectorField S 2 (vectorField S 0 f))=_
  rw [vector_sub,vector_mul,flux_raise]
  have h := raise_lowerpart_commutator S f
  unfold clusterTwiceZ
  have hC : (2:P N)=C (2:ℂ) := by
    change ((2:ℕ):P N)=C ((2:ℕ):ℂ); exact (map_natCast (C : ℂ→+*P N) 2).symm
  rw [hC] at h
  linear_combination -h

theorem physical_comm_ZR {N : ℕ} (M : ℕ) (S : Finset (Fin (N+1))) (f : P N) :
    clusterTwiceZ M S (clusterRaise S f)-clusterRaise S (clusterTwiceZ M S f)=
      C 2*clusterRaise S f := by
  unfold clusterTwiceZ clusterRaise
  rw [vector_sub,vector_C_mul,vector_C_mul]
  have h := raise_euler_commutator S f
  linear_combination (C 2)*h

theorem physical_comm_ZL {N : ℕ} (M : ℕ) (S : Finset (Fin (N+1))) (f : P N) :
    clusterTwiceZ M S (clusterLower M S f)-clusterLower M S (clusterTwiceZ M S f)=
      -(C 2*clusterLower M S f) := by
  change (C ((S.card*M:ℕ):ℂ)*(fluxMultiplier M S*f-vectorField S 2 f)-
      C 2*vectorField S 1 (fluxMultiplier M S*f-vectorField S 2 f))-
    (fluxMultiplier M S*(C ((S.card*M:ℕ):ℂ)*f-C 2*vectorField S 1 f)-
      vectorField S 2 (C ((S.card*M:ℕ):ℂ)*f-C 2*vectorField S 1 f))=
      -(C 2*(fluxMultiplier M S*f-vectorField S 2 f))
  rw [vector_sub,vector_mul,flux_euler,vector_sub,vector_C_mul,vector_C_mul]
  have h := euler_lowerpart_commutator S f
  linear_combination (C 2)*h

/-- A highest-weight eigenvector with physical twice-Jz
|S|M−2m indeed has Euler eigenvalue m, not an assumed deficit
degree. The exact relative-order theorem can use this directly. -/
theorem angular_euler_deficit {N : ℕ} (M m : ℕ) (S : Finset (Fin (N+1))) (f : P N)
    (h : clusterTwiceZ M S f=C (((S.card*M:ℕ):ℂ)-2*(m:ℂ))*f) :
    vectorField S 1 f=C (m:ℂ)*f := by
  unfold clusterTwiceZ at h
  rw [map_sub,map_mul] at h
  have htwo : (C (2:ℂ):P N)≠0 := by simp
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  apply mul_left_cancel₀ htwo
  linear_combination -h

end FQHEResearch.JainA02PhysicalSU2
