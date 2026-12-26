import FQHEResearch.JainElectronicSaturation
import Mathlib.LinearAlgebra.Vandermonde

open scoped BigOperators
namespace FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainElectronicSaturation

def particleAt {n : ℕ} (i : Fin (2*n)) : Fin n × Bool :=
  (⟨i.val/2,by have hi := i.isLt; omega⟩,decide (i.val%2=1))

def particleIndex {n : ℕ} (c : Fin n × Bool) : Fin (2*n) :=
  ⟨exponentLabel c,by
    rcases c with ⟨i,b⟩
    have hi := i.isLt
    cases b
    · change 2*i.val+0<2*n
      omega
    · change 2*i.val+1<2*n
      omega⟩

theorem particleIndex_at {n : ℕ} (i : Fin (2*n)) : particleIndex (particleAt i)=i := by
  apply Fin.ext
  change 2*(i.val/2)+(if decide (i.val%2=1) then 1 else 0)=i.val
  by_cases h : i.val%2=1 <;> simp [h] <;> omega

theorem particleAt_index {n : ℕ} (c : Fin n × Bool) : particleAt (particleIndex c)=c := by
  rcases c with ⟨i,b⟩
  cases b
  · apply Prod.ext
    · apply Fin.ext
      change (2*i.val+0)/2=i.val
      omega
    · change decide ((2*i.val+0)%2=1)=false
      simp
  · apply Prod.ext
    · apply Fin.ext
      change (2*i.val+1)/2=i.val
      omega
    · change decide ((2*i.val+1)%2=1)=true
      simp

def particleEquiv (n : ℕ) : (Fin n × Bool) ≃ Fin (2*n) :=
  ⟨particleIndex,particleAt,particleAt_index,particleIndex_at⟩

theorem particleAt_prefix {n : ℕ} (i : Fin (2*n)) (j : ℕ) :
    (particleAt i).1.val<j ↔ i.val<2*j := by
  change i.val/2<j ↔ i.val<2*j
  omega

/-- Actual ordered Vandermonde product over every 0≤i<j<2n. -/
noncomputable def orderedVandermonde (n : ℕ) : MvPolynomial (Fin n × Bool) ℝ :=
  ∏ j : Fin (2*n),∏ i : Fin j.val,
    ((MvPolynomial.X (particleAt j) : MvPolynomial (Fin n × Bool) ℝ)-
      MvPolynomial.X (particleAt (Fin.castLE (Nat.le_of_lt j.isLt) i)))

theorem ordered_pair_count (n j : ℕ) (hj : j≤n) :
    (∑ l : Fin (2*n),∑ _i : Fin l.val,if l.val<2*j then 1 else 0) =
      ∑ i ∈ Finset.range (2*j),i := by
  have hh (l : Fin (2*n)) :
      (∑ _i : Fin l.val,if l.val<2*j then 1 else 0)=
        if l.val<2*j then l.val else 0 := by
    split_ifs <;> simp
  simp_rw [hh]
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => if l<2*j then l else 0),← Finset.sum_filter]
  have he : (Finset.range (2*n)).filter (fun l => l<2*j)=Finset.range (2*j) := by
    ext l
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [he]

end FQHEResearch.JainOrderedParticle
