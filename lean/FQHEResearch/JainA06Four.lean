import FQHEResearch.JainA06PairRestriction
import FQHEResearch.JainA06Translation

/-! §13. A single pair forces degree at least four. Two pairs detect
the residual, and exchanging their centres removes the odd degree. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02MaximalPairs JainA02CompactPairing JainA02CompactEq14
open JainA02Eq15Product JainA02GroupingShiftBridge JainA02FiveShiftFactors
open JainA02FirstPairPhysical JainA02FirstPairResidual JainA05PairMap
open JainA02RestrictionOrbit JainA02GlobalRaise
open JainA02Eq14Factors

def onePair : Fin 4 → Fin 1 ⊕ Fin 2 :=
  ![Sum.inl 0, Sum.inl 0, Sum.inr 0, Sum.inr 1]

def pairFour : Fin 4 → Fin 2 := ![0,0,1,1]

theorem onePair_paired : Paired onePair := by
  constructor <;> intro i <;> fin_cases i <;> decide

theorem pairFour_paired : Paired ((Sum.inl : Fin 2 → Fin 2 ⊕ Fin 0) ∘ pairFour) := by
  constructor <;> intro i <;> fin_cases i <;> decide

variable {d : ℕ} {f : P 3}

theorem four_minimum (h : SymPeak f d) (h3 : Clusters f 3 2)
    (hn : rename pairFour f ≠ 0) : 4 ≤ d := by
  have hp : rename onePair f ≠ 0 := by
    intro hz
    have he : pairFour = (Sum.elim (fun _ => 0) (fun _ => 1)) ∘ onePair := by
      funext i
      fin_cases i <;> rfl
    exact hn (by rw [he,← rename_rename,hz,map_zero])
  have hd := IsHomogeneous.rename_isHomogeneous (f:=onePair) h.grade
  have ht : (∏ i : Fin 2, (X (Sum.inl 0) - X (Sum.inr i) : RPoly 1 2)^2) ∣
      rename onePair f := by
    apply variable_prime_powers Finset.univ
      (fun i : Fin 2 => (X (Sum.inl 0) - X (Sum.inr i) : RPoly 1 2)) (fun _ => 2)
    · intro i _
      exact generic_diff_prime _ _ (by simp)
    · intro i _ j _ hij
      exact generic_distinct_not_dvd _ _ _ _ (by simp) (by simp) (by simp [hij]) (by simp)
    · exact fun _ _ => triple_mixed h3 onePair_paired _ _
  obtain ⟨t,ht⟩ := ht
  rw [ht] at hp hd
  obtain ⟨m,he,_⟩ := homogeneous_division hd hp (diff_prod_grade _ _ 2)
  rw [Fintype.card_fin] at he
  omega

theorem four_form (h : SymPeak f d) (hn : f ≠ 0) (hd : d < 6)
    (h3 : Clusters f 3 2) :
    d = 4 ∧ eval ![0,1] (rename pairFour f) ≠ 0 := by
  have ht := (two_pairs h hn h3 (Or.inl ⟨rfl,hd⟩) rfl pairFour_paired).1
  have hp : rename pairFour f ≠ 0 := by
    intro hz
    exact ht (by rw [← rename_rename,hz,map_zero])
  have he : eval ![0,1] (rename pairFour f) ≠ 0 := by
    intro hz
    apply hp
    apply (IsHomogeneous.rename_isHomogeneous h.grade).eq_zero_of_forall_eval_eq_zero
    intro z
    rw [two_values h.raised h.grade,hz,mul_zero]
  refine ⟨?_,he⟩
  have hm := four_minimum h h3 hp
  by_contra hne
  have hd5 : d = 5 := by omega
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 0 2) * (Equiv.swap 1 3)
  have hs : eval ![1,0] (rename pairFour f) = eval ![0,1] (rename pairFour f) := by
    rw [eval_rename,eval_rename]
    conv_rhs => rw [← h.sym σ,eval_rename]
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [two_values h.raised h.grade,hd5] at hs
  norm_num at hs
  apply he
  have hz : (2:ℂ) * eval ![0,1] (rename pairFour f) = 0 := by
    rw [two_mul,← neg_eq_iff_add_eq_zero]
    exact hs
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end FQHEResearch.JainA06
