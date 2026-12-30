import FQHEResearch.LaughlinE05FifthThree

namespace FQHEResearch.LaughlinE05
open Finset
noncomputable section

variable {L flux : ℕ}

theorem fifth_ham_low (a : ℕ) (ha : a ≤ 2) :
    hamiltonian flux 3 (fifthTerms L) a = fifthTerms L a := by
  interval_cases a <;> funext y x <;>
    simp [hamiltonian,sum_range_succ,liftTerm,fifthTerms]

theorem fifth_kernel (hf : L ≤ flux) (hL : 5 ≤ L) (a : ℕ) (ha : a ≤ L+1)
    (x : Ket a L) :
    Kills (hamiltonian flux 3 (fifthTerms L) a) x ↔
      InSpace (target L (m := 5) (r := 3) (by decide) a) x := by
  have hp : ∀ j ≤ 3, Penalty (fifthTerms L j) := fun j _ => fifth_penalty L j
  have hc := target_closed hf (m := 5) (r := 3) (by decide)
  have hs : Sufficient flux 3 (target L (m := 5) (r := 3) (by decide)) := by
    apply (sufficient_iff_generated hf (show 5+1=2*3 by decide)).mpr
    apply (symmetric_order (by omega : 2 ≤ 3) (by omega : 2 ≤ L+1)).mpr
    rw [order_large (by omega : 2 ≤ 3) (by omega : 2 ≤ L+1) (by omega : 3*(3-1) ≤ L+1)]
  induction a with
  | zero =>
    rw [fifth_ham_low 0 (by omega)]
    simp [fifthTerms,target,InSpace,Kills]
  | succ a ih =>
    rw [kernel_step hp]
    have hi (i : Fin (L+1)) := ih (by omega) (remove flux i x)
    simp_rw [hi]
    by_cases h0 : a = 0
    · subst a
      rw [target_one]
      simp [fifthTerms,InSpace,Kills,target]
    by_cases h1 : a = 1
    · subst a
      simp only [show 1+1 ≤ 3 from by omega,true_implies]
      change (Kills (squareFamily (pairFamily L)) x ∧
        ∀ i, InSpace (target L (m := 5) (r := 3) (by decide) 1) (remove flux i x)) ↔
          InSpace (target L (m := 5) (r := 3) (by decide) 2) x
      rw [target_one,target_pos _ (by decide : 0 < 2),pairFamily_kills x (by omega)]
      simp [InSpace]
    by_cases h2 : a = 2
    · subst a
      simp only [show 2+1 ≤ 3 from by omega,true_implies]
      change (Kills (fifthTerms L 3) x ∧
        ∀ i, InSpace (target L (m := 5) (r := 3) (by decide) 2) (remove flux i x)) ↔
          InSpace (target L (m := 5) (r := 3) (by decide) 3) x
      rw [target_pos _ (by decide : 0 < 2),target_pos _ (by decide : 0 < 3)]
      exact fifth_three hf hL x
    have hbig : 3 < a+1 := by omega
    simp only [not_le.mpr hbig,false_implies,true_and]
    constructor
    · intro h
      exact hs a (by omega) hbig x h
    · intro h i
      exact hc a (by omega) x h i

theorem fifth_realizes (hf : L ≤ flux) (hL : 5 ≤ L) :
    ∀ a ≤ L+1, Positive (hamiltonian flux 3 (fifthTerms L) a) ∧
      ∀ x, Kills (hamiltonian flux 3 (fifthTerms L) a) x ↔
        InSpace (target L (m := 5) (r := 3) (by decide) a) x :=
  fun a ha => ⟨hamiltonian_positive (fun j _ => fifth_penalty L j) flux a,
    fifth_kernel hf hL a ha⟩

end
end FQHEResearch.LaughlinE05
