import FQHEResearch.JainA08Support
import FQHEResearch.JainAnyTargetActual
import FQHEResearch.JainActualPartial

/-! Paper I, §24. The coefficient at the squeezed root in the particle
coordinates of Eq. (7), including both inactive end pairs. -/

open MvPolynomial
namespace FQHEResearch.JainA08RootLabel
open FQHEResearch.JainA08Root
open FQHEResearch.JainA08Support
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainActualPartial

theorem root_particle (k p : ℕ) (c : Fin (k+2) × Bool) :
    root (k+2) p (particleIndex c) =
      physicalExponentP p (fun _ : Fin (k+2) => false) c := by
  rcases c with ⟨i,b⟩
  have he : correction (k+2) (2*i.val) = 0 := if_neg (by omega)
  have hj : correction (k+2) (2*i.val+1+1) = 0 := if_neg (by omega)
  have ho : correction (k+2) (2*i.val+1) =
      if 0 < i.val ∧ i.val < k+1 then 0 else 1 := by
    unfold correction
    split_ifs <;> omega
  cases b
  · have hv : (particleIndex (i,false)).val = 2*i.val := rfl
    simp only [root,hv,he,ho,physicalExponentP,requestedExponent,physicalWord,
      active,decide_eq_true_eq,Bool.false_eq_true,if_false]
    by_cases ha : 0 < i.val ∧ i.val < k+1 <;>
      simp only [ha,and_true,if_true,if_false,Bool.false_eq_true] <;> omega
  · have hv : (particleIndex (i,true)).val = 2*i.val+1 := rfl
    simp only [root,hv,hj,ho,physicalExponentP,requestedExponent,physicalWord,
      active,decide_eq_true_eq,if_true,Nat.mul_add,Nat.mul_one]
    by_cases ha : 0 < i.val ∧ i.val < k+1 <;>
      simp only [ha,and_true,if_true,if_false,Bool.false_eq_true] <;> omega

/-- The literal labelled monomial at the all-R root. -/
noncomputable def rootLabel {m n : ℕ} (h : m = 2*n) (p : ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (indexedRoot h p)

theorem rootLabel_map (k p : ℕ) :
    Finsupp.mapDomain (particleEquiv (k+2))
        (exponentVector (physicalExponentP p (fun _ : Fin (k+2) => false))) =
      rootLabel (m := 2*(k+2)) (n := k+2) rfl p := by
  ext i
  obtain ⟨c,rfl⟩ := (particleEquiv (k+2)).surjective i
  rw [Finsupp.mapDomain_apply (particleEquiv (k+2)).injective]
  simp only [exponentVector,rootLabel,Finsupp.equivFunOnFinite_symm_apply_toFun]
  exact (root_particle k p c).symm

theorem rootLabel_coeff (k p : ℕ) (f : CPoly (k+2)) :
    MvPolynomial.coeff (rootLabel (m := 2*(k+2)) (n := k+2) rfl p)
        (particleComplexEquiv (k+1) f) =
      MvPolynomial.coeff (exponentVector (physicalExponentP p (fun _ => false))) f := by
  rw [← rootLabel_map]
  exact coeff_rename_mapDomain _ (particleEquiv (k+2)).injective f _

end FQHEResearch.JainA08RootLabel
