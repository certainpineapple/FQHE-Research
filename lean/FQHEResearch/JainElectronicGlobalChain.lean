import FQHEResearch.JainElectronicChainFactors

open scoped BigOperators
namespace FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainElectronicChainFactors
open FQHEResearch.JainElectronicEnumeration
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFactor

/-- Physical M for n=k+2 pairs, with integer notation interpreted
in ℝ. -/
noncomputable def physicalM (n q : ℕ) : ℝ :=
  (q : ℝ)*(2*(n : ℝ)-1)+(n : ℝ)-2

/-- Exactly all n+1 group factors: two endpoint weights and n−1
adjacent displacement minors. The explicit common (M+2)^(n−1)
factor has no dependence on particle pair choices. -/
theorem all_groupFactors (k q : ℕ) (hq : 0<q)
    (π : Fin q → Equiv.Perm (Fin (k+2) × Bool)) (hp : pairPreserving π)
    (o : Fin (k+2) → Equiv.Perm Bool) :
    (∏ g,groupFactor (show 0<k+2 by omega) (physicalM (k+2) q)
      (fun c => (inputExponent π c : ℝ)) o g) =
      (physicalM (k+2) q+2)^(k+1)*(q : ℝ)^(k+1)*
      ((q : ℝ)*lowerCoordinate π o 0)*
      ((q : ℝ)*lowerCoordinate π o (Fin.last (k+1)))*
      ∏ i : Fin (k+1),
        (1+lowerCoordinate π o (Fin.castSucc i)+lowerCoordinate π o i.succ) := by
  classical
  let G : Fin (k+3) → ℝ := groupFactor (show 0<k+2 by omega)
    (physicalM (k+2) q) (fun c => (inputExponent π c : ℝ)) o
  change (∏ g,G g)=_
  rw [Fin.prod_univ_succ,Fin.prod_univ_castSucc]
  have hL : G 0=(q : ℝ)*lowerCoordinate π o 0 :=
    left_groupFactor_coordinate (M:=physicalM (k+2) q)
      (show 0<k+2 by omega) hq π o
  have hR : G (Fin.last (k+2))=(q : ℝ)*lowerCoordinate π o (Fin.last (k+1)) := by
    unfold G physicalM
    simpa using right_groupFactor_coordinate (show 0<k+2 by omega) hq π hp o
  have hI (i : Fin (k+1)) :
      G (Fin.castSucc i).succ =
        (physicalM (k+2) q+2)*(q : ℝ)*
          (1+lowerCoordinate π o (Fin.castSucc i)+lowerCoordinate π o i.succ) := by
    unfold G
    have hi := i.isLt
    simpa [Fin.val_succ] using
      internal_groupFactor_coordinate (show 0<k+2 by omega) hq
        (physicalM (k+2) q) π hp o (Fin.castSucc i).succ (by simp) (by simp <;> omega)
  rw [hL]
  have he : (Fin.last (k+1)).succ=Fin.last (k+2) := by
    apply Fin.ext
    rfl
  rw [he,hR]
  simp_rw [hI]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
  ring

end FQHEResearch.JainElectronicGlobalChain
