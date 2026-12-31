import FQHEResearch.JainJK02RebasedRows
import FQHEResearch.JainJK02FirstOrderRead

namespace FQHEResearch.JainJK02LiteralColumns
open Polynomial
open JainJK02RebasedRows JainJK02FullRowRebase JainJK02PhysicalSchedule JainJK02RebaseSequence
open JainA02ActualSingletRows JainA02OperatorDeterminant JainA02RelativeIdeal JainOrderedParticle

variable {t : ℕ}

/-- Literal ordinary column polynomial with row order
V0,U0,V1,U1,...,V_t,U_t. -/
noncomputable def ordinaryCol (r : Row t) : ℂ[X] :=
  if r.2 then
    if r.1=Fin.last t then C (2*((t:ℂ)+1)-1)*X^t else X^r.1.val
  else 0

/-- Literal derivative column polynomial with the 1/q factor
included in the operator rather than the polynomial state. -/
noncomputable def derivativeCol (q : ℕ) (r : Row t) : ℂ[X] :=
  if r.2 then
    if r.1=Fin.last t then -C ((q:ℂ)⁻¹)*X^(t+1) else 0
  else C ((q:ℂ)⁻¹)*X^r.1.val

noncomputable def fluxM (t q : ℕ) : ℂ :=
  (q:ℂ)*(2*((t:ℂ)+1)-1)+((t:ℂ)+1)-2

theorem fluxM_add_two_ne (t q : ℕ) (hq : 0<q) : fluxM t q+2≠0 := by
  have h : fluxM t q+2=(q:ℂ)*(2*(t:ℂ)+1)+((t:ℂ)+1) := by unfold fluxM; ring
  rw [h]
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  exact_mod_cast (show (q:ℝ)*(2*(t:ℝ)+1)+((t:ℝ)+1)≠0 by positivity)

/-- Actual completed operator row rebase is exactly the two
columns printed in Appendix A, with no spare derivative or
factorial convention. -/
theorem rebased_row_literal (q : ℕ) (hq : 0<q) (r c : Row t) (F : P (2*t+1)) :
    rebase (fullRebase (fluxM t q+2) (q:ℂ) t) (physicalRow (fluxM t q)) r c F =
      chargedRowAt (particleIndex c) (ordinaryCol r) (derivativeCol q r) F := by
  rcases r with ⟨j,b⟩
  cases b
  · refine Fin.cases ?_ (fun i=>?_) j
    · change rebase _ _ (Vfirst t) c F=_
      rw [rebased_Vfirst]
      simp [chargedRowAt,ordinaryCol,derivativeCol,chargedLiftRow]
    · change rebase _ _ (Vnext i) c F=_
      rw [rebased_Vnext _ _ (fluxM_add_two_ne t q hq)]
      simp [chargedRowAt,ordinaryCol,derivativeCol,chargedLiftRow,Polynomial.eval₂_mul,Polynomial.eval₂_pow]
  · refine Fin.lastCases ?_ (fun i=>?_) j
    · change rebase _ _ (Ulast t) c F=_
      have he := rebased_Ulast (t:=t) q hq c F
      dsimp only at he
      rw [fluxM,he]
      simp [chargedRowAt,ordinaryCol,derivativeCol,chargedLiftRow,Polynomial.eval₂_mul,Polynomial.eval₂_pow,sub_eq_add_neg]
    · change rebase _ _ (U i) c F=_
      rw [rebased_U _ _ (fluxM_add_two_ne t q hq)]
      have hn : i.castSucc≠Fin.last t := fun h=>Ulast_ne_U i (congrArg (fun j : Fin (t+1)=>(j,true)) h.symm)
      simp [chargedRowAt,ordinaryCol,derivativeCol,chargedLiftRow,hn,Polynomial.eval₂_pow]

end FQHEResearch.JainJK02LiteralColumns
