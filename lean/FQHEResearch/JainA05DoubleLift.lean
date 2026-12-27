import FQHEResearch.JainA05DoubleSkew

/-! Paper I, §10. The two-pair image of every admissible
five-particle polynomial is attained by polynomial-row determinants. -/

open MvPolynomial
namespace FQHEResearch.JainA05DoubleLift
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02FiveShiftFactors (Eq14GroupedFactor)
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05LocalKernel
open FQHEResearch.JainA05LocalOrders
open FQHEResearch.JainA05PairResidual
open FQHEResearch.JainA05FiveChart
open FQHEResearch.JainA05FiveRead
open FQHEResearch.JainA05FiveFactor
open FQHEResearch.JainA05DoubleImage
open FQHEResearch.JainA05DoubleSkew

variable {p : ℕ}

theorem flip_restriction (Q : P 4) (hQ : Residual Q) :
    JainA05DoubleSkew.flip (rename double Q) = rename double Q := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 1 3
  have he : (Sum.map (Equiv.swap 0 1) id : Index3 → Index3) ∘ double = double ∘ σ := by
    funext i
    fin_cases i <;> decide
  rw [JainA05DoubleSkew.flip,rename_rename,he,← rename_rename,hQ.sym σ]

theorem flip_factor : JainA05DoubleSkew.flip (Eq14GroupedFactor 2 1) =
    Eq14GroupedFactor 2 1 := by
  rw [pair_factor,map_mul,map_pow,map_pow,flip_delta,flip_quad]
  ring

theorem double_lift (hp : 1 ≤ p) (Q : P 4) (hQ : Residual Q) :
    ∃ R : P 4, Delta 4^(p-1)*R ∈ U 4 p ∧ rename double Q = rename double R := by
  by_cases hz : rename double Q = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  obtain ⟨T,hT⟩ := paired_dvd double_paired hQ
    (fun a b hab => (hab (Subsingleton.elim a b)).elim)
    (fun a b => by rw [Subsingleton.elim a b,Equiv.swap_self]; simp)
  have hn : Eq14GroupedFactor 2 1 ≠ 0 := fun he => hz (by rw [hT,he,zero_mul])
  have hs : JainA05DoubleSkew.flip T = T := by
    have h := flip_restriction Q hQ
    rw [hT,map_mul,flip_factor] at h
    exact mul_left_cancel₀ hn h
  have hv : diagonal T = 0 := residual_vanishes double_paired hQ hT 0 1 (by decide) 0
  obtain ⟨R,hR,he⟩ := diagonal_mem hp T hs hv
  refine ⟨R,hR,mul_left_cancel₀ delta_ne ?_⟩
  rw [he,hT,mul_left_comm]

/-- The error lies in the next stratum and still satisfies all
three-, four- and five-body residual conditions. -/
theorem remove_double (hp : 1 ≤ p) {f : P 4} (hf : f ∈ K 4 p) :
    ∃ Q : P 4, Residual Q ∧ rename double Q = 0 ∧
      f - Delta 4^(p-1)*Q ∈ U 4 p := by
  obtain ⟨Q,hfQ,hQ⟩ := K_division hp hf
  obtain ⟨R,hR,hr⟩ := double_lift hp Q hQ
  have he : f - Delta 4^(p-1)*R = Delta 4^(p-1)*(Q-R) := by rw [hfQ,mul_sub]
  refine ⟨Q-R,residual_of_division hp ((K 4 p).sub_mem hf (U_le_K 4 p hp hR)) he,?_,?_⟩
  · rw [map_sub,hr,sub_self]
  · rw [← he,sub_sub_cancel]
    exact hR

end FQHEResearch.JainA05DoubleLift
