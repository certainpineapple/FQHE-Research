import FQHEResearch.ChargedF05Image
import FQHEResearch.JainA05LocalOrders

/-! A symmetric polynomial of all particle variables multiplies the
whole readout, with each center counted twice. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows JainA05RowPermutation JainA05Closure JainA05LocalKernel JainA05LocalOrders

variable {n p : ℕ}

theorem times_one (hp : 1 ≤ p) {T : Chart 1 0 → V (n+1)} (h : T ∈ I1 p n)
    {G : V (n+3)} (hs : Sym G) : (fun q => T q * specOne q G) ∈ I1 p n := by
  obtain ⟨F,hF,hT⟩ := h
  obtain ⟨R,he,_⟩ := K_division hp (U_le_K _ _ hp hF)
  rw [← charged_eq_Delta] at he
  refine ⟨G*F,U_symmetric_mul hp hF G hs,fun q => ?_⟩
  dsimp only
  rw [← hT,J1,he,mul_left_comm,read_one,read_one,specOne]
  simp only [map_mul,smul_eq_C_mul]
  ring

theorem times_two (hp : 1 ≤ p) {T : Chart 2 0 → V (n+1)} (h : T ∈ I2 p n)
    {G : V (n+5)} (hs : Sym G) : (fun q => T q * specTwo q G) ∈ I2 p n := by
  obtain ⟨F,hF,hT⟩ := h
  obtain ⟨R,he,_⟩ := K_division hp (U_le_K _ _ hp hF)
  rw [← charged_eq_Delta] at he
  refine ⟨G*F,U_symmetric_mul hp hF G hs,fun q => ?_⟩
  dsimp only
  rw [← hT,J2,he,mul_left_comm,read_two,read_two,specTwo]
  simp only [RingHom.comp_apply,map_mul,smul_eq_C_mul]
  ring

end FQHEResearch.OrbitalWindow.Mark
