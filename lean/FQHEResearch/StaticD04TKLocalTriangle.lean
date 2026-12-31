import FQHEResearch.StaticD04TKLocalCorrectionBase

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem tk_joint_triangle (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F W : Wave 5) :
    Real.sqrt (jointNorthEnergy 2 r (F+W)+jointSouthEnergy 2 r (F+W)) ≤
      Real.sqrt (jointNorthEnergy 2 r F+jointSouthEnergy 2 r F)+
      Real.sqrt (jointNorthEnergy 2 r W+jointSouthEnergy 2 r W) := by
  simp only [joint_rows_tk]
  exact rowMass_sqrt_triangle (s:=5)
    (ι:=(Fin 3 × allLocalRowIndex 2) ⊕ allLocalRowIndex 2) (E:=Wave 5)
    (fun k G=>jointRowsTK r k G) (fun k x y=>map_add _ _ _) F W

theorem tk_north_triangle (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F W : Wave 5) :
    Real.sqrt (jointNorthEnergy 2 r (F+W)) ≤
      Real.sqrt (jointNorthEnergy 2 r F)+Real.sqrt (jointNorthEnergy 2 r W) := by
  simp only [north_rows_tk]
  exact rowMass_sqrt_triangle (s:=5)
    (ι:=Fin 3 × allLocalRowIndex 2) (E:=Wave 5)
    (fun k G=>northRowsTK r k G) (fun k x y=>map_add _ _ _) F W

end
end FQHEResearch.StaticD05
