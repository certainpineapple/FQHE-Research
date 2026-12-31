import FQHEResearch.StaticD04TKLocalTriangle

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

set_option maxHeartbeats 600000 in
theorem tk_near_product_quantitative (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) {F : Wave 5}
    (hF : Degree 4 F) {a : ℝ} (ha : 0≤a)
    (hc : ‖F (fun _=>false)-jointLocalInput 2 r‖≤a) :
    minimum (jointActualEnergy 2 r) (actualJointFixed 2 r (jointLocalInput 2 r))-90*a ≤
      jointNorthEnergy 2 r F+jointSouthEnergy 2 r F ∧
    Sector.actualNorthEnergy 2-90*a≤jointNorthEnergy 2 r F := by
  let f:=jointLocalInput 2 r-F (fun _=>false)
  let W:=lowest f
  have hf : f.IsHomogeneous 4 := by
    apply (tk_local_reference_degree r).sub
    simpa [bars] using hF (fun _=>false)
  have hG : Degree 4 (F+W) := fun b=>(hF b).add (tk_lowest_degree hf b)
  obtain ⟨Y,hY,hN,hS⟩:=tk_project_exact_input r hG
    (by simp [W,f,lowest,Pi.add_apply] <;> abel)
  have hw : waveFischerMass W≤a^2 := by
    change waveFischerMass (lowest f)≤a^2
    rw [Sector.lowest_wave_mass]
    change ‖jointLocalInput 2 r-F (fun _=>false)‖^2≤a^2
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) hc 2
  have hJ : jointNorthEnergy 2 r W+jointSouthEnergy 2 r W≤45*a^2 :=
    calc
      _≤18*waveFischerMass W := tk_joint_upper r W
      _≤18*a^2 := mul_le_mul_of_nonneg_left hw (by norm_num)
      _≤45*a^2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg a)
  have hNW : jointNorthEnergy 2 r W≤45*a^2 :=
    (le_add_of_nonneg_right (contact_nonneg _ _ _)).trans hJ
  let S := actualJointFixed 2 r (jointLocalInput 2 r)
  let m := minimum (jointActualEnergy 2 r) S
  have hY' : Y∈S := hY
  have hp (G : actualJointSpace 2 r) (_ : G∈S) : 0≤jointActualEnergy 2 r G :=
    add_nonneg (joint_north_nonneg 2 r G.val.val) (contact_nonneg _ _ _)
  have hmY : m≤jointActualEnergy 2 r Y := minimum_le (q:=jointActualEnergy 2 r) hp hY'
  have hm : m≤jointNorthEnergy 2 r (F+W)+jointSouthEnergy 2 r (F+W) :=
    hmY.trans (add_le_add hN hS)
  have hnY : Sector.actualNorthEnergy 2≤jointNorthEnergy 2 r Y.val.val := joint_actual_all_north_lower hY
  have hn : Sector.actualNorthEnergy 2≤jointNorthEnergy 2 r (F+W) := hnY.trans hN
  obtain ⟨hm0,hm45,hn0,hn45⟩:=tk_local_minimum_bounds r
  refine ⟨?_,?_⟩
  · have ht := tk_joint_triangle r F W
    have H := (Real.sqrt_le_sqrt hm).trans ht
    have H' := near_quadratic_lower hm0 hm45 (add_nonneg (joint_north_nonneg 2 r F)
      (contact_nonneg _ _ _)) (add_nonneg (joint_north_nonneg 2 r W)
      (contact_nonneg _ _ _)) ha hJ H
    change _≤jointNorthEnergy 2 r F+jointSouthEnergy 2 r F at H'
    linarith only [H']
  · have ht := tk_north_triangle r F W
    have H := (Real.sqrt_le_sqrt hn).trans ht
    have H' := near_quadratic_lower hn0 hn45 (joint_north_nonneg 2 r F) (joint_north_nonneg 2 r W) ha hNW H
    linarith

end
end FQHEResearch.StaticD05
