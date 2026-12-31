import FQHEResearch.StaticD04TKSharpContact
import FQHEResearch.StaticD04AllOrderJointNear

/-! Literal TK local lower estimate for an arbitrary near-product
physical tail. Correct only the small lowest-data discrepancy,
project back to the exact relative/statistics sector, and use the
sharp pair norm on the correction. No bound on the unknown lift. -/
namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def northRowsTK (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (z : Fin 3 × allLocalRowIndex 2) : Wave 5→ₗ[ℂ] P 5 :=
  allWeightedRow 2 (clusterLeft r (edge z.1).1) (clusterLeft r (edge z.1).2) z.2

def jointRowsTK (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (z : (Fin 3 × allLocalRowIndex 2) ⊕ allLocalRowIndex 2) : Wave 5→ₗ[ℂ] P 5 :=
  Sum.elim (northRowsTK r) (fun k=>allWeightedRow 2 (clusterRight r 0) (clusterRight r 1) k) z

theorem north_rows_tk (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) :
    jointNorthEnergy 2 r F=∑ k,‖northRowsTK r k F‖^2 := by
  have hi : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  unfold jointNorthEnergy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _=>?_
  rw [all_contact_mass (fun he=>edge_ne k (hi he))]
  rfl

theorem joint_rows_tk (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) :
    jointNorthEnergy 2 r F+jointSouthEnergy 2 r F=∑ k,‖jointRowsTK r k F‖^2 := by
  have hi : Function.Injective (clusterRight r) := r.injective.comp Sum.inr_injective
  rw [Fintype.sum_sum_type,north_rows_tk]
  unfold jointSouthEnergy
  rw [all_contact_mass (fun he=>(by decide : (0:Fin 2)≠1) (hi he))]
  rfl

theorem tk_north_upper (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) :
    jointNorthEnergy 2 r F≤(27/2:ℝ)*waveFischerMass F := by
  have hi : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun k : Fin 3=>fun _=>
    tk_sharp_contact_norm (fun he=>edge_ne k (hi he)) F)
  have H' : jointNorthEnergy 2 r F≤3*(9/2*waveFischerMass F) := by
    simpa [jointNorthEnergy,Finset.sum_const,nsmul_eq_mul] using H
  exact H'.trans_eq (by ring)

theorem tk_joint_upper (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : Wave 5) :
    jointNorthEnergy 2 r F+jointSouthEnergy 2 r F≤18*waveFischerMass F := by
  have hi : Function.Injective (clusterRight r) := r.injective.comp Sum.inr_injective
  have H:=tk_sharp_contact_norm (fun h=>(by decide : (0:Fin 2)≠1) (hi h)) F
  exact (add_le_add (tk_north_upper r F) H).trans_eq (by ring)

theorem near_quadratic_lower {m q e E a : ℝ}
    (hm : 0≤m) (hM : m≤E) (hq : 0≤q) (he : 0≤e) (ha : 0≤a)
    (he' : e≤E*a^2) (h : Real.sqrt m≤Real.sqrt q+Real.sqrt e) :
    m-2*E*a≤q := by
  by_cases H : m≤q
  · linarith [mul_nonneg (show 0≤E from hm.trans hM) ha]
  have hE : 0≤E := hm.trans hM
  have hq' : q≤E := le_of_not_ge H |>.trans hM
  have he'' : Real.sqrt e≤Real.sqrt E*a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt he,mul_pow,Real.sq_sqrt hE]
    exact he'
  have H1 : Real.sqrt m-Real.sqrt q≤ Real.sqrt E*a := by linarith
  have H2 : Real.sqrt m+Real.sqrt q≤2*Real.sqrt E := by
    linarith [Real.sqrt_le_sqrt hM,Real.sqrt_le_sqrt hq']
  have hh := mul_le_mul H1 H2 (by positivity)
    (show 0≤Real.sqrt E*a by positivity)
  rw [show (Real.sqrt m-Real.sqrt q)*(Real.sqrt m+Real.sqrt q)=m-q by
    nlinarith [Real.sq_sqrt hm,Real.sq_sqrt hq],
    show Real.sqrt E*a*(2*Real.sqrt E)=2*E*a by nlinarith [Real.sq_sqrt hE]] at hh
  linarith

end
end FQHEResearch.StaticD05
