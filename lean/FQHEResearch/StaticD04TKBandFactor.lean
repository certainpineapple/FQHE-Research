import FQHEResearch.StaticD04SlotBandMass
import FQHEResearch.StaticD04Crossing
import FQHEResearch.StaticD04AxisVacuum
import FQHEResearch.StaticD05PhysicalPairWindow

namespace FQHEResearch.StaticD04
open StaticD03.Plane StaticD07 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s : ℕ}

theorem slot_band_factor {j : Fin s} {r d : ℕ} {f : P s}
    (hr : r≤d) (hf : f.IsHomogeneous d) :
    ∃ g : P s, slotBand j r f=X j^r*g ∧ g.IsHomogeneous (d-r) ∧ pderiv j g=0 := by
  classical
  let h := slotBand j r f
  let g : P s := ∑ m∈h.support,monomial (m-Finsupp.single j r) (coeff m h)
  have hm (m : Index s) (hmem : m∈h.support) : m j=r :=
    slot_band_grade j r f m hmem
  have hd (m : Index s) (hmem : m∈h.support) : ∑ k,m k=d := by
    apply grade_sum hf
    have he:=mem_support_iff.mp hmem
    change coeff m (slotBand j r f)≠0 at he
    rwa [slot_band_coeff,if_pos (hm m hmem)] at he
  have hle (m : Index s) (hmem : m∈h.support) : Finsupp.single j r≤m :=
    Finsupp.single_le_iff.mpr (by rw [hm m hmem])
  refine ⟨g,?_,?_,?_⟩
  · change h=X j^r*g
    rw [← support_sum_monomial_coeff h]
    unfold g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hmem=>?_
    rw [X_pow_eq_monomial,monomial_mul,one_mul,add_comm (Finsupp.single j r),
      tsub_add_cancel_of_le (hle m hmem)]
  · unfold g
    refine IsHomogeneous.sum _ _ _ fun m hmem=>?_
    apply isHomogeneous_monomial
    rw [Finsupp.degree,Finset.sum_subset (Finset.subset_univ _) (fun k _ hk=>
      Finsupp.not_mem_support_iff.mp hk)]
    have H : (m-Finsupp.single j r)+Finsupp.single j r=m := tsub_add_cancel_of_le (hle m hmem)
    have H' := congrArg (fun v : Index s=>∑ k,v k) H
    have hsingle : (∑ k : Fin s,(Finsupp.single j r : Index s) k)=r := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Finsupp.single_apply,Ne.symm hk]
      · intro hbad
        exact (hbad (Finset.mem_univ j)).elim
    simp only [Finsupp.add_apply,Finset.sum_add_distrib,hd m hmem] at H'
    rw [hsingle] at H'
    omega
  · unfold g
    rw [map_sum]
    refine Finset.sum_eq_zero fun m hmem=>?_
    rw [pderiv_monomial]
    simp [Finsupp.tsub_apply,hm m hmem]

theorem slot_band_inner_self (j : Fin s) (r : ℕ) (f : P s) :
    ⟪slotBand j r f,f⟫_ℂ=⟪slotBand j r f,slotBand j r f⟫_ℂ := by
  rw [inner_eq,inner_eq,pairing,pairing]
  refine Finset.sum_congr rfl fun m hm=>?_
  rw [show coeff m (slotBand j r f)=coeff m f by
    rw [slot_band_coeff,if_pos (slot_band_grade j r f m hm)]]

theorem pair_frame_inv_eq {i j : Fin s} (hne : i≠j) : pairFrameInv i j=pairFrame j i := by
  funext k
  by_cases hi : k=i <;> by_cases hj : k=j <;>
    simp_all [pairFrameInv,pairFrame,add_comm,Ne.symm hne]

theorem pair_frame_inv_orthonormal {i j : Fin s} (hne : i≠j) :
    ∀ k l,dot (pairFrameInv i j k) (pairFrameInv i j l)=if k=l then 1 else 0 := by
  rw [pair_frame_inv_eq hne]
  exact pair_frame_orthonormal hne.symm

theorem orth_rotate_grade (A : Fin s→Axis s) {d : ℕ} {f : P s}
    (hf : f.IsHomogeneous d) : (orthRotate A f).IsHomogeneous d := by
  rw [← support_sum_monomial_coeff f,map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm=>?_
  have H := PairedH03.homogeneous_eval
    (g:=fun i=>linear (A i)) (w:=fun _=>1) (fun i=>linear_grade (A i)) m (coeff m f)
  change (orthRotate A (monomial m (coeff m f))).IsHomogeneous
    (PairedH03.mass (fun _ : Fin s=>1) m) at H
  simpa only [PairedH03.mass,mul_one,grade_sum hf (mem_support_iff.mp hm)] using H

end
end FQHEResearch.StaticD04
