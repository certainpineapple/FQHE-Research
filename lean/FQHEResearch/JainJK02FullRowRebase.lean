import FQHEResearch.JainJK02PhysicalSchedule
import FQHEResearch.JainJK02PhysicalRows

open MvPolynomial
namespace FQHEResearch.JainJK02FullRowRebase
open JainJK02PhysicalSchedule JainJK02RebaseSequence JainJK02RebaseBlocks
open JainA02ActualSingletRows JainA02OperatorDeterminant JainA02RelativeIdeal
open JainA02GlobalRaise JainJK02PhysicalRows JainOrderedParticle

variable {t : ℕ}

noncomputable def interiorList (C q : ℂ) (t : ℕ) : List (Step (Row t)) :=
  blocks ((List.finRange t).map (interiorBlock C q))

noncomputable def endList (q : ℂ) (t : ℕ) : List (Step (Row t)) :=
  [⟨Vfirst t,Ulast t,by simp [Vfirst,Ulast],q⁻¹,0⟩,
   ⟨Ulast t,Vfirst t,by simp [Vfirst,Ulast],q⁻¹,0⟩]

noncomputable def fullRebase (C q : ℂ) (t : ℕ) : List (Step (Row t)) :=
  interiorList C q t++endList q t

theorem Vfirst_ne_U (j : Fin t) : Vfirst t≠U j := by simp [Vfirst,U]
theorem Vfirst_ne_Vnext (j : Fin t) : Vfirst t≠Vnext j := by
  intro h
  have h' := congrArg (fun r : Row t=>r.1.val) h
  simp [Vfirst,Vnext] at h'
theorem Ulast_ne_Vnext (j : Fin t) : Ulast t≠Vnext j := by simp [Ulast,Vnext]
theorem Ulast_ne_U (j : Fin t) : Ulast t≠U j := by
  intro h
  have h' := congrArg (fun r : Row t=>r.1.val) h
  have hj := j.isLt
  simp [Ulast,U] at h'
  omega

theorem interior_end_first (C q : ℂ) (F : Row t→Row t→Op (P (2*t+1))) :
    rebase (interiorList C q t) F (Vfirst t)=F (Vfirst t) := by
  apply blocks_other
  intro B hB
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hB
  exact ⟨Vfirst_ne_U j,Vfirst_ne_Vnext j⟩

theorem interior_end_last (C q : ℂ) (F : Row t→Row t→Op (P (2*t+1))) :
    rebase (interiorList C q t) F (Ulast t)=F (Ulast t) := by
  apply blocks_other
  intro B hB
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hB
  exact ⟨Ulast_ne_U j,Ulast_ne_Vnext j⟩

/-- The two endpoint rescalings have zero shear and preserve
every interior row; both endpoint vectors remain actual rows. -/
theorem endList_first (q : ℂ) (F : Row t→Row t→Op (P (2*t+1))) :
    rebase (endList q t) F (Vfirst t)=fun i=>q⁻¹•F (Vfirst t) i := by
  simp [endList,rebase,stepApply,Vfirst,Ulast,Function.update_of_ne]

theorem endList_last (q : ℂ) (F : Row t→Row t→Op (P (2*t+1))) :
    rebase (endList q t) F (Ulast t)=fun i=>q⁻¹•F (Ulast t) i := by
  simp [endList,rebase,stepApply,Vfirst,Ulast,Function.update_of_ne]

theorem endList_other (q : ℂ) (F : Row t→Row t→Op (P (2*t+1))) (r : Row t)
    (h0 : r≠Vfirst t) (h1 : r≠Ulast t) :
    rebase (endList q t) F r=F r := by
  simp [endList,rebase,stepApply,Function.update_of_ne h0,Function.update_of_ne h1]

theorem fullRebase_first (C q : ℂ) (F : Row t→Row t→Op (P (2*t+1))) :
    rebase (fullRebase C q t) F (Vfirst t)=fun i=>q⁻¹•F (Vfirst t) i := by
  rw [fullRebase,rebase_append,endList_first,interior_end_first]

theorem fullRebase_last (C q : ℂ) (F : Row t→Row t→Op (P (2*t+1))) :
    rebase (fullRebase C q t) F (Ulast t)=fun i=>q⁻¹•F (Ulast t) i := by
  rw [fullRebase,rebase_append,endList_last,interior_end_last]

theorem fullRebase_block (C q : ℂ) (j : Fin t) (F : Row t→Row t→Op (P (2*t+1))) :
    rebase (fullRebase C q t) F (U j)=blockApply (interiorBlock C q j) F (U j) ∧
    rebase (fullRebase C q t) F (Vnext j)=blockApply (interiorBlock C q j) F (Vnext j) := by
  rw [fullRebase,rebase_append,endList_other _ _ _ (Vfirst_ne_U j).symm (Ulast_ne_U j).symm,
    endList_other _ _ _ (Vfirst_ne_Vnext j).symm (Ulast_ne_Vnext j).symm]
  exact interior_at C q (List.finRange t) (List.nodup_finRange _) j (by simp) F

/-- The exact scale of the complete physical row schedule.
There are t=n−1 interior blocks (C⁻¹,q⁻¹), two ends q⁻¹. -/
theorem fullRebase_scale (C q : ℂ) (t : ℕ) :
    scaleProduct (fullRebase C q t)=(C⁻¹)^t*(q⁻¹)^(t+2) := by
  rw [fullRebase,scaleProduct_append,interiorList,blocks_scale]
  rw [List.map_map]
  change ((List.finRange t).map (fun _ : Fin t=>C⁻¹*q⁻¹)).prod * scaleProduct (endList q t)=_
  have hc : (List.finRange t).map (fun _=>C⁻¹*q⁻¹)=List.replicate t (C⁻¹*q⁻¹) := by
    simp
  rw [hc,List.prod_replicate,mul_pow]
  simp [endList,scaleProduct,pow_add,mul_assoc,pow_two]

end FQHEResearch.JainJK02FullRowRebase
