import FQHEResearch.ChargedB04Orbitals
import FQHEResearch.JainA02CasimirSector

namespace FQHEResearch.SingleQP
open Polynomial PowerQP

open JainA02FluxOperators JainA02PhysicalSU2 JainA02CasimirSector

variable {s m : ℕ} {U V W : Label m → ℂ[X]}

def flux (s m : ℕ) := s*slots m+m

theorem orbital_rotate (hs : 1≤s) (hUV : PhysicalRows (s*slots m) m U V W)
    (a : Axis) (i j : Third m) (c : ℂ) (hc : orbit a (m+4) (X^i.val)=c • (X^j.val)) :
    electron a (flux s m) (orbital s m U V W i) = c • orbital s m U V W j := by
  obtain ⟨d,hd⟩ := orbital_wave s m U V W hUV
  have ht : orbit a (m+4) (d i).2.2=c • (d j).2.2 := by
    rw [(hd i).2.1,(hd j).2.1]
    exact hc
  apply smul_right_injective (M:=State m) (scale_ne s m)
  dsimp only
  rw [←map_smul,smul_comm (scale s m) c,(hd i).2.2,(hd j).2.2]
  exact wave_rotate a s m hs _ _ (hd i).1 (hd j).1 c ht

/-- The entire electron ladder in the physical unnormalized monomial
basis. The two ends are included, even at effective flux zero. -/
structure Ladder (s m : ℕ) (v : Third m → State m) : Prop where
  top : electron .up (flux s m) (v 0) = 0
  bottom : electron .down (flux s m) (v (Fin.last (m+4))) = 0
  raise : ∀ i : Fin (m+4), electron .up (flux s m) (v i.succ) =
    ((i.val:ℂ)+1) • v i.castSucc
  lower : ∀ i : Fin (m+4), electron .down (flux s m) (v i.castSucc) =
    (((m+4:ℕ):ℂ)-i.val) • v i.succ

theorem ladder (hs : 1≤s) (hUV : PhysicalRows (s*slots m) m U V W) :
    Ladder s m (orbital s m U V W) := by
  constructor
  · exact (orbital_rotate hs hUV .up 0 0 0 (by simp [orbit])).trans (zero_smul _ _)
  · exact (orbital_rotate hs hUV .down (Fin.last _) 0 0
      (by rw [orbit_down_X]; simp)).trans (zero_smul _ _)
  · intro i
    apply orbital_rotate hs hUV
    rw [orbit_up_X,Fin.val_succ,Nat.succ_sub_one,Fin.coe_castSucc,Nat.cast_succ,
      smul_eq_C_mul]
  · intro i
    apply orbital_rotate hs hUV
    rw [orbit_down_X,Fin.val_succ,Fin.coe_castSucc,smul_eq_C_mul]

variable {v : Third m → State m}

theorem Ladder.rl (h : Ladder s m v) (j : Third m) :
    electron .up (flux s m) (electron .down (flux s m) (v j)) =
      ((((m+4:ℕ):ℂ)-j.val)*((j.val:ℂ)+1)) • v j := by
  refine Fin.lastCases ?_ (fun i=>?_) j
  · rw [h.bottom,map_zero,Fin.val_last,sub_self,zero_mul,zero_smul]
  · rw [h.lower,map_smul,h.raise,smul_smul,Fin.coe_castSucc]

theorem Ladder.lr (h : Ladder s m v) (j : Third m) :
    electron .down (flux s m) (electron .up (flux s m) (v j)) =
      ((j.val:ℂ)*(((m+4:ℕ):ℂ)-j.val+1)) • v j := by
  refine Fin.cases ?_ (fun i=>?_) j
  · rw [h.top,map_zero,Fin.val_zero,Nat.cast_zero,zero_mul,zero_smul]
  · rw [h.raise,map_smul,h.lower,smul_smul,Fin.val_succ,Nat.cast_succ i.val]
    congr 1
    ring

theorem Ladder.weight (h : Ladder s m v) (j : Third m) :
    zLinear (flux s m) Finset.univ (v j) =
      (((m+4:ℕ):ℂ)-2*(j.val:ℂ)) • v j := by
  have he : electron .up (flux s m) (electron .down (flux s m) (v j)) -
      electron .down (flux s m) (electron .up (flux s m) (v j)) =
      zLinear (flux s m) Finset.univ (v j) := by
    rw [electron_up,electron_down]
    exact physical_comm_RL _ _ _
  rw [←he,h.rl,h.lr,←sub_smul]
  congr 1
  ring

noncomputable def angular4 (s m : ℕ) : State m →ₗ[ℂ] State m :=
  casimir4 (raiseLinear Finset.univ) (lowerLinear (flux s m) Finset.univ)
    (zLinear (flux s m) Finset.univ)

/-- Four times L² has eigenvalue (m+4)(m+6). Thus L=(m+4)/2. -/
theorem Ladder.casimir (h : Ladder s m v) (j : Third m) :
    angular4 s m (v j) = (((m+4:ℕ):ℂ)*(((m+4:ℕ):ℂ)+2)) • v j := by
  simp only [angular4,casimir4,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply]
  rw [h.weight,map_smul,h.weight,←electron_up (flux s m),←electron_down,h.lr]
  simp only [smul_smul,←add_smul]
  congr 1
  ring

theorem project_casimir (hs : 1≤s) (hUV : PhysicalRows (s*slots m) m U V W)
    (f : Index m → ℂ) :
    angular4 s m (project s m U V W f) =
      (((m+4:ℕ):ℂ)*(((m+4:ℕ):ℂ)+2)) • project s m U V W f := by
  rw [project_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [map_smul,(ladder hs hUV).casimir,smul_comm]

end FQHEResearch.SingleQP
