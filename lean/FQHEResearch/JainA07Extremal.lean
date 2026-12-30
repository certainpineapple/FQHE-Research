import FQHEResearch.JainA07Kernel

/-! The physical ladder commutator for the highest-weight projector
in Eqs. (95)–(97). Intermediate inputs need only have fixed weight. -/

namespace FQHEResearch.JainA07
open JainA02PhysicalHilbert JainA02FluxEigen JainA02FluxOperators JainA02LadderAlgebra

variable {k M : ℕ}

noncomputable def up : H k M →ₗ[ℂ] H k M := transport (raiseFlux Finset.univ)
noncomputable def down : H k M →ₗ[ℂ] H k M := transport (lowerFlux Finset.univ)
noncomputable def zed : H k M →ₗ[ℂ] H k M := transport (zFlux Finset.univ)

theorem physical_lie : LieLadder (up (k:=k) (M:=M)) down zed :=
  transport_lie _ _ _ (actual_flux_lie Finset.univ)

theorem up_weight {f : H k M} {a : ℂ} (hf : zed f = a • f) (r : ℕ) :
    zed (descent up r f) = (a+2*(r:ℂ)) • descent up r f := by
  induction r with
  | zero => simpa [descent] using hf
  | succ r ih =>
    have h := physical_lie.ZR (descent up r f)
    rw [ih,map_smul] at h
    rw [descent,eq_add_of_sub_eq h,← add_smul,Nat.cast_succ]
    congr 1
    ring

theorem up_down {f : H k M} {a : ℂ} (hf : zed f = a • f) (r : ℕ) :
    up (descent down (r+1) f) =
      descent down (r+1) (up f) + (((r:ℂ)+1)*(a-r)) • descent down r f := by
  induction r with
  | zero =>
    have h := physical_lie.RL f
    rw [hf] at h
    simpa [descent,add_comm] using eq_add_of_sub_eq h
  | succ r ih =>
    have h := physical_lie.RL (descent down (r+1) f)
    rw [ih,map_add,map_smul,descend_weight _ _ _ physical_lie f a hf] at h
    rw [descent,eq_add_of_sub_eq h,Nat.cast_succ]
    have ht : (a-2*((r:ℂ)+1)) + ((r:ℂ)+1)*(a-r) =
        ((r:ℂ)+1+1)*(a-((r:ℂ)+1)) := by ring
    rw [← ht,add_smul]
    change _ + (descent down (r+1+1) (up f) + (((r:ℂ)+1)*(a-r)) • descent down (r+1) f) = _
    rw [add_left_comm]

noncomputable def block (r : ℕ) (f : H k M) := descent down r (descent up r f)

theorem block_weight {f : H k M} {a : ℂ} (hf : zed f = a • f) (r : ℕ) :
    zed (block r f) = a • block r f := by
  rw [block,descend_weight _ _ _ physical_lie _ _ (up_weight hf r),add_sub_cancel_right]

theorem block_up {f : H k M} {a : ℂ} (hf : zed f = a • f) (r : ℕ) :
    up (block (r+1) f) =
      descent down (r+1) (descent up (r+2) f) +
        (((r:ℂ)+1)*(a+2+r)) • descent down r (descent up (r+1) f) := by
  rw [block,up_down (up_weight hf (r+1)),Nat.cast_succ,
    show a+2*((r:ℂ)+1)-r = a+2+r by ring]
  rfl

end FQHEResearch.JainA07