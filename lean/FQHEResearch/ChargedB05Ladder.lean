import FQHEResearch.ChargedB05Peak
import FQHEResearch.JainA02AngularProjector

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows JainA02PhysicalHilbert JainA02FluxOperators JainA02FluxEigen
open JainA02FluxDeficit JainA02CasimirSector JainA02LadderAlgebra JainA02AngularProjector

variable {q p m J K : ℕ} {v w : H q (p*q+m)}

theorem Peak.terminates (h : Peak p m J v) :
    descent (down q (p*q+m)) (J+1) v = 0 ∧
      ∀ i : Fin (J+1), descent (down q (p*q+m)) i.val v ≠ 0 := by
  classical
  let L := down q (p*q+m)
  have hn : ∃ r,descent L r v=0 := by
    obtain ⟨f,rfl⟩ := (physicalEquiv _ _).surjective v
    refine ⟨(Finset.univ : Finset (Fin (q+1))).card*(p*q+m)+1,?_⟩
    rw [show L = transport (lowerFlux Finset.univ) from rfl,
      transported_descent,actual_lowering_nilpotent,map_zero]
  let r := Nat.find hn
  have hz : descent L r v = 0 := Nat.find_spec hn
  have hr : 0 < r := by
    by_contra! hr
    rw [show r=0 by omega] at hz
    exact h.ne hz
  have hn' (j : ℕ) (hj : j < r) : descent L j v ≠ 0 := Nat.find_min hn hj
  have hz' : descent L (r-1+1) v = 0 := by rwa [Nat.sub_add_cancel hr]
  have hj : J = r-1 := by
    exact_mod_cast first_zero_highest_integer _ _ _ (lie _ _) v _ h.raise h.weight _
      (hn' _ (by omega)) hz'
  rw [hj]
  exact ⟨hz',fun i=>hn' _ (by omega)⟩

noncomputable def ladder (v : H q (p*q+m)) (i : Fin (J+1)) :=
  descent (down q (p*q+m)) i.val v

theorem Peak.casimir (h : Peak p m J v) (i : Fin (J+1)) :
    angularCasimir Finset.univ (ladder (p:=p) (m:=m) v i) =
      ((J:ℂ)*(J+2)) • ladder (p:=p) (m:=m) v i :=
  casimir_descendant _ _ _ (lie _ _) _ _ h.raise h.weight i.val

theorem Peak.orthogonal (h : Peak p m J v) (i j : Fin (J+1)) (hne : i ≠ j) :
    @inner ℂ _ _ (ladder (p:=p) (m:=m) v i) (ladder (p:=p) (m:=m) v j) = 0 := by
  unfold ladder
  have he := transport_z_adjoint Finset.univ (descent (down q (p*q+m)) i.val v)
    (descent (down q (p*q+m)) j.val v)
  have hw := descend_weight _ _ _ (lie _ _) _ _ h.weight
  change ∀ r,transport (zFlux Finset.univ) (descent (down q (p*q+m)) r v) = _ at hw
  rw [hw,hw] at he
  simp only [inner_smul_left,inner_smul_right,smul_eq_mul,map_mul,map_sub,map_natCast,
    map_ofNat] at he
  have hd : (J:ℂ) - 2*(j.val:ℂ) - ((J:ℂ)-2*(i.val:ℂ)) ≠ 0 := by
    intro hz
    have he' : (i.val:ℂ)=(j.val:ℂ) := by linear_combination hz / 2
    exact hne (Fin.ext (by exact_mod_cast he'))
  exact (mul_eq_zero.mp (show ((J:ℂ)-2*(j.val:ℂ)-((J:ℂ)-2*(i.val:ℂ)))*_ = 0 by
    rw [sub_mul,he,sub_self])).resolve_left hd

theorem Peak.disjoint (h : Peak p m J v) (h' : Peak p m K w) (hne : J ≠ K)
    (i : Fin (J+1)) (j : Fin (K+1)) :
    @inner ℂ _ _ (ladder (p:=p) (m:=m) v i) (ladder (p:=p) (m:=m) w j) = 0 := by
  have he := angularCasimir_adjoint Finset.univ (ladder (p:=p) (m:=m) v i)
    (ladder (p:=p) (m:=m) w j)
  rw [h'.casimir,h.casimir] at he
  simp only [inner_smul_left,inner_smul_right,smul_eq_mul,map_mul,map_add,map_natCast,
    map_ofNat] at he
  exact (mul_eq_zero.mp (show (((K:ℂ)*((K:ℂ)+2))-((J:ℂ)*((J:ℂ)+2)))*_ =0 by
    rw [sub_mul,he,sub_self])).resolve_left
      (sub_ne_zero.mpr (casimir_eigenvalues_distinct K J (Ne.symm hne)))

end FQHEResearch.Exciton
