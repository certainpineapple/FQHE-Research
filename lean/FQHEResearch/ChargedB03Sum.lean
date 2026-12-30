import FQHEResearch.ChargedB03Spin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Orthogonal addition of physical multiplets at different spins. -/

namespace FQHEResearch.SingleHole
open Exciton JainA02PhysicalHilbert

variable {q M J K L : ℕ} {x y z : H q M}

theorem Peak.orth (hx : Peak J x) (hy : Peak K y) (h : J ≠ K) :
    branch K y ≤ (branch J x)ᗮ := by
  rw [branch,Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_orthogonal]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact hx.orthogonal hy _ _ (Or.inl h)
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left,hu,hv,add_zero]
  | smul b v _ ih => rw [inner_smul_left,ih,mul_zero]

theorem add_orth {A B : Submodule ℂ (H q M)} (h : B ≤ Aᗮ) :
    Module.finrank ℂ (A ⊔ B : Submodule ℂ (H q M)) =
      Module.finrank ℂ A + Module.finrank ℂ B := by
  have hd : Disjoint A B := A.orthogonal_disjoint.mono_right h
  have he := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hd.eq_bot,finrank_bot,add_zero] at he
  exact he

theorem Peak.triple (hx : Peak J x) (hy : Peak K y) (hz : Peak L z)
    (hxy : J ≠ K) (hxz : J ≠ L) (hyz : K ≠ L) :
    Module.finrank ℂ (branch J x ⊔ branch K y ⊔ branch L z : Submodule ℂ (H q M)) =
      J+1 + (K+1) + (L+1) := by
  have ho : branch L z ≤ (branch J x ⊔ branch K y)ᗮ := by
    intro a ha
    rw [Submodule.mem_orthogonal]
    intro b hb
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hb
    rw [inner_add_left,(Submodule.mem_orthogonal _ _).mp (hx.orth hz hxz ha) _ hu,
      (Submodule.mem_orthogonal _ _).mp (hy.orth hz hyz ha) _ hv,add_zero]
  rw [add_orth ho,add_orth (hx.orth hy hxy),hx.dimension,hy.dimension,hz.dimension]

end FQHEResearch.SingleHole
