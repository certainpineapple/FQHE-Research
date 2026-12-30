import FQHEResearch.StaticD02Levels

/-! The lower and upper levels have dimensions m+1 and m+3 in the D.1 inner product. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Submodule Module

def lower (m : ℕ) : Submodule ℂ (OneBody m) :=
  span ℂ (Set.range fun k : Fin (m+1) => oneBody m (lowerColumn k))

theorem lower_orthogonal (m : ℕ) : (lower m)ᗮ = ker (overlap 0 1 m) := by
  ext x
  rw [mem_orthogonal, mem_ker]
  constructor
  · intro h
    funext r
    have he := h (oneBody m (lowerColumn (r 0))) (subset_span ⟨r 0,rfl⟩)
    change @inner ℂ _ _ (oneBody m (lowerColumn (r 0))).val x.val = 0 at he
    have hr : (fun _ : Fin 1 => r 0) = r := funext fun i =>
      congrArg r (Subsingleton.elim 0 i)
    rw [lower_wave, hr] at he
    exact he
  · intro h y hy
    unfold lower at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k,rfl⟩ := hz
      change @inner ℂ _ _ (oneBody m (lowerColumn k)).val x.val = 0
      rw [lower_wave]
      exact congrFun h (fun _ => k)
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, zero_add]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]

theorem lower_eq (m : ℕ) : lower m = lowest 0 1 m := by
  rw [lowest, ← lower_orthogonal, orthogonal_orthogonal]

theorem lower_rank (m : ℕ) : finrank ℂ (lower m) = m+1 := by
  rw [lower, finrank_span_eq_card (lower_independent m), Fintype.card_fin]

theorem upper_rank (m : ℕ) : finrank ℂ (lower m)ᗮ = m+3 := by
  have h := (lower m).finrank_add_finrank_orthogonal
  rw [lower_rank, ← (oneBody m).finrank_eq] at h
  simp [finrank_pi_fintype, Label, Fintype.card_prod] at h
  omega

abbrev Level (m : ℕ) := Fin (m+1) ⊕ Fin (m+3)

def levelBasis (m : ℕ) : Basis (Level m) ℂ (OneBody m) :=
  ((finBasisOfFinrankEq ℂ _ (lower_rank m)).prod
    (finBasisOfFinrankEq ℂ _ (upper_rank m))).map
      ((lower m).prodEquivOfIsCompl _ isCompl_orthogonal_of_completeSpace)

section
variable {V I J : Type*} [AddCommGroup V] [Module ℂ V]
  {L U : Submodule ℂ V} (b : Basis I ℂ L) (c : Basis J ℂ U) (h : IsCompl L U)

theorem split_lower (i : I) :
    ((b.prod c).map (L.prodEquivOfIsCompl U h)) (.inl i) ∈ L := by
  rw [Basis.map_apply, coe_prodEquivOfIsCompl', Basis.prod_apply_inl_snd, coe_zero, add_zero]
  exact Subtype.prop _

theorem split_upper (i : J) :
    ((b.prod c).map (L.prodEquivOfIsCompl U h)) (.inr i) ∈ U := by
  rw [Basis.map_apply, coe_prodEquivOfIsCompl', Basis.prod_apply_inr_fst, coe_zero, zero_add]
  exact Subtype.prop _

end

theorem level_lower (k : Fin (m+1)) : levelBasis m (.inl k) ∈ lowest 0 1 m := by
  rw [← lower_eq]
  exact split_lower (finBasisOfFinrankEq ℂ _ (lower_rank m))
    (finBasisOfFinrankEq ℂ _ (upper_rank m)) isCompl_orthogonal_of_completeSpace k

theorem level_upper (k : Fin (m+3)) : levelBasis m (.inr k) ∈ (lowest 0 1 m)ᗮ := by
  rw [← lower_eq]
  exact split_upper (finBasisOfFinrankEq ℂ _ (lower_rank m))
    (finBasisOfFinrankEq ℂ _ (upper_rank m)) isCompl_orthogonal_of_completeSpace k

end
end FQHEResearch.StaticD02
