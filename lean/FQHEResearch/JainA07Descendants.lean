import FQHEResearch.JainA06Direction

/-! Paper I, Eqs. (93) and (101). Exact Gram matrix of the
unnormalized descendants of a physical direction. -/

open scoped ComplexConjugate
namespace FQHEResearch.JainA07
open JainA01HighestProjection JainA02AngularProjector JainA02LadderAlgebra
open JainA02PhysicalHilbert JainA02FluxEigen JainA02FluxOperators JainA06

variable {k M : ℕ} (q : Direction k M)

def spin2 := (k+1)*M - 2*q.m

noncomputable def Z : ℂ := @inner ℂ _ _ q.v q.v

theorem Z_ne (hq : q.v ≠ 0) : Z q ≠ 0 := fun hz => hq (inner_self_eq_zero.mp hz)

theorem spin_eq (hq : q.v ≠ 0) : spin2 q + 2*q.m = (k+1)*M := by
  obtain ⟨f,hf⟩ := (physicalEquiv k M).surjective q.v
  have hn : f ≠ 0 := by intro he; exact hq (by rw [← hf,he,(physicalEquiv k M).map_zero])
  have he := q.peak
  rw [← hf,peak_flux_iff] at he
  obtain ⟨j,hj⟩ := weight_natural Finset.univ f q.m hn he.1 he.2
  rw [weightAt,Finset.card_univ,Fintype.card_fin,sub_eq_iff_eq_add] at hj
  have hw : (k+1)*M = j + 2*q.m := by exact_mod_cast hj
  unfold spin2
  omega

theorem spin_weight :
    transport (zFlux Finset.univ) q.v = (spin2 q:ℂ) • q.v := by
  by_cases h : q.v = 0
  · rw [h,map_zero,smul_zero]
  have he : weightAt (N:=k) M Finset.univ q.m = (spin2 q:ℂ) := by
    rw [weightAt,Finset.card_univ,Fintype.card_fin,sub_eq_iff_eq_add]
    exact_mod_cast (spin_eq q h).symm
  rw [((peak_mem _ _ _).mp q.peak).2,he]

theorem raise_descendant (s : ℕ) :
    transport (raiseFlux Finset.univ) (descendant q (s+1)) =
      (((s:ℂ)+1)*((spin2 q:ℂ)-s)) • descendant q s :=
  descend_raise _ _ _ (transport_lie _ _ _ (actual_flux_lie Finset.univ)) q.v _
    ((peak_mem _ _ _).mp q.peak).1 (spin_weight q) s

theorem weight_descendant (s : ℕ) :
    transport (zFlux Finset.univ) (descendant q s) =
      ((spin2 q:ℂ)-2*(s:ℂ)) • descendant q s :=
  descend_weight _ _ _ (transport_lie _ _ _ (actual_flux_lie Finset.univ)) q.v _
    (spin_weight q) s

theorem descendant_orthogonal (s t : ℕ) (h : s ≠ t) :
    @inner ℂ _ _ (descendant q s) (descendant q t) = 0 := by
  have he := transport_z_adjoint Finset.univ (descendant q s) (descendant q t)
  rw [weight_descendant,weight_descendant,inner_smul_left,inner_smul_right] at he
  simp only [map_sub,map_mul,map_ofNat,map_natCast,smul_eq_mul] at he
  by_contra hn
  have hw := mul_right_cancel₀ hn he
  apply h
  have ht : (s:ℂ) = t := by linear_combination hw / 2
  exact_mod_cast ht

theorem descendant_step (s : ℕ) :
    @inner ℂ _ _ (descendant q (s+1)) (descendant q (s+1)) =
      ((s:ℂ)+1)*((spin2 q:ℂ)-s) * @inner ℂ _ _ (descendant q s) (descendant q s) := by
  have he := transport_raise_adjoint Finset.univ (descendant q s) (descendant q (s+1))
  rw [raise_descendant,inner_smul_right] at he
  exact he.symm

theorem descendant_zero {s : ℕ} (hs : spin2 q < s) : descendant q s = 0 := by
  induction s,hs using Nat.le_induction with
  | base =>
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [descendant_step,sub_self,mul_zero,zero_mul]
  | succ s _ ih =>
    change transport (lowerFlux Finset.univ) (descendant q s) = 0
    rw [ih,map_zero]

theorem descendant_square (s : ℕ) (hs : s ≤ spin2 q) :
    @inner ℂ _ _ (descendant q s) (descendant q s) =
      (s.factorial:ℂ)^2 * ((spin2 q).choose s:ℂ) * Z q := by
  induction s with
  | zero => simp [descendant,descent,Z]
  | succ s ih =>
    have hle : s ≤ spin2 q := by omega
    have hc := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_right_eq (spin2 q) s)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hle,Nat.cast_add,Nat.cast_one] at hc
    rw [descendant_step,ih hle,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    linear_combination -((s:ℂ)+1) * (s.factorial:ℂ)^2 * Z q * hc

end FQHEResearch.JainA07