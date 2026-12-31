import FQHEResearch.ChargedF05Modified
import FQHEResearch.ChargedF05Vanish
import FQHEResearch.ChargedF05Tables

/-! Normalization of every table used in the marker recursion. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows JainA05PairJet JainA05LocalOrders JainA05LocalKernel JainA05RowPermutation

variable {k j n p : ℕ}

def normalized (p n : ℕ) : Submodule ℂ (V n) where
  carrier := {F | ∃ G, Sym G ∧ F = base p n * G}
  zero_mem' := ⟨0,fun _ => map_zero _,by rw [mul_zero]⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,fun σ => by rw [map_add,hf σ,hg σ],(mul_add _ _ _).symm⟩
  smul_mem' := by
    rintro a _ ⟨f,hf,rfl⟩
    exact ⟨a • f,fun σ => by rw [map_smul,hf σ],(mul_smul_comm _ _ _).symm⟩

theorem no_pair_normal (hp : 1 ≤ p) (r : Fin (n+2) → Row)
    (hr : ∀ w, collinear p w r) :
    localDet p r ∈ normalized p (n+2) := by
  obtain ⟨F,he,hF⟩ := K_division hp (U_le_K _ _ hp (localDet_mem p r))
  rw [← charged_eq_Delta] at he
  have hz (w : ℂ) : chargedPairSpecialize n w F = 0 := by
    have h := collinear_zero hp w r (hr w)
    rw [he,chargedVandermonde_power_two_heads (p-1) n,mul_assoc,divided_jet,map_mul,
      chargedPowerPairSpecialize_spectator] at h
    have ht : (∏ i : Fin n, (X i-C w : V n)^(2*(p-1))) ≠ 0 := by
      rw [Finset.prod_pow]
      exact pow_ne_zero _ (pinned_ne _ _)
    have hf : ((p-1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [smul_eq_zero,or_iff_right hf] at h
    apply (mul_eq_zero.mp h).resolve_left
    apply mul_ne_zero <;> first | exact ht | exact pow_ne_zero _ (delta_ne _)
  obtain ⟨T,hT,eq⟩ := symmetric_square hF.sym hz
  exact ⟨T,hT,by rw [he,eq,← mul_assoc,← pow_add,show p-1+2 = p+1 by omega,base]⟩

theorem raw_normal (hp : 1 ≤ p) (W N : Uni) (F : V (n+2)) (hF : Sym F) :
    raw p W N F ∈ normalized p (n+2) := by
  have h : chargedVandermonde * F ∈ (normalized p (n+2)).comap
      (bridge p W N (chargedVandermonde^p)) := by
    refine BBlock_span ?_ F hF
    intro g
    rw [Submodule.mem_comap,modified_det]
    exact no_pair_normal hp _ (fun w => modified_collinear _ _ _ _ _)
  rw [Submodule.mem_comap] at h
  rw [raw_formula]
  change rename (chargedDoubleDiag (n+2)) (chargedPowerResidueRows 1 (c p) W N 1 _
    (rename (fun i => chargedDoubleSlot (n+2) i 0) (chargedVandermonde * F) *
      rename (fun i => chargedDoubleSlot (n+2) i 1) chargedVandermonde ^ p)) ∈ _
  rw [← map_pow]
  exact h

theorem all_normal (hp : 1 ≤ p) (q : Chart k j) : Normal p (n+2) q := by
  intro t
  change run p (n+2) t q ∈ normalized p (n+2)
  induction t with
  | row F G =>
    obtain ⟨T,hT,he⟩ := raw_normal (n:=n) hp (W q) (N q p) (realize q _ F) (symmetry _ _)
    refine ⟨T * realize q _ G,fun σ => by rw [map_mul,hT σ,symmetry],?_⟩
    rw [run,atom,he,mul_assoc]
  | add s t h g => exact (normalized _ _).add_mem h g
  | scale a t h =>
    rw [run,← smul_eq_C_mul]
    exact (normalized _ _).smul_mem a h

end FQHEResearch.OrbitalWindow.Mark
