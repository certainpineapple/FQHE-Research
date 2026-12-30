import FQHEResearch.JainA09PhysicalSlice
import FQHEResearch.JainA09First
import FQHEResearch.JainA05ProbeSpan
import FQHEResearch.JainA05Eigenspace

/-! Paper I, §27. Eq. (22) vanishes on the entire six-row space
at the first degree. Use the unrestricted slice lemma of §11 and
the actual closed-shell zero-mode theorem at a larger shell. -/

namespace FQHEResearch.JainA09Ell
open FQHEResearch
open JainA05RankStability.Exterior JainA05ProbeSpan JainA05Eigenspace
open JainA01OriginalLocalBinding JainA01OriginalHamiltonian JainA01EllBinding
open JainA01SpectatorTensor JainA01SpectatorLadders JainA01LocalRieszDirection
open JainA02RelativeIdeal JainA02PhysicalHilbert JainA02OriginalEq13 JainA02FluxBasis
open JainA09Profile JainA09Grade JainA09Rows JainA09First JainA09PhysicalSlice
open JainA05LocalKernel

variable {p k u : ℕ}

private theorem unit_weights : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → 0 < (1:ℝ) := fun _ _ _ => one_pos

theorem native_ell (hp : 1 ≤ p) (e : Split (N k) u 5) (d : Exp u) :
    ell p (coefficient e d (physicalNative k p)) = 0 := by
  let f := ZtoFlux k p ⟨physicalNative k p,native_mem k p hp⟩
  obtain ⟨hs,h0⟩ := (physical_kernel_iff_Z k p _ unit_weights f).mp (native_mem k p hp)
  have hh := (original_Eq31 k p hp _ 1 unit_weights one_pos f hs).mpr
    ⟨1,by rw [one_smul]; rfl⟩
  have hq := ((originalH_zero_iff p _ _ unit_weights one_pos _).mp hh).2
  have ht := (all_Q_iff_initial k p hp _ unit_weights f hs h0).mp hq
  exact read_ell e f (all_ell_frames _ (flipFrame e) f hs ht) d

theorem rows_ell (hp : 1 ≤ p) : L6 p ≤ LinearMap.ker (ell p) := by
  rw [six_rows hp]
  let k := (p+1)*6+(sixCut p+6-p*Nat.choose 6 2+1)+2
  let e : Split (N k) (2*k-1) 5 := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,count_eq]
    unfold k
    omega)
  exact vanish_grade (k:=k) hp e (sixCut p) (Nat.le_add_right k 3) _ (native_ell (k:=k) hp e)

theorem rows_allowed (hp : 1 ≤ p) : L6 p ≤ allowedSix p :=
  le_inf (six_profile hp) (rows_ell hp)

def wholeFrame : Fin 6 ≃ Fin 6 ⊕ Empty where
  toFun := Sum.inl
  invFun := Sum.elim id (fun x => nomatch x)
  left_inv _ := rfl
  right_inv x := by cases x with
    | inl _ => rfl
    | inr x => exact nomatch x

theorem whole_read {M : ℕ} (f : FluxSpace 5 M) (v : Empty → Fin (M+1)) :
    ellLocal p M (spectatorExtractH wholeFrame v (physicalEquiv _ _ f)) = ell p f.val := by
  have he : spectatorExtract wholeFrame v f = f := by
    apply coeffVector_injective
    funext a
    rw [spectatorExtract_coeff]
    rfl
  rw [spectatorExtractH_apply,he,ellLocal,LinearEquiv.symm_apply_apply]
  rfl

theorem cap_line (hp : 1 ≤ p) {f : P 5} (hf : f ∈ allowedSix p)
    (hc : f ∈ FluxSpace 5 (5*p+1)) : ∃ a : ℂ, f = a • physicalNative 0 p := by
  have hm : flux 0 p = 5*p+1 := by unfold flux; norm_num; omega
  let y : FluxSpace (N 0) (flux 0 p) := ⟨f,by rw [hm]; exact hc⟩
  obtain ⟨hs,h0⟩ := (K_physical p _ unit_weights y).mp hf.1.2
  apply (original_Eq31 0 p hp _ 1 unit_weights one_pos y hs).mp
  rw [originalH_zero_iff _ _ _ unit_weights one_pos]
  refine ⟨h0,(all_Q_iff_initial 0 p hp _ unit_weights y hs h0).mpr ?_⟩
  apply all_ell_frames wholeFrame _ y hs
  intro v
  rw [whole_read]
  exact hf.2

end FQHEResearch.JainA09Ell
