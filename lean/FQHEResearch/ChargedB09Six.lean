import FQHEResearch.ChargedB09Low

/-! The signed spin-two contact is the actual six-body projector
condition at spectator powers 16 and 17, in the original normalization. -/

open MvPolynomial
namespace FQHEResearch.ChargedB09.Electronic
open JainA02RelativeIdeal JainA02FluxBasis JainA02GlobalRaise JainA02OriginalSinglet
open JainA05LocalKernel ChargedB06

def spectators : Fin 2 → ℤ := ![16,17]

set_option maxRecDepth 4096 in
theorem observe_zero {v : P 7} (hv : v ∈ full) (hr : globalRaise v = 0)
    (he : globalEuler v = C (66:ℂ)*v) :
    ChargedB06.observe 2 0 1 v spectators = 0 := by
  obtain ⟨hk,hf,hq⟩ := ManyHoles.zeroMode_iff.mp hv
  let w : FluxSpace 7 17 := ⟨v,hf⟩
  have hg : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → 0 < (fun _ : ℕ => (1:ℝ)) j :=
    fun _ _ _ => zero_lt_one
  have hm := (K_physical 2 _ hg w).mp hk
  have hd : globalEuler v = C (↑(shift 7 2)+(38:ℂ))*v := by
    rw [show shift 7 2 = 28 from rfl,he]
    norm_num
  obtain ⟨u,hu,hu'⟩ := (H0_iff_leading (f:=10) (n:=7) (p:=2) (D:=38)
    (by decide) (by decide) (fun _ => 1) hg ⟨v,hf⟩).mp ⟨hm.1,hm.2,hr,by
      rw [show ((38:ℕ):ℂ) = 38 by norm_num]; exact hd⟩
  have hl := (hu.all_Q (r:=1) w hu').mp hq
  have ho := (observe_all (r:=1) (n:=2) w (by decide)).mpr hl spectators
  norm_num at ho
  exact ho

theorem corner {a b : ℤ} {p : Probe}
    (ht : ∀ i : Fin 8, target 1 a b spectators i = (powers p i : ℤ)) (v : P 7) :
    cornerAt v 1 spectators a b = MvPolynomial.coeff
      (Finsupp.equivFunOnFinite.symm (powers p)) v := by
  rw [cornerAt,funext ht]
  exact sample_nat v _

noncomputable def point (v : P 7) (p : Probe) :=
  MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (powers p)) v

theorem six_zero {v : P 7} (hv : v ∈ full) (hr : globalRaise v = 0)
    (he : globalEuler v = C (66:ℂ)*v) :
    49 * point v L2.e26 + 283 * point v L2.e27 - 20 * point v L2.e28 = 0 := by
  have h := observe_zero hv hr he
  unfold ChargedB06.observe at h
  dsimp only at h
  rw [corner (a:=1) (b:=1) (p:=L2.e26) (by decide +kernel),
    corner (a:=0) (b:=1) (p:=L2.e27) (by decide +kernel),
    corner (a:=0) (b:=0) (p:=L2.e28) (by decide +kernel)] at h
  norm_num at h
  exact h

end FQHEResearch.ChargedB09.Electronic
