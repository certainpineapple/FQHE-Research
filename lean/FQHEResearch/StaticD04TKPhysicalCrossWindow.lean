import FQHEResearch.StaticD04TKBandFactor
import FQHEResearch.StaticD05FiveFixedCrossWindow
import FQHEResearch.StaticD05ActualInternalContact
import FQHEResearch.StaticD04TKSharpContact

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD07 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s : ℕ}

theorem exact_pair_band_cross {i j : Fin s} (hne : i≠j)
    {v : Axis s} (hv : dot v v=1) {b : ℝ}
    (hb : 1-(dot (pairFrameInv i j j) v)^2=b)
    {D n L d : ℕ} (hd : d≤D) (hL : L≤n) {g : P s}
    (hg : g.IsHomogeneous d) (hg₀ : lower v g=0) :
    ‖physicalPairWindow i j L (normalizedAxisPower v n*g)‖^2≤
      tau b D L n*‖g‖^2 := by
  let y : P s := C (((Real.sqrt (n.factorial:ℝ))⁻¹:ℝ):ℂ)*g
  let f := normalizedAxisPower v n*g
  have hy : y.IsHomogeneous d := by
    unfold y
    simpa only [zero_add] using (isHomogeneous_C (Fin s) _).mul hg
  have hy₀ : lower v y=0 := by simp [y,C_mul',map_smul,hg₀]
  have hf : f=linear v^n*y := by
    unfold f y normalizedAxisPower
    ring
  have hfdeg : f.IsHomogeneous (n+d) := by
    rw [hf]
    simpa only [one_mul,mul_one] using ((linear_grade v).pow n).mul hy
  have hchart : (pairChart i j f).IsHomogeneous (n+d) := orth_rotate_grade _ hfdeg
  let w := pairFrameInv i j j
  have hw : dot w w=1 := by
    unfold w
    rw [pair_frame_inv_orthonormal hne,if_pos rfl]
  have hnrm : ‖f‖^2=‖g‖^2 := normalized_axis_vacuum_norm_sq hv hg₀ n
  have hband (r : ℕ) (hr : r∈Finset.range (L+1)) :
      ‖slotBand j r (pairChart i j f)‖^2≤tauTerm b D n r*‖g‖^2 := by
    have hrn : r≤n := by have H:=Finset.mem_range.mp hr; omega
    obtain ⟨x,hx,hxdeg,hx₀⟩ := slot_band_factor (by omega : r≤n+d) hchart
    let Z := pairChartInv i j (slotBand j r (pairChart i j f))
    let X := pairChartInv i j x
    have hZ : Z=linear w^r*X := by
      change pairChartInv i j _=_
      rw [hx,map_mul,map_pow]
      simp only [pairChartInv,orthRotate_X,w,X]
    have hXdeg : X.IsHomogeneous (n+d-r) := orth_rotate_grade _ hxdeg
    have hX₀ : lower w X=0 := by
      change lower (pairFrameInv i j j) (orthRotate (pairFrameInv i j) x)=0
      rw [lower_orthRotate _ (pair_frame_inv_orthonormal hne) j,hx₀,map_zero]
    have hZnorm : ‖Z‖=‖slotBand j r (pairChart i j f)‖ := by
      exact fischer_norm_orthRotate _ (pair_frame_inv_orthonormal hne) _
    have hin : ⟪Z,f⟫_ℂ=⟪Z,Z⟫_ℂ := by
      calc
        _ = ⟪pairChart i j Z,pairChart i j f⟫_ℂ :=
          (fischer_inner_orthRotate _ (pair_frame_orthonormal hne) Z f).symm
        _ = ⟪pairChart i j Z,pairChart i j Z⟫_ℂ := by
          simp only [Z,pair_chart_right_inverse hne,slot_band_inner_self]
        _ = _ := fischer_inner_orthRotate _ (pair_frame_orthonormal hne) Z Z
    have H := crossing hw hv hb hd hrn hXdeg hy hX₀ hy₀
    rw [← hZ,← hf,hin,inner_self_eq_norm_sq_to_K,norm_pow] at H
    change (‖((‖Z‖:ℝ):ℂ)‖^2)^2≤tauTerm b D n r*‖Z‖^2*‖f‖^2 at H
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg Z),hnrm] at H
    rw [← hZnorm]
    by_cases hz : ‖Z‖=0
    · rw [hz,zero_pow (by decide : 2≠0)]
      have hbn : 0≤b := (dot_pos (v-dot w v • w)).trans_eq
        ((transverse_square v w hw hv).trans hb)
      exact mul_nonneg (tauTerm_nonneg hbn) (sq_nonneg _)
    · have hz' : 0<‖Z‖^2 := sq_pos_of_ne_zero hz
      apply (le_of_mul_le_mul_left _ hz')
      calc
        ‖Z‖^2*‖Z‖^2=(‖Z‖^2)^2 := by ring
        _≤tauTerm b D n r*‖Z‖^2*‖g‖^2 := H
        _=‖Z‖^2*(tauTerm b D n r*‖g‖^2) := by ring
  change ‖physicalPairWindow i j L f‖^2≤_
  rw [physical_pair_window_norm hne,← slot_band_sum_norm]
  exact (Finset.sum_le_sum hband).trans_eq (by rw [tau,Finset.sum_mul])

theorem five_tk_cross_contact {A : Finset (Fin 5)} (hA : A.card=3)
    {i j : Fin 5} (hne : i≠j) (hcross : ¬(i∈A ↔ j∈A))
    {n : ℕ} (hn : 4≤n) {G : Wave 5}
    (hG : G∈Lifts 4 (fiveLocalInput A 1)) (hV : ∀ b,lower (fiveAxis A) (G b)=0) :
    contact i j 2 (factorWave (normalizedAxisPower (fiveAxis A) n) G)≤
      (9/2:ℝ)*tau (7/12:ℝ) 9 4 n*waveFischerMass G := by
  have hb : 1-(dot (pairFrameInv i j j) (fiveAxis A))^2=(7/12:ℝ) := by
    have he : dot (pairFrameInv i j j) (fiveAxis A)=pairAxisImage i j (fiveAxis A) j := by
      rw [pair_axis_image_rel hne]
      have hdot (k : Fin 5) : (∑ x : Fin 5,
          (pairRoot*(if x=k then 1 else 0))*fiveAxis A x)=pairRoot*fiveAxis A k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro x _ hx
          simp [hx]
        · simp
      simp only [pairFrameInv,if_neg hne.symm,if_pos rfl,if_true,dot,pairUnit,Pi.smul_apply,Pi.sub_apply,
        smul_eq_mul,mul_sub,sub_mul,Finset.sum_sub_distrib]
      rw [hdot j,hdot i]
    rw [he,five_cross_slot_sigma_any hne hcross]
    norm_num
  refine (tk_sharp_contact_window hne _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold waveFischerMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _=>?_
  have hbars : bars w≤5 := by unfold bars; exact (Finset.sum_le_sum fun i _=>show (if w i then 1 else 0)≤1 by split_ifs <;> omega).trans_eq (by simp)
  exact exact_pair_band_cross hne (five_axis_unit hA) hb (by omega : 4+bars w≤9)
    hn (hG.2 w).grade (hV w)

end
end FQHEResearch.StaticD05
