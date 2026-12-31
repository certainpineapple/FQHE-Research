import FQHEResearch.StaticD05RelabelContactCovariance

/-! Orientation of an unordered physical edge is immaterial. The
mixed and anti rows pick up the correct sign and the orthonormal
center is placed at the other labelled slot. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

theorem swap_setPair {i j : Fin s} (hne : i≠j) (b : Pattern s) (c d : Bool) :
    setPair j i b c d=setPair i j b d c := by
  funext k
  simp only [setPair,Function.update_apply]
  by_cases hi : k=i
  · subst k; simp [hne]
  · by_cases hj : k=j
    · subst k; simp [hne.symm]
    · simp [hi,hj]

theorem swap_pair_diff (i j : Fin s) (f : P s) :
    pairDiff j i f= -pairDiff i j f := by
  simp only [pair_diff_apply,neg_sub]

theorem swap_center_read {i j : Fin s} (hne : i≠j) (f : P s) :
    pairCenterRead j i f=rename (Equiv.swap i j) (pairCenterRead i j f) := by
  have H : centerHom j i=(rename (Equiv.swap i j)).toRingHom.comp (centerHom i j) := by
    apply ringHom_ext
    · intro c; simp [RingHom.comp_apply]
    · intro k
      change centerHom j i (X k)=rename (Equiv.swap i j) (centerHom i j (X k))
      by_cases hi : k=i
      · subst k
        rw [centerHom_Xj hne.symm,centerHom_Xi hne,map_mul,rename_C,rename_X]
        simp
      · by_cases hj : k=j
        · subst k
          rw [centerHom_Xi hne.symm,centerHom_Xj hne,map_mul,rename_C,rename_X]
          simp
        · rw [centerHom_X_other hj hi,centerHom_X_other hi hj,rename_X,
            Equiv.swap_apply_of_ne_of_ne hi hj]
  exact DFunLike.congr_fun H f

theorem swap_actual_pair_row_norm {p : ℕ} (hp : p=1 ∨ p=2)
    {i j : Fin s} (hne : i≠j) (F : Wave s) (b : Pattern s) (k : Fin 4) :
    ‖actualPairRow p j i F b k‖=‖actualPairRow p i j F b k‖ := by
  have hm : pairMix j i F b= -pairMix i j F b := by
    simp only [pairMix,swap_setPair hne,neg_sub]
  have hs : pairPlus j i F b=pairPlus i j F b := by
    simp only [pairPlus,swap_setPair hne,add_comm]
  have hd : pairDouble j i F b=pairDouble i j F b := by
    simp only [pairDouble,swap_setPair hne]
  have ha : pairAnti j i F b= -pairAnti i j F b := by
    simp only [pairAnti,hm,hd,swap_pair_diff i j,neg_add_rev] <;> ring
  have hg : pairGround j i F b=pairGround i j F b := by
    simp only [pairGround,swap_setPair hne,hm,hd,swap_pair_diff i j,map_neg,neg_neg]
  have hz (f : P s) : pairCenterRead i j (-f)= -pairCenterRead i j f := by
    simp [pairCenterRead]
  rcases hp with rfl|rfl <;> fin_cases k <;>
    simp [actualPairRow,hm,hs,hd,ha,hg,pairJetDerive,swap_pair_diff i j,swap_center_read hne,
      relabel_fischer_norm,hz]

theorem swap_weighted_pair_row_norm {p : ℕ} (hp : p=1 ∨ p=2)
    {i j : Fin s} (hne : i≠j) (F : Wave s) (z : Pattern s × Fin 4) :
    ‖weightedPairRow p j i F z‖=‖weightedPairRow p i j F z‖ := by
  by_cases h : z.1 i=false ∧ z.1 j=false
  · have hr : z.1 j=false ∧ z.1 i=false := ⟨h.2,h.1⟩
    simp only [weightedPairRow,if_pos h,if_pos hr,C_mul',norm_smul,swap_actual_pair_row_norm hp hne]
  · have hr : ¬(z.1 j=false ∧ z.1 i=false) := fun he=>h ⟨he.2,he.1⟩
    simp only [weightedPairRow,if_neg h,if_neg hr]

theorem swap_actual_contact {p : ℕ} (hp : p=1 ∨ p=2)
    {i j : Fin s} (hne : i≠j) (F : Wave s) :
    contact j i p F=contact i j p F := by
  rw [contact_weighted_mass hp hne.symm,contact_weighted_mass hp hne]
  simp only [Four.mass,swap_weighted_pair_row_norm hp hne]

end
end FQHEResearch.StaticD05
