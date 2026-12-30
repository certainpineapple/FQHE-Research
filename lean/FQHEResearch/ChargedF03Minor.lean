import FQHEResearch.ChargedF03Occupied

/-! A left inverse on the lower-filled Slater determinants before projection. -/

namespace FQHEResearch.ManyHoles
open scoped BigOperators

variable {d b N : ℕ}

noncomputable def rows (e : Fin N ≃ Fin d ⊕ Fin b) (S : chargedB02HighIndex b (d+2)) :
    Matrix (Fin N) (Label d) ℂ := fun i => row (occupied e S i)

noncomputable def test (e : Fin N ≃ Fin d ⊕ Fin b) (S : chargedB02HighIndex b (d+2)) :
    Matrix (Label d) (Fin N) ℂ := fun r j => dual (occupied e S j) r

theorem rows_test (e : Fin N ≃ Fin d ⊕ Fin b) (S T : chargedB02HighIndex b (d+2)) :
    (rows e S * test e T).det = if S = T then 1 else 0 := by
  classical
  have entry (i j : Fin N) :
      (rows e S * test e T) i j = if occupied e S i = occupied e T j then 1 else 0 :=
    row_dual _ _
  by_cases h : S = T
  · subst T
    have hid : rows e S * test e S = 1 := by
      ext i j
      simp only [entry,Matrix.one_apply,(occupied_injective e S).eq_iff]
    rw [hid,Matrix.det_one,if_pos rfl]
  · rw [if_neg h]
    have ht : ¬ T.val ⊆ S.val := by
      intro hTS
      apply h
      apply Subtype.ext
      exact (Finset.eq_of_subset_of_card_le hTS
        (by rw [(Finset.mem_powersetCard.mp S.property).2,
          (Finset.mem_powersetCard.mp T.property).2])).symm
    obtain ⟨t,hT,hS⟩ := Finset.not_subset.mp ht
    obtain ⟨j,hj⟩ := (high_mem e T t).mpr hT
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    rw [entry,hj,if_neg]
    exact fun he => hS ((high_mem e S t).mp ⟨i,he⟩)

noncomputable def read (e : Fin N ≃ Fin d ⊕ Fin b)
    (T : chargedB02HighIndex b (d+2)) :
    ((Fin N → Label d) → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ r, f r * ∏ i, test e T (r i) i
  map_add' _ _ := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum,RingHom.id_apply]

theorem read_rows (e : Fin N ≃ Fin d ⊕ Fin b) (S T : chargedB02HighIndex b (d+2)) :
    read e T (chargedWedgeTensor (rows e S)) = if S = T then 1 else 0 :=
  (chargedWedgeTensor_det_mul _ (test e T)).trans (rows_test e S T)

end FQHEResearch.ManyHoles
