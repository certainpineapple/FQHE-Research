import FQHEResearch.JainA05RankStabilityShuffle

/-! Paper I, §11. Inversions of the ordered two-block permutation
give exactly the cross-block signs. -/

open Equiv Equiv.Perm
namespace FQHEResearch.JainA05RankStability.Exterior

variable {m u v : ℕ}

noncomputable def parity (σ : Perm (Fin m)) : ℂ := ((sign σ : ℤ) : ℂ)

theorem parity_ne_zero (σ : Perm (Fin m)) : parity σ ≠ 0 :=
  Int.cast_ne_zero.mpr (Units.ne_zero _)

theorem parity_mul (σ τ : Perm (Fin m)) : parity (σ * τ) = parity σ * parity τ := by
  rw [parity, parity, parity, map_mul, Units.val_mul, Int.cast_mul]

noncomputable def invFactor (σ : Perm (Fin m)) (i j : Fin m) : ℂ :=
  if i < j then (if σ j < σ i then -1 else 1) else 1

theorem parity_inv (σ : Perm (Fin m)) :
    parity σ = ∏ i, ∏ j, invFactor σ i j := by
  rw [parity, sign_eq_prod_prod_Ioi]
  simp only [Units.coe_prod, Int.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show Finset.Ioi i = Finset.univ.filter (i < ·) by ext j; simp, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have hn := σ.injective.ne hij.ne
    rcases lt_or_gt_of_ne hn with h | h
    · simp [invFactor, hij, h, not_lt.mpr h.le]
    · simp [invFactor, hij, h, not_lt.mpr h.le]
  · simp [invFactor, hij]

def front (h : u+v = m) : Layout m u v :=
  (finSumFinEquiv.trans (finCongr h)).symm.trans (Equiv.sumComm _ _)

private theorem prod_blocks (H : Fin (u+v) → ℂ) :
    ∏ i, H i = (∏ i : Fin u, H (Fin.castAdd v i)) * (∏ j : Fin v, H (Fin.natAdd u j)) := by
  rw [← Equiv.prod_comp (finSumFinEquiv : Fin u ⊕ Fin v ≃ Fin (u+v)) H,
    Fintype.prod_sum_type]
  rfl

theorem ordered_parity (e : Layout m u v) (T : BlockRows m u) (h : u+v = m) :
    parity ((front h).trans (orderBlocks e T)) =
      ∏ i : Fin u, insertion (inside T i) T.valᶜ := by
  subst m
  let σ := (front (rfl : u+v = u+v)).trans (orderBlocks e T)
  have hi (i : Fin u) : σ (Fin.castAdd v i) = inside T i := by
    change orderBlocks e T ((Equiv.sumComm _ _) (finSumFinEquiv.symm (Fin.castAdd v i))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  have ho (j : Fin v) : σ (Fin.natAdd u j) = outside e T j := by
    change orderBlocks e T ((Equiv.sumComm _ _) (finSumFinEquiv.symm (Fin.natAdd u j))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl
  have h₁ (i j : Fin u) : invFactor σ (Fin.castAdd v i) (Fin.castAdd v j) = 1 := by
    simp only [invFactor, hi, OrderEmbedding.lt_iff_lt,
      show Fin.castAdd v i < Fin.castAdd v j ↔ i < j from Iff.rfl]
    split_ifs <;> first | rfl | omega
  have h₂ (i j : Fin v) : invFactor σ (Fin.natAdd u i) (Fin.natAdd u j) = 1 := by
    simp only [invFactor, ho, OrderEmbedding.lt_iff_lt,
      show Fin.natAdd u i < Fin.natAdd u j ↔ i < j from Nat.add_lt_add_iff_left]
    split_ifs <;> first | rfl | omega
  have h₃ (i : Fin u) (j : Fin v) : invFactor σ (Fin.natAdd u j) (Fin.castAdd v i) = 1 := by
    rw [invFactor, if_neg (show ¬Fin.natAdd u j < Fin.castAdd v i by
      change ¬ u + j.val < i.val
      omega)]
  have h₄ (i : Fin u) (j : Fin v) : invFactor σ (Fin.castAdd v i) (Fin.natAdd u j) =
      if outside e T j < inside T i then -1 else 1 := by
    rw [invFactor, hi, ho, if_pos (show Fin.castAdd v i < Fin.natAdd u j by
      change i.val < u + j.val
      omega)]
  rw [parity_inv σ, prod_blocks]
  simp only [prod_blocks (u:=u) (v:=v), h₁, h₂, h₃, h₄, Finset.prod_const_one,
    one_mul, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [insertion_formula]
  have he : Finset.univ.map (outside e T).toEmbedding = T.valᶜ :=
    Finset.map_orderEmbOfFin_univ T.valᶜ _
  rw [← he, Finset.prod_map]
  rfl

end FQHEResearch.JainA05RankStability.Exterior
