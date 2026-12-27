import FQHEResearch.JainA05RankStabilityInversions

/-! Paper I, §11. The shuffle sign is the product of the two
sector signs, the signed complement, and one layout constant. -/

open Equiv Equiv.Perm
namespace FQHEResearch.JainA05RankStability.Exterior

variable {m u v : ℕ}

private theorem orientation_split (T : BlockRows m u) :
    orientation T.val = orientation (Finset.univ : Finset (Fin u)) *
      ∏ i : Fin u, insertion (inside T i) T.valᶜ := by
  have hT : Finset.univ.map (inside T).toEmbedding = T.val :=
    Finset.map_orderEmbOfFin_univ _ T.property
  have he (i) : insertion (inside T i) T.val = insertion i Finset.univ := by
    rw [← hT]
    exact insertion_map (f := (inside T).toEmbedding) (inside T).strictMono i _
  rw [orientation, orientation, ← Finset.prod_mul_distrib]
  nth_rewrite 1 [← hT]
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← he]
  have hd : instDecidableEqFin m = (fun a b => LinearOrder.toDecidableEq a b) :=
    Subsingleton.elim _ _
  simp only [hd]
  exact (insertion_compl (inside T i) T.val).symm

noncomputable def layoutPhase (e : Layout m u v) : ℂ :=
  orientation (Finset.univ : Finset (Fin u)) * parity (e.trans (front (layout_size e)).symm)

theorem layoutPhase_ne (e : Layout m u v) : layoutPhase e ≠ 0 := by
  apply mul_ne_zero _ (parity_ne_zero _)
  intro h
  have h1 := orientation_sq (Finset.univ : Finset (Fin u))
  rw [h,zero_mul] at h1
  exact zero_ne_one h1

theorem parity_grouping (e : Layout m u v) (T : BlockRows m u) :
    parity (e.trans (orderBlocks e T)) = layoutPhase e * orientation T.val := by
  let e₀ := front (layout_size e)
  have he : e.trans (orderBlocks e T) = (e₀.trans (orderBlocks e T)) * (e.trans e₀.symm) := by
    ext i
    simp
  rw [he, parity_mul, ordered_parity e T (layout_size e), layoutPhase, orientation_split]
  let a := orientation (Finset.univ : Finset (Fin u))
  have ha : a*a = 1 := orientation_sq _
  rw [mul_mul_mul_comm a _ a, ha, one_mul, mul_comm]

theorem parity_joined (e : Layout m u v) (T : BlockRows m u)
    (α : Perm (Fin u)) (β : Perm (Fin v)) :
    parity (joined e (T,α,β)) = layoutPhase e * orientation T.val * parity α * parity β := by
  have he : joined e (T,α,β) =
      (e.trans (orderBlocks e T)) * e.symm.permCongr (Equiv.Perm.sumCongr β α) := by
    ext i
    simp [joined, Equiv.permCongr_apply]
  rw [he, parity_mul, parity_grouping]
  simp only [parity, sign_permCongr, sign_sumCongr, Units.val_mul, Int.cast_mul]
  ring

end FQHEResearch.JainA05RankStability.Exterior
