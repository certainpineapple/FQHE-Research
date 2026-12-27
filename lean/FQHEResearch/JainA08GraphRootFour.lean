import FQHEResearch.JainA08GraphRootFourSign

/-! Boundary graph coefficient for the unique n = 2 basis vector. -/

open MvPolynomial
set_option synthInstance.maxSize 512
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA08RootLabel

abbrev FourOrder := Equiv.Perm PairName × (PairName → Bool)

def pairOrder (p : Equiv.Perm PairName) : Equiv.Perm Four :=
  let e := Equiv.sumCongr p (Equiv.refl (Fin 0))
  Equiv.sumCongr e e

theorem pairOrder_slot (p : Equiv.Perm PairName) (v : Four) :
    slot (pairOrder p v) = p (slot v) := by
  rcases v with (s|i)|(s|i)
  all_goals first | rfl | exact Fin.elim0 i

def fourOrderMap (o : FourOrder) : Equiv.Perm Four :=
  (flips o.2).trans (pairOrder o.1)

theorem fourOrder_injective : Function.Injective fourOrderMap := by
  rintro ⟨p,a⟩ ⟨q,b⟩ he
  have hp : p = q := by
    apply Equiv.ext
    intro s
    have H := congrArg slot (DFunLike.congr_fun he (coreA s))
    simp only [fourOrderMap,Equiv.trans_apply,pairOrder_slot,flips_slot] at H
    exact H
  subst q
  have hab : a = b := flips_injective (cancel_perm he)
  rw [hab]

theorem fourOrder_coeff (o : FourOrder) : coeff pairPowers (fourTerm (fourOrderMap o)) = -1 := by
  rcases o with ⟨p,a⟩
  have H (v : Four) : pairNumber (slot ((fourOrderMap (p,a)).symm v)) =
      (p.symm.trans groupEquiv) (slot v) := by
    change pairNumber (slot (flips a (pairOrder p.symm v))) = _
    rw [flips_slot,pairOrder_slot]
    rfl
  unfold fourTerm
  simp only [H]
  exact four_initial _

theorem fourOrder_surj (π : Equiv.Perm Four) (hc : coeff pairPowers (fourTerm π) ≠ 0) :
    ∃ o, fourOrderMap o = π := by
  have hp := four_paired hc
  let p : Equiv.Perm PairName := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hp.inj)
  have hs (v : Four) : slot (π v) = p (slot v) := by
    rcases v with (s|i)|(s|i)
    · rfl
    · exact Fin.elim0 i
    · exact (hp.slots s).symm
    · exact Fin.elim0 i
  have ht (v : Four) : slot ((π.trans (pairOrder p).symm) v) = slot v := by
    change slot (pairOrder p.symm (π v)) = _
    rw [pairOrder_slot,hs,Equiv.symm_apply_apply]
  obtain ⟨b,hb⟩ := flips_of_fixed ht (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  exact ⟨(p,b),restore_perm hb⟩

theorem four_sum (e : Four ≃ Fin 4) :
    coeff pairPowers (rename twoGroups (G (N := 3) e)) = -8 := by
  have he : rename twoGroups (G (N := 3) e) =
      ∑ π : Equiv.Perm Four, fourTerm π := by
    rw [G,map_sum,← (labelling fourSeats e).sum_comp]
    apply Finset.sum_congr rfl
    intro σ _
    have H (v : Four) : twoGroups ((e.trans σ) v) =
        pairNumber (slot ((labelling fourSeats e σ).symm v)) := by
      have ht := twoGroups_fourSeats (fourSeats.symm ((e.trans σ) v))
      rw [Equiv.apply_symm_apply] at ht
      exact ht
    simp only [term,fourTerm,raw,map_prod,map_pow,map_sub,rename_X,H]
  rw [he,coeff_sum]
  have hc := count_terms (fun π => coeff pairPowers (fourTerm π)) (-1)
    fourOrderMap fourOrder_injective fourOrder_coeff fourOrder_surj
  rw [hc]
  simp only [FourOrder,Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,
    Fintype.card_bool, card_slot]
  norm_num [Nat.factorial]

theorem graph_root_four {N : ℕ} (hN : N+1 = 2*2) (p : ℕ) (hp : 1 ≤ p)
    (i : Layers 2) : coeff (rootLabel hN p) (graph hN p i) = -8 := by
  obtain rfl : N = 3 := by omega
  rw [graph_root_reduce hN le_rfl p hp,← four_fusion (residual_supported hN le_rfl i)]
  have H (a b : ℕ) (e : Vertex a b ≃ Fin 4) (ha : a = 0) (hb : b = 1) :
      coeff pairPowers (rename twoGroups (G (N := 3) e)) = -8 := by
    subst a b
    exact four_sum e
  have hi := i.isLt
  exact H _ _ (frame hN i) (by omega) (by have := row_size i; omega)

end FQHEResearch.JainA08Graph
