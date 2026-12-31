import FQHEResearch.ChargedB09PathSign
import FQHEResearch.ChargedB09PermPaths

namespace FQHEResearch.ChargedB09

theorem selectedRow_strictMono (k r : ℕ) (hlen : (occupied k r).length = 8) :
    StrictMono (selectedRow k r hlen) := by
  have hp : (occupied k r).Pairwise (· < ·) := by
    unfold occupied
    exact List.Pairwise.filter _ List.pairwise_lt_range
  intro i j hij
  have hi : i.val < (occupied k r).length := hlen.symm ▸ i.isLt
  have hj : j.val < (occupied k r).length := hlen.symm ▸ j.isLt
  exact List.pairwise_iff_getElem.mp hp i.val j.val hi hj hij

def tailReindexed (v : ThreePerm) : ThreePerm :=
  (tailReverse.trans v.1,tailReverse.trans v.2.1,tailReverse.trans v.2.2)

theorem permMasks_joined_sign {R : Fin 8 → ℕ} (hR : StrictMono R)
    (hb : ∀ i, R i < 22) (v : ThreePerm) :
    flips (K:=ℤ) (permMasks R v joinedIndices) =
      ((Equiv.Perm.sign v.1 : ℤ)) * ((Equiv.Perm.sign v.2.1 : ℤ)) *
        ((Equiv.Perm.sign v.2.2 : ℤ)) := by
  have he : permMasks R v joinedIndices =
      List.ofFn (tripleMask R (permAssignments (tailReindexed v))) := by
    rw [permMasks,joinedIndices_tailReverse,List.map_ofFn]
    rfl
  rw [he,flips_triplePerm hR hb]
  simp only [tailReindexed,tailReindex_sign]

theorem literalTripleLabel_nonzero_value (k : ℕ) (R : Fin 8 → ℕ)
    (v : ThreePerm) (e : Fin 8 → Fin 18) (i : Fin 8)
    (hn : literalRows k R (v.2.2 i) (Promotion.input (p:=2) (q:=7) (literalCopies v) i)
      (e i) ≠ 0) :
    ((literalTripleLabel k R v i).value : ℂ) =
      literalRows k R (v.2.2 i) (Promotion.input (p:=2) (q:=7) (literalCopies v) i)
        (e i) := by
  rw [literalTripleLabel_entry] at hn ⊢
  split at hn
  · rename_i h
    rw [if_pos h]
  · exact False.elim (hn rfl)

private theorem int_list_prod_ofFn {n : ℕ} (f : Fin n → ℤ) :
    (List.ofFn f).prod = ∏ i, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ,ih]

theorem permLabels_joined_values (k : ℕ) (R : Fin 8 → ℕ) (v : ThreePerm) :
    ((permLabels k R v joinedIndices).map TripleLabel.value).prod =
      ∏ i : Fin 8, (literalTripleLabel k R v i).value := by
  rw [permLabels,joinedIndices_tailReverse,List.map_ofFn,List.map_ofFn,int_list_prod_ofFn]
  exact Equiv.prod_comp tailReverse (fun i => (literalTripleLabel k R v i).value)

theorem literalCopies_sign (v : ThreePerm) :
    chargedPowerCopySign (literalCopies v) =
      ((Equiv.Perm.sign v.1 : ℤ):ℂ) * ((Equiv.Perm.sign v.2.1 : ℤ):ℂ) := by
  simp [chargedPowerCopySign,Fin.prod_univ_two,literalCopies]

noncomputable def physicalSummand (k : ℕ) (R : Fin 8 → ℕ)
    (e : Fin 8 → Fin 18) (v : ThreePerm) : ℂ :=
  chargedPowerCopySign (literalCopies v) *
    (((Equiv.Perm.sign v.2.2 : ℤ):ℂ) *
      ∏ i, literalRows k R (v.2.2 i)
        (Promotion.input (p:=2) (q:=7) (literalCopies v) i) (e i))

/-- Exact sparse coefficient of the constructed retained pair equals
the corresponding physical determinant summand, including integer
normalization and the even reversal of the last four sites. -/
theorem permPaths_coeff {k : ℕ} {R : Fin 8 → ℕ} (hR : StrictMono R)
    (hb : ∀ i, R i < 22) (v : ThreePerm) (e : Fin 8 → Fin 18)
    {h j : ℕ} {p q : LabelledPath}
    (hp : p ∈ labelledMinor k (halfIndicesA.map (fun i => (e i).val)) h)
    (hq : q ∈ labelledMinor k (halfIndicesB.map (fun i => (e i).val)) j)
    (hd : p.term.1 &&& q.term.1 = 0)
    (hpl : p.labels = permLabels k R v halfIndicesA.reverse)
    (hql : q.labels = permLabels k R v halfIndicesB.reverse)
    (hn : ∀ i : Fin 8,
      literalRows k R (v.2.2 i) (Promotion.input (p:=2) (q:=7) (literalCopies v) i)
        (e i) ≠ 0) :
    ((productTerm p.term q.term).2 : ℂ) = physicalSummand k R e v := by
  have hl : p.labels ++ q.labels = permLabels k R v joinedIndices := by
    rw [hpl,hql]
    simp only [permLabels,joinedIndices,List.map_append]
  have hm : pathMasks p ++ pathMasks q = permMasks R v joinedIndices := by
    simp only [pathMasks,← List.map_append,hl,permLabels_masks]
  rw [labelledHalves_coeff hp hq hd,hm,hl,permMasks_joined_sign hR hb,permLabels_joined_values,
    Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_prod,physicalSummand,literalCopies_sign]
  have he : (∏ i : Fin 8, ((literalTripleLabel k R v i).value : ℂ)) =
      ∏ i : Fin 8, literalRows k R (v.2.2 i)
        (Promotion.input (p:=2) (q:=7) (literalCopies v) i) (e i) :=
    Finset.prod_congr rfl fun i _ => literalTripleLabel_nonzero_value k R v e i (hn i)
  rw [he]
  ring

theorem physicalSummand_zero_of_entry (k : ℕ) (R : Fin 8 → ℕ)
    (e : Fin 8 → Fin 18) (v : ThreePerm) (i : Fin 8)
    (hz : literalRows k R (v.2.2 i) (Promotion.input (p:=2) (q:=7) (literalCopies v) i)
      (e i) = 0) : physicalSummand k R e v = 0 := by
  unfold physicalSummand
  have hp : (∏ i : Fin 8, literalRows k R (v.2.2 i)
      (Promotion.input (p:=2) (q:=7) (literalCopies v) i) (e i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hz
  rw [hp,mul_zero,mul_zero]

end FQHEResearch.ChargedB09
