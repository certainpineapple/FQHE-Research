import FQHEResearch.ChargedB02ExplicitRows
import FQHEResearch.ChargedB02ColumnOrder
import FQHEResearch.ChargedVandermondeExpansion

namespace FQHEResearch
open Matrix
open scoped BigOperators

noncomputable def chargedB02OccupantMatrix (n h : ℕ) (r : Fin h→Fin (n+h+3)) :
    Matrix (Fin (chargedB02RemainingCount n h+1)) (Fin 2 × Fin (n+h+2)) ℂ :=
  fun i t=>match chargedB02ColumnCode n h i with
    | Sum.inl j=>chargedB02LowRow j t
    | Sum.inr k=>chargedB02HighRow (r k) t

noncomputable def chargedB02HighRowSet (n h : ℕ) :
    Finset (Fin (chargedB02RemainingCount n h+1)) :=
  Finset.univ.image (fun k : Fin h=>(chargedB02ColumnEquiv n h).symm (Sum.inr k))

theorem chargedB02HighRowSet_card (n h : ℕ) :
    (chargedB02HighRowSet n h).card=h := by
  classical
  unfold chargedB02HighRowSet
  rw [Finset.card_image_of_injective _ (fun i j he=>Sum.inr.inj ((chargedB02ColumnEquiv n h).symm.injective he)),
    Finset.card_univ,Fintype.card_fin]

theorem chargedB02Occupant_low_B (n h : ℕ) (r : Fin h→Fin (n+h+3))
    (i : Fin (chargedB02RemainingCount n h+1)) (hi : i∉chargedB02HighRowSet n h) (w : ℂ) :
    (∑ t : Fin 2 × Fin (n+h+2),chargedB02OccupantMatrix n h r i t*chargedB02BasisB w t)=0 := by
  classical
  cases he : chargedB02ColumnCode n h i with
  | inl j =>
    simpa only [chargedB02OccupantMatrix,he] using chargedB02LowRow_B j w
  | inr k =>
    exfalso
    apply hi
    refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩
    have hh := (chargedB02ColumnEquiv n h).symm_apply_apply i
    change chargedB02ColumnDecode n h (chargedB02ColumnCode n h i)=i at hh
    rwa [he] at hh

theorem chargedB02Occupant_BKernel (n h : ℕ) (z : Fin h→ℂ) (r : Fin h→Fin (n+h+3)) :
    chargedB02BKernel (n+1)
      (chargedB02PairChain n h z (chargedWedgeTensor (chargedB02OccupantMatrix n h r))) :=
  chargedB02PairChain_BKernel z (chargedB02OccupantMatrix n h r)
    (chargedB02HighRowSet n h) (chargedB02HighRowSet_card n h) (chargedB02Occupant_low_B n h r)

noncomputable def chargedB02AllCenters (n : ℕ) :
    (h : ℕ)→(Fin h→ℂ)→(Fin (n+1)→ℂ)→(Fin (n+h+1)→ℂ)
  | 0,_,Z=>Z
  | h+1,z,Z=>Fin.cons (z 0) (chargedB02AllCenters n h (Fin.tail z) Z)

noncomputable def chargedB02LeftWeight (κ : ℂ) (n : ℕ) :
    (h : ℕ)→(Fin (n+h+1)→ℂ)
  | 0=>fun _=>κ
  | h+1=>Fin.cons 1 (chargedB02LeftWeight κ n h)

theorem chargedB02LeftWeight_nonzero (κ : ℂ) (hκ : κ≠0) (n h : ℕ)
    (j : Fin (n+h+1)) : chargedB02LeftWeight κ n h j≠0 := by
  induction h with
  | zero => exact hκ
  | succ h ih =>
    refine Fin.cases ?_ ?_ j
    · simp [chargedB02LeftWeight]
    · intro k
      exact ih k

theorem chargedB02LowLeft_eval (κ : ℂ) (n h : ℕ)
    (z : Fin h→ℂ) (Z : Fin (n+1)→ℂ) (i j : Fin (n+h+1)) :
    (∑ t : Fin 2 × Fin (n+h+2),chargedB02LowRow i t*
      chargedB02LeftCov n h z (fun k=>chargedB02BasisA κ (Z k)) j t) =
      chargedB02LeftWeight κ n h j*(chargedB02AllCenters n h z Z j)^i.val := by
  -- The row size changes with h, so first generalize the low row degree parameter.
  have he : ∀ (d : ℕ) (i : Fin d),
      (∑ t : Fin 2 × Fin (d+1),chargedB02LowRow i t*
        chargedB02LeftCov n h z (fun k=>chargedB02BasisA κ (Z k)) j t) =
      chargedB02LeftWeight κ n h j*(chargedB02AllCenters n h z Z j)^i.val := by
    induction h with
    | zero =>
      intro d i
      exact chargedB02LowRow_A κ (Z j) i
    | succ h ih =>
      intro d i
      refine Fin.cases ?_ ?_ j
      · simpa [chargedB02LeftCov,chargedB02LeftWeight,chargedB02AllCenters] using chargedB02LowRow_F i (z 0)
      · intro k
        simpa only [chargedB02LeftCov,chargedB02LeftWeight,chargedB02AllCenters,Fin.cons_succ] using
          ih (Fin.tail z) k k d i
  exact he (n+h+1) i

end FQHEResearch
