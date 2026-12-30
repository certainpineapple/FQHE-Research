import FQHEResearch.LaughlinE01Basic
import Mathlib.Data.Finset.Powerset

/-! Offset by the row number to embed all rectangle shapes
into the a-element subsets of a+b sites. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open FQHEResearch.Laughlin

variable {a b : ℕ} {d : ℤ} {D : Finset ℤ}

def sites (x : Rect a b d) (i : Fin a) : Fin (a+b) :=
  ⟨i.val + x.val i, by have := x.property.2.2.1 i; omega⟩

theorem sites_strict (x : Rect a b d) : StrictMono (sites x) := by
  intro i j h
  exact Nat.add_lt_add_of_lt_of_le h (x.property.2.1 h.le)

abbrev Shapes (a b : ℕ) (D : Finset ℤ) := Σ d : D, Rect a b d.val

def occupy (x : Shapes a b D) :
    ↥(Finset.powersetCard a (Finset.univ : Finset (Fin (a+b)))) :=
  ⟨Finset.univ.image (sites x.2), Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (sites_strict x.2).injective,
        Finset.card_univ, Fintype.card_fin]⟩⟩

theorem occupy_inj : Function.Injective (occupy (D := D) (a := a) (b := b)) := by
  rintro ⟨d,x⟩ ⟨e,y⟩ he
  have hh : Finset.univ.image (sites x) = Finset.univ.image (sites y) := congrArg Subtype.val he
  have ht : sites x = sites y := by
    rw [← (sites_strict x).range_inj (sites_strict y), ← Set.image_univ, ← Set.image_univ,
      ← Finset.coe_univ, ← Finset.coe_image, ← Finset.coe_image, hh]
  have hxy : x.val = y.val := by
    funext i
    exact Nat.add_left_cancel (congrArg Fin.val (congrFun ht i))
  have hd : d = e := by
    have h := x.property.2.2.2
    rw [hxy, y.property.2.2.2] at h
    exact Subtype.ext h.symm
  subst e
  rw [show x = y from Subtype.ext hxy]

theorem sum_count_le (a b : ℕ) (D : Finset ℤ) :
    ∑ d : D, count a b d.val ≤ (a+b).choose a := by
  have h := Fintype.card_le_of_injective (occupy (D := D) (a := a) (b := b)) occupy_inj
  simpa only [Shapes, Fintype.card_sigma, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, count] using h

end FQHEResearch.LaughlinE03