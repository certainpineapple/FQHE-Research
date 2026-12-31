import FQHEResearch.PairedH03SixRows
import FQHEResearch.PairedH03BlueTwo

/-! Evaluate all choices of the final one or two blue arrows on a
two-pair contact. Summing the two choices over a pair gives 1+z. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

variable {e : Fin 6 ↪ I} {f : I → R} {w v x y : R}

omit [Fintype I] in
theorem from_x (h : Reads e f w v x y) (z : R) :
    (∑ l ∈ ((six e).erase (e 4)).erase (e 5), blueRow z f (six e) (four e) (e 4) l) =
      (1+z) * quad w v x * slope w v x * (x-y) := by
  unfold Reads at h
  simp [six,four,blueRow,rowProd,erase_insert_of_ne,erase_eq_of_not_mem,e.injective.eq_iff,h,
    quad,slope]
  ring

omit [Fintype I] in
theorem from_y (h : Reads e f w v x y) (z : R) (hw : e 0 ∉ B) (hw' : e 1 ∈ B)
    (hv : e 2 ∉ B) (hv' : e 3 ∈ B) :
    (∑ l ∈ ((six e).erase (e 5)).erase (e 4), blueRow z f (six e) B (e 5) l) =
      (1+z) * quad w v y * slope w v y * (y-x) := by
  unfold Reads at h
  simp [six,blueRow,rowProd,erase_insert_of_ne,erase_eq_of_not_mem,e.injective.eq_iff,h,
    hw,hw',hv,hv',quad,slope]
  ring

omit [Fintype I] in
theorem xy (h : Reads e f w v x y) (z : R) :
    blueRow z f (six e) (four e) (e 4) (e 5) = z * quad w v x ^ 2 := by
  unfold Reads at h
  simp [six,four,blueRow,rowProd,erase_insert_of_ne,erase_eq_of_not_mem,e.injective.eq_iff,h,quad]
  ring

omit [Fintype I] in
theorem yx (h : Reads e f w v x y) (z : R) (B : Finset I) :
    blueRow z f (six e) B (e 5) (e 4) = (if e 4 ∈ B then z else 1) * quad w v y ^ 2 := by
  unfold Reads at h
  simp [six,blueRow,rowProd,erase_insert_of_ne,erase_eq_of_not_mem,e.injective.eq_iff,h,quad]
  ring

omit [Fintype I] in
theorem ysum (h : Reads e f w v x y) (z : R) (hw : e 0 ∉ B) (hw' : e 1 ∈ B)
    (hv : e 2 ∉ B) (hv' : e 3 ∈ B) :
    (∑ l ∈ (six e).erase (e 5), blueRow z f (six e) B (e 5) l) =
      (1+z) * quad w v y * slope w v y * (y-x) +
        (if e 4 ∈ B then z else 1) * quad w v y ^ 2 := by
  have hi : e 4 ∈ (six e).erase (e 5) := by simp [six,e.injective.eq_iff]
  rw [← sum_erase_add _ _ hi,from_y h z hw hw' hv hv',yx h z]

end FQHEResearch.PairedH03.Graph
