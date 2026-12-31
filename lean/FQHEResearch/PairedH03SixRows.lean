import FQHEResearch.PairedH03Paint

/-! Label the blue member of each collapsed pair second. The remaining
two labels are ordered red-blue or blue-blue. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

def six (e : Fin 6 ↪ I) : Finset I := {e 0,e 1,e 2,e 3,e 4,e 5}

def three (e : Fin 6 ↪ I) : Finset I := {e 1,e 3,e 5}

def four (e : Fin 6 ↪ I) : Finset I := {e 1,e 3,e 4,e 5}

def quad (w v x : R) := (x-w)*(x-v)
def slope (w v x : R) := (x-w)+(x-v)
def forced (w v x y : R) := (w-v)^4 * (quad w v x * quad w v y)
def outer (w v x y : R) := (w-v)^6 * ((quad w v x)^2 * (quad w v y)^2)

def local3 (z w v x y : R) :=
  -outer w v x y * quad w v x * (quad w v y + (1+z)*slope w v y*(y-x))

def local4 (z w v x y : R) :=
  outer w v x y * ((x-y)^2 * (1+z)^2 * slope w v x * slope w v y +
    z*(1+z)*(x-y)*(quad w v x * slope w v y - quad w v y * slope w v x))

variable {e : Fin 6 ↪ I} {f : I → R} {w v x y : R}
def Reads (e : Fin 6 ↪ I) (f : I → R) (w v x y : R) :=
  ∀ i, f (e i) = ![w,w,v,v,x,y] i

omit [Fintype I] in
theorem red_three (h : Reads e f w v x y) :
    red f (six e \ three e) = -(w-v)^2 * quad w v x ^ 2 := by
  have he : six e \ three e = {e 0,e 2,e 4} := by
    ext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      fin_cases j <;> simp [six,three,e.injective.eq_iff]
    simp [six,three,show ∀ j, i ≠ e j from fun j h => hi ⟨j,h.symm⟩]
  rw [he]
  unfold Reads at h
  simp [red,rowProd,erase_insert_of_ne,erase_eq_of_not_mem,e.injective.eq_iff,h,quad]
  ring

omit [Fintype I] in
theorem red_four (h : Reads e f w v x y) :
    red f (six e \ four e) = -(w-v)^2 := by
  have he : six e \ four e = {e 0,e 2} := by
    ext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      fin_cases j <;> simp [six,four,e.injective.eq_iff]
    simp [six,four,show ∀ j, i ≠ e j from fun j h => hi ⟨j,h.symm⟩]
  rw [he]
  unfold Reads at h
  simp [red,rowProd,erase_insert_of_ne,erase_eq_of_not_mem,e.injective.eq_iff,h]
  ring

omit [Fintype I] in
theorem blue_pair (h : Reads e f w v x y) (z : R) (hw : e 0 ∉ B) (hv : e 2 ∉ B) :
    blueRow z f (six e) B (e 1) (e 0) * blueRow z f (six e) B (e 3) (e 2) =
      forced w v x y := by
  unfold Reads at h
  simp [six,blueRow,hw,hv,rowProd,erase_insert_of_ne,erase_eq_of_not_mem,e.injective.eq_iff,h,forced,quad]
  ring

end FQHEResearch.PairedH03.Graph
