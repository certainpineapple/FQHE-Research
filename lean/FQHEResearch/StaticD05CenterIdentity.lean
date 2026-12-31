import FQHEResearch.StaticD05Rows

/-! Convert the unshifted pair polynomial from the particle basis
to center cyclotron coordinates before extracting D.2 jets. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

def common (e : Fin 6) : P 4 →ₗ[ℂ] P 4 :=
  (pderiv (ends e).1).toLinearMap + (pderiv (ends e).2).toLinearMap

def plusBars (e : Fin 6) (s : Pattern 4) : Read :=
  get e s false true + get e s true false

def twoBars (e : Fin 6) (s : Pattern 4) : Read := get e s true true

def anti (e : Fin 6) (s : Pattern 4) : Read := mix e s + diff e ∘ₗ twoBars e s

theorem partial_comm (i j : Fin 4) (f : P 4) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add _ _ a b => simp only [map_add,a,b]
  | mul_X f k h =>
    have hz (a b) : pderiv a (pderiv b (X k : P 4)) = 0 := by
      rw [pderiv_X,Pi.single_apply]
      split_ifs <;> simp
    simp only [pderiv_mul,map_add,hz,h]
    ring

theorem common_apply (e : Fin 6) (x : P 4) : common e x =
    pderiv (ends e).1 x + pderiv (ends e).2 x := rfl

variable (e : Fin 6) (s : Pattern 4) (F : Wave 4)

theorem center_linear :
    leftBar (ends e).1 (ends e).2 F s + rightBar (ends e).1 (ends e).2 F s =
      plusBars e s F - common e (twoBars e s F) := by
  simp only [plusBars,twoBars,common_apply,get,LinearMap.add_apply,LinearMap.proj_apply,
    leftBar,rightBar]
  ring

theorem center_anti :
    rightBar (ends e).1 (ends e).2 F s - leftBar (ends e).1 (ends e).2 F s = anti e s F := by
  simp only [anti,mix,twoBars,get,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.proj_apply,
    LinearMap.comp_apply,leftBar,rightBar,diff_apply]
  ring

/-- Undoing the center raising operators gives the regular coefficient
in particle coordinates, including the mixed second derivative. -/
theorem center_constant :
    regular (ends e).1 (ends e).2 F s =
      ground e s F - (1/2 : ℂ) • common e (plusBars e s F) +
        (1/4 : ℂ) • common e (common e (twoBars e s F)) := by
  let i := (ends e).1
  let j := (ends e).2
  let a := get e s true false F
  let b := get e s false true F
  let c := get e s true true F
  let x := get e s false false F
  change x - pderiv i a - pderiv j b + pderiv i (pderiv j c) =
    x - (1/2 : ℂ) • diff e (b-a) - (1/4 : ℂ) • diff e (diff e c) -
    (1/2 : ℂ) • common e (b+a) + (1/4 : ℂ) • common e (common e c)
  simp only [diff_apply,common_apply,map_add,map_sub,← C_mul',i,j,
    partial_comm (ends e).1 (ends e).2 c]
  have h : (2 : P 4) * C (1/2 : ℂ) = 1 := twice_half
  have k : (4 : P 4) * C (1/4 : ℂ) = 1 := by
    rw [← map_ofNat (C : ℂ →+* P 4) 4,← map_mul]
    norm_num
  linear_combination (pderiv (ends e).1 a + pderiv (ends e).2 b)*h -
    pderiv (ends e).2 (pderiv (ends e).1 c)*k

end
end FQHEResearch.StaticD05.Four
