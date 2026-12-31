import FQHEResearch.StaticD06Fischer

/-! Integer particle directions avoid square roots in the creation
and annihilation identities. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05.Four MvPolynomial
open scoped InnerProductSpace
noncomputable section

abbrev Axis := Fin 4 → ℤ

def create (v : Axis) : P 4 := ∑ i, C (v i : ℂ) * X i

def lower (v : Axis) (g : P 4) : P 4 := ∑ i, C (v i : ℂ) * pderiv i g

theorem pairing_sum {ι : Type} (d : ℕ) (s : Finset ι) (f : P 4) (g : ι → P 4) :
    pairing d f (∑ i ∈ s, g i) = ∑ i ∈ s, pairing d f (g i) := by
  simp only [pairing,map_sum,inner_sum,Finset.sum_div]

theorem pairing_left (d : ℕ) (z : ℂ) (f g : P 4) :
    pairing d (C z * f) g = star z * pairing d f g := by
  rw [← pairing_swap,pairing_mul,star_mul,pairing_swap]
  exact mul_comm _ _

theorem pairing_create (d : ℕ) (v : Axis) (f g : P 4) :
    pairing (d+1) (create v * f) g = pairing d f (lower v g) := by
  rw [create,lower,Finset.sum_mul,← pairing_swap,pairing_sum,pairing_sum]
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairing_swap,mul_assoc,pairing_left,pairing_X,pairing_mul,star_intCast]

theorem lower_create (v u : Axis) :
    lower v (create u) = C (StaticD03.TK.isum (fun i => v i * u i) : ℂ) := by
  have h (i : Fin 4) : pderiv i (create u) = C (u i : ℂ) := by
    simp [create,pderiv_C_mul,pderiv_X,Pi.single_apply]
  simp only [lower,h,← map_mul,← map_sum]
  simp [Fin.sum_univ_succ,StaticD03.TK.isum]

theorem lower_mul (v : Axis) (f g : P 4) :
    lower v (f*g) = lower v f * g + f * lower v g := by
  simp only [lower,pderiv_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem lower_power (v : Axis) (f : P 4) (n : ℕ) :
    lower v (f^n) = C (n:ℂ) * f^(n-1) * lower v f := by
  simp only [lower,pderiv_pow,map_natCast,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

def axisAt (t l : I) : Axis := direction (base t) l

def lengthSq (l : I) : ℕ := if l = 0 then 4 else 2

theorem lower_axis (t l m : I) :
    lower (axisAt t l) (create (axisAt t m)) =
      if l = m then C (lengthSq l : ℂ) else 0 := by
  rw [lower_create,axisAt,axisAt,frame_orthogonal]
  unfold lengthSq
  split_ifs <;> simp

theorem lower_cross {t u : I} (h : t ≠ u) :
    lower (axisAt t 0) (create (axisAt u 0)) = 0 := by
  rw [lower_create,axisAt,axisAt,cuts_orthogonal t u h]
  simp

end
end FQHEResearch.StaticD06
