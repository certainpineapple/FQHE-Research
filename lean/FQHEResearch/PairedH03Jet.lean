import FQHEResearch.PairedH03Summation
import FQHEResearch.JainA05LocalKernel
import FQHEResearch.JainA05LocalOrdersSplit
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases

/-! Six-particle contact (V.4), modulo relative order 19. Only the values of
the three polynomial representatives on the diagonal affect this jet. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal

abbrev Sites (N : ℕ) := Fin 6 ↪ Fin (N+1)
variable {N : ℕ}

def cluster (r : Sites N) : Finset (Fin (N+1)) := univ.map r
theorem cluster_card (r : Sites N) : (cluster r).card = 6 := by simp [cluster]
theorem site_mem (r : Sites N) (i : Fin 6) : r i ∈ cluster r := mem_map_of_mem r (mem_univ i)

structure TwoPairs (r : Sites N) (ρ : Fin (N+1) → Fin (N+1)) : Prop where
  w₀ : ρ (r 0) = r 0
  w₁ : ρ (r 1) = r 0
  v₀ : ρ (r 2) = r 2
  v₁ : ρ (r 3) = r 2
  x : ρ (r 4) = r 4
  y : ρ (r 5) = r 5

theorem TwoPairs.maps {r : Sites N} {ρ} (h : TwoPairs r ρ) (i) (hi : i ∈ cluster r) :
    ρ i ∈ cluster r := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp hi
  fin_cases i <;> simp [h.w₀,h.w₁,h.v₀,h.v₁,h.x,h.y,site_mem]

def common (w v x y : P N) :=
  (w-v)^6 * ((x-w)^2 * (x-v)^2 * (y-w)^2 * (y-v)^2)

def channelA (w v x y : P N) := (w-v)^8 * ((x-w)^2 * (x-v)^2 * (y-w)^2 * (y-v)^2 * (y-x)^2)
def channelB (w v x y : P N) :=
  common w v x y * (x-y)^2 * (x - C (1/2) * (w+v)) * (y - C (1/2) * (w+v))
def channelC (w v x y : P N) :=
  common w v x y * ((x-w)*(x-v)*(y-w)*(y-v))

def jet (r : Sites N) (a b c : P N) : P N :=
  let w : P N := X (r 0)
  let v : P N := X (r 2)
  let x : P N := X (r 4)
  let y : P N := X (r 5)
  channelA w v x y*a + channelB w v x y*b + channelC w v x y*c

def row (t : ℂ) (a b c : P N) : P N :=
  C (4*(3*t-2))*a + C (2-t)*b + C (t^2)*c

def Contact (t : ℂ) (p : P N) :=
  ∀ (r : Sites N) (ρ : Fin (N+1) → Fin (N+1)), TwoPairs r ρ →
    ∃ a b c : P N, row t a b c = 0 ∧
      rename ρ p - jet r a b c ∈ relativeIdeal (r 0) (cluster r) 19

theorem contact_zero (t : ℂ) : Contact t (0 : P N) := by
  intro r ρ _
  exact ⟨0,0,0,by simp [row],by simp [jet]⟩

theorem Contact.add {t : ℂ} {p q : P N} (hp : Contact t p) (hq : Contact t q) :
    Contact t (p+q) := by
  intro r ρ h
  obtain ⟨a,b,c,h₁,h₂⟩ := hp r ρ h
  obtain ⟨d,e,f,h₃,h₄⟩ := hq r ρ h
  refine ⟨a+d,b+e,c+f,?_,?_⟩
  · rw [show row t (a+d) (b+e) (c+f) = row t a b c + row t d e f by unfold row; ring,
      h₁,h₃,add_zero]
  · rw [map_add,show jet r (a+d) (b+e) (c+f) = jet r a b c + jet r d e f by
      unfold jet; simp only [mul_add]; ac_rfl,add_sub_add_comm]
    exact Ideal.add_mem _ h₂ h₄

theorem Contact.smul {t : ℂ} {p : P N} (hp : Contact t p) (z : ℂ) :
    Contact t (z • p) := by
  intro r ρ h
  obtain ⟨a,b,c,h₁,h₂⟩ := hp r ρ h
  refine ⟨a*C z,b*C z,c*C z,?_,?_⟩
  · rw [show row t (a*C z) (b*C z) (c*C z) = row t a b c*C z by unfold row; ring,h₁,zero_mul]
  · rw [show jet r (a*C z) (b*C z) (c*C z) = jet r a b c*C z by
      unfold jet; simp only [add_mul,mul_assoc],smul_eq_C_mul,map_mul,rename_C,
      mul_comm (C z),← sub_mul]
    exact Ideal.mul_mem_right _ _ h₂

end FQHEResearch.PairedH03
