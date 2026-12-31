import FQHEResearch.JainK01Derivative
import FQHEResearch.JainK01LowerRows

/-! Paper II, (A.2). Both commutators preserve differential order
at most two. In the lower commutator the coefficient of the second
term includes the difference of the two multiplication operators. -/

namespace FQHEResearch.JainK01Commutators
open FQHEResearch.JainK01Derivative FQHEResearch.JainK01Rows
open FQHEResearch.JainK01LowerRows FQHEResearch.JainK01Lower

theorem fall_down (b : ℕ) (r : Fin 3) :
    (b : ℂ)*fall r (b-1) = (b-r.val : ℂ)*fall r b := by
  cases b <;> fin_cases r <;> simp [fall] <;> ring

theorem bracket_ordinary (a : ℕ) (r : Fin 3) :
    bracket (ordinary (a,r)) = (a : ℂ) • ordinary (a-1,r) := by
  funext b x
  have hb : (b : ℂ) * ordinary (a,r) (b-1) x =
      if x+1+r.val = b+a then (b-r.val : ℂ)*fall r b else 0 := by
    rw [← fall_down]
    simp only [ordinary]
    split_ifs <;> first | rfl | omega | (rw [show b = 0 by omega]; simp) | exact mul_zero _
  have ha : (a : ℂ) * ordinary (a-1,r) b x =
      if x+1+r.val = b+a then (a : ℂ)*fall r b else 0 := by
    simp only [ordinary]
    split_ifs <;> first | rfl | omega | (rw [show a = 0 by omega]; simp) | exact mul_zero _
  rw [bracket,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,ha,hb,ordinary]
  split_ifs with h
  · have hc : (x : ℂ)+1+r.val = (b : ℂ)+a := by exact_mod_cast h
    rw [show (a : ℂ) = (x : ℂ)+1+r.val-b by rw [hc]; ring]
    ring
  · ring

def prev (r : Fin 3) : Fin 3 := ⟨r.val-1, by omega⟩

theorem gain_ordinary (M a b x : ℕ) (r : Fin 3) :
    gain M x * ordinary (a,r) b (x-1) =
      if x+r.val = b+1+a then ((M : ℂ)+1-x)*fall r b else 0 := by
  by_cases hx : x = 0
  · subst x
    simp only [gain,if_true,zero_mul]
    split
    next h =>
      have hb : b < r.val := by omega
      rcases (show b = 0 ∨ b = 1 by omega) with hb'|hb' <;> subst b <;>
        fin_cases r <;> simp only at hb <;> first | omega | norm_num [fall]
    next => rfl
  rw [gain,if_neg hx]
  simp only [ordinary]
  split_ifs <;> first | rfl | omega | exact mul_zero _

theorem lowerBracket_ordinary (M L a : ℕ) (r : Fin 3) :
    lowerBracket M L (ordinary (a,r)) =
      ((M : ℂ)-L-a+2*r.val) • ordinary (a+1,r) +
      ((r.val : ℂ)*(r.val-1-L)) • ordinary (a,prev r) := by
  funext b x
  rw [lowerBracket,gain_ordinary]
  by_cases h : x+r.val = b+1+a
  · have hc : (x : ℂ)+r.val = (b : ℂ)+1+a := by exact_mod_cast h
    rw [if_pos h,ordinary,if_pos h]
    have he : x+r.val = b+(a+1) := by omega
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ordinary,if_pos he]
    rw [show (x : ℂ) = (b : ℂ)+1+a-r.val by rw [← hc]; ring]
    by_cases hr : r.val = 0
    · simp [hr,fall]; ring
    rw [if_pos (show x+(prev r).val = b+a by unfold prev; simp; omega)]
    fin_cases r <;> norm_num [fall,prev] at hr ⊢ <;> ring
  · rw [if_neg h,ordinary,if_neg h]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ordinary,
      if_neg (show x+r.val ≠ b+(a+1) by omega)]
    by_cases hr : r.val = 0
    · simp [hr]
    rw [if_neg (show x+(prev r).val ≠ b+a by unfold prev; simp; omega)]
    ring

theorem bracket_mem (a : Label) : bracket (ordinary a) ∈ rows := by
  obtain ⟨a,r⟩ := a
  rw [bracket_ordinary]
  exact rows.smul_mem _ (ordinary_mem _)

theorem lowerBracket_mem (M L : ℕ) (a : Label) : lowerBracket M L (ordinary a) ∈ rows := by
  obtain ⟨a,r⟩ := a
  rw [lowerBracket_ordinary]
  exact rows.add_mem (rows.smul_mem _ (ordinary_mem _)) (rows.smul_mem _ (ordinary_mem _))

end FQHEResearch.JainK01Commutators
