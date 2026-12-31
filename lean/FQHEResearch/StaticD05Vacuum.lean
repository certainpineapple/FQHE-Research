import FQHEResearch.StaticD05OscillatorJets

/-! A common choice of zero lift for every single edge. The unused
spectator oscillators can be arbitrarily entangled. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

def raised (e : Fin 6) (l : ℕ) (F : Wave 4) := boost (ends e).1 (ends e).2 l F

variable {p M : ℕ} {e : Fin 6} {F G : Wave 4}

theorem raised_row (hp : p = 1 ∨ p = 2) (hd : ∀ s, line e^(p-1) ∣ F s)
    (s : Pattern 4) (i : Fin 4) : row p e s i (raised e (p-1) F) = 0 := by
  let l := p-1
  let x := get e s false false F
  let u := C (multiplier l) * line e * x
  let Y := raised e l F
  have he (a b : Bool) : get e s a b Y = tilt (ends e).1 (ends e).2 l a b * x :=
    boost_eval (distinct e) F s _ _
  have h0 : get e s false false Y = x := by rw [he]; simp [tilt]
  have h1 : get e s false true Y = u := he _ _
  have h2 : get e s true false Y = -u := by
    rw [he]; simp only [tilt,if_true,Bool.false_eq_true,if_false,neg_mul]; rfl
  have h3 : get e s true true Y = 0 := by rw [he]; simp [tilt]
  have hm : mix e s Y = u+u := by rw [mix,LinearMap.sub_apply,h1,h2,sub_neg_eq_add]
  have hg : ground e s Y = x - diff e u := by
    simp only [ground,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,h0,h3,hm,
      map_add,map_zero,smul_zero,sub_zero]
    rw [← two_smul ℂ,smul_smul]
    norm_num
  have hr : line e ^ p ∣ ground e s Y := by
    have h : line e ^ (l+1) ∣
        x + pderiv (ends e).1 u - pderiv (ends e).2 u :=
      derivative_remainder (distinct e) (show line e^l ∣ x from hd _)
    rw [show l+1 = p by unfold l; omega] at h
    rw [hg,diff_apply]
    convert h using 1; ring
  have hz : mid e u = 0 := mid_zero (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  change row p e s i Y = 0
  fin_cases i
  · exact hol_zero hp hr
  · apply hol_zero (L := get e s false true + get e s true false) hp
    rw [LinearMap.add_apply,h1,h2,add_neg_cancel]; exact dvd_zero _
  · apply hol_zero (L := get e s true true) hp
    rw [h3]; exact dvd_zero _
  · change mid e (mix e s Y + diff e (get e s true true Y)) = 0
    rw [h3,map_zero,hm,map_add,map_add,hz,add_zero,map_zero,add_zero]

def Null (p : ℕ) (e : Fin 6) (F : Wave 4) := ∀ s i, row p e s i F = 0

theorem minus_null (h : Null p e G) : cost p M e (F-G) = cost p M e F := by
  simp only [cost,output,LinearMap.comp_apply,map_sub,h _ _,map_zero,sub_zero]

theorem plus_null (h : Null p e G) : cost p M e (G+F) = cost p M e F := by
  simp only [cost,output,LinearMap.comp_apply,map_add,h _ _,map_zero,zero_add]

def base (p : ℕ) (e : Fin 6) (x : P 4) := raised e (p-1) (lowest x)

theorem base_lift {x : P 4} (hx : Relative 4 M x) (p : ℕ) (e : Fin 6) :
    base p e x ∈ Lifts M x := boost_lifts (distinct e) _ (lowest_mem hx)

theorem base_null {x : P 4} (hp : p = 1 ∨ p = 2) (hs : Physical p x) (e : Fin 6) :
    Null p e (base p e x) :=
  raised_row hp (lowest_dvd (small_factor hp hs (distinct e)))

end
end FQHEResearch.StaticD05.Four
