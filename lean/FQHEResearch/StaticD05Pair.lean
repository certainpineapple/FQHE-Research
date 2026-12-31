import FQHEResearch.StaticD05Jets
import FQHEResearch.StaticD03Projection

/-! Linear lift for arbitrary spectator data, including entangled inputs.
It acts on the guiding polynomial of a fixed spectator pattern. -/

namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section

variable {n l M : ℕ} {i j : Fin n} {F : Wave n} {x : P n}

def tilt (i j : Fin n) (l : ℕ) (a b : Bool) : P n :=
  if a then (if b then 0 else -(C (multiplier l) * (X j - X i)))
  else (if b then C (multiplier l) * (X j - X i) else 1)

def boost (i j : Fin n) (l : ℕ) (F : Wave n) : Wave n := fun s =>
  tilt i j l (s i) (s j) * F (setPair i j s false false)

theorem reset_bars (hne : i ≠ j) (s : Pattern n) :
    bars (setPair i j s false false) + (if s i then 1 else 0) +
      (if s j then 1 else 0) = bars s := by
  let w (k) : ℕ := if s k then 1 else 0
  have h (a : Fin n) : (∑ k, if k = a then w k else 0) = w a := by simp
  change _ + w i + w j = _
  rw [← h i, ← h j, bars, bars, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : k = i
  · subst k; simp [hne,setPair,w]
  by_cases hj : k = j
  · subst k; simp [hne.symm,setPair,w]
  simp [hi,hj,setPair]

theorem boost_lifts (hne : i ≠ j) (l : ℕ) (hF : F ∈ Lifts M x) :
    boost i j l F ∈ Lifts M x := by
  refine ⟨?_,fun s => ?_⟩
  · have h : setPair i j (fun _ => false) false false = (fun _ => false) := by
      funext k; simp [setPair,Function.update_apply]
    simp [boost,tilt,h,hF.1]
  · have hr := hF.2 (setPair i j s false false)
    have ht := (hr.step i j).scale (multiplier l)
    have hb := reset_bars hne s
    rw [boost,tilt]
    cases ha : s i <;> cases hc : s j <;> simp only [ha,hc,if_true,Bool.false_eq_true,
      if_false,zero_mul,one_mul,neg_mul,mul_assoc] at hb ⊢
    · rwa [show bars s = bars (setPair i j s false false) by omega]
    · rw [show M + bars s = M + bars (setPair i j s false false) + 1 by omega]; exact ht
    · rw [show M + bars s = M + bars (setPair i j s false false) + 1 by omega]; exact ht.neg
    · exact .zero _

theorem boost_eval (hne : i ≠ j) (F : Wave n) (s : Pattern n) (a b : Bool) :
    boost i j l F (setPair i j s a b) =
      tilt i j l a b * F (setPair i j s false false) := by
  have h : setPair i j (setPair i j s a b) false false = setPair i j s false false := by
    funext k
    simp only [setPair,Function.update_apply]
    split_ifs <;> rfl
  rw [boost,h]
  simp [setPair,hne]

theorem projected_multiplier (l : ℕ) :
    C (multiplier l) * (2 * ((l : P n) + 1)) = 1 := by
  have hn : (l:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  have he : multiplier l * (2 * ((l:ℂ) + 1)) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero (by norm_num) hn)
  simpa using congrArg (C : ℂ →+* P n) he

end
end FQHEResearch.StaticD05
