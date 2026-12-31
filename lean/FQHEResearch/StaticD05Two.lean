import FQHEResearch.StaticD05PairZero

/-! Two-body cutoff and simultaneous zero lifts for disjoint pairs. -/

namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial JainDifferencePrime
noncomputable section

theorem dimer_factor {M : ℕ} {x : P 2} (hx : Relative 2 M x) :
    delta ^ M ∣ x := by
  induction hx with
  | const a => simp
  | zero => exact dvd_zero _
  | add _ _ h g => exact dvd_add h g
  | step i j _ h =>
    rw [pow_succ']
    refine mul_dvd_mul ?_ h
    fin_cases i <;> fin_cases j
    · simp
    · exact dvd_refl _
    · refine ⟨-1,?_⟩
      change X (0 : Fin 2) - X 1 = (X 1-X 0) * (-1 : P 2)
      ring
    · simp

theorem connected_two_zero {p M : ℕ} {x : P 2} (hp : 1 ≤ p) (hM : p-1 ≤ M)
    (hx : Relative 2 M x) : onePair 0 1 p M x = 0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  exact pair_zero (by decide) hx ((pow_dvd_pow delta (by omega : l ≤ M)).trans (dimer_factor hx))

variable {n : ℕ} {i j k m : Fin n}

def Apart (i j k m : Fin n) : Prop := i ≠ k ∧ i ≠ m ∧ j ≠ k ∧ j ≠ m

theorem boost_commute (ha : Apart i j k m) (l : ℕ) (F : Wave n) :
    boost i j l (boost k m l F) = boost k m l (boost i j l F) := by
  obtain ⟨a,b,c,d⟩ := ha
  funext s
  have h : setPair k m (setPair i j s false false) false false =
      setPair i j (setPair k m s false false) false false := by
    funext t
    simp only [setPair,Function.update_apply]
    split_ifs <;> rfl
  simp only [boost,h]
  simp only [setPair,Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c,
    Function.update_of_ne d,Function.update_of_ne a.symm,Function.update_of_ne b.symm,
    Function.update_of_ne c.symm,Function.update_of_ne d.symm]
  rw [mul_left_comm]

theorem disjoint_zero {M l : ℕ} {x : P n} (hx : Relative n M x) (hij : i ≠ j)
    (hkm : k ≠ m) (ha : Apart i j k m)
    (he : (X j - X i)^l ∣ x) (hf : (X m - X k)^l ∣ x) :
    ∃ F ∈ Lifts M x, contact i j (l+1) F = 0 ∧ contact k m (l+1) F = 0 := by
  refine ⟨_,boost_lifts hij l (boost_lifts hkm l (lowest_mem hx)),?_,?_⟩
  · exact boost_zero hij (boost_dvd (lowest_dvd he) k m l)
  · rw [boost_commute ha]
    exact boost_zero hkm (boost_dvd (lowest_dvd hf) i j l)

def Physical (p : ℕ) (x : P n) : Prop :=
  ∀ i j : Fin n, i ≠ j → rename (Equiv.swap i j) x = (-1 : P n)^(p-1) * x

theorem small_factor {n p : ℕ} {x : P (n+1)} (hp : p = 1 ∨ p = 2)
    (hx : Physical p x) {i j : Fin (n+1)} (hne : i ≠ j) : (X j - X i)^(p-1) ∣ x := by
  rcases hp with rfl | rfl
  · simp
  · rw [show 2-1 = (1:ℕ) by rfl,pow_one]
    exact JainDifferenceParity.alternating_difference_dvd i j hne x
      (by simpa using hx i j hne)

end
end FQHEResearch.StaticD05
