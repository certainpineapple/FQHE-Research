import FQHEResearch.StaticD03Modes

/-! Recover each bar coefficient of a zero-energy pair, including
the redundant second relative-bar derivative. -/

namespace FQHEResearch.StaticD03.Chart
open Plane
noncomputable section

variable {n l k h : ℕ} {ι : Type} [Fintype ι] {i j : Fin (n+1)}

def setPair (i j : Fin (n+1)) (b : Pattern (n+1)) (q : Side) : Pattern (n+1) :=
  fun r => if r = i then q.1 else if r = j then q.2 else b r

theorem background_set (i j : Fin (n+1)) (u : Word (n+1)) (b : Pattern (n+1)) (q : Side) :
    background i j u (setPair i j b q) = background i j u b := by
  refine Finset.prod_congr rfl fun r hr => ?_
  have hj := (Finset.mem_erase.mp hr).1
  have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
  simp [setPair, hi, hj]

theorem sample_set (u : ι → Word (n+1)) (x : ι → ℝ) (i j : Fin (n+1))
    (b : Pattern (n+1)) (q r : Side) (k : ℕ) :
    sample u x i j (setPair i j b q) k r = sample u x i j b k r := by
  simp only [sample, background_set]

def BarData (g : Side → P n) (k l : ℕ) : Prop :=
  g (false,false) = 0 ∧ g (true,true) = 0 ∧
    g (false,true) + g (true,false) = 0 ∧ (k < l → g (false,true) - g (true,false) = 0)

theorem bar_data (u : ι → Word (n+1)) (x : ι → ℝ) (hij : i ≠ j)
    (hz : PairZero l (superpose u x) i j) (hk : k < l+1) (b : Pattern (n+1)) :
    BarData (sample u x i j b k) k l := by
  have hd (a : Bool) : sample u x i j b k (a,a) = 0 := by
    have H := hz (setPair i j b (a,a))
    have h' : setPair i j b (a,a) i = setPair i j b (a,a) j := by
      simp [setPair, hij.symm]
    rw [if_pos h'] at H
    have HE := H k hk
    rw [sample_coeff u x hij, sample_set] at HE
    simpa only [setPair, if_pos rfl, if_true, if_neg hij.symm] using HE
  let b' := setPair i j b (false,true)
  have hb : b' i = false := by simp [b', setPair]
  have hb' : b' j = true := by simp [b', setPair, hij.symm]
  have H := hz b'
  rw [if_neg (by simp [hb,hb'])] at H
  refine ⟨hd false, hd true, ?_, ?_⟩
  · have HA := H.1 k hk
    rw [map_add, Polynomial.coeff_add, sample_coeff u x hij, sample_swap u x hij, hb, hb'] at HA
    simpa only [b', sample_set] using HA
  · intro ht
    have HS := H.2 k ht
    rw [map_sub, Polynomial.coeff_sub, sample_coeff u x hij, sample_swap u x hij, hb, hb'] at HS
    simpa only [b', sample_set] using HS

theorem signs_above {a b h : ℕ} (hh : a+b < h) : signs a b h = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : a < i
  · simp [Nat.choose_eq_zero_of_lt hi]
  · simp [Nat.choose_eq_zero_of_lt (show b < h-i by omega)]

end
end FQHEResearch.StaticD03.Chart

namespace FQHEResearch.StaticD03.Chart
open Plane
noncomputable section

variable {n l k h : ℕ} {ι : Type} [Fintype ι] {i j : Fin (n+1)}

theorem readout_high (x : ℝ) (u : Pair) (z y : P n) (k h d : ℕ) (ht : 2 < h+d) :
    readout x u z y k h d = 0 := by
  rw [readout_sum]
  apply Finset.sum_eq_zero
  intro q _
  split_ifs with he
  · have hb (a : Bool) : digit a ≤ 1 := by cases a <;> decide
    rw [signs_above (by have := hb q.1; have := hb q.2; omega), map_zero, zero_mul]
  · rfl

theorem readout_second (x : ℝ) (u : Pair) (z y : P n) (k : ℕ) :
    readout x u z y k 2 0 = -part x u z y k (true,true) := by
  have h₁ : signs 0 0 2 = 0 := signs_above (by decide)
  have h₂ : signs 0 1 2 = 0 := signs_above (by decide)
  have h₃ : signs 1 0 2 = 0 := signs_above (by decide)
  have h₄ : signs 1 1 2 = -1 := by norm_num [signs, Finset.sum_range_succ]
  simp [readout_sum, Fintype.sum_prod_type, digit, h₁,h₂,h₃,h₄]

theorem readout_middle (x : ℝ) (u : Pair) (z y : P n) (k : ℕ) :
    readout x u z y k 1 1 = 0 := by
  have h₁ : signs 1 1 1 = 0 := by norm_num [signs, Finset.sum_range_succ]
  simp [readout_sum, Fintype.sum_prod_type, digit, h₁]

theorem readout_of_pair (u : ι → Word (n+1)) (x : ι → ℝ) (hij : i ≠ j)
    (hz : PairZero l (superpose u x) i j) (hk : k+h < l+1) (b : Pattern (n+1)) (d : ℕ) :
    ∑ r, readout (x r) (u r i, u r j) (center i j) (background i j (u r) b) k h d = 0 := by
  obtain ⟨h₀,h₁,ha,hs⟩ := bar_data u x hij hz (k := k) (by omega) b
  by_cases hh : 2 < h+d
  · exact Finset.sum_eq_zero fun _ _ => readout_high _ _ _ _ _ _ _ hh
  have hd : h = 0 ∧ d = 0 ∨ h = 0 ∧ d = 1 ∨ h = 0 ∧ d = 2 ∨
      h = 1 ∧ d = 0 ∨ h = 1 ∧ d = 1 ∨ h = 2 ∧ d = 0 := by omega
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [readout_00, sample] using h₀
  · simpa only [readout_add, Finset.sum_add_distrib, sample] using ha
  · simpa only [readout_11, sample] using h₁
  · simpa only [readout_sub, Finset.sum_sub_distrib, sample] using hs (by omega)
  · simp only [readout_middle, Finset.sum_const_zero]
  · simp only [readout_second, Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr h₁

end
end FQHEResearch.StaticD03.Chart