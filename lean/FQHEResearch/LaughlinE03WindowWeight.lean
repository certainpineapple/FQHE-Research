import FQHEResearch.LaughlinE03Realization
import FQHEResearch.LaughlinE01Block

/-! Low weights are scalar power series. High weights are constants
in the quotient. Both vanish outside their own orbital window. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial
open FQHEResearch.Laughlin (Exp Layout join idx)

variable {s a b m : ℕ}

def layout (hs : s+1 = a+b) : Layout (s+1) a b :=
  (finCongr (show s+1 = b+a by omega)).trans (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin b) (Fin a)))

theorem layout_low (hs : s+1 = a+b) (i : Fin a) :
    ((layout hs).symm (.inl i)).val = b+i.val := rfl

theorem layout_high (hs : s+1 = a+b) (j : Fin b) :
    ((layout hs).symm (.inr j)).val = j.val := rfl

def lo (s m : ℕ) (x : Exp a) : PowerSeries ℂ :=
  ∏ i, low m (gen ℂ s a) (X^(i.val + x i))

def hi (s m : ℕ) (y : Exp b) : Q s m :=
  ∏ j, high (2*s) (Zq s m * Zq s m) (X^(j.val + y j))

theorem lo_bound (x : Exp a) (h : lo s m x ≠ 0) (i : Fin a) : x i ≤ m := by
  by_contra ht
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (low_zero _ (by omega))

theorem hi_bound (hm : m+b = 2*s) (y : Exp b) (h : hi s m y ≠ 0) (j : Fin b) :
    m < y j := by
  haveI : Nontrivial (Q s m) := quotient_nontrivial (by omega)
  by_contra ht
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (high_zero (full_Zq s m).square _ ((natDegree_X_pow_le _).trans_lt (by omega)))

theorem testMul_pow {R : Type*} [CommRing R] (L : Test R) (i j : ℕ) :
    testMul L (X^i) (X^j) = L (X^(i+j)) := by rw [pow_add]; rfl

theorem window_low (hs : s+1 = a+b) (i : Fin a) (k : ℕ) :
    window s a b m ((layout hs).symm (.inl i)) (X^k) =
      PowerSeries.map (algebraMap ℂ (Q s m)) (low m (gen ℂ s a) (X^(i.val+k))) := by
  rw [window, layout_low, if_neg (by omega), Nat.add_sub_cancel_left,
    testMul_pow, ← low_map (gen_0 s a), gen_map, Polynomial.map_pow, map_X]

theorem window_high (hs : s+1 = a+b) (j : Fin b) (k : ℕ) :
    window s a b m ((layout hs).symm (.inr j)) (X^k) =
      PowerSeries.C _ (high (2*s) (Zq s m * Zq s m) (X^(j.val+k))) := by
  rw [window, layout_high, if_pos j.isLt, testMul_pow, liftZ, ← high_map (full_Zq s m).square,
    Polynomial.map_mul, Polynomial.map_pow, map_X]

theorem weight_join (hs : s+1 = a+b) (x : Exp a) (y : Exp b) :
    testWeight (window s a b m) (idx (join (layout hs) x y)) =
      PowerSeries.map (algebraMap ℂ (Q s m)) (lo s m x) * PowerSeries.C _ (hi s m y) := by
  rw [testWeight, ← Equiv.prod_comp (layout hs).symm, Fintype.prod_sum_type,
    lo, hi, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [window_low]
    simp [idx, join]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [window_high]
    simp [idx, join]

end FQHEResearch.LaughlinE03