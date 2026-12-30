import FQHEResearch.StaticD03TKOrders

/-! Exact fixed-denominator arithmetic for the raw ordered contact. -/

namespace FQHEResearch.StaticD03.TK
open StaticD01

def partCoeff (o : Chart.Orb) (b : Bool) : ℤ :=
  if b then (if o.1 then -(o.2:ℤ) else 0) else 1

def multiplier (u : Chart.Pair) (a : Chart.Side) :=
  partCoeff u.1 a.1 * partCoeff u.2 a.2

theorem multiplier_eq (u : Chart.Pair) (a : Chart.Side) :
    (multiplier u a : ℝ) = Chart.scale u a 0 := by
  simp [multiplier, partCoeff, Chart.scale, Chart.coeff]
  split_ifs <;> simp_all

def term (u v : Chart.Product) (k h : ℕ) : ℤ :=
  first u k h * first v k h *
    integral (Chart.exponent u k h 0 0) (Chart.exponent v k h 0 0)

theorem term_eq (u v : Chart.Pair) (hu : small u) (a b : Chart.Side)
    (k h : ℕ) (hk : k+h < 2) :
    (term (Chart.monomial u a) (Chart.monomial v b) k h : ℝ) =
      2^17 * Chart.overlap (Chart.monomial u a) (Chart.monomial v b) k h 0 := by
  rw [term, Int.cast_mul, Int.cast_mul, integral_eq _ _ (small_z u hu a k h)
    (small_bar v b k h), Chart.overlap_zero, jet_low _ _ _ hk, jet_low _ _ _ hk]
  ring

def allTerms (u v : Chart.Product) : ℤ :=
  term u v 0 0 + term u v 1 0 + term u v 0 1

theorem allTerms_eq (u v : Chart.Pair) (hu : small u) (a b : Chart.Side) :
    (allTerms (Chart.monomial u a) (Chart.monomial v b) : ℝ) =
      2^17 * ∑ o : Order 2, Chart.overlap (Chart.monomial u a) (Chart.monomial v b)
        o.val.1.val o.val.2.val 0 := by
  rw [allTerms, Int.cast_add, Int.cast_add, term_eq u v hu a b 0 0 (by decide),
    term_eq u v hu a b 1 0 (by decide), term_eq u v hu a b 0 1 (by decide),
    sum_order, mul_add, mul_add]
  rfl

def sumSide (f : Chart.Side → ℤ) :=
  f (true,true) + f (true,false) + (f (false,true) + f (false,false))

theorem sumSide_eq (f : Chart.Side → ℤ) : (sumSide f : ℝ) = ∑ a, (f a : ℝ) := by
  simp [sumSide, Fintype.sum_prod_type]

def ordered (u v : Chart.Pair) : ℤ :=
  sumSide fun a => sumSide fun b =>
    let r := multiplier u a * multiplier v b
    if r = 0 then 0 else r * allTerms (Chart.monomial u a) (Chart.monomial v b)

theorem ordered_eq (u v : Chart.Pair) (hu : small u) :
    (ordered u v : ℝ) = 2^17 * Chart.contact 2 u v 0 := by
  have hw : Chart.weight 2 0 = 1 := by
    rw [Chart.weight_zero]
    norm_num [planeWeight]
  rw [ordered, Chart.contact, hw, one_mul, sumSide_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sumSide_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [show (if multiplier u a * multiplier v b = 0 then 0 else
      multiplier u a * multiplier v b * allTerms (Chart.monomial u a) (Chart.monomial v b)) =
      multiplier u a * multiplier v b * allTerms (Chart.monomial u a) (Chart.monomial v b)
      by split_ifs with h; simp [h]; rfl,
    Int.cast_mul, Int.cast_mul, multiplier_eq, multiplier_eq, allTerms_eq u v hu]
  ring

end FQHEResearch.StaticD03.TK