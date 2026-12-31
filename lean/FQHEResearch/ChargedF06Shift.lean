import FQHEResearch.JainA05RankStabilitySliceLemma

/-! Paper IV, F06. Separate the temporary clearing exponent L from the
extra flux J needed by the exterior projection. The original cross power
already supplies p times the number of retained particles. -/

namespace FQHEResearch.OrderJump
open JainA05RankStability.Exterior JainA05RowProducts JainA05LocalRows
open JainA02RelativeIdeal

variable {n c d L J q r : ℕ}

theorem shift_short (p b : ℕ) (hj : 0 < J) (hjl : J ≤ L)
    (hd : d < L) (hc : c = b+J) (hdc : d < c) (i : Fin (2*n)) :
    shift b (adjusted L d (base n p i)) =
      leftMul (Polynomial.X^(L-J)) (lowered n c p J d (embed n c i)) := by
  apply shift_injective d
  have hh : 0+d < rowWeight (embed n c i) := by rw [embed_weight]; omega
  have he := shift_lowered p J d (embed n c i) hh
  rw [Nat.zero_add] at he
  rw [shift_left,he, shift_comp, Nat.add_comm b d, ← shift_comp]
  change shift b (rightMul (Polynomial.X^d) (adjusted L d (base n p i))) = _
  rw [right_adjusted hd,shift_left,← first_shift p b hj hc]
  have hpow : (Polynomial.X : Polynomial ℂ)^L =
      Polynomial.X^(L-J) * Polynomial.X^J := by rw [← pow_add,Nat.sub_add_cancel hjl]
  simp only [JainA05RowProducts.leftMul,hpow,mul_assoc]

theorem det_left (R : Fin (q+1) → Row) (j : ℕ) (H : P q) :
    detOn (leftMul (Polynomial.X^j) ∘ R) H = W q^j * detOn R H := by
  rw [detOn_sum,detOn_sum,Finset.mul_sum]
  have hw : W q^j = ∏ i : Fin (q+1), chargedLiftRow i (Polynomial.X^j) := by
    simp [W, ← Finset.prod_pow, chargedLiftRow]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm,hw,← sweep_left_family H (fun _ => Polynomial.X^j)]
  rfl

theorem external_short (e : Layout (2*n) (r+1) (q+1)) (p : ℕ) (hn : 2 ≤ n)
    (hj : 0 < J) (hjl : J ≤ L) (hc : c = p*(r+1)+J) (u : List ℕ+)
    (hu : degreeWord u < L) (hd : degreeWord u < c) (S : BlockRows (2*n) (r+1)) :
    detOn (adjusted L (degreeWord u) ∘ base n p ∘ outside e S) (outWord q (r+1) p u) =
      W q^(L-J) * ∑ T, word (laurentDown n c p) u T (S.valᶜ.map (embed n c)) •
        wedgeDet (clearedPair p q J) ((chargedVandermonde : P q)^p) T := by
  have hs : Safe (degreeWord u) (enlarged e c S).val := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    rw [embed_weight]
    omega
  have he := projectOut_word p J u (enlarged e c S) hs
  have hq := layout_size e
  rw [projectOut,wedgeDet_apply,lowered_zero p J hn (by omega : q+1+(r+1) = 2*n) hc] at he
  rw [outWord,mul_assoc,detOn_W]
  have hR : shift (p*(r+1)) ∘ adjusted L (degreeWord u) ∘ base n p ∘ outside e S =
      leftMul (Polynomial.X^(L-J)) ∘ lowered n c p J (degreeWord u) ∘ inside (enlarged e c S) := by
    rw [← enlarged_order]
    funext i
    exact shift_short p _ hj hjl hu hc hd _
  rw [hR,det_left]
  exact congrArg (W q^(L-J) * ·) he

open MvPolynomial in
theorem coeff_W (j : ℕ) (a : Exp q) (F : P q) :
    coeff (constantExp q j+a) (W q^j * F) = coeff a F := by
  have hw : W q^j = monomial (constantExp q j) 1 := by
    rw [W,← Finset.prod_pow,← prod_X_pow_eq_monomial]
    symm
    calc
      _ = ∏ i, (X i : P q) ^ constantExp q j i := by
        apply Finset.prod_subset (Finset.subset_univ _)
        intro i _ hi
        rw [Finsupp.not_mem_support_iff.mp hi,pow_zero]
      _ = _ := rfl
  rw [hw,coeff_monomial_mul,one_mul]

end FQHEResearch.OrderJump
