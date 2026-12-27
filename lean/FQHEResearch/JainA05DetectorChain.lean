import FQHEResearch.JainA05DetectorWeighted

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior JainA05LocalRows JainA05RowSweep JainA05RowProducts JainA02OperatorDeterminant

variable {q m p : ℕ}

/-- Center weights surviving on each active variable. -/
noncomputable def G (p : ℕ) (w : Fin m → ℂ) : Polynomial ℂ :=
  ∏ i, factor (w i) (2*p)

noncomputable def pairs (p : ℕ) (R : Fin (q+1) → Row) :
    (m : ℕ) → (Fin m → ℂ) → (Fin m → Polynomial ℂ) → Fin (q + 2*m + 1) → Row
  | 0, _, _ => R
  | m+1, w, r =>
    let t := dedicated p (w 0) (r 0)
    prepend (E t) (prime p t) (pairs p R m (w ∘ Fin.succ) (r ∘ Fin.succ))

noncomputable def positions (z : Fin (q+1) → ℂ) :
    (m : ℕ) → (Fin m → ℂ) → Fin (q + 2*m + 1) → ℂ
  | 0, _ => z
  | m+1, w => prepend (w 0) (w 0) (positions z m (w ∘ Fin.succ))

noncomputable def powers (p : ℕ) (d : Exp q) :
    (m : ℕ) → (Fin m → Perm (Fin 3)) → Exp (q + 2*m)
  | 0, _ => d
  | m+1, σ =>
    ((powers p d m (σ ∘ Fin.succ)).cons (rightOrder p (σ 0))).cons (leftOrder p (σ 0))

noncomputable def amplitude (p : ℕ) :
    (m : ℕ) → (Fin m → ℂ) → (Fin m → Polynomial ℂ) → Polynomial ℂ → ℂ
  | 0, _, _, _ => 1
  | m+1, w, r, W =>
    (2 * ((r 0).eval (w 0))^2 * (W.eval (w 0))^2) *
      amplitude p m (w ∘ Fin.succ) (r ∘ Fin.succ) (W * factor (w 0) (2*p))

theorem pairs_high (w : Fin m → ℂ) (r : Fin m → Polynomial ℂ)
    (R : Fin (q+1) → Row) (x : ℂ) (hr : ∀ i, factor x (p+1) ∣ r i)
    (hR : ∀ i, High p x (R i)) (j : Fin (q + 2*m + 1)) : High p x (pairs p R m w r j) := by
  induction m with
  | zero => exact hR j
  | succ m ih =>
    have hh := dvd_mul_of_dvd_right (hr 0) (factor (w 0) (ell p))
    rw [pairs]
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun l => ?_) i) j
    · exact ⟨hh,dvd_zero _⟩
    · exact ⟨dvd_zero _,dvd_mul_of_dvd_right hh _⟩
    · rw [prepend_succ]
      exact ih _ _ (fun l => hr l.succ) _

theorem amplitude_ne (w : Fin m → ℂ) (r : Fin m → Polynomial ℂ)
    (hw : Function.Injective w) (hr : ∀ i, (r i).eval (w i) ≠ 0)
    (W : Polynomial ℂ) (hW : ∀ i, W.eval (w i) ≠ 0) : amplitude p m w r W ≠ 0 := by
  induction m generalizing W with
  | zero => simp [amplitude]
  | succ m ih =>
    rw [amplitude]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (hr 0)))
      (pow_ne_zero _ (hW 0))) (ih _ _ (hw.comp (Fin.succ_injective _)) (fun i => hr i.succ) _ ?_)
    intro i
    rw [Polynomial.eval_mul]
    apply mul_ne_zero (hW i.succ)
    simp only [factor,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hw.ne (Fin.succ_ne_zero i)))

theorem chain (hp : 1 ≤ p) (w : Fin m → ℂ) (r : Fin m → Polynomial ℂ)
    (R : Fin (q+1) → Row) (hr : ∀ i j, i ≠ j → factor (w i) (p+1) ∣ r j)
    (hR : ∀ i j, High p (w i) (R j))
    (W : Polynomial ℂ) (z : Fin (q+1) → ℂ) (d : Exp q) (σ : Fin m → Perm (Fin 3)) :
    coeff (powers p d m σ)
      (shift (positions z m w) (det (J (q + 2*m) p W) (pairs p R m w r))) =
      ((∏ i, edge p (σ i)) * amplitude p m w r W) *
        coeff d (shift z (det (J q p (W * G p w)) R)) := by
  induction m generalizing W with
  | zero => simp [G,positions,powers,pairs,amplitude]
  | succ m ih =>
    have ht := pairs_high (w ∘ Fin.succ) (r ∘ Fin.succ) R (w 0)
      (fun i => hr 0 i.succ (Ne.symm (Fin.succ_ne_zero _))) (hR 0)
    refine (weighted_read hp (σ 0) (w 0) (positions z m (w ∘ Fin.succ))
      (powers p d m (σ ∘ Fin.succ)) W (r 0) _ ht).trans ?_
    have hh := ih (w ∘ Fin.succ) (r ∘ Fin.succ)
      (fun i j h => hr _ _ ((Fin.succ_injective _).ne h))
      (fun i => hR i.succ) (W * factor (w 0) (2*p)) (σ ∘ Fin.succ)
    have hg : G p w = factor (w 0) (2*p) * G p (w ∘ Fin.succ) := Fin.prod_univ_succ _
    rw [hh,hg,← mul_assoc W,amplitude,Fin.prod_univ_succ]
    simp only [Function.comp_apply]
    ring

end FQHEResearch.JainA05Detector
