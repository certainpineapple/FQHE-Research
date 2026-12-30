import FQHEResearch.ChargedB03Project

/-! A coefficient maximum proves the positive projection identity
without a choice of Hilbert norm. At a maximum, every transposition
in the equation has to negate the coefficient. -/

open MvPolynomial
namespace FQHEResearch.SingleHole

variable {k : ℕ} {i j : Fin k} {γ : ℝ}

noncomputable def trans (i j : Fin k) (d : Powers k) := Finsupp.mapDomain (Equiv.swap i j) d

theorem trans_apply (i j : Fin k) (d : Powers k) (r : Fin k) :
    trans i j d r = d (Equiv.swap i j r) := by
  rw [trans,Finsupp.mapDomain_equiv_apply,Equiv.symm_swap]

theorem trans_fixed {d : Powers k} (he : d i = d j) : trans i j d = d := by
  ext r
  rw [trans_apply]
  by_cases hi : r = i
  · simp [hi,he]
  by_cases hj : r = j
  · simp [hj,he]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

def ScalarEq (γ : ℝ) (i j : Fin k) (f : Powers k → ℝ) : Prop :=
  ∀ d, 2*γ * (f d + f (trans i j d)) + ∑ r ∈ others i j, (f d + f (trans i r d)) = 0

theorem ScalarEq.negate {f : Powers k → ℝ} (H : ScalarEq γ i j f) (hg : 1 < γ)
    {d : Powers k} (hd : f d ≠ 0) (hm : ∀ e, f e ^ 2 ≤ f d ^ 2)
    (r : Fin k) (hr : r ≠ i) : f (trans i r d) = -f d := by
  let g (l) := f d * (f d + f (trans i l d))
  have hn (l) : 0 ≤ g l := by
    unfold g
    nlinarith [hm (trans i l d),sq_nonneg (f d + f (trans i l d))]
  have he : 2*γ * g j + ∑ l ∈ others i j, g l = 0 := by
    unfold g
    rw [← Finset.mul_sum,mul_left_comm (2*γ),← mul_add,H d,mul_zero]
  have hs := Finset.sum_nonneg (s:=others i j) (fun l _ => hn l)
  have hp : 0 < 2*γ := by linarith
  have ha := mul_nonneg hp.le (hn j)
  have hz : g r = 0 := by
    by_cases h : r = j
    · subst r
      exact (mul_eq_zero.mp (show 2*γ*g j = 0 by linarith)).resolve_left hp.ne'
    have hr' : r ∈ others i j := by simp [others,h,hr]
    have := Finset.single_le_sum (f:=g) (fun l _ => hn l) hr'
    linarith [hn r]
  exact eq_neg_of_add_eq_zero_left (by
    rw [add_comm]; exact (mul_eq_zero.mp hz).resolve_left hd)

theorem ScalarEq.vanish {f : Powers k → ℝ} (H : ScalarEq γ i j f) (hg : 1 < γ)
    (hk : 3 ≤ k) (hij : i ≠ j) {S : Finset (Powers k)}
    (hs : ∀ d, f d ≠ 0 → d ∈ S) (hb : ∀ d ∈ S, ∀ r, d r ≤ 1) (u : Powers k) :
    f u = 0 := by
  by_contra hu
  obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image S (fun d => f d ^ 2) ⟨u,hs _ hu⟩
  have hne : f d ≠ 0 := by
    have := hmax u (hs _ hu)
    exact fun h => by rw [h] at this; nlinarith [sq_pos_of_ne_zero hu]
  have hm (e) : f e ^ 2 ≤ f d ^ 2 := by
    by_cases he : f e = 0
    · rw [he]; simpa using sq_nonneg (f d)
    exact hmax _ (hs _ he)
  have diff (e : Powers k) (hn : f e ≠ 0) (hm' : ∀ x, f x ^ 2 ≤ f e ^ 2)
      (l : Fin k) (hl : l ≠ i) : e i ≠ e l := by
    intro he
    have hz := H.negate hg hn hm' l hl
    rw [trans_fixed he] at hz
    exact hn (by linarith)
  have hcard : 0 < (others i j).card := by
    rw [others,Finset.card_erase_of_mem (by simp [hij.symm]),Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hcard
  simp only [others,Finset.mem_erase] at hr
  have hij' := diff d hne hm j hij.symm
  have hir' := diff d hne hm r hr.2.1
  have he := H.negate hg hne hm j hij.symm
  have hjr' := diff (trans i j d) (by rw [he]; exact neg_ne_zero.mpr hne)
    (fun e => by rw [he,neg_sq]; exact hm e) r hr.2.1
  rw [trans_apply,trans_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hr.2.1 hr.1] at hjr'
  have := hb d hd i
  have := hb d hd j
  have := hb d hd r
  omega

end FQHEResearch.SingleHole
