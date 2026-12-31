import FQHEResearch.StaticD05Pair

/-! The two cyclotron corrections supply the full LLL amplitude on
the l-th and higher relative modes. -/

namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section

variable {n l M : ℕ} {i j : Fin n} {F : Wave n} {x : P n}

theorem derivative_remainder (hne : i ≠ j) (hd : (X j - X i)^l ∣ x) :
    (X j - X i)^(l+1) ∣ x + pderiv i (C (multiplier l) * (X j - X i) * x) -
      pderiv j (C (multiplier l) * (X j - X i) * x) := by
  obtain ⟨q,rfl⟩ := hd
  let u : P n := X j - X i
  have hu : C (multiplier l) * u * (u^l*q) = C (multiplier l) * (u^(l+1)*q) := by
    rw [pow_succ']; ring
  have hi : pderiv i u = -1 := by simp [u,hne,hne.symm]
  have hj : pderiv j u = 1 := by simp [u,hne,hne.symm]
  refine ⟨C (multiplier l) * (pderiv i q - pderiv j q), ?_⟩
  change u^l*q + pderiv i (C (multiplier l) * u * (u^l*q)) -
    pderiv j (C (multiplier l) * u * (u^l*q)) = u^(l+1) * _
  rw [hu,pderiv_C_mul,pderiv_C_mul,pderiv_mul,pderiv_mul,pderiv_pow,pderiv_pow,
    Nat.add_sub_cancel,hi,hj,Nat.cast_add,Nat.cast_one]
  linear_combination -(u^l*q) * (projected_multiplier (n := n) l)

theorem boost_matches (hne : i ≠ j) (s : Pattern n)
    (hd : (X j - X i)^l ∣ F (setPair i j s false false)) :
    Matches i j (l+1) (boost i j l F) 0 s := by
  have ht : (X j - X i)^(l+1) ∣
      C (multiplier l) * (X j - X i) * F (setPair i j s false false) := by
    rw [pow_succ',mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) hd) _
  simp only [Matches,regular,leftBar,rightBar,boost_eval hne,tilt,if_true,
    Bool.false_eq_true,if_false,one_mul,zero_mul,neg_mul,Pi.zero_apply,map_zero,
    map_neg,sub_neg_eq_add,sub_zero,add_zero]
  exact ⟨derivative_remainder hne hd,dvd_neg.mpr ht,ht,dvd_zero _⟩

theorem contact_zero (i j : Fin n) (p : ℕ) : contact i j p 0 = 0 := by
  simp [contact,series,regular,leftBar,rightBar,StaticD01.Plane.coeffAt]

theorem boost_zero (hne : i ≠ j) (hd : ∀ s, (X j - X i)^l ∣ F s) :
    contact i j (l+1) (boost i j l F) = 0 := by
  rw [contact_match hne (G := 0) (fun s _ _ => boost_matches hne s (hd _)),contact_zero]

theorem boost_dvd {u : P n} (hd : ∀ s, u ∣ F s) (i j : Fin n) (l : ℕ) :
    ∀ s, u ∣ boost i j l F s := fun _ => dvd_mul_of_dvd_right (hd _) _

theorem lowest_dvd {u : P n} (hd : u ∣ x) : ∀ s, u ∣ lowest x s := by
  intro s
  unfold lowest
  split_ifs
  · exact hd
  · exact dvd_zero _

theorem pair_zero (hne : i ≠ j) (hx : Relative n M x) (hd : (X j - X i)^l ∣ x) :
    onePair i j (l+1) M x = 0 := by
  have hz := boost_zero hne (lowest_dvd hd)
  exact (StaticD03.minimum_eq (boost_lifts hne l (lowest_mem hx)) fun _ _ =>
    hz.le.trans (contact_nonneg i j _)).trans hz

end
end FQHEResearch.StaticD05
