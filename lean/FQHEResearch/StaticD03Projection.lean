import FQHEResearch.StaticD03Input

/-! The normalized inverse of pair projection on the top bare contact
direction. The lift lies in the same physical degree and statistics sector. -/

namespace FQHEResearch.StaticD03.Plane
open MvPolynomial JainDifferencePrime
noncomputable section

def multiplier (l : ℕ) := (2 * ((l:ℂ) + 1))⁻¹

def lifted (l : ℕ) (s : Pattern 2) := C (multiplier l) * lift l s

theorem lifted_degree (l : ℕ) : Degree l (lifted l) := by
  intro s
  have hd : delta.IsHomogeneous 1 := (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)
  have hp : (delta^(l+1)).IsHomogeneous (l+1) := by simpa using hd.pow (l+1)
  unfold lifted lift
  apply IsHomogeneous.C_mul
  simp only [bars, Fin.sum_univ_two]
  split_ifs <;> simp [isHomogeneous_zero, hp, hp.neg]

theorem lifted_statistics (l : ℕ) : Statistics l (lifted l) := by
  intro i j hij s
  rw [lifted, map_mul, rename_C, lift_statistics l i j hij, lifted, mul_left_comm]

theorem lifted_zero (l : ℕ) : Zero l (lifted l) := by
  intro i j hij s
  have ht (t : Pattern 2) : difference i j ^ (l+1) ∣ lifted l t :=
    dvd_mul_of_dvd_right (lift_factor l t i j hij) _
  split_ifs
  · exact (vanish_iff i j hij _ _).mpr (ht s)
  · rw [vanish_iff i j hij, vanish_iff i j hij]
    exact ⟨dvd_add (ht _) (ht _), dvd_trans (pow_dvd_pow _ (Nat.le_succ _))
      (dvd_sub (ht _) (ht _))⟩

theorem lifted_project (l : ℕ) : project (lifted l) = delta^l := by
  have he : project (lifted l) = C (multiplier l) * project (lift l) := by
    simp only [project, lifted, pderiv_C_mul, mul_add]
  have hn : (l:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  have hi : C (multiplier l) * (2 * ((l:P 2) + 1)) = 1 := by
    have h : multiplier l * (2 * ((l:ℂ) + 1)) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) hn)
    simpa only [map_mul, map_natCast, map_ofNat, map_add, map_one] using
      congrArg (C : ℂ →+* P 2) h
  rw [he, project_lift, ← mul_assoc, hi, one_mul]

theorem active_pair_not_zero (l : ℕ) : ¬ Zero l (pure (delta^l)) := by
  intro hz
  have h := hz 0 1 (by decide) (fun _ => false)
  rw [if_pos rfl] at h
  have h' := h l (Nat.lt_succ_self l)
  simp only [pure, if_pos rfl, if_true, active_pair_jet, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_self, mul_one] at h'
  have he := congrArg (MvPolynomial.eval (fun _ => (0:ℂ))) h'
  rw [map_pow, map_ofNat, map_zero] at he
  exact pow_ne_zero l (by norm_num : (2:ℂ) ≠ 0) he

end
end FQHEResearch.StaticD03.Plane