import FQHEResearch.JainA05RankStabilityNative

/-! Paper I, §11. Eliminate the lower-row term of each ordinary
upper row by multilinearity, before relabelling the closed shell. -/

namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05Alternant JainA05RowSweep JainA02RelativeIdeal

variable {p q : ℕ}

theorem localDet_shear (hp : 1 ≤ p) (R : Fin (q+1) → Row) (g : Fin (q+1) → Fin (q+1))
    (c d : Fin (q+1) → ℂ) (hd : ∀ i, d i ≠ 0 → d (g i) = 0) :
    localDet p (fun i => c i • R i + d i • R (g i)) = (∏ i, c i) • localDet p R := by
  let F := (exchange q p).compMultilinearMap
    (sweepRows ((chargedVandermonde : P q)^p))
  have hF (r) : F r = localDet p r := (localDet_exchange hp r).symm
  let w (i) (b : Bool) := if b then d i else c i
  let f (i) (b : Bool) := if b then g i else i
  have he (i) : c i • R i + d i • R (g i) = ∑ b : Bool, w i b • R (f i b) := by
    simp [Fintype.sum_bool, w, f, add_comm]
  rw [← hF]
  simp_rw [he]
  rw [F.map_sum (α := fun _ => Bool) (fun i b => w i b • R (f i b))]
  rw [Finset.sum_eq_single (fun _ => false)]
  · rw [F.map_smul_univ (fun i => w i false) (fun i => R (f i false))]
    exact congrArg ((∏ i, c i) • ·) (hF R)
  · intro b _ hb
    rw [F.map_smul_univ (fun i => w i (b i)) (fun i => R (f i (b i))), hF]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    have hti : b i = true := by simpa using hi
    by_cases hw : ∏ j, w j (b j) = 0
    · rw [hw, zero_smul]
    have hn (j) : w j (b j) ≠ 0 := (Finset.prod_ne_zero_iff.mp hw) j (Finset.mem_univ _)
    have hdi : d i ≠ 0 := by simpa only [w,hti,if_true] using hn i
    have hz := hd i hdi
    have hgi : b (g i) = false := by
      cases h : b (g i)
      · rfl
      · exact False.elim ((hn (g i)) (by simp [w,h,hz]))
    have hne : i ≠ g i := by intro h; rw [← h] at hz; exact hdi hz
    have hv : localDet p (fun j => R (f j (b j))) = 0 := by
      by_contra h
      apply hne
      exact localDet_labels_injective p R (fun j => f j (b j)) h (by simp [f,hti,hgi])
    rw [hv, smul_zero]
  · simp

end FQHEResearch.JainA05RankStability.Exterior
