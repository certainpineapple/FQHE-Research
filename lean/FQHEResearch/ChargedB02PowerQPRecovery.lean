import FQHEResearch.ChargedB02PowerQPGrid

namespace FQHEResearch.PowerQP
open Polynomial

noncomputable def originalP (s n : ℕ) : ℂ := ((s*(2*n-1):ℕ):ℂ)

/-- In the physical range, each of the n−d centers contributes at
most 2s to the weighted Eq. 6 determinant. Their sum is therefore
strictly below the Jastrow degree, including the all-trimer edge. -/
theorem weight_ne (s n d : ℕ) (hs : 1≤s) (hd : 1≤d) (hn : 3*d≤n) :
    ((2*d:ℕ):ℂ)*(beta s:ℂ)+((n-3*d:ℕ):ℂ)*(gamma s:ℂ) ≠ originalP s n := by
  have hb : beta s ≤ 2*(s:ℝ) := by
    match s with
    | 0 | 1 | 2 => norm_num [beta]
    | k+3 => simp [beta]
  have hg : gamma s ≤ 2*(s:ℝ) := by
    unfold gamma
    linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hreal : ((2*d:ℕ):ℝ)*beta s+((n-3*d:ℕ):ℝ)*gamma s < ((s*(2*n-1):ℕ):ℝ) := by
    calc
      _ ≤ ((2*d:ℕ):ℝ)*(2*(s:ℝ))+((n-3*d:ℕ):ℝ)*(2*(s:ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))
      _ = ((s*(2*(2*d+(n-3*d))):ℕ):ℝ) := by push_cast; ring
      _ < _ := Nat.cast_lt.mpr (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  intro he
  apply hreal.ne
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,originalP] using he

/-- Finite coefficient inversion at the actual removed flux. Both
decoder matrices are independent of the lower A and B lifts of the
occupied third-shell C monomials. -/
theorem recovery (s n d : ℕ) (hs : 1≤s) (hd : 1≤d) (hn : 3*d≤n)
    (Ahi Bhi : Fin (n+3-d)→ℂ[X]) :
    let P := originalP s n
    (n=3*d → Function.LeftInverse (allDecoder s (2*d-1) (n+3-d) P)
      (allProjection s (2*d-1) (n+3-d) P Ahi Bhi)) ∧
    (3*d<n → Function.LeftInverse (mixedDecoder s (n-3*d-1) (2*d) (n+3-d) P)
      (mixedProjection s (n-3*d-1) (2*d) (n+3-d) P Ahi Bhi)) := by
  dsimp only
  have hp := weight_ne s n d hs hd hn
  constructor
  · intro he
    have hP : ((2*d-1+1:ℕ):ℂ)*(beta s:ℂ)≠originalP s n := by
      rw [show 2*d-1+1=2*d by omega]
      simpa only [show n-3*d=0 by omega,Nat.cast_zero,zero_mul,add_zero] using hp
    exact all_decoder_apply s hs _ _ _ hP Ahi Bhi
  · intro he
    have hP : ((2*d:ℕ):ℂ)*(beta s:ℂ)+((n-3*d-1+1:ℕ):ℂ)*(gamma s:ℂ)≠originalP s n := by
      rwa [show n-3*d-1+1=n-3*d by omega]
    exact mixed_decoder_apply s hs _ _ _ _ hP Ahi Bhi

end FQHEResearch.PowerQP
