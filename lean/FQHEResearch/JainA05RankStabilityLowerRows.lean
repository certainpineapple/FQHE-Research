import FQHEResearch.JainA05RankStabilityUp

/-! Paper I, §11. During an external power word of remaining
weight d we represent row i after subtracting d from its index.
This realizes the Laurent computation by polynomial rows. -/

open Polynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows

variable {n c d : ℕ}

noncomputable def topAmp (n p : ℕ) : ℂ := ((p*(2*n-1)+n : ℕ) : ℂ)

noncomputable def topAt (n p L h : ℕ) : Row :=
  topAmp n p • ((X^(h-1),0) : Row) - shiftedD L h

noncomputable def lowered (n c p L d : ℕ) (b : Fin (2*(n+c))) : Row :=
  if b.val+1 < n+c then (X^(b.val-d),0)
  else if b.val+1 = 2*(n+c) then topAt n p L (n+c-d)
  else shiftedD L (b.val+1-(n+c)-d)

def Safe {a : ℕ} (d : ℕ) (S : Finset (Fin (2*a))) : Prop := ∀ i ∈ S, d < rowWeight i

theorem shift_lowered (p L j : ℕ) (b : Fin (2*(n+c))) (hb : d+j < rowWeight b) :
    shift j (lowered n c p L (d+j) b) = lowered n c p L d b := by
  unfold rowWeight at hb
  unfold lowered
  split_ifs with h ht
  · rw [if_pos h] at hb
    rw [shift_e,show b.val-(d+j)+j=b.val-d by omega]
  · rw [if_neg h] at hb
    rw [topAt,topAt,shift_sub,shift_smul,shift_e,shift_shiftedD L _ _ (by omega)]
    rw [show n+c-(d+j)-1+j=n+c-d-1 by omega,show n+c-(d+j)+j=n+c-d by omega]
  · rw [if_neg h] at hb
    rw [shift_shiftedD L _ _ (by omega),
      show b.val+1-(n+c)-(d+j)+j=b.val+1-(n+c)-d by omega]

theorem topAt_pair (n p L h : ℕ) (hh : 0 < h) :
    topAt n p L h = (C (topAmp n p - (h-L:ℂ))*X^(h-1), -X^h) := by
  rw [topAt, shiftedD, if_pos hh]
  simp only [Prod.smul_mk,smul_zero,smul_eq_C_mul,map_sub]
  apply Prod.ext <;> dsimp <;> ring

theorem lowered_zero {q s : ℕ} (p L : ℕ) (hn : 2 ≤ n) (hq : q+1+s = 2*n)
    (hc : c = p*s+L) :
    lowered n c p L 0 = clearedPair p q L := by
  funext b
  simp only [lowered,clearedPair,Nat.sub_zero]
  split_ifs
  · rfl
  · rw [topAt_pair _ _ _ _ (by omega)]
    have he : topAmp n p - ((n+c:ℕ)-L : ℂ) = ((p*q:ℕ):ℂ) := by
      unfold topAmp
      rw [show 2*n-1=q+s by omega, hc]
      push_cast
      ring
    rw [he]
  · rfl

end FQHEResearch.JainA05RankStability.Exterior
