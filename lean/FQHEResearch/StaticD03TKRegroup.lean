import FQHEResearch.StaticD03TKEntries

/-! Move all three pairs to the first two slots before performing the
integer computation. The sign changes on the two legs cancel. -/

namespace FQHEResearch.StaticD03.TK

abbrev W := Chart.Word 3

def withThird (x y : W) : ℤ :=
  if x 2 = y 2 then ordered (x 0,x 1) (y 0,y 1) * (x 2).2.factorial else 0

def swapLast : Sn 3 := Equiv.swap 1 2
def cycle : Sn 3 := Equiv.swap 0 1 * Equiv.swap 1 2

theorem split_raw (x y : W) :
    raw edge₃ x y = withThird x y + withThird (x ∘ swapLast) (y ∘ swapLast) +
      withThird (x ∘ cycle) (y ∘ cycle) := by
  have hw (v z : ℤ) : (if v = 0 then 0 else z * v) = z * v := by
    split_ifs with h <;> simp [*]
  simp only [raw, hw]
  simp [Fin.sum_univ_three, spectators, Fin.prod_univ_three, edge₃,
    Chart.extract, withThird, swapLast, cycle, Equiv.swap_apply_def, mul_ite]

def alt (K : W → W → ℤ) (x y : W) :=
  ∑ i, ∑ j, sign₃ i * sign₃ j * K (x ∘ perm₃ i) (y ∘ perm₃ j)

theorem alt_add (K L : W → W → ℤ) (x y : W) :
    alt (fun a b => K a b + L a b) x y = alt K x y + alt L x y := by
  simp only [alt, mul_add, Finset.sum_add_distrib]

theorem alt_shift (K : W → W → ℤ) (x y : W) (τ : Sn 3) :
    alt (fun a b => K (a ∘ τ) (b ∘ τ)) x y = alt K x y := by
  let e := Equiv.ofBijective perm₃ listing₃.bij
  let f := (e.trans (Equiv.mulRight τ)).trans e.symm
  have hp (i) : perm₃ (f i) = perm₃ i * τ := e.apply_symm_apply (perm₃ i * τ)
  have hs (i) : sign₃ i = (Equiv.Perm.sign (perm₃ i) : ℤ) := by
    have h := listing₃.character i
    simp [Chart.exchange] at h
    exact h
  have ht (i j) : sign₃ i * sign₃ j = sign₃ (f i) * sign₃ (f j) := by
    rw [hs, hs, hs, hs, hp, hp, map_mul, map_mul, Units.val_mul, Units.val_mul, mul_mul_mul_comm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h|h <;> simp [h]
  exact Fintype.sum_equiv f _ _ fun i => Fintype.sum_equiv f _ _ fun j =>
    by rw [ht, hp, hp]; rfl

theorem raw_reduced (x y : W) :
    signedRaw edge₃ perm₃ sign₃ x y = 3 * alt withThird x y := by
  change alt (raw edge₃) x y = _
  have he : raw edge₃ = fun x y => withThird x y +
      withThird (x ∘ swapLast) (y ∘ swapLast) + withThird (x ∘ cycle) (y ∘ cycle) :=
    funext fun x => funext (split_raw x)
  rw [he, alt_add, alt_add, alt_shift, alt_shift]
  ring

end FQHEResearch.StaticD03.TK