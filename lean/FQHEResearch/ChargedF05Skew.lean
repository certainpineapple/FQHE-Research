import FQHEResearch.ChargedF05Deletion

/-! Labelled exchange statistics on the disk and in a finite window. -/

open MvPolynomial Equiv
namespace FQHEResearch.OrbitalWindow
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA08Occupation

variable {p ℓ n : ℕ}

theorem swap_coeff (hp : 1 ≤ p) (he : Even p) {f : P n} (hf : Statistics p f)
    (a : Exp n) {i j : Fin (n+1)} (hij : i ≠ j) :
    coeff a f = -coeff (Finsupp.mapDomain (swap i j) a) f := by
  have ho : Odd (p-1) := Nat.odd_iff.mpr (by rw [Nat.even_iff] at he; omega)
  have hx := coeff_rename_mapDomain _ (swap i j).injective f a
  rw [hf, Perm.sign_swap hij] at hx
  have hc : ((((-1 : ℤˣ) : ℤ) : P n)^(p-1)) = C (-1 : ℂ) := by
    simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,ho.neg_one_pow,map_neg,map_one]
  rw [hc, coeff_C_mul, neg_one_mul] at hx
  exact hx.symm

theorem cut_swap (hp : 1 ≤ p) (he : Even p) {f : P (n+1)} (hf : Statistics p f)
    (i j : Fin ℓ) : cut j (cut i (window ℓ f)) = -cut i (cut j (window ℓ f)) := by
  let z := (0 : Fin (n+2))
  let s := (0 : Fin (n+1)).succ
  have hne : z ≠ s := (Fin.succ_ne_zero _).symm
  funext x
  let a := labels (Fin.cons i (Fin.cons j x) : Fin (n+2) → Fin ℓ)
  let b := labels (Fin.cons j (Fin.cons i x) : Fin (n+2) → Fin ℓ)
  have h : Finsupp.mapDomain (swap z s) a = b := by
    ext k
    obtain ⟨k,rfl⟩ := (swap z s).surjective k
    rw [Finsupp.mapDomain_apply (swap z s).injective]
    cases k using Fin.cases with
    | zero => rw [show (0 : Fin (n+2)) = z from rfl,swap_apply_left]; simp [a,b,z,s,labels]
    | succ k =>
      cases k using Fin.cases with
      | zero =>
        rw [show (0 : Fin (n+1)).succ = s from rfl,swap_apply_right]
        simp [a,b,z,s,labels]
      | succ k =>
        rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (show k.succ.succ ≠ s from fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h))]
        simp [a,b,labels]
  change coeff a f = -coeff b f
  rw [swap_coeff hp he hf a hne,h]

theorem window_skew (hp : 1 ≤ p) (he : Even p) {f : P n} (hf : Statistics p f) :
    Skew _ (window ℓ f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun i => ?_,cut_swap hp he hf⟩
    rw [cut_window]
    exact ih (coefficient_statistics (headSplit n) _ hf)

end FQHEResearch.OrbitalWindow
