import FQHEResearch.JainA05RankStabilityVandermonde
import FQHEResearch.JainA05RankStabilityScale

/-! Paper I, §11. Internal degree d of the cross factor after
multiplication by the common exterior monomial W^d. The two
power words now separate, and no division in the ring is used. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA02RelativeIdeal

variable {N q r : ℕ}

noncomputable def W (q : ℕ) : P q := ∏ i, X i

noncomputable def K (e : Split N q r) (p : ℕ) : Polynomial (P N) :=
  crossPoly (fun i => X (inIdx e i)) (fun j => X (outIdx e j)) p

theorem K_sum (e : Split N q r) (p : ℕ) :
    cross e p = ∑ d ∈ (K e p).support, (K e p).coeff d := by
  have he : (K e p).eval 1 = cross e p := by
    simp only [K,crossPoly,Polynomial.eval_pow,Polynomial.eval_prod,Polynomial.eval_sub,
      Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,mul_one]
    rfl
  rw [← he,Polynomial.eval_eq_sum]
  simp [Polynomial.sum]

theorem powerWord_rename {I : Type*} [Fintype I] (f : Fin (r+1) → Fin (N+1))
    (B : I → P r) (u : List ℕ+) :
    rename f (powerWord B u) = powerWord (fun i => rename f (B i)) u := by
  induction u with
  | nil => exact map_one _
  | cons a u ih =>
    change rename f ((∑ i, B i^a.val) * powerWord B u) =
      (∑ i, (rename f (B i))^a.val) * powerWord (fun i => rename f (B i)) u
    rw [map_mul, map_sum, ih]
    simp only [map_pow]

theorem powerWord_cross (e : Split N q r) (u : List ℕ+) :
    powerWord (crossAtom (fun i => (X (inIdx e i) : P N)) (fun j => X (outIdx e j))) u =
      rename (outIdx e) (powerWord (except X) u : P q) *
        rename (inIdx e) (powerWord X u : P r) := by
  induction u with
  | nil => simp [powerWord]
  | cons a u ih =>
    have hc {I : Type} [Fintype I] (B : I → P N) :
        powerWord B (a::u) = (∑ i, B i^a.val) * powerWord B u := rfl
    rw [powerWord_rename, powerWord_rename] at ih ⊢
    rw [hc,hc,hc,ih,Fintype.sum_prod_type]
    simp only [crossAtom, except, map_prod, rename_X, mul_pow, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring

theorem K_expansion (e : Split N q r) (p d : ℕ) (hp : 1 ≤ p) :
    rename (outIdx e) (W q ^ d) * (K e p).coeff d =
      ∑ u ∈ compositions d, amplitude p u •
        (rename (outIdx e) (W q ^ (p*(r+1)) * powerWord (except X) u) *
         rename (inIdx e) (powerWord X u)) := by
  rw [K,W,map_pow,map_prod]
  simp only [rename_X]
  rw [crossPoly_coeff, Fintype.card_fin, unitCross_expansion _ _ hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [powerWord_cross, mul_smul_comm, map_mul, map_pow, map_prod]
  simp only [rename_X, mul_assoc]

end FQHEResearch.JainA05RankStability.Exterior
