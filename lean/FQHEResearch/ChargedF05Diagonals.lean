import FQHEResearch.ChargedF05Clearing

/-! Singleton collisions are zeros of the primitive before the
last derivative. Only one derivative can have hit each such pair. -/

open MvPolynomial
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal JainA05LocalRows JainA05RowPermutation
open JainA05RankStability.Exterior JainDifferencePrime

variable {p n : ℕ} {F G : P n}

theorem actRow_dvd (p : ℕ) (r : Row) (i : Fin (n+1)) (h : G ∣ F)
    (hd : G ∣ chargedPartial i F) : G ∣ actRow p r i F :=
  dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right
    (dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right hd _)) _)

theorem actRow_preserve (p : ℕ) (r : Row) (i : Fin (n+1)) (h : G ∣ F)
    (hd : chargedPartial i G = 0) : G ∣ actRow p r i F := by
  apply actRow_dvd _ _ _ h
  obtain ⟨f,rfl⟩ := h
  rw [chargedPartial_mul,hd,zero_mul,zero_add]
  exact dvd_mul_right _ _

theorem actRow_lower (p : ℕ) (r : Row) (i : Fin (n+1)) (h : G^2 ∣ F) :
    G ∣ actRow p r i F := by
  obtain ⟨f,rfl⟩ := h
  rw [sq,mul_assoc]
  apply actRow_dvd _ _ _ (dvd_mul_right _ _)
  rw [chargedPartial_mul]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)

theorem diagonal_primitive (hp : 2 ≤ p) (r : Fin (n+1) → Row)
    (l : List (Fin (n+1))) (hl : l.Nodup) (i j : Fin (n+1)) (hne : i ≠ j)
    (hi : i ∉ l) :
    let H := rows p r l (chargedVandermonde^p)
    difference i j ∣ H ∧ (j ∉ l → difference i j ^ 2 ∣ H) := by
  induction l with
  | nil =>
    have h : difference i j ∣ (chargedVandermonde : P n) := by
      rw [charged_eq_Delta]; exact Delta_pair _ _ hne
    exact ⟨h.trans (dvd_pow_self _ (by omega)),fun _ => (pow_dvd_pow_of_dvd h 2).trans (pow_dvd_pow _ hp)⟩
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    simp only [List.mem_cons,not_or] at hi
    obtain ⟨h₁,h₂⟩ := ih hl hi.2
    by_cases h : j = a
    · subst a
      exact ⟨actRow_lower _ _ _ (h₂ ha),fun hj => False.elim (hj (by simp))⟩
    have hd : chargedPartial a (difference (R:=ℂ) i j) = 0 := by
      simp [difference,chargedPartial_sub,chargedPartial_X,h,hi.1]
    refine ⟨actRow_preserve _ _ _ h₁ hd,fun hj =>
      actRow_preserve _ _ _ (h₂ (fun he => hj (List.mem_cons_of_mem _ he))) ?_⟩
    rw [chargedB01Partial_pow,hd,mul_zero]

end FQHEResearch.OrbitalWindow
