import FQHEResearch.JainA05DetectorSplit

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior

variable {N u q : ℕ}

/-- A is the extension of h to the active variables in the given split. -/
def ActsOn (e : Split N u q) (h : P q →ₗ[ℂ] P q) (A : P N →ₗ[ℂ] P N) : Prop :=
  ∀ d F, coefficient e d (A F) = h (coefficient e d F)

theorem ActsOn.pure {e : Split N u q} {h : P q →ₗ[ℂ] P q} {A : P N →ₗ[ℂ] P N}
    (ha : ActsOn e h A) (f : P u) (g : P q) :
    A (rename (outIdx e) f * rename (inIdx e) g) =
      rename (outIdx e) f * rename (inIdx e) (h g) := by
  apply coefficient_ext e
  intro d
  rw [ha _ _,coefficient_pure,coefficient_pure,map_smul]

theorem ActsOn.shifted {e : Split N u q} {h : P q →ₗ[ℂ] P q} {A : P N →ₗ[ℂ] P N}
    (ha : ActsOn e h A) (z t : Fin (N+1) → ℂ) (ht : t ∘ inIdx e = 0)
    (hz : z ∘ outIdx e = t ∘ outIdx e) (d : Exp u) (F : P N) :
    coefficient e d (shift z (A F)) =
      shift (z ∘ inIdx e) (h (coefficient e d (shift t F))) := by
  induction F using pure_induction e with
  | hadd F G hF hG => simp only [map_add,hF,hG]
  | hmul f g =>
    rw [ha.pure,map_mul,shift_rename,shift_rename,coefficient_pure,
      map_mul,shift_rename,shift_rename,coefficient_pure,hz,ht,shift_zero,
      map_smul,map_smul]

theorem ActsOn.read {e : Split N u q} {h : P q →ₗ[ℂ] P q} {A : P N →ₗ[ℂ] P N}
    (ha : ActsOn e h A) (z t : Fin (N+1) → ℂ) (ht : t ∘ inIdx e = 0)
    (hz : z ∘ outIdx e = t ∘ outIdx e) (b : Exp N)
    (D : Exp q → Exp N) (ho : ∀ d, restrictExp (outIdx e) (D d) = restrictExp (outIdx e) b)
    (hi : ∀ d, restrictExp (inIdx e) (D d) = d)
    (F : P N) (H : P q) (hh : ∀ d, coeff (D d) (shift t F) = coeff d H) :
    coeff b (shift z (A F)) =
      coeff (restrictExp (inIdx e) b) (shift (z ∘ inIdx e) (h H)) := by
  have he : coefficient e (restrictExp (outIdx e) b) (shift t F) = H := by
    ext d
    rw [← hh d,coeff_separate e (D d),hi d,ho d]
  rw [coeff_separate e b,ha.shifted z t ht hz,he]

end FQHEResearch.JainA05Detector
