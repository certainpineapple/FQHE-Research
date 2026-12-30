import FQHEResearch.LaughlinE03Ordinary
import FQHEResearch.LaughlinE03Family
import FQHEResearch.LaughlinE03Low
import FQHEResearch.LaughlinE03Sheet

/-! Two evaluations of the same fourth-power moment. All scalar
extensions and changes of basis take place over the quotient itself. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]
variable {s a b m : ℕ} {Z B G : Polynomial R} [Nontrivial R]

theorem basisMoment (hs : s+1 = a+b) (hm : m+b = 2*s) (ha : a ≤ b)
    (hz : Full s Z) (hb : Full b B) (hg : G.natDegree ≤ a) (hc : G.coeff 0 = 1)
    (he : Z*Z = X^m*B) (S : Test R) (ht : ∀ p, S (G*p) = high (2*s) (Z*Z) p)
    (hl : ∀ p, S (B*p) = low m G p) (hunit : IsUnit (Fintype.card (Equiv.Perm (Fin (s+1))) : R)) :
    (mixedMat s Z G).det = -((basisSign s : ℤ) : R) *
      moment (fun i : Fin (s+1) => testMul S (syl b B G i.val)) (delta (s+1) R ^ 3) := by
  have hzz (p : Polynomial R) : S (Z*Z * p) = p.coeff 0 := by
    rw [he, mul_comm (X^m) B, mul_assoc, hl]
    simp only [low, LinearMap.coe_mk, AddHom.coe_mk, coe_mul, coe_pow, coe_X, mul_assoc]
    rw [PowerSeries.coeff_X_pow_mul' _ _ _, if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_invOfUnit, constantCoeff_coe]
    simp
  have h₁ := ordinary_to_mixed S (family s Z G) (family_degree hs ha hz hg)
    (fun i j => isotropic hzz i j)
  rw [family_det hs hm ha hz hb hg hc he] at h₁
  have h₂ := ordinary_moment S (fun i : Fin (s+1) => syl b B G i.val)
  rw [ordinary_det _ (fun _ hi => syl_bound hb hg (by omega) hi), mul_assoc, ← pow_succ',
    moment_C] at h₂
  have h₃ : (Matrix.of fun i j => wr S (family s Z G (.inl i)) (family s Z G (.inr j))).det =
      -(mixedMat s Z G).det := mixed_det hz hzz ht
  rw [h₃, mul_assoc, res, h₂] at h₁
  apply hunit.mul_right_inj.mp
  rw [neg_mul, mul_neg, mul_left_comm, h₁, mul_neg, neg_neg]

end FQHEResearch.LaughlinE03