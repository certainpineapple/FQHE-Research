import FQHEResearch.JainK01Tensor
import FQHEResearch.JainA05Alternant

/-! Paper II, (II.2). Exchange projection in unbounded coefficient
coordinates and the signed determinant of one-particle matrices. -/

open Equiv MvPolynomial
namespace FQHEResearch.JainK01Alternant
open FQHEResearch
open JainK01Tensor JainA02RelativeIdeal JainA08Occupation JainA08Orbit
open JainA02PhysicalDelta JainA05Alternant JainA05RowPermutation

variable {N p : ℕ}

noncomputable def alt (N p : ℕ) : Coeffs N →ₗ[ℂ] Coeffs N where
  toFun f x := ∑ σ : Perm (Index N), character p σ * f (x ∘ σ)
  map_add' _ _ := by funext x; simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_left_comm c]

def Symmetry (p : ℕ) (f : Coeffs N) : Prop :=
  ∀ (σ : Perm (Index N)) (x : Exp N), f (x ∘ σ) = character p σ * f x

theorem alt_fixed {f : Coeffs N} (hf : Symmetry p f) :
    alt N p f = (Fintype.card (Perm (Index N)) : ℂ) • f := by
  funext x
  unfold Symmetry at hf
  simp only [alt,LinearMap.coe_mk,AddHom.coe_mk,hf,← mul_assoc,character_square,one_mul,
    Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul,Pi.smul_apply]

theorem alt_symmetry (f : Coeffs N) (p : ℕ) : Symmetry p (alt N p f) := by
  intro σ x
  simp only [alt,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  apply Finset.sum_congr rfl
  intro τ _
  rw [show Equiv.mulLeft σ τ = σ*τ from rfl,character_mul,← mul_assoc,← mul_assoc,
    character_square,one_mul]
  rfl

theorem statistics_coordinates (p : ℕ) (f : P N) :
    Statistics p f ↔ Symmetry p (coordinates N f) := by
  rw [statistics_iff]
  have he (σ : Perm (Index N)) (x : Exp N) :
      coordinates N (rename σ f) x = coordinates N f (x ∘ σ) := by
    change coeff (exponent x) (rename σ f) = coeff (exponent (x ∘ σ)) f
    have hd : exponent x = Finsupp.mapDomain σ (exponent (x ∘ σ)) := by
      ext i
      obtain ⟨j,rfl⟩ := σ.surjective i
      rw [Finsupp.mapDomain_apply σ.injective]
      rfl
    rw [hd,coeff_rename_mapDomain _ σ.injective]
  constructor
  · intro h σ x
    rw [← he,h,map_smul]
    rfl
  · intro h σ
    apply coordinates_inj
    funext x
    rw [he,h,map_smul]
    rfl

noncomputable def slater (R : Index N → MatrixRow) (f : P N) : Coeffs N :=
  ∑ σ : Perm (Index N), character 2 σ • applyRows (R ∘ σ) f

theorem slater_alt (hp : 1 ≤ p) (R : Index N → MatrixRow) :
    slater R (Delta N ^ p) = alt N p (applyRows R (Delta N ^ p)) := by
  funext x
  rw [slater,Finset.sum_apply,← Equiv.sum_comp (Equiv.inv (Perm (Index N)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he := apply_rename σ (R ∘ σ.symm) (Delta N ^ p) x
  rw [show (R ∘ σ.symm) ∘ σ = R by funext i; simp,← charged_eq_Delta,
    vandermonde_perm σ hp,charged_eq_Delta,map_smul,Pi.smul_apply,smul_eq_mul] at he
  simp only [Pi.smul_apply,smul_eq_mul,← he,← mul_assoc,character_square,one_mul,
    Equiv.inv_apply]
  simp [character,Perm.sign_inv]
  rfl

theorem duplicate_zero (R : Index N → MatrixRow) (f : P N) {i j : Index N}
    (h : i ≠ j) (he : R i = R j) : slater R f = 0 := by
  have hr : R ∘ swap i j = R := by
    funext a
    by_cases ha : a = i
    · simp [ha,he]
    by_cases hb : a = j
    · simp [hb,he]
    simp [swap_apply_of_ne_of_ne ha hb]
  have hz : slater R f = -slater R f := by
    unfold slater
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft (swap i j))]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [show Equiv.mulLeft (swap i j) σ = swap i j * σ from rfl,character_mul,
      show R ∘ ⇑(swap i j * σ) = R ∘ σ from congrArg (fun F => F ∘ σ) hr]
    rw [show character 2 (swap i j) = -1 by simp [character,Perm.sign_swap h],neg_one_mul,neg_smul]
  exact (smul_eq_zero.mp (show (2 : ℂ) • slater R f = 0 by
    rw [two_smul,← eq_neg_iff_add_eq_zero]; exact hz)).resolve_left (by norm_num)

end FQHEResearch.JainK01Alternant
