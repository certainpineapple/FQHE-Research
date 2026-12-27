import FQHEResearch.ChargedVandermondeExpansion
import FQHEResearch.JainVandermondeExpansion
import FQHEResearch.ChargedPairSpecialization
import FQHEResearch.ChargedB01LiteralSphereInput

namespace FQHEResearch
open MvPolynomial Equiv Equiv.Perm
open scoped BigOperators

abbrev chargedPowerCopies (p s : ℕ) := Fin p→Equiv.Perm (Fin s)

def chargedPowerInputExponent {p s : ℕ} (π : chargedPowerCopies p s) (i : Fin s) : ℕ :=
  ∑ f : Fin p,(π f i).val

noncomputable def chargedPowerCopySign {p s : ℕ} (π : chargedPowerCopies p s) : ℂ :=
  ∏ f : Fin p,((sign (π f):ℤ):ℂ)

theorem chargedPowerInputExponent_bound {p q : ℕ}
    (π : chargedPowerCopies p (q+1)) (i : Fin (q+1)) :
    chargedPowerInputExponent π i≤p*q := by
  unfold chargedPowerInputExponent
  calc
    _≤∑ f : Fin p,q := Finset.sum_le_sum (fun f _=>Nat.le_of_lt_succ (π f i).isLt)
    _=p*q := by simp

/-- Arbitrary-copy expansion of the literal ordered Vandermonde,
for any particle number, including odd N and p=1. -/
theorem chargedVandermonde_power_expansion (p s : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin s) ℂ)^p =
      ∑ π : chargedPowerCopies p s,C (chargedPowerCopySign π)*
        ∏ i : Fin s,(X i : MvPolynomial (Fin s) ℂ)^chargedPowerInputExponent π i := by
  classical
  let T (σ : Equiv.Perm (Fin s)) :=
    JainRowMonomialAction.productTerm (fun i=>(σ i).val) (((sign σ:ℤ):ℂ))
  have he : (chargedVandermonde : MvPolynomial (Fin s) ℂ)=∑ σ,T σ := by
    rw [chargedVandermonde_perm_expansion]
    rfl
  rw [he]
  have hp : (∑ σ,T σ)^p=∏ _ : Fin p,∑ σ,T σ := by simp
  rw [hp,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro π hπ
  unfold T
  rw [JainVandermondeExpansion.productTerm_prod]
  rfl

noncomputable def chargedPowerPairSpectator (p q : ℕ) : MvPolynomial (Fin (q+2)) ℂ :=
  chargedPairCross q^p * (rename (fun j : Fin q=>j.succ.succ)
    (chargedVandermonde : MvPolynomial (Fin q) ℂ))^p

theorem chargedVandermonde_power_two_heads (p q : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin (q+2)) ℂ)^p =
      (chargedDifference (0 : Fin (q+2)) 1)^p * chargedPowerPairSpectator p q := by
  rw [chargedVandermonde_two_heads]
  unfold chargedPowerPairSpectator
  simp only [mul_pow]
  ring

theorem chargedPowerPairSpecialize_spectator (p q : ℕ) (w : ℂ) :
    chargedPairSpecialize q w (chargedPowerPairSpectator p q)=
      (∏ i : Fin q,((X i : MvPolynomial (Fin q) ℂ)-C w)^(2*p))*
      (chargedVandermonde : MvPolynomial (Fin q) ℂ)^p := by
  unfold chargedPowerPairSpectator
  rw [map_mul,map_pow,map_pow,chargedPairSpecialize_cross,
    chargedPairSpecialize_rename_tail,←Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [pow_mul]

/-- Homogeneous sphere Vandermonde p-copy expansion, independently
of affine chart denominators. -/
theorem chargedB01SphereVandermonde_power (p q : ℕ)
    (x φ : Fin (q+1)→ℝ) :
    chargedB01SphereVandermonde q x φ^p =
      ∑ π : chargedPowerCopies p (q+1),chargedPowerCopySign π*
        ∏ i,JainSphereChart.hol (p*q-chargedPowerInputExponent π i)
          (chargedPowerInputExponent π i) (x i) (φ i) := by
  classical
  let T (σ : Equiv.Perm (Fin (q+1))) :=
    ((sign σ:ℤ):ℂ)*∏ i,JainSphereChart.hol (q-(σ i).val) (σ i).val (x i) (φ i)
  change (∑ σ,T σ)^p=_
  have he : (∑ σ,T σ)^p=∏ _ : Fin p,∑ σ,T σ := by simp
  rw [he,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro π hπ
  unfold T chargedPowerCopySign
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i hi
  have hp (S : Finset (Fin p)) :
      (∏ f∈S,JainSphereChart.hol (q-(π f i).val) (π f i).val (x i) (φ i)) =
      JainSphereChart.hol (∑ f∈S,(q-(π f i).val)) (∑ f∈S,(π f i).val) (x i) (φ i) := by
    induction S using Finset.induction_on with
    | empty => simp [JainSphereChart.hol,JainSphereChart.chartMode,JainSphereChart.radialAmp,
        JainSphereAngular.angularMode]
    | @insert f S hf ih =>
      rw [Finset.prod_insert hf,ih,JainSphereChart.hol_mul,
        Finset.sum_insert hf,Finset.sum_insert hf]
  rw [hp]
  have hsum : (∑ f : Fin p,(q-(π f i).val))+(∑ f : Fin p,(π f i).val)=p*q := by
    rw [←Finset.sum_add_distrib]
    have hT (f : Fin p) : q-(π f i).val+(π f i).val=q := by
      omega
    simp_rw [hT]
    simp
  change JainSphereChart.hol (∑ f : Fin p,(q-(π f i).val)) (chargedPowerInputExponent π i) _ _=_
  congr 1
  unfold chargedPowerInputExponent
  omega

end FQHEResearch
