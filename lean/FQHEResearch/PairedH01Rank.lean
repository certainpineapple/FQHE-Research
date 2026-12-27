import FQHEResearch.PairedH01Direction

open scoped BigOperators
namespace FQHEResearch.PairedH01
open Polynomial
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainCuspShiftedPowers

/-- A cusp row G and m translates P T^j give m+1 independent
functionals as soon as G is not a multiple of P. -/
theorem rank_bound (k p m : ℕ) (hp : 0 < p) (t : Parameter)
    (P : ℂ[X]) (hne : P ≠ 0)
    (G : Module.Dual ℂ (W k p)) (hg : G ∈ (kernel k p t).dualAnnihilator)
    (hdiv : ¬ P ∣ sectionMap k p hp G)
    (L : Fin m → Module.Dual ℂ (W k p))
    (hl : ∀ j, L j ∈ (kernel k p t).dualAnnihilator)
    (hs : ∀ j, sectionMap k p hp (L j) = P*T^j.val) :
    Module.finrank ℂ (kernel k p t) + (1+m) ≤ (k+4)/2 := by
  letI := finiteW k p hp
  let U := (kernel k p t).dualAnnihilator
  let J : (ℂ × (Fin m → ℂ)) →ₗ[ℂ] U :=
    { toFun := fun a => ⟨a.1 • G + ∑ j, a.2 j • L j,
        U.add_mem (U.smul_mem _ hg) (U.sum_mem (fun j _ => U.smul_mem _ (hl j)))⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          Submodule.coe_add]
        abel
      map_smul' := by
        intro r a
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          Submodule.coe_smul_of_tower, RingHom.id_apply, smul_add, Finset.smul_sum, smul_smul] }
  have hi : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    rintro ⟨c,a⟩ hz
    have he := congrArg (fun z : U => sectionMap k p hp z.val) hz
    change sectionMap k p hp (c • G + ∑ j, a j • L j) = sectionMap k p hp 0 at he
    simp only [map_add, map_smul, map_sum, map_zero, hs, Algebra.smul_def] at he
    have he' : C c * sectionMap k p hp G + P * shiftedPolynomial a = 0 := by
      unfold shiftedPolynomial
      rw [Finset.mul_sum]
      refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl (fun j _ => ?_))) he
      change P * (C (a j) * T ^ j.val) = C (a j) * (P * T ^ j.val)
      ring
    have hc : c = 0 := by
      by_contra hn
      apply hdiv
      refine ⟨-C c⁻¹ * shiftedPolynomial a, ?_⟩
      apply mul_left_cancel₀ (show C c ≠ 0 by exact C_ne_zero.mpr hn)
      rw [eq_neg_of_add_eq_zero_left he']
      have hcc : C c * C c⁻¹ = (1:ℂ[X]) := by rw [← map_mul, mul_inv_cancel₀ hn, map_one]
      linear_combination P * shiftedPolynomial a * hcc
    subst c
    rw [map_zero, zero_mul, zero_add] at he'
    have ha : a = 0 := by
      apply shiftedPolynomial_injective m
      rw [(mul_eq_zero.mp he').resolve_left hne]
      simp [shiftedPolynomial]
    rw [ha]
    rfl
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hb
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (kernel k p t)
  rw [(original_W_eq_Z k p hp).2.1] at hd
  exact (Nat.add_le_add_left hb _).trans hd.le

end FQHEResearch.PairedH01
