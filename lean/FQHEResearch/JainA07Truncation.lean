import FQHEResearch.JainA07Seed

/-! On the six-particle exchange subspace, the common derivative
stops fifteen steps earlier for fermions. This yields the cutoff
in §19, including the bosonic p=1 endpoint. -/

open MvPolynomial
namespace FQHEResearch.JainA07
open JainA01LocalRieszDirection JainA01LocalStatistics JainA01PhysicalPermutations
open JainA02FluxBasis JainA02PhysicalHilbert JainA02LadderAlgebra
open JainA02FluxEigen JainA08Occupation

variable {M p : ℕ}

def limit (p : ℕ) := if Even p then sixCut p - 15 else sixCut p

theorem exchange_stats {x : H 5 M} (hx : x ∈ exchangeSpace p M) :
    Statistics p (polynomial x).val := by
  obtain ⟨f,rfl⟩ := (physicalEquiv 5 M).surjective x
  rw [polynomial,LinearEquiv.symm_apply_apply]
  intro σ
  have he := (exchange_mem p M _).mp hx σ
  rw [permH,transport_apply,← map_smul] at he
  rw [← permFlux_val,(physicalEquiv 5 M).injective he]
  change _ • f.val = _
  rw [Algebra.smul_def,algebraMap_eq,map_pow,map_intCast]

private theorem strict_lower {d : Fin 6 → ℕ} (hd : StrictMono d) :
    15 ≤ ∑ i, d i := by
  have h₁ := hd (show (0:Fin 6) < 1 by decide)
  have h₂ := hd (show (1:Fin 6) < 2 by decide)
  have h₃ := hd (show (2:Fin 6) < 3 by decide)
  have h₄ := hd (show (3:Fin 6) < 4 by decide)
  have h₅ := hd (show (4:Fin 6) < 5 by decide)
  rw [show ∑ i, d i = d 0 + (d 1 + (d 2 + (d 3 + (d 4 + d 5)))) by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]; rfl]
  omega

theorem fermion_floor (hp : 1 ≤ p) (he : Even p) {x : H 5 M}
    (hx : x ∈ exchangeSpace p M) {d : Label 5} (hd : coeff d (polynomial x).val ≠ 0) :
    15 ≤ ∑ i, d i := by
  have h := strict_lower ((sorted_legal hp (exchange_stats hx) hd).2 he)
  simpa only [Function.comp_apply,Equiv.sum_comp] using h

theorem seed_stop (hp : 1 ≤ p) (M : ℕ) :
    descent up (limit p+1) (seed p M) = 0 := by
  let x := descent up (limit p+1) (seed p M)
  have hx : x ∈ exchangeSpace p M := up_iterate (seed_mem _ _) _
  have hz := up_weight (seed_eigen hp M) (limit p+1)
  have h0 : (polynomial x).val = 0 := by
    ext d
    rw [coeff_zero]
    by_contra hn
    have he := zed_coeff x d
    have he' : zed x = _ := hz
    rw [he',polynomial,map_smul,Submodule.coe_smul,coeff_smul,smul_eq_mul] at he
    have hh := mul_right_cancel₀ hn he
    unfold weightAt at hh
    have ha : (sixCut p:ℂ) = ↑(∑ i, d i) + ↑(limit p+1:ℕ) := by
      linear_combination -hh / 2
    have hd : sixCut p = (∑ i, d i) + (limit p+1) := by exact_mod_cast ha
    unfold limit at hd
    split at hd
    · rename_i h
      have hle := fermion_floor hp h hx hn
      omega
    · omega
  have he : polynomial x = 0 := Subtype.ext h0
  exact (physicalEquiv 5 M).symm.injective (he.trans (physicalEquiv 5 M).symm.map_zero.symm)

end FQHEResearch.JainA07