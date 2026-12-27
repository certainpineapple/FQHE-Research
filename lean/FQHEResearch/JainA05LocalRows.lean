import FQHEResearch.ChargedLiftRow
import FQHEResearch.ChargedDeltaFactor
import FQHEResearch.JainA02OperatorDeterminant
import FQHEResearch.JainA02RelativeIdeal

/-! Paper I, §9. Polynomial rows on s = q+1 particles. Neither
a flux bound nor a total degree bound is imposed on these rows. -/

open Polynomial
open scoped BigOperators
namespace FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02OperatorDeterminant

abbrev Row := ℂ[X] × ℂ[X]

variable {q : ℕ}

noncomputable def localRow (R : Row) (i : Fin (q+1)) : Op (P q) where
  toFun := chargedRowAt i R.1 R.2
  map_add' := chargedRowAt_add i R.1 R.2
  map_smul' a f := by
    simp only [RingHom.id_apply,Algebra.smul_def]
    change chargedRowAt i R.1 R.2 (MvPolynomial.C a * f) =
      MvPolynomial.C a * chargedRowAt i R.1 R.2 f
    simp only [chargedRowAt,chargedPartial_mul,chargedPartial_C]
    ring

noncomputable def localDet (p : ℕ) (r : Fin (q+1) → Row) : P q :=
  operatorDet (fun a i => localRow (r a) i) (List.finRange (q+1)) (chargedVandermonde ^ p)

noncomputable def U (q p : ℕ) : Submodule ℂ (P q) :=
  Submodule.span ℂ (Set.range (localDet (q:=q) p))

theorem localDet_mem (p : ℕ) (r : Fin (q+1) → Row) : localDet p r ∈ U q p :=
  Submodule.subset_span (Set.mem_range_self r)

noncomputable def c (p : ℕ) : ℂ := ((p : ℂ)-1)/2

noncomputable def beta (p : ℕ) : ℂ := 2*(p:ℂ)-c p

noncomputable def E (f : ℂ[X]) : Row := (f,0)

noncomputable def D (p : ℕ) (g : ℂ[X]) : Row := (-C (c p) * g.derivative,g)

theorem E_D_decomposition (p : ℕ) (R : Row) :
    E (R.1 + C (c p) * R.2.derivative) + D p R.2 = R := by
  ext <;> simp [E,D]

end FQHEResearch.JainA05LocalRows
