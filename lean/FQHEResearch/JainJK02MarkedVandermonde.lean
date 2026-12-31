import FQHEResearch.JainJK02MarkedDifference
import FQHEResearch.JainJK02EndpointProduct

open scoped BigOperators
namespace FQHEResearch.JainJK02MarkedVandermonde
open JainJK02Squarefree JainJK02MarkedDifference JainJK02EndpointProduct
open JainA02RelativeIdeal JainA02Eq14Factors JainA02PhysicalDelta

variable {N : ℕ}

/-- Signed scalar incidence for the canonical edge e=(i,j), i<j. -/
noncomputable def incidence (z : Fin (N+1)→ℂ) (e : Edge N) (l : Fin (N+1)) : ℂ :=
  if l=e.val.1 then -(z e.val.2-z e.val.1)⁻¹
  else if l=e.val.2 then (z e.val.2-z e.val.1)⁻¹ else 0

noncomputable def incidenceSum (z : Fin (N+1)→ℂ) (l : Fin (N+1)) : ℂ :=
  ∑ e : Edge N, incidence z e l

noncomputable def pairFactor (z : Fin (N+1)→ℂ) (q : ℕ) (e : Edge N) :
    MarkerRing (Fin (N+1)) ℂ :=
  1+(q:MarkerRing (Fin (N+1)) ℂ)*marker e.val.1*marker e.val.2*
    scalar ((z e.val.2-z e.val.1)⁻¹)^2

theorem markedEdge_regroup (z : Fin (N+1)→ℂ) (hz : Function.Injective z)
    (q : ℕ) (e : Edge N) :
    markedShift z ((JainDifferencePrime.difference e.val.1 e.val.2)^q) =
      scalar (z e.val.2-z e.val.1)^q *
      (∏ l:Fin (N+1), (1+((q:MarkerRing (Fin (N+1)) ℂ)*scalar (incidence z e l))*marker l)) *
      pairFactor z q e := by
  have he : e.val.1≠e.val.2 := fun h=> (ne_of_lt e.prop) (congrArg Fin.val h)
  have hd : z e.val.2-z e.val.1≠0 := sub_ne_zero.mpr (hz.ne he.symm)
  rw [markedDifference_pow z _ _ hd]
  unfold pairFactor
  have hh : (∏ l:Fin (N+1), (1+((q:MarkerRing (Fin (N+1)) ℂ)*scalar (incidence z e l))*marker l)) =
      (1+(-(q:MarkerRing (Fin (N+1)) ℂ)*scalar ((z e.val.2-z e.val.1)⁻¹))*marker e.val.1) *
      (1+((q:MarkerRing (Fin (N+1)) ℂ)*scalar ((z e.val.2-z e.val.1)⁻¹))*marker e.val.2) := by
    have hprod := two_endpoint_product e.val.1 e.val.2 he
      (marker (K:=ℂ)) (-(q:MarkerRing (Fin (N+1)) ℂ)*scalar ((z e.val.2-z e.val.1)⁻¹))
      ((q:MarkerRing (Fin (N+1)) ℂ)*scalar ((z e.val.2-z e.val.1)⁻¹))
    rw [← hprod]
    apply Finset.prod_congr rfl
    intro l _
    unfold incidence
    split_ifs <;> simp [mul_neg,neg_mul]
  rw [hh]
  ring

/-- The actual shifted Vandermonde at every positive integral
q, with all singleton factors regrouped by vertex and all
pair factors retained. No assumption on omitted contacts. -/
theorem markedDelta_regroup (z : Fin (N+1)→ℂ) (hz : Function.Injective z) (q : ℕ) :
    markedShift z ((Delta N)^q) =
      (∏ e:Edge N,scalar (z e.val.2-z e.val.1)^q) *
      (∏ l:Fin (N+1), (1+((q:MarkerRing (Fin (N+1)) ℂ)*scalar (incidenceSum z l))*marker l)) *
      (∏ e:Edge N,pairFactor z q e) := by
  unfold Delta
  rw [← Finset.prod_pow,map_prod]
  simp_rw [markedEdge_regroup z hz q]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  rw [regroup_endpoint (marker (K:=ℂ)) (fun i=>by simpa only [pow_two] using marker_square (K:=ℂ) i)]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro l _
  unfold incidenceSum
  rw [map_sum,Finset.mul_sum]

end FQHEResearch.JainJK02MarkedVandermonde
