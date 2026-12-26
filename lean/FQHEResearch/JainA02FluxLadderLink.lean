import FQHEResearch.JainA02FluxBasis

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02FluxLadderLink
open FQHEResearch
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis

/-- Actual raising exponent matching, including all untouched
physical coordinates. -/
theorem raising_exponent_iff {N M : ℕ} (i : Fin (N+1)) (a b : Config N M)
    (ha : 0<(a i).val) :
    configExponent b=configExponent a-Finsupp.single i 1 ↔
      sameOutside i a b ∧ (a i).val=(b i).val+1 := by
  classical
  constructor
  · intro h
    constructor
    · intro j hj
      apply Fin.ext
      have he:=congrArg (fun d : Fin (N+1)→₀ℕ=>d j) h
      change (b j).val=(a j).val-Finsupp.single i 1 j at he
      simpa [Finsupp.single_apply,hj,Ne.symm hj] using he.symm
    · have he:=congrArg (fun d : Fin (N+1)→₀ℕ=>d i) h
      change (b i).val=(a i).val-Finsupp.single i 1 i at he
      simp only [Finsupp.single_eq_same] at he
      omega
  · rintro ⟨h,he⟩
    ext j
    by_cases hj:j=i
    · subst j
      change (b i).val=(a i).val-Finsupp.single i 1 i
      simp
      omega
    · change (b j).val=(a j).val-Finsupp.single i 1 j
      simp [Finsupp.single_apply,hj,Ne.symm hj,h j hj]

theorem lowering_exponent_iff {N M : ℕ} (i : Fin (N+1)) (a b : Config N M) :
    configExponent b=Finsupp.single i 1+configExponent a ↔
      sameOutside i a b ∧ (b i).val=(a i).val+1 := by
  classical
  constructor
  · intro h
    constructor
    · intro j hj
      apply Fin.ext
      have he:=congrArg (fun d : Fin (N+1)→₀ℕ=>d j) h
      change (b j).val=Finsupp.single i 1 j+(a j).val at he
      simpa [Finsupp.single_apply,hj,Ne.symm hj] using he.symm
    · have he:=congrArg (fun d : Fin (N+1)→₀ℕ=>d i) h
      change (b i).val=Finsupp.single i 1 i+(a i).val at he
      simpa [Nat.add_comm] using he
  · rintro ⟨h,he⟩
    ext j
    by_cases hj:j=i
    · subst j
      change (b i).val=Finsupp.single i 1 i+(a i).val
      simpa [Nat.add_comm] using he
    · change (b j).val=Finsupp.single i 1 j+(a j).val
      simp [Finsupp.single_apply,hj,Ne.symm hj,h j hj]

/-- Actual chart derivative on configuration basis has
precisely the finite physical matrix entry, including zero
at the lowest boundary. -/
theorem actual_local_raise_entry {N M : ℕ} (i : Fin (N+1)) (a b : Config N M) :
    MvPolynomial.coeff (configExponent b) (chargedPartial i (configMonomial a))=localRaise i b a := by
  classical
  unfold configMonomial
  rw [partial_monomial,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial]
  change ((a i).val:ℂ)*(if configExponent a-Finsupp.single i 1=configExponent b then 1 else 0)=_
  simp only [show (configExponent a-Finsupp.single i 1=configExponent b)↔(configExponent b=configExponent a-Finsupp.single i 1) from eq_comm]
  by_cases h : (a i).val=0
  · have hn : (a i).val≠(b i).val+1 := by omega
    simp [h,localRaise,raiseEntry,hn]
  · simp only [show (configExponent b=configExponent a-Finsupp.single i 1)↔_ from raising_exponent_iff i a b (by omega)]
    unfold localRaise raiseEntry
    by_cases hs : sameOutside i a b <;> by_cases he : (a i).val=(b i).val+1 <;>
      simp [hs,he]

/-- Actual chart lowering entry with the physical flux cap M.
The top orbital has zero outgoing coefficient automatically. -/
theorem actual_local_lower_entry {N M : ℕ} (i : Fin (N+1)) (a b : Config N M) :
    MvPolynomial.coeff (configExponent b)
      (MvPolynomial.C (M:ℂ)*MvPolynomial.X i*configMonomial a-
       (MvPolynomial.X i)^2*chargedPartial i (configMonomial a))=localLower i b a := by
  classical
  unfold configMonomial
  rw [lower_monomial,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial]
  change (M-(a i).val:ℂ)*(if Finsupp.single i 1+configExponent a=configExponent b then 1 else 0)=_
  simp only [show (Finsupp.single i 1+configExponent a=configExponent b)↔(configExponent b=Finsupp.single i 1+configExponent a) from eq_comm]
  simp only [show (configExponent b=Finsupp.single i 1+configExponent a)↔_ from lowering_exponent_iff i a b]
  unfold localLower lowerEntry
  by_cases hs : sameOutside i a b <;> by_cases he : (b i).val=(a i).val+1 <;>
    simp [hs,he]

/-- Actual chart subset raising matches summed local entries
on each physical configuration. -/
theorem actual_raise_matrix_entry {N M : ℕ} (S : Finset (Fin (N+1))) (a b : Config N M) :
    MvPolynomial.coeff (configExponent b) (clusterRaise S (configMonomial a))=raiseMatrix S b a := by
  unfold clusterRaise vectorField raiseMatrix
  simp only [pow_zero,one_mul,MvPolynomial.coeff_sum,actual_local_raise_entry]

theorem actual_lower_matrix_entry {N M : ℕ} (S : Finset (Fin (N+1))) (a b : Config N M) :
    MvPolynomial.coeff (configExponent b) (clusterLower M S (configMonomial a))=lowerMatrix S b a := by
  unfold clusterLower vectorField lowerMatrix
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,MvPolynomial.coeff_sum]
  simp_rw [actual_local_lower_entry]

/-- Flux boundedness on every true basis monomial. Raising
reduces one exponent or vanishes, lowering increases one
exponent only when strictly below M. -/
theorem local_raise_mem_flux {N M : ℕ} (i : Fin (N+1)) (a : Config N M) :
    chargedPartial i (configMonomial a)∈FluxSpace N M := by
  classical
  unfold configMonomial
  rw [partial_monomial]
  intro j
  have h := MvPolynomial.degreeOf_mul_le j (MvPolynomial.C (((configExponent a) i):ℂ)) (MvPolynomial.monomial (configExponent a-Finsupp.single i 1) (1:ℂ))
  rw [MvPolynomial.degreeOf_C,zero_add,MvPolynomial.degreeOf_monomial_eq] at h <;> try norm_num
  apply le_trans h
  simp only [Finsupp.tsub_apply] at *
  change (a j).val-Finsupp.single i 1 j≤M
  have hj:=(a j).isLt
  omega

theorem local_lower_mem_flux {N M : ℕ} (i : Fin (N+1)) (a : Config N M) :
    MvPolynomial.C (M:ℂ)*MvPolynomial.X i*configMonomial a-
      (MvPolynomial.X i)^2*chargedPartial i (configMonomial a)∈FluxSpace N M := by
  classical
  unfold configMonomial
  rw [lower_monomial]
  by_cases h : (a i).val=M
  · change MvPolynomial.C ((M:ℂ)-(a i).val)*_∈_
    simp [h]
  · intro j
    have he := MvPolynomial.degreeOf_mul_le j (MvPolynomial.C ((M:ℂ)-((configExponent a) i:ℂ))) (MvPolynomial.monomial (Finsupp.single i 1+configExponent a) (1:ℂ))
    rw [MvPolynomial.degreeOf_C,zero_add,MvPolynomial.degreeOf_monomial_eq] at he <;> try norm_num
    simp only [map_sub,map_natCast] at he
    apply le_trans he
    simp only [Finsupp.add_apply] at *
    change Finsupp.single i 1 j+(a j).val≤M
    by_cases hj:j=i
    · subst j
      have hi:=(a i).isLt
      simp
      omega
    · have hi:=(a j).isLt
      simp [Finsupp.single_apply,hj,Ne.symm hj]
      omega

end FQHEResearch.JainA02FluxLadderLink
