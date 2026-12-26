import FQHEResearch.JainSixBlockDependence

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainSixCoefficientFactor
open FQHEResearch.JainSixLeadingRows
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixCanonicalFrame
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixVandermondeFamily
open FQHEResearch.JainSixBlockDependence
open FQHEResearch.JainSlaterGroups
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainSlaterFrame

theorem assemble_sign {n : ℕ} (a : Equiv.Perm (Block n true))
    (b : Equiv.Perm (Block n false)) :
    sign (assemble a b)=sign a*sign b := by
  unfold assemble
  rw [← Equiv.trans_assoc]
  change sign ((((partition n).symm).symm.trans (Equiv.sumCongr a b)).trans (partition n).symm) = _
  rw [sign_symm_trans_trans,sign_sumCongr]

theorem assembled_family_sign {n q : ℕ} (a : Fin q→Equiv.Perm (Block n true))
    (b : Fin q→Equiv.Perm (Block n false)) :
    vandermondeSign (assembleFamily a b)=
      (∏ f,((sign (a f):ℤ):ℝ))*(∏ f,((sign (b f):ℤ):ℝ)) := by
  unfold vandermondeSign assembleFamily
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro f _
  rw [assemble_sign]
  simp

/-- Real value of the permutation sign has exact square one;
same identity as the accepted JainSlaterFactor alignment. -/
theorem six_sign_square {n : ℕ} (p : Equiv.Perm (Part n)) :
    ((sign p:ℤ):ℝ)*((sign p:ℤ):ℝ)=1 := by
  have h : sign p*sign p=1 := calc
    _ = sign p*sign (p⁻¹) := congrArg (sign p*·) (sign_inv p).symm
    _ = _ := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [← Int.cast_mul,← Units.val_mul,h]
  simp

noncomputable def insideFunction {n q : ℕ} (S : Finset ℕ) (M : ℝ) (m : Part n→ℕ)
    (a : Fin q→Equiv.Perm (Block n true)) : ℝ :=
  (∏ f,((sign (a f):ℤ):ℝ))*
    blockDet S true M (assembleFamily a (fun _=>Equiv.refl _)) m

noncomputable def outsideFunction {n q : ℕ} (S : Finset ℕ) (M : ℝ) (m : Part n→ℕ)
    (b : Fin q→Equiv.Perm (Block n false)) : ℝ :=
  (∏ f,((sign (b f):ℤ):ℝ))*
    blockDet S false M (assembleFamily (fun _=>Equiv.refl _) b) m

/-- A literal actual signed term separates into two functions
of independent internal/external q-copy assignments. -/
theorem assembled_signed_term {n q : ℕ} (S : Finset ℕ) (hS : AlignExists n S)
    (M : ℝ) (m : Part n→ℕ) (a : Fin q→Equiv.Perm (Block n true))
    (b : Fin q→Equiv.Perm (Block n false)) :
    vandermondeSign (assembleFamily a b)*
      (restrictedSlater (outputRestrictedMatrix M (assembleFamily a b) m)
        (sixRows S) sixCols).det =
      ((sign (canonicalBase n S):ℤ):ℝ)*insideFunction S M m a*outsideFunction S M m b := by
  let D := (restrictedSlater (outputRestrictedMatrix M (assembleFamily a b) m)
        (sixRows S) sixCols).det
  let s : ℝ := ((sign (canonicalBase n S):ℤ):ℝ)
  have hs : s*s=1 := six_sign_square (canonicalBase n S)
  have hsplit := assembled_restricted_split S hS M a b m
  change s*D=
    blockDet S false M (assembleFamily (fun _=>Equiv.refl _) b) m*
    blockDet S true M (assembleFamily a (fun _=>Equiv.refl _)) m at hsplit
  have hD : D=s*(
    blockDet S false M (assembleFamily (fun _=>Equiv.refl _) b) m*
    blockDet S true M (assembleFamily a (fun _=>Equiv.refl _)) m) := by
    rw [← hsplit,← mul_assoc,hs,one_mul]
  change vandermondeSign (assembleFamily a b)*D=s*insideFunction S M m a*outsideFunction S M m b
  rw [assembled_family_sign,hD]
  unfold insideFunction outsideFunction
  ring

/-- Exact sum over every actual preserving Vandermonde family;
the full independent block product follows from the explicit
finite family bijection, not an assumed rank factorization. -/
theorem preserving_restricted_sum {n q : ℕ} (S : Finset ℕ) (hS : AlignExists n S)
    (M : ℝ) (m : Part n→ℕ) :
    (∑ p : Fin q→Preserving n,
      vandermondeSign (fun f=>(p f).val)*
        (restrictedSlater (outputRestrictedMatrix M (fun f=>(p f).val) m) (sixRows S) sixCols).det)=
      ((sign (canonicalBase n S):ℤ):ℝ)*
        (∑ a : Fin q→Equiv.Perm (Block n true),insideFunction S M m a)*(∑ b : Fin q→Equiv.Perm (Block n false),outsideFunction S M m b) := by
  classical
  calc
    _ = ((sign (canonicalBase n S):ℤ):ℝ)*
      ∑ p : Fin q→Preserving n,
        insideFunction S M m (fun f=>(blockPermEquiv n (p f)).1)*
        outsideFunction S M m (fun f=>(blockPermEquiv n (p f)).2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      let a := fun f=>(blockPermEquiv n (p f)).1
      let b := fun f=>(blockPermEquiv n (p f)).2
      have hp : (fun f=>(p f).val)=assembleFamily a b := by
        funext f
        exact partition_perm (p f).val (p f).prop
      rw [hp,assembled_signed_term S hS M m a b]
      ring
    _ = _ := by rw [independent_family_sum n q]; ring

/-- A nonpreserving Vandermonde family cannot contribute a
Slater term at the actual first-six minimum, for either selected
row set. This is the actual omitted-family zero proof. -/
theorem nonpreserving_restricted_zero {n q : ℕ} (hq : 1≤q) (hn : 3≤n)
    (M : ℝ) (π : Fin q→Equiv.Perm (Part n)) (m : Part n→ℕ)
    (hdeg : (∑ c : Fin 3×Bool,m (prefixEmbed hn c))=15*q+9)
    (hπ : ¬ ∀ f i,sixCols (π f i)=sixCols i) (S : Finset ℕ) :
    (restrictedSlater (outputRestrictedMatrix M π m) (sixRows S) sixCols).det=0 := by
  classical
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hnot : ¬ ∀ c,shiftedOutput π σ c=m c := by
    intro hm
    have hV := (six_actual_saturation hq hn π σ m hm hdeg).1
    apply hπ
    intro f i
    exact prefix_preserves_six hn (π f) (hV f) i
  obtain ⟨i,hi⟩ := not_forall.mp hnot
  have hA : outputRestrictedMatrix M π m (σ i) i=0 := by
    have he : inputExponent π i+(rowLabel (σ i)).val≠m i := by simpa [shiftedOutput] using hi
    simp [outputRestrictedMatrix,he]
  have hz : (∏ j,restrictedSlater (outputRestrictedMatrix M π m) (sixRows S) sixCols (σ j) j)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [restrictedSlater,hA])
  simp [hz]

def preserveFamilyEquiv (n q : ℕ) :
    (Fin q→Preserving n) ≃ {π : Fin q→Equiv.Perm (Part n) // ∀ f i,sixCols (π f i)=sixCols i} where
  toFun p := ⟨fun f=>(p f).val,fun f=>(p f).prop⟩
  invFun p f := ⟨p.val f,p.prop f⟩
  left_inv p := by funext f; rfl
  right_inv p := Subtype.ext rfl

/-- Full unrestricted family sum equals the product of independent
block sums at six degree; every excluded family has zero term. -/
theorem actual_restricted_family_sum {n q : ℕ} (hq : 1≤q) (hn : 3≤n)
    (S : Finset ℕ) (hS : AlignExists n S) (M : ℝ) (m : Part n→ℕ)
    (hdeg : (∑ c : Fin 3×Bool,m (prefixEmbed hn c))=15*q+9) :
    (∑ π : Fin q→Equiv.Perm (Part n),
      vandermondeSign π*(restrictedSlater (outputRestrictedMatrix M π m) (sixRows S) sixCols).det)=
      ((sign (canonicalBase n S):ℤ):ℝ)*
        (∑ a : Fin q→Equiv.Perm (Block n true),insideFunction S M m a)*(∑ b : Fin q→Equiv.Perm (Block n false),outsideFunction S M m b) := by
  classical
  let P := fun π : Fin q→Equiv.Perm (Part n)=>∀ f i,sixCols (π f i)=sixCols i
  let F := fun π : Fin q→Equiv.Perm (Part n)=>
    vandermondeSign π*(restrictedSlater (outputRestrictedMatrix M π m) (sixRows S) sixCols).det
  change (∑ π,F π)=_
  have he : (∑ π,F π)=∑ π∈Finset.univ.filter P,F π := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro π _
    by_cases h : P π
    · rw [if_pos h]
    · have hz := nonpreserving_restricted_zero hq hn M π m hdeg h S
      rw [if_neg h]
      simp [F,hz]
  rw [he,Finset.sum_subtype (p:=P) (Finset.univ.filter P) (by intro i; simp) F]
  rw [← (preserveFamilyEquiv n q).sum_comp]
  exact preserving_restricted_sum S hS M m

/-- Each of the two possible six-row choices contributes one
actual internal sum times one external sum; unavailable row
choice contributes zero. This is the native q coefficient
regrouping before the M-dependent internal row rebase. -/
noncomputable def separatedContribution {n q : ℕ} (S : Finset ℕ) (M : ℝ) (m : Part n→ℕ) : ℝ := by
  classical
  exact if AlignExists n S then
    ((sign (canonicalBase n S):ℤ):ℝ)*(∑ a : Fin q→Equiv.Perm (Block n true),insideFunction S M m a)*
      (∑ b : Fin q→Equiv.Perm (Block n false),outsideFunction S M m b)
  else 0

theorem restricted_sum_contribution {n q : ℕ} (hq : 1≤q) (hn : 3≤n)
    (S : Finset ℕ) (M : ℝ) (m : Part n→ℕ)
    (hdeg : (∑ c : Fin 3×Bool,m (prefixEmbed hn c))=15*q+9) :
    (∑ π : Fin q→Equiv.Perm (Part n),
      vandermondeSign π*(restrictedSlater (outputRestrictedMatrix M π m) (sixRows S) sixCols).det)=
      separatedContribution (q:=q) S M m := by
  classical
  unfold separatedContribution
  by_cases hS : AlignExists n S
  · rw [if_pos hS,actual_restricted_family_sum hq hn S hS M m hdeg]
  · rw [if_neg hS]
    apply Finset.sum_eq_zero
    intro π _
    rw [no_alignment_det_zero S hS,mul_zero]

/-- Main actual first-six coefficient factorization at the native
q root degree. Exactly two products of independent internal and
external sums. No dependence of the internal functions on a
spectator exponent is hidden (blockDet_local). The remaining
physical rank task is to identify their common n-independent
two directions after row rebase, and then arbitrary p remultiplication. -/
theorem actual_six_coefficient_separation {n q : ℕ} (hq : 1≤q) (hn : 3≤n)
    (M : ℝ) (m : Part n→ℕ)
    (hdeg : (∑ c : Fin 3×Bool,m (prefixEmbed hn c))=15*q+9) :
    MvPolynomial.coeff (exponentVector m) (shiftedProjectedPolynomial n q M)=
      separatedContribution (q:=q) S0 M m+separatedContribution (q:=q) S1 M m := by
  rw [shiftedProjected_coeff_det]
  simp_rw [actual_six_determinant_split hq hn M _ m hdeg,mul_add]
  rw [Finset.sum_add_distrib,restricted_sum_contribution hq hn S0 M m hdeg,
    restricted_sum_contribution hq hn S1 M m hdeg]

end FQHEResearch.JainSixCoefficientFactor
