import FQHEResearch.JainK01Stable

/-! Paper II, Appendix H. Before alternating, allow independent
multipliers on every particle. The missing output at exponent zero
must be treated separately for second derivatives. -/

open Function MvPolynomial
namespace FQHEResearch.JainK02Ordered
open FQHEResearch
open JainK01Tensor JainK01Rows JainK01Lower JainK01Alternant
open JainK01Allowed JainK01Grade JainK01Local JainA02RelativeIdeal JainA02PhysicalDelta

variable {N p : ℕ}

noncomputable def ordered (N p : ℕ) : Submodule ℂ (Coeffs N) :=
  Submodule.span ℂ (Set.range (fun a : Index N → Label =>
    applyRows (ordinary ∘ a) (Delta N ^ p)))

theorem full_le (N p : ℕ) : full N p ≤ ordered N p := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,rfl⟩
  rw [column,slater]
  exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨a ∘ σ,rfl⟩)

theorem alt_mem (hp : 1 ≤ p) {f : Coeffs N} (hf : f ∈ ordered N p) :
    alt N p f ∈ full N p := by
  have he : ordered N p ≤ (full N p).comap (alt N p) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    exact alt_tensor_mem hp _ (fun i => ordinary_mem (a i))
  exact he hf

noncomputable def timesX (i : Index N) : Coeffs N →ₗ[ℂ] Coeffs N where
  toFun f x := if x i = 0 then 0 else f (dropAt i x)
  map_add' _ _ := by funext x; split <;> simp_all
  map_smul' _ _ := by funext x; split <;> simp_all

theorem timesX_coordinates (i : Index N) (f : P N) :
    timesX i (coordinates N f) = coordinates N (X i * f) := by
  funext x
  change (if x i = 0 then 0 else coeff (exponent (dropAt i x)) f) =
    coeff (exponent x) (X i * f)
  simp only [coeff_X_mul',drop_exponent,Finsupp.mem_support_iff,show exponent x i = x i from rfl]
  split <;> simp_all

def bump (a : Label) : Label := (a.1+1,a.2)

theorem bump_zero (a : Label) (b : ℕ) : ordinary (bump a) b 0 = 0 := by
  obtain ⟨l,r⟩ := a
  fin_cases r <;> simp [bump,ordinary,fall]
  · omega
  · omega
  · intro h
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> norm_num

theorem timesX_apply (i : Index N) (a : Index N → Label) (f : P N) :
    timesX i (applyRows (ordinary ∘ a) f) =
      applyRows (ordinary ∘ update a i (bump (a i))) f := by
  induction f using MvPolynomial.induction_on' with
  | add _ _ h k => rw [map_add,map_add,h,k,map_add]
  | monomial d c =>
    funext x
    change (if x i = 0 then 0 else applyRows _ _ (dropAt i x)) = _
    rw [apply_monomial,apply_monomial]
    split
    next h =>
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h,bump_zero]),mul_zero]
    next h =>
      apply congrArg (c * ·)
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst j
        simp only [comp_apply,dropAt,update_self,ordinary,bump]
        split_ifs <;> first | rfl | omega
      · simp [hj,dropAt]

theorem timesX_mem (i : Index N) {f : Coeffs N} (hf : f ∈ ordered N p) :
    timesX i f ∈ ordered N p := by
  have he : ordered N p ≤ (ordered N p).comap (timesX i) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,timesX_apply]
    exact Submodule.subset_span ⟨_,rfl⟩
  exact he hf

end FQHEResearch.JainK02Ordered
