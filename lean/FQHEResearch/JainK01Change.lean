import FQHEResearch.JainK01Witness

/-! Appendix A2. Nonvanishing is preserved on replacing all rows
by a spanning family of the same size. -/

open Equiv Function
namespace FQHEResearch.JainK01Change
open FQHEResearch
open JainK01Tensor JainK01Rows JainK01Alternant JainK01Witness JainK01Expansion
open JainA02RelativeIdeal JainA02PhysicalDelta

variable {N : ℕ}

theorem span_ne (R S : Index N → Row) (x : Exp N)
    (hs : ∀ i, S i ∈ Submodule.span ℂ (Set.range R))
    (hx : triple S Fin.val Fin.val x ≠ 0) :
    triple R Fin.val Fin.val x ≠ 0 := by
  intro h
  apply hx
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (hs i)
  let T := (alt N 2).compMultilinearMap (tensor (Delta N ^ 2))
  have he : (fun i => ∑ a ∈ (c i).support, c i a • R a) = S := funext hc
  rw [← slater_expansion,slater_alt (by decide : 1 ≤ 2)]
  change T S x = 0
  rw [← he,T.map_sum_finset (α:=fun _ => Index N) (fun i a => c i a • R a)
    (fun i => (c i).support),Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  rw [T.map_smul_univ (fun i => c i (a i)) (fun i => R (a i)),Pi.smul_apply,smul_eq_mul]
  suffices T (R ∘ a) x = 0 from mul_eq_zero_of_right _ this
  change alt N 2 (applyRows (R ∘ a) (Delta N ^ 2)) x = 0
  rw [← slater_alt (by decide : 1 ≤ 2)]
  by_cases ha : Injective a
  · let τ : Perm (Index N) := ofBijective a (Finite.injective_iff_bijective.mp ha)
    change slater (R ∘ τ) _ x = 0
    rw [slater_expansion,permute_rows,h,mul_zero]
  · obtain ⟨i,j,hij,hne⟩ := not_injective_iff.mp ha
    rw [duplicate_zero (R ∘ a) _ hne (congrArg R hij)]
    rfl

theorem remove_scalar {U : Submodule ℂ Row} {R : Row} {c : ℂ}
    (hc : c ≠ 0) (hr : c • R ∈ U) : R ∈ U := by
  simpa [smul_smul,hc] using U.smul_mem c⁻¹ hr

end FQHEResearch.JainK01Change
