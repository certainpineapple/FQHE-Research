import FQHEResearch.JainA05RankStabilityPure

/-! Paper I, §9. Restriction to any subset of particles preserves
exchange statistics on that subset and retains its Jastrow factor. -/

open MvPolynomial Equiv Equiv.Perm
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA02RelativeIdeal JainA02PhysicalDelta JainA02Eq14Factors JainDifferencePrime
open JainA05RowPermutation JainA08Occupation

variable {N q r p : ℕ}

theorem Delta_pair (i j : Fin (N+1)) (hne : i ≠ j) : difference i j ∣ Delta N := by
  have hx (e : Edge N) : difference e.val.1 e.val.2 ∣ Delta N := by
    unfold Delta
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
    exact dvd_mul_right _ _
  rcases lt_or_gt_of_ne hne with h | h
  · exact hx ⟨(i,j),h⟩
  · rw [show difference (R:=ℂ) i j = -difference j i by simp [difference], neg_dvd]
    exact hx ⟨(j,i),h⟩

theorem rename_delta_dvd {f : Fin (r+1) → Fin (N+1)} (hf : Function.Injective f) (p : ℕ) :
    rename f ((chargedVandermonde : P r)^p) ∣ (chargedVandermonde : P N)^p := by
  classical
  letI : NoZeroDivisors (P N) := finiteMvPolynomial_noZeroDivisors ℂ _
  letI : IsDomain (P N) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  rw [charged_eq_Delta, charged_eq_Delta]
  have he (x : Edge r) : rename f (difference x.val.1 x.val.2) =
      difference (R:=ℂ) (f x.val.1) (f x.val.2) := by simp [difference]
  have hn (x : Edge r) : f x.val.1 ≠ f x.val.2 := hf.ne (ne_of_lt x.prop)
  rw [map_pow]
  unfold Delta at *
  rw [map_prod, ← Finset.prod_pow]
  simp only [he]
  apply variable_prime_powers Finset.univ
    (fun x : Edge r => difference (R:=ℂ) (f x.val.1) (f x.val.2)) (fun _ => p)
  · intro x _
    exact difference_prime _ _ (hn x)
  · intro x _ y _ hxy
    apply distinct_difference_not_dvd _ _ _ _ (hn x) (hn y)
    · exact fun h => hxy (Subtype.ext (Prod.ext (hf h.1) (hf h.2)))
    · intro h
      have hx := x.property
      have hy := y.property
      rw [hf h.1, hf h.2] at hx
      omega
  · intro x _
    exact pow_dvd_pow_of_dvd (Delta_pair _ _ (hn x)) _

def internalPerm (e : Split N q r) (σ : Perm (Fin (r+1))) : Perm (Fin (N+1)) :=
  e.symm.permCongr (Equiv.Perm.sumCongr 1 σ)

theorem internalPerm_sign (e : Split N q r) (σ : Perm (Fin (r+1))) :
    sign (internalPerm e σ) = sign σ := by
  rw [internalPerm, sign_permCongr, sign_sumCongr, map_one, one_mul]

theorem coefficient_perm (e : Split N q r) (d : Exp q) (σ : Perm (Fin (r+1))) (F : P N) :
    coefficient e d (rename (internalPerm e σ) F) = rename σ (coefficient e d F) := by
  induction F using pure_induction e with
  | hadd f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | hmul f g =>
    have ho : internalPerm e σ ∘ outIdx e = outIdx e := by
      funext i
      simp [internalPerm, outIdx, Equiv.permCongr_apply]
    have hi : internalPerm e σ ∘ inIdx e = inIdx e ∘ σ := by
      funext i
      simp [internalPerm, inIdx, Equiv.permCongr_apply]
    rw [map_mul,rename_rename,rename_rename,ho,hi,← rename_rename,
      coefficient_pure,coefficient_pure,map_smul]

theorem coefficient_statistics (e : Split N q r) (d : Exp q) {F : P N}
    (h : Statistics p F) : Statistics p (coefficient e d F) := by
  intro σ
  rw [← coefficient_perm, h, internalPerm_sign]
  let c : ℂ := ((sign σ : ℤ) : ℂ)^(p-1)
  have he (j : ℕ) (G : P j) :
      (((sign σ : ℤ) : P j)^(p-1))*G = c • G := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp only [c, map_pow, map_intCast]
  rw [he,he,map_smul]

end FQHEResearch.JainA05RankStability.Exterior
