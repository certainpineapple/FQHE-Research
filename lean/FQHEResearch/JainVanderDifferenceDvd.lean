import FQHEResearch.JainVandermondeExpansion
import FQHEResearch.JainDifferencePrime
import FQHEResearch.JainUnshiftedProjected

open MvPolynomial Equiv
open scoped BigOperators
namespace FQHEResearch.JainVanderDifferenceDvd
open FQHEResearch.JainVandermondeExpansion
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainDifferencePrime
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainProjectedCoefficient

variable {R : Type*} [Field R]
abbrev Part (n : ℕ) := Fin n × Bool

noncomputable def pairDiff {n : ℕ} (a b : Part n) : MvPolynomial (Part n) R :=
  (MvPolynomial.X b : MvPolynomial (Part n) R)-MvPolynomial.X a

/-- An actual difference of earlier and later particle appears
with exactly the physical sign in the literal ordered Δ product. -/
theorem pairDiff_dvd_ordered_of_lt {n : ℕ} (a b : Part n)
    (h : (particleIndex a).val<(particleIndex b).val) :
    pairDiff (R:=R) a b∣orderedVanderR n := by
  classical
  let j := particleIndex b
  let i : Fin j.val := ⟨(particleIndex a).val,h⟩
  let F (l : Fin (2*n)) : MvPolynomial (Part n) R :=
    ∏ z : Fin l.val,
      ((MvPolynomial.X (particleAt l) : MvPolynomial (Part n) R)-
        MvPolynomial.X (particleAt (Fin.castLE (Nat.le_of_lt l.isLt) z)))
  let G (z : Fin j.val) : MvPolynomial (Part n) R :=
    (MvPolynomial.X (particleAt j) : MvPolynomial (Part n) R)-
      MvPolynomial.X (particleAt (Fin.castLE (Nat.le_of_lt j.isLt) z))
  have hidx : (Fin.castLE (Nat.le_of_lt j.isLt) i : Fin (2*n))=particleIndex a := Fin.ext rfl
  have hG : G i=pairDiff (R:=R) a b := by
    unfold G j pairDiff
    rw [hidx,particleAt_index,particleAt_index]
  have hinner : pairDiff (R:=R) a b∣F j := by
    change pairDiff a b∣∏ z : Fin j.val,G z
    rw [← Finset.mul_prod_erase Finset.univ G (Finset.mem_univ i),hG]
    exact dvd_mul_right _ _
  apply dvd_trans hinner
  change F j∣∏ l,F l
  rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ j)]
  exact dvd_mul_right _ _

theorem pairDiff_dvd_ordered {n : ℕ} (a b : Part n) (hne : a≠b) :
    pairDiff (R:=R) a b∣orderedVanderR n := by
  have hidx : particleIndex a≠particleIndex b := (particleEquiv n).injective.ne hne
  have hant : (particleIndex a).val≠(particleIndex b).val := fun he => hidx (Fin.ext he)
  rcases lt_or_gt_of_ne hant with h|h
  · exact pairDiff_dvd_ordered_of_lt a b h
  · apply dvd_trans _ (pairDiff_dvd_ordered_of_lt (R:=R) b a h)
    refine ⟨-1,?_⟩
    unfold pairDiff
    ring

theorem pairDiff_pow_dvd_ordered_pow {n : ℕ} (a b : Part n) (hne : a≠b) (q : ℕ) :
    pairDiff (R:=R) a b^q∣(orderedVanderR (R:=R) n)^q := by
  obtain ⟨H,hH⟩ := pairDiff_dvd_ordered (R:=R) a b hne
  refine ⟨H^q,?_⟩
  rw [hH,mul_pow]

/-- Generic ring equivalence indexed by actual ordered pair label
transports the prime result to the physical particle variables. -/
noncomputable def pairSplitEquiv (t : ℕ) :
    MvPolynomial (Part (t+1)) R ≃+* MvPolynomial (Fin ((2*t+1)+1)) R :=
  (MvPolynomial.renameEquiv R (particleEquiv (t+1))).toRingEquiv

theorem pairSplit_diff (t : ℕ) (a b : Part (t+1)) :
    pairSplitEquiv (R:=R) t (pairDiff a b)=
      difference (R:=R) (particleIndex a) (particleIndex b) := by
  change MvPolynomial.rename (particleEquiv (t+1)) (pairDiff a b) = difference (R:=R) (particleIndex a) (particleIndex b)
  simp [pairDiff,difference,MvPolynomial.rename_X,particleEquiv]

theorem pairDiff_prime (t : ℕ) (a b : Part (t+1)) (hne : a≠b) :
    Prime (pairDiff (R:=R) a b) := by
  apply prime_of_map_prime (pairSplitEquiv (R:=R) t)
  rw [pairSplit_diff]
  exact difference_prime (particleIndex a) (particleIndex b)
    ((particleEquiv (t+1)).injective.ne hne)

/-- No actual difference divides a single common particle monomial.
Collapsing coordinates kills D but maps the monomial to an actual
nonzero monomial with coefficient one. -/
theorem pairDiff_not_dvd_shift (n : ℕ) (a b : Part n) :
    ¬ pairDiff (R:=ℂ) a b∣MvPolynomial.map Complex.ofRealHom (particleMonomial n) := by
  classical
  intro h
  obtain ⟨H,hH⟩ := h
  let c : Part n → Part n := fun i => if i=b then a else i
  have hz : MvPolynomial.rename c (pairDiff (R:=ℂ) a b)=0 := by
    by_cases h : a=b <;> simp [c,pairDiff,h]
  have he := congrArg (MvPolynomial.rename c) hH
  rw [map_mul,hz,zero_mul] at he
  unfold particleMonomial at he
  simp only [MvPolynomial.map_monomial,map_one,MvPolynomial.rename_monomial] at he
  have hn : MvPolynomial.monomial
      (Finsupp.mapDomain c (exponentVector (fun _ : Part n => 1))) (1 : ℂ)≠0 := by simp
  exact hn he

end FQHEResearch.JainVanderDifferenceDvd
