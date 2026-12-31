import FQHEResearch.ChargedF05Spacing
import FQHEResearch.ChargedF05Support

/-! A low degree on an intermediate particle set already excludes every
low orbital outside it. This estimate applies before the power sums act
on the intermediate set and up to the full extra degree allowance. -/

open MvPolynomial
namespace FQHEResearch.OrbitalWindow
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA05LocalRows
open JainA05Detector JainA05LocalOrders JainA05CoefficientDegree

variable {n r q p ℓ : ℕ} {f : P n} {d : Exp n}

theorem subset_grade (hp : 1 ≤ p) (hf : f ∈ U n p) (hd : coeff d f ≠ 0)
    (s : Finset (Fin (n+1))) : base p s.card ≤ ∑ i ∈ s, d i := by
  by_cases h : s = Finset.univ
  · subst s
    rw [Finset.card_univ,Fintype.card_fin,← degree_eq_sum]
    exact disk_minimum hp hf d hd
  have hlt : s.card < n+1 := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h)
  by_cases h0 : s.card = 0
  · simp [h0,base]
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨q,e,hi,he⟩ := exists_split s hr hlt
  rw [coeff_separate e] at hd
  rw [hr]
  refine (disk_minimum hp (coefficient_U e _ hp hf) _ hd).trans_eq ?_
  rw [degree_eq_sum]
  exact Finset.sum_bij (fun i _ => inIdx e i) (fun i _ => hi i)
    (fun _ _ _ _ h => inIdx_inj e h) (fun i h => by
      obtain ⟨a,ha⟩ := he i h
      exact ⟨a,Finset.mem_univ _,ha⟩) (fun _ _ => rfl)

theorem outside_floor (hp : 1 ≤ p) (e : Split n q r) (hf : f ∈ U n p)
    (a : Exp q) (b : Exp r) (hb : coeff b (coefficient e a f) ≠ 0) (j : Fin (q+1)) :
    base p (r+2) ≤ a j + b.degree := by
  let d := Finsupp.mapDomain (outIdx e) a + Finsupp.mapDomain (inIdx e) b
  obtain ⟨ha,hb'⟩ := (split_exp e a b d).mp rfl
  have hd : coeff d f ≠ 0 := by rwa [coeff_separate e,← ha,← hb']
  let s := Finset.univ.image (inIdx e)
  have hn : outIdx e j ∉ s := by
    intro hj
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hj
    exact idx_ne e j i he.symm
  have hc : s.card = r+1 := by simp [s,Finset.card_image_of_injective _ (inIdx_inj e)]
  have hg := subset_grade hp hf hd (insert (outIdx e j) s)
  rw [Finset.card_insert_of_not_mem hn,hc,Finset.sum_insert hn] at hg
  unfold s at hg
  rw [Finset.sum_image (inIdx_inj e).injOn] at hg
  rw [degree_eq_sum,ha,hb']
  exact hg

theorem outside_high (hp : 1 ≤ p) (e : Split n q r) (hf : f ∈ U n p)
    (a : Exp q) {t : ℕ} (ht : t + ℓ ≤ base p (r+2))
    (hne : slice t (separate e f) a ≠ 0) : ∀ j, ℓ ≤ a j := by
  obtain ⟨b,hb⟩ := MvPolynomial.ne_zero_iff.mp hne
  change coeff b (homogeneousComponent t (coefficient e a f)) ≠ 0 at hb
  rw [coeff_homogeneousComponent] at hb
  split_ifs at hb with he
  · intro j
    have h := outside_floor hp e hf a b hb j
    omega
  · contradiction

end FQHEResearch.OrbitalWindow
