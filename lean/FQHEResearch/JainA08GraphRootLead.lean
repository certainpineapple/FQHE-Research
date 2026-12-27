import FQHEResearch.JainA08GraphRootDelta

/-! Each difference in a graph contributes its power to the later site.
This simultaneously minimizes every prefix. -/

open MvPolynomial
namespace FQHEResearch.JainA08Graph

variable {h r m : ℕ}

private theorem leading_power (i j : Fin m) (n : ℕ) (hz : i = j → n = 0) :
    let a := Finsupp.single (max i j) n
    let f : MvPolynomial (Fin m) ℂ := (X (max i j)-X (min i j))^n
    PrefixLower a f ∧ coeff a f = 1 := by
  induction n with
  | zero =>
    simp only [Finsupp.single_zero,pow_zero,coeff_zero_one,and_true]
    intro d _ k _
    simp [JainA08Squeeze.prefixSum]
  | succ n ih =>
    have hne : i ≠ j := fun he => (Nat.succ_ne_zero _ (hz he))
    have hlt : min i j < max i j := by
      rcases lt_or_gt_of_ne hne with h|h
      · rwa [min_eq_left h.le,max_eq_right h.le]
      · rwa [min_eq_right h.le,max_eq_left h.le]
    obtain ⟨hf,hc⟩ := ih fun he => False.elim (hne he)
    obtain ⟨hg,he⟩ := prefix_difference _ _ hlt
    dsimp only
    rw [pow_succ,Finsupp.single_add, hf.coeff_mul hg, hc,he,one_mul]
    exact ⟨hf.mul hg,rfl⟩

noncomputable def incoming (q : Vertex h r → Fin m) (u : Vertex h r) : ℕ :=
  ∑ v, if q v < q u then wt u v + wt v u else 0

noncomputable def inflow (q : Vertex h r → Fin m) :=
  Finsupp.equivFunOnFinite.symm (incoming q)

noncomputable def negatives (q : Vertex h r → Fin m) :=
  ∑ u, ∑ v, if q u < q v then wt u v else 0

private theorem incoming_sum (q : Vertex h r → Fin m)
    (hz : ∀ u v, q u = q v → wt u v = 0) :
    Finsupp.mapDomain q (inflow q) = ∑ u, ∑ v, Finsupp.single (max (q u) (q v)) (wt u v) := by
  let b (u v : Vertex h r) := if q v < q u then Finsupp.single (q u) (wt u v) else 0
  let c (u v : Vertex h r) := if q v < q u then Finsupp.single (q u) (wt v u) else 0
  have e (u v : Vertex h r) :
      Finsupp.single (max (q u) (q v)) (wt u v) = b u v + c v u := by
    rcases lt_trichotomy (q u) (q v) with he|he|he
    · simp [b,c,max_eq_right he.le,he,not_lt.mpr he.le]
    · simp [b,c,hz u v he, he]
    · simp [b,c,max_eq_left he.le,he,not_lt.mpr he.le]
  simp only [e,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => c v u),Finsupp.mapDomain,
    Finsupp.sum_fintype _ _ (by simp),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  change Finsupp.single (q u) (incoming q u) = _
  ext k
  simp only [incoming,← Finset.sum_add_distrib,Finsupp.finset_sum_apply,
    Finsupp.single_apply,Finset.sum_ite_irrel,Finset.sum_const_zero]
  by_cases hk : q u = k
  · subst k
    simp only [if_true]
    apply Finset.sum_congr rfl
    intro v _
    unfold b c
    split <;> simp
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro v _
    unfold b c
    split <;> simp [hk]

theorem raw_initial (q : Vertex h r → Fin m) (hz : ∀ u v, q u = q v → wt u v = 0) :
    coeff (Finsupp.mapDomain q (inflow q))
      (raw (fun v => X (q v)) : MvPolynomial (Fin m) ℂ) = (-1)^negatives q := by
  let f (u v : Vertex h r) : MvPolynomial (Fin m) ℂ :=
    (X (max (q u) (q v)) - X (min (q u) (q v))) ^ wt u v
  let a (u v : Vertex h r) := Finsupp.single (max (q u) (q v)) (wt u v)
  have H := prefix_prod Finset.univ (fun u => ∑ v, a u v) (fun u => ∏ v, f u v)
    (fun u _ => prefix_prod _ (a u) (f u) (fun v _ => leading_power _ _ _ (hz u v)))
  have he (u v : Vertex h r) : (X (q u)-X (q v) : MvPolynomial (Fin m) ℂ)^wt u v =
      C ((-1:ℂ)^(if q u < q v then wt u v else 0)) * f u v := by
    rcases lt_or_ge (q u) (q v) with h|h
    · rw [if_pos h]
      simp only [f,max_eq_right h.le,min_eq_left h.le,map_pow,map_neg,map_one,
        ← mul_pow,neg_one_mul,neg_sub]
    · simp [f, max_eq_left h,min_eq_right h,not_lt.mpr h]
  rw [incoming_sum q hz]
  simp only [raw,he,Finset.prod_mul_distrib,← map_prod,Finset.prod_pow_eq_pow_sum]
  rw [coeff_C_mul,H.2,mul_one]
  rfl

end FQHEResearch.JainA08Graph
