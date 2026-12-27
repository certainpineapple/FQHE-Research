import FQHEResearch.JainA08GraphRootFourFusion

/-! At n = 2 every complete matching contributes minus one. -/

open MvPolynomial
namespace FQHEResearch.JainA08Graph

theorem four_same {u v : Four} (he : slot u = slot v) : wt u v = 0 := by
  rcases u with (s | i) | (s | i) <;> rcases v with (t | j) | (t | j)
  all_goals first | exact Fin.elim0 i | exact Fin.elim0 j | skip
  all_goals change s = t at he; subst t; simp [wt,cross,left,right]

theorem four_incoming (f : PairName ≃ Fin 2) (u : Four) :
    incoming (f ∘ slot) u = if f (slot u) = 0 then 0 else 3 := by
  unfold incoming
  by_cases he : f (slot u) = 0
  · simp [he]
  rw [if_neg he]
  refine Eq.trans ?_ (degree u)
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : slot v = slot u
  · simp [four_same h,four_same h.symm]
  have hh := f.injective.ne h
  have ht : f (slot v) < f (slot u) := by omega
  exact if_pos ht

private theorem sum_pairs (g : Four → ℕ) :
    ∑ u, g u = ∑ s : PairName, (g (coreA s) + g (coreB s)) := by
  simp [Fintype.sum_sum_type,Finset.sum_add_distrib,coreA,coreB]

theorem four_initial (f : PairName ≃ Fin 2) :
    coeff pairPowers (raw (fun v : Four => X (f (slot v))) : MvPolynomial (Fin 2) ℂ) = -1 := by
  let q := f ∘ slot
  have he : Finsupp.mapDomain q (inflow q) = pairPowers := by
    ext i
    rw [map_at,sum_pairs]
    have ha (s : PairName) : q (coreA s) = f s := rfl
    have hb (s : PairName) : q (coreB s) = f s := rfl
    have hc (v : Four) : inflow q v = if q v = 0 then 0 else 3 := four_incoming f v
    simp only [ha,hb,hc]
    rw [Equiv.sum_comp f (fun j => (if j = i then (if j = 0 then 0 else 3) else 0) +
      (if j = i then (if j = 0 then 0 else 3) else 0))]
    fin_cases i <;> simp [Fin.sum_univ_succ,pairPowers,Finsupp.single_apply]
  have hz (u v : Four) (h : q u = q v) : wt u v = 0 := four_same (f.injective h)
  have hn : ∑ b, incoming q (.inr b) = 3 := by
    rw [Fintype.sum_sum_type]
    have hs (s : PairName) : incoming q (.inr (.inl s)) = if f s = 0 then 0 else 3 :=
      four_incoming f _
    simp only [hs,Finset.univ_eq_empty, Finset.sum_empty,add_zero]
    rw [Equiv.sum_comp f (fun i => if i = 0 then 0 else 3)]
    simp [Fin.sum_univ_succ]
  change coeff pairPowers (raw fun v => X (q v)) = (-1:ℂ)
  rw [← he,raw_initial q hz,incoming_sign,hn]
  norm_num

noncomputable def groupEquiv : PairName ≃ Fin 2 :=
  Equiv.ofBijective pairNumber ((Fintype.bijective_iff_injective_and_card _).mpr (by
    refine ⟨?_,by rw [card_slot,Fintype.card_fin]⟩
    rintro (⟨⟩|i|j) (⟨⟩|k|l)
    all_goals first | exact Fin.elim0 i | exact Fin.elim0 k | simp [pairNumber]
    exact Subsingleton.elim _ _))

noncomputable def fourTerm (π : Equiv.Perm Four) : MvPolynomial (Fin 2) ℂ :=
  raw (fun v => X (pairNumber (slot (π.symm v))))

theorem four_paired {π : Equiv.Perm Four} (hc : coeff pairPowers (fourTerm π) ≠ 0) :
    Paired π := by
  have hn : fourTerm π ≠ 0 := by intro hz; simp [hz] at hc
  intro s
  unfold fourTerm at hn
  have he : (X (pairNumber (slot (π.symm (π (coreA s))))) : MvPolynomial (Fin 2) ℂ) =
      X (pairNumber (slot (π.symm (π (coreB s))))) := by
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]; rfl
  exact ⟨gap_zero hn he, gap_zero hn he.symm⟩

end FQHEResearch.JainA08Graph
