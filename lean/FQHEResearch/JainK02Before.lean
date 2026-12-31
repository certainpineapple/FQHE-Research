import FQHEResearch.JainK02Nine

/-! H1, (H.2). Multiplication precedes every derivative. The row
conversion is on unbounded matrices and the passage to a single
degree is made afterwards. -/

namespace FQHEResearch.JainK02Before
open JainK01Rows JainK01Tensor JainK01Grade JainK01Allowed JainK01Alternant
open JainK01Local JainA02PhysicalDelta

variable {k t : ℕ}

noncomputable def pre (l : Label) : Row := shift l.1 (ordinary (0,l.2))

theorem pre_apply (l : Label) (b x : ℕ) :
    pre l b x = if x+l.2.val = b+l.1 then fall l.2 (b+l.1) else 0 := rfl

theorem pre_mem (l : Label) : pre l ∈ rows := shift_mem _ (ordinary_mem _)

theorem ordinary_span (l : Label) : ordinary l ∈ Submodule.span ℂ (Set.range pre) := by
  let S := Submodule.span ℂ (Set.range pre)
  have h (a : ℕ) (r : Fin 3) : pre (a,r) ∈ S := Submodule.subset_span ⟨_,rfl⟩
  obtain ⟨a,r⟩ := l
  fin_cases r
  · have he : ordinary (a,0) = pre (a,0) := by funext b x; simp [ordinary,pre_apply,fall]
    refine (congrArg (fun R => R ∈ S) he).mpr ?_
    exact h _ _
  · have he : ordinary (a,1) = pre (a,1) - (a:ℂ) • pre (a-1,0) := by
      funext b x
      cases a <;> simp [ordinary,pre_apply,fall] <;> split_ifs <;> first | omega | ring
    refine (congrArg (fun R => R ∈ S) he).mpr ?_
    exact S.sub_mem (h _ _) (S.smul_mem _ (h _ _))
  · have he : ordinary (a,2) = pre (a,2) - (2*(a:ℂ)) • pre (a-1,1) +
        ((a:ℂ)*(a-1)) • pre (a-2,0) := by
      funext b x
      rcases a with _|⟨_|a⟩ <;> simp [ordinary,pre_apply,fall] <;>
        split_ifs <;> first | omega | ring
    refine (congrArg (fun R => R ∈ S) he).mpr ?_
    exact S.add_mem (S.sub_mem (h _ _) (S.smul_mem _ (h _ _))) (S.smul_mem _ (h _ _))

noncomputable def col (a : Index k → Label) : Coeffs k := slater (pre ∘ a) (Delta k ^ 2)

noncomputable def cols (k t : ℕ) := Submodule.span ℂ {f : Coeffs k |
  ∃ a : Index k → Label, Function.Injective a ∧ grade 2 t a ∧ f = col a}

theorem pre_degree (a : Index k → Label) (x : Exp k) (h : col a x ≠ 0) :
    grade 2 (∑ i, x i) a := by
  apply slater_grade 2 a (pre ∘ a) _ x h
  intro i b y hy
  exact of_not_not fun h' => hy (if_neg h')

theorem take (t : ℕ) (a : Index k → Label) : takeDegree t (col a) ∈ cols k t := by
  by_cases hz : takeDegree t (col a) = 0
  · rw [hz]; exact Submodule.zero_mem _
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hz
  change (if ∑ i, x i = t then col a x else 0) ≠ 0 at hx
  split at hx
  next he =>
    have hg := he ▸ pre_degree a x hx
    refine Submodule.subset_span ⟨a,?_,hg,?_⟩
    · intro i j hij
      by_contra hn
      exact hx (congrFun (duplicate_zero (pre ∘ a) (Delta k ^ 2) hn (congrArg pre hij)) x)
    · funext y
      change (if ∑ i, y i = t then col a y else 0) = _
      split
      · rfl
      next h =>
        by_contra hn
        exact h (Nat.add_right_cancel ((pre_degree a y (Ne.symm hn)).trans hg.symm))
  contradiction

end FQHEResearch.JainK02Before
