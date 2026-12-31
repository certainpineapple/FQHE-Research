import FQHEResearch.ChargedB08Multilinear
import FQHEResearch.ChargedB08Span

/-! X.1 before imposing the Hamiltonian. Cutoffs are cumulative, with
conjugate depth at most one in all but at most a rows. The unrestricted
span stabilizes at a common finite cutoff, even for sums across levels. -/

namespace FQHEResearch.Promotion

variable {p q m a b d : ℕ}

noncomputable def cut (p q m a d : ℕ) : Submodule ℂ (State q) :=
  Submodule.span ℂ {f | ∃ (w : Fin (q+1) → Mode m) (S : Finset (Fin (q+1))),
    S.card ≤ a ∧ (∀ i, (w i).depth ≤ if i ∈ S then d else 1) ∧ f = projected p w}

/-- No upper bound on the special rows' projected one-column maps. -/
noncomputable def F (p q m a : ℕ) : Submodule ℂ (State q) :=
  Submodule.span ℂ {f | ∃ (W : Fin (q+1) → Row (p*q) m) (S : Finset (Fin (q+1))),
    S.card ≤ a ∧ (∀ i ∉ S, W i ∈ band (p*q) m 1) ∧ f = slater p W}

theorem slater_mem (W : Fin (q+1) → Row (p*q) m) (S : Finset (Fin (q+1)))
    (ha : S.card ≤ a) (h : ∀ i ∉ S, W i ∈ band (p*q) m 1) :
    slater p W ∈ F p q m a := Submodule.subset_span ⟨W,S,ha,h,rfl⟩

theorem F_mono (ha : a ≤ b) : F p q m a ≤ F p q m b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨W,S,hS,h,rfl⟩
  exact slater_mem W S (hS.trans ha) h

theorem cut_le : cut p q m a d ≤ F p q m a := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,S,hS,h,rfl⟩
  rw [projected_eq]
  exact slater_mem _ S hS (fun i hi => mode_mem _ (by simpa [hi] using h i))

theorem cut_mono (h : d ≤ b) : cut p q m a d ≤ cut p q m a b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,S,hS,hw,rfl⟩
  apply Submodule.subset_span
  refine ⟨w,S,hS,fun i => (hw i).trans ?_,rfl⟩
  split <;> omega

theorem cut_full (hd : p*q ≤ d) : cut p q m a d = F p q m a := by
  apply le_antisymm cut_le
  apply Submodule.span_le.mpr
  rintro _ ⟨W,S,hS,hW,rfl⟩
  let bound := fun i => if i ∈ S then p*q else 1
  refine (cut_mono hd) ?_
  refine span_rows (detRows p q m)
    (fun i => {R | ∃ w : Mode m, w.depth ≤ bound i ∧ R = w.row (p*q)}) _ ?_ W ?_
  · intro V hV
    choose w hw he using (show ∀ i, ∃ w : Mode m, w.depth ≤ bound i ∧ V i = w.row (p*q)
      from hV)
    apply Submodule.subset_span
    refine ⟨w,S,hS,hw,?_⟩
    rw [projected_eq,funext he]
    rfl
  · intro i
    change W i ∈ band (p*q) m (bound i)
    by_cases hi : i ∈ S
    · simp [bound,hi,band_full]
    · simpa [bound,hi] using hW i hi

theorem F_eq_iSup (p q m a : ℕ) : F p q m a = ⨆ d : ℕ, cut p q m a (d+1) := by
  refine le_antisymm ?_ (iSup_le fun _ => cut_le)
  exact le_iSup_of_le (p*q) (by rw [cut_full (Nat.le_succ _)])

end FQHEResearch.Promotion
