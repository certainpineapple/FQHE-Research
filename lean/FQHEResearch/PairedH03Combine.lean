import FQHEResearch.PairedH03GapSym

/-! In the allowed layers either the empty or the double alphabet is
absent. The marked remainder then has just three alphabets. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge

variable {k s : ℕ} {q : Shape} {u : Fin k → Labels q} {a : Fin s → Labels q}
  {T : RPoly k s}

theorem perm_split {A b : ℕ} (h : b = 0 ∨ A = 0) (σ : Equiv.Perm (Fin A ⊕ Fin b)) :
    ∃ (p : Equiv.Perm (Fin A)) (r : Equiv.Perm (Fin b)), σ = Equiv.sumCongr p r := by
  rcases h with rfl|rfl
  · let e := Equiv.sumEmpty (Fin A) (Fin 0)
    refine ⟨(e.symm.trans σ).trans e,Equiv.refl _,?_⟩
    ext (i|i)
    · exact (e.symm_apply_apply (σ (.inl i))).symm
    · exact Fin.elim0 i
  · let e := Equiv.emptySum (Fin 0) (Fin b)
    refine ⟨Equiv.refl _,(e.symm.trans σ).trans e,?_⟩
    ext (i|i)
    · exact Fin.elim0 i
    · exact (e.symm_apply_apply (σ (.inr i))).symm

def combine (q : Shape) : Labels q ≃ TripleVar (q.A+q.b) q.l q.v :=
  Equiv.sumCongr finSumFinEquiv (Equiv.refl _)

theorem four_triple {F : Poly (Labels q)} (h : q.b = 0 ∨ q.A = 0) (hf : fourSym F) :
    triple (rename (combine q) F) := by
  refine ⟨fun σ => ?_, fun σ => ?_, fun σ => ?_⟩
  · let e : Fin q.A ⊕ Fin q.b ≃ Fin (q.A+q.b) := finSumFinEquiv
    obtain ⟨p,r,he⟩ := perm_split h ((e.trans σ).trans e.symm)
    have hw : Sum.map σ id ∘ combine q =
        combine q ∘ fourPerm (q:=q) p r (Equiv.refl _) (Equiv.refl _) := by
      funext l
      cases l with
      | inr y => cases y <;> rfl
      | inl x =>
        change Sum.inl (σ (e x)) = Sum.inl (e (Equiv.sumCongr p r x))
        rw [← he,Equiv.trans_apply,Equiv.trans_apply,e.apply_symm_apply]
    rw [rename_rename,hw,← rename_rename,hf]
  · have hw : Sum.map id (Sum.map σ id) ∘ combine q =
        combine q ∘ fourPerm (q:=q) (Equiv.refl _) (Equiv.refl _) σ (Equiv.refl _) := by
      funext x
      rcases x with (i|i)|(i|i) <;> rfl
    rw [rename_rename,hw,← rename_rename,hf]
  · have hw : Sum.map id (Sum.map id σ) ∘ combine q =
        combine q ∘ fourPerm (q:=q) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) σ := by
      funext x
      rcases x with (i|i)|(i|i) <;> rfl
    rw [rename_rename,hw,← rename_rename,hf]

def target (q : Shape) (χ j : ℕ) :=
  tripleSpace (q.A+q.b) q.l q.v (j-q.shift χ)

theorem target_dim {χ j : ℕ} (h : q.b = 0 ∨ q.A = 0) (hd : q.shift χ ≤ j) :
    Module.finrank ℂ (target q χ j) = layerCount χ j q := by
  rw [target,(triple_dimension _ _ _ _).2,layerCount,PowerSeries.coeff_X_pow_mul',if_pos hd]
  rcases h with hb|ha
  · rw [hb,add_zero,show parts 0 = 1 from rfl,mul_one]
  · rw [ha,zero_add,show parts 0 = 1 from rfl,one_mul]

end FQHEResearch.PairedH03
