import FQHEResearch.PairedH03Arrange

/-! Canonical multiplicities give the exact numbers of centers and
singletons, and determine the marking score. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge

variable {k s : ℕ} {q : Shape} {u : Fin k → Labels q} {a : Fin s → Labels q}
  {T : RPoly k s}

def Shape.score (q : Shape) := (q.pairs+1)*q.l + (q.pairs+2)*q.b

theorem mult_total {I : Type} [Fintype I] [DecidableEq I] (u : Fin k → I) (f : I → ℕ) :
    ∑ x : I, multiplicityAt u x * f x = ∑ i, f (u i) := by
  simp only [multiplicityAt,card_filter,sum_mul]
  rw [sum_comm]
  simp

theorem Layout.sizes (L : Layout q u a) : q.pairs = k ∧ q.singles = s := by
  unfold Layout at L
  have hc : ∑ x, (labelWeight (q:=q) x).1 = k := by
    simpa only [← L,bin,mul_one,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      mult_total u (fun _ => 1)
  have hz : ∑ x, (labelWeight (q:=q) x).2 = s := by
    simpa only [← L,bin,mul_one,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      mult_total a (fun _ => 1)
  simp [Fintype.sum_sum_type,labelWeight] at hc hz
  unfold Shape.pairs Shape.singles
  omega

theorem Layout.score_eq (L : Layout q u a) : score u a = q.score := by
  have h := mult_total u (fun x => rate k (multiplicityAt a x))
  have he (x : Labels q) : multiplicityAt u x * rate k (multiplicityAt a x) =
      (labelWeight x).1 * rate k (labelWeight x).2 := by rw [← L]; rfl
  rw [score,← h,Shape.score,L.sizes.1]
  simp only [he]
  simp [Fintype.sum_sum_type,labelWeight,rate]
  ring

theorem Layout.uniform {w : Fin k → Labels q} {b : Fin s → Labels q}
    (L : Layout q u a) (M : Layout q w b) (R : Reduced T) :
    markValue u a T = markValue w b T :=
  R.equal (fun x => congrArg Prod.fst ((L x).trans (M x).symm))
    (fun x => congrArg Prod.snd ((L x).trans (M x).symm))

theorem Layout.permute (L : Layout q u a) (R : Reduced T)
    (σ : Equiv.Perm (Labels q)) (hσ : ∀ x, labelWeight (σ x) = labelWeight x) :
    rename σ (markValue u a T) = markValue u a T := by
  rw [mark_map]
  apply Layout.uniform _ L R
  intro x
  rw [bin,mult_perm,mult_perm]
  change bin u a (σ.symm x) = _
  rw [L,← hσ (σ.symm x),σ.apply_symm_apply]

theorem Best.layout {I : Type} [DecidableEq I] [Fintype I]
    {w : Fin k → I} {b : Fin s → I} (h : Best w b T) :
    ∃ (u : Fin k → Labels (profile w b)) (a : Fin s → Labels (profile w b)),
      Layout _ u a ∧ Best u a T := by
  obtain ⟨u,a,hL,hu,ha⟩ := h.toGood.arrange
  have hf := entry_inj w b
  have hc (i) : multiplicityAt b (w i) = multiplicityAt a (u i) := by
    rw [← mult_comp hf a,ha,← Function.comp_apply (f:=entry w b) (g:=u),hu]
  have hi : Function.Injective u := (show Function.Injective (entry w b ∘ u)
    from hu.symm ▸ h.inj).of_comp
  have hr (x) (hx : x ∉ Set.range u) : multiplicityAt a x ≤ 1 := by
    rw [← mult_comp hf a,ha]
    apply h.free
    rintro ⟨i,he⟩
    exact hx ⟨i,hf ((congrFun hu i).trans he)⟩
  refine ⟨u,a,hL,⟨⟨hi,fun i => (hc i) ▸ h.center i,hr⟩,?_,?_⟩⟩
  · intro he
    have hn := congrArg (rename (R:=ℂ) (entry w b)) he
    rw [mark_map,hu,ha,map_zero] at hn
    exact h.active hn
  intro J d c v z g hn
  simpa only [score,hc] using h.maximal v z g hn

end FQHEResearch.PairedH03
