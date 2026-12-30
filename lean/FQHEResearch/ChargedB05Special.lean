import FQHEResearch.ChargedB05Occupied

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Function

variable {p m q : ℕ}

noncomputable def special (σ : Fin q ≃ Fin (m-1) ⊕ Fin (m+2)) :=
  (σ.symm (.inr ⟨m,by omega⟩)).succ

noncomputable def eta (D m : ℕ) : ℂ :=
  (m:ℂ) * (D+m+2) / ((m+1)*(m+2))

theorem second_special (D m : ℕ) (hm : 1 ≤ m) :
    second (auxRatio D m) m = second (ratio D m) m + (-eta D m) • e (m-1) := by
  have h1 : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : m+1 ≠ 0)
  have h2 : (m:ℂ)+2 ≠ 0 := by exact_mod_cast (by omega : m+2 ≠ 0)
  have h : (ratio D m-auxRatio D m)*(m:ℂ) = -eta D m := by
    unfold ratio auxRatio eta
    field_simp
    ring
  have he := second_change (auxRatio D m) (ratio D m) (m-1)
  rwa [Nat.sub_add_cancel hm,h] at he

theorem keep_special (p m : ℕ) (σ : Fin q ≃ Fin (m-1) ⊕ Fin (m+2)) (c d : ℂ) :
    coherent p m (input m c σ) =
      coherent p m (update (input m d σ) (special σ) (second c m)) := by
  let j := special σ
  let T := update (input m d σ) j (second c m)
  have h₀ : T 0 = e m := by
    unfold T j special
    rw [update_of_ne (Ne.symm (Fin.succ_ne_zero _))]
    rfl
  have hA (i : Fin (m-1)) : T (σ.symm (.inl i)).succ = e i.val := by
    unfold T j special
    rw [update_of_ne (by simp),input_first]
  have hB (i : Fin (m+2)) (h : i.val ≠ m) :
      T (σ.symm (.inr i)).succ = second d i.val := by
    unfold T j special
    rw [update_of_ne (by simp; exact fun he=>h (congrArg Fin.val he)),input_second]
  change _ = coherent p m T
  apply coherent_shears
  intro i
  by_cases hij : i=j
  · subst i
    left
    unfold T
    rw [update_self]
    exact input_second _ _ _ _
  cases i using Fin.cases with
  | zero => exact Or.inl h₀.symm
  | succ i =>
    obtain ⟨t,rfl⟩ := σ.symm.surjective i
    cases t with
    | inl i => exact Or.inl (by rw [input_first,hA])
    | inr k =>
      have hk : k.val ≠ m := by
        intro he
        exact hij (by rw [show k=⟨m,by omega⟩ from Fin.ext he]; rfl)
      unfold Shears
      rw [input_second,hB k hk]
      obtain ⟨_|s,hs⟩ := k
      · exact Or.inl (by simp [second])
      by_cases h : s < m-1
      · let t : Fin (m-1) := ⟨s,h⟩
        refine Or.inr ⟨(σ.symm (.inl t)).succ,s,(d-c)*((s+1:ℕ):ℂ),by simp,
          input_first _ _ _ _,hA t,?_⟩
        exact second_change _ _ _
      · change s+1 ≠ m at hk
        have he : s=m := by omega
        subst s
        exact Or.inr ⟨0,m,(d-c)*((m+1:ℕ):ℂ),(Fin.succ_ne_zero _).symm,rfl,h₀,second_change _ _ _⟩

/-- B.15 with the D term still in the position formerly occupied
by U_m. Thus its scalar in this common marked order is -eta. -/
theorem coherent_B_ordered (p m : ℕ) (hm : 1 ≤ m)
    (σ : Fin q ≃ Fin (m-1) ⊕ Fin (m+2)) :
    let R := input m (ratio (p*q) m) σ
    coherent p m (input m (auxRatio (p*q) m) σ) =
      coherent p m R + (-eta (p*q) m) • coherent p m (update R (special σ) (e (m-1))) := by
  let R := input m (ratio (p*q) m) σ
  have h : R (special σ) = second (ratio (p*q) m) m := input_second _ _ _ _
  have he : update R (special σ) (second (ratio (p*q) m) m) = R := by
    rw [←h,update_eq_self]
  rw [keep_special p m σ _ (ratio (p*q) m),second_special _ _ hm,coherent_shift,he]

end FQHEResearch.Exciton
