import FQHEResearch.ChargedF05CAR

/-! W.7. One list of orbital pairs gives a normally ordered word
c†ᵢ₁ ... c†ᵢₐ cⱼₐ ... cⱼ₁ on every particle sector. The recursion
does not require the word to have distinct or sorted labels. -/

noncomputable section
namespace FQHEResearch.OrbitalWindow

abbrev Word (ℓ a : ℕ) := Fin a → Fin ℓ × Fin ℓ

def normal {ℓ : ℕ} : (a m : ℕ) → Word ℓ a → Module.End ℂ (State ℓ m)
  | 0, _, _ => LinearMap.id
  | _+1, 0, _ => 0
  | a+1, m+1, w => (create (w 0).1).comp
      ((normal a m (Fin.tail w)).comp (cut (w 0).2))

variable {ℓ a m : ℕ}

theorem normal_step (w : Word ℓ (a+1)) (f : State ℓ (m+1)) :
    normal (a+1) (m+1) w f =
      create (w 0).1 (normal a m (Fin.tail w) (cut (w 0).2 f)) := rfl

theorem normal_high (w : Word ℓ a) (h : m < a) (f : State ℓ m) :
    normal a m w f = 0 := by
  induction a generalizing m with
  | zero => omega
  | succ a ih =>
    cases m with
    | zero => rfl
    | succ m => rw [normal_step,ih _ (by omega),map_zero]

/-- One-spectator form of W.8. Each surviving term is counted m+1-a
times, once for each particle left untouched by the normal word. -/
theorem normal_spectator (w : Word ℓ a) (h : a ≤ m) {f : State ℓ (m+1)}
    (hf : Skew _ f) :
    ∑ i, create i (normal a m w (cut i f)) =
      (((m+1-a : ℕ) : ℂ)) • normal a (m+1) w f := by
  induction a generalizing m with
  | zero =>
    simp only [normal,LinearMap.id_apply,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    exact number hf
  | succ a ih =>
    cases m with
    | zero => omega
    | succ m =>
      have he (i : Fin ℓ) :
          create i (normal (a+1) (m+1) w (cut i f)) =
            create (w 0).1 (create i (normal a m (Fin.tail w)
              (cut i (cut (w 0).2 f)))) := by
        rw [normal_step,hf.2 i (w 0).2,map_neg,map_neg,map_neg,create_swap,neg_neg]
      simp_rw [he]
      rw [← map_sum,ih (Fin.tail w) (by omega) (hf.cut_mem _),map_smul,normal_step,
        Nat.succ_sub_succ_eq_sub]

end FQHEResearch.OrbitalWindow
