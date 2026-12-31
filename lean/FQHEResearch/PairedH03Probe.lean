import FQHEResearch.PairedH03GraphLead

/-! The contact test at a fixed six-site embedding is a submodule
and is stable under multiplication by any spectator polynomial. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal JainA02TargetClusterOrder JainA05LocalOrders

variable {N : ℕ} {r : Sites N} {t : ℂ} {ρ : Fin (N+1) → Fin (N+1)}
  {F G : P N}

def J (r : Sites N) (n : ℕ) := relativeIdeal (r 0) (cluster r) n

def probe (r : Sites N) (t : ℂ) : Submodule ℂ (P N) where
  carrier := {Q | ∃ a b c : P N, row t a b c = 0 ∧ Q - jet r a b c ∈ J r 19}
  zero_mem' := ⟨0,0,0,by simp [row],by simp [jet]⟩
  add_mem' := by
    rintro p q ⟨a,b,c,h₁,h₂⟩ ⟨d,e,f,h₃,h₄⟩
    refine ⟨a+d,b+e,c+f,?_,?_⟩
    · rw [show row t (a+d) (b+e) (c+f) = row t a b c + row t d e f by unfold row; ring,
        h₁,h₃,add_zero]
    rw [show jet r (a+d) (b+e) (c+f) = jet r a b c + jet r d e f by
      unfold jet; simp only [mul_add]; ac_rfl,add_sub_add_comm]
    exact Ideal.add_mem _ h₂ h₄
  smul_mem' := by
    rintro z p ⟨a,b,c,h₁,h₂⟩
    refine ⟨a*C z,b*C z,c*C z,?_,?_⟩
    · rw [show row t (a*C z) (b*C z) (c*C z) = row t a b c*C z by unfold row; ring,h₁,zero_mul]
    rw [show jet r (a*C z) (b*C z) (c*C z) = jet r a b c*C z by
      unfold jet; simp only [add_mul,mul_assoc],smul_eq_C_mul,mul_comm (C z),← sub_mul]
    exact Ideal.mul_mem_right _ _ h₂

theorem probe_mul (h : F ∈ probe r t) (G : P N) : F*G ∈ probe r t := by
  obtain ⟨a,b,c,h₁,h₂⟩ := h
  refine ⟨a*G,b*G,c*G,?_,?_⟩
  · rw [show row t (a*G) (b*G) (c*G) = row t a b c*G by unfold row; ring,h₁,zero_mul]
  rw [show jet r (a*G) (b*G) (c*G) = jet r a b c*G by
    unfold jet; simp only [add_mul,mul_assoc],← sub_mul]
  exact Ideal.mul_mem_right _ _ h₂

theorem probe_of_diff (h : G ∈ probe r t) (he : F-G ∈ J r 19) : F ∈ probe r t := by
  have h' : F-G ∈ probe r t := ⟨0,0,0,by simp [row],by simpa [jet] using he⟩
  simpa using (probe r t).add_mem h' h

def flip (r : Sites N) := Equiv.swap (r 4) (r 5)

theorem TwoPairs.flip (h : TwoPairs r ρ) :
    ∀ i ∈ cluster r, (ρ ∘ PairedH03.flip r) i ∈ cluster r := by
  intro i hi
  apply h.maps
  by_cases h₁ : i = r 4
  · simp [h₁,PairedH03.flip,site_mem]
  by_cases h₂ : i = r 5
  · simp [h₂,PairedH03.flip,site_mem]
  simpa [PairedH03.flip,Equiv.swap_apply_of_ne_of_ne h₁ h₂] using hi

theorem flip_zero (r : Sites N) : flip r (r 0) = r 0 := by
  exact Equiv.swap_apply_of_ne_of_ne (by simp [r.injective.eq_iff]) (by simp [r.injective.eq_iff])

theorem transport_order {n : ℕ} (h : TwoPairs r ρ) (hf : F ∈ J r n) :
    rename ρ F ∈ J r n ∧ rename (ρ ∘ flip r) F ∈ J r n := by
  constructor
  · simpa only [h.w₀,J] using relative_rename ρ h.maps hf
  simpa only [Function.comp_apply,flip_zero,h.w₀,J] using relative_rename _ h.flip hf

end FQHEResearch.PairedH03
