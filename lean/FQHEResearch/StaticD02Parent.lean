import FQHEResearch.StaticD02Powers
import FQHEResearch.ChargedB01LiteralDomain

/-! The entire unprojected kernel, including both exchange parities. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

abbrev Exterior (m n : ℕ) := chargedAlternatingTensorSpace (m+2) n

theorem alternating_iff (T : Table n m) :
    T ∈ sector 0 n m ↔ T ∈ Exterior m n := by
  change (∀ r (i j : Fin n), i ≠ j → T (r ∘ Equiv.swap i j) =
    -(-1 : ℂ)^0 * T r) ↔ chargedTensorAlt T
  simp [chargedTensorAlt]

def lifted (p q m : ℕ) :
    Exterior m (q+1) →ₗ[ℂ] States p (q+1) (flux q m p) :=
  (coordinates p _ _).toLinearMap ∘ₗ
    ((multiply q m p) ∘ₗ (Exterior m (q+1)).subtype).codRestrict (sector p _ _)
      (fun T => (multiply_sector p _).mpr ((alternating_iff _).mpr T.prop))

theorem table_lifted (p : ℕ) (T : Exterior m (q+1)) :
    table p _ _ (lifted p q m T) = multiply q m p T.val := by
  simp only [table, lifted, comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

theorem table_injective (p n M : ℕ) : Function.Injective (table p n M) :=
  (sector p n M).subtype_injective.comp (coordinates p n M).symm.injective

theorem lifted_injective (p q m : ℕ) : Function.Injective (lifted p q m) := by
  intro T U h
  apply Subtype.ext
  apply multiply_injective q m p
  rw [← table_lifted, ← table_lifted, h]

theorem no_pair (p M : ℕ) (x : States p 1 M) : H p 1 M x = 0 := by
  have hh : IsEmpty (Channel 1 p) := ⟨fun l => by
    have he := l.1.prop
    exact (ne_of_lt he) (Subsingleton.elim _ _)⟩
  simp [H, contact, penalty]

theorem parent_positive (p n M : ℕ) : Positive (H p n M) := by
  apply penalty_positive
  unfold sphereWeight tkRatio
  have ht := planeWeight_pos p
  split_ifs <;> positivity

private theorem no_flux (hp : 1 ≤ p) (h : ¬ 0 < flux q m p) : q = 0 := by
  rw [flux_eq] at h
  by_contra hn
  have : 0 < p*q := Nat.mul_pos hp (Nat.pos_of_ne_zero hn)
  omega

theorem parent_zero_iff (hp : 1 ≤ p) (x : States p (q+1) (flux q m p)) :
    H p _ _ x = 0 ↔ ∀ e s,
      Vanish p (pairAt (flux q m p) e s (table p _ _ x)) := by
  by_cases hM : 0 < flux q m p
  · rw [pairAt_order_iff]
    exact contact_zero_iff _ hM x
  · have hq := no_flux hp hM
    subst q
    exact iff_of_true (no_pair _ _ _) fun e => False.elim
      (e.prop.ne (by omega))

theorem lifted_kernel (p q m : ℕ) (hp : 1 ≤ p) :
    ker (H p (q+1) (flux q m p)) = range (lifted p q m) := by
  ext x
  rw [mem_ker, parent_zero_iff hp]
  constructor
  · intro hv
    have ht : table p _ _ x ∈ sector p _ _ := ((coordinates p _ _).symm x).prop
    have hc : ∃ M, 0 < M ∧ CleanZero p M (table p _ _ x) := by
      by_cases hM : 0 < flux q m p
      · exact ⟨_, hM, fun e s _ _ _ => hv e s⟩
      · have hq := no_flux hp hM
        subst q
        exact ⟨1, by decide, fun e => False.elim (e.prop.ne (by omega))⟩
    obtain ⟨M,hM,hz⟩ := hc
    obtain ⟨T,hT,he⟩ := descend (m := m) hM _ ht hz
    refine ⟨⟨T,(alternating_iff _).mp hT⟩, table_injective p _ _ ?_⟩
    rw [table_lifted]
    exact he
  · rintro ⟨T,rfl⟩
    rw [table_lifted]
    exact multiply_vanish _ _ _

end
end FQHEResearch.StaticD02
