import FQHEResearch.StaticD06Bands

/-! Explicit statistics projection on matching coordinates.
For equal degrees there is just one component when ε is zero. -/

namespace FQHEResearch.StaticD06
noncomputable section

def mode (p ε a b : ℕ) : Band := fun s =>
  χ p s.1 * (if s.2 = (a,b) then 1 else if s.2 = (b,a) then sign ε else 0)

structure Fits (p ε a b : ℕ) : Prop where
  bound : a+b ≤ cutoff p
  left : a % 2 = (p-1) % 2
  right : b % 2 = (p-1) % 2
  diag : a = b → ε = 0

variable {p ε a b : ℕ}

theorem Allowed.fits (h : Allowed p ε a b) : Fits p ε a b := by
  unfold Allowed at h
  constructor <;> first | omega | (unfold cutoff; omega)

theorem mode_support {t : I} {j k : ℕ} (hn : mode p ε a b (t,j,k) ≠ 0) :
    j = a ∧ k = b ∨ j = b ∧ k = a := by
  simp only [mode, Prod.mk.injEq] at hn
  split_ifs at hn <;> simp_all

theorem mode_statistics (h : Fits p ε a b) : Statistics p ε (mode p ε a b) := by
  constructor
  · intro t j k hn
    rcases mode_support hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h.bound,h.left,h.right⟩
    · exact ⟨(Nat.add_comm _ _).trans_le h.bound,h.right,h.left⟩
  · intro t j k
    simp only [mode,Prod.mk.injEq]
    by_cases he : a = b
    · rw [he,h.diag he]
      simp [sign,and_comm]
    · by_cases hx : j = a ∧ k = b
      · obtain ⟨rfl,rfl⟩ := hx
        simp [he, Ne.symm he,mul_comm]
      by_cases hy : j = b ∧ k = a
      · obtain ⟨rfl,rfl⟩ := hy
        simp [he,Ne.symm he,mul_left_comm (sign ε),sign_sq]
      have hx' : ¬(k = b ∧ j = a) := mt And.symm hx
      have hy' : ¬(k = a ∧ j = b) := mt And.symm hy
      simp [hx,hy,hx',hy']
  · intro t j k
    simp [mode,χ]

theorem mode_pos (h : Fits p ε a b) : 0 < bandMass p (mode p ε a b) := by
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨(0,a,b),mem_slots.mpr h.bound,?_⟩
  simp [mode,χ]

theorem mode_energy {q : ℝ}
    (h : ∀ z, localExcess p a b z = ‖z‖^2 * q) :
    bandEnergy p (mode p ε a b) = bandMass p (mode p ε a b) * q := by
  rw [bandEnergy,bandMass,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  rintro ⟨t,j,k⟩ _
  by_cases hn : mode p ε a b (t,j,k) = 0
  · simp [hn,local_zero]
  rcases mode_support hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h _
  · exact (local_swap p k j _).trans (h _)

end
end FQHEResearch.StaticD06
