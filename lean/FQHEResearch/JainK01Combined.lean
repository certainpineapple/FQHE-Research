import FQHEResearch.JainK01Cutoffs

/-! Paper II, (II.4). For shells of twelve or more particles the
nine-particle term is redundant. At nine particles it acts alone. -/

namespace FQHEResearch.JainK01Combined
open FQHEResearch
open JainK01Tensor JainK01Parent JainK01Cutoffs JainA02PhysicalHilbert

variable {N M n : ℕ} {x : H N M}

noncomputable def combined : H N M →ₗ[ℂ] H N M :=
  (B 9 2 95 : H N M →ₗ[ℂ] H N M) + B 8 2 72

theorem combined_iff (x : H N M) :
    combined x = 0 ↔ B 9 2 95 x = 0 ∧ B 8 2 72 x = 0 := by
  rw [combined,LinearMap.add_apply]
  constructor
  · intro h
    have he := congrArg (fun y => (@inner ℂ _ _ x y).re) h
    simp only [inner_add_right,Complex.add_re,inner_zero_right,Complex.zero_re] at he
    have h₁ := form_nonneg 9 2 95 x
    have h₂ := form_nonneg 8 2 72 x
    rw [B_zero,B_zero]
    exact ⟨term_zero_of_form _ _ _ x (by linarith),term_zero_of_form _ _ _ x (by linarith)⟩
  · rintro ⟨ha,hb⟩
    rw [ha,hb,add_zero]

theorem redundant (s : ShellSize N n M) :
    combined x = 0 ↔ B 9 2 95 x = 0 := by
  rw [combined_iff]
  exact ⟨And.left,fun h => ⟨h,(ten_iff s).mp h 8 (by decide) (by decide) 72 (by decide)⟩⟩

theorem absent (x : H 8 M) : B 9 2 95 x = 0 := by
  rw [B_zero]
  intro S
  have hc := Finset.card_le_univ S
  rw [Fintype.card_fin] at hc
  rw [term,dif_neg (by omega)]
  rfl

theorem boundary (x : H 8 16) : combined x = 0 ↔ B 8 2 72 x = 0 := by
  rw [combined_iff,and_iff_right (absent x)]

end FQHEResearch.JainK01Combined
