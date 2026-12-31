import FQHEResearch.StaticD06Pair

/-! The ordered half of the two-pair spectrum in (D.44).
The parity variable is M % 2. -/

namespace FQHEResearch.StaticD06
noncomputable section

def Allowed (p ε j k : ℕ) : Prop :=
  j ≤ k ∧ k ≤ p - 1 ∧ j % 2 = (p - 1) % 2 ∧ k % 2 = (p - 1) % 2 ∧ (j < k ∨ ε = 0)

instance (p ε j k : ℕ) : Decidable (Allowed p ε j k) := by unfold Allowed; infer_instance

def candidates (p ε : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range p) ×ˢ (Finset.range p)).filter (fun t => Allowed p ε t.1 t.2)

theorem mem_candidates {p ε j k : ℕ} (hp : 3 ≤ p) :
    (j,k) ∈ candidates p ε ↔ Allowed p ε j k := by
  simp only [candidates, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact and_iff_right_of_imp fun h => by unfold Allowed at h; omega

theorem candidates_nonempty {p : ℕ} (hp : 3 ≤ p) (ε : ℕ) :
    (candidates p ε).Nonempty :=
  ⟨(p-3,p-1), (mem_candidates hp).mpr (by unfold Allowed; omega)⟩

def values (p ε : ℕ) : Set ℝ :=
  {q | ∃ j k, Allowed p ε j k ∧ excess p j k = q}

def peak (p ε : ℕ) := sSup (values p ε)

/-- The candidate widths including the contact normalization from (D.2). -/
def prediction (p ε : ℕ) := scale p * peak p ε

theorem peak_eq {p ε a b : ℕ} {q : ℝ} (hab : Allowed p ε a b)
    (hv : excess p a b = q) (h : ∀ j k, Allowed p ε j k → excess p j k ≤ q) :
    peak p ε = q := by
  refine IsGreatest.csSup_eq (s := values p ε) ⟨⟨a,b,hab,hv⟩, ?_⟩
  rintro _ ⟨j,k,hjk,rfl⟩
  exact h j k hjk

theorem peak_spec {p : ℕ} (hp : 3 ≤ p) (ε : ℕ) :
    (∃ a b, Allowed p ε a b ∧ excess p a b = peak p ε) ∧
    ∀ j k, Allowed p ε j k → excess p j k ≤ peak p ε := by
  obtain ⟨⟨a,b⟩, hab, hm⟩ := Finset.exists_max_image (candidates p ε)
    (fun t => excess p t.1 t.2) (candidates_nonempty hp ε)
  have ha := (mem_candidates hp).mp hab
  have hu (j k) (h : Allowed p ε j k) : excess p j k ≤ excess p a b :=
    hm (j,k) ((mem_candidates hp).mpr h)
  rw [peak_eq ha rfl hu]
  exact ⟨⟨a,b,ha,rfl⟩, hu⟩

theorem prediction_finite {p : ℕ} (hp : 3 ≤ p) (ε : ℕ) :
    IsGreatest ((fun t : ℕ × ℕ => scale p * excess p t.1 t.2) ''
      (↑(candidates p ε) : Set (ℕ × ℕ))) (prediction p ε) := by
  obtain ⟨⟨a,b,ha,he⟩,hu⟩ := peak_spec hp ε
  refine ⟨⟨(a,b), (mem_candidates hp).mpr ha, congrArg (scale p * ·) he⟩, ?_⟩
  rintro _ ⟨⟨j,k⟩,hjk,rfl⟩
  exact mul_le_mul_of_nonneg_left (hu j k ((mem_candidates hp).mp hjk)) (scale_pos p).le

end
end FQHEResearch.StaticD06
