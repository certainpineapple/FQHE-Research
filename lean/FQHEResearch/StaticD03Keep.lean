import FQHEResearch.StaticD03FiniteJet
import FQHEResearch.StaticD03TensorSum

/-! Orthogonal splitting of the physical contact by the conserved pair
magnetic momentum. The discarded part remains positive on the full space. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter
noncomputable section

def retainedM (N A B m : ℕ) := m ≤ A ∨ 2*(N+2) ≤ m+B

instance (N A B m : ℕ) : Decidable (retainedM N A B m) := by unfold retainedM; infer_instance

def cut (N A B : ℕ) (keep : Bool) (m : ℕ) : ℝ :=
  if decide (retainedM N A B m) = keep then 1 else 0

def selected (p N A B : ℕ) (keep : Bool) (x y : Chart.Pair) :=
  cut N A B keep (momentum x) * physical p N x y

theorem select_psd (p N A B : ℕ) (keep : Bool) (hw : 0 ≤ weight p (1/N)) :
    PSD (selected p N A B keep) := by
  have hg := PSD.splice (fun m => fun a b =>
    cut N A B keep m * matrix p N (axis N m) a b)
    (fun _ => (matrix_psd p N _ hw).scale (by unfold cut; split <;> norm_num)) momentum
  unfold selected
  simpa only [physical, mul_ite, mul_zero] using hg

theorem split_contact (p N A B : ℕ) (a b : Chart.Pair) :
    physical p N a b = selected p N A B true a b + selected p N A B false a b := by
  simp only [selected, cut]
  cases decide (retainedM N A B (momentum a)) <;> simp

theorem selected_momentum (p N A B : ℕ) (a b : Chart.Pair)
    (h : selected p N A B true a b ≠ 0) :
    momentum a = momentum b ∧ retainedM N A B (momentum a) := by
  by_cases he : momentum a = momentum b
  · refine ⟨he,?_⟩
    by_contra hn
    exact h (by simp [selected, cut, hn])
  · exact (h (by simp [selected, physical, he])).elim

/-- Invalid labels are excluded from the physical single-particle
basis. The extension by zero makes the tag lemma unconditional. -/
def maskPair (N : ℕ) (a : Chart.Pair) : ℝ := if valid N a.1 ∧ valid N a.2 then 1 else 0

def partK (p N A B : ℕ) (keep : Bool) (a b : Chart.Pair) :=
  maskPair N a * maskPair N b * selected p N A B keep a b

theorem part_momentum (p N A B : ℕ) (a b : Chart.Pair)
    (h : partK p N A B true a b ≠ 0) :
    momentum a = momentum b ∧ retainedM N A B (momentum a) :=
  selected_momentum _ _ _ _ _ _ (right_ne_zero_of_mul h)

theorem part_tags (p N A B : ℕ) (hA : 2*A < N+2) (hB : 2*B < N+2) :
    blockTags (partK p N A B true) (left N) := by
  intro a b hn
  obtain ⟨he,hr⟩ := part_momentum p N A B a b hn
  have ha : valid N a.1 ∧ valid N a.2 := by
    by_contra h
    exact hn (by simp [partK,maskPair,h])
  have hb : valid N b.1 ∧ valid N b.2 := by
    by_contra h
    exact hn (by simp [partK,maskPair,h])
  have := deficit_bound ha.1
  have := deficit_bound ha.2
  have := deficit_bound hb.1
  have := deficit_bound hb.2
  unfold retainedM momentum at hr
  unfold momentum at he
  simp only [left, decide_eq_decide]
  omega

end
end FQHEResearch.StaticD03.Sphere