import FQHEResearch.StaticD05Lines

/-! Internal order is measured in the ideal of the two relative modes
orthogonal to the cluster separation mode. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane JainDifferencePrime MvPolynomial
noncomputable section

def Triangle (i j k : Fin 6) : Prop :=
  (ends i).1 = (ends j).1 ∧ (ends i).2 = (ends k).1 ∧ (ends j).2 = (ends k).2

instance (i j k) : Decidable (Triangle i j k) := by unfold Triangle; infer_instance

theorem triangle_sum {i j k} (h : Triangle i j k) : line j = line i + line k := by
  unfold line difference
  rw [h.1,h.2.1,h.2.2]; ring

set_option maxHeartbeats 600000 in
theorem triangle_cases : ∀ i j k, i ≠ j → k ≠ i → k ≠ j →
    (∃ t, Inside t i ∧ Inside t j ∧ Inside t k) →
    Triangle i j k ∨ Triangle i k j ∨ Triangle j i k ∨
    Triangle j k i ∨ Triangle k i j ∨ Triangle k j i := by decide

variable {t : Fin 7} {i j k : Fin 6} {d : ℕ} {f : P 4}

theorem span_internal (hi : Inside t i) (hj : Inside t j) (hk : Inside t k) (hn : i ≠ j) :
    ∃ a b : P 4, line k = line i*a + line j*b := by
  by_cases h : k = i
  · exact ⟨1,0,by simp [h]⟩
  by_cases h' : k = j
  · exact ⟨0,1,by simp [h']⟩
  rcases triangle_cases i j k hn h h' ⟨t,hi,hj,hk⟩ with q|q|q|q|q|q
  · exact ⟨-1,1,by rw [triangle_sum q]; ring⟩
  · exact ⟨1,1,by rw [triangle_sum q]; ring⟩
  · exact ⟨1,-1,by rw [triangle_sum q]; ring⟩
  · exact ⟨1,1,by rw [triangle_sum q]; ring⟩
  · exact ⟨1,-1,by rw [triangle_sum q]; ring⟩
  · exact ⟨-1,1,by rw [triangle_sum q]; ring⟩

/-- Membership in the d-th power of the internal difference ideal. -/
inductive Deep (t : Fin 7) : ℕ → P 4 → Prop
  | base (g : P 4) : Deep t 0 g
  | zero (m : ℕ) : Deep t m 0
  | add {m : ℕ} {g h : P 4} : Deep t m g → Deep t m h → Deep t m (g+h)
  | step {m : ℕ} {g : P 4} {e : Fin 6} :
      Inside t e → Deep t m g → Deep t (m+1) (line e*g)

theorem Deep.mul (h : Deep t d f) (x : P 4) : Deep t d (x*f) := by
  induction h with
  | base => exact .base _
  | zero => rw [mul_zero]; exact .zero _
  | add _ _ a b => rw [mul_add]; exact a.add b
  | step he _ ih => rw [mul_left_comm]; exact .step he ih

theorem Deep.split (h : Deep t d f) (hi : Inside t i) (hj : Inside t j)
    (hn : i ≠ j) (hd : 0 < d) :
    ∃ a b, Deep t (d-1) a ∧ Deep t (d-1) b ∧ f = line i*a + line j*b := by
  induction h with
  | base => omega
  | zero => exact ⟨0,0,.zero _,.zero _,by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨a,b,ha,hb,he⟩ := h₁ hd
    obtain ⟨c,u,hc,hu,hg⟩ := h₂ hd
    exact ⟨_,_,ha.add hc,hb.add hu,by rw [he,hg]; ring⟩
  | step hk hg _ =>
    obtain ⟨a,b,he⟩ := span_internal hi hj hk hn
    exact ⟨_,_,hg.mul a,hg.mul b,by rw [he]; ring⟩

end
end FQHEResearch.StaticD05.Four
