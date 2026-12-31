import FQHEResearch.StaticD05Relative

/-! Any two distinct pair modes span the relative plane. -/

namespace FQHEResearch.StaticD05
open MvPolynomial JainDifferencePrime StaticD03.Plane
noncomputable section

private theorem spans_edge (u v a : Fin 3) (hne : u ≠ v) :
    ∃ c b : ℂ, factor a = factor u * C c + factor v * C b := by
  by_cases hu : a = u
  · exact ⟨1, 0, by simp [hu]⟩
  by_cases hv : a = v
  · exact ⟨0, 1, by simp [hv]⟩
  have he : factor 1 = factor 0 + factor 2 := by
    change X (2 : Fin 3) - X 0 = (X 1 - X 0) + (X 2 - X 1 : P 3)
    ring
  fin_cases u <;> fin_cases v <;> fin_cases a <;>
    first | exact (hu rfl).elim | exact (hv rfl).elim | exact (hne rfl).elim |
      (refine ⟨1, 1, ?_⟩; simp [he, add_comm]; done) |
      (refine ⟨1, -1, ?_⟩; simp [he] <;> ring1) |
      exact ⟨-1, 1, by simp [he] <;> ring⟩

private theorem spans_diff (u v : Fin 3) (hne : u ≠ v) (i j : Fin 3) :
    ∃ c b : ℂ, difference i j = factor u * C c + factor v * C b := by
  by_cases h : i = j
  · exact ⟨0, 0, by simp [h, difference]⟩
  obtain ⟨a, ha⟩ := (show ∀ i j : Fin 3, i ≠ j →
    ∃ a, edge a = (i,j) ∨ edge a = (j,i) by decide) i j h
  obtain ⟨c,b,hc⟩ := spans_edge u v a hne
  unfold factor at hc
  rcases ha with ha | ha
  · rw [ha] at hc
    exact ⟨c,b,hc⟩
  · rw [ha] at hc
    refine ⟨-c,-b,?_⟩
    rw [map_neg, map_neg, mul_neg, mul_neg, ← neg_add, factor, factor, ← hc]
    simp [difference]

theorem split_binary (u v : Fin 3) (hne : u ≠ v)
    {d : ℕ} {f : P 3} (hf : Relative 3 d f) (hd : 0 < d) :
    ∃ a b, Relative 3 (d-1) a ∧ Relative 3 (d-1) b ∧ f = factor u * a + factor v * b := by
  induction hf with
  | const _ => omega
  | zero m => exact ⟨0, 0, .zero _, .zero _, by simp⟩
  | add _ _ h g =>
    obtain ⟨a,b,ha,hb,he⟩ := h hd
    obtain ⟨c,t,hc,ht,hg⟩ := g hd
    exact ⟨_,_,ha.add hc,hb.add ht,by rw [he,hg]; ring⟩
  | step i j h _ =>
    obtain ⟨c,b,hc⟩ := spans_diff u v hne i j
    exact ⟨_,_,h.scale c,h.scale b,by unfold difference at hc; rw [hc]; ring⟩

end
end FQHEResearch.StaticD05
