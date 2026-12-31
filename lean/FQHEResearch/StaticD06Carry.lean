import FQHEResearch.StaticD06Observations

/-! Projection commutes with each contact channel after shifting the
band and degree by the same amount. This shift can be negative. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four MvPolynomial
noncomputable section

def Carries (e : Edge) (M B d D : ℕ) (L : Read) : Prop :=
  ∀ ⦃x F⦄, F ∈ Lifts M x → Relative 4 d (L F) ∧
    ∀ i : Incident e, L (window M B i.val F) = slice i.val d D (L F)

variable {e : Edge} {M B d D : ℕ} {L K : Read}

theorem Carries.add (h : Carries e M B d D L) (g : Carries e M B d D K) :
    Carries e M B d D (L + K) := by
  intro x F hf
  refine ⟨(h hf).1.add (g hf).1,fun i => ?_⟩
  rw [LinearMap.add_apply,LinearMap.add_apply,map_add,(h hf).2,(g hf).2]

theorem Carries.sub (h : Carries e M B d D L) (g : Carries e M B d D K) :
    Carries e M B d D (L - K) := by
  intro x F hf
  refine ⟨(h hf).1.sub (g hf).1,fun i => ?_⟩
  rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,(h hf).2,(g hf).2]

theorem Carries.scale (h : Carries e M B d D L) (a : ℂ) :
    Carries e M B d D (a • L) := by
  intro x F hf
  refine ⟨?_,fun i => ?_⟩
  · rw [LinearMap.smul_apply,← C_mul']; exact (h hf).1.scale _
  · rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,(h hf).2]

theorem Carries.lower (h : Carries e M B (d+1) (D+1) L) :
    Carries e M B d D (diff e ∘ₗ L) := by
  intro x F hf
  have hd := diff_grade e (h hf).1
  rw [Nat.add_sub_cancel] at hd
  refine ⟨hd,fun i => ?_⟩
  rw [LinearMap.comp_apply,(h hf).2,diff_slice i.prop (h hf).1,Nat.add_sub_cancel]
  rfl

theorem Carries.power {r : ℕ} (h : Carries e M B (d+r) (D+r) L) :
    Carries e M B d D ((diff e ^ r) ∘ₗ L) := by
  induction r generalizing d D with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ']
    rw [show d+(r+1) = d+1+r by omega,show D+(r+1) = D+1+r by omega] at h
    exact (ih h).lower

theorem Carries.extractRow {r : ℕ} (h : Carries e M B (d+r) (D+r) L) :
    Carries e M B d D (extract e r ∘ₗ L) := by
  have hc : Carries e M B d D (mid e ∘ₗ ((diff e ^ r) ∘ₗ L)) := by
    intro x F hf
    refine ⟨center_relative_grade e (h.power hf).1,fun i => ?_⟩
    rw [LinearMap.comp_apply,(h.power hf).2]
    exact center_slice i.prop (h.power hf).1 _
  exact hc.scale _

theorem component_grade {q : ℕ} (hm : q ≤ M+2) (hb : q ≤ B+2) (e : Edge) (c b : Spin) :
    Carries e M B (outgoing M q c) (outgoing B q c) (component e q c b) := by
  unfold component
  split
  · apply Carries.extractRow
    intro x F hf
    have he (n : ℕ) (hn : q ≤ n+2) :
        outgoing n q c + (q+arity b-2) = n+bars (pattern e b c) := by
      rw [pattern_bars]; unfold outgoing; omega
    rw [he M hm,he B hb]
    exact ⟨hf.2 _,fun _ => rfl⟩
  · intro x F _
    refine ⟨.zero _,fun _ => ?_⟩
    simp

theorem output_grade {q : ℕ} (hm : q ≤ M+2) (hb : q ≤ B+2) (e : Edge) (c : Spin)
    (i : Channel) :
    Carries e M B (outgoing M q c) (outgoing B q c) (outputRow e q c i) := by
  have h := component_grade hm hb e c
  fin_cases i
  · exact ((h _).sub (((h _).sub (h _)).scale _)).sub ((h _).scale _)
  · exact ((h _).sub (h _)).add ((h _).scale _)
  · exact h _
  · exact (h _).add (h _)

end
end FQHEResearch.StaticD06
