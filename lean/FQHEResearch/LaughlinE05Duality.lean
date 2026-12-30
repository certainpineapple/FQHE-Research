import FQHEResearch.LaughlinE05Pairing

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 (delta by_dual)
noncomputable section

variable {a L m r : ℕ}

theorem onto_dual {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : W →ₗ[ℝ] Module.Dual ℝ V)
    (h : ∀ x, (∀ p, T p x = 0) → x = 0) : Function.Surjective T := by
  intro f
  change f ∈ LinearMap.range T
  apply FQHEResearch.LaughlinE04.by_dual
  intro F hF
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℝ V).surjective F
  rw [h x (fun p => hF _ ⟨p,rfl⟩),map_zero]
  rfl

theorem theta_surjective (a L : ℕ) : Function.Surjective (theta a L) :=
  @onto_dual (State a L) (Sym a) _ _ (finite_states a L) _ _ (theta a L)
    (fun _ => theta_injective_test)

theorem wave_comm (hm : m+1=2*r) (p q : Sym a) :
    theta a L p (wave L hm q) = theta a L q (wave L hm p) := by
  rw [theta_apply,theta_apply,wave_apply,wave_apply]
  congr 1
  ring

def windowSupport (a m L : ℕ) (hm : m+1=2*r) := LinearMap.range (wave (a := a) L hm)

theorem theta_annihilates (ha : 0 < a) (hm : m+1=2*r) (p : Sym a) :
    (∀ x ∈ windowSupport a m L hm, theta a L p x = 0) ↔ p ∈ relations a r (L+1) := by
  rw [relations_iff ha hm,← wave_zero hm]
  constructor
  · intro h
    apply theta_injective_test
    intro q
    rw [wave_comm]
    exact h _ ⟨q,rfl⟩
  · rintro h _ ⟨q,rfl⟩
    rw [wave_comm,h,map_zero]

theorem mem_windowSupport (ha : 0 < a) (hm : m+1=2*r) (x : State a L) :
    x ∈ windowSupport a m L hm ↔ ∀ p ∈ relations a r (L+1), theta a L p x = 0 := by
  constructor
  · exact fun h p hp => (theta_annihilates ha hm p).mpr hp x h
  · intro h
    refine by_dual (windowSupport a m L hm) x ?_
    intro F hF
    obtain ⟨p,rfl⟩ := theta_surjective a L F
    exact h p ((theta_annihilates ha hm p).mp hF)

theorem ker_theta (ha : 0 < a) (p : Sym a) :
    theta a L p = 0 ↔ p ∈ relations a 1 (L+1) := by
  rw [relations_iff ha (show 1+1=2*1 by rfl)]
  constructor
  · intro hp
    rw [← wave_zero (show 1+1=2*1 by rfl)]
    apply theta_injective_test
    intro q
    rw [wave_comm,hp]
    rfl
  · intro hp
    apply LinearMap.ext
    intro x
    rw [theta_apply]
    have he : delta a ^ 1 * p.val ∈ FQHEResearch.LaughlinE04.erased a L :=
      FQHEResearch.LaughlinE04.readout_zero.mp hp
    rw [pow_one] at he
    exact x.property.2 _ he

end
end FQHEResearch.LaughlinE05
