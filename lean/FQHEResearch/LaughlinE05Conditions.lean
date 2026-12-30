import FQHEResearch.LaughlinE05Lift
import FQHEResearch.LaughlinE05SymOrder

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 (by_dual)
noncomputable section

variable {a L m r : ℕ}

def old (r L a : ℕ) : Ideal (Sym a) :=
  lower (symG a 1) (symG a r) r (L+1) a

theorem previous_tests (ha : 0 < a) (hm : m+1 = 2*r) (x : State (a+1) L) :
    (∀ t, contract a L t x ∈ windowSupport a m L hm) ↔
      ∀ p ∈ old r L (a+1), theta (a+1) L p x = 0 := by
  have he : firstIndex 1 (L+1) (a+1) = L+1+1-(a+1) := by
    unfold firstIndex
    rw [one_mul]
    omega
  rw [contract_tests ha hm,old,lower,Nat.add_sub_cancel]
  constructor
  · intro h p hp
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hp
    have hy' : y ∈ relations (a+1) 1 (L+1) := by rw [relations,he]; exact hy
    rw [map_add,LinearMap.add_apply,(ker_theta (by omega) y).mpr hy',h _ hz]
    simp
  · intro h y hy
    exact h _ (Submodule.mem_sup_right hy)

theorem contract_mem (ha : 0 < a) (hm : m+1=2*r)
    {x : State (a+1) L} (hx : x ∈ windowSupport (a+1) m L hm) (t : ℕ) :
    contract a L t x ∈ windowSupport a m L hm := by
  suffices h : ∀ t, contract a L t x ∈ windowSupport a m L hm from h t
  rw [contract_tests ha hm]
  intro y hy
  apply (mem_windowSupport (by omega) hm x).mp hx
  exact propagated_le (symG (a+1) 1) (symG (a+1) r) r (L+1) (a+1) (by omega) hy

theorem detect_submodule {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {S : Submodule ℝ (Module.Dual ℝ V)} {f : Module.Dual ℝ V}
    (h : ∀ x, (∀ g ∈ S, g x = 0) → f x = 0) : f ∈ S := by
  apply by_dual
  intro F hF
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℝ V).surjective F
  exact h x hF

def consequences (r L a : ℕ) : Submodule ℝ (Module.Dual ℝ (State a L)) :=
  ((old r L a).restrictScalars ℝ).map (theta a L)

theorem theta_consequence (ha : 1 ≤ a) (p : Sym a) :
    theta a L p ∈ consequences r L a ↔ p ∈ old r L a := by
  constructor
  · rintro ⟨q,hq,he⟩
    have hker : theta a L (p-q) = 0 := by rw [map_sub,he,sub_self]
    have h := (ker_theta ha _).mp hker
    have ht : firstIndex 1 (L+1) a = L+1+1-a := by
      unfold firstIndex
      rw [one_mul]
      omega
    rw [relations,ht] at h
    have hd : p-q ∈ old r L a := Submodule.mem_sup_left h
    simpa using (old r L a).add_mem hd (show q ∈ old r L a from hq)
  · exact fun h => ⟨p,h,rfl⟩

theorem consequences_iff (ha : 0 < a) (hm : m+1=2*r) (p : Sym (a+1)) :
    p ∈ old r L (a+1) ↔ ∀ x : State (a+1) L,
      (∀ t, contract a L t x ∈ windowSupport a m L hm) → theta (a+1) L p x = 0 := by
  constructor
  · exact fun hp x hx => (previous_tests ha hm x).mp hx _ hp
  · intro h
    apply (theta_consequence (by omega) _).mp
    refine @detect_submodule (State (a+1) L) _ _ (finite_states _ _) _ _ ?_
    intro x hx
    apply h
    rw [previous_tests ha hm]
    exact fun q hq => hx _ ⟨q,hq,rfl⟩

theorem no_new_iff (ha : 0 < a) (hm : m+1=2*r) :
    relations (a+1) r (L+1) ≤ old r L (a+1) ↔
    ∀ x : State (a+1) L, (∀ t, contract a L t x ∈ windowSupport a m L hm) →
      x ∈ windowSupport (a+1) m L hm := by
  constructor
  · intro h x hx
    exact (mem_windowSupport (by omega) hm x).mpr
      (fun p hp => (consequences_iff ha hm p).mp (h hp) _ hx)
  · intro h p hp
    exact (consequences_iff ha hm p).mpr
      (fun x hx => (mem_windowSupport (by omega) hm x).mp (h x hx) p hp)

end
end FQHEResearch.LaughlinE05
