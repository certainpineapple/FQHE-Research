import FQHEResearch.LaughlinE04Detection
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial
variable {V : Type} [AddCommGroup V] [Module ℝ V] {n i j d : ℕ}

theorem by_dual (S : Submodule ℝ V) (x : V)
    (h : ∀ F : V →ₗ[ℝ] ℝ, (∀ y ∈ S, F y = 0) → F x = 0) : x ∈ S := by
  by_contra hn
  obtain ⟨F,hne,hbot⟩ := S.exists_dual_map_eq_bot_of_nmem hn inferInstance
  apply hne
  apply h F
  intro y hy
  have hh := Submodule.mem_map_of_mem (f := F) hy
  rwa [hbot, Submodule.mem_bot] at hh

theorem moment_mem {c : ℝ} {f : List ℕ → V} (S : Submodule ℝ V)
    (h : ∀ w, wt w = d → f w ∈ S) : moment c d f ∈ S := by
  apply by_dual
  intro F hF
  rw [map_moment]
  exact moment_zero _ _ fun w hw => hF _ (h w hw)

def space (n d : ℕ) : Submodule ℝ (P n) :=
  Submodule.span ℝ (ps n '' {w | wt w = d})

lemma ps_mem (n : ℕ) (w : List ℕ) (hw : wt w = d) : ps n w ∈ space n d :=
  Submodule.subset_span ⟨w, hw, rfl⟩

theorem ps_span {F : P n →ₗ[ℝ] ℝ} (h : ∀ w, wt w = d → F (ps n w) = 0) :
    space n d ≤ LinearMap.ker F := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact h w hw

theorem space_one : (1 : P n) ∈ space n 0 := ps_mem n [] rfl

theorem wt_append (w v : List ℕ) : wt (w ++ v) = wt w + wt v := by
  induction w with
  | nil => simp [wt]
  | cons k w ih => simp [wt, ih, add_assoc]

theorem space_mul {p q : P n} (hp : p ∈ space n i) (hq : q ∈ space n j) :
    p*q ∈ space n (i+j) := by
  unfold space at hp hq
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w,hw,rfl⟩ := hp
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨v,hv,rfl⟩ := hq
      have h := ps_mem n (w ++ v) (show wt (w ++ v) = i+j by rw [wt_append, hw, hv])
      simpa [ps,pw,word] using h
    | zero => simp
    | add _ _ _ _ h k => rw [mul_add]; exact Submodule.add_mem _ h k
    | smul _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | zero => simp
  | add _ _ _ _ h k => rw [add_mul]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

theorem space_pow {p : P n} (hp : p ∈ space n i) (k : ℕ) : p^k ∈ space n (i*k) := by
  induction k with
  | zero => simpa using (space_one (n := n))
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact space_mul ih hp

theorem space_prod {ι : Type} (s : Finset ι) (p : ι → P n) (e : ι → ℕ)
    (h : ∀ k ∈ s, p k ∈ space n (e k)) :
    (∏ k ∈ s, p k) ∈ space n (∑ k ∈ s, e k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (space_one (n := n))
  | @insert k s hk ih =>
    rw [prod_insert hk, sum_insert hk]
    exact space_mul (h k (mem_insert_self _ _)) (ih fun _ hj => h _ (mem_insert_of_mem hj))

end FQHEResearch.LaughlinE04
