import FQHEResearch.LaughlinE01Operator

/-! Local annihilating polynomials with only nonnegative integral roots.
No simultaneous diagonalization or Jack orthogonality is needed. -/

open Equiv
noncomputable section
namespace FQHEResearch.Laughlin

variable {s : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

inductive Killed (T : V →ₗ[ℂ] V) : V → Prop
  | zero : Killed T 0
  | step {f : V} (n : ℕ) : Killed T (T f - (n : ℂ) • f) → Killed T f

namespace Killed
variable {T : V →ₗ[ℂ] V} {f g : V}

theorem map {U : V →ₗ[ℂ] V} (hc : ∀ x, U (T x) = T (U x))
    (h : Killed T f) : Killed T (U f) := by
  induction h with
  | zero => rw [map_zero]; exact zero
  | step n _ ih =>
    rw [map_sub, map_smul, hc] at ih
    exact step n ih

theorem shift (n : ℕ) (h : Killed T f) : Killed T (T f - (n : ℂ) • f) := by
  let U := T - (n : ℂ) • (LinearMap.id : V →ₗ[ℂ] V)
  exact map (U := U) (fun x => by
    simp only [U, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul]) h

theorem add (hf : Killed T f) (hg : Killed T g) : Killed T (f+g) := by
  induction hf generalizing g with
  | zero => simpa using hg
  | @step f n h ih =>
    apply step n
    rw [map_add, smul_add, add_sub_add_comm]
    exact ih (shift n hg)

def space (T : V →ₗ[ℂ] V) : Submodule ℂ V where
  carrier := {f | Killed T f}
  zero_mem' := zero
  add_mem' := fun hf hg => add hf hg
  smul_mem' c f h :=
    map (U := c • (LinearMap.id : V →ₗ[ℂ] V)) (fun x => by simp) h

theorem all (w : Perm (Fin s)) (r : ℕ) (i : Fin s) (f : P s) :
    Killed (op w r i) f := by
  change f ∈ space (op w r i)
  apply poly_induction f _ (fun _ _ => Submodule.add_mem _) (fun c _ => Submodule.smul_mem _ c)
  intro q
  induction q using (measure (score w)).wf.induction with
  | h q ih =>
    apply Killed.step (diag w r i q)
    exact op_lower w r i q (space (op w r i)) (fun p hp => ih p hp.1)

end Killed

end FQHEResearch.Laughlin
