import FQHEResearch.ChargedMvEvalFaithful
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Scalar and vector-valued polynomials in the auxiliary parameters
of (B.42). Coefficient extraction commutes with every linear readout,
also for vectors in infinite-dimensional polynomial spaces. -/

open MvPolynomial
namespace FQHEResearch.ChargedC01

abbrev Args (r : ℕ) := Fin r → ℂ
abbrev Scalar (r : ℕ) := Args r → ℂ

variable {r : ℕ} {f g : Scalar r}

def Regular (f : Scalar r) : Prop :=
  ∃ a : MvPolynomial (Fin r) ℂ, ∀ u, eval u a = f u

theorem reg_const (c : ℂ) : Regular (r:=r) (fun _ => c) :=
  ⟨C c,fun _ => eval_C _⟩

theorem reg_arg (i : Fin r) : Regular (fun u => u i) :=
  ⟨X i,fun _ => eval_X _⟩

theorem Regular.add (hf : Regular f) (hg : Regular g) : Regular (fun u => f u + g u) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun u => by rw [map_add,ha,hb]⟩

theorem Regular.sub (hf : Regular f) (hg : Regular g) : Regular (fun u => f u - g u) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a-b,fun u => by rw [map_sub,ha,hb]⟩

theorem Regular.mul (hf : Regular f) (hg : Regular g) : Regular (fun u => f u * g u) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a*b,fun u => by rw [map_mul,ha,hb]⟩

theorem reg_prod {ι : Type*} (S : Finset ι) (a : ι → Scalar r)
    (h : ∀ i ∈ S, Regular (a i)) : Regular (fun u => ∏ i ∈ S, a i u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (reg_const (r:=r) 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

inductive Family : (Args r → V) → Prop
  | term {a : Scalar r} (h : Regular a) (v : V) : Family (fun u => a u • v)
  | add {x y : Args r → V} (hx : Family x) (hy : Family y) : Family (fun u => x u + y u)

theorem fam_const (v : V) : Family (r:=r) (fun _ => v) := by
  simpa using Family.term (reg_const (r:=r) 1) v

variable {x y : Args r → V}

theorem Family.map (hx : Family x) (L : V →ₗ[ℂ] W) : Family (fun u => L (x u)) := by
  induction hx with
  | term h v => simp only [map_smul]; exact Family.term h (L v)
  | add _ _ ix iy => simp only [map_add]; exact ix.add iy

theorem Regular.smul (hf : Regular f) (hx : Family x) : Family (fun u => f u • x u) := by
  induction hx with
  | term h v => simp only [smul_smul]; exact Family.term (hf.mul h) v
  | add _ _ ix iy => simp only [smul_add]; exact ix.add iy

theorem Family.regular (hx : Family x) (D : V →ₗ[ℂ] ℂ) : Regular (fun u => D (x u)) := by
  induction hx with
  | term h v => simp only [map_smul,smul_eq_mul]; exact h.mul (reg_const _)
  | add _ _ ix iy => simp only [map_add]; exact ix.add iy

def Extracts (L : Scalar r →ₗ[ℂ] ℂ) (x : Args r → V) (v : V) :=
  ∀ D : V →ₗ[ℂ] ℂ, D v = L (fun u => D (x u))

theorem Family.extract (hx : Family x) (L : Scalar r →ₗ[ℂ] ℂ) : ∃ v, Extracts L x v := by
  induction hx with
  | @term a h v =>
    refine ⟨L a • v,fun D => ?_⟩
    simp only [map_smul,smul_eq_mul]
    rw [show (fun u => a u * D v) = D v • a by ext u; simp [mul_comm],
      map_smul,smul_eq_mul,mul_comm]
  | add _ _ ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    refine ⟨a+b,fun D => ?_⟩
    simp only [map_add,ha D,hb D]
    exact (map_add L _ _).symm

theorem Extracts.mem {L : Scalar r →ₗ[ℂ] ℂ} {v : V} (h : Extracts L x v)
    {S : Submodule ℂ V} (hs : ∀ u, x u ∈ S) : v ∈ S := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro D hd
  rw [Submodule.mem_dualAnnihilator] at hd
  rw [h D,show (fun u => D (x u)) = 0 from funext fun u => hd _ (hs u),map_zero]

end FQHEResearch.ChargedC01
