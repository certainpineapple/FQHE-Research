import FQHEResearch.PairedH03Ideal

/-! Exact order in the single displacement variable. We only need
the first nonzero coefficient and multiplicativity. -/

open Finset Polynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {m n : ℕ} {A B D S : Finset I}
  {F G : ℂ[X]}

def Starts (n : ℕ) (F : ℂ[X]) : Prop :=
  ∃ G : ℂ[X], F = X^n * G ∧ G.coeff 0 ≠ 0

theorem starts_zero (h : F.coeff 0 ≠ 0) : Starts 0 F := ⟨F,by simp,h⟩
theorem starts_one : Starts 0 1 := starts_zero (by simp)

theorem Starts.mul (hf : Starts m F) (hg : Starts n G) : Starts (m+n) (F*G) := by
  obtain ⟨A,rfl,ha⟩ := hf
  obtain ⟨B,rfl,hb⟩ := hg
  exact ⟨A*B,by rw [pow_add]; ring,by simpa [coeff_zero_eq_eval_zero] using mul_ne_zero ha hb⟩

theorem Starts.dvd (hf : Starts n F) : X^n ∣ F := by
  obtain ⟨A,hA,_⟩ := hf
  exact ⟨A,hA⟩

theorem Starts.not_dvd (hf : Starts n F) : ¬ X^(n+1) ∣ F := by
  obtain ⟨A,rfl,ha⟩ := hf
  intro h
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at h
  exact ha ((X_dvd_iff.mp h))

theorem Starts.perturb (hf : Starts n F) (h : X^(n+1) ∣ G-F) : Starts n G := by
  obtain ⟨A,rfl,ha⟩ := hf
  obtain ⟨B,hB⟩ := h
  refine ⟨A+X*B,?_,?_⟩
  · rw [sub_eq_iff_eq_add.mp hB,pow_succ]
    ring
  simpa using ha

omit [Fintype I] in
theorem prod_starts (f : I → ℂ[X]) (d : I → ℕ) (h : ∀ i ∈ S, Starts (d i) (f i)) :
    Starts (∑ i ∈ S, d i) (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using starts_one
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun l hl => h l (mem_insert_of_mem hl))

def origin : Ideal ℂ[X] := Ideal.span {X}

theorem origin_iff : F ∈ origin^n ↔ X^n ∣ F := by
  rw [origin,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

end FQHEResearch.PairedH03.Graph
