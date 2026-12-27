import FQHEResearch.LaughlinE01Adjoint
import FQHEResearch.LaughlinE01Annihilator

/-! Finite window lemma. Pairings against small monomials suffice, even
without assuming symmetry of the input polynomial. -/

open Equiv
noncomputable section
namespace FQHEResearch.Laughlin

variable {s r L : ℕ} {K : ℤ}

def Silent (r L : ℕ) (K : ℤ) (f : P s) :=
  ∀ p : Exp s, size p = K → (∀ j, p j + r * (s-1) ≤ L) → pairing r L f (mono p) = 0

private theorem silent_op (hr : 0 < r) (i : Fin s) (f : P s) (hf : Silent r L K f) :
    Silent r L K (op 1 r i f) := by
  intro p hp hb
  have hh := op_lower Fin.revPerm r i p (LinearMap.ker (pairing r L f)) (by
    intro q hq
    apply hf q (hq.2.1.trans hp)
    intro j
    have hqj := hq.2.2 (L - r * (s-1)) (fun k => Nat.le_sub_of_add_le (hb k)) j
    have := hb j
    omega)
  rw [LinearMap.mem_ker, map_sub, map_smul, hf p hp hb, smul_zero, sub_zero] at hh
  have h := adjoint hr L i f (mono p)
  rwa [hf p hp hb, mul_zero, hh, add_zero] at h

private theorem raises_max (w : Perm (Fin s)) (q : Exp s) {k : Fin s}
    (h : L < q k + r*(s-1)) : ∃ i, L < diag w r i q := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ q ⟨k, Finset.mem_univ _⟩
  let S := Finset.univ.filter (fun a => q a = q j)
  obtain ⟨i, hi, ht⟩ := Finset.exists_max_image S w ⟨j, by simp [S]⟩
  have he : q i = q j := (Finset.mem_filter.mp hi).2
  have h₁ (a) : q a ≤ q i := he.symm ▸ hj a (Finset.mem_univ _)
  have h₂ (a) (ha : q a = q i) : w a ≤ w i :=
    ht a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.trans he⟩)
  exact ⟨i, by rw [diag_max w r i q h₁ h₂]; have := h₁ k; omega⟩

theorem silent_window (hr : 0 < r) (f : P s) (hf : Silent r L K f)
    (q : Exp s) (hq : size q = K) (hb : ∀ j, q j ≤ L) :
    pairing r L f (mono q) = 0 := by
  induction q using (measure (score (Fin.revPerm (n := s)))).wf.induction generalizing f with
  | h q ih =>
    by_cases hu : ∀ j, q j + r*(s-1) ≤ L
    · exact hf q hq hu
    obtain ⟨k, hk⟩ := not_forall.mp hu
    obtain ⟨i, hi⟩ := raises_max Fin.revPerm q (k := k) (lt_of_not_ge hk)
    have hs := Killed.all 1 r i f
    induction hs with
    | zero => simp
    | @step f n _ ind =>
      have hv : Silent r L K (op 1 r i f - (n : ℂ) • f) := by
        intro p hp ht
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          silent_op hr i f hf p hp ht, hf p hp ht, smul_zero, sub_zero]
      have hl := op_lower Fin.revPerm r i q (LinearMap.ker (pairing r L f)) (by
        intro p hp
        exact ih p hp.1 f hf (hp.2.1.trans hq) (hp.2.2 L hb))
      have hd := adjoint hr L i f (mono q)
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hl
      have hn := ind hv
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        sub_eq_zero] at hn
      rw [hn, hl, ← add_mul] at hd
      have hne : (n : ℂ) + diag Fin.revPerm r i q ≠ (L : ℂ) := by
        exact_mod_cast (show n + diag Fin.revPerm r i q ≠ L by omega)
      exact (mul_eq_zero.mp (by rw [sub_mul, hd, sub_self] :
        ((n : ℂ) + diag Fin.revPerm r i q - L) * pairing r L f (mono q) = 0)).resolve_left
        (sub_ne_zero.mpr hne)

end FQHEResearch.Laughlin
