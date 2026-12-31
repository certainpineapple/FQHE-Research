import FQHEResearch.ChargedF05Symbols

/-! Regularity of the shifted numerator on the one- and two-pair charts. -/

open Polynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows

variable {k j n : ℕ}

theorem reg_const {f : Chart k j → ℂ} (h : f ∈ coeffs k j) :
    Family (coeffs k j) (fun q => C (f q)) := by
  simpa only [Polynomial.smul_eq_C_mul,mul_one] using Family.scale h (Family.const (1 : Uni))

theorem reg_W : Family (coeffs k j) W := by
  exact Family.prod Finset.univ (fun (q : Chart k j) (i : Fin k) => X-C (q.w i))
    (fun i _ => (Family.const (X : Uni)).sub (reg_const (center_mem (j:=j) i)))

theorem N_pair (q : Chart 2 j) (p : ℕ) :
    N q p = C (beta p) * ((X-C (q.w 0)) + (X-C (q.w 1))) +
      C ((p:ℂ)-c p) * (C (j:ℂ) * (X-C (q.w 0)-C (q.w 1)) + C (marked q 1)) := by
  have h₀ : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h₁ : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hj := q.count.symm
  rw [Fin.sum_univ_two] at hj
  simp only [N,Fin.sum_univ_two,omitRoot,h₀,h₁,Finset.prod_singleton,rate,
    marked,pow_one,show (j:ℂ) = q.seen 0 + (q.seen 1:ℂ) by exact_mod_cast hj,
    map_add,map_mul,map_sub]
  ring

theorem reg_N (p : ℕ) (hk : 1 ≤ k) (hu : k ≤ 2) :
    Family (coeffs k j) (fun q => N q p) := by
  interval_cases k
  · have h (q : Chart 1 j) : N q p = C (rate p j) := by
      have hq := q.count
      simp only [Fin.sum_univ_one] at hq
      simp [N,Fin.sum_univ_one,omitRoot,hq]
    simp only [h]
    exact .const _
  · simp only [N_pair]
    have f (i : Fin 2) := reg_const (center_mem (j:=j) i)
    have g (i : Fin 2) := (Family.const X).sub (f i)
    exact ((Family.const _).mul ((g 0).add (g 1))).add ((Family.const _).mul
      (((Family.const _).mul ((g 0).sub (f 1))).add (reg_const (marked_mem 1))))

def atom (p n : ℕ) (F G : Symbol k) (q : Chart k j) :=
  raw p (W q) (N q p) (realize q n F) * realize q n G

theorem reg_atom (p : ℕ) (hk : 1 ≤ k) (hu : k ≤ 2) (F G : Symbol k) :
    Family (coeffs k j) (atom p n F G) :=
  (Family.projection p reg_W (reg_N p hk hu) (reg_realize n F)).mul (reg_realize n G)

end FQHEResearch.OrbitalWindow.Mark
