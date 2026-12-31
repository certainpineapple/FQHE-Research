import FQHEResearch.ChargedF05Parameters

/-! An expression in row images specializes coherently through all
levels. In particular any expression constructed at the next level
can be used unchanged one level earlier. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {k j n p : ℕ}

inductive Program (k : ℕ)
  | row (F G : Symbol k)
  | add (s t : Program k)
  | scale (a : ℂ) (t : Program k)

def run (p n : ℕ) : Program k → Chart k j → V n
  | .row F G,q => atom p n F G q
  | .add s t,q => run p n s q + run p n t q
  | .scale a t,q => C a * run p n t q

theorem reg_run (p : ℕ) (hk : 1 ≤ k) (hu : k ≤ 2) (t : Program k) :
    Family (coeffs k j) (run p n t) := by
  induction t with
  | row F G => exact reg_atom p hk hu F G
  | add _ _ h g => exact h.add g
  | scale a _ h => exact (Family.const (C a)).mul h

def marker (p : ℕ) (q : Chart k j) (i : Fin k) := rate p (q.seen i) * slope q i

theorem marker_ne (hp : 1 ≤ p) (q : Chart k j) (i : Fin k) : marker p q i ≠ 0 :=
  mul_ne_zero (rate_ne hp _) (slope_ne q i)

theorem pin_atom (hp : 1 ≤ p) (q : Chart k j) (i : Fin k) (F G : Symbol k) :
    pin n (q.w i) (atom p (n+1) F G q) =
      C (marker p q i) * pinned n (q.w i)^(p+1) * atom p n F G (push q i) := by
  have hw : W (push q i) = W q := rfl
  rw [atom,map_mul,atom,hw,W_factor q i,pin_raw hp,pin_realize,pin_realize,N_push,N_eval,
    mul_assoc _ (raw ..)]
  rfl

theorem pin_run (hp : 1 ≤ p) (q : Chart k j) (i : Fin k) (t : Program k) :
    pin n (q.w i) (run p (n+1) t q) =
      C (marker p q i) * pinned n (q.w i)^(p+1) * run p n t (push q i) := by
  induction t with
  | row F G => exact pin_atom hp q i F G
  | add _ _ h g => rw [run,run,map_add,h,g,mul_add]
  | scale a _ h =>
    rw [run,run,map_mul,show pin n (q.w i) (C a) = C a from chargedResidueHeadSpecialize_C ..,
      h,mul_left_comm]

def Sym (f : V n) := ∀ σ : Equiv.Perm (Fin n), rename σ f = f

def Normal (p n : ℕ) (q : Chart k j) :=
  ∀ t : Program k, ∃ f : V n, Sym f ∧ run p n t q = base p n * f

theorem pin_sym {f : V (n+1)} (hf : Sym f) (w : ℂ) :
    Sym (pin n w f) := by
  intro σ
  let τ : Equiv.Perm (Fin (n+1)) :=
    { toFun := Fin.cons 0 (fun i => (σ i).succ)
      invFun := Fin.cons 0 (fun i => (σ.symm i).succ)
      left_inv := by intro i; cases i using Fin.cases <;> simp
      right_inv := by intro i; cases i using Fin.cases <;> simp }
  have h (g : V (n+1)) : rename σ (pin n w g) =
      pin n w (rename τ g) := by
    induction g using MvPolynomial.induction_on with
    | C z => simp [pin,chargedResidueHeadSpecialize_C]
    | add g l h e => simp [map_add,h,e]
    | mul_X g i h =>
      rw [map_mul,map_mul,map_mul,map_mul,h,rename_X]
      cases i using Fin.cases <;>
        simp [τ,pin,chargedResidueHeadSpecialize_X_zero,chargedResidueHeadSpecialize_X_succ]
  rw [h,hf]

end FQHEResearch.OrbitalWindow.Mark
