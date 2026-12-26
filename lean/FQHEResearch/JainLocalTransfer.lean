import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace FQHEResearch.JainLocalTransfer

/-- Paper I lines 139–147: normalized three-point signed sum for an
internal D pair. Coincident nodes at q=1 are automatically added.
The derivation from the projected Slater determinant is separate. -/
noncomputable def parameter (q : ℝ) : ℝ := 3 + 1/q

noncomputable def dWeight (q : ℝ) (f : ℝ → ℝ) : ℝ :=
  (q+1)*f 0 - q*f (1/q) - f 1

theorem dWeight_moments (q : ℝ) (hq : q ≠ 0) :
    dWeight q (fun _ => 1) = 0 ∧
    dWeight q (fun u => u) = -2 ∧
    dWeight q (fun u => u^2) = 2-parameter q := by
  constructor
  · simp [dWeight] <;> ring
  · constructor
    · simp [dWeight] <;> field_simp [hq] <;> ring
    · simp [dWeight, parameter] <;> field_simp [hq] <;> ring

/-- Integrating one independent D node with the physical neighboring
factor 1+u+v preserves the space of affine functions. -/
theorem dStep_affine (q : ℝ) (hq : q ≠ 0) (a b : ℝ) :
    (fun v => dWeight q (fun u => (a+b*u)*(1+u+v))) =
      fun v => (-2*a-parameter q*b)+(-2*b)*v := by
  funext v
  unfold dWeight parameter
  field_simp [hq]
  <;> ring

noncomputable def dSweep (q : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | k+1, f => dSweep q k (fun v => dWeight q (fun u => f u*(1+u+v)))

theorem dSweep_affine (q : ℝ) (hq : q ≠ 0) (k : ℕ) (a b v : ℝ) :
    dSweep q k (fun u => a+b*u) v =
      (-2 : ℝ)^k*(a+(k : ℝ)*parameter q*b/2+b*v) := by
  induction k generalizing a b with
  | zero => simp [dSweep]
  | succ k ih =>
    rw [dSweep, dStep_affine q hq, ih]
    simp only [Nat.cast_succ, pow_succ]
    ring

/-- The actual finite weighted chain, with k+1 D pairs. Each D uses
the three nodes from line 139 and every adjacent factor is included. -/
noncomputable def dSegment (q : ℝ) (k : ℕ) (α β : ℝ) : ℝ :=
  dWeight q (fun u => dSweep q k (fun v => 1+α*v) u*(1+β*u))

/-- Paper I Eq. (10), l=k+1, proved for the weighted chain itself. -/
theorem dSegment_exact (q : ℝ) (hq : q ≠ 0) (k : ℕ) (α β : ℝ) :
    dSegment q k α β =
      (-2 : ℝ)^(k+1)*
        (α+β+(((k+1 : ℕ) : ℝ)*parameter q/2-1)*α*β) := by
  have hs : dSweep q k (fun v => 1+α*v) =
      fun u => (-2 : ℝ)^k*(1+(k : ℝ)*parameter q*α/2+α*u) := by
    funext u
    exact dSweep_affine q hq k 1 α u
  rw [dSegment, hs]
  simp only [dWeight, parameter, Nat.cast_succ, pow_succ]
  field_simp [hq]
  <;> ring

/-- First segment formula in Eq. (8). -/
theorem dSegment_interior (q : ℝ) (hq : q ≠ 0) (k : ℕ) :
    dSegment q k 1 1 =
      (-2 : ℝ)^(k+1)*(1+((k+1 : ℕ) : ℝ)*parameter q/2) := by
  rw [dSegment_exact q hq]
  ring

/-- The single-endpoint and all-D formulas in Eq. (8).
The latter has n=k+3, since l=k+1=n-2. -/
theorem dSegment_endpoint (q : ℝ) (hq : q ≠ 0) (hx : parameter q ≠ 0)
    (k : ℕ) :
    dSegment q k (2/parameter q) 1 =
      (-2 : ℝ)^(k+1)*(1+((k+1 : ℕ) : ℝ)) ∧
    dSegment q k 1 (2/parameter q) =
      (-2 : ℝ)^(k+1)*(1+((k+1 : ℕ) : ℝ)) := by
  constructor <;> rw [dSegment_exact q hq] <;>
    field_simp [hx] <;> ring

theorem dSegment_all (q : ℝ) (hq : q ≠ 0) (hx : parameter q ≠ 0)
    (k : ℕ) :
    dSegment q k (2/parameter q) (2/parameter q) =
      (-2 : ℝ)^(k+1)*(2*(((k+1 : ℕ) : ℝ) + 2)*parameter q-4)/
        (parameter q)^2 := by
  rw [dSegment_exact q hq]
  field_simp [hx]
  <;> ring <;> simp

/-- R=false, S=true; p=2 in the A04 transfer proposition.
R fixes u=0, S=D-3R, as in Eq. (7). -/
noncomputable def rsWeight (q : ℝ) (s : Bool) (f : ℝ → ℝ) : ℝ :=
  match s with
  | false => f 0
  | true => dWeight q f - 3*f 0

/-- A row (r,s) represents the affine function r+(r+s)u. -/
noncomputable def rowFn (z : ℝ × ℝ) (u : ℝ) : ℝ := z.1+(z.1+z.2)*u

/-- Exact row multiplication by the matrices M_R and M_S of A04.
The pair representation avoids additional matrix-library dependencies. -/
noncomputable def rsRowStep (x : ℝ) (s : Bool) (z : ℝ × ℝ) : ℝ × ℝ :=
  match s with
  | false => (z.1,0)
  | true => (z.1*(-5-x)-z.2*x, z.1*x+z.2*(x-2))

theorem rsStep_affine (q : ℝ) (hq : q ≠ 0) (s : Bool) (z : ℝ × ℝ) :
    (fun v => rsWeight q s (fun u => rowFn z u*(1+u+v))) =
      rowFn (rsRowStep (parameter q) s z) := by
  funext v
  cases s with
  | false =>
    simp only [rsWeight, rowFn, rsRowStep]
    ring
  | true =>
    simp only [rsWeight, dWeight, rowFn, rsRowStep, parameter]
    field_simp [hq]
    <;> ring

noncomputable def rsSweep (q : ℝ) : List Bool → (ℝ → ℝ) → (ℝ → ℝ)
  | [], f => f
  | s::w, f => rsSweep q w (fun v => rsWeight q s (fun u => f u*(1+u+v)))

noncomputable def rsRowProduct (x : ℝ) : List Bool → (ℝ × ℝ) → (ℝ × ℝ)
  | [], z => z
  | s::w, z => rsRowProduct x w (rsRowStep x s z)

/-- Arbitrary word: alternating R and S, not just a fixed-size check. -/
theorem rsSweep_affine (q : ℝ) (hq : q ≠ 0) (w : List Bool)
    (z : ℝ × ℝ) :
    rsSweep q w (rowFn z) = rowFn (rsRowProduct (parameter q) w z) := by
  induction w generalizing z with
  | nil => rfl
  | cons s w ih =>
    simp only [rsSweep, rsRowProduct]
    rw [rsStep_affine q hq s z]
    exact ih _

theorem rsRowProduct_snoc (x : ℝ) (w : List Bool) (s : Bool)
    (z : ℝ × ℝ) :
    rsRowProduct x (w ++ [s]) z =
      rsRowStep x s (rsRowProduct x w z) := by
  induction w generalizing z with
  | nil => rfl
  | cons b w ih =>
    exact ih (rsRowStep x b z)

theorem rsWeight_scale (q : ℝ) (s : Bool) (c : ℝ) (f : ℝ → ℝ) :
    rsWeight q s (fun u => c*f u) = c*rsWeight q s f := by
  cases s <;> simp [rsWeight, dWeight] <;> ring

theorem rsEnd (q : ℝ) (hq : q ≠ 0) (hx : parameter q ≠ 0)
    (s : Bool) (z : ℝ × ℝ) :
    rsWeight q s (fun u => rowFn z u*(1+2*u/parameter q)) =
      ((rsRowStep (parameter q) s z).1*parameter q+
        (rsRowStep (parameter q) s z).2*(parameter q-2))/parameter q := by
  have hfun : (fun u => rowFn z u*(1+2*u/parameter q)) =
      fun u => (2/parameter q)*(rowFn z u*(1+u+(parameter q/2-1))) := by
    funext u
    field_simp [hx]
    <;> ring
  rw [hfun, rsWeight_scale]
  have h := congrFun (rsStep_affine q hq s z) (parameter q/2-1)
  rw [h]
  unfold rowFn
  field_simp [hx]
  <;> ring

/-- The raw finite weighted amplitude for a nonempty word w++[s].
The left endpoint factor is scaled by X, then divided by X at the
end; every internal factor and the right endpoint are included. -/
noncomputable def rsAmplitude (q : ℝ) (w : List Bool) (s : Bool) : ℝ :=
  rsWeight q s
    (fun u => rsSweep q w (fun v => parameter q+2*v) u*
      (1+2*u/parameter q))/parameter q

/-- Paper I A04 lines 448–457, conditional only on the explicitly
defined local weighted sum, not on the physical Slater-to-sum bridge. -/
theorem rsAmplitude_transfer (q : ℝ) (hq : q ≠ 0) (hx : parameter q ≠ 0)
    (w : List Bool) (s : Bool) :
    let z := rsRowProduct (parameter q) (w ++ [s])
      (parameter q,2-parameter q)
    rsAmplitude q w s = (z.1*parameter q+z.2*(parameter q-2))/(parameter q)^2 := by
  dsimp only
  unfold rsAmplitude
  have hinit : (fun v : ℝ => parameter q+2*v) = rowFn (parameter q,2-parameter q) := by
    funext v
    simp only [rowFn, Prod.fst, Prod.snd]
    ring
  rw [hinit, rsSweep_affine q hq, rsEnd q hq hx, rsRowProduct_snoc]
  rw [div_div, pow_two]

end FQHEResearch.JainLocalTransfer
