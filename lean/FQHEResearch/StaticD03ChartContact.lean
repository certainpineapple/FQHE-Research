import FQHEResearch.StaticD03ChartJet
import FQHEResearch.StaticD01Spinor

/-! One-particle and pair entries in the homogeneous spinor chart.
Use the unnormalized basis with limiting squared norms r!. The index
false is the LLL. Both orbitals have bidegree (N+1,1). -/

namespace FQHEResearch.StaticD03.Chart
open Filter Topology StaticD01
noncomputable section

abbrev Orb := Bool × ℕ

/-- The lower orbital is homogenized by uū+vv̄. The upper is obtained
by the spinor derivative v̄∂u − ū∂v. -/
def powers (o : Orb) (side : Bool) : Powers :=
  if o.1 then (if side then ⟨o.2-1,0⟩ else ⟨o.2,1⟩)
  else if side then ⟨o.2+1,1⟩ else ⟨o.2,0⟩

def coeff (o : Orb) (side : Bool) (t : ℝ) :=
  if o.1 then (if side then -(o.2:ℝ) else 1+(2-o.2)*t)
  else if side then t else 1

theorem coeff_cont (o : Orb) (side : Bool) : Continuous (coeff o side) := by
  unfold coeff
  split_ifs <;> fun_prop

def normSq (o : Orb) (t : ℝ) :=
  let j : ℕ := if o.1 then 2 else 0
  (1+t)*(1+j*t)*radial 1 (1+j) o.2 t

theorem normSq_regular (o : Orb) : ContinuousAt (normSq o) 0 := by
  unfold normSq
  exact ContinuousAt.mul (by fun_prop) (radial_regular (by decide) _ _)

theorem normSq_zero (o : Orb) : normSq o 0 = Nat.factorial o.2 := by
  simp [normSq, radial_zero]

def weight (p : ℕ) (t : ℝ) := planeWeight p * ratio p t * (1+t)

theorem weight_regular (p : ℕ) : ContinuousAt (weight p) 0 :=
  (continuousAt_const.mul (ratio_regular p)).mul (continuousAt_const.add continuousAt_id)

theorem weight_zero (p : ℕ) : weight p 0 = planeWeight p := by simp [weight, ratio_zero]

theorem weight_flux (p N : ℕ) (hn : 0 < N) :
    weight p (1/N) = sphereWeight p N * ((N:ℝ)+1)^2 / N := by
  unfold weight sphereWeight
  have hr : ratio p (1/N) = if p = 2 then tkRatio N else 1 := by
    by_cases h : p = 2
    · subst p
      simpa using ratio_flux N hn
    · simp [ratio, h]
  rw [hr]
  field_simp
  ring

abbrev Pair := Orb × Orb
abbrev Side := Bool × Bool

def monomial (x : Pair) (i : Side) : Product := ⟨powers x.1 i.1, powers x.2 i.2⟩

def scale (x : Pair) (i : Side) (t : ℝ) := coeff x.1 i.1 t * coeff x.2 i.2 t

theorem scale_cont (x : Pair) (i : Side) : Continuous (scale x i) :=
  (coeff_cont _ _).mul (coeff_cont _ _)

/-- Ordered, labelled matrix entry. Statistics are imposed when summing
over the two assignments of the pair. -/
def contact (p : ℕ) (x y : Pair) (t : ℝ) : ℝ :=
  weight p t * ∑ i : Side, ∑ j : Side, scale x i t * scale y j t *
    ∑ o : Order p, overlap (monomial x i) (monomial y j) o.val.1.val o.val.2.val t

theorem contact_regular (p : ℕ) (x y : Pair) : ContinuousAt (contact p x y) 0 := by
  unfold ContinuousAt contact
  refine (weight_regular p).tendsto.mul (tendsto_finset_sum _ fun i _ =>
    tendsto_finset_sum _ fun j _ => ?_)
  exact ((scale_cont _ _).continuousAt.mul (scale_cont _ _).continuousAt).tendsto.mul
    (tendsto_finset_sum _ fun o _ => (overlap_regular _ _ _ _).tendsto)

theorem contact_limit (p : ℕ) (x y : Pair) :
    Tendsto (fun n : ℕ => contact p x y (1/n)) atTop
      (𝓝 (planeWeight p * ∑ i : Side, ∑ j : Side, scale x i 0 * scale y j 0 *
        ∑ o : Order p,
          let k := o.val.1.val
          let h := o.val.2.val
          let u := monomial x i
          let v := monomial y j
          planeJet u k h * planeJet v k h *
            gaussian (exponent u k h 0 0) (exponent v k h 0 0))) := by
  have h := (contact_regular p x y).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  simpa only [Function.comp_def, contact, weight_zero, overlap_zero] using h

end
end FQHEResearch.StaticD03.Chart