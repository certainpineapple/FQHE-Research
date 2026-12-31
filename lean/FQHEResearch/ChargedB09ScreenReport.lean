import FQHEResearch.ChargedB09SynthesisFlat
import FQHEResearch.ChargedB09PhysicalTest

namespace FQHEResearch.ChargedB09
open Electronic

/-- Only metadata of the already checked physical probes is tested:
all stored exponents fit the literal Fin18 coefficient chart. -/
def probeBoundCheck (p : Probe) : Bool :=
  p.1.length == 4 && p.2.length == 4 && (electronic p).all (fun a => a < 18)

theorem probeBoundCheck_spec {p : Probe} (h : probeBoundCheck p = true) : boundedProbe p := by
  simp only [probeBoundCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

def ScreenBounded (S : Screen) : Prop :=
  (∀ g ∈ S.tests, ∀ t ∈ g, boundedProbe t.2) ∧
  ∀ p ∈ S.points, boundedProbe p

def screenBoundCheck (S : Screen) : Bool :=
  S.tests.all (fun g => g.all (fun t => probeBoundCheck t.2)) && S.points.all probeBoundCheck

theorem screenBoundCheck_spec (S : Screen) (h : screenBoundCheck S = true) :
    ScreenBounded S := by
  rw [screenBoundCheck,Bool.and_eq_true] at h
  exact ⟨fun g hg t ht => probeBoundCheck_spec
    (List.all_eq_true.mp (List.all_eq_true.mp h.1 g hg) t ht),
    fun p hp => probeBoundCheck_spec (List.all_eq_true.mp h.2 p hp)⟩

theorem spinZero_bounded : ScreenBounded Electronic.spinZero :=
  screenBoundCheck_spec _ (by decide +kernel)

theorem spinOne_bounded : ScreenBounded spinOne :=
  screenBoundCheck_spec _ (by decide +kernel)

theorem spinTwo_bounded : ScreenBounded spinTwo :=
  screenBoundCheck_spec _ (by decide +kernel)

/-- The original contact signed sum is the actual same linear
functional on the literal polynomial synthesis. -/
theorem signal_observe_pairing (v : Promotion.State 7) (f : Probe → Row) (x : ℕ → ℂ)
    (g : Obs) (h : ∀ t ∈ g, point v t.2 = pairing (liftRows x) (f t.2)) :
    signal g v = pairing (liftRows x) (observe f g) := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    change (t.1:ℂ)*point v t.2 + signal g v =
      pairing (liftRows x) (scale t.1 (f t.2) ++ observe f g)
    rw [pairing_append,pairing_scale,h t List.mem_cons_self,
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem report_readings (S : Screen) (hreg : Regular S) (hb : ScreenBounded S)
    (v : Promotion.State 7) (f : Probe → Row) (x : ℕ → ℂ)
    (h : ∀ p, boundedProbe p → point v p = pairing (liftRows x) (f p)) :
    report S v = (evaluate S.n (matrix f S.tests) x,evaluate S.d (S.points.map f) x) := by
  apply Prod.ext
  · funext i
    let j : Nat := i.val
    have hi : j < S.tests.length := hreg.tests.symm ▸ i.isLt
    have hg := List.getElem_mem hi
    change signal (S.tests[j]?.getD []) v =
      pairing (liftRows x) ((S.tests.map (observe f))[j]?.getD [])
    rw [List.getElem?_eq_getElem hi,List.getElem?_map,List.getElem?_eq_getElem hi]
    change signal S.tests[j] v = pairing (liftRows x) (observe f S.tests[j])
    exact signal_observe_pairing v f x _ (fun t ht => h t.2 (hb.1 _ hg t ht))
  · funext i
    let j : Nat := i.val
    have hi : j < S.points.length := hreg.points.symm ▸ i.isLt
    have hp := List.getElem_mem hi
    change signal (one (S.points[j]?.getD ([],[]))) v =
      pairing (liftRows x) ((S.points.map f)[j]?.getD [])
    rw [List.getElem?_eq_getElem hi,List.getElem?_map,List.getElem?_eq_getElem hi]
    change signal (one S.points[j]) v = pairing (liftRows x) (f S.points[j])
    rw [signal_one]
    exact h _ (hb.2 _ hp)

theorem report_ordinary_synthesis (S : Screen) (hr : Regular S) (hb : ScreenBounded S)
    (x : ExteriorHilbert 2 0) :
    report S (exteriorSynthesis 2 0 x) = S.readings 0 (sparseExteriorVector 2 0 x) := by
  unfold Screen.readings shell
  rw [if_pos (by decide : (0:ℕ) == 0)]
  exact report_readings S hr hb _ ordinary _ (fun p hp => point_ordinary_synthesis p hp x)

theorem report_single_synthesis (S : Screen) (hr : Regular S) (hb : ScreenBounded S)
    (k : ℕ) (hk : 2≤k) (hK : 14+2*k≤22) (x : ExteriorHilbert k 1) :
    report S (exteriorSynthesis k 1 x) = S.readings k (sparseExteriorVector k 1 x) := by
  unfold Screen.readings shell
  have hn : ¬ (k == 0) := by simp [show k≠0 by omega]
  rw [if_neg hn]
  exact report_readings S hr hb _ (single k) _ (fun p hp => point_single_synthesis k hK p hp x)

theorem report_double_synthesis (S : Screen) (hr : Regular S) (hb : ScreenBounded S)
    (x : ExteriorHilbert 2 2) :
    report S (exteriorSynthesis 2 2 x) =
      (evaluate S.n (matrix double S.tests) (sparseExteriorVector 2 2 x),
        evaluate S.d (S.points.map double) (sparseExteriorVector 2 2 x)) :=
  report_readings S hr hb _ double _ (fun p hp => point_double_synthesis p hp x)

end FQHEResearch.ChargedB09
