import FQHEResearch.ChargedB09Six
import FQHEResearch.ChargedB09Screen

/-! Common linear readout maps for the physical polynomials and
the integer exterior projection. -/

namespace FQHEResearch.ChargedB09.Electronic
open JainA02RelativeIdeal JainA02GlobalRaise JainA02OriginalSinglet

noncomputable section

def signal (g : Obs) : P 7 →ₗ[ℂ] ℂ where
  toFun v := (g.map fun t => (t.1:ℂ) * point v t.2).sum
  map_add' v w := by
    induction g with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      rw [add_add_add_comm]
      simp [point,mul_add]
  map_smul' c v := by
    simp only [point,MvPolynomial.coeff_smul,smul_eq_mul,RingHom.id_apply]
    induction g with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      ring

theorem signal_one (v : P 7) (p : Probe) : signal (one p) v = point v p := by
  simp [signal,one]

theorem low_kills {v : P 7} (hv : v ∈ full) {g : Obs} (h : lowRow g = true) :
    signal g v = 0 := by
  change (g.map fun t => (t.1:ℂ) * point v t.2).sum = 0
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
  have he := List.all_eq_true.mp h t ht
  simp only [Bool.and_eq_true] at he
  exact mul_eq_zero_of_right _ (low hv he.2)

def spinZero : Screen := ⟨0,8,4,contacts.map one,probes⟩

def test (S : Screen) : P 7 →ₗ[ℂ] (Fin S.n → ℂ) :=
  LinearMap.pi fun i => signal (S.tests[i.val]?.getD [])

def inspect (S : Screen) : P 7 →ₗ[ℂ] (Fin S.d → ℂ) :=
  LinearMap.pi fun i => signal (one (S.points[i.val]?.getD ([],[])))

def report (S : Screen) : P 7 →ₗ[ℂ] S.Target := (test S).prod (inspect S)

theorem test_iff {S : Screen} (h : S.tests.length = S.n) (v : P 7) :
    test S v = 0 ↔ ∀ g ∈ S.tests, signal g v = 0 := by
  have he (i : Fin S.n) : test S v i = signal (S.tests[i.val]'(h.symm ▸ i.isLt)) v := by
    simp [test,List.getElem?_eq_getElem (show i.val < S.tests.length by rw [h]; exact i.isLt)]
  constructor
  · intro hz g hg
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hg
    exact (he ⟨i,h ▸ hi⟩).symm.trans (congrFun hz _)
  · intro h'
    funext i
    rw [he]
    exact h' _ (List.getElem_mem _)

theorem test0 {v : P 7} (hv : v ∈ full) : test spinZero v = 0 :=
  (test_iff rfl _).mpr (fun g hg => low_kills hv (List.all_eq_true.mp low0 g hg))

theorem test1 {v : P 7} (hv : v ∈ full) : test spinOne v = 0 :=
  (test_iff rfl _).mpr (fun g hg => low_kills hv (List.all_eq_true.mp low1 g hg))

theorem test2 {v : P 7} (hv : v ∈ full) (hr : globalRaise v = 0)
    (he : globalEuler v = MvPolynomial.C (66:ℂ)*v) : test spinTwo v = 0 := by
  apply (test_iff rfl _).mpr
  intro g hg
  have h := List.all_eq_true.mp low2 g hg
  simp only [Bool.or_eq_true] at h
  rcases h with h|h
  · exact low_kills hv h
  rw [eq_of_beq h]
  have hz := six_zero hv hr he
  simpa [signal,sub_eq_add_neg,add_assoc] using hz

end
end FQHEResearch.ChargedB09.Electronic
