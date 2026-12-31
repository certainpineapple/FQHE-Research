import FQHEResearch.ChargedB09Tests
import FQHEResearch.ChargedB09Physical

/-! The two-, three-, four- and five-body parent conditions imply
all the low-degree contact rows used at spins zero, one and two. -/

namespace FQHEResearch.ChargedB09.Electronic
open JainA02RelativeIdeal JainA02PhysicalH0 JainA02HighestWeightDegree
open JainA05LocalKernel

def powers (p : Probe) (i : Fin 8) := (electronic p)[i.val]?.getD 0

def ordered (p : Probe) := decide (∀ i : Fin 7, powers p i.castSucc < powers p i.succ)

theorem ordered_iff (p : Probe) : ordered p = true ↔ StrictMono (powers p) := by
  rw [ordered,decide_eq_true_eq,Fin.strictMono_iff_lt_succ]

theorem recover {p : Probe} (h : (electronic p).length = 8) :
    List.ofFn (powers p) = electronic p := by
  apply List.ext_getElem
  · rw [List.length_ofFn,h]
  intro i hi hj
  rw [List.getElem_ofFn]
  change (electronic p)[i]?.getD 0 = _
  rw [List.getElem?_eq_getElem hj]
  rfl

def cluster (a : Fin 8 → ℕ) :=
  a 0 + a 1 + a 2 < 5 || a 0 + a 1 + a 2 + a 3 < 12 ||
    a 0 + a 1 + a 2 + a 3 + a 4 < 21

theorem low {v : P 7} (hv : v ∈ full) {a : Fin 8 → ℕ} (ha : cluster a = true) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm a) v = 0 := by
  have hk : v ∈ K 7 2 := (ManyHoles.zeroMode_iff.mp hv).1
  by_contra hn
  have bound (S : Finset (Fin 8)) (h : 2 ≤ S.card ∧ S.card ≤ 5) (ho : 0 ∈ S) :
      cutoff 2 S.card ≤ ∑ i ∈ S, a i :=
    ChargedB06.origin_of_relative S 0 ho
      (hk.2 S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩) _ ho) _ hn
  simp only [cluster,Bool.or_eq_true,decide_eq_true_eq] at ha
  rcases ha with (h|h)|h
  · have hb := bound {0,1,2} (by decide) (by decide)
    simp [cutoff] at hb
    omega
  · have hb := bound {0,1,2,3} (by decide) (by decide)
    simp [cutoff] at hb
    omega
  · have hb := bound {0,1,2,3,4} (by decide) (by decide)
    simp [cutoff] at hb
    omega

def testPoint (p : Probe) :=
  p.1.length == 4 && p.2.length == 4 && ordered p

def lowRow (g : Obs) :=
  g.all (fun t => testPoint t.2 && cluster (powers t.2))

theorem low0 : (contacts.map one).all lowRow = true := by decide +kernel
theorem low1 : L1.T.all lowRow = true := by decide +kernel
theorem low2 : L2.T.all (fun g => lowRow g ||
    g == [(49,L2.e26),(283,L2.e27),(-20,L2.e28)]) = true := by decide +kernel

theorem test_points :
    probes.all testPoint && L1.P.all testPoint && L2.P.all testPoint &&
      [L2.e26,L2.e27,L2.e28].all testPoint := by decide +kernel

end FQHEResearch.ChargedB09.Electronic
