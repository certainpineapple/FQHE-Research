import FQHEResearch.ChargedB09Signal
import FQHEResearch.ChargedB09Derivative

/-! Read the electronic observations on the sorted chart. -/

namespace FQHEResearch.ChargedB09.Electronic
open JainA02RelativeIdeal

structure Regular (S : Screen) : Prop where
  tests : S.tests.length = S.n
  points : S.points.length = S.d
  goodTests : S.tests.all (fun g => g.all (fun t => testPoint t.2)) = true
  goodPoints : S.points.all testPoint = true

theorem regular0 : Regular spinZero := by constructor <;> decide +kernel
theorem regular1 : Regular spinOne := by constructor <;> decide +kernel
theorem regular2 : Regular spinTwo := by constructor <;> decide +kernel

theorem read_point (v : P 7) {p : Probe} (hp : testPoint p = true) :
    coord v (word (electronic p)) = point v p := by
  simp only [testPoint,Bool.and_eq_true,beq_iff_eq,ordered_iff] at hp
  have he : (electronic p).length = 8 := by simp [electronic,hp.1.1,hp.1.2]
  have hc : code (powers p) = word (electronic p) := congrArg word (recover he)
  rw [← hc,read_code v hp.2]
  rfl

theorem raw_signal (v : P 7) {g : Obs} (hg : g.all (fun t => testPoint t.2) = true) :
    raw (coord v) g = signal g v := by
  change _ = (g.map fun t => (t.1:ℂ) * point v t.2).sum
  apply congrArg List.sum
  exact List.map_congr_left fun t ht => congrArg ((t.1:ℂ) * ·)
    (read_point v (List.all_eq_true.mp hg t ht))

variable {S : Screen}

theorem inspect_at (h : Regular S) (v : P 7) (i : Fin S.d) :
    inspect S v i = point v (S.points[i.val]'(h.points.symm ▸ i.isLt)) := by
  simp [inspect,List.getElem?_eq_getElem (show i.val < S.points.length by
    rw [h.points]; exact i.isLt),signal_one]

theorem raw_zero (h : Regular S) {v : P 7} (ht : test S v = 0)
    (g : Obs) (hg : g ∈ S.tests) : raw (coord v) g = 0 :=
  (raw_signal v (List.all_eq_true.mp h.goodTests g hg)).trans
    ((test_iff h.tests v).mp ht g hg)

theorem coord_silent (h : Regular S) {v : P 7} (hp : inspect S v = 0)
    (p : Probe) (hmem : p ∈ S.points) : coord v (word (electronic p)) = 0 := by
  rw [read_point v (List.all_eq_true.mp h.goodPoints p hmem)]
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hmem
  exact (inspect_at h v ⟨i,h.points ▸ hi⟩).symm.trans (congrFun hp _)

end FQHEResearch.ChargedB09.Electronic
