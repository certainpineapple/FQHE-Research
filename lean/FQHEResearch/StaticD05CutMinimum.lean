import FQHEResearch.StaticD05Vacuum

/-! Joint, cut and edge minima. Each lift fixes the entire LLL
amplitude. M+1 is the degree and B+1 = 3(p+3)−2 in (D.28). -/

namespace FQHEResearch.StaticD05.Four
open StaticD03 StaticD03.Plane
noncomputable section

def buffer (p : ℕ) := 3*p+6

def total (p M : ℕ) (F : Wave 4) := ∑ e, cost p M e F
def part (p M : ℕ) (t : Fin 7) (F : Wave 4) :=
  ∑ e, if Inside t e then cost p M e F else 0

def whole (p M : ℕ) (x : P 4) := minimum (total p M) (Lifts (M+1) x)
def piece (p M : ℕ) (x : P 4) (t : Fin 7) := minimum (part p M t) (Lifts (M+1) x)
def single (p M : ℕ) (x : P 4) (e : Fin 6) := minimum (cost p M e) (Lifts (M+1) x)

/-- Inclusion-exclusion restricted to the common statistics sector
after forming the labelled sum. -/
def connected (p M : ℕ) (x : P 4) :=
  whole p M x - (∑ t : Fin 7, if t.val < 4 then piece p M x t else 0) +
    ∑ e, single p M x e

variable {p M : ℕ} {x : P 4} {F : Wave 4}

theorem total_pos (p M : ℕ) (F : Wave 4) : 0 ≤ total p M F :=
  Finset.sum_nonneg fun _ _ => cost_nonneg _ _ _ _

theorem part_pos (p M : ℕ) (t : Fin 7) (F : Wave 4) : 0 ≤ part p M t F := by
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact cost_nonneg _ _ _ _
  · exact le_rfl

theorem null_cost {e : Fin 6} (h : Null p e F) : cost p M e F = 0 := by
  simp [cost,output,h _ _]

theorem zero_piece (hp : p = 1 ∨ p = 2) (hx : Relative 4 (M+1) x) (hs : Physical p x)
    (t : Fin 7) (ht : 4 ≤ t.val) : piece p M x t = 0 := by
  obtain ⟨e,f,ha,hcover⟩ := matching t ht
  let F := raised e (p-1) (base p f x)
  have hF : F ∈ Lifts (M+1) x := boost_lifts (distinct e) _ (base_lift hx p f)
  have he : Null p e F :=
    raised_row hp (boost_dvd (lowest_dvd (small_factor hp hs (distinct e))) _ _ _)
  have hf : Null p f F := by
    unfold F raised base raised
    rw [boost_commute ha]
    exact raised_row hp (boost_dvd (lowest_dvd (small_factor hp hs (distinct f))) _ _ _)
  have hz : part p M t F = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · rcases hcover i hi with rfl|rfl
      · exact null_cost he
      · exact null_cost hf
    · rfl
  exact (minimum_eq hF (fun Y _ => hz.le.trans (part_pos p M t Y))).trans hz

theorem connected_eq (hp : p = 1 ∨ p = 2) (hx : Relative 4 (M+1) x) (hs : Physical p x) :
    connected p M x = whole p M x - ∑ t, piece p M x t := by
  have h (e) : single p M x e = 0 := by
    have hz := null_cost (M := M) (base_null hp hs e)
    exact (minimum_eq (base_lift hx p e) (fun Y _ =>
      hz.le.trans (cost_nonneg _ _ _ Y))).trans hz
  simp only [connected,h,Finset.sum_const_zero,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  split_ifs with ht
  · rfl
  · exact (zero_piece hp hx hs t (by omega)).symm

theorem regroup (a : Fin 7 → Fin 6 → ℝ) :
    (∑ t, ∑ e, if Inside t e then a t e else 0) =
      ∑ e, ∑ i : Incident e, a i.val e := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

end
end FQHEResearch.StaticD05.Four
