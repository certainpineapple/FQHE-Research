import FQHEResearch.StaticD03Keep
import FQHEResearch.StaticD03Momentum
import FQHEResearch.StaticD03LocalExchange

/-! For fixed local orbital labels the finite sphere integral is
eventually the regular chart matrix, at either pole. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter
open scoped Topology
noncomputable section

def place (N : ℕ) (q : Bool) (x : Orb) := if q then x else mirror N x

def pairAt (N : ℕ) (q : Bool) (x : Chart.Pair) := (place N q x.1, place N q x.2)

theorem place_eventual (q : Bool) (x : Orb) : ∀ᶠ N : ℕ in atTop,
    valid N (place N q x) ∧ left N (place N q x) = q ∧ localOrb N (place N q x) = x := by
  filter_upwards [left_eventual x] with N h
  obtain ⟨hv,hl,hr⟩ := h
  cases q
  · exact ⟨valid_mirror _ _,hr,by simp [place, localOrb, hr, mirror_twice hv]⟩
  · exact ⟨hv,hl,by simp [place, localOrb, hl]⟩

theorem mono_eventual (q : Bool) (x : Chart.Pair) : ∀ᶠ N : ℕ in atTop, ∀ a,
    mono N q (pairAt N q x) a = monomial x a ∧
    factor N q (pairAt N q x) a = scale x a (1/N) := by
  filter_upwards [place_eventual q x.1, place_eventual q x.2] with N h₁ h₂ a
  simp [mono, factor, scale, profileOf, coefficient, monomial, pairAt,
    h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2]

theorem jet_eventual (u v : Product) (k h : ℕ) :
    ∀ᶠ N : ℕ in atTop, orderedJet N k h u v = Chart.overlap u v k h (1/N) := by
  have hb (w : Product) : ∀ᶠ N : ℕ in atTop, ∀ i : Split k h,
      (profileJet k h w i).z + (profileJet k h w i).bar ≤ 2*N+4 := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop ((profileJet k h w i).z + (profileJet k h w i).bar)]
      with N hn
    omega
  filter_upwards [hb u,hb v,eventually_gt_atTop 0] with N hu hv hn
  have he (i j : Split k h) :
      measure N (profileJet k h u i) (profileJet k h v j) =
      moment (profileJet k h u i) (profileJet k h v j) (1/N) :=
    (moment_flux hn (hu i) (hv j)).symm
  simp only [orderedJet, he]
  simp only [Split, Fintype.sum_prod_type, pieceJet, profileJet,
    Chart.overlap, ← Fin.sum_univ_eq_sum_range]

theorem matrix_eventual (p : ℕ) (q : Bool) (x y : Chart.Pair) :
    ∀ᶠ N : ℕ in atTop,
      matrix p N q (pairAt N q x) (pairAt N q y) = contact p x y (1/N) := by
  have hj : ∀ᶠ N : ℕ in atTop, ∀ a b : Side, ∀ o : StaticD01.Order p,
      orderedJet N o.val.1.val o.val.2.val (monomial x a) (monomial y b) =
      Chart.overlap (monomial x a) (monomial y b) o.val.1.val o.val.2.val (1/N) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => jet_eventual _ _ _ _
  filter_upwards [mono_eventual q x, mono_eventual q y, hj] with N hx hy he
  unfold matrix contact
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [(hx a).1,(hx a).2,(hy b).1,(hy b).2,he]

end
end FQHEResearch.StaticD03.Sphere