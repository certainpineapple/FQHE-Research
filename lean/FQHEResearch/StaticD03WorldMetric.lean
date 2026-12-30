import FQHEResearch.StaticD03Keep

/-! The global orbital metric, zero-extended outside the two shells.
In each local set its limit agrees with the factorial metric. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter Topology
noncomputable section

def worldG (N : ℕ) (o : Orb) :=
  if valid N o then normSq (localOrb N o) (1/N) else 0

theorem normSq_positive {N : ℕ} (hn : 0 < N) {o : Orb} (ho : valid N o) :
    0 < normSq o (1/N) := by
  let j : ℕ := if o.1 then 2 else 0
  have he : j = 2 * level o := by simp [level,j]
  have hb : o.2+1 ≤ 1*N+(1+j) := by unfold valid at ho; omega
  have hr : 0 < radial 1 (1+j) o.2 (1/N) := by
    rw [radial_flux hn hb]
    have := Nat.factorial_pos o.2
    have := Nat.factorial_pos (1*N+(1+j)-(o.2+1))
    have := Nat.factorial_pos (1*N+(1+j))
    positivity
  change 0 < (1+1/(N:ℝ))*(1+j*(1/(N:ℝ)))*radial 1 (1+j) o.2 (1/N)
  positivity

theorem world_nonneg {N : ℕ} (hn : 0 < N) (o : Orb) : 0 ≤ worldG N o := by
  unfold worldG
  split_ifs with ho
  · apply le_of_lt (normSq_positive hn _)
    unfold localOrb
    split_ifs
    · exact ho
    · exact valid_mirror _ _
  · exact le_rfl

theorem weight_pos {N : ℕ} (hn : 0 < N) (p : ℕ) : 0 < weight p (1/N) := by
  rw [weight_flux p N hn]
  have := StaticD01.sphereWeight_pos p N hn
  positivity

theorem part_pos {N : ℕ} (hn : 0 < N) (p A B : ℕ) (keep : Bool) :
    PSD (partK p N A B keep) :=
  (select_psd _ _ _ _ _ (weight_pos hn p).le).diagonal (maskPair N)

theorem entry_psd {N : ℕ} (hn : 0 < N) (p A B : ℕ) (keep : Bool) :
    PSD (fun x y : Five → Orb => entry p (worldG N) (partK p N A B keep) x y) :=
  occupation_pos p (labelled_pos _ (world_nonneg hn) _ (part_pos hn p A B keep))

end
end FQHEResearch.StaticD03.Sphere