import FQHEResearch.StaticD05Sector

/-! Enumerating D.14 at four particles. The first four cuts leave
one spectator, and the single-edge contributions carry a plus sign. -/

namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane Four
noncomputable section

variable (p M : ℕ) (x : P 4)

theorem four_full : eliminated p M x {0,1,2,3} = joined p M x := by
  apply minimum_congr
  intro F _
  simp (config := { decide := true }) [restricted,Finset.sum_insert,Fin.sum_univ_succ,
    pair,ends]
  ring

theorem leave_0 : eliminated p M x {1,2,3} = cluster p M 0 x := by
  apply minimum_congr
  intro F _
  simp (config := { decide := true }) [restricted,Finset.sum_insert,within,Fin.sum_univ_succ,
    Inside,side,pair,ends]
  ring

theorem leave_1 : eliminated p M x {0,2,3} = cluster p M 1 x := by
  apply minimum_congr
  intro F _
  simp (config := { decide := true }) [restricted,Finset.sum_insert,within,Fin.sum_univ_succ,
    Inside,side,pair,ends]
  ring

theorem leave_2 : eliminated p M x {0,1,3} = cluster p M 2 x := by
  apply minimum_congr
  intro F _
  simp (config := { decide := true }) [restricted,Finset.sum_insert,within,Fin.sum_univ_succ,
    Inside,side,pair,ends]
  ring

theorem leave_3 : eliminated p M x {0,1,2} = cluster p M 3 x := by
  apply minimum_congr
  intro F _
  simp (config := { decide := true }) [restricted,Finset.sum_insert,within,Fin.sum_univ_succ,
    Inside,side,pair,ends]
  ring

set_option maxHeartbeats 1200000 in
theorem four : connected p M x = connectedFour p M x := by
  have h : subsets 4 = {{0,1,2,3},{1,2,3},{0,2,3},{0,1,3},{0,1,2},
      {0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide +kernel
  rw [connected,h]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton,four_full,leave_0,leave_1,leave_2,leave_3,
    eliminated_pair p M x (i := 0) (j := 1) (by decide),
    eliminated_pair p M x (i := 0) (j := 2) (by decide),
    eliminated_pair p M x (i := 0) (j := 3) (by decide),
    eliminated_pair p M x (i := 1) (j := 2) (by decide),
    eliminated_pair p M x (i := 1) (j := 3) (by decide),
    eliminated_pair p M x (i := 2) (j := 3) (by decide)]
  simp (config := { decide := true }) [sign,Finset.card_insert_of_not_mem,connectedFour,
    Fin.sum_univ_succ,ends]
  ring

end
end FQHEResearch.StaticD05.Sector
