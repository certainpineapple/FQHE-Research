import FQHEResearch.StaticD02Rank

/-! The four sphere flux rows of D.6. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

theorem rank_at {M : ℕ} (hp : 1 ≤ p) (hm : m+4 ≤ n) (hM : M = p*(n-1)+m) :
    Module.finrank ℂ (ker (S p n M)) = Nat.choose (2*m+4) n := by
  subst M
  cases n with
  | zero => omega
  | succ q => exact projected_rank p m q hp hm

theorem closed_shell (p n : ℕ) (hp : 1 ≤ p) (hn : 2 ≤ n) :
    Module.finrank ℂ (ker (S p (2*n) (p*(2*n-1)+n-2))) = 1 := by
  rw [rank_at (m := n-2) hp (by omega) (by omega), show 2*(n-2)+4 = 2*n by omega,
    Nat.choose_self]

theorem single_hole (p n : ℕ) (hp : 1 ≤ p) (hn : 2 ≤ n) :
    Module.finrank ℂ (ker (S p (2*n+1) ((2*p+1)*n-1))) = (n+2)+n := by
  have he : (2*p+1)*n-1 = p*(2*n+1-1)+(n-1) := by
    rw [Nat.add_sub_cancel, add_mul, one_mul, mul_assoc, mul_left_comm 2 p n]
    omega
  rw [rank_at (m := n-1) hp (by omega) he, show 2*(n-1)+4 = 2*n+2 by omega,
    ← Nat.choose_symm (show 2*n+1 ≤ 2*n+2 by omega), show 2*n+2-(2*n+1)=1 by omega,
    Nat.choose_one_right]
  omega

theorem single_particle (p n : ℕ) (hp : 1 ≤ p) (hn : 2 ≤ n) :
    ker (S p (2*n+1) ((2*p+1)*n-2)) = ⊥ := by
  have he : (2*p+1)*n-2 = p*(2*n+1-1)+(n-2) := by
    rw [Nat.add_sub_cancel, add_mul, one_mul, mul_assoc, mul_left_comm 2 p n]
    omega
  apply Submodule.finrank_eq_zero.mp
  rw [rank_at (m := n-2) hp (by omega) he]
  exact Nat.choose_eq_zero_of_lt (by omega)

theorem added_flux (p n d : ℕ) (hp : 1 ≤ p) (hd : d+2 ≤ n) :
    Module.finrank ℂ (ker (S p (2*n) (p*(2*n-1)+n-2+d))) = Nat.choose (2*n+2*d) (2*d) := by
  rw [rank_at (m := n-2+d) hp (by omega) (by omega),
    show 2*(n-2+d)+4 = 2*n+2*d by omega,
    ← Nat.choose_symm (show 2*n ≤ 2*n+2*d by omega), show 2*n+2*d-2*n = 2*d by omega]

end
end FQHEResearch.StaticD02
