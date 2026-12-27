import FQHEResearch.ChargedB02PowerAll

namespace FQHEResearch

/-- The full-map lemma B.4 requires m+4≤N. For the lowest branch we
only need a=m+2≤2(N−1), which includes d=n+1 at every N=2n≥4. -/
theorem chargedB02PowerKappa_ne (p a N : ℕ) (hp : 1≤p)
    (hN : 2≤N) (ha : a≤2*(N-1)) : chargedPowerKappa p a N≠0 := by
  have hp' : (1:ℝ)≤(p:ℝ) := by exact_mod_cast hp
  have hN' : (1:ℝ)≤((N-1:ℕ):ℝ) := by exact_mod_cast (show 1≤N-1 by omega)
  have ha' : (a:ℝ)≤2*((N-1:ℕ):ℝ) := by exact_mod_cast ha
  have hpos : (0:ℝ)<(p:ℝ)*((N-1:ℕ):ℝ)-((p:ℝ)-1)/2*(a:ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr ha')]
  intro h
  apply hpos.ne'
  apply Complex.ofReal_injective
  unfold chargedPowerKappa chargedPowerC chargedPowerJastrowDegree at h
  rw [Nat.cast_mul] at h
  push_cast at h ⊢
  exact h

/-- Counts in the all-pair branch d=1. Here h=n−1 and the effective
flux is h. -/
theorem chargedB02PowerAll_counts (n : ℕ) (hn : 2≤n) :
    let h := n-1
    chargedB02RemainingCount 0 h+2=2*n ∧ h+2=n+1 ∧
      Nat.choose (h+3) (h+1)=Nat.choose (n+1+1) (2*1) := by
  dsimp only
  rw [chargedB02RemainingCount_eq]
  refine ⟨by omega,by omega,?_⟩
  rw [show n-1+3=n+1+1 by omega,show n-1+1=n+1+1-2 by omega]
  exact Nat.choose_symm (by omega : 2≤n+1+1)

/-- Counts in the branch with 2d−2 singleton electrons, including
h=0 when the entire first shell is filled and no pairs are present. -/
theorem chargedB02PowerPlus_counts (n d : ℕ) (hd : 2≤d) (hdn : d≤n+1) :
    let r := 2*d-3
    let h := n+1-d
    chargedB02RemainingCount r h+1=2*n ∧ r+h+2=n+d ∧
      Nat.choose (r+h+3) h=Nat.choose (n+d+1) (2*d) := by
  dsimp only
  rw [chargedB02RemainingCount_eq]
  refine ⟨by omega,by omega,?_⟩
  rw [show 2*d-3+(n+1-d)+3=n+d+1 by omega,show n+1-d=n+d+1-2*d by omega]
  exact Nat.choose_symm (by omega : 2*d≤n+d+1)

end FQHEResearch
