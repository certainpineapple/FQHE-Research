import FQHEResearch.StaticD05ActualInternalGrade

/-! Fixed-lift row degrees, uniform in the partition label. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

theorem bars_setPair_from_false {i j : Fin s} (hne : i ≠ j)
    (b : Pattern s) (hi : b i=false) (hj : b j=false) (a c : Bool) :
    bars (setPair i j b a c) = bars b + (if a then 1 else 0) + (if c then 1 else 0) := by
  have hreset : setPair i j (setPair i j b a c) false false = setPair i j b false false := by
    funext k
    simp only [setPair,Function.update_apply]
    split_ifs <;> rfl
  have hbase : setPair i j b false false = b := by
    funext k
    simp only [setPair,Function.update_apply]
    split_ifs <;> subst_vars <;> simp [hi,hj]
  have h := reset_bars hne (setPair i j b a c)
  rw [hreset,hbase,show setPair i j b a c i = a by simp [setPair,hne],
    show setPair i j b a c j = c by simp [setPair]] at h
  exact h.symm

def actualPairRowDegree {s : ℕ} (p d : ℕ) (b : Pattern s) (r : Fin 4) : ℕ :=
  ![d+bars b-(p-1),d+bars b+1-(p-1),d+bars b+2-(p-1),d+bars b+1] r

theorem actual_pair_row_grade {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) {M : ℕ} {x : P s} {G : Wave s} (hG : G∈Lifts M x)
    (b : Pattern s) (hi : b i=false) (hj : b j=false) (r : Fin 4) :
    (actualPairRow p i j G b r).IsHomogeneous (actualPairRowDegree p M b r) := by
  let d := M+bars b
  have h00 : (G (setPair i j b false false)).IsHomogeneous d := by
    simpa [d,bars_setPair_from_false hne b hi hj] using (hG.2 (setPair i j b false false)).grade
  have h01 : (G (setPair i j b false true)).IsHomogeneous (d+1) := by
    simpa [d,bars_setPair_from_false hne b hi hj,Nat.add_assoc] using (hG.2 (setPair i j b false true)).grade
  have h10 : (G (setPair i j b true false)).IsHomogeneous (d+1) := by
    simpa [d,bars_setPair_from_false hne b hi hj,Nat.add_assoc] using (hG.2 (setPair i j b true false)).grade
  have h11 : (pairDouble i j G b).IsHomogeneous (d+2) := by
    simpa [pairDouble,d,bars_setPair_from_false hne b hi hj,Nat.add_assoc] using
      (hG.2 (setPair i j b true true)).grade
  have hm : (pairMix i j G b).IsHomogeneous (d+1) := h01.sub h10
  have hplus : (pairPlus i j G b).IsHomogeneous (d+1) := h01.add h10
  have hdm : (pairDiff i j (pairMix i j G b)).IsHomogeneous d := by
    simpa using pair_diff_grade i j hm
  have hdd : (pairDiff i j (pairDouble i j G b)).IsHomogeneous (d+1) := by
    simpa [show d+2-1=d+1 by omega] using pair_diff_grade i j h11
  have hddd : (pairDiff i j (pairDiff i j (pairDouble i j G b))).IsHomogeneous d := by
    simpa using pair_diff_grade i j hdd
  have hg : (pairGround i j G b).IsHomogeneous d := by
    have h₁ := (isHomogeneous_C (Fin s) (1/2:ℂ)).mul hdm
    have h₂ := (isHomogeneous_C (Fin s) (1/4:ℂ)).mul hddd
    exact (h00.sub (by simpa only [zero_add] using h₁)).sub (by simpa only [zero_add] using h₂)
  have ha : (pairAnti i j G b).IsHomogeneous (d+1) := hm.add hdd
  fin_cases r
  · exact pair_center_read_grade i j (pair_derive_grade hp i j hg)
  · exact pair_center_read_grade i j (pair_derive_grade hp i j hplus)
  · exact pair_center_read_grade i j (pair_derive_grade hp i j h11)
  · exact pair_center_read_grade i j ha

theorem actual_pair_row_degree_le (p M : ℕ) (b : Pattern s) (r : Fin 4) :
    actualPairRowDegree p M b r ≤ M+s+2 := by
  have hb : bars b ≤ s := by
    unfold bars
    calc
      _ ≤ ∑ _ : Fin s, (1:ℕ) := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
      _ = s := by simp
  fin_cases r <;> simp [actualPairRowDegree] <;> omega

end
end FQHEResearch.StaticD05
