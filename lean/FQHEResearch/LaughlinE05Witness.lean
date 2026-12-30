import FQHEResearch.LaughlinE05Independence

/-! A graph for the testing functional on weight n. A certificate is
a representation by the first r generators, with the value given by
the sum of their multipliers at the all-ones alphabet. -/

namespace FQHEResearch.LaughlinE05
open MvPolynomial Finset
noncomputable section

variable {K : Type} [Field K] {r L : ℕ} {n : ℤ} {p q : Coord K} {b c : K}

def ones (K : Type) [Field K] (r : ℕ) : Coord K →ₐ[K] K :=
  aeval (fun i => (-1 : K)^i * (r.choose i : K))

def Witness (r L : ℕ) (n : ℤ) (p : Coord K) (b : K) : Prop :=
  ∃ f : ℕ → Coord K, (∀ i, i < r → Pure (n-(L+i:ℕ)) (f i)) ∧
    (∑ i ∈ range r, f i * gen K r r (L+i)) = part n p ∧
    (∑ i ∈ range r, ones K r (f i)) = b

theorem Witness.zero (r L : ℕ) (n : ℤ) : Witness r L n (0 : Coord K) 0 :=
  ⟨fun _ => 0, fun _ _ => pure_zero _, by simp, by simp⟩

theorem Witness.add (hp : Witness r L n p b) (hq : Witness r L n q c) :
    Witness r L n (p+q) (b+c) := by
  obtain ⟨f,hf,he,hb⟩ := hp
  obtain ⟨g,hg,hg',hc⟩ := hq
  refine ⟨fun i => f i + g i, fun i hi => (hf i hi).add (hg i hi),?_,?_⟩
  · simp only [add_mul,sum_add_distrib,he,hg',map_add]
  · simp only [map_add,sum_add_distrib,hb,hc]

theorem Witness.smul (d : K) (hp : Witness r L n p b) :
    Witness r L n (d • p) (d*b) := by
  obtain ⟨f,hf,he,hb⟩ := hp
  refine ⟨fun i => d • f i,fun i hi =>
    (weightedHomogeneousSubmodule K wt _).smul_mem d (hf i hi),?_,?_⟩
  · simp only [smul_mul_assoc,← smul_sum,he,map_smul]
  · simp only [map_smul,smul_eq_mul,← mul_sum,hb]

theorem Witness.sum {ι : Type} (s : Finset ι) {f : ι → Coord K} {g : ι → K}
    (h : ∀ i ∈ s, Witness r L n (f i) (g i)) :
    Witness r L n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Witness.zero (K := K) r L n)
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem Witness.unique [CharZero K] (hr : 0 < r) (hn : n ≤ 2*(L:ℤ))
    (hp : Witness r L n p b) (hq : Witness r L n p c) : b = c := by
  obtain ⟨f,hf,he,rfl⟩ := hp
  obtain ⟨g,hg,hg',rfl⟩ := hq
  have h := free_at K hr hr L n hn (fun i => f i-g i)
    (fun i hi => pure_sub (hf i hi) (hg i hi))
    (by simp only [sub_mul,sum_sub_distrib,he,hg',sub_self])
  apply sum_congr rfl
  intro i hi
  rw [sub_eq_zero.mp (h _ (mem_range.mp hi))]

theorem witness_single (p : Coord K) (n : ℤ) {i : ℕ} (hi : i < r) :
    Witness r L n (p * gen K r r (L+i)) (ones K r (part (n-(L+i:ℕ)) p)) := by
  refine ⟨fun j => if j = i then part (n-(L+i:ℕ)) p else 0, ?_,?_,?_⟩
  · intro j _
    dsimp only
    split
    · subst j; exact part_pure _ _
    · exact pure_zero _
  · rw [part_mul (pure_gen K r r (L+i))]
    simp [hi]
  · rw [← map_sum]
    simp [hi]

end
end FQHEResearch.LaughlinE05
