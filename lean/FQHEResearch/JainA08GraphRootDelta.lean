import FQHEResearch.JainA08GraphRootMin

/-! The Vandermonde factor shifts each labelled root orbital and keeps
its coefficient. This only uses the unsymmetrised prefix bounds. -/

open MvPolynomial
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA08Squeeze
open FQHEResearch.JainA08Singlets
open FQHEResearch.JainA08RootLabel
open FQHEResearch.JainA08Root
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta

variable {m N n : ℕ}

theorem prefix_prod {I : Type*} (s : Finset I) (a : I → Fin m →₀ ℕ)
    (f : I → MvPolynomial (Fin m) ℂ)
    (h : ∀ i ∈ s, PrefixLower (a i) (f i) ∧ coeff (a i) (f i) = 1) :
    PrefixLower (∑ i ∈ s, a i) (∏ i ∈ s, f i) ∧
      coeff (∑ i ∈ s, a i) (∏ i ∈ s, f i) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty, coeff_zero_one, and_true]
    intro d _ k _
    simp [prefixSum]
  | @insert i s hi ih =>
    obtain ⟨hl,hc⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨hl',hc'⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, hl.coeff_mul hl', hc,hc',one_mul]
    exact ⟨hl.mul hl',rfl⟩

theorem prefix_difference (i j : Fin m) (hij : i < j) :
    PrefixLower (Finsupp.single j 1) (X j - X i) ∧
      coeff (Finsupp.single j 1) (X j - X i : MvPolynomial (Fin m) ℂ) = 1 := by
  have hne : Finsupp.single j 1 ≠ Finsupp.single i (1:ℕ) := by
    intro he
    simpa [hij.ne, hij.ne.symm] using DFunLike.congr_fun he i
  constructor
  · intro d hd k _
    rw [coeff_sub, coeff_X',coeff_X'] at hd
    by_cases he : d = Finsupp.single j 1
    · exact (congrArg (fun a : Fin m →₀ ℕ => prefixSum a k) he).symm.le
    have he' : d = Finsupp.single i 1 := by
      by_contra hn
      simp [he,hn,Ne.symm he,Ne.symm hn] at hd
    subst d
    have hs (b : Fin m) : prefixSum (Finsupp.single b (1:ℕ)) k = if b.val < k then 1 else 0 := by
      unfold prefixSum
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hne; simp [Finsupp.single_apply,hne,hne.symm]
      · simp
    rw [hs,hs]
    split_ifs <;> omega
  · simp [hij.ne]

noncomputable def stair (m : ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm Fin.val

theorem delta_stair (N : ℕ) :
    PrefixLower (stair (N+1)) (Delta N) ∧ coeff (stair (N+1)) (Delta N) = 1 := by
  let d (i : Fin (N+1)) := ∑ j ∈ Finset.Ioi i, Finsupp.single j (1:ℕ)
  have hs : stair (N+1) = ∑ i, d i := by
    ext k
    simp [stair,d,Finsupp.finset_sum_apply,Finsupp.single_apply]
    have he : (Finset.univ.filter fun i => i < k) = Finset.Iio k := by ext; simp
    simp [he]
  rw [hs, Delta_det, Matrix.det_vandermonde]
  apply prefix_prod
  intro i _
  exact prefix_prod _ _ _ fun j hj => prefix_difference i j (Finset.mem_Ioi.mp hj)


theorem rootLabel_succ (hN : N+1 = 2*n) (p : ℕ) (hp : 1 ≤ p) :
    rootLabel hN (p+1) = stair (N+1) + rootLabel hN p := by
  ext i
  change root n (p+1) (Fin.cast hN i) = i.val + root n p (Fin.cast hN i)
  have hi := Nat.le_mul_of_pos_left i.val hp
  simp only [root, Fin.coe_cast, Nat.add_mul, Nat.one_mul, correction]
  split_ifs <;> omega

/-- Multiplication by a single Vandermonde preserves the labelled coefficient. -/
theorem coeff_delta_mul (hN : N+1 = 2*n) (p : ℕ) (hp : 1 ≤ p)
    {f : P N} (hf : PrefixLower (rootLabel hN p) f) :
    coeff (rootLabel hN (p+1)) (Delta N * f) = coeff (rootLabel hN p) f := by
  obtain ⟨hl,hc⟩ := delta_stair N
  rw [rootLabel_succ hN p hp, hl.coeff_mul hf, hc, one_mul]

theorem graph_root_reduce (hN : N+1 = 2*n) (hn : 2 ≤ n)
    (p : ℕ) (hp : 1 ≤ p) (i : Layers n) :
    coeff (rootLabel hN p) (graph hN p i) = coeff (rootLabel hN 1) (residual hN i) := by
  induction p, hp using Nat.le_induction with
  | base => simp [graph,state,residual]
  | succ p hp ih =>
    have hs := ((squeezed_iff _ _).mp (graph_squeezed hN hn p hp i)).1.2
    have he : graph hN (p+1) i = Delta N * graph hN p i := by
      unfold graph state
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp, Nat.add_sub_cancel]
    rw [he, coeff_delta_mul hN p hp (supported_lower hs), ih]

end FQHEResearch.JainA08Graph
