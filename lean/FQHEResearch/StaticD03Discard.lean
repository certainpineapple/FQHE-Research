import FQHEResearch.StaticD03MixedPair
import FQHEResearch.StaticD03LocalCut
import FQHEResearch.StaticD03CoreEntry

/-! On the polar sector a discarded matrix element is either zero
eventually or a finite sum of mixed-pair terms. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter Topology
noncomputable section

variable {d e : ℕ} {x y : Word 3} {z w : Word 2}

def takeTwo (N : ℕ) (x : Word 3) (z : Word 2) (i j : Five) : Chart.Pair :=
  (join N x z i,join N x z j)

theorem same_pole (hx : Weight d x) (hz : Weight e z)
    {i j : Five} (h : i ≠ j) (ht : tag i = tag j) :
    ∀ᶠ N : ℕ in atTop, cut N (d+3) (e+2) false (momentum (takeTwo N x z i j)) = 0 := by
  have hk {a : Chart.Pair} {q : Bool} (ha : momentum a ≤ cap (d+3) (e+2) q) :
      ∀ᶠ N : ℕ in atTop, cut N (d+3) (e+2) false (momentum (pairAt N q a)) = 0 := by
    filter_upwards [keep_eventual _ _ _ a ha] with N hn
    have hh := hn.1
    unfold cut at hh ⊢
    cases he : decide (retainedM N (d+3) (e+2) (momentum (pairAt N q a))) <;>
      simp [he] at hh ⊢
  rcases i with a|a <;> rcases j with b|b
  · have hne : a ≠ b := fun He => h (congrArg Sum.inl He)
    change ∀ᶠ N : ℕ in atTop, cut N (d+3) (e+2) false
      (momentum (pairAt N true (x a, x b))) = 0
    exact hk (a := (x a,x b)) (q := true) (momentum_bound hx hne)
  · simp [tag] at ht
  · simp [tag] at ht
  · have hne : a ≠ b := fun He => h (congrArg Sum.inr He)
    change ∀ᶠ N : ℕ in atTop, cut N (d+3) (e+2) false
      (momentum (pairAt N false (z a,z b))) = 0
    exact hk (a := (z a,z b)) (q := false) (momentum_bound hz hne)

theorem across (x : Word 3) (z : Word 2) {i j : Five} (ht : tag i ≠ tag j) :
    ∃ b u, ∀ N, takeTwo N x z i j = pairAcross N b u := by
  cases i with
  | inl a =>
    cases j with
    | inl => simp [tag] at ht
    | inr b => exact ⟨true,(x a,z b),fun _ => rfl⟩
  | inr b =>
    cases j with
    | inl a => exact ⟨false,(z b,x a),fun _ => rfl⟩
    | inr => simp [tag] at ht

theorem discard_pair (p : ℕ) (hx : Weight d x) (hz : Weight e z)
    (hy : Weight d y) (hw : Weight e w) {i j a b : Five} (hij : i ≠ j) (hab : a ≠ b) :
    Tendsto (fun N => partK p N (d+3) (e+2) false (takeTwo N x z i j)
      (takeTwo N y w a b)) atTop (𝓝 0) := by
  by_cases hi : tag i = tag j
  · apply tendsto_const_nhds.congr'
    filter_upwards [same_pole hx hz hij hi] with N hn
    simp [partK,selected,hn]
  by_cases ha : tag a = tag b
  · apply tendsto_const_nhds.congr'
    filter_upwards [same_pole hy hw hab ha] with N hn
    unfold partK selected physical
    split_ifs with he
    · rw [he,hn,zero_mul,mul_zero]
    · simp
  obtain ⟨q,u,hu⟩ := across x z hi
  obtain ⟨r,v,hv⟩ := across y w ha
  simp only [hu,hv]
  exact mixed_decay _ _ _ _ _ _ _

end
end FQHEResearch.StaticD03.Sphere