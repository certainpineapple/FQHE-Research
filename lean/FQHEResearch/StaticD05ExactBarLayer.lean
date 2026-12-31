import FQHEResearch.StaticD05TopLayerActualPairTests
import FQHEResearch.StaticD05SignedWholeWaveAverage
import FQHEResearch.StaticD05ActualRowGrade

/-! Highest occupied Boolean layer of a common physical lift. Exact
pattern reset/swap and inherited exchange/degree, for descending
the actual trimer contact kernel. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section

variable {s : ℕ}

theorem setPair_reset_reset (i j : Fin s) (b : Pattern s) (c d : Bool) :
    setPair i j (setPair i j b false false) c d=setPair i j b c d := by
  funext k
  simp only [setPair,Function.update_apply]
  split_ifs <;> rfl

theorem setPair_restore (i j : Fin s) (b : Pattern s) :
    setPair i j b (b i) (b j)=b := by
  funext k
  simp only [setPair,Function.update_apply]
  split_ifs <;> simp_all

theorem reset_pair_false_left {i j : Fin s} (hne : i≠j) (b : Pattern s) :
    setPair i j b false false i=false := by simp [setPair,hne]

theorem reset_pair_false_right (i j : Fin s) (b : Pattern s) :
    setPair i j b false false j=false := by simp [setPair]

theorem setPair_comp_swap {i j : Fin s} (hne : i≠j) (b : Pattern s) (c d : Bool) :
    setPair i j b c d ∘ Equiv.swap i j=setPair i j b d c := by
  funext k
  by_cases hi : k=i
  · subst k
    change setPair i j b c d ((Equiv.swap i j) i)=setPair i j b d c i
    rw [show (Equiv.swap i j) i=j from Equiv.swap_apply_left i j]
    simp [setPair,hne]
  · by_cases hj : k=j
    · subst k
      change setPair i j b c d ((Equiv.swap i j) j)=setPair i j b d c j
      rw [show (Equiv.swap i j) j=i from Equiv.swap_apply_right i j]
      simp [setPair,hne]
    · simp [setPair,Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj]

def exactBarLayer (m : ℕ) (F : Wave s) : Wave s :=
  fun b=>if bars b=m then F b else 0

theorem exact_bar_layer_degree (d m : ℕ) {F : Wave s} (hF : Degree d F) :
    Degree d (exactBarLayer m F) := by
  intro b
  unfold exactBarLayer
  split_ifs
  · exact hF b
  · exact isHomogeneous_zero _ _ _

theorem exact_bar_layer_statistics {n l : ℕ} (m : ℕ) {F : Wave (n+1)}
    (hF : Statistics l F) : Statistics l (exactBarLayer m F) := by
  intro i j hne b
  unfold exactBarLayer
  rw [bars_relabel_wave (Equiv.swap i j) b]
  split_ifs
  · exact hF i j hne b
  · rw [map_zero,mul_zero]

theorem physical_mixed_sum_parity {n l : ℕ} {F : Wave (n+1)}
    (hF : Statistics l F) {i j : Fin (n+1)} (hne : i≠j) (b : Pattern (n+1)) :
    rename (Equiv.swap i j) (F b+F (b∘Equiv.swap i j)) =
      (-1:P (n+1))^l*(F b+F (b∘Equiv.swap i j)) := by
  have he : (b∘Equiv.swap i j)∘Equiv.swap i j=b := by funext k; simp
  rw [map_add,hF i j hne b,hF i j hne (b∘Equiv.swap i j),he,mul_add]
  exact add_comm _ _

end
end FQHEResearch.StaticD05
