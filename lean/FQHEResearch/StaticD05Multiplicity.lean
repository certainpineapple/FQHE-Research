import FQHEResearch.StaticD05IntegralRows

/-! Removing the multiplicity of the two cyclotron bits that do
not belong to the spectators. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane
noncomputable section

def toggle (i : Fin 4) (s : Pattern 4) := Function.update s i (!s i)

theorem toggle_twice (i : Fin 4) : Function.Involutive (toggle i) := by
  intro s
  simp [toggle]

theorem toggle_sum (i : Fin 4) (f : Pattern 4 → ℝ) (h : ∀ s, f (toggle i s) = f s) :
    ∑ s, f s = 2 * ∑ s, if s i = false then f s else 0 := by
  let g : Pattern 4 → ℝ := fun s => if s i = false then f s else 0
  have he (s : Pattern 4) : f s = g s + g (toggle i s) := by
    unfold g
    rw [h]
    cases hs : s i <;> simp [toggle,hs]
  have hs : ∑ s, g (toggle i s) = ∑ s, g s := Equiv.sum_comp (toggle_twice i).toPerm g
  exact (Finset.sum_congr rfl (fun s _ => he s)).trans (by rw [Finset.sum_add_distrib,hs,two_mul])

theorem rows_toggle (p M : ℕ) (e : Fin 6) (F : Wave 4) (k : Fin 4)
    (hk : k = (ends e).1 ∨ k = (ends e).2) (s : Pattern 4) :
    sumRows p M e (toggle k s) F = sumRows p M e s F := by
  have he (a b) : setPair (ends e).1 (ends e).2 (toggle k s) a b =
      setPair (ends e).1 (ends e).2 s a b := by
    funext r
    rcases hk with rfl | rfl <;>
      simp only [toggle,setPair,Function.update_apply] <;> split_ifs <;> rfl
  have hi : index p e (toggle k s) = index p e s := by simp only [index,level,he]
  have hr : row p e (toggle k s) = row p e s := by simp only [row,ground,mix,get,he]
  unfold sumRows rowMass output
  dsimp only
  rw [hi,hr]

theorem rows_count (p M : ℕ) (e : Fin 6) (F : Wave 4) :
    ∑ s, sumRows p M e s F =
      4 * ∑ s, if s (ends e).1 = false ∧ s (ends e).2 = false then sumRows p M e s F else 0 := by
  let f := fun s => sumRows p M e s F
  let g : Pattern 4 → ℝ := fun s => if s (ends e).1 = false then f s else 0
  have hg (s) : g (toggle (ends e).2 s) = g s := by
    simp only [g,f,rows_toggle _ _ _ _ _ (Or.inr rfl)]
    simp [toggle,distinct e]
  rw [toggle_sum (ends e).1 f (rows_toggle p M e F _ (Or.inl rfl))]
  change 2 * ∑ s, g s = _
  rw [toggle_sum _ g hg,← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  unfold g f
  split_ifs <;> simp_all

end
end FQHEResearch.StaticD05.Four
