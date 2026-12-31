import FQHEResearch.StaticD05SignedWholeWaveAverage
import FQHEResearch.StaticD05ReverseClusterSliceCenter
import FQHEResearch.StaticD05PairSeriesReadout

/-! Pair-center and derivative covariance under a genuine relabelling
of particle coordinates. Uses the same actual orthonormal chart and
the same orientation of the ordered edge. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

theorem relabel_setPair (σ : Equiv.Perm (Fin s)) (i j : Fin s)
    (b : Pattern s) (c d : Bool) :
    setPair (σ i) (σ j) b c d ∘ σ=setPair i j (b∘σ) c d := by
  funext k
  simp only [setPair,Function.comp_apply,Function.update_apply,σ.injective.eq_iff]

theorem relabel_pair_diff (σ : Equiv.Perm (Fin s)) (i j : Fin s) (f : P s) :
    pairDiff (σ i) (σ j) (rename σ f)=rename σ (pairDiff i j f) := by
  simp only [pair_diff_apply,pderiv_rename σ.injective,map_sub]

theorem relabel_pair_derive (σ : Equiv.Perm (Fin s)) (p : ℕ) (i j : Fin s) (f : P s) :
    pairJetDerive p (σ i) (σ j) (rename σ f)=rename σ (pairJetDerive p i j f) := by
  unfold pairJetDerive
  split_ifs
  · rfl
  · exact relabel_pair_diff σ i j f

theorem relabel_center_read (σ : Equiv.Perm (Fin s)) {i j : Fin s} (hne : i≠j)
    (f : P s) :
    pairCenterRead (σ i) (σ j) (rename σ f)=rename σ (pairCenterRead i j f) := by
  have H : (centerHom (σ i) (σ j)).comp (rename σ).toRingHom=
      (rename σ).toRingHom.comp (centerHom i j) := by
    apply ringHom_ext
    · intro c; simp [RingHom.comp_apply]
    · intro k
      change centerHom (σ i) (σ j) (rename σ (X k))=rename σ (centerHom i j (X k))
      by_cases hi : k=i
      · subst k
        rw [rename_X,centerHom_Xi (fun h=>hne (σ.injective h)),centerHom_Xi hne,
          map_mul,rename_C,rename_X]
      · by_cases hj : k=j
        · subst k
          rw [rename_X,centerHom_Xj (fun h=>hne (σ.injective h)),centerHom_Xj hne,
            map_mul,rename_C,rename_X]
        · rw [rename_X,centerHom_X_other (fun h=>hi (σ.injective h))
            (fun h=>hj (σ.injective h)),centerHom_X_other hi hj,rename_X]
  exact DFunLike.congr_fun H f

end
end FQHEResearch.StaticD05
