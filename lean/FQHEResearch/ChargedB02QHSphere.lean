import FQHEResearch.ChargedB02QHIntegral
import FQHEResearch.ChargedB02QHGrid

namespace FQHEResearch

/-- Common spherical normalization for B.8. The input effective
flux is m=n+d−2, and the electron flux is p(2n−1)+m. -/
noncomputable def chargedB02QHScale (p n d : ℕ) : ℂ :=
  (((p*(2*n-1)+(n+d-2):ℕ):ℂ)+2)^(2*n)

def chargedB02QHSphereStatement (p n d : ℕ) {b c N : ℕ}
    (L : (chargedB02HighIndex b c→ℂ)→ₗ[ℂ]MvPolynomial (Fin N) ℂ)
    (D : MvPolynomial (Fin N) ℂ→ₗ[ℂ](chargedB02HighIndex b c→ℂ)) : Prop :=
  N=2*n ∧ b=n+1-d ∧ c=n+d+1 ∧
  Function.LeftInverse (chargedB02QHScale p n d • D) L ∧
  Module.finrank ℂ (LinearMap.range L)=Nat.choose (n+d+1) (2*d)

theorem chargedB02_QH_one_flux (p n : ℕ) (hp : 1≤p) (hn : 2≤n) :
    chargedB02QHSphereStatement p n 1 (chargedB02IntegralAll p (n-1))
      (chargedB02PowerAllDecoder p (chargedPowerKappa p (n+1) (2*n)) (n-1)) := by
  obtain ⟨hN,ha,hc⟩ := chargedB02PowerAll_counts n hn
  have hκ := chargedB02PowerKappa_ne p (n+1) (2*n) hp (by omega) (by omega)
  refine ⟨hN,by omega,by omega,?_⟩
  rw [←hc]
  apply chargedB02ScaledRecovery
  intro F
  have he := chargedB02IntegralAll_scaled p (n-1) F
  dsimp only at he
  have hq : chargedB02RemainingCount 0 (n-1)+1=2*n-1 := by omega
  have hz : chargedB02QHScale p n 1=
      (((p*(chargedB02RemainingCount 0 (n-1)+1)+(n-1):ℕ):ℂ)+2)^
        (chargedB02RemainingCount 0 (n-1)+1+1) := by
    unfold chargedB02QHScale
    rw [hN,hq,show n+1-2=n-1 by omega]
  rw [hz,he,ha,congrArg (chargedPowerKappa p (n+1)) hN]
  exact chargedB02PowerAllDecoder_apply p hp _ hκ _ F

theorem chargedB02_QH_more_flux (p n d : ℕ) (hp : 1≤p) (hn : 2≤n)
    (hd : 2≤d) (hdn : d≤n+1) :
    chargedB02QHSphereStatement p n d (chargedB02IntegralPlus p (2*d-3) (n+1-d))
      (chargedB02PowerPlusDecoder p (chargedPowerKappa p (n+d) (2*n)) (2*d-3) (n+1-d)) := by
  obtain ⟨hN,ha,hc⟩ := chargedB02PowerPlus_counts n d hd hdn
  have hκ := chargedB02PowerKappa_ne p (n+d) (2*n) hp (by omega) (by omega)
  refine ⟨hN,rfl,by omega,?_⟩
  rw [←hc]
  apply chargedB02ScaledRecovery
  intro F
  have he := chargedB02IntegralPlus_scaled p (2*d-3) (n+1-d) F
  dsimp only at he
  have hq : chargedB02RemainingCount (2*d-3) (n+1-d)=2*n-1 := by omega
  have hz : chargedB02QHScale p n d=
      (((p*chargedB02RemainingCount (2*d-3) (n+1-d)+(2*d-3+(n+1-d)):ℕ):ℂ)+2)^
        (chargedB02RemainingCount (2*d-3) (n+1-d)+1) := by
    unfold chargedB02QHScale
    rw [hN,hq,show 2*d-3+(n+1-d)=n+d-2 by omega]
  rw [hz,he,ha,congrArg (chargedPowerKappa p (n+d)) hN]
  exact chargedB02PowerPlusDecoder_apply p hp _ hκ _ _ F

/-- B.8 for every actual Jastrow power p≥1. This covers the full
d=n+1 endpoint, where b=0 and the filled low-shell determinant is
the only column. The amplitude inverse uses finitely many collision
coefficients, not a chosen inverse of an abstract projection. -/
theorem chargedB02_QH_sphere (p n d : ℕ) (hp : 1≤p) (hn : 2≤n)
    (hd : 1≤d) (hdn : d≤n+1) :
    let κ := chargedPowerKappa p (n+d) (2*n)
    (d=1 → chargedB02QHSphereStatement p n d (chargedB02IntegralAll p (n-1))
      (chargedB02PowerAllDecoder p κ (n-1))) ∧
    (2≤d → chargedB02QHSphereStatement p n d (chargedB02IntegralPlus p (2*d-3) (n+1-d))
      (chargedB02PowerPlusDecoder p κ (2*d-3) (n+1-d))) := by
  dsimp only
  constructor
  · intro he
    subst d
    exact chargedB02_QH_one_flux p n hp hn
  · exact fun hd'=>chargedB02_QH_more_flux p n d hp hn hd' hdn

end FQHEResearch
