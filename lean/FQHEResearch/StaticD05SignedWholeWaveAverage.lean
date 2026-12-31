import FQHEResearch.StaticD05ClusterTensorLift
import FQHEResearch.StaticD05CommonLiftAssembly
import FQHEResearch.JainA08Orbit

/-! Signed relabelling of the entire guiding/cyclotron wave and its
exact finite exchange projection. This does not assume that the
excited patterns already have the correct physical statistics. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial JainA08Orbit
noncomputable section

variable {s : ℕ}

def relabelWave (σ : Equiv.Perm (Fin s)) (F : Wave s) : Wave s :=
  fun b=>rename σ (F (b ∘ σ))

theorem relabel_wave_mul (τ σ : Equiv.Perm (Fin s)) (F : Wave s) :
    relabelWave τ (relabelWave σ F)=relabelWave (τ*σ) F := by
  funext b
  simp only [relabelWave,rename_rename,Equiv.Perm.coe_mul,Function.comp_assoc]

theorem relabel_wave_smul (σ : Equiv.Perm (Fin s)) (c : ℂ) (F : Wave s) :
    relabelWave σ (c • F)=c • relabelWave σ F := by
  funext b
  simp only [relabelWave,Pi.smul_apply,map_smul]

theorem relabel_wave_sum {T : Type*} (σ : Equiv.Perm (Fin s)) (S : Finset T)
    (F : T→Wave s) : relabelWave σ (∑ t ∈ S,F t)=∑ t ∈ S,relabelWave σ (F t) := by
  funext b
  simp only [relabelWave,Finset.sum_apply,map_sum]

theorem bars_relabel_wave (σ : Equiv.Perm (Fin s)) (b : Pattern s) :
    bars (b ∘ σ)=bars b := by
  exact Equiv.sum_comp σ (fun i=>if b i then (1:ℕ) else 0)

theorem relabel_wave_lifts (σ : Equiv.Perm (Fin s)) {d : ℕ} {x : P s}
    {F : Wave s} (hF : F∈Lifts d x) : relabelWave σ F∈Lifts d (rename σ x) := by
  refine ⟨?_,fun b => ?_⟩
  · change rename σ (F (fun _=>false))=rename σ x
    rw [hF.1]
  · change Relative s (d+bars b) (rename σ (F (b∘σ)))
    simpa only [bars_relabel_wave σ b] using relative_rename (hF.2 (b∘σ)) σ

def signedWaveAverage (p : ℕ) (F : Wave s) : Wave s :=
  ((Fintype.card (Equiv.Perm (Fin s)):ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin s),character p σ • relabelWave σ F

theorem signed_wave_average_character (p : ℕ) (F : Wave s) (τ : Equiv.Perm (Fin s)) :
    relabelWave τ (signedWaveAverage p F)=character p τ • signedWaveAverage p F := by
  unfold signedWaveAverage
  rw [relabel_wave_smul,relabel_wave_sum]
  simp only [relabel_wave_smul,relabel_wave_mul]
  rw [smul_comm (character p τ)]
  apply congrArg (fun G : Wave s=>((Fintype.card (Equiv.Perm (Fin s)):ℂ)⁻¹) • G)
  rw [Finset.smul_sum]
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [show Equiv.mulLeft τ σ=τ*σ from rfl,character_mul,smul_smul,← mul_assoc,
    character_square,one_mul]

theorem signed_wave_average_statistics {n : ℕ} (p : ℕ) (F : Wave (n+1)) :
    Statistics (p-1) (signedWaveAverage p F) := by
  intro i j hij b
  have h := congrFun (signed_wave_average_character p F (Equiv.swap i j))
    (b ∘ Equiv.swap i j)
  have he : (b ∘ Equiv.swap i j) ∘ Equiv.swap i j=b := by
    funext k
    simp
  simp only [relabelWave,he,Pi.smul_apply] at h
  rw [character,Equiv.Perm.sign_swap hij] at h
  simpa [← C_mul'] using h

theorem signed_wave_average_lifts (p : ℕ) {d : ℕ} {x : P s} {F : Wave s}
    (hF : F∈Lifts d x)
    (hx : ∀ σ : Equiv.Perm (Fin s),rename σ x=character p σ • x) :
    signedWaveAverage p F∈Lifts d x := by
  have hw (c : ℂ) (G : Wave s) : factorWave (C c) G=c • G := by
    funext b
    simp only [factorWave,Pi.smul_apply,C_mul']
  have hs : ∀ σ : Equiv.Perm (Fin s),character p σ • relabelWave σ F∈Lifts d x := by
    intro σ
    have h := scalar_lifts (character p σ) (relabel_wave_lifts σ hF)
    rw [hx σ,C_mul',smul_smul,character_square,one_smul] at h
    rw [hw] at h
    exact h
  have hsum := sum_lifts_same_degree Finset.univ (fun _ : Equiv.Perm (Fin s)=>x)
    (fun σ=>character p σ • relabelWave σ F) (fun σ _=>hs σ)
  have he : (Fintype.card (Equiv.Perm (Fin s)):ℂ)≠0 := Nat.cast_ne_zero.mpr
    Fintype.card_ne_zero
  have h := scalar_lifts ((Fintype.card (Equiv.Perm (Fin s)):ℂ)⁻¹) hsum
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,C_mul',
    smul_smul,inv_mul_cancel₀ he,one_smul] at h
  rw [hw] at h
  exact h

end
end FQHEResearch.StaticD05
