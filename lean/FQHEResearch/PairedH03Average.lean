import FQHEResearch.PairedH03Seed

/-! Equivalence labels remove dependence on a distinguished set of electrons. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal PairedH01

abbrev Coloring (N a c : ℕ) := Fin (N+1) ≃ PairVar a c
variable {N a c : ℕ}

def average (N : ℕ) (q : Poly (PairVar a c)) : P N :=
  ∑ e : Coloring N a c, seed e q

theorem core_permute (e : Coloring N a c) (σ : Equiv.Perm (Fin (N+1))) :
    rename σ (core e) = core (σ.symm.trans e) := by
  have h : (LeftGroup e).map σ.toEmbedding = LeftGroup (σ.symm.trans e) := by
    ext i
    simp [LeftGroup,σ.apply_eq_iff_eq_symm_apply]
  have h' : (LeftGroup e)ᶜ.map σ.toEmbedding = (LeftGroup (σ.symm.trans e))ᶜ := by
    rw [← h]
    ext i
    obtain ⟨i,rfl⟩ := σ.surjective i
    simp
  rw [core, map_mul,map_pow,squareDelta_rename,squareDelta_rename,h,h',core]

theorem seed_permute (e : Coloring N a c) (σ : Equiv.Perm (Fin (N+1)))
    (q : Poly (PairVar a c)) : rename σ (seed e q) = seed (σ.symm.trans e) q := by
  rw [seed,map_mul,core_permute,rename_rename,seed]
  rfl

theorem average_sym (q : Poly (PairVar a c)) (σ : Equiv.Perm (Fin (N+1))) :
    rename σ (average N q) = average N q := by
  rw [average,map_sum]
  refine sum_bij' (fun e _ => σ.symm.trans e) (fun e _ => σ.trans e)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ (fun e _ => seed_permute e σ q)
  · intro e _
    ext i
    simp
  · intro e _
    ext i
    simp

theorem average_degree {d : ℕ} {q : Poly (PairVar a c)} (hq : IsHomogeneous q d) :
    IsHomogeneous (average N q) (6*a.choose 2 + 2*c.choose 2 + d) :=
  homog_sum _ _ fun e _ => seed_degree e hq

theorem seed_gauge (e : Coloring N a c) (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c))
    {q : Poly (PairVar a c)} (hq : separate q) :
    seed (e.trans (Equiv.sumCongr σ τ).symm) q = seed e q := by
  have he : LeftGroup (e.trans (Equiv.sumCongr σ τ).symm) = LeftGroup e := by
    ext i
    simp only [LeftGroup,mem_image,mem_univ,true_and,Equiv.symm_trans_apply,
      Equiv.symm_symm,Equiv.sumCongr_apply,Sum.map_inl]
    constructor
    · rintro ⟨x,hx⟩; exact ⟨σ x,hx⟩
    · rintro ⟨x,hx⟩; exact ⟨σ.symm x,by simpa using hx⟩
  have hs : rename (Equiv.sumCongr σ τ) q = q := by
    have h : (⇑(Equiv.sumCongr σ τ)) =
        (Sum.map σ (id : Fin c → Fin c)) ∘ (Sum.map (id : Fin a → Fin a) τ) := by
      funext i; cases i <;> rfl
    rw [h,← rename_rename,hq.2,hq.1]
  have hr : ⇑(e.trans (Equiv.sumCongr σ τ).symm).symm =
      e.symm ∘ (Equiv.sumCongr σ τ) := rfl
  rw [seed,seed,core,core,he,hr,← rename_rename,hs]

end FQHEResearch.PairedH03
