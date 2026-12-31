import FQHEResearch.ChargedF04Positive
import FQHEResearch.ChargedF04Gap

/-! Paper IV, P.3. The sum may repeat subsets and need not be
permutation or rotation invariant. A possible scalar term is included.
Only proper subsets matter for lower bounds smaller than N. -/

namespace FQHEResearch.ParticleSupport
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA02FluxBasis
open JainA08Occupation ManyHoles

variable {n M s h p b : ℕ} {ι : Type*} [Fintype ι]

structure Interaction (n : ℕ) (ι : Type*) where
  term : ι → LocalTerm n
  scalar : ℝ
  nonneg : 0 ≤ scalar
  normSq : P n → ℝ
  definite : ∀ f, 0 < normSq f ↔ f ≠ 0
  at_zero : normSq 0 = 0

def Interaction.atMost (H : Interaction n ι) (b : ℕ) : Prop :=
  ∀ i, (H.term i).inside + 1 ≤ b

noncomputable def Interaction.energy (H : Interaction n ι) (f : P n) : ℝ :=
  H.scalar * H.normSq f + ∑ i, (H.term i).energy f

def Interaction.selects (H : Interaction n ι) (p M : ℕ) (S : Submodule ℂ (P n)) : Prop :=
  ∀ f ∈ FluxSpace n M, Statistics p f → (H.energy f = 0 ↔ f ∈ S)

theorem Interaction.zero_iff (H : Interaction n ι) (f : P n) :
    H.energy f = 0 ↔ (H.scalar = 0 ∨ f = 0) ∧ ∀ i, (H.term i).energy f = 0 := by
  have hn : 0 ≤ H.normSq f := by
    by_cases hf : f = 0
    · rw [hf,H.at_zero]
    · exact ((H.definite f).mpr hf).le
  have hz : H.normSq f = 0 ↔ f = 0 :=
    ⟨fun he => by_contra fun h => ((H.definite f).mpr h).ne' he,fun h => h ▸ H.at_zero⟩
  have ht (i : ι) (_ : i ∈ Finset.univ) := (H.term i).nonneg f
  simp only [energy,add_eq_zero_iff_of_nonneg (mul_nonneg H.nonneg hn) (Finset.sum_nonneg ht),
    mul_eq_zero,hz,Finset.sum_eq_zero_iff_of_nonneg ht,Finset.mem_univ,forall_true_left]

theorem Interaction.transfer (H : Interaction n ι) (hb : H.atMost b)
    {S T : Submodule ℂ (P n)} (hs : S ≠ ⊥)
    (hsub : ∀ {u r}, ∀ e : Split n u r, r+1 ≤ b → support e T ≤ support e S)
    (hz : ∀ f ∈ S, H.energy f = 0) : ∀ f ∈ T, H.energy f = 0 := by
  obtain ⟨g,hg,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  have hc := ((H.zero_iff g).mp (hz _ hg)).1.resolve_right hne
  intro f hf
  refine (H.zero_iff f).mpr ⟨Or.inl hc,fun i => ?_⟩
  let A := H.term i
  have hle : support A.split S ≤ A.form.null :=
    (A.annihilates_iff S).mp fun x hx => ((H.zero_iff x).mp (hz _ hx)).2 i
  exact (A.annihilates_iff T).mpr ((hsub A.split (hb i)).trans hle) f hf

theorem Interaction.lower_bound (H : Interaction n ι) (hb : H.atMost b)
    {S T : Submodule ℂ (P n)} {k : ℕ} (hs : S ≠ ⊥) (hlt : S < T)
    (ht : ∀ f ∈ T, f ∈ FluxSpace n M ∧ Statistics p f)
    (hsub : ∀ {u r}, ∀ e : Split n u r, r+1 ≤ k → support e T ≤ support e S)
    (hsel : H.selects p M S) : k+1 ≤ b := by
  by_contra! h
  have hzero : ∀ f ∈ S, H.energy f = 0 := by
    intro f hf
    obtain ⟨hm,hstat⟩ := ht f (hlt.le hf)
    exact (hsel f hm hstat).mpr hf
  have he := H.transfer hb hs (T:=T)
    (fun e hr => hsub e (hr.trans (by omega))) hzero
  apply hlt.2
  intro f hf
  exact (hsel f (ht _ hf).1 (ht _ hf).2).mp (he _ hf)

theorem image_physical (s h : ℕ) (hp : 1 ≤ p) :
    ∀ f ∈ CF s h p, f ∈ FluxSpace (q s h) (flux s h p) ∧ Statistics p f := by
  intro f hf
  have hw := CF_le_W _ _ _ hf
  exact ⟨hw.2,JainA05Alternant.U_statistics hp hw.1⟩

theorem min_scalar_bound (s : ℕ) (hp : 1 ≤ p) (hh : 1 ≤ h)
    (H : Interaction (q s h) ι) (hb : H.atMost b)
    (hsel : H.selects p (flux s h p) (Cmin s h p)) : 1 ≤ b :=
  H.lower_bound (k:=0) hb (min_ne_bot _ _ hp) (min_lt_image s hh hp)
    (image_physical s h hp) (fun _ hr => by omega) hsel

end FQHEResearch.ParticleSupport
