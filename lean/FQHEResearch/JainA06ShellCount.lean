import FQHEResearch.JainA06ShellStar
import FQHEResearch.JainA06ShellFailure

/-! §14. Count the extra terms forced by the two small shells and
the large-shell obstruction. The pair exclusions are held fixed. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA01HighestProjection
open JainA02PhysicalAdjoint JainA02FluxHilbert JainA05LocalKernel

variable {p m : ℕ} {I : Type} {L : I → ShellTerm p}

theorem four_forces (hp : 1 ≤ p) (h : UniqueShells L) (r : ℕ) (hr : r ≤ 2) :
    ∃ i, (L i).k ≤ 3 ∧ ((L i).k = 3 → (L i).m = 6*(p-1)+r*2) ∧
      (r = 2 → (L i).k = 3) := by
  obtain ⟨f,hf⟩ := four_trial hp r hr
  obtain ⟨ha,hb⟩ := (peak_flux_iff _).mp hf.peak
  have hn : ¬ Target p (physicalEquiv _ _ f) :=
    peak_rejected (by decide) (by decide) hf.nonzero
      (congrArg Subtype.val ha) ((weight_grade _).mp hb) (by norm_num [cutoff]; omega)
  obtain ⟨i,hi,hd,he,_⟩ := failing_term (s:=0) hp h hf (by split <;> decide) hn
  change (L i).k ≤ 3 at hi
  refine ⟨i,hi,hd,?_⟩
  intro hr'
  have ht := he (by simp [hr'])
  have := (L i).order
  omega

theorem six_forces (hp : 1 ≤ p) (h : UniqueShells L)
    (hw : ∃ f : FluxSpace 5 (flux 0 p), Trial p 4 m f ∧
      ¬ Target p (physicalEquiv _ _ f)) :
    ∃ i, 3 ≤ (L i).k ∧ (L i).k ≤ 5 ∧
      ((L i).k = 5 → (L i).m = m) ∧
      ((L i).k = 3 → (L i).m ≠ deficit p 3) := by
  obtain ⟨f,hf,hz⟩ := hw
  obtain ⟨i,hi,hd,he,hh⟩ := failing_term (s:=1) hp h hf (by decide) hz
  have h2 := he (by decide)
  have := (L i).order
  exact ⟨i,by omega,hi,hd,hh (by decide)⟩

theorem four_distinct [Fintype I] (a b c d : I) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ Fintype.card I := by
  classical
  have hh := Finset.card_le_univ ({a,b,c,d} : Finset I)
  simpa [hab,hac,had,hbc,hbd,hcd] using hh

theorem closed_shell_lower_bound [Fintype I] (hp : 1 ≤ p) (h : UniqueShells L) :
    4 ≤ Fintype.card I := by
  obtain ⟨d,hd⟩ := high_term hp h
  obtain ⟨b,_,hb',hb⟩ := four_forces hp h 2 (by decide)
  have hb := hb rfl
  have hm : (L b).m = deficit p 3 := by
    rw [hb' hb]
    simp [deficit]; omega
  by_cases hx : ∃ a, (L a).k = 2
  · obtain ⟨a,ha⟩ := hx
    obtain ⟨x,hx,hx',hx5,hx3⟩ := six_forces hp h (star_witness hp)
    obtain ⟨y,hy,hy',hy5,hy3⟩ := six_forces hp h (singlet_witness hp)
    have hax : a ≠ x := by intro he; subst x; omega
    have hbx : b ≠ x := by intro he; subst x; exact hx3 hb hm
    have hay : a ≠ y := by intro he; subst y; omega
    have hby : b ≠ y := by intro he; subst y; exact hy3 hb hm
    have hab : a ≠ b := by intro he; subst b; omega
    by_cases he : x = y
    · subst y
      have hxd : x ≠ d := by
        intro he; subst d
        have h5 : (L x).k = 5 := by omega
        have := hx5 h5
        have := hy5 h5
        omega
      exact four_distinct a b x d hab hax (by intro he; subst d; omega)
        hbx (by intro he; subst d; omega) hxd
    · exact four_distinct a b x y hab hax hay hbx hby he
  · push_neg at hx
    obtain ⟨a,ha,ha',_⟩ := four_forces hp h 0 (by decide)
    obtain ⟨c,hc,hc',_⟩ := four_forces hp h 1 (by decide)
    have h0 := ha' (by have := hx a; have := (L a).order; omega)
    have h1 := hc' (by have := hx c; have := (L c).order; omega)
    have h2 := hb' hb
    apply four_distinct a b c d <;> intro he <;> cases he <;> omega

end FQHEResearch.JainA06
