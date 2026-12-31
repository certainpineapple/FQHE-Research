import FQHEResearch.StaticD05NormalizedLocalCharacter
import FQHEResearch.StaticD05TopLayerActualPairTests
import FQHEResearch.StaticD03NoKernel

/-! Actual normalized bare dimer contact is strictly positive at
p=1 and p=2, with no assumed contact number or abstract local block. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial JainDifferencePrime
open scoped StaticD04
noncomputable section

theorem actual_normalized_dimer_bare_pos {p : ℕ} (hp : p=1 ∨ p=2) :
    0<contact (0:Fin 2) 1 p (lowest (normalizedDimer (p-1))) := by
  let f := normalizedDimer (p-1)
  let F := lowest f
  let b : Pattern 2 := fun _=>false
  have hne : (0:Fin 2)≠1 := by decide
  apply lt_of_le_of_ne (contact_nonneg 0 1 F)
  intro hzero
  have hz : contact (0:Fin 2) 1 p F=0 := hzero.symm
  have h00 : F (setPair 0 1 b false false)=f := by
    have he : setPair 0 1 b false false=b := by funext k; fin_cases k <;> decide
    rw [he]
    simp [F,lowest,b]
  have h01 : F (setPair 0 1 b false true)=0 := by
    have he : setPair (0:Fin 2) 1 b false true≠(fun _=>false) := by
      intro h; have H := congrFun h 1; simp [setPair] at H
    exact if_neg he
  have h10 : F (setPair 0 1 b true false)=0 := by
    have he : setPair (0:Fin 2) 1 b true false≠(fun _=>false) := by
      intro h; have H := congrFun h 0; simp [setPair] at H
    exact if_neg he
  have h11 : F (setPair 0 1 b true true)=0 := by
    have he : setPair (0:Fin 2) 1 b true true≠(fun _=>false) := by
      intro h; have H := congrFun h 1; simp [setPair] at H
    exact if_neg he
  have hh := zero_contact_ground_higher_zero hp hne hz b rfl rfl h01 h10 h11
  rw [h00] at hh
  have hpar := normalized_dimer_physical p (0:Fin 2) 1 hne
  have hd := actual_hol_zero_dvd hp hne hpar hh
  have hline : (difference (R:=ℂ) (0:Fin 2) 1).IsHomogeneous 1 :=
    (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)
  have hgrade : f.IsHomogeneous (p-1) := (normalized_dimer_relative (p-1)).grade
  have hf : f=0 := zero_below (by simpa only [one_mul] using hline.pow p)
    hgrade hd (by omega)
  have hn : ‖f‖=1 := normalized_dimer_norm (p-1)
  rw [hf,norm_zero] at hn
  norm_num at hn

end
end FQHEResearch.StaticD05
