import FQHEResearch.ChargedC02Probes

/-! A linear electronic measurement for the two-point residues.
Two scalar jet errors are retained before extracting the auxiliary
coefficient. Neither vanishing is assumed on unextracted rows. -/

namespace FQHEResearch.ChargedC02
open JainA05LocalRows JainA02RelativeIdeal

variable {k a p : ℕ} {κ t u : ℂ}

theorem factor_linear {E V : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup V] [Module ℂ V] (f : E →ₗ[ℂ] V) (g j l : E →ₗ[ℂ] ℂ)
    (h : ∀ x, f x = 0 → j x = 0 → l x = 0 → g x = 0) :
    ∃ (L : V →ₗ[ℂ] ℂ) (b c : ℂ), ∀ x, g x = L (f x) + b*j x + c*l x := by
  let A := f.prod (j.prod l)
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨M,hM⟩ := (g.comp s).exists_extend
  refine ⟨M.comp (LinearMap.inl ℂ V (ℂ × ℂ)),M (0,1,0),M (0,0,1),fun x => ?_⟩
  have he : A (s (A.rangeRestrict x)) = A x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (A.rangeRestrict x))
  have hz : A (x - s (A.rangeRestrict x)) = 0 := by rw [map_sub,he,sub_self]
  have hg := h _ (congrArg Prod.fst hz) (congrArg (fun v => v.2.1) hz)
    (congrArg (fun v => v.2.2) hz)
  rw [map_sub,sub_eq_zero] at hg
  have hi : g (s (A.rangeRestrict x)) = M (A x) :=
    (LinearMap.congr_fun hM (A.rangeRestrict x)).symm
  have ha : A x = (f x,0,0) + j x • (0,1,0) + l x • (0,0,1) := by
    simp [A,Prod.mk_add_mk]
  rw [hg,hi,ha,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    mul_comm (j x),mul_comm (l x)]
  rfl

theorem measurement (hp : 1 ≤ p) (hκ : κ ≠ 0) (ha : a = 2*k+1)
    (z : Fin k → ℂ) (hz : Function.Injective z) (ht : ∀ i, z i ≠ t) (hu : ∀ i, z i ≠ u) :
    ∃ (L : P (width k+1) →ₗ[ℂ] ℂ) (b c : ℂ),
      ∀ T : chargedAlternatingTensorSpace a (width k+2),
      read κ (chargedPowerC p) z (valueB t) (valueB u) T =
        L (chargedPowerProjectionLinear p κ (chargedPowerC p) T.val) +
        b*read κ (chargedPowerC p) z (valueB t) (jetB t) T +
        c*read κ (chargedPowerC p) z (valueB u) (jetB u) T := by
  let V := chargedAlternatingTensorSpace a (width k+2)
  let A := (chargedPowerProjectionLinear (q:=width k+1) p κ (chargedPowerC p)).comp V.subtype
  refine factor_linear A (read κ _ z (valueB t) (valueB u))
    (read κ _ z (valueB t) (jetB t)) (read κ _ z (valueB u) (jetB u)) ?_
  intro T he hj hj'
  rw [read_chain hκ] at hj hj' ⊢
  exact all_pairs hp hκ k ∅ (by simpa using ha) z hz (by simp) (by simp) (by simp) ht hu
    T.val T.prop (by simp) (by
      rw [dead,chargedPowerWCross_empty,one_mul]
      exact he) hj hj'

theorem sample_identity {m : ℕ} (hp : 1 ≤ p) (hm : m+2 = 2*k+1)
    (z : Fin k → ℂ) (hz : Function.Injective z) (ht : ∀ i, z i ≠ t) (hu : ∀ i, z i ≠ u) :
    let κ := chargedPowerKappa p (m+2) (m+3)
    let Z := centres κ (chargedPowerC p) z
    ∃ (L : P (width k+1) →ₗ[ℂ] ℂ) (b c : ℂ), ∀ Y : Fin (width k+2) → Row,
      (∀ i, Y i ∈ chargedOriginalRowSpace m ((p*(m+2):ℕ) : ℂ)) →
      sample Y (Fin.cons (valueB t) (Fin.cons (valueB u) Z)) =
        L (localDet p Y) +
        b*sample Y (Fin.cons (valueB t) (Fin.cons (jetB t) Z)) +
        c*sample Y (Fin.cons (valueB u) (Fin.cons (jetB u) Z)) := by
  intro κ Z
  have hn : κ ≠ 0 := kappa_ne p (by omega)
  obtain ⟨L,b,c,h⟩ := measurement hp hn hm z hz ht hu
  refine ⟨L,b,c,fun Y hY => ?_⟩
  obtain ⟨T,ha,he,hr⟩ := lifted_rows (q:=width k+1) (p:=p) (by rfl) hn Y hY
  have hi := h ⟨T,ha⟩
  simp only [read,LinearMap.coe_mk,AddHom.coe_mk,hr] at hi
  rw [← he]
  exact hi

end FQHEResearch.ChargedC02
