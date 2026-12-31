import FQHEResearch.PairedH03Combine
import FQHEResearch.PairedH03GapGrade
import FQHEResearch.JainA02LinearDivision

/-! Fixed linear coordinates on the disk. Extension by a complement
is used only off the divisible subspaces. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal JainA02GroupingShiftBridge JainA02FiveShiftFactors
open JainA02CompactPairing JainA02MaximalPairs JainA05LocalKernel JainA05PairMap

variable {N k s j R χ : ℕ} {p : P N} {q : Shape} {t : ℂ}

open JainA02LinearDivision JainA02RestrictionOrbit

theorem division_exists {I : Type} [Fintype I] [DecidableEq I] (G : Poly I) :
    ∃ D : Poly I →ₗ[ℂ] Poly I, ∀ T, G*T ≠ 0 → D (G*T) = T := by
  letI := poly_domain I
  by_cases h : G = 0
  · exact ⟨0,fun _ hn => False.elim (hn (by rw [h,zero_mul]))⟩
  obtain ⟨D,hD⟩ := exists_linear_division G h
  exact ⟨D,fun T _ => hD T⟩

def divide {I : Type} [Fintype I] [DecidableEq I] (G : Poly I) :=
  Classical.choose (division_exists G)

theorem divide_eq {I : Type} [Fintype I] [DecidableEq I] {G T : Poly I}
    (h : G*T ≠ 0) : divide G (G*T) = T := Classical.choose_spec (division_exists G) T h

structure Reading (N : ℕ) (q : Shape) where
  f : Fin (N+1) → PairVar q.pairs q.singles
  valid : Paired f
  u : Fin q.pairs → Labels q
  a : Fin q.singles → Labels q
  layout : Layout q u a

def extract (e : Reading N q) (χ : ℕ) :
    P N →ₗ[ℂ] Poly (TripleVar (q.A+q.b) q.l q.v) :=
  (rename (R:=ℂ) (combine q)).toLinearMap.comp <|
    (divide (extraFactor q χ)).comp <|
    (rename (R:=ℂ) (Sum.elim e.u e.a)).toLinearMap.comp <|
    (divide (Eq14GroupedFactor q.pairs q.singles)).comp (rename e.f).toLinearMap

theorem paired_eq (hp : Residual p) {f g : Fin (N+1) → PairVar k s}
    (hf : Paired f) (hg : Paired g) : rename f p = rename g p := by
  apply symmetric_restriction_eq _ hp.sym
  intro i
  simp only [Fintype.card_subtype]
  cases i with
  | inl i => exact (hf.center i).trans (hg.center i).symm
  | inr i => exact (hf.single i).trans (hg.single i).symm

theorem extract_eq (e b : Reading N q) (hp : Residual p)
    {T : RPoly q.pairs q.singles} {F : Poly (Labels q)} (L : Reduced T)
    (h : rename b.f p = Eq14GroupedFactor q.pairs q.singles * T)
    (hn : rename b.f p ≠ 0) (hh : markValue b.u b.a T = extraFactor q χ * F)
    (ha : markValue b.u b.a T ≠ 0) :
    extract e χ p = rename (combine q) F := by
  change rename (combine q) (divide _ (markValue e.u e.a (divide _ (rename e.f p)))) = _
  rw [paired_eq hp e.valid b.valid,h,divide_eq (h ▸ hn),e.layout.uniform b.layout L,hh,
    divide_eq (hh ▸ ha)]

end FQHEResearch.PairedH03
