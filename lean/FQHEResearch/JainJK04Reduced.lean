import FQHEResearch.JainA06Reduced
import FQHEResearch.JainJK02LiteralHamiltonian

namespace FQHEResearch.JainJK04Reduced
open JainA08Occupation
open JainA06 JainA02PhysicalHilbert JainA02FluxBasis JainA02PhysicalH0
open JainJK02NormalizedMultiplet JainJK02WeightedLower JainJK02LiteralHamiltonian
open JainJK02PhysicalKernel

variable {N p M : ℕ}

/-- Same physical pair, triple, quadruple and quintuple
directions at every flux, now with the manuscript's varying
six-electron direction. -/
noncomputable def reducedAt (hp : 1≤p) (M : ℕ) (t : ℂ) : Index p→Term M :=
  Sum.elim (fun i=>⟨1,pairDirection M p i⟩)
    ![⟨2,singleColumn M hp (by decide) (by decide)⟩,
      ⟨3,singleColumn M hp (by decide) (by decide)⟩,
      ⟨4,singleColumn M hp (by decide) (by decide)⟩,
      ⟨5,directionAt p M t⟩]

theorem reducedAt_count (r : ℕ) (hr : 0<r) :
    Fintype.card (Index (2*r))=r+3 := by
  rw [reduced_count]
  omega

theorem reducedAt_iff (hp : 1≤p) (t : ℂ) (x : H N M) :
    Kernel (reducedAt hp M t) x ↔
    (∀ i,Satisfies (pairDirection M p i) x) ∧
    Satisfies (singleColumn M hp (k:=2) (by decide) (by decide)) x ∧
    Satisfies (singleColumn M hp (k:=3) (by decide) (by decide)) x ∧
    Satisfies (singleColumn M hp (k:=4) (by decide) (by decide)) x ∧
    Satisfies (directionAt p M t) x := by
  constructor
  · exact fun h=>⟨fun i=>h (.inl i),h (.inr 0),h (.inr 1),h (.inr 2),h (.inr 3)⟩
  · rintro ⟨h2,h3,h4,h5,h6⟩ (i|i)
    · exact h2 i
    · fin_cases i
      · exact h3
      · exact h4
      · exact h5
      · exact h6

theorem reducedAt_levels (hp : 1≤p) (t : ℂ) (f : FluxSpace N M)
    (hs : Statistics p f.val) :
    Kernel (reducedAt hp M t) (physicalEquiv N M f) ↔
    Prefix p 5 (physicalEquiv N M f) ∧ Satisfies (directionAt p M t) (physicalEquiv N M f) := by
  rw [reducedAt_iff,pair_level hs]
  constructor
  · rintro ⟨h2,h3,h4,h5,h6⟩
    have a:=start_prefix h2
    have b:=next_prefix a ((column_level hs hp (by decide) (by decide) a).mp h3)
    have c:=next_prefix b ((column_level hs hp (by decide) (by decide) b).mp h4)
    exact ⟨next_prefix c ((column_level hs hp (by decide) (by decide) c).mp h5),h6⟩
  · rintro ⟨h,h6⟩
    have hx (k : ℕ) (hl : 2≤k) (hu : k≤4) :
        Satisfies (singleColumn M hp hl hu) (physicalEquiv N M f) :=
      (column_level hs hp hl hu (fun j a b c=>h j a (by omega) c)).mpr (h k (by omega) (by omega) hu)
    exact ⟨h 1 (by decide) (by decide) (by decide),hx 2 (by decide) (by decide),
      hx 3 (by decide) (by decide),hx 4 (by decide) (by decide),h6⟩

theorem literalAt_levels (p : ℕ) (t : ℂ) (V : ℕ→ℕ→ℝ) (g6 : ℝ)
    (hV : ∀ j,2≤j→j≤5→∀ a<cutoff p j,0<V j a) (hg6 : 0<g6)
    (f : FluxSpace N M) :
    literalH p t V g6 (physicalEquiv N M f)=0 ↔
      Prefix p 5 (physicalEquiv N M f) ∧ Satisfies (directionAt p M t) (physicalEquiv N M f) := by
  have h1 : ∀ j:ℕ,2≤j→j≤5→(0:ℝ)<(fun _ : ℕ=>1) j := by intros; norm_num
  rw [literalH_kernel_eq p t V g6 hV hg6,physicalHAt_zero_iff p t _ g6 h1 hg6,
    levels_H0 p _ h1]
  simp only [Satisfies,subsetAt_zero_iff]

/-- Exact all-particle-number/all-flux kernel equality of the
short list and literal varying model, with independent strictly
positive coefficients. It includes absent low-flux sectors. -/
theorem reducedAt_equal_kernel (hp : 1≤p) (t : ℂ) (V : ℕ→ℕ→ℝ) (g6 : ℝ)
    (v : Index p→ℝ) (hV : ∀ j,2≤j→j≤5→∀ a<cutoff p j,0<V j a)
    (h6 : 0<g6) (hv : ∀ i,0<v i) (f : FluxSpace N M) (hs : Statistics p f.val) :
    hamiltonian (reducedAt hp M t) v (physicalEquiv N M f)=0 ↔
      literalH p t V g6 (physicalEquiv N M f)=0 := by
  rw [hamiltonian_zero_iff _ v hv,reducedAt_levels hp t f hs,literalAt_levels p t V g6 hV h6 f]

end FQHEResearch.JainJK04Reduced
