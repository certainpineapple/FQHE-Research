import FQHEResearch.PairedH03DiskPositive
import FQHEResearch.PairedH03CanonicalTaylor

/-! H03, the individual local tests in V.4. The actual finite angular
block is the same Bargmann/Fischer block as DiskProjectors. Enumerating
anchors and six-site embeddings can repeat tests, but the positive
sum has exactly the same kernel. No statement about positive spectra. -/

namespace FQHEResearch.PairedH03.DiskProjectors
open MvPolynomial JainA02RelativeIdeal JainA02PhysicalDelta JainA05LocalKernel
open scoped StaticD04 InnerProductSpace
noncomputable section

attribute [local instance] diskH_finite Classical.propDecidable

abbrev LocalTest (N : ℕ) :=
  Unit ⊕ ((Finset (Fin (N+1)) × Fin (N+1)) ⊕ (Fin 6 → Fin (N+1)))

def symmetricPass (N : ℕ) : Submodule ℂ (P N) where
  carrier := {Q | ∀ σ : Equiv.Perm (Fin (N+1)), rename σ Q = Q}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun ha hb σ => by rw [map_add,ha σ,hb σ]
  smul_mem' := fun c a ha σ => by rw [map_smul,ha σ]

/-- A single symmetry test, a single local order test, or a single
canonical six-site row. Irrelevant indices impose no extra test.
No pass subspace is defined via the final disk/electron kernel. -/
noncomputable def localQPart (N : ℕ) (t : ℂ) :
    LocalTest N → Submodule ℂ (P N)
  | .inl _ => symmetricPass N
  | .inr (.inl (S,o)) =>
    if o ∈ S then
      if S.card = 3 then (relativeIdeal o S 2).restrictScalars ℂ
      else if S.card = 4 then (relativeIdeal o S 6).restrictScalars ℂ
      else if S.card = 5 then (relativeIdeal o S 11).restrictScalars ℂ
      else if S.card = 6 then (relativeIdeal o S 18).restrictScalars ℂ
      else ⊤
    else ⊤
  | .inr (.inr f) =>
    if h : Function.Injective f then
      (probe (⟨f,h⟩ : Sites N) t).comap (rename (R:=ℂ) (canonicalPairs ⟨f,h⟩)).toLinearMap
    else ⊤

theorem localQPart_all_iff (N : ℕ) (t : ℂ) (Q : P N) :
    (∀ i : LocalTest N, Q ∈ localQPart N t i) ↔
      Residual Q ∧ sixth Q ∧ Contact t Q := by
  classical
  constructor
  · intro h
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
    · exact h (.inl ())
    · intro S o hS ho
      simpa [localQPart,ho,hS] using h (.inr (.inl (S,o)))
    · intro S o hS ho
      simpa [localQPart,ho,hS] using h (.inr (.inl (S,o)))
    · intro S o hS ho
      simpa [localQPart,ho,hS] using h (.inr (.inl (S,o)))
    · intro S o hS ho
      simpa [localQPart,ho,hS] using h (.inr (.inl (S,o)))
    · apply (canonical_contact_iff t Q).mpr
      intro r
      simpa [localQPart,r.injective] using h (.inr (.inr (r : Fin 6 → Fin (N+1))))
  · rintro ⟨hr,hs,hc⟩ (u|⟨S,o⟩|f)
    · exact hr.sym
    · by_cases ho : o ∈ S
      · by_cases h3 : S.card = 3
        · simpa [localQPart,ho,h3] using hr.cluster3 S o h3 ho
        by_cases h4 : S.card = 4
        · simpa [localQPart,ho,h3,h4] using hr.cluster4 S o h4 ho
        by_cases h5 : S.card = 5
        · simpa [localQPart,ho,h3,h4,h5] using hr.cluster5 S o h5 ho
        by_cases h6 : S.card = 6
        · simpa [localQPart,ho,h3,h4,h5,h6] using hs S o h6 ho
        simp [localQPart,ho,h3,h4,h5,h6]
      simp [localQPart,ho]
    · by_cases hf : Function.Injective f
      · simpa [localQPart,hf] using (canonical_contact_iff t Q).mp hc (⟨f,hf⟩ : Sites N)
      simp [localQPart,hf]

def localPhysicalPass (N p j : ℕ) (t : ℂ) (i : LocalTest N) :
    Submodule ℂ (DiskH N (angular (N+1) p j)) :=
  (((homogeneousSubmodule (Fin (N+1)) ℂ (blockDegree (N+1) j)) ⊓ localQPart N t i).map
    (leftMul (Delta N^(p-1)))).comap
      (homogeneousSubmodule (Fin (N+1)) ℂ (angular (N+1) p j)).subtype

theorem localPhysicalPass_mem {N p j : ℕ} {t : ℂ} {i : LocalTest N}
    {x : DiskH N (angular (N+1) p j)} :
    x ∈ localPhysicalPass N p j t i ↔ ∃ Q : P N,
      IsHomogeneous Q (blockDegree (N+1) j) ∧ Q ∈ localQPart N t i ∧
        x.val = Delta N^(p-1)*Q := by
  change x.val ∈ (((homogeneousSubmodule (Fin (N+1)) ℂ (blockDegree (N+1) j)) ⊓
    localQPart N t i).map (leftMul (Delta N^(p-1)))) ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨Q,hQ,hx⟩
    exact ⟨Q,hQ.1,hQ.2,hx.symm⟩
  · rintro ⟨Q,hQ,hK,hx⟩
    exact ⟨Q,⟨hQ,hK⟩,hx.symm⟩

theorem local_pass_all_iff {N p j : ℕ} {t : ℂ} (x : DiskH N (angular (N+1) p j)) :
    (∀ i, x ∈ localPhysicalPass N p j t i) ↔
      x.val ∈ electron N p (blockDegree (N+1) j) t := by
  letI : NoZeroDivisors (P N) := finiteMvPolynomial_noZeroDivisors ℂ _
  have hi : Function.Injective (leftMul (Delta N^(p-1))) :=
    leftMul_inj (pow_ne_zero _ (Delta_ne N))
  constructor
  · intro h
    obtain ⟨Q,hQ,_,hx⟩ := localPhysicalPass_mem.mp (h (.inl ()))
    have hpass : ∀ i : LocalTest N, Q ∈ localQPart N t i := by
      intro i
      obtain ⟨W,hW,hw,hy⟩ := localPhysicalPass_mem.mp (h i)
      have hWQ : W = Q := hi (hy.symm.trans hx)
      simpa only [hWQ] using hw
    obtain ⟨h0,h1,h2⟩ := (localQPart_all_iff N t Q).mp hpass
    exact electron_mem.mpr ⟨Q,⟨hQ,h0,h1,h2⟩,hx⟩
  · intro h i
    obtain ⟨Q,hQ,hx⟩ := electron_mem.mp h
    exact localPhysicalPass_mem.mpr
      ⟨Q,hQ.1,(localQPart_all_iff N t Q).mpr hQ.2 i,hx⟩

def localDiskHamiltonian (N p j : ℕ) (t : ℂ) :
    DiskH N (angular (N+1) p j) →ₗ[ℂ] DiskH N (angular (N+1) p j) :=
  projectorSum (localPhysicalPass N p j t)

theorem localDiskHamiltonian_expectation {N p j : ℕ} {t : ℂ}
    (x : DiskH N (angular (N+1) p j)) :
    (@inner ℂ _ _ x (localDiskHamiltonian N p j t x)).re =
      ∑ i : LocalTest N, ‖passPenalty (localPhysicalPass N p j t i) x‖^2 :=
  projectorSum_expectation _ _

theorem localDiskHamiltonian_zero {N p j : ℕ} {t : ℂ}
    (x : DiskH N (angular (N+1) p j)) :
    localDiskHamiltonian N p j t x = 0 ↔
      x.val ∈ electron N p (blockDegree (N+1) j) t :=
  (projectorSum_zero _ _).trans (local_pass_all_iff x)

/-- The individual and grouped projector sums have precisely the
same zero space; no equality of nonzero eigenvalues is assumed. -/
theorem local_grouped_kernel_eq (N p j : ℕ) (t : ℂ) :
    LinearMap.ker (localDiskHamiltonian N p j t) =
      LinearMap.ker (diskHamiltonian N p j t) := by
  ext x
  exact (localDiskHamiltonian_zero x).trans (diskHamiltonian_zero x).symm

theorem localDiskHamiltonian_count {N p j R : ℕ} {t : ℂ}
    (hp : 2 ≤ p) (he : Even p) (ht : t ≠ 0)
    (hm : 4*R+2+5*(1+Nat.sqrt (1+4*R)) < N+1) (hj : j ≤ R) :
    Module.finrank ℂ (LinearMap.ker (localDiskHamiltonian N p j t)) =
      count false (N+1) j + if t = critical then count true (N+1) j else 0 := by
  rw [local_grouped_kernel_eq]
  exact diskHamiltonian_count hp he ht hm hj

theorem localDiskHamiltonian_even_count {N p j R : ℕ}
    (hp : 2 ≤ p) (he : Even p) (hm : Large (N+1) R) (hj : j ≤ R)
    (hEven : Even (N+1)) :
    2 * Module.finrank ℂ (LinearMap.ker (localDiskHamiltonian N p j critical)) =
      3 * count false (N+1) j := by
  rw [local_grouped_kernel_eq,diskHamiltonian_finrank]
  exact even_electron_exact p hm hj hEven

end
end FQHEResearch.PairedH03.DiskProjectors
