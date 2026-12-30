import FQHEResearch.StaticD03CoreEnergy

/-! The five-body two-shell contact matrix in occupation coordinates.
The flux-dependent part of the lift contains every legal word outside
the fixed polar sector with at least one excited particle. Repetitions
there are harmless because the amplitudes are antisymmetrized or
symmetrized before the energy is taken. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart
noncomputable section

def totalK (p N : ℕ) (a b : Chart.Pair) :=
  maskPair N a * maskPair N b * physical p N a b

def fullEntry (p N : ℕ) (x y : Five → Orb) := entry p (worldG N) (totalK p N) x y

theorem full_psd {N : ℕ} (hn : 0 < N) (p : ℕ) : PSD (fullEntry p N) :=
  occupation_pos p (labelled_pos _ (world_nonneg hn) _
    ((physical_psd p N (weight_pos hn p).le).diagonal (maskPair N)))

theorem full_split (p N A B : ℕ) (x y : Five → Orb) :
    fullEntry p N x y =
      contribution p N A B true x y + contribution p N A B false x y := by
  have he : totalK p N = fun a b => partK p N A B true a b + partK p N A B false a b := by
    funext a b
    rw [totalK, split_contact p N A B, mul_add]
    rfl
  unfold fullEntry contribution entry
  rw [he]
  have hl : (labelled (worldG N)
      (fun a b => partK p N A B true a b + partK p N A B false a b) :
      (Five → Orb) → (Five → Orb) → ℝ) = fun x y =>
      labelled (worldG N) (partK p N A B true) x y +
        labelled (worldG N) (partK p N A B false) x y :=
    funext fun _ => funext fun _ => labelled_add _ _ _ _ _
  rw [hl, occupation_add]

def high (x : Five → Orb) := ∃ i, (x i).1 = true

abbrev Outer (N A B : ℕ) :=
  {x : Five → Orb // legal N x ∧ ¬ core (N+2) A B (ledger x) ∧ high x}

instance outerFinite (N A B : ℕ) : Finite (Outer N A B) := by
  have hn (x : Outer N A B) (i : Five) : (x.val i).2 < N+3 := by
    have hv := x.property.1 i
    have := level_bound (x.val i)
    unfold valid at hv
    omega
  let f : Outer N A B → Five → Bool × Fin (N+3) :=
    fun x i => ((x.val i).1, ⟨(x.val i).2,hn x i⟩)
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  funext i
  exact Prod.ext (congrArg (fun z : Bool × Fin (N+3) => z.1) (congrFun h i))
    (congrArg (fun z : Bool × Fin (N+3) => z.2.val) (congrFun h i))

instance outerFintype (N A B : ℕ) : Fintype (Outer N A B) := Fintype.ofFinite _

abbrev Labels (ι κ : Type) (N d e : ℕ) := ι × κ ⊕ Outer N (d+3) (e+2)

variable {l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {f : Plane.P 3} {g : Plane.P 2} (A : Sector l d f ι) (B : Sector l e g κ)

def globalWord (N : ℕ) : Labels ι κ N d e → Five → Orb :=
  Sum.elim (inside A B N) Subtype.val

def realEnergy (N : ℕ) := quad (fullEntry (l+1) N) (globalWord A B N)

def complexEnergy (N : ℕ) (z : Labels ι κ N d e → ℂ) :=
  realEnergy A B N (fun i => (z i).re) + realEnergy A B N (fun i => (z i).im)

def lifts (N : ℕ) : Set (Labels ι κ N d e → ℂ) :=
  {z | ∀ i ∈ lowest A.words, ∀ j ∈ lowest B.words,
    z (.inl (i,j)) = ((A.input i * B.input j : ℝ) : ℂ)}

/-- D.3 applied to the complete complex coefficient fiber. -/
def sphereEnergy (N : ℕ) := minimum (complexEnergy A B N) (lifts A B N) /
  (A.localBlock.normSq (1/N) * B.localBlock.normSq (1/N))

end
end FQHEResearch.StaticD03.Sphere