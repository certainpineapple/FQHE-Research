import FQHEResearch.StaticD03TKOrdered
import FQHEResearch.StaticD03TKPermutations

/-! Integer realization of the same labelled contact sum as in the
arbitrary-p sector. Every spectator factor is either zero or a factorial. -/

namespace FQHEResearch.StaticD03.TK

variable {s m q : ℕ}

def spectators (x y : Chart.Word s) (e : StaticD01.Pair s) : ℤ :=
  ∏ i, if i = e.val.1 ∨ i = e.val.2 then 1 else
    if x i = y i then ((x i).2.factorial : ℤ) else 0

def raw (g : Fin q → StaticD01.Pair s) (x y : Chart.Word s) : ℤ :=
  ∑ i, let w := spectators x y (g i)
       if w = 0 then 0 else ordered (Chart.extract x (g i)) (Chart.extract y (g i)) * w

def signedRaw (g : Fin q → StaticD01.Pair s) (f : Fin m → Sn s) (a : Fin m → ℤ)
    (x y : Chart.Word s) : ℤ :=
  ∑ i, ∑ j, a i * a j * raw g (x ∘ f i) (y ∘ f j)

def SmallWord (x : Chart.Word s) : Prop := ∀ i, (x i).2 ≤ 6

theorem spectators_eq (x y : Chart.Word s) (e : StaticD01.Pair s) :
    (spectators x y e : ℝ) = ∏ i, Chart.spectator x y e i 0 := by
  simp [spectators, Chart.spectator, Chart.normSq_zero]

theorem raw_eq (g : Fin q → StaticD01.Pair s) (hg : Function.Bijective g)
    (x y : Chart.Word s) (hx : SmallWord x) :
    (raw g x y : ℝ) = 2^17 * Chart.labelled 2 x y 0 := by
  rw [raw, Int.cast_sum, Chart.labelled, ← Equiv.sum_comp (Equiv.ofBijective g hg),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : small (Chart.extract x (g i)) := ⟨hx _,hx _⟩
  have hi (t a : ℤ) : (if t = 0 then 0 else a * t) = a * t := by
    split_ifs with h <;> simp [*]
  dsimp only [Equiv.ofBijective_apply]
  rw [hi, Int.cast_mul, spectators_eq, ordered_eq _ _ hs, mul_assoc]

theorem signedRaw_eq (g : Fin q → StaticD01.Pair s) (hg : Function.Bijective g)
    (f : Fin m → Sn s) (a : Fin m → ℤ) (hf : Listing s m f a)
    (x y : Chart.Word s) (hx : SmallWord x) :
    (signedRaw g f a x y : ℝ) = 2^17 * s.factorial * Chart.entry 2 x y 0 := by
  unfold Chart.entry
  rw [mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'),
    ← Equiv.sum_comp (Equiv.ofBijective f hf.bij), signedRaw, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.ofBijective f hf.bij), Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, Int.cast_mul, hf.character, hf.character,
    raw_eq g hg (x ∘ f i) (y ∘ f j) (fun r => hx (f i r))]
  dsimp only [Equiv.ofBijective_apply]
  ring

def convertOrb (o : Orb) : Chart.Orb := (decide (o.1 ≠ 0),o.2)

def southWord (j : Fin 6) : Chart.Word 2 := ![convertOrb (pair j).1, convertOrb (pair j).2]

def northWord (i : Fin 19) : Chart.Word 3 :=
  ![convertOrb (triple i).1, convertOrb (triple i).2.1, convertOrb (triple i).2.2]

theorem southSmall : ∀ j k, (southWord j k).2 ≤ 6 := by decide +kernel

theorem northSmall : ∀ i k, (northWord i k).2 ≤ 6 := by decide +kernel

end FQHEResearch.StaticD03.TK