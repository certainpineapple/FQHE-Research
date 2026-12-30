import FQHEResearch.JainA09Minimum

/-! Paper I, §27. The extra spectator zero is needed twice.
At five particles even the leading four-subcluster test descends. -/

open MvPolynomial
namespace FQHEResearch.JainA09Five
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA09Width
open FQHEResearch.JainA09Jet
open FQHEResearch.JainA09Budget
open FQHEResearch.JainA09Minimum

variable {N M n p h : ℕ} {f : FluxSpace N M}
variable (s : Shell N M n p h) (hf : SixJet p f.val)

include s hf

theorem five_order : AtLeast 5 (10*p+1) f.val := by
  intro S hs o ho
  by_contra hn
  obtain ⟨r,hr,hm,hd⟩ := first_failure ho hn
  have hb := first_bounds (u:=15*p+4) ho f hm hd (by
    intro d hne he i hi
    obtain ⟨hle,hjet⟩ := hf (insert i S) (by rw [Finset.card_insert_of_not_mem hi,hs])
      o (Finset.mem_insert_of_mem ho) d hne
    have hneq : order o (insert i S) d ≠ 15*p+3 := by
      intro heq
      have := (hjet heq S (Finset.subset_insert _ _) ho).1 hs
      omega
    omega)
  have hc := hb.1
  rw [hs] at hc
  exact five s (complement_size hs) hr.le hc

theorem five_leading (S : Finset (Fin (N+1))) (hs : S.card = 5) (o : Fin (N+1))
    (ho : o ∈ S) (T : Finset (Fin (N+1))) (ht : T.card = 4) (hst : T ⊆ S) (hot : o ∈ T)
    (d : Fin (N+1) →₀ ℕ) (hd : coeff d (centered o f.val) ≠ 0)
    (he : order o S d = 10*p+1) : 6*p ≤ order o T d := by
  by_contra hn
  have hm := five_order s hf S hs o ho
  have hb := jet_bounds (u:=15*p+4) ho hst f ⟨d,hd,he,rfl⟩ (by
    intro e hne _ heq i hi
    obtain ⟨hle,hjet⟩ := hf (insert i S) (by rw [Finset.card_insert_of_not_mem hi,hs])
      o (Finset.mem_insert_of_mem ho) e hne
    have hneq : order o (insert i S) e ≠ 15*p+3 := by
      intro htop
      have := (hjet htop T (hst.trans (Finset.subset_insert _ _)) hot).2 ht
      omega
    omega) S (10*p+1) (fun _ hi => iff_of_true hi ho)
      (fun _ hi => iff_of_false (Finset.mem_compl.mp hi) (not_not.mpr ho))
      (relative_band ho f hm)
  rw [hs] at hb
  exact five s (complement_size hs) le_rfl hb

theorem four_order : AtLeast 4 (6*p) f.val := by
  intro S hs o ho
  by_contra hn
  obtain ⟨r,hr,hm,hd⟩ := first_failure ho hn
  have hb := first_bounds (u:=10*p+2) ho f hm hd (by
    intro d hne he i hi
    have h5 : (insert i S).card = 5 := by rw [Finset.card_insert_of_not_mem hi,hs]
    have hoi : o ∈ insert i S := Finset.mem_insert_of_mem ho
    have hle := (ideal_iff hoi _ _).mp (five_order s hf _ h5 _ hoi) d hne
    have hneq : order o (insert i S) d ≠ 10*p+1 := by
      intro heq
      have := five_leading s hf _ h5 _ hoi S hs (Finset.subset_insert _ _) ho d hne heq
      omega
    omega)
  have hc := hb.1
  rw [hs] at hc
  exact four s (complement_size hs) hr hc

end FQHEResearch.JainA09Five
