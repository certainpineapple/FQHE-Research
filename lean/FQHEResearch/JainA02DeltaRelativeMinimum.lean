import FQHEResearch.JainA02PhysicalDelta
import FQHEResearch.JainA02FiveResidualCancel

open MvPolynomial Polynomial
open scoped BigOperators
namespace FQHEResearch.JainA02DeltaRelativeMinimum
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainA02OffsetScaling
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02Eq14Factors
open FQHEResearch.JainDifferencePrime
open FQHEResearch.JainA02FiveResidualCancel
open FQHEResearch.JainA02RelativeOrderExact

def collapseCluster {N : ℕ} (S : Finset (Fin (N+1))) (o i : Fin (N+1)) : Fin (N+1) :=
  if i∈S then o else i

noncomputable def slopeCluster {N : ℕ} (S : Finset (Fin (N+1))) (o i : Fin (N+1)) : P N :=
  if i∈S∧i≠o then MvPolynomial.X i else 0

theorem centered_scaled_X {N : ℕ} (S : Finset (Fin (N+1))) (o i : Fin (N+1)) :
    offsetScale (S.erase o) (centerMap S o (MvPolynomial.X i))=
      Polynomial.C (MvPolynomial.X (collapseCluster S o i))+
      Polynomial.X*Polynomial.C (slopeCluster S o i) := by
  classical
  rw [center_X]
  by_cases hi : i∈S
  · by_cases hio : i=o
    · subst o; simp [offsetScale,collapseCluster,slopeCluster,hi,Finset.mem_erase]
    · simp [offsetScale,collapseCluster,slopeCluster,hi,hio,Finset.mem_erase] <;> ring
  · simp [offsetScale,collapseCluster,slopeCluster,hi,Finset.mem_erase]

theorem cluster_collapse_eq {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (ho : o∈S) (a b : Fin (N+1)) (hne : a≠b) :
    collapseCluster S o a=collapseCluster S o b↔a∈S∧b∈S := by
  classical
  unfold collapseCluster
  by_cases ha : a∈S
  · by_cases hb : b∈S
    · simp [ha,hb]
    · have hn : o≠b := fun h=>hb (h ▸ ho)
      simp [ha,hb,hn]
  · by_cases hb : b∈S
    · have hn : a≠o := fun h=>ha (h.symm ▸ ho)
      simp [ha,hb,hn]
    · simp [ha,hb,hne]

theorem cluster_slope_ne {N : ℕ} (S : Finset (Fin (N+1))) (o a b : Fin (N+1))
    (hne : a≠b) (ha : a∈S) (hb : b∈S) :
    slopeCluster S o b-slopeCluster S o a≠0 := by
  classical
  unfold slopeCluster
  by_cases h1 : a=o <;> by_cases h2 : b=o <;> simp_all [sub_ne_zero,MvPolynomial.X_ne_zero,MvPolynomial.X_injective.eq_iff] <;> exact Ne.symm hne

def edgeClusterOrder {N : ℕ} (S : Finset (Fin (N+1))) (e : Edge N) : ℕ :=
  if e.val.1∈S∧e.val.2∈S then 1 else 0

noncomputable def edgeClusterLeading {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (e : Edge N) : Polynomial (P N) :=
  if e.val.1∈S∧e.val.2∈S then Polynomial.C (slopeCluster S o e.val.2-slopeCluster S o e.val.1)
  else offsetScale (S.erase o) (centerMap S o (difference e.val.1 e.val.2))

theorem edge_cluster_min {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (ho : o∈S) (e : Edge N) :
    offsetScale (S.erase o) (centerMap S o (difference e.val.1 e.val.2))=
      Polynomial.X^(edgeClusterOrder S e)*edgeClusterLeading S o e ∧
    (edgeClusterLeading S o e).coeff 0≠0 := by
  classical
  have hne : e.val.1≠e.val.2 := by intro h; have he:=e.prop; rw [h] at he; omega
  have he : offsetScale (S.erase o) (centerMap S o (difference e.val.1 e.val.2))=
      Polynomial.C (MvPolynomial.X (collapseCluster S o e.val.2)-MvPolynomial.X (collapseCluster S o e.val.1))+
      Polynomial.X*Polynomial.C (slopeCluster S o e.val.2-slopeCluster S o e.val.1) := by
    unfold difference
    rw [map_sub,map_sub,centered_scaled_X,centered_scaled_X,map_sub,map_sub]
    ring
  unfold edgeClusterOrder edgeClusterLeading
  by_cases h : e.val.1∈S∧e.val.2∈S
  · rw [if_pos h,if_pos h]
    have hc := (cluster_collapse_eq S o ho e.val.1 e.val.2 hne).2 h
    refine ⟨?_,?_⟩
    · rw [he,hc,sub_self,map_zero,zero_add,pow_one]
    · simpa using cluster_slope_ne S o e.val.1 e.val.2 hne h.1 h.2
  · rw [if_neg h,if_neg h,pow_zero,one_mul]
    refine ⟨rfl,?_⟩
    have hc : collapseCluster S o e.val.1≠collapseCluster S o e.val.2 :=
      fun hh=>h ((cluster_collapse_eq S o ho e.val.1 e.val.2 hne).1 hh)
    rw [he,Polynomial.coeff_add,Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X_mul_zero,add_zero]
    exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne hc.symm)

theorem internal_edge_card {N : ℕ} (S : Finset (Fin (N+1))) :
    (Finset.univ.filter (fun e : Edge N=>e.val.1∈S∧e.val.2∈S)).card=S.card.choose 2 := by
  classical
  let T := Finset.univ.filter (fun e : Edge N=>e.val.1∈S∧e.val.2∈S)
  have he : T.card=(S.powersetCard 2).card := by
    apply Finset.card_bij (fun e _=>({e.val.1,e.val.2}:Finset (Fin (N+1))))
    · intro e he
      have h := (Finset.mem_filter.mp he).2
      have hn : e.val.1≠e.val.2 := by intro h; have hl:=e.prop; rw [h] at hl; omega
      refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
      · intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl
        · exact h.1
        · exact h.2
      · simp [hn]
    · intro e he f hf h
      have ha : e.val.1=f.val.1∨e.val.1=f.val.2 := by
        have he : e.val.1∈({f.val.1,f.val.2}:Finset (Fin (N+1))) := by rw [← h]; simp
        simpa using he
      have hb : e.val.2=f.val.1∨e.val.2=f.val.2 := by
        have he : e.val.2∈({f.val.1,f.val.2}:Finset (Fin (N+1))) := by rw [← h]; simp
        simpa using he
      have h1:=e.prop
      have h2:=f.prop
      rcases ha with ha|ha <;> rcases hb with hb|hb
      · rw [ha,hb] at h1; omega
      · exact Subtype.ext (Prod.ext ha hb)
      · rw [ha,hb] at h1; omega
      · rw [ha,hb] at h1; omega
    · intro U hU
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hU
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
      have ha : a∈S:=hsub (by simp)
      have hb : b∈S:=hsub (by simp)
      rcases lt_or_gt_of_ne (fun h=>hab (Fin.ext h)) with h|h
      · exact ⟨⟨(a,b),h⟩,by simp [T,ha,hb],rfl⟩
      · exact ⟨⟨(b,a),h⟩,by simp [T,ha,hb],by ext i; simp [or_comm]⟩
  rw [he,Finset.card_powersetCard]

theorem Delta_cluster_min {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (ho : o∈S) :
    ∃ L : Polynomial (P N),
      offsetScale (S.erase o) (centerMap S o (Delta N))=
        Polynomial.X^(S.card.choose 2)*L ∧ L.coeff 0≠0 := by
  classical
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  letI : IsDomain (P N) := (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  obtain ⟨he,hL⟩ := product_min_order Finset.univ
    (fun e : Edge N=>offsetScale (S.erase o) (centerMap S o (difference e.val.1 e.val.2)))
    (edgeClusterLeading S o) (edgeClusterOrder S)
    (fun e _=>(edge_cluster_min S o ho e).1) (fun e _=>(edge_cluster_min S o ho e).2)
  have hs : (∑ e : Edge N,edgeClusterOrder S e)=S.card.choose 2 := by
    unfold edgeClusterOrder
    rw [← Finset.card_filter,internal_edge_card]
  rw [hs] at he
  refine ⟨_,?_,hL⟩
  unfold Delta
  simp only [map_prod]
  exact he

theorem quotient_relative_order {N c p : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (ho : o∈S) (F Q : P N) (hF : F=Delta N^(p-1)*Q)
    (hO : F∈relativeIdeal o S c) :
    Q∈relativeIdeal o S (c-(p-1)*S.card.choose 2) := by
  classical
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  letI : IsDomain (P N) := (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  obtain ⟨L,hL,hn⟩ := Delta_cluster_min S o ho
  rw [relative_order_iff] at hO ⊢
  have he : centerMap S o F=centerMap S o (Delta N^(p-1))*centerMap S o Q := by rw [hF,map_mul]
  obtain ⟨hg,hgn⟩ := power_min_order _ _ _ (p-1) hL hn
  have hp : offsetScale (S.erase o) (centerMap S o (Delta N^(p-1)))=
      Polynomial.X^((p-1)*S.card.choose 2)*L^(p-1) := by
    rw [map_pow,map_pow,Nat.mul_comm]
    exact hg
  exact order_cancel_factor (S.erase o) c _ _ _ _ he hO _ hp hgn

end FQHEResearch.JainA02DeltaRelativeMinimum
