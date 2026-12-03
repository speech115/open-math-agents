import EightUnique85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixteenEvenCut85
open ThreeSixTraces85
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask mask_add FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem zero_edges (T : Finset V) (ind : G.IsIndepSet (T : Set V)) : edgesOn G T=0 := by
  have vol := FiveHighParts.induced_volume G T
  have none (x) (xm : x∈T) : mask G T x=∅ := eq_empty_iff_forall_notMem.mpr fun y ym =>
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
    ind xm (mem_inter.mp ym).2 e.ne e
  change (∑ x∈T,(mask G T x).card)=2*edgesOn G T at vol
  rw [sum_congr (s₁:=T) rfl (fun x xm => congrArg card (none x xm))] at vol
  simpa using vol.symm

/-- Removing disjoint pairs of open twins preserves the parity of the edge
count and the parity of every surviving degree. An even-degree graph with an odd number of edges therefore cannot leave
a bipartite graph after these deletions. -/
theorem parity_obstruction (mass : G.edgeFinset.card=85) (even : ∀ v,2 ∣ G.degree v)
    (D U I : Finset V) (cover : D∪(U∪I)=univ) (dis : Disjoint D (U∪I)) (sep : Disjoint U I)
    (pairs : ∀ Y∈D.image (N G),(D.filter fun v => N G v=Y).card=2)
    (iu : G.IsIndepSet (U : Set V)) (ii : G.IsIndepSet (I : Set V)) : False := by
  classical
  let C := U∪I
  obtain ⟨R,_,rc,inj⟩ := SixQuotientCycle15.transversal G D
  obtain ⟨quad,twice⟩ := PairTransversal15.doubling G D R rc inj pairs
  have vol : (∑ x∈(univ : Finset V),(mask G univ x).card)=2*edgesOn G univ := FiveHighParts.induced_volume G univ
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at vol
  have all := PairTransversal15.edge_union G D C dis
  rw [show D∪C=univ from cover,quad,sum_congr (s₁:=C) rfl (fun x _ => twice x),←mul_sum] at all
  have parity (v) : 2 ∣ (mask G C v).card := by
    have h := mask_add G v D C dis
    rw [show D∪C=univ from cover,twice] at h
    change (G.neighborFinset v∩univ).card=_ at h
    rw [inter_univ,G.card_neighborFinset_eq_degree] at h
    have := even v; omega
  have part := PairTransversal15.edge_union G U I sep
  rw [zero_edges G U iu,zero_edges G I ii,zero_add,zero_add] at part
  change edgesOn G C=_ at part
  have div : 2 ∣ ∑ x∈I,(mask G U x).card := by
    apply dvd_sum; intro x xm
    have nil : mask G I x=∅ := eq_empty_iff_forall_notMem.mpr fun y ym =>
      have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
      ii xm (mem_inter.mp ym).2 e.ne e
    have h := mask_add G x U I sep
    change (mask G C x).card=_ at h; rw [nil,card_empty,add_zero] at h
    exact h ▸ parity x
  omega

private theorem remaining_triple (K : Case G) (sixteen : (univ.image (N G)).card=16) : False := by
  classical
  let B := S G
  let P := repeated G
  let L := lows G
  let U := roots G
  obtain ⟨sub,sizes,_,one,eight,_⟩ := SixPairCut85.remaining_layout K sixteen
  obtain ⟨Y,unique⟩ := card_eq_one.mp one
  have ymem := mem_filter.mp (show Y∈_ from unique ▸ mem_singleton_self Y)
  obtain ⟨a,ap,rfl⟩ := mem_image.mp ymem.1
  have atr : (P.filter fun x => N G x=N G a).card=3 := ymem.2
  have triple : (univ.filter fun x => N G x=N G a).card=3 := by
    change (TwinRegion85.twins G a).card=3
    rw [FiveTripleClasses15.repeated_fibre G ap]; exact atr
  let D := P.erase a
  let I := insert a L
  have ub : U⊆B := sdiff_subset
  have parts : U∪L=B := sdiff_union_of_subset sub
  have join : U∪I=insert a B := by simp only [I,union_insert,parts]
  have dis : Disjoint D (U∪I) := by
    rw [join]
    exact disjoint_left.mpr fun v dm vm => (mem_insert.mp vm).elim
      (mem_erase.mp dm).1 (mem_compl.mp (mem_of_mem_erase dm))
  have sep : Disjoint U I := disjoint_left.mpr fun v um im => (mem_insert.mp im).elim
    (fun eq => mem_compl.mp ap (eq ▸ ub um)) (mem_sdiff.mp um).2
  have cover : D∪(U∪I)=univ := by
    rw [join]; ext x; simp only [mem_union,mem_insert,mem_univ,iff_true,D,mem_erase]
    by_cases e : x=a
    · exact Or.inr (Or.inl e)
    · by_cases b : x∈B
      · exact Or.inr (Or.inr b)
      · exact Or.inl ⟨e,mem_compl.mpr b⟩
  have pairs (Z) (zm : Z∈D.image (N G)) : (D.filter fun x => N G x=Z).card=2 := by
    have zp : Z∈P.image (N G) := image_subset_image (erase_subset a P) zm
    have eq : (D.filter fun x => N G x=Z)=(P.filter fun x => N G x=Z).erase a := by
      ext v; simp [D,and_assoc]
    rw [eq]
    by_cases r : N G a=Z
    · subst Z
      rw [card_erase_of_mem (show a∈P.filter (fun x => N G x=N G a) from mem_filter.mpr ⟨ap,rfl⟩),atr]
    · rw [erase_eq_of_notMem (show a∉P.filter (fun x => N G x=Z) from fun m => r (mem_filter.mp m).2)]
      apply (sizes Z zp).resolve_right
      intro three
      have m := mem_singleton.mp (unique ▸ (mem_filter.mpr ⟨zp,three⟩ : Z∈_))
      exact r m.symm
  obtain ⟨iu,il⟩ := SixPairCut85.independent_parts K (EightUnique85.no_one_hit K eight) (by omega)
  have avoid (z) (zl : z∈L) : ¬G.Adj a z := EightUnique85.triple_avoids_lows K eight triple z zl
  have ii : G.IsIndepSet (I : Set V) := by
    intro x xm y ym ne edge
    rcases mem_insert.mp xm with rfl|xl
    · rcases mem_insert.mp ym with rfl|yl
      · exact ne rfl
      · exact avoid _ yl edge
    · rcases mem_insert.mp ym with rfl|yl
      · exact avoid _ xl edge.symm
      · exact il xl yl ne edge
  exact parity_obstruction G K.mass (fun x => by rcases K.degrees x with h|h <;> rw [h] <;> decide)
    D U I cover dis sep pairs iu ii

/-- For this degree profile only fourteen and fifteen neighbourhoods remain
in the H3 range. At sixteen or more the cut loses at most seventeen edges. -/
theorem sixteen_types_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (degrees : ∀ v,G.degree v=6 ∨ G.degree v=8)
    (many : 16≤(univ.image (N G)).card) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_cases more : 17≤(univ.image (N G)).card
  · exact ThreeSixCut85.seventeen_types_cut_85 sat order mass degrees more
  by_contra bad
  exact remaining_triple G ⟨sat,order,mass,degrees,bad⟩ (by omega)

#print axioms parity_obstruction
#print axioms sixteen_types_cut
end Erdos23AdjacentNine.SixteenEvenCut85
