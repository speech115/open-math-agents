import ThreeStarCut

/-! The isolates in a residual graph with six edges and a marked pair. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_disjoint neighbor_independent residual_edge_frame Independent independent_zero
  FiveHighParts.induced_volume from AdjacentNine
open private central_row from FiveCenters
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- With six residual edges, every residual isolate has another residual
vertex with the same entire open neighborhood in a putative obstruction. -/
theorem adjacent_sevens_six_residual_isolate_twins_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → ∀ z∈F,G.neighborFinset z∩F=∅ →
    ∃ b∈F,b≠z ∧ G.neighborFinset b=G.neighborFinset z := by
  classical
  intro F size z zf iso
  by_contra! alone
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let N := G.neighborFinset
  let W := mask G C
  let J := mask G F
  obtain ⟨q,qf,dq,reg,two,_,four⟩ := adjacent_sevens_six_marked_pair_86 G sat order mass cap uv du dv bad size
  change (J q).card=2 at two
  change J z=∅ at iso
  have zq : z≠q := by intro e; have h : J q=∅ := e ▸ iso; rw [h,card_empty] at two; contradiction
  have dz := reg z zf zq
  have uniqueF (b) (bm : b∈F) (eq : N b=N z) : b=z := by by_contra ne; exact alone b bm ne eq
  obtain ⟨w,wc,dw,_,qw,common,many⟩ := adjacent_sevens_six_unique_isolate_exchange_86 G sat order mass cap uv du dv bad size q qf dq z zf dz iso uniqueF
  obtain ⟨fc,cc,parts,width,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change F.card=8 at fc
  change C.card=12 at cc
  change N q∩N z={w} at common
  have wz : w∈N z := (mem_inter.mp (common.symm ▸ mem_singleton_self _ : w∈N q∩N z)).2
  have nz : W z=N z := by have p := parts z zf; change W z∪J z=N z at p; simpa [iso] using p
  have zsub : N z⊆C := nz ▸ (inter_subset_right : W z⊆C)
  have wq := width q qf
  change (W q).card+((J q).card+(8-G.degree q))=8 at wq
  have nc : (N z).card=8 := (G.card_neighborFinset_eq_degree _).trans dz
  have meet : W q∩N z={w} := by
    apply Subset.antisymm
    · intro i im
      exact common ▸ mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp im).1).1,(mem_inter.mp im).2⟩
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr qw,wc⟩,wz⟩)
  have covers : W q∪N z=C := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right zsub)
    change C.card≤(W q∪N z).card
    rw [card_union,meet,card_singleton,nc]
    omega
  have noC : W w=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i im
    have wi := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
    rcases mem_union.mp (covers.symm ▸ (mem_inter.mp im).2 : i∈W q∪N z) with m|m
    · exact neighbor_independent G sat.prop q w i ((G.mem_neighborFinset _ _).mpr qw) (mem_inter.mp m).1 wi
    · exact neighbor_independent G sat.prop z w i wz m wi
  have center := central_row G sat.prop uv w wc
  change 1+(W w).card+(J w).card=G.degree w at center
  rw [noC,card_empty,dw] at center
  have other : J w=F\J q := by
    apply eq_of_subset_of_card_le (fun i im => mem_sdiff.mpr ⟨(mem_inter.mp im).2,
      fun iq => disjoint_left.mp (mask_disjoint G sat.prop F qw) iq im⟩)
    change (F\J q).card≤(J w).card
    rw [card_sdiff_of_subset (show J q⊆F from inter_subset_right),two]
    omega
  -- The exchanged copies are precisely the two residual neighbors of q.
  let T := insert q ((N z).erase w)
  let E := univ.filter fun b => N b=T
  change 2≤E.card at many
  have rootQ : q∉({u,v}:Finset V) := by
    intro m
    apply mem_compl.mp qf
    rcases mem_insert.mp m with e|e
    · rw [e]; exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm)
    · rw [mem_singleton.mp e]; exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)
  have away (r : V) (rm : r∈({u,v}:Finset V)) : r∉T := fun m =>
    (mem_insert.mp m).elim (fun e => rootQ (e ▸ rm)) (fun n => (mem_sdiff.mp (zsub (mem_erase.mp n).2)).2 rm)
  have eqE : E=J q := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro i im
    have eq : N i=T := (mem_filter.mp im).2
    have no (r : V) (rm : r∈({u,v}:Finset V)) (m : i∈N r) := away r rm (eq ▸ (show r∈N i from (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp m).symm))
    have fi : i∈F := mem_compl.mpr fun m => (mem_union.mp m).elim (no u (mem_insert_self ..)) (no v (mem_insert_of_mem (mem_singleton_self _)))
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (show q∈N i from eq.symm ▸ mem_insert_self ..)).symm,fi⟩
  have leaf (i) (im : i∈J q) (j) (jf : j∈F) (ij : G.Adj i j) : j=q := by
    have eq : N i=T := (mem_filter.mp (eqE.symm ▸ im : i∈E)).2
    exact (mem_insert.mp (eq ▸ (show j∈N i from (G.mem_neighborFinset _ _).mpr ij) : j∈T)).resolve_right fun m =>
      mem_compl.mp jf (mem_sdiff.mp (zsub (mem_erase.mp m).2)).1
  let K := F.erase q
  have free : Independent G K := by
    intro i im j jm ij
    obtain ⟨iq,if'⟩ := mem_erase.mp im
    obtain ⟨jq,jf⟩ := mem_erase.mp jm
    have iw : i∈J w := other.symm ▸ mem_sdiff.mpr ⟨if',fun m => jq (leaf i m j jf ij)⟩
    have jw : j∈J w := other.symm ▸ mem_sdiff.mpr ⟨jf,fun m => iq (leaf j m i if' ij.symm)⟩
    exact neighbor_independent G sat.prop w i j (mem_inter.mp iw).1 (mem_inter.mp jw).1 ij
  have tally := FiveHighParts.induced_volume G K
  change (∑ i∈K,(mask G K i).card)=2*(G.induce (K:Set V)).edgeFinset.card at tally
  change (G.induce (K:Set V)).edgeFinset.card=4 at four
  rw [independent_zero G K free,four] at tally
  contradiction

#print axioms adjacent_sevens_six_residual_isolate_twins_86

open private star_of_no_matching from AdjacentNine
open private remove_vertex_volume from SixHub

/-- The six-edge residual graph cannot have minimum degree at least one
in a counterexample. -/
theorem adjacent_sevens_six_no_isolates_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 →
    (∀ i∈F,(G.neighborFinset i∩F).Nonempty) → ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  intro F size positive
  by_contra bad
  let J := mask G F
  obtain ⟨q,qf,dq,reg,two,seven,four⟩ := adjacent_sevens_six_marked_pair_86 G sat order mass cap uv du dv bad size
  let K := F.erase q
  let D := mask G K
  change (J q).card=2 at two
  change K.card=7 at seven
  change (G.induce (K:Set V)).edgeFinset.card=4 at four
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have kt : K∪{q}=F := by ext x; simp [K]; grind
  have vol := FiveHighParts.induced_volume G F
  change (∑ i∈F,(J i).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  have split := sum_union (f:=fun i => (J i).card) (show Disjoint K {q} from disjoint_singleton_right.mpr (notMem_erase q F))
  rw [kt,sum_singleton,two] at split
  have sumK : (∑ i∈K,(J i).card)=10 := by omega
  have single (S : Finset V) (sub : S⊆K) : S.card≤∑ i∈S,(J i).card := by
    have h := sum_le_sum (s:=S) (f:=fun _ => (1:ℕ)) (g:=fun i => (J i).card) (fun i im => (card_pos.mpr (positive i (mem_erase.mp (sub im)).2) : 1≤(J i).card))
    simpa using h
  have pair (a) (ak : a∈K) (b) (bk : b∈K) (ab : G.Adj a b) : 4≤(J a).card+(J b).card := by
    have h := frame.2.2.2.2 a (mem_erase.mp ak).2 b (mem_erase.mp bk).2 ab
    change 4≤(J a).card+(8-G.degree a)+((J b).card+(8-G.degree b)) at h
    rw [reg a (mem_erase.mp ak).2 (mem_erase.mp ak).1,reg b (mem_erase.mp bk).2 (mem_erase.mp bk).1] at h
    omega
  -- Two disjoint edges would need at least eight incidences among their
  -- endpoints, and the other three vertices require one incidence apiece.
  obtain ⟨t,tk,cover⟩ := star_of_no_matching G sat.prop K (card_pos.mp (by omega)) (by
    intro a ak b bk c ck d dk ab cd dis
    let P : Finset V := {a,b}
    let Q : Finset V := {c,d}
    let H := P∪Q
    have sub : H⊆K := union_subset (insert_subset ak (singleton_subset_iff.mpr bk)) (insert_subset ck (singleton_subset_iff.mpr dk))
    have hc : H.card=4 := by
      change (P∪Q).card=4
      rw [card_union_of_disjoint dis,show P.card=2 from card_pair ab.ne,show Q.card=2 from card_pair cd.ne]
    have low := single (K\H) sdiff_subset
    rw [card_sdiff_of_subset sub,seven,hc] at low
    have tally := sum_sdiff sub (f:=fun i => (J i).card)
    have ps : (∑ i∈H,(J i).card)=(J a).card+(J b).card+((J c).card+(J d).card) := by
      change (∑ i∈P∪Q,(J i).card)=_
      rw [sum_union dis,sum_pair ab.ne,sum_pair cd.ne]
    have := pair a ak b bk ab
    have := pair c ck d dk cd
    omega)
  have independent : Independent G (K.erase t) := fun i im j jm ij =>
    (cover i (mem_erase.mp im).2 j (mem_erase.mp jm).2 ij).elim (mem_erase.mp im).1 (mem_erase.mp jm).1
  have peel := remove_vertex_volume G K tk
  rw [independent_zero G _ independent] at peel
  have kv := FiveHighParts.induced_volume G K
  change (∑ i∈K,(D i).card)=2*(G.induce (K:Set V)).edgeFinset.card at kv
  change (∑ i∈K,(D i).card)=0+2*(D t).card at peel
  have dc : (D t).card=4 := by omega
  have rest := single (K.erase t) (erase_subset ..)
  rw [card_erase_of_mem tk,seven] at rest
  have add := sum_erase_add (s:=K) (fun i => (J i).card) tk
  have le : D t⊆J t := fun _ m => mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_erase.mp (mem_inter.mp m).2).2⟩
  have eq : D t=J t := eq_of_subset_of_card_le le (by omega)
  have tj : (J t).card=4 := eq ▸ dc
  have tq : ¬G.Adj t q := fun e => notMem_erase q F (mem_inter.mp (eq.symm ▸ (show q∈J t from mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,qf⟩) : q∈D t)).2
  have sub : insert t (D t)⊆K := insert_subset tk inter_subset_right
  have notSelf : t∉D t := fun m => ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).ne rfl
  obtain ⟨h,hm⟩ := (card_pos (s:=K\insert t (D t))).mp (by
    rw [card_sdiff_of_subset sub,seven,card_insert_of_notMem notSelf,dc]; decide)
  obtain ⟨hk,out⟩ := mem_sdiff.mp hm
  have ht : h≠t := fun e => out (mem_insert.mpr (Or.inl e))
  have th : ¬G.Adj t h := fun e => out (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hk⟩))
  obtain ⟨y,ym⟩ := positive h (mem_erase.mp hk).2
  have hy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
  have yq : y=q := by
    by_contra ne
    have yt := (cover h hk y (mem_erase.mpr ⟨ne,(mem_inter.mp ym).2⟩) hy).resolve_left ht
    exact th (yt ▸ hy.symm)
  exact adjacent_sevens_six_hub_independent_86 G sat.prop order mass cap uv du dv bad size t (mem_erase.mp tk).2 tj
    q (mem_erase.mpr ⟨(mem_erase.mp tk).1.symm,qf⟩) h (mem_erase.mpr ⟨ht,(mem_erase.mp hk).2⟩)
    tq th (yq ▸ hy.symm)

#print axioms adjacent_sevens_six_no_isolates_cut_86

open private uniform_small_class from BicliqueIsolates

/-- Exactly two or three residual isolates must share a single ambient
neighborhood in every remaining six-edge obstruction. -/
theorem adjacent_sevens_six_aligned_pair_isolates_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let I := F.filter fun i => G.neighborFinset i∩F=∅
    (G.induce (F:Set V)).edgeFinset.card=6 →
    (I.card=2 ∨ I.card=3) ∧ ∀ z∈I,∀ b∈I,G.neighborFinset z=G.neighborFinset b := by
  classical
  intro F I size
  let S := F\I
  have twins (z) (zm : z∈I) : ∃ b∈I,b≠z ∧ G.neighborFinset b=G.neighborFinset z := by
    obtain ⟨zf,jz⟩ := mem_filter.mp zm
    obtain ⟨b,bf,ne,eq⟩ := adjacent_sevens_six_residual_isolate_twins_86 G sat order mass cap uv du dv bad size z zf jz
    exact ⟨b,mem_filter.mpr ⟨bf,by rw [eq,jz]⟩,ne,eq⟩
  have low : 2≤I.card := by
    obtain ⟨z,zm⟩ : I.Nonempty := by
      by_contra empty
      apply bad (adjacent_sevens_six_no_isolates_cut_86 G sat order mass cap uv du dv size ?_)
      intro i im
      by_contra off
      exact empty ⟨i,mem_filter.mpr ⟨im,not_nonempty_iff_eq_empty.mp off⟩⟩
    obtain ⟨b,bm,ne,_⟩ := twins z zm
    have k := card_le_card (insert_subset bm (singleton_subset_iff.mpr zm))
    rwa [card_pair ne] at k
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have sc : S.card=8-I.card := by dsimp only [S]; rw [card_sdiff_of_subset (filter_subset ..),fc]
  have rm (i) (im : i∈S) : mask G S i=mask G F i := by
    apply Subset.antisymm (fun _ m => mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (mem_inter.mp m).2).1⟩)
    intro j jm
    obtain ⟨ji,jf⟩ := mem_inter.mp jm
    refine mem_inter.mpr ⟨ji,mem_sdiff.mpr ⟨jf,fun jI => ?_⟩⟩
    have ij := (G.mem_neighborFinset _ _).mp ji
    have m : i∈G.neighborFinset j∩F := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij.symm,(mem_sdiff.mp im).1⟩
    exact (notMem_empty i) ((mem_filter.mp jI).2 ▸ m)
  have cut := sum_subset_zero_on_sdiff (show S⊆F from sdiff_subset)
    (f:=fun i => (mask G S i).card) (g:=fun i => (mask G F i).card)
    (fun i im => by
      have ii : i∈I := by by_contra n; exact (mem_sdiff.mp im).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp im).1,n⟩)
      exact card_eq_zero.mpr (mem_filter.mp ii).2)
    (fun i im => congrArg Finset.card (rm i im))
  have sv := FiveHighParts.induced_volume G S
  have fv := FiveHighParts.induced_volume G F
  change (∑ i∈S,(mask G S i).card)=2*(G.induce (S:Set V)).edgeFinset.card at sv
  change (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card at fv
  rw [sv,fv,size] at cut
  have triangle : (G.induce (S:Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).2 (SimpleGraph.CliqueFree.cliqueFreeOn G sat.prop)
  have bound := triangle.card_edgeFinset_le
  change (G.induce (S:Set V)).edgeFinset.card≤(Fintype.card (S:Set V)^2-(Fintype.card (S:Set V)%2)^2)*(2-1)/(2*2)+(Fintype.card (S:Set V)%2).choose 2 at bound
  rw [show Fintype.card (S:Set V)=S.card from Fintype.card_coe S] at bound
  have big : 5≤S.card := by
    by_contra! small
    have table : ∀ n : Fin 5,(n.val^2-(n.val%2)^2)*(2-1)/(2*2)+(n.val%2).choose 2<6 := by decide
    have contra := table ⟨S.card,by omega⟩
    have six : (G.induce (S:Set V)).edgeFinset.card=6 := by omega
    exact (Nat.not_lt_of_ge (six ▸ bound)) contra
  have count : I.card=2 ∨ I.card=3 := by omega
  exact ⟨count,uniform_small_class I (fun i => G.neighborFinset i) count twins⟩

#print axioms adjacent_sevens_six_aligned_pair_isolates_86

namespace PairCore

/-- The two edges from vertex 5 to vertices 0 and 1 are fixed; the ten
bits index the other possible edges in lexicographic order on 0,...,4. -/
def adj (b : Fin 10 → Bool) (i j : Fin 6) : Bool :=
  match min i.val j.val,max i.val j.val with
  | 0,1 => b 0
  | 0,2 => b 1
  | 0,3 => b 2
  | 0,4 => b 3
  | 1,2 => b 4
  | 1,3 => b 5
  | 1,4 => b 6
  | 2,3 => b 7
  | 2,4 => b 8
  | 3,4 => b 9
  | 0,5 | 1,5 => true
  | _,_ => false

/-- Five labeled residual graphs on six vertices. The free edges in label order are
0: 02 03 04 12 (two leaves at a neighbor of the marked vertex);
1: 02 03 12 13 (a two-by-three biclique and an isolate);
2: 02 03 24 34 (a square with a pendant path);
3: 02 12 23 24 (two leaves opposite the marked vertex on a square);
4: 02 13 24 34 (a six-cycle). Two further isolates are omitted. -/
def shape (k : Fin 5) : Fin 6 → Fin 6 → Bool :=
  adj (fun e => (masks k).testBit e.val)
where
  masks : Fin 5 → ℕ := ![30, 54, 774, 402, 802]

private def perm : Fin 12 → Fin 6 → Fin 6 := ![
  ![0, 1, 2, 3, 4, 5],
  ![0, 1, 2, 4, 3, 5],
  ![0, 1, 3, 2, 4, 5],
  ![0, 1, 3, 4, 2, 5],
  ![0, 1, 4, 2, 3, 5],
  ![0, 1, 4, 3, 2, 5],
  ![1, 0, 2, 3, 4, 5],
  ![1, 0, 2, 4, 3, 5],
  ![1, 0, 3, 2, 4, 5],
  ![1, 0, 3, 4, 2, 5],
  ![1, 0, 4, 2, 3, 5],
  ![1, 0, 4, 3, 2, 5]]

private theorem perm_inj : ∀ p,Function.Injective (perm p) := by decide +kernel

private def deg (b : Fin 10 → Bool) (i : Fin 6) : ℕ :=
  ((Finset.univ : Finset (Fin 6)).filter (fun j => adj b i j=true)).card


-- A certificate for each ten-bit input either rejects it by a local
-- graph condition or supplies an isomorphism to a listed model.
private inductive Witness
  | volume
  | triangle (i j k : Fin 6)
  | shortEdge (i j : Fin 6)
  | leaf (i j : Fin 6)
  | model (k : Fin 5) (p : Fin 12)

private def witness : ℕ → Witness
  | 15 | 29 | 43 | 57 | 71 | 85 | 99 | 113 | 135 | 139 | 141 | 149 | 153 | 163 | 169 | 177 | 195 | 197 | 209 | 225 | 263 | 267 | 269 | 277 | 281 | 291 | 297 | 305 | 323 | 325 | 337 | 353 | 387 | 389 | 393 | 401 | 417 | 449 | 519 | 523 | 525 | 533 | 537 | 547 | 553 | 561 | 579 | 581 | 593 | 609 | 643 | 645 | 649 | 657 | 673 | 705 | 771 | 773 | 777 | 785 | 801 | 833 | 897 => .triangle 0 1 5
  | 23 | 27 | 51 | 83 | 147 | 275 | 531 => .triangle 0 1 2
  | 30 => .model 0 0
  | 39 | 45 | 53 | 101 | 165 | 293 | 549 => .triangle 0 1 3
  | 46 => .model 0 2
  | 54 => .model 1 0
  | 58 | 60 | 154 | 156 | 170 | 172 => .leaf 0 4
  | 75 | 77 | 89 | 105 | 201 | 329 | 585 => .triangle 0 1 4
  | 78 => .model 0 4
  | 86 | 92 | 278 | 284 | 326 | 332 => .leaf 0 3
  | 90 => .model 1 1
  | 102 | 106 | 550 | 554 | 582 | 586 => .leaf 0 2
  | 108 => .model 1 3
  | 114 => .model 0 6
  | 116 => .model 0 8
  | 120 => .model 0 10
  | 142 | 150 | 166 | 198 | 390 | 646 => .triangle 0 2 3
  | 178 | 180 | 184 | 240 | 432 | 688 => .triangle 1 2 3
  | 202 | 204 | 216 | 232 | 456 | 712 => .shortEdge 2 3
  | 210 | 212 | 226 | 228 => .leaf 1 4
  | 270 | 282 | 298 | 330 | 394 | 778 => .triangle 0 2 4
  | 294 | 300 | 308 | 356 | 420 | 804 => .shortEdge 2 4
  | 306 | 312 | 354 | 360 => .leaf 1 3
  | 338 | 340 | 344 | 368 | 464 | 848 => .triangle 1 2 4
  | 396 => .model 2 3
  | 402 => .model 3 0
  | 404 | 418 => .leaf 2 4
  | 408 | 450 => .leaf 2 3
  | 424 => .model 4 5
  | 452 => .model 4 3
  | 480 => .model 2 9
  | 526 | 540 | 556 | 588 | 652 | 780 => .triangle 0 3 4
  | 534 | 538 | 562 | 594 | 658 | 786 => .shortEdge 3 4
  | 564 | 568 | 596 | 600 => .leaf 1 2
  | 610 | 612 | 616 | 624 | 736 | 864 => .triangle 1 3 4
  | 650 => .model 2 1
  | 660 | 674 => .leaf 3 4
  | 664 => .model 4 4
  | 676 => .model 3 2
  | 680 | 708 => .leaf 3 2
  | 706 => .model 4 1
  | 720 => .model 2 7
  | 774 => .model 2 0
  | 788 => .model 4 2
  | 792 | 834 => .leaf 4 3
  | 802 => .model 4 0
  | 808 | 836 => .leaf 4 2
  | 816 => .model 2 6
  | 840 => .model 3 4
  | 898 | 900 | 904 | 912 | 928 | 960 => .triangle 2 3 4
  | _ => .volume

private def valid (b : Fin 10 → Bool) : Witness → Prop
  | .volume => (∑ i,deg b i)≠12
  | .triangle i j k => adj b i j=true ∧ adj b j k=true ∧ adj b i k=true
  | .shortEdge i j => i≠5 ∧ j≠5 ∧ adj b i j=true ∧ deg b i+deg b j<4
  | .leaf i j => i≠5 ∧ j≠5 ∧ adj b i j=true ∧ deg b i=3 ∧ deg b j=1
  | .model k p => ∀ i j,adj b (perm p i) (perm p j)=shape k i j

private instance (b : Fin 10 → Bool) (w : Witness) : Decidable (valid b w) := by
  cases w <;> unfold valid <;> infer_instance

private def pack (b : Fin 10 → Bool) : ℕ :=
  1*(b 0).toNat+2*(b 1).toNat+4*(b 2).toNat+8*(b 3).toNat+16*(b 4).toNat+32*(b 5).toNat+64*(b 6).toNat+128*(b 7).toNat+256*(b 8).toNat+512*(b 9).toNat

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked (a b c d : Bool) : ∀ e f g h i j : Bool,
    let v := ![a,b,c,d,e,f,g,h,i,j]
    valid v (witness (pack v)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
end PairCore

-- Enumerate the residual vertices other than two isolates, putting the marked
-- vertex last and its two neighbors first.
omit [Fintype V] in
private theorem label_core (F P : Finset V) (fc : F.card=8) (pc : P.card=2) (pf : P⊆F)
    {q z y : V} (qf : q∈F) (zf : z∈F) (yf : y∈F) (zy : z≠y)
    (qz : q≠z) (qy : q≠y) (off : q∉P ∧ z∉P ∧ y∉P) :
    ∃ f : Fin 6 ↪ V,univ.image f=F\{z,y} ∧ f 5=q ∧ P={f 0,f 1} := by
  classical
  let A := F\{z,y}
  have ac : A.card=6 := by
    change (F\{z,y}).card=6
    rw [card_sdiff_of_subset (insert_subset zf (singleton_subset_iff.mpr yf)),fc,card_pair zy]
  have qa : q∈A := mem_sdiff.mpr ⟨qf,by simp [qz,qy]⟩
  let R := A.erase q
  have pr : P⊆R := by
    intro x xm
    exact mem_erase.mpr ⟨fun e => off.1 (e ▸ xm),mem_sdiff.mpr ⟨pf xm,fun m =>
      (mem_insert.mp m).elim (fun e => off.2.1 (e ▸ xm)) (fun e => off.2.2 (mem_singleton.mp e ▸ xm))⟩⟩
  let T := R\P
  have tc : T.card=3 := by
    change (R\P).card=3
    rw [card_sdiff_of_subset pr,pc,show R.card=5 by change (A.erase q).card=5; rw [card_erase_of_mem qa,ac]]
  obtain ⟨a,b,_,pe⟩ := card_eq_two.mp pc
  obtain ⟨c,d,e,_,_,_,te⟩ := card_eq_three.mp tc
  let f : Fin 6 → V := ![a,b,c,d,e,q]
  have all' : (univ.image f)=A := by
    have join : insert q (P∪T)=A := by rw [show P∪T=R from union_sdiff_of_subset pr,insert_erase qa]
    rw [←join,pe,te,show (univ : Finset (Fin 6))={0,1,2,3,4,5} by decide]
    ext x
    simp [f,or_comm,or_left_comm]
  have inj : Function.Injective f := fun i j eq => card_image_iff.mp
    (show (univ.image f).card=univ.card by rw [all',ac]; decide) (mem_univ i) (mem_univ j) eq
  exact ⟨⟨f,inj⟩,all',rfl,pe⟩

namespace PairCore
private noncomputable def observed (f : Fin 6 → V) : Fin 10 → Bool :=
  ![decide (G.Adj (f 0) (f 1)),decide (G.Adj (f 0) (f 2)),decide (G.Adj (f 0) (f 3)),
    decide (G.Adj (f 0) (f 4)),decide (G.Adj (f 1) (f 2)),decide (G.Adj (f 1) (f 3)),
    decide (G.Adj (f 1) (f 4)),decide (G.Adj (f 2) (f 3)),decide (G.Adj (f 2) (f 4)),
    decide (G.Adj (f 3) (f 4))]

omit [Fintype V] in
private theorem observed_adj (f : Fin 6 → V) (root : ∀ j,G.Adj (f 5) (f j) ↔ j=0 ∨ j=1)
    (i j : Fin 6) : adj (observed G f) i j=true ↔ G.Adj (f i) (f j) := by
  fin_cases i <;> fin_cases j <;>
    simp [adj,observed,root,show ∀ k,G.Adj (f k) (f 5) ↔ k=0 ∨ k=1 from fun k => (G.adj_comm _ _).trans (root k)] <;>
    exact G.adj_comm _ _

private theorem perm_five : ∀ p,perm p 5=5 := by decide

end PairCore

/-- Removing two ambient-twin residual isolates leaves one of five labeled
six-vertex graphs. Label 5 is the unique residual vertex of ambient degree seven. -/
theorem adjacent_sevens_six_five_pair_shapes_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 →
    ∃ z∈F,∃ y∈F,z≠y ∧ G.neighborFinset z∩F=∅ ∧ G.neighborFinset z=G.neighborFinset y ∧
    ∃ k : Fin 5,∃ f : Fin 6 ↪ V,univ.image f=F\{z,y} ∧ G.degree (f 5)=7 ∧
      ∀ i j,G.Adj (f i) (f j) ↔ PairCore.shape k i j=true := by
  classical
  intro F size
  let J := mask G F
  let I := F.filter fun i => J i=∅
  obtain ⟨q,qf,dq,reg,two,_,_⟩ := adjacent_sevens_six_marked_pair_86 G sat order mass cap uv du dv bad size
  change (J q).card=2 at two
  obtain ⟨count,allSame⟩ := adjacent_sevens_six_aligned_pair_isolates_86 G sat order mass cap uv du dv bad size
  change I.card=2 ∨ I.card=3 at count
  obtain ⟨z,zm⟩ := card_pos.mp (by omega : 0<I.card)
  obtain ⟨y,ym,yz⟩ := exists_mem_ne (s:=I) (by omega) z
  obtain ⟨zf,jz⟩ := mem_filter.mp zm
  obtain ⟨yf,jy⟩ := mem_filter.mp ym
  have hit {x t : V} (e : G.Adj x t) (tf : t∈F) : t∈J x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,tf⟩
  have edge {x t : V} (m : t∈J x) : G.Adj x t := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
  have off (x) (iso : J x=∅) (i) (im : i∈F) (ix : G.Adj i x) : False := (notMem_empty i) (iso ▸ hit ix.symm im)
  have ne (x) (iso : J x=∅) : q≠x := by intro e; have h := e.symm ▸ iso; change J q=∅ at h; rw [h,card_empty] at two; contradiction
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  obtain ⟨f,range,atQ,heads⟩ := label_core F (J q) frame.1 two inter_subset_right qf zf yf yz.symm
    (ne z jz) (ne y jy) ⟨fun n => (edge n).ne rfl,fun n => off z jz q qf (edge n),fun n => off y jy q qf (edge n)⟩
  let A := F\{z,y}
  change univ.image f=A at range
  have loc (i : Fin 6) : f i∈A := range ▸ mem_image_of_mem f (mem_univ i)
  have inF (i : Fin 6) : f i∈F := (mem_sdiff.mp (loc i)).1
  have root (j : Fin 6) : G.Adj (f 5) (f j) ↔ j=0 ∨ j=1 := by
    rw [atQ]
    constructor
    · intro qj
      have m : f j∈{f 0,f 1} := heads ▸ hit qj (inF j)
      simpa using m
    · rintro (rfl|rfl)
      · exact edge (heads.symm ▸ mem_insert_self ..)
      · exact edge (heads.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  let b := PairCore.observed G f
  have reads (i j : Fin 6) : PairCore.adj b i j=true ↔ G.Adj (f i) (f j) := PairCore.observed_adj G f root i j
  have d (i : Fin 6) : PairCore.deg b i=(J (f i)).card := by
    let R := (univ : Finset (Fin 6)).filter fun j => PairCore.adj b i j=true
    have mapped : R.image f=J (f i) := by
      ext x
      constructor
      · intro m
        obtain ⟨j,jm,rfl⟩ := mem_image.mp m
        exact hit ((reads i j).mp (mem_filter.mp jm).2) (inF j)
      · intro xm
        have xa : x∈A := mem_sdiff.mpr ⟨(mem_inter.mp xm).2,fun n => (mem_insert.mp n).elim
          (fun e => off z jz (f i) (inF i) (e ▸ edge xm))
          (fun e => off y jy (f i) (inF i) (mem_singleton.mp e ▸ edge xm))⟩
        obtain ⟨j,_,rfl⟩ := mem_image.mp (range.symm ▸ xa : x∈univ.image f)
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(reads i j).mpr (edge xm)⟩,rfl⟩
    change R.card=_
    rw [←mapped,card_image_of_injective _ f.injective]
  have vol := FiveHighParts.induced_volume G F
  change (∑ x∈F,(J x).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  have noextra := sum_subset (show A⊆F from sdiff_subset) (f:=fun i => (J i).card) (by
    intro i im out
    have pin : i∈({z,y}:Finset V) := by by_contra n; exact out (mem_sdiff.mpr ⟨im,n⟩)
    rcases mem_insert.mp pin with e|e
    · rw [e,jz,card_empty]
    · rw [mem_singleton.mp e,jy,card_empty])
  have total : (∑ i,PairCore.deg b i)=12 := by
    rw [←range,sum_image (f.injective.injOn)] at noextra
    simp only [d]
    omega
  have full (i : Fin 6) (iq : i≠5) : G.degree (f i)=8 := reg _ (inF i) (fun e => iq (f.injective (e.trans atQ.symm)))
  have dz := reg z zf (ne z jz).symm
  have cert : PairCore.valid b (PairCore.witness (PairCore.pack b)) :=
    PairCore.checked _ _ _ _ _ _ _ _ _ _
  generalize he : PairCore.witness (PairCore.pack b)=w at cert
  cases w with
  | volume => exact False.elim (cert total)
  | triangle i j k =>
    obtain ⟨ij,jk,ik⟩ := cert
    exact False.elim (neighbor_independent G sat.prop (f i) (f j) (f k)
      ((G.mem_neighborFinset _ _).mpr ((reads i j).mp ij)) ((G.mem_neighborFinset _ _).mpr ((reads i k).mp ik)) ((reads j k).mp jk))
  | shortEdge i j =>
    obtain ⟨iq,jq,ij,small⟩ := cert
    have slot := frame.2.2.2.2 _ (inF i) _ (inF j) ((reads i j).mp ij)
    change 4≤(J (f i)).card+(8-G.degree (f i))+((J (f j)).card+(8-G.degree (f j))) at slot
    rw [full i iq,full j jq,←d i,←d j] at slot
    omega
  | leaf i j =>
    obtain ⟨iq,jq,ij,di,dj⟩ := cert
    have three : (J (f i)).card=3 := (d i).symm.trans di
    have leaf : J (f j)={f i} := Eq.symm (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (hit ((reads i j).mp ij).symm (inF i))) (by rw [←d j,dj,card_singleton]))
    exact False.elim (bad (adjacent_sevens_six_full_leaf_isolate_cut_86 G sat order mass cap uv du dv size
      _ (inF i) (full i iq) three _ (inF j) (full j jq) leaf z zf dz jz))
  | model k p =>
    let g : Fin 6 ↪ V := ⟨fun i => f (PairCore.perm p i),f.injective.comp (PairCore.perm_inj p)⟩
    refine ⟨z,zf,y,yf,yz.symm,jz,allSame _ zm _ ym,k,g,?_,?_,?_⟩
    · change univ.image g=A
      rw [←range]
      ext x
      simp only [mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨i,rfl⟩; exact ⟨PairCore.perm p i,rfl⟩
      · rintro ⟨i,rfl⟩
        obtain ⟨j,e⟩ := (Finite.surjective_of_injective (PairCore.perm_inj p)) i
        exact ⟨j,congrArg f e⟩
    · change G.degree (f (PairCore.perm p 5))=7
      rw [PairCore.perm_five,atQ,dq]
    · intro i j
      change G.Adj (f (PairCore.perm p i)) (f (PairCore.perm p j)) ↔ _
      rw [←reads,cert i j]

#print axioms adjacent_sevens_six_five_pair_shapes_86

end Erdos23AdjacentNine
