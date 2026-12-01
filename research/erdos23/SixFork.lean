import SixMatching

/-! The six-edge residual with two nonadjacent covering vertices of degrees four and two. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_disjoint mask_add Independent neighbor_independent residual_edge_frame
  internal_sum split_row_coloring independent_zero from AdjacentNine
open private FiveHighParts.induced_volume from AdjacentNine
open private central_row from FiveCenters
open private cover_volume from SixStars
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- An independent eight-set in the center forces a vertex of central degree at least four.
private theorem central_high (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F:Set V)).edgeFinset.card=6 → (∀ i∈F,G.degree i=8) →
    ∀ I⊆C,I.card=8 → Independent G I → ∃ i∈C,4≤(mask G C i).card := by
  classical
  intro F C size full I sub eight free
  let N := G.neighborFinset u∪G.neighborFinset v
  let R : Finset V := {u,v}
  obtain ⟨fc,cc,_,row,_⟩ := residual_edge_frame G ht order cap uv du dv
  change F.card=8 at fc; change C.card=12 at cc
  have rs : R⊆N := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have sep : Disjoint R C := disjoint_left.mpr fun _ rm cm => (mem_sdiff.mp cm).2 rm
  have tot := G.sum_degrees_eq_twice_card_edges
  rw [mass,←sum_add_sum_compl N,←show R∪C=N from union_sdiff_of_subset rs,sum_union sep,show R∪C=N from union_sdiff_of_subset rs] at tot
  have root : (∑ i∈R,G.degree i)=14 := by change (∑ i∈({u,v}:Finset V),G.degree i)=14; rw [sum_pair uv.ne,du,dv]
  have fs := sum_congr (s₁:=F) rfl full
  change (∑ i∈F,G.degree i)=(∑ _i∈F,8) at fs
  rw [sum_const,fc,Nat.nsmul_eq_mul] at fs
  change (∑ i∈R,G.degree i)+(∑ i∈C,G.degree i)+(∑ i∈F,G.degree i)=2*86 at tot
  rw [root,fs] at tot
  have sums := sum_congr (s₁:=F) rfl (fun i im => show (mask G C i).card+(mask G F i).card=8 by
    have k := row i im; change (mask G C i).card+((mask G F i).card+(8-G.degree i))=8 at k
    simpa [full i im] using k)
  have volF := FiveHighParts.induced_volume G F
  change (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card at volF
  rw [sum_add_distrib,sum_const,fc,Nat.nsmul_eq_mul,volF,size] at sums
  have scan := sum_congr (s₁:=C) rfl (fun i im => central_row G ht uv i im)
  change (∑ i∈C,(1+(mask G C i).card+(mask G F i).card))=∑ i∈C,G.degree i at scan
  have volC := FiveHighParts.induced_volume G C
  change (∑ i∈C,(mask G C i).card)=2*(G.induce (C:Set V)).edgeFinset.card at volC
  rw [sum_add_distrib,sum_add_distrib,sum_const,cc,Nat.nsmul_eq_mul,internal_sum G C F,volC] at scan
  have vol := cover_volume G C (C\I) sdiff_subset (fun i im j jm ij => by
    by_cases h : i∈I
    · exact Or.inr (mem_sdiff.mpr ⟨jm,fun jI => free i h j jI ij⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨im,h⟩))
  by_contra! low
  have lim := sum_le_sum (s:=C\I) (fun i im => show (mask G C i).card≤3 from Nat.le_of_lt_succ (low i (mem_sdiff.mp im).1))
  rw [sum_const,card_sdiff_of_subset sub,cc,eight,Nat.nsmul_eq_mul] at lim
  omega

-- A root whose six central neighbors split 3+3 would force the other root
-- to split 3+3 too. All four cells then have size three, and every central
-- vertex has its central neighbors in a single cell.
private theorem skew_root (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v) (du : G.degree u=7)
    (A B : Finset V) (ac : A.card=6) (bc : B.card=6) (ab : Disjoint A B)
    (ia : Independent G A) (ib : Independent G B)
    (split : A∪B=(G.neighborFinset u∪G.neighborFinset v)\{u,v})
    (hi : ∃ i∈A∪B,4≤(mask G (A∪B) i).card) :
    min (mask G A u).card (mask G B u).card≤2 := by
  classical
  let C := A∪B
  have nc (x) (xm : x∈C) : G.Adj u x ∨ G.Adj v x := by
    change x∈A∪B at xm
    exact (mem_union.mp (mem_sdiff.mp (split ▸ xm)).1).imp ((G.mem_neighborFinset _ _).mp) ((G.mem_neighborFinset _ _).mp)
  have uc : mask G C u=(G.neighborFinset u).erase v := by
    ext x
    simp only [C,split,mask,mem_inter,mem_sdiff,mem_union,mem_insert,mem_singleton,mem_erase]
    have n : u∉G.neighborFinset u := by simp
    grind
  have tally := mask_add G u A B ab
  change mask G C u = _ at uc
  change (mask G C u).card=_ at tally
  rw [uc,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv),G.card_neighborFinset_eq_degree,du] at tally
  by_contra! bad
  have a : (mask G A u).card=3 := by omega
  have b : (mask G B u).card=3 := by omega
  have cells (T : Finset V) (ts : T⊆C) (tc : T.card=6) (three : (mask G T u).card=3) : (mask G T v).card=3 := by
    have union : mask G T u∪mask G T v=T := Subset.antisymm (union_subset inter_subset_right inter_subset_right)
      (fun x xm => (nc x (ts xm)).elim (fun ux => mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ux,xm⟩))
        (fun vx => mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr vx,xm⟩)))
    have z := card_union_of_disjoint (mask_disjoint G ht T uv)
    rw [union,tc,three] at z; omega
  have av := cells A subset_union_left ac a
  have bv := cells B subset_union_right bc b
  obtain ⟨i,im,k⟩ := hi
  have confined (P Q : Finset V) (p : P∪Q=C) (ip : Independent G P) (iP : i∈P)
      (r l : V) (ri : G.Adj r i) (roots : ∀ x∈C,G.Adj r x ∨ G.Adj l x) : mask G C i⊆mask G Q l := by
    intro x xm
    obtain ⟨nx,xc⟩ := mem_inter.mp xm
    have ix := (G.mem_neighborFinset _ _).mp nx
    have xq := (mem_union.mp (p.symm ▸ xc)).resolve_left (fun xp => ip i iP x xp ix)
    have lx := (roots x xc).resolve_left (fun rx => neighbor_independent G ht r i x ((G.mem_neighborFinset _ _).mpr ri) ((G.mem_neighborFinset _ _).mpr rx) ix)
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr lx,xq⟩
  have rev (x) (xm : x∈C) := (nc x xm).symm
  have pc : B∪A=C := union_comm ..
  rcases mem_union.mp im with h|h <;> rcases nc i im with r|r
  · have := card_le_card (confined A B rfl ia h u v r nc); change 4≤(mask G C i).card at k; omega
  · have := card_le_card (confined A B rfl ia h v u r rev); change 4≤(mask G C i).card at k; omega
  · have := card_le_card (confined B A pc ib h u v r nc); change 4≤(mask G C i).card at k; omega
  · have := card_le_card (confined B A pc ib h v u r rev); change 4≤(mask G C i).card at k; omega

/-- Six residual edges covered by nonadjacent vertices of degrees four and two.
The two neighbors of the smaller center are shared with the larger one. -/
theorem adjacent_sevens_six_four_two_cut_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun i => G.neighborFinset i∩F
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ i∈F,(8-G.degree i))=0 →
    ∀ s∈F,∀ t∈F,s≠t → ¬G.Adj s t → (J s).card=4 → (J t).card=2 → J t⊆J s →
    (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F J size df s sf t tf ne st ds dt incl cover
  let N := G.neighborFinset
  let C := (N u∪N v)\{u,v}
  let W := mask G C
  obtain ⟨fc,cc,parts,row,_⟩ := residual_edge_frame G ht order cap uv du dv
  change F.card=8 at fc; change C.card=12 at cc
  change ∀ i∈F,W i∪J i=N i at parts
  have full (i) (im : i∈F) : G.degree i=8 := by
    have h := (sum_eq_zero_iff.mp df) i im; have := cap i; omega
  have rows (i) (im : i∈F) : (W i).card+(J i).card=8 := by
    have h := row i im; change (W i).card+((J i).card+(8-G.degree i))=8 at h
    simpa only [full i im,Nat.sub_self,add_zero] using h
  obtain ⟨q,qm⟩ := card_pos.mp (show 0<(J t).card by omega)
  have qf := (mem_inter.mp qm).2
  have tq := (G.mem_neighborFinset _ _).mp (mem_inter.mp qm).1
  have sq := (G.mem_neighborFinset _ _).mp (mem_inter.mp (incl qm)).1
  have jq : J q={s,t} := by
    apply Subset.antisymm
    · intro i im
      have h := cover q qf i (mem_inter.mp im).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
      simpa only [mem_insert,mem_singleton] using (h.resolve_left sq.ne.symm).resolve_left tq.ne.symm
    · exact insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sq.symm,sf⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tq.symm,tf⟩))
  let A := W t
  let B := W q
  have ac : A.card=6 := by have := rows t tf; change (W t).card=6; omega
  have bc : B.card=6 := by have k := rows q qf; rw [jq,card_pair ne] at k; change (W q).card=6; omega
  have ab : Disjoint A B := mask_disjoint G ht C tq
  have split : A∪B=C := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    change C.card≤(A∪B).card
    rw [cc,card_union_of_disjoint ab,ac,bc]
  have sub : W s⊆A := fun i im => (mem_union.mp (split.symm ▸ (mem_inter.mp im).2)).resolve_right
    (fun bm => disjoint_left.mp (mask_disjoint G ht C sq) im bm)
  have ws : (W s).card=4 := by have := rows s sf; omega
  let R : Finset V := {s,t}
  have rc : R.card=2 := card_pair ne
  have jsR : Disjoint R (J s) := disjoint_left.mpr fun i im jm => by
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
    rcases mem_insert.mp im with h|h
    · exact e.ne (h.symm)
    · exact st ((mem_singleton.mp h) ▸ e)
  let I := F\(R∪J s)
  have ic : I.card=2 := by
    change (F\(R∪J s)).card=2
    rw [card_sdiff_of_subset (union_subset (insert_subset sf (singleton_subset_iff.mpr tf)) inter_subset_right),fc,card_union_of_disjoint jsR,rc,ds]
  obtain ⟨z,zm⟩ := card_pos.mp (show 0<I.card by omega)
  obtain ⟨zf,zoff⟩ := mem_sdiff.mp zm
  have isolated : J z=∅ := eq_empty_iff_forall_notMem.mpr fun i im => by
    have zi := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
    have h := cover z zf i (mem_inter.mp im).2 zi
    have zs : z≠s := fun e => zoff (mem_union_left _ (e ▸ mem_insert_self _ _))
    have zt : z≠t := fun e => zoff (mem_union_left _ (e ▸ mem_insert_of_mem (mem_singleton_self t)))
    rcases (h.resolve_left zs).resolve_left zt with e|e
    · exact zoff (mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (e ▸ zi.symm),zf⟩))
    · exact zoff (mem_union_right _ (incl (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (e ▸ zi.symm),zf⟩)))
  have eight := rows z zf
  rw [isolated,card_empty,add_zero] at eight
  have ind (x) : Independent G (N x) := fun i im j jm => neighbor_independent G ht x i j im jm
  have iw (x) : Independent G (W x) := fun i im j jm => ind x i (mem_inter.mp im).1 j (mem_inter.mp jm).1
  have high := central_high G ht order mass cap uv du dv size full (W z) inter_subset_right eight (iw z)
  have skew := skew_root G ht uv du A B ac bc ab (iw t) (iw q) split (split.symm ▸ high)
  let P := N t
  let Q := N q
  let L := J s\J t
  let S := insert u L
  have pq : Disjoint P Q := by simpa [P,Q,N,mask] using mask_disjoint G ht univ tq
  have lsub : L⊆F := fun _ im => (mem_inter.mp (mem_sdiff.mp im).1).2
  have lc : L.card=2 := by change (J s\J t).card=2; rw [card_sdiff_of_subset incl,ds,dt]
  have noU (i) (im : i∈F) : ¬G.Adj u i := fun e => mem_compl.mp im (mem_union_left _ ((G.mem_neighborFinset _ _).mpr e))
  have noV (i) (im : i∈F) : ¬G.Adj v i := fun e => mem_compl.mp im (mem_union_right _ ((G.mem_neighborFinset _ _).mpr e))
  have roots {r : V} (no : ∀ i∈F,¬G.Adj r i) : r∉P∪Q := by
    intro m
    exact (mem_union.mp m).elim (fun p => no t tf ((G.mem_neighborFinset _ _).mp p).symm) (fun p => no q qf ((G.mem_neighborFinset _ _).mp p).symm)
  have uL : u∉L := fun h => noV u (lsub h) uv.symm
  have sc : S.card=3 := by change (insert u L).card=3; rw [card_insert_of_notMem uL,lc]
  have ll (i) (im : i∈L) : i∈N s := (mem_inter.mp (mem_sdiff.mp im).1).1
  have sepL : Disjoint (P∪Q) L := disjoint_left.mpr fun i im lm => (mem_union.mp im).elim
    (fun h => (mem_sdiff.mp lm).2 (mem_inter.mpr ⟨h,lsub lm⟩))
    (fun h => ind s q (mem_inter.mp (incl qm)).1 i (ll i lm) ((G.mem_neighborFinset _ _).mp h))
  have sep : Disjoint (P∪Q) S := disjoint_left.mpr fun i im sm => (mem_insert.mp sm).elim
    (fun e => roots noU (e ▸ im)) (fun lm => disjoint_left.mp sepL im lm)
  have isS : Independent G S := by
    intro i im j jm ij
    rcases mem_insert.mp im with h|h <;> rcases mem_insert.mp jm with k|k
    · exact ij.ne (h.trans k.symm)
    · exact noU j (lsub k) (h ▸ ij)
    · exact noU i (lsub h) (k ▸ ij.symm)
    · exact ind s i (ll i h) j (ll j k) ij
  let cost (i : V) := min (mask G P i).card (mask G Q i).card
  have clip (x) (xf : x∈F) : mask G (N x) u=mask G (W x) u := by
    ext i
    simp only [mask,mem_inter]
    constructor
    · rintro ⟨ui,xi⟩
      have flag := mem_union.mp ((parts x xf).symm ▸ xi)
      exact ⟨ui,flag.resolve_right (fun j => noU i (mem_inter.mp j).2 ((G.mem_neighborFinset _ _).mp ui))⟩
    · exact fun h => ⟨h.1,(mem_inter.mp h.2).1⟩
  have cheap : cost u≤2 := by
    change min (mask G (N t) u).card (mask G (N q) u).card≤2
    rwa [clip t tf,clip q qf]
  have leaf (i) (im : i∈L) : cost i≤2 := by
    have attach : mask G P i⊆A\W s := by
      intro j jm
      have ij := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
      have tj := (mem_inter.mp jm).2
      have inA : j∈A := (mem_union.mp ((parts t tf).symm ▸ tj)).resolve_right
        (fun jt => ind s i (ll i im) j (mem_inter.mp (incl jt)).1 ij)
      exact mem_sdiff.mpr ⟨inA,fun sj => ind s i (ll i im) j (mem_inter.mp sj).1 ij⟩
    exact (min_le_left ..).trans ((card_le_card attach).trans_eq (by rw [card_sdiff_of_subset sub,ac,ws]))
  have low := sum_le_sum (s:=L) leaf
  rw [sum_const,lc,Nat.nsmul_eq_mul] at low
  obtain ⟨c,hc⟩ := split_row_coloring G P Q S pq sep (ind t) isS
  rw [independent_zero G Q (ind q)] at hc
  change lossOn G ((P∪Q)∪S) c=0+2*∑ i∈insert u L,cost i at hc
  rw [sum_insert uL] at hc
  let T := (P∪Q)∪S
  have tc : T.card=19 := by
    change ((P∪Q)∪S).card=19
    rw [card_union_of_disjoint sep,card_union_of_disjoint pq,sc]
    change G.degree t+G.degree q+3=19
    rw [full t tf,full q qf]
  have free : Tᶜ.card=3 := by rw [card_compl,order,tc]
  have vm : v∈Tᶜ := mem_compl.mpr fun h => (mem_union.mp h).elim (roots noV)
    (fun k => (mem_insert.mp k).elim uv.ne.symm (fun lm => noU v (lsub lm) uv))
  let charge (i : V) := 2*(G.degree i/2)
  have extra := sum_le_sum (s:=Tᶜ.erase v) (fun i _ => show charge i≤8 from by have := cap i; dsimp [charge]; omega)
  rw [sum_const,card_erase_of_mem vm,free,Nat.nsmul_eq_mul] at extra
  have rest := sum_erase_add (s:=Tᶜ) charge vm
  have dc : charge v=6 := by simp [charge,dv]
  obtain ⟨d,k⟩ := extend_cut G T Tᶜ c disjoint_compl_right
  rw [union_compl] at k
  change lossOn G univ d≤lossOn G ((P∪Q)∪S) c+∑ i∈Tᶜ,charge i at k
  exact ⟨d,by omega⟩

#print axioms adjacent_sevens_six_four_two_cut_86

/-- At residual deficit zero the six-edge case now requires either two
nonadjacent degree-three centers or adjacent centers of degrees four and three. -/
theorem adjacent_sevens_six_full_centers_left_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun i => G.neighborFinset i∩F
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ i∈F,(8-G.degree i))=0 →
    ∃ s∈F,∃ t∈F,s≠t ∧
      ((¬G.Adj s t ∧ (J s).card=3 ∧ (J t).card=3) ∨
       (G.Adj s t ∧ (J s).card=4 ∧ (J t).card=3)) ∧
      ∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t := by
  classical
  intro F J size df
  obtain ⟨s,sf,t,tf,ne,lo,hs,ht',d,sub,cover⟩ := adjacent_sevens_six_full_centers_86 G ht order mass cap uv du dv bad size df
  change 3≤(J s).card at lo; change (J s).card≤4 at hs; change (J t).card≤4 at ht'
  change (J s).card+(J t).card=6+(if G.Adj s t then 1 else 0) at d
  by_cases st : G.Adj s t
  · rw [if_pos st] at d
    by_cases four : (J s).card=4
    · exact ⟨s,sf,t,tf,ne,Or.inr ⟨st,four,by omega⟩,cover⟩
    · refine ⟨t,tf,s,sf,ne.symm,Or.inr ⟨st.symm,by omega,by omega⟩,?_⟩
      intro i im j jm ij
      have := cover i im j jm ij
      tauto
  · rw [if_neg st] at d
    have no : (J t).card≠2 := by
      intro two
      exact bad (adjacent_sevens_six_four_two_cut_86 G ht order mass cap uv du dv size df
        s sf t tf ne st (show (J s).card=4 by omega) two (sub two) cover)
    exact ⟨s,sf,t,tf,ne,Or.inl ⟨st,by omega,by omega⟩,cover⟩

#print axioms adjacent_sevens_six_full_centers_left_86
end Erdos23AdjacentNine
