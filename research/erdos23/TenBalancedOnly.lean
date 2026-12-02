import TenUnbalanced
/-! Ten-edge residuals with a three-by-five bipartition. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.TenUnbalanced
open ElevenUnbalanced (raw)
open private ElevenUnbalanced.scan ElevenUnbalanced.entry from ElevenUnbalancedModels
open private ElevenUnbalanced.number ElevenUnbalanced.mass_identity from ElevenUnbalanced
open private ElevenBipartite.pop ElevenBipartite.measure from ElevenBipartite
open private residual_edge_frame from AdjacentNine

open private model room gap markerEdges pinInj room_eq row_bound entry same_audit scan1 scan7 scan9 scan10 scan13 from TenUnbalanced
private theorem scan (m : Fin 14) (i j : Fin 6) :
    ElevenPathBounds.auditWith true (entry m) (i.val+1) (j.val+1)=true := by
  fin_cases m
  · exact (same_audit (entry 0) (ElevenUnbalanced.entry 0) rfl rfl (i.val+1) (j.val+1)).trans
      (ElevenUnbalanced.scan 0 i j)
  · exact scan1 i j
  · exact (same_audit (entry 2) (ElevenUnbalanced.entry 1) rfl rfl (i.val+1) (j.val+1)).trans
      (ElevenUnbalanced.scan 1 i j)
  · exact (same_audit (entry 3) (ElevenUnbalanced.entry 5) rfl rfl (i.val+1) (j.val+1)).trans
      (ElevenUnbalanced.scan 5 i j)
  · exact (same_audit (entry 4) (ElevenUnbalanced.entry 2) rfl rfl (i.val+1) (j.val+1)).trans
      (ElevenUnbalanced.scan 2 i j)
  · exact (same_audit (entry 5) (ElevenUnbalanced.entry 3) rfl rfl (i.val+1) (j.val+1)).trans
      (ElevenUnbalanced.scan 3 i j)
  · exact (same_audit (entry 6) (ElevenUnbalanced.entry 4) rfl rfl (i.val+1) (j.val+1)).trans
      (ElevenUnbalanced.scan 4 i j)
  · exact scan7 i j
  · exact (same_audit (entry 8) (ElevenUnbalanced.entry 5) rfl rfl (i.val+1) (j.val+1)).trans
      (ElevenUnbalanced.scan 5 i j)
  · exact scan9 i j
  · exact scan10 i j
  · exact (same_audit (entry 11) (ElevenUnbalanced.entry 8) rfl rfl (i.val+1) (j.val+1)).trans
      (ElevenUnbalanced.scan 8 i j)
  · exact (same_audit (entry 12) (ElevenUnbalanced.entry 9) rfl rfl (i.val+1) (j.val+1)).trans
      (ElevenUnbalanced.scan 9 i j)
  · exact scan13 i j

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private def encode (a b c d e : Fin 8) := (((a.val*8+b.val)*8+c.val)*8+d.val)*8+e.val

-- For each sorted column list of weight ten, give its model and the
-- permutation taking that model to the original numbering.
private def certificate : ℕ → Fin 18 × (Fin 8 → Fin 8)
  | 1023 => (0,![0,1,2,3,4,5,6,7])
  | 1535 => (0,![1,0,2,3,4,5,6,7])
  | 1791 => (1,![0,1,2,3,4,5,6,7])
  | 1919 => (2,![0,1,2,3,4,5,6,7])
  | 1983 => (2,![1,0,2,3,4,5,6,7])
  | 2559 => (0,![2,0,1,3,4,5,6,7])
  | 2943 => (1,![0,2,1,3,4,5,6,7])
  | 3007 => (2,![2,0,1,3,4,5,6,7])
  | 3519 => (1,![1,2,0,3,4,5,6,7])
  | 4863 => (4,![0,1,2,3,4,5,6,7])
  | 4991 => (4,![0,2,1,3,4,5,6,7])
  | 5055 => (5,![0,1,2,3,4,5,6,7])
  | 5375 => (6,![0,1,2,3,4,5,6,7])
  | 5503 => (7,![0,1,2,3,4,5,6,7])
  | 5567 => (7,![1,0,2,4,3,5,6,7])
  | 5855 => (8,![0,1,2,3,4,5,6,7])
  | 5871 => (9,![0,1,2,3,4,5,6,7])
  | 5879 => (10,![0,1,2,3,4,5,6,7])
  | 5951 => (7,![0,2,1,3,5,4,6,7])
  | 5999 => (9,![0,2,1,3,5,6,4,7])
  | 6007 => (11,![0,1,2,3,4,5,6,7])
  | 6071 => (12,![0,1,2,3,4,5,6,7])
  | 6527 => (6,![0,2,1,3,4,5,6,7])
  | 6591 => (7,![2,0,1,4,3,5,6,7])
  | 7023 => (8,![0,2,1,3,4,5,6,7])
  | 7031 => (10,![0,2,1,3,4,5,6,7])
  | 7095 => (12,![0,2,1,3,4,5,6,7])
  | 7607 => (13,![0,1,2,3,4,5,6,7])
  | 9471 => (4,![1,0,2,3,4,5,6,7])
  | 9599 => (5,![1,0,2,3,4,5,6,7])
  | 9663 => (4,![1,2,0,3,4,5,6,7])
  | 9951 => (8,![1,0,2,3,4,5,6,7])
  | 9967 => (10,![1,0,2,3,4,5,6,7])
  | 9975 => (9,![1,0,2,3,4,5,6,7])
  | 10047 => (7,![1,2,0,3,5,4,6,7])
  | 10095 => (12,![1,0,2,3,4,5,6,7])
  | 10103 => (11,![1,0,2,3,4,6,5,7])
  | 10167 => (9,![1,2,0,3,5,6,4,7])
  | 10623 => (7,![2,1,0,4,3,5,6,7])
  | 10687 => (6,![1,2,0,3,4,5,6,7])
  | 11119 => (13,![1,0,2,3,4,5,6,7])
  | 11127 => (12,![1,2,0,3,6,4,5,7])
  | 11191 => (10,![1,2,0,3,5,6,4,7])
  | 11703 => (8,![1,2,0,3,4,5,6,7])
  | 14043 => (3,![0,1,2,3,4,5,6,7])
  | 14045 => (14,![0,1,2,3,4,5,6,7])
  | 14046 => (14,![1,0,2,3,4,5,6,7])
  | 14055 => (13,![2,0,1,6,3,4,5,7])
  | 14061 => (15,![0,1,2,3,4,5,6,7])
  | 14062 => (16,![0,1,2,3,4,5,6,7])
  | 14070 => (15,![1,0,2,3,4,5,6,7])
  | 14127 => (12,![2,0,1,5,6,3,4,7])
  | 14135 => (12,![2,1,0,5,6,3,4,7])
  | 14189 => (15,![0,2,1,5,6,7,3,4])
  | 14190 => (17,![0,1,2,3,4,5,6,7])
  | 14198 => (17,![1,0,2,3,4,6,7,5])
  | 14262 => (15,![1,2,0,5,6,7,3,4])
  | 14655 => (5,![2,0,1,4,5,3,6,7])
  | 14703 => (10,![2,0,1,4,5,6,3,7])
  | 14711 => (11,![2,0,1,4,5,6,3,7])
  | 14775 => (10,![2,1,0,4,5,6,3,7])
  | 15213 => (14,![0,2,1,4,5,6,7,3])
  | 15214 => (16,![0,2,1,4,5,6,3,7])
  | 15222 => (17,![2,0,1,4,5,6,7,3])
  | 15286 => (16,![1,2,0,5,6,7,3,4])
  | 15798 => (14,![1,2,0,4,5,6,7,3])
  | 18815 => (4,![2,0,1,3,4,5,6,7])
  | 18879 => (4,![2,1,0,3,4,5,6,7])
  | 19311 => (8,![2,0,1,3,4,5,6,7])
  | 19319 => (9,![2,0,1,3,4,5,6,7])
  | 19383 => (9,![2,1,0,3,5,6,4,7])
  | 19895 => (8,![2,1,0,3,4,5,6,7])
  | 23405 => (3,![0,2,1,3,4,5,6,7])
  | 23406 => (14,![2,0,1,3,4,5,6,7])
  | 23414 => (15,![2,0,1,3,4,5,6,7])
  | 23478 => (15,![2,1,0,5,6,7,3,4])
  | 23990 => (14,![2,1,0,4,5,6,7,3])
  | 28086 => (3,![1,2,0,3,4,5,6,7])
  | _ => (0,id)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem atlas : ∀ a b c d e : Fin 8,a≤b → b≤c → c≤d → d≤e →
    ElevenBipartite.pop a+ElevenBipartite.pop b+ElevenBipartite.pop c+ElevenBipartite.pop d+ElevenBipartite.pop e=10 →
    let w := certificate (encode a b c d e)
    Function.Injective w.2 ∧ ∀ i j,raw (columns w.1) i j=raw ![a,b,c,d,e] (w.2 i) (w.2 j) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

/-- A ten-edge residual with a three-by-five bipartition is either an
isolated vertex together with a 3-by-4 biclique missing two edges,
or an isolated vertex together with a 2-by-5 biclique. -/
theorem adjacent_sevens_ten_three_five_shapes_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=10 →
    ∀ P⊆F,P.card=3 → (∀ i∈P,∀ j∈P,¬G.Adj i j) →
      (∀ i∈F\P,∀ j∈F\P,¬G.Adj i j) →
      ∃ (m : Fin 4) (e : Fin 8 ≃ ↥F),∀ i j,G.Adj (e i).1 (e j).1 ↔ raw (columns (m.castLE (by decide))) i j=true := by
  classical
  intro F size P sub three pf qf
  have fc := (residual_edge_frame G sat.prop order cap uv du dv).1
  obtain ⟨r,e,ranked,rel⟩ := ElevenUnbalanced.number G F P sub fc three pf qf
  have count := ElevenBipartite.measure G F e (raw r) rel
  rw [size,ElevenUnbalanced.mass_identity] at count
  have vec : ![r 0,r 1,r 2,r 3,r 4]=r := by funext i; fin_cases i <;> rfl
  have ⟨inj,links⟩ := atlas (r 0) (r 1) (r 2) (r 3) (r 4)
    (ranked (by decide)) (ranked (by decide)) (ranked (by decide)) (ranked (by decide)) (by omega)
  rw [vec] at links
  let w := certificate (encode (r 0) (r 1) (r 2) (r 3) (r 4))
  let perm := Equiv.ofBijective w.2 ⟨inj,Finite.surjective_of_injective inj⟩
  have adj (i j) : G.Adj ((perm.trans e) i).1 ((perm.trans e) j).1 ↔ raw (columns w.1) i j=true := by
    rw [links]
    exact rel ..
  by_cases keep : w.1.val<4
  · exact ⟨⟨w.1.val,keep⟩,perm.trans e,adj⟩
  let k : Fin 14 := ⟨w.1.val-4,by omega⟩
  have idx : (⟨k.val+4,by omega⟩ : Fin 18)=w.1 := by apply Fin.ext; dsimp [k]; omega
  exfalso
  apply ElevenPathBounds.excludeAtMostEleven G true (entry k) (fun _ => gap k)
    (markerEdges k) (pinInj k) (room_eq k) ((by decide : ∀ m i,room m i≤7) k)
    (row_bound k) (scan k) sat order mass cap uv du dv
    (by change (G.induce (F:Set V)).edgeFinset.card≤11; omega)
  refine ⟨perm.trans e,?_⟩
  simpa only [entry,model,idx] using adj
#print axioms adjacent_sevens_ten_three_five_shapes_86
end Erdos23AdjacentNine.TenUnbalanced


open Finset SimpleGraph
namespace Erdos23AdjacentNine.TenUnbalanced
open ElevenUnbalanced (raw)
open private mask neighbor_independent residual_edge_frame from AdjacentNine
open private IsolatedStar.exclude_markers IsolatedStar.Census.width IsolatedStar.Census.kind from IsolatedStar
open private ResidualSupports.row_card from Support13
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private def shape (m : Fin 4) := raw (columns (m.castLE (by decide)))

-- Models 0,1,2 share a degree-four pivot at 0, a degree-three pivot
-- at 7 and an isolate at 3. Marking these bounds every independent row.
private theorem isolated_rows : ∀ m : Fin 4, m≠3 → ∀ S : Finset (Fin 8),
    (∀ i∈S,∀ j∈S,shape m i j=false) →
    S.card≤IsolatedStar.Census.width (IsolatedStar.Census.kind
      (decide (0∈S)) (decide (7∈S)) (decide (3∈S))) := by
  intro m; fin_cases m <;> decide +kernel

/-- No three-by-five bipartition of a ten-edge residual can occur. -/
theorem adjacent_sevens_ten_no_three_five_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=10 →
    ¬∃ P⊆F,P.card=3 ∧ (∀ i∈P,∀ j∈P,¬G.Adj i j) ∧ (∀ i∈F\P,∀ j∈F\P,¬G.Adj i j) := by
  classical
  rintro F size ⟨P,sub,three,ip,iq⟩
  obtain ⟨m,e,rel⟩ := adjacent_sevens_ten_three_five_shapes_86 G sat order mass cap uv du dv size P sub three ip iq
  let v (i : Fin 8) := (e i).1
  change ∀ i j,G.Adj (v i) (v j) ↔ shape m i j=true at rel
  let row (x : V) := univ.filter (fun i => G.Adj x (v i))
  have mem (x i) : i∈row x ↔ G.Adj x (v i) := by simp [row]
  have count (x) : (row x).card=(mask G F x).card := ResidualSupports.row_card G e x
  have degree (i) : (mask G F (v i)).card=(univ.filter (fun j => shape m i j)).card := by
    rw [←count]; exact congrArg card (filter_congr (s:=univ) (fun j _ => rel i j))
  have inj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  by_cases special : m=3
  · subst m
    -- In model 3 the two nonisolated small vertices see all five columns.
    let L : Finset (Fin 8) := {0,1}
    let R : Finset (Fin 8) := {3,4,5,6,7}
    have dz := (degree 2).trans (by decide : (univ.filter (fun j => shape 3 2 j)).card=0)
    apply TenSix.adjacent_sevens_no_isolate_two_five_86 G sat order mass cap uv du dv
      (v 2) (e 2).2 (card_eq_zero.mp dz) (L.image v) (R.image v)
    · ext x
      constructor
      · intro h
        have lift (T : Finset (Fin 8)) (no : 2∉T) (hm : x∈T.image v) : x∈F.erase (v 2) := by
          obtain ⟨i,im,rfl⟩ := mem_image.mp hm
          exact mem_erase.mpr ⟨fun eq => no (inj eq ▸ im),(e i).2⟩
        exact (mem_union.mp h).elim (lift L (by decide)) (lift R (by decide))
      · intro h
        obtain ⟨neq,xf⟩ := mem_erase.mp h
        obtain ⟨i,eq⟩ := e.surjective ⟨x,xf⟩
        have val : v i=x := congrArg Subtype.val eq
        have not2 : i≠2 := fun h => neq (val.symm.trans (congrArg v h))
        have cover : ∀ i : Fin 8,i≠2 → i∈L ∨ i∈R := by decide
        exact mem_union.mpr ((cover i not2).imp (fun im => mem_image.mpr ⟨i,im,val⟩)
          (fun im => mem_image.mpr ⟨i,im,val⟩))
    · apply Finset.disjoint_left.mpr
      intro x xm ym
      obtain ⟨i,im,ix⟩ := mem_image.mp xm
      obtain ⟨j,jm,jx⟩ := mem_image.mp ym
      exact Finset.disjoint_left.mp (show Disjoint L R by decide) im (inj (ix.trans jx.symm) ▸ jm)
    · exact (card_image_of_injective L inj).trans (by decide)
    · exact (card_image_of_injective R inj).trans (by decide)
    · intro x xm y ym
      obtain ⟨i,im,rfl⟩ := mem_image.mp xm
      obtain ⟨j,jm,rfl⟩ := mem_image.mp ym
      exact (rel i j).mpr ((by decide : ∀ i∈L,∀ j∈R,shape 3 i j=true) i im j jm)
  have data : ∀ k : Fin 4,k≠3 →
      (univ.filter (fun j => shape k 0 j)).card=4 ∧ (univ.filter (fun j => shape k 7 j)).card=3 ∧
      (univ.filter (fun j => shape k 3 j)).card=0 ∧ shape k 0 7=true := by decide
  obtain ⟨dp,dq,dz,edge⟩ := data m special
  apply IsolatedStar.exclude_markers G sat order mass cap uv du dv
    (v 3) (e 3).2 (card_eq_zero.mp ((degree 3).trans dz))
    (v 0) (e 0).2 (v 7) (e 7).2 (fun h => (by decide : (0:Fin 8)≠3) (inj h))
    (fun h => (by decide : (7:Fin 8)≠3) (inj h)) ((rel 0 7).mpr edge) ((degree 0).trans dp) ((degree 7).trans dq)
  intro x
  have w := isolated_rows m special (row x) (by
    intro i im j jm
    exact Bool.eq_false_iff.mpr (fun edge => neighbor_independent G sat.prop x _ _
      ((G.mem_neighborFinset _ _).mpr ((mem x i).mp im)) ((G.mem_neighborFinset _ _).mpr ((mem x j).mp jm)) ((rel ..).mpr edge)))
  simpa only [count,mem] using w
#print axioms adjacent_sevens_ten_no_three_five_86

/-- Every obstruction at ten edges admits two independent four-vertex classes. -/
theorem adjacent_sevens_ten_obstruction_balanced_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=10 →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∃ P⊆F,P.card=4 ∧ (F\P).card=4 ∧ (∀ i∈P,∀ j∈P,¬G.Adj i j) ∧ (∀ i∈F\P,∀ j∈F\P,¬G.Adj i j) := by
  intro F size bad
  obtain ⟨P,sub,sz,ip,iq⟩ := TenFlip.adjacent_sevens_ten_obstruction_partition_86 G sat order mass cap uv du dv size bad
  have four := sz.resolve_left (fun three => adjacent_sevens_ten_no_three_five_86 G sat order mass cap uv du dv size ⟨P,sub,three,ip,iq⟩)
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  exact ⟨P,sub,four,by rw [card_sdiff_of_subset sub,fc,four],ip,iq⟩
#print axioms adjacent_sevens_ten_obstruction_balanced_86

/-- An isolate can be moved to the other side of a balanced residual
bipartition. The resulting forbidden 3-by-5 partition gives the cut. -/
theorem adjacent_sevens_ten_isolate_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=10 →
    ∀ z∈F,(∀ y∈F,¬G.Adj z y) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size z zf isolated
  by_contra bad
  obtain ⟨P,pf,pc,qc,ip,iq⟩ := adjacent_sevens_ten_obstruction_balanced_86 G sat order mass cap uv du dv size bad
  let Q := F\P
  have move (A : Finset V) (af : A⊆F) (ac : A.card=4) (za : z∈A)
      (ia : ∀ i∈A,∀ j∈A,¬G.Adj i j) (ib : ∀ i∈F\A,∀ j∈F\A,¬G.Adj i j) : False := by
    apply adjacent_sevens_ten_no_three_five_86 G sat order mass cap uv du dv size
    refine ⟨A.erase z,(erase_subset ..).trans af,by rw [card_erase_of_mem za,ac],
      fun i im j jm => ia i (mem_erase.mp im).2 j (mem_erase.mp jm).2,?_⟩
    intro i im j jm
    have ih := mem_sdiff.mp im
    have jh := mem_sdiff.mp jm
    by_cases iz : i=z
    · exact iz ▸ isolated j jh.1
    by_cases jz : j=z
    · exact fun e => isolated i ih.1 (jz ▸ e.symm)
    exact ib i (mem_sdiff.mpr ⟨ih.1,fun h => ih.2 (mem_erase.mpr ⟨iz,h⟩)⟩)
      j (mem_sdiff.mpr ⟨jh.1,fun h => jh.2 (mem_erase.mpr ⟨jz,h⟩)⟩)
  by_cases zp : z∈P
  · exact move P pf pc zp ip iq
  · have back : F\Q=P := by
      ext x
      by_cases h : x∈P
      · have xf : x∈F := pf h
        simp [Q,h,xf]
      · simp [Q,h]
    exact move Q sdiff_subset qc (mem_sdiff.mpr ⟨zf,zp⟩) iq (back.symm ▸ ip)
#print axioms adjacent_sevens_ten_isolate_cut_86
end Erdos23AdjacentNine.TenUnbalanced
