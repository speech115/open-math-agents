import MarkedPart

/-! The square with two leaves opposite the marked vertex, and the cut
for every residual graph with six edges. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace OppositeLeaves

-- Two opposite rectangles are available for cross edges. An independent
-- eight-set removes the product of its two cell sizes in each rectangle.
private def allowed (a i j k : ℕ) : Bool :=
  let b := 5-a
  let c := 6-a
  let d := 6-b
  let l := 8-(i+j+k)
  !(decide (a≤5 ∧ i≤a ∧ j≤b ∧ k≤c ∧ l≤d ∧ i+j+k≤8 ∧
    13+i*l+j*k≤a*d+b*c)) ||
    decide (min (a+d) (b+c)+2*min (i+j) (k+l)≤11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ a i j k : Fin 7,allowed a.val i.val j.val k.val=true := by decide +kernel

private theorem count_cells {a b c d i j k l : ℕ}
    (sizes : a+b=5 ∧ a+c=6 ∧ b+d=6) (bounds : i≤a ∧ j≤b ∧ k≤c ∧ l≤d)
    (total : i+j+k+l=8) (cross : 13+i*l+j*k≤a*d+b*c) :
    min (a+d) (b+c)+2*min (i+j) (k+l)≤11 := by
  have h := table ⟨a,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩
  change allowed a i j k=true at h
  simpa [allowed,show a≤5 by omega,show 5-a=b by omega,show 6-a=c by omega,show 6-b=d by omega,show 8-(i+j+k)=l by omega,bounds.1,bounds.2.1,
    bounds.2.2.1,bounds.2.2.2,show i+j+k≤8 by omega,cross] using h

open scoped Classical
open private mask Independent neighbor_independent from AdjacentNine
open private root_sides cell_capacity from BicliqueRoot
open private price_isolates from SixDoubleStar
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- Only U and D must be independent. Edges internal to A or B do not
-- contribute to the lower bound of thirteen A-to-B edges.
private theorem cross_profile {C U D A B T : Finset V}
    (ud : U∪D=C) (ds : Disjoint U D) (uc : U.card=6) (dc : D.card=6)
    (iu : Independent G U) (id' : Independent G D)
    (ab : A∪B=C) (apart : Disjoint A B) (ac : A.card=5)
    (cross : 13≤∑ x∈B,(mask G A x).card) (ts : T⊆C) (tc : T.card=8) (it : Independent G T) :
    let price := min ((A∩U).card+(B∩D).card) ((A∩D).card+(B∩U).card)
    price+2*min (A∩T).card (B∩T).card≤11 := by
  classical
  have halves (P : Finset V) (ps : P⊆C) : P∩U∪P∩D=P := by rw [←inter_union_distrib_left,ud,inter_eq_left.mpr ps]
  have column (P : Finset V) (ps : P⊆C) : A∩P∪B∩P=P := by rw [←union_inter_distrib_right,ab,inter_eq_right.mpr ps]
  have colU := column U (ud ▸ subset_union_left)
  have colD := column D (ud ▸ subset_union_right)
  have rowA := halves A (ab ▸ subset_union_left)
  have rowB := halves B (ab ▸ subset_union_right)
  have across (P : Finset V) : Disjoint (P∩U) (P∩D) := ds.mono inter_subset_right inter_subset_right
  have down (P : Finset V) : Disjoint (A∩P) (B∩P) := apart.mono inter_subset_left inter_subset_left
  have opp (P Q : Finset V) (join : P∪Q=C) (ip : Independent G P) (x) (xm : x∈B∩P) :
      mask G A x⊆mask G (A∩Q) x := by
    intro y ym
    obtain ⟨yn,ya⟩ := mem_inter.mp ym
    have m : y∈C := ab ▸ mem_union_left B ya
    have yq := (mem_union.mp (join.symm ▸ m)).resolve_left fun yp => ip x (mem_inter.mp xm).2 y yp ((G.mem_neighborFinset _ _).mp yn)
    exact mem_inter.mpr ⟨yn,mem_inter.mpr ⟨ya,yq⟩⟩
  have su := sum_le_sum (s:=B∩U) fun x xm => card_le_card (opp U D ud iu x xm)
  have sd := sum_le_sum (s:=B∩D) fun x xm => card_le_card (opp D U (union_comm D U ▸ ud) id' x xm)
  have both := sum_union (f:=fun x => (mask G A x).card) (across B)
  rw [rowB] at both
  have left := cell_capacity G (B∩U) (A∩D) T it
  have right := cell_capacity G (B∩D) (A∩U) T it
  rw [Nat.mul_comm ((B∩U)∩T).card,Nat.mul_comm (B∩U).card] at left
  rw [Nat.mul_comm ((B∩D)∩T).card,Nat.mul_comm (B∩D).card] at right
  have part (P Q : Finset V) (s : Disjoint P Q) : (P∩T).card+(Q∩T).card=((P∪Q)∩T).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint (s.mono inter_subset_left inter_subset_left)]
  have hA := part _ _ (across A)
  have hB := part _ _ (across B)
  have all' := part _ _ apart
  rw [rowA] at hA
  rw [rowB] at hB
  rw [ab,inter_eq_right.mpr ts,tc] at all'
  have cells (P : Finset V) : (P∩T).card≤P.card := card_le_card inter_subset_left
  have sizes : (A∩U).card+(A∩D).card=5 ∧ (A∩U).card+(B∩U).card=6 ∧ (A∩D).card+(B∩D).card=6 := by
    rw [←card_union_of_disjoint (across A),←card_union_of_disjoint (down U),←card_union_of_disjoint (down D),rowA,colU,colD,uc,dc,ac]
    simp
  have h := count_cells sizes ⟨cells _,cells _,cells _,cells _⟩ (by omega) (by omega)
  rwa [hA,hB] at h

private theorem five_price (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (du : G.degree u=7) (dv : G.degree v=7) :
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    ∀ A B : Finset V,A∪B=C → Disjoint A B → A.card=5 → (13≤∑ x∈B,(mask G A x).card) →
    ∀ z : V,(mask G C z).card=8 →
    let p := min ((mask G A u).card+(mask G B v).card) ((mask G A v).card+(mask G B u).card)
    p+2*min (mask G A z).card (mask G B z).card≤11 := by
  classical
  intro C A B join sep ac cross z tc
  obtain ⟨split,apart,uc,dc,iu,id'⟩ := root_sides G ht uv du dv
  let T := mask G C z
  have it : Independent G T := fun i im j jm => neighbor_independent G ht z i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have h := cross_profile G split apart uc dc iu id' join sep ac cross (show T⊆C from inter_subset_right) tc it
  have eqR (P : Finset V) (ps : P⊆C) (r s : V) (sc : s∉C) :
      P∩(G.neighborFinset r).erase s=mask G P r := by
    ext i
    simp only [mask,mem_inter,mem_erase]
    exact ⟨fun k => ⟨k.2.2,k.1⟩,fun k => ⟨k.2,fun e => sc (e ▸ ps k.2),k.1⟩⟩
  have eqT (P : Finset V) (ps : P⊆C) : P∩T=mask G P z := by
    ext i
    simp only [T,mask,mem_inter]
    exact ⟨fun k => ⟨k.2.1,k.1⟩,fun k => ⟨k.2,k.1,ps k.2⟩⟩
  have uc' : u∉C := by simp [C]
  have vc' : v∉C := by simp [C]
  have asub : A⊆C := join ▸ subset_union_left
  have bc : B⊆C := join ▸ subset_union_right
  simpa only [eqR A asub u v vc',eqR A asub v u uc',eqR B bc u v vc',eqR B bc v u uc',eqT A asub,eqT B bc] using h

private theorem color_model {u v : V} (uv : G.Adj u v) (f : Fin 6 ↪ V) {z y : V} (A B : Finset V) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    z∈F → y∈F → z≠y → G.neighborFinset z=G.neighborFinset y → univ.image f=F\{z,y} →
    (∀ x∈({z,y} : Finset V),∀ i∈F,¬G.Adj x i) →
    (∀ i j,G.Adj (f i) (f j) ↔ PairCore.shape 3 i j=true) →
    A∪B=C → Disjoint A B →
    let a (i : V) := (mask G A i).card
    let b (i : V) := (mask G B i).card
    ∃ c : V → Bool,lossOn G univ c=(∑ x∈A,a x)+(∑ x∈B,b x)+
      2*(a (f 0)+a (f 1)+a (f 3)+a (f 4)+b (f 2)+b (f 5)+
        2*min (a z) (b z)+min (a u+b v) (a v+b u)) := by
  classical
  intro F C zf yf zy twins range isolated reads join sep a b
  let L : Finset (Fin 6) := {2,5}
  let X := Lᶜ.image f
  let Y := L.image f
  have total : X∪Y=F\{z,y} := by
    change Lᶜ.image f∪L.image f=_
    rw [←image_union,show Lᶜ∪L=univ by decide,range]
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x xm ym
    obtain ⟨i,im,rfl⟩ := mem_image.mp xm
    obtain ⟨j,jm,eq⟩ := mem_image.mp ym
    exact (mem_compl.mp im) (f.injective eq ▸ jm)
  have free (S : Finset (Fin 6)) (same : ∀ i∈S,∀ j∈S,PairCore.shape 3 i j=false) : Independent G (S.image f) := by
    intro x xm y ym xy
    obtain ⟨i,im,rfl⟩ := mem_image.mp xm
    obtain ⟨j,jm,rfl⟩ := mem_image.mp ym
    have h := (reads i j).mp xy
    rw [same i im j jm] at h
    contradiction
  have rem : F\(X∪Y)={z,y} := by
    rw [total,Finset.sdiff_sdiff_eq_self (show ({z,y} : Finset V)⊆F from insert_subset zf (singleton_subset_iff.mpr yf))]
  obtain ⟨c,h⟩ := price_isolates G uv A B X Y join sep (total ▸ sdiff_subset) dis
    (free Lᶜ (by decide)) (free L (by decide)) (fun i im => isolated i (rem ▸ im))
  rw [rem,sum_insert (by simpa using zy),sum_singleton] at h
  change lossOn G univ c=(∑ x∈A,a x)+(∑ x∈B,b x)+2*((∑ x∈Lᶜ.image f,a x)+(∑ x∈L.image f,b x)+
    (min (a z) (b z)+min (a y) (b y))+min (a u+b v) (a v+b u)) at h
  rw [sum_image f.injective.injOn,sum_image f.injective.injOn,show Lᶜ={0,1,3,4} by decide] at h
  simp (disch := decide) only [L,sum_insert,sum_singleton] at h
  have same (S : Finset V) : (mask G S y).card=(mask G S z).card := by simp only [mask,twins]
  rw [show a y=a z from same A,show b y=b z from same B] at h
  exact ⟨c,by omega⟩

end OppositeLeaves
open scoped Classical
open private mask mask_add mask_disjoint neighbor_independent residual_edge_frame Independent independent_zero
  volume_union FiveHighParts.induced_volume from AdjacentNine
open private root_cross_price from MarkedBiclique
open private PairCut.width PairCut.count_rows from PairCuts
open private root_sides from BicliqueRoot
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- For adjacent degree-seven roots, every six-edge residual has a cut
with at most seventeen monochromatic undirected edges. -/
theorem adjacent_sevens_six_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size
  by_contra bad
  obtain ⟨z,zf,y,yf,zy,iso,twins,f,range,dq,reads⟩ :=
    adjacent_sevens_six_opposite_leaves_86 G sat order mass cap uv du dv bad size
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let J := mask G F
  let W := mask G C
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  obtain ⟨edges,⟨q,_,_,reg⟩,_⟩ := adjacent_sevens_six_degree_profile_86 G sat order mass cap uv du dv bad size
  have loc (i : Fin 6) : f i∈F\{z,y} := range ▸ mem_image_of_mem f (mem_univ i)
  have inF (i : Fin 6) : f i∈F := (mem_sdiff.mp (loc i)).1
  have eq : f 5=q := by by_contra ne; have := reg _ (inF 5) ne; omega
  subst q
  have degrees (i : Fin 6) : G.degree (f i)=if i=5 then 7 else 8 := by
    split_ifs with h
    · exact h ▸ dq
    · exact reg _ (inF i) fun e => h (f.injective e)
  have iz (x) (xm : x∈({z,y} : Finset V)) : J x=∅ := by
    rcases mem_insert.mp xm with e|e
    · exact e ▸ iso
    · change G.neighborFinset x∩F=∅
      rw [mem_singleton.mp e,←twins,iso]
  have isolated (x) (xm : x∈({z,y} : Finset V)) (i) (im : i∈F) (xi : G.Adj x i) : False :=
    (notMem_empty i) (iz x xm ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xi,im⟩ : i∈J x))
  have weights := PairCut.count_rows G f range isolated degrees frame.2.2.1
    (show Disjoint C F from disjoint_compl_right.mono_left sdiff_subset) reads
  let B := W (f 0)
  let Q := W (f 5)
  let T := W (f 2)
  let A := C\B
  have bc : B.card=6 := (weights 0).trans (by decide)
  have qc : Q.card=5 := (weights 5).trans (by decide)
  have tc : T.card=4 := (weights 2).trans (by decide)
  have bs : B⊆C := inter_subset_right
  have join : A∪B=C := sdiff_union_of_subset bs
  have sep : Disjoint A B := sdiff_disjoint
  have ac : A.card=6 := by change (C\B).card=6; rw [card_sdiff_of_subset bs,frame.2.1,bc]
  have dis (i j : Fin 6) (adj : PairCore.shape 3 i j=true) : Disjoint (W (f i)) (W (f j)) :=
    mask_disjoint G sat.prop C ((reads i j).mpr adj)
  have inside (j : Fin 6) (edge : PairCore.shape 3 0 j=true) : W (f j)⊆A := fun i im =>
    mem_sdiff.mpr ⟨(mem_inter.mp im).2,fun m => Finset.disjoint_left.mp (dis 0 j edge) m im⟩
  have qs : Q⊆A := inside 5 (by decide)
  have ts : T⊆A := inside 2 (by decide)
  have one : (A\Q).card=1 := by rw [card_sdiff_of_subset qs,ac,qc]
  obtain ⟨e,one⟩ := card_eq_one.mp one
  have em : e∈A\Q := one.symm ▸ mem_singleton_self _
  obtain ⟨ea,eq'⟩ := mem_sdiff.mp em
  have eb := (mem_sdiff.mp ea).2
  have extendA : Q∪{e}=A := one ▸ union_sdiff_of_subset qs
  let D := B∪{e}
  have jd : Q∪D=C := by
    change Q∪(B∪{e})=C
    rw [union_left_comm,extendA,union_comm,join]
  have sd : Disjoint Q D := disjoint_union_right.mpr ⟨sep.mono_left qs,disjoint_singleton_right.mpr eq'⟩
  have dz : G.degree z=8 := reg _ zf (fun e => (mem_sdiff.mp (loc 5)).2 (e ▸ mem_insert_self ..))
  have zrow := frame.2.2.1 z zf
  change W z∪(G.neighborFinset z∩F)=G.neighborFinset z at zrow
  rw [iso,union_empty] at zrow
  have wz : (W z).card=8 := by rw [zrow,G.card_neighborFinset_eq_degree,dz]
  have free (x) : Independent G (W x) := fun i im j jm =>
    neighbor_independent G sat.prop x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have ie : Independent G {e} := fun x xm y ym xy => xy.ne ((mem_singleton.mp xm).trans (mem_singleton.mp ym).symm)
  let h := (mask G Q e).card
  let g := (mask G B e).card
  have av := volume_union G Q {e} (disjoint_singleton_right.mpr eq')
  rw [extendA,independent_zero G Q (free _),independent_zero G _ ie,sum_singleton] at av
  have aa : (∑ x∈A,(mask G A x).card)=2*h := by simpa [h] using av
  have bv := volume_union G B {e} (disjoint_singleton_right.mpr eb)
  rw [independent_zero G B (free _),independent_zero G _ ie,sum_singleton] at bv
  have dd : (∑ x∈D,(mask G D x).card)=2*g := by simpa [g,D] using bv
  have vol := FiveHighParts.induced_volume G C
  change (∑ x∈C,(mask G C x).card)=2*(G.induce (C:Set V)).edgeFinset.card at vol
  rw [edges] at vol
  have cost (P R : Finset V) (cover : P∪R=C) (apart : Disjoint P R) :=
    OppositeLeaves.color_model G uv f P R zf yf zy twins range isolated reads cover apart
  -- A residual vertex adjacent to label 2 avoids all four vertices of T.
  have avoid (i : Fin 6) (S : Finset V) (sc : S⊆C) (tsub : T⊆S) (edge : PairCore.shape 3 2 i=true) :
      (mask G S (f i)).card≤S.card-4 := by
    have inc : mask G S (f i)⊆S\T := fun j jm => mem_sdiff.mpr ⟨(mem_inter.mp jm).2,
      fun jt => Finset.disjoint_left.mp (dis 2 i edge) jt (mem_inter.mpr ⟨(mem_inter.mp jm).1,sc (mem_inter.mp jm).2⟩)⟩
    have le := card_le_card inc
    rwa [card_sdiff_of_subset tsub,tc] at le
  have zero (i : Fin 6) (P : Finset V) (pc : P⊆C) (away : Disjoint (W (f i)) P) : (mask G P (f i)).card=0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j jm => Finset.disjoint_left.mp away
      (mem_inter.mpr ⟨(mem_inter.mp jm).1,pc (mem_inter.mp jm).2⟩) (mem_inter.mp jm).2)
  have asc : A⊆C := sdiff_subset
  have dsc : D⊆C := jd ▸ subset_union_right
  have qsc : Q⊆C := inter_subset_right
  by_cases low : h≤2
  · have spills : mask G A (f 1)⊆A\Q := fun j jm => mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun qj =>
      Finset.disjoint_left.mp (dis 5 1 (by decide)) qj (mem_inter.mpr ⟨(mem_inter.mp jm).1,asc (mem_inter.mp jm).2⟩)⟩
    have a1 := card_le_card spills
    rw [one,card_singleton] at a1
    have a3 := avoid 3 A asc ts (by decide)
    have a4 := avoid 4 A asc ts (by decide)
    rw [ac] at a3 a4
    have cv := volume_union G A B sep
    rw [join,vol,aa,independent_zero G B (free _)] at cv
    have pr := root_cross_price G sat.prop uv du dv A B join sep ac (by omega) z wz
    have tw := mask_add G z A B sep
    rw [join,wz] at tw
    obtain ⟨c,co⟩ := cost A B join sep
    dsimp only at co pr
    rw [aa,independent_zero G B (free _),zero 0 A asc sep.symm,zero 2 B bs (sep.mono_left ts),
      zero 5 B bs (sep.mono_left qs)] at co
    exact bad ⟨c,by rcases pr with small|⟨mid,fee⟩ <;> omega⟩
  · have et : e∉T := by
      intro et
      have inc : mask G Q e⊆A\T := fun j jm => mem_sdiff.mpr ⟨qs (mem_inter.mp jm).2,fun jt =>
        free (f 2) e et j jt ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)⟩
      have le := card_le_card inc
      rw [card_sdiff_of_subset ts,ac,tc] at le
      exact low le
    have tq : T⊆Q := by
      intro j jm
      rcases mem_union.mp (extendA.symm ▸ ts jm : j∈Q∪{e}) with m|m
      · exact m
      · exact False.elim (et (mem_singleton.mp m ▸ jm))
    -- A central vertex has neighbors on only the opposite root side.
    have central : (W e).card≤6 := by
      obtain ⟨split,_,uc,dc,iu,id'⟩ := root_sides G sat.prop uv du dv
      have other (U D' : Finset V) (ud : U∪D'=C) (ind : Independent G U) (m : e∈U) : W e⊆D' := by
        intro i im
        exact (mem_union.mp (ud.symm ▸ (mem_inter.mp im).2 : i∈U∪D')).resolve_left
          (fun n => ind e m i n ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1))
      change (G.neighborFinset u).erase v∪(G.neighborFinset v).erase u=C at split
      rcases mem_union.mp (split.symm ▸ asc ea) with em|em
      · exact (card_le_card (other _ _ split iu em)).trans dc.le
      · exact (card_le_card (other _ _ ((union_comm ..).trans split) id' em)).trans uc.le
    have hg := mask_add G e Q B (sep.mono_left qs)
    have inc : mask G (Q∪B) e⊆W e := fun i im => mem_inter.mpr ⟨(mem_inter.mp im).1,union_subset qsc bs (mem_inter.mp im).2⟩
    have le := card_le_card inc
    change (mask G (Q∪B) e).card=h+g at hg
    have g3 : g≤3 := by omega
    have a3 := avoid 3 Q qsc tq (by decide)
    have a4 := avoid 4 Q qsc tq (by decide)
    rw [qc] at a3 a4
    have cv := volume_union G Q D sd
    rw [jd,vol,independent_zero G Q (free _),dd] at cv
    have pr := OppositeLeaves.five_price G sat.prop uv du dv Q D jd sd qc (by omega) z wz
    obtain ⟨c,co⟩ := cost Q D jd sd
    dsimp only at co pr
    rw [independent_zero G Q (free _),dd,zero 0 Q qsc (dis 0 5 (by decide)),
      zero 1 Q qsc (dis 1 5 (by decide)),zero 2 D dsc (sd.mono_left tq),zero 5 D dsc sd] at co
    exact bad ⟨c,by omega⟩

#print axioms adjacent_sevens_six_cut_86

/-- A putative obstruction with adjacent degree-seven roots must have
between seven and thirteen edges on their common nonneighbors. -/
theorem adjacent_sevens_seven_to_thirteen_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let e := (G.induce (F:Set V)).edgeFinset.card
    7≤e ∧ e≤13 := by
  classical
  intro F e
  obtain ⟨lo,hi⟩ := adjacent_sevens_six_to_thirteen_86 G sat order mass cap uv du dv bad
  have ne : e≠6 := fun eq => bad (adjacent_sevens_six_cut_86 G sat order mass cap uv du dv eq)
  change 6≤e at lo
  exact ⟨by omega,hi⟩

#print axioms adjacent_sevens_seven_to_thirteen_86
end Erdos23AdjacentNine
