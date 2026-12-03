import FourCatalog16

open Finset SimpleGraph
namespace Erdos23AdjacentNine.FourModel16
open FourCatalog16 LowPairs16
open SixteenExchange (lows uniques fullRows)
open private allOn_iff from FourCatalog16
open private double_rows from LowPairs16
open private N symN from Deficit85
open private mask mask_add neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private same_traces from NineteenPairs85

def coreLoad (C : Side) (j : Label) := ∑ i : Label,if ({i,j} : Trace)∈C then size i else 0

private theorem weightSum : ∀ t : Trace,(∑ j∈t,size j)=weight t := by decide +kernel
theorem isolated_trace : ∀ t : Trace,weight t=6 → t=triples := by decide +kernel
set_option maxRecDepth 32768 in
private theorem weightedHandshake : ∀ C∈possibleEdges.powerset,
    (∑ j : Label,size j*coreLoad C j)=2*edgeMass C := by
  have cert : allOn possibleEdges.powerset
      (fun C => decide ((∑ j : Label,size j*coreLoad C j)=2*edgeMass C))=true := by decide +kernel
  intro C cm
  exact of_decide_eq_true (allOn_iff.mp cert C cm)

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
noncomputable abbrev inside (x : V) := (G.neighborFinset x∩fullRows G).card
noncomputable abbrev edgeCount (A : Finset V) := (G.induce (A : Set V)).edgeFinset.card

structure Labels where
  edges : Side
  trace : V → Trace
  rep : Label → V
  valid : edges⊆possibleEdges
  triangle : triangleFree edges=true
  mass : edgeMass edges=edgeCount G (uniques G)ᶜ
  seen : ∀ x j, j∈trace x ↔ rep j∈repeatedRow G x
  same : ∀ x y,trace x=trace y ↔ repeatedRow G x=repeatedRow G y
  disjoint : ∀ x y,Disjoint (trace x) (trace y) ↔ Disjoint (repeatedRow G x) (repeatedRow G y)
  independent : ∀ x,allowed edges (trace x)=true
  singleton_degree : ∀ x∈fullRows G,weight (trace x)+inside G x=6
  representative_degree : ∀ j,(lowPair G (rep j)).card+((fullRows G).filter fun v => j∈trace v).card+
    coreLoad edges j=8

/-- Normalize the four classes of repeated neighbourhoods. The two triples
receive labels 0 and 1, so all weights are those used by the finite table. -/
theorem four_label_model_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) : Nonempty (Labels G) := by
  classical
  let P := (uniques G)ᶜ
  let J := P.image (N G)
  let mult (Y : Finset V) := (P.filter fun v => N G v=Y).card
  let T := J.filter fun Y => mult Y=3
  obtain ⟨sizes,_,_,_,totalT⟩ := FiveFinish17.sixteen_profiles_85 G sat.prop order mass cap types bad
  change ∀ Y∈J,mult Y=2 ∨ mult Y=3 at sizes
  change J.card+T.card=6 at totalT
  change J.card=4 at jc
  have tc : T.card=2 := by omega
  have dc : (J\T).card=2 := by rw [card_sdiff_of_subset (filter_subset _ _),jc,tc]
  obtain ⟨a,b,_,ab⟩ := card_eq_two.mp tc
  obtain ⟨c,d,_,cd⟩ := card_eq_two.mp dc
  let row : Label → Finset V := ![a,b,c,d]
  have unionJ := union_sdiff_of_subset (filter_subset (fun Y => mult Y=3) J)
  change T∪(J\T)=J at unionJ
  have cover : univ.image row=J := by
    rw [←unionJ,cd,ab,show (univ : Finset Label)={0,1,2,3} by decide]
    ext Y; simp [row]; tauto
  have linear : Function.Injective row := by
    have h : Set.InjOn row (univ : Finset Label) := card_image_iff.mp (by rw [cover,jc]; decide)
    exact fun _ _ eq => h (mem_univ _) (mem_univ _) eq
  have pairSize (Y) (m : Y∈J\T) : mult Y=2 := by
    obtain ⟨ym,off⟩ := mem_sdiff.mp m
    exact (sizes Y ym).resolve_right (fun eq => off (mem_filter.mpr ⟨ym,eq⟩))
  have sizeRow (j) : mult (row j)=size j := by
    have ha : a∈T := ab ▸ mem_insert_self _ _
    have hb : b∈T := ab ▸ mem_insert_of_mem (mem_singleton_self _)
    have hc := pairSize c (cd ▸ mem_insert_self _ _)
    have hd := pairSize d (cd ▸ mem_insert_of_mem (mem_singleton_self _))
    fin_cases j
    · exact (mem_filter.mp ha).2
    · exact (mem_filter.mp hb).2
    · exact hc
    · exact hd
  let f (v : V) := Function.invFun row (N G v)
  have member (j) : row j∈J := cover ▸ mem_image_of_mem _ (mem_univ j)
  have labelRow (v) (vp : v∈P) : N G v=row (f v) := by
    have m : N G v∈univ.image row := cover ▸ mem_image_of_mem _ vp
    obtain ⟨j,_,eq⟩ := mem_image.mp m
    simp only [f,←eq,Function.leftInverse_invFun linear _]
  have group (j) : (P.filter fun v => f v=j).card=size j := by
    have eq : P.filter (fun v => f v=j)=P.filter (fun v => N G v=row j) := by
      ext v
      simp only [mem_filter]
      exact and_congr_right (fun vp => by rw [labelRow v vp]; exact linear.eq_iff.symm)
    rw [eq]; exact sizeRow j
  choose rep rp reps using (fun j => mem_image.mp (member j))
  let Q (v : V) := (repeatedRow G v).image f
  have sees (x v) (vp : v∈P) : f v∈Q x ↔ v∈N G x := by
    constructor
    · intro m
      obtain ⟨w,wm,eq⟩ := mem_image.mp m
      have h := symN G (mem_inter.mp wm).1
      rw [labelRow w (mem_inter.mp wm).2,eq,←labelRow v vp] at h
      exact symN G h
    · exact fun m => mem_image_of_mem _ (mem_inter.mpr ⟨m,vp⟩)
  have seen (x j) : j∈Q x ↔ rep j∈N G x := by
    have h := sees x (rep j) (rp j)
    simpa only [f,reps,Function.leftInverse_invFun linear _] using h
  have same (x y) : Q x=Q y ↔ repeatedRow G x=repeatedRow G y := by
    constructor
    · intro eq
      ext v
      by_cases vp : v∈P
      · simp only [repeatedRow,mem_inter,←sees x v vp,←sees y v vp,eq]
      · exact iff_of_false (fun h => vp (mem_inter.mp h).2) (fun h => vp (mem_inter.mp h).2)
    · exact fun eq => congrArg (Finset.image f) eq
  have separated (x y) : Disjoint (Q x) (Q y) ↔ Disjoint (repeatedRow G x) (repeatedRow G y) := by
    constructor
    · intro ds; apply Finset.disjoint_left.mpr
      intro v vx vy; exact Finset.disjoint_left.mp ds (mem_image_of_mem f vx) (mem_image_of_mem f vy)
    · intro ds; apply Finset.disjoint_left.mpr
      intro j jx jy
      exact Finset.disjoint_left.mp ds (mem_inter.mpr ⟨(seen x j).mp jx,rp j⟩) (mem_inter.mpr ⟨(seen y j).mp jy,rp j⟩)
  have repeatedWeight (x) : (repeatedRow G x).card=weight (Q x) := by
    have part := sum_card_fiberwise_eq_card_filter P (Q x) f
    have eq : P.filter (fun v => f v∈Q x)=repeatedRow G x := by
      ext v; simp only [mem_filter,repeatedRow,mem_inter]; constructor
      · rintro ⟨vp,jm⟩; exact ⟨(sees x v vp).mp jm,vp⟩
      · rintro ⟨vm,vp⟩; exact ⟨vp,(sees x v vp).mpr vm⟩
    rw [eq,sum_congr rfl (fun j _ => group j),weightSum] at part
    exact part.symm
  let C := G.comap rep
  let H := C.edgeFinset.image Sym2.toFinset
  have ei : Function.Injective (Sym2.toFinset : Sym2 Label → Trace) :=
    fun _ _ eq => Sym2.ext (fun j => by rw [←Sym2.mem_toFinset,←Sym2.mem_toFinset,eq])
  have ph (j k : Label) : ({j,k} : Trace)∈H ↔ G.Adj (rep j) (rep k) := by
    rw [←Sym2.toFinset_mk_eq]
    constructor
    · intro m; obtain ⟨u,um,eq⟩ := mem_image.mp m
      exact C.mem_edgeFinset.mp (ei eq ▸ um)
    · exact fun h => mem_image_of_mem _ (C.mem_edgeFinset.mpr h)
  have hp (t) (m : t∈H) : t.card=2 := by
    obtain ⟨ed,em,rfl⟩ := mem_image.mp m
    exact card_toFinset_mem_edgeFinset (G:=C) ⟨ed,em⟩
  have valid : H⊆possibleEdges := fun _ h => mem_powersetCard.mpr ⟨subset_univ _,hp _ h⟩
  have avoid (x) : allowed H (Q x)=true := by
    apply allOn_iff.mpr
    intro t tm; apply decide_eq_true
    intro sub
    obtain ⟨j,k,_,eq⟩ := card_eq_two.mp (hp t tm)
    exact neighbor_independent G sat.prop x (rep j) (rep k)
      ((seen x j).mp (sub (eq ▸ mem_insert_self _ _)))
      ((seen x k).mp (sub (eq ▸ mem_insert_of_mem (mem_singleton_self _)))) ((ph j k).mp (eq ▸ tm))
  have tri : triangleFree H=true := by
    apply allOn_iff.mpr
    intro t tm; apply decide_eq_true
    intro sub
    have adj (i j) (im : i∈t) (jm : j∈t) (ne : i≠j) := (ph i j).mp
      (sub (mem_powersetCard.mpr ⟨insert_subset im (singleton_subset_iff.mpr jm),card_pair ne⟩))
    obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp (mem_powersetCard.mp tm).2
    have im : i∈t := eq ▸ mem_insert_self _ _
    have jm : j∈t := eq ▸ mem_insert_of_mem (mem_insert_self _ _)
    have km : k∈t := eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    exact neighbor_independent G sat.prop (rep i) (rep j) (rep k)
      ((G.mem_neighborFinset _ _).mpr (adj i j im jm ij)) ((G.mem_neighborFinset _ _).mpr (adj i k im km ik)) (adj j k jm km jk)
  have quotientRow (v) (vp : v∈P) : weight (Q v)=coreLoad H (f v) := by
    have rowEq := (labelRow v vp).trans (reps (f v)).symm
    have split : Q v=univ.filter (fun i => ({i,f v} : Trace)∈H) := by
      ext j
      rw [seen,mem_filter,ph,rowEq]
      simp only [mem_univ,true_and,mem_neighborFinset]
      exact G.adj_comm _ _
    rw [←weightSum,split,sum_filter]; rfl
  have massH : edgeMass H=edgeCount G P := by
    have vol := FiveHighParts.induced_volume G P
    change (∑ v∈P,(repeatedRow G v).card)=2*edgeCount G P at vol
    rw [sum_congr rfl (fun v vm => (repeatedWeight v).trans (quotientRow v vm))] at vol
    have part := sum_fiberwise P f (fun v => coreLoad H (f v))
    have term (j) : (∑ v∈P.filter (fun v => f v=j),coreLoad H (f v))=size j*coreLoad H j := by
      rw [sum_congr rfl (fun v vm => show coreLoad H (f v)=_ from congrArg (coreLoad H) (mem_filter.mp vm).2),sum_const,Nat.nsmul_eq_mul,group]
    rw [sum_congr rfl (fun j _ => term j),weightedHandshake H (mem_powerset.mpr valid),vol] at part
    omega
  obtain ⟨_,sub,_,two⟩ := double_rows G sat order mass cap types p dp jc bad
  have full (x) (xl : x∉lows G) : G.degree x=8 := by
    have h := cap x; by_contra no
    exact xl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have parts (x) : (lowPair G x).card+inside G x+weight (Q x)=G.degree x := by
    have h := mask_add G x (uniques G) P disjoint_compl_right
    have k := mask_add G x (lows G) (fullRows G) (show Disjoint _ _ from disjoint_sdiff)
    rw [show lows G∪fullRows G=uniques G from union_sdiff_of_subset sub] at k
    rw [show uniques G∪P=univ from union_compl _,show mask G univ x=N G x by simp [mask],G.card_neighborFinset_eq_degree,k] at h
    change G.degree x=(lowPair G x).card+inside G x+(repeatedRow G x).card at h
    rw [repeatedWeight] at h; exact h.symm
  refine ⟨⟨H,Q,rep,valid,tri,massH,?_,same,separated,avoid,?_,?_⟩⟩
  · intro x j
    rw [seen,repeatedRow,mem_inter]; exact (and_iff_left (rp j)).symm
  · intro x xu
    have h := parts x
    rw [two x xu,full x (mem_sdiff.mp xu).2] at h; omega
  · intro j
    have e : (fullRows G).filter (fun v => j∈Q v)=G.neighborFinset (rep j)∩fullRows G := by
      ext v; rw [mem_filter,mem_inter,seen]
      exact ⟨fun h => ⟨symN G h.2,h.1⟩,fun h => ⟨h.2,symN G h.1⟩⟩
    have fj : f (rep j)=j := by simp only [f,reps,Function.leftInverse_invFun linear _]
    have h := parts (rep j)
    rw [quotientRow _ (rp j),fj,full _ (fun hl => mem_compl.mp (rp j) (sub hl))] at h
    rw [e]; exact h

#print axioms four_label_model_85
end Erdos23AdjacentNine.FourModel16
