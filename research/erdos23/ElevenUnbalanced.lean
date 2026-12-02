import ElevenUnbalancedModels
import ElevenBipartite
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenUnbalanced
open private ElevenBipartite.pack ElevenBipartite.unpack ElevenBipartite.pop ElevenBipartite.measure from ElevenBipartite
open private mask residual_edge_frame Independent from AdjacentNine
open private AttachmentCut.cover_count from AttachmentCut
private def encode (a b c d e : Fin 8) := (((a.val*8+b.val)*8+c.val)*8+d.val)*8+e.val
-- A sorted list of column masks and its relabeling to a canonical model.
private def certificate : ℕ → Fin 11 × (Fin 8 → Fin 8)
  | 2047 => (0,![0,1,2,3,4,5,6,7])
  | 3071 => (0,![0,2,1,3,4,5,6,7])
  | 3583 => (0,![1,2,0,3,4,5,6,7])
  | 5119 => (1,![0,1,2,3,4,5,6,7])
  | 5631 => (2,![0,1,2,3,4,5,6,7])
  | 5887 => (3,![0,1,2,3,4,5,6,7])
  | 6015 => (4,![0,1,2,3,4,5,6,7])
  | 6079 => (5,![0,1,2,3,4,5,6,7])
  | 6655 => (2,![0,2,1,3,4,5,6,7])
  | 7039 => (3,![0,2,1,3,4,5,6,7])
  | 7103 => (5,![0,2,1,3,4,5,6,7])
  | 7615 => (6,![0,1,2,3,4,5,6,7])
  | 9727 => (1,![1,0,2,3,4,5,6,7])
  | 9983 => (3,![1,0,2,3,4,5,6,7])
  | 10111 => (5,![1,0,2,3,4,5,6,7])
  | 10175 => (4,![1,0,2,3,4,5,6,7])
  | 10751 => (2,![1,2,0,3,4,5,6,7])
  | 11135 => (6,![1,0,2,3,4,5,6,7])
  | 11199 => (5,![1,2,0,3,5,4,6,7])
  | 11711 => (3,![1,2,0,3,4,5,6,7])
  | 14047 => (7,![0,1,2,3,4,5,6,7])
  | 14063 => (8,![0,1,2,3,4,5,6,7])
  | 14071 => (8,![1,0,2,3,4,5,6,7])
  | 14143 => (6,![2,0,1,5,3,4,6,7])
  | 14191 => (9,![0,1,2,3,4,5,6,7])
  | 14199 => (10,![0,1,2,3,4,5,6,7])
  | 14263 => (9,![1,0,2,3,4,5,6,7])
  | 14719 => (5,![2,0,1,4,5,3,6,7])
  | 14783 => (5,![2,1,0,4,5,3,6,7])
  | 15215 => (8,![0,2,1,4,5,6,3,7])
  | 15223 => (10,![0,2,1,4,5,3,6,7])
  | 15287 => (10,![1,2,0,5,6,3,4,7])
  | 15799 => (8,![1,2,0,4,5,6,3,7])
  | 18943 => (1,![2,0,1,3,4,5,6,7])
  | 19327 => (3,![2,0,1,3,4,5,6,7])
  | 19391 => (4,![2,0,1,3,4,5,6,7])
  | 19903 => (3,![2,1,0,3,4,5,6,7])
  | 23407 => (7,![0,2,1,3,4,5,6,7])
  | 23415 => (8,![2,0,1,3,4,5,6,7])
  | 23479 => (9,![2,0,1,3,4,5,6,7])
  | 23991 => (8,![2,1,0,4,5,6,3,7])
  | 28087 => (7,![1,2,0,3,4,5,6,7])
  | _ => (0,id)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem atlas : ∀ a b c d e : Fin 8,a≤b → b≤c → c≤d → d≤e →
    ElevenBipartite.pop a+ElevenBipartite.pop b+ElevenBipartite.pop c+ElevenBipartite.pop d+ElevenBipartite.pop e=11 →
    let w := certificate (encode a b c d e)
    Function.Injective w.2 ∧ ∀ i j,raw (columns w.1) i j=raw ![a,b,c,d,e] (w.2 i) (w.2 j) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def small (i : Fin 3) : Fin 8 := ⟨i.val,by omega⟩
private def large (i : Fin 5) : Fin 8 := ⟨3+i.val,by omega⟩
private theorem covers : ∀ i : Fin 8,(∃ t,i=small t) ∨ ∃ t,i=large t := by decide
private theorem cross_formula (r : Fin 5 → Fin 8) (i : Fin 3) (j : Fin 5) :
    raw r (small i) (large j)=(r j).val.testBit i.val := by
  fin_cases i <;> fin_cases j <;> simp [raw,small,large]
private theorem mass_identity (r : Fin 5 → Fin 8) :
    (∑ i,∑ j,if raw r i j then 1 else 0)=2*(ElevenBipartite.pop (r 0)+ElevenBipartite.pop (r 1)+ElevenBipartite.pop (r 2)+ElevenBipartite.pop (r 3)+ElevenBipartite.pop (r 4)) := by
  have eight (f : Fin 8 → ℕ) : ∑ i,f i =
      f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+f 7)))))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  simp only [eight]
  simp +decide [raw,ElevenBipartite.pop]
  omega


open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private theorem number (F P : Finset V) (sub : P⊆F) (fc : F.card=8) (pc : P.card=3)
    (pf : Independent G P) (qf : Independent G (F\P)) :
    ∃ (r : Fin 5 → Fin 8) (e : Fin 8 ≃ ↥F),Monotone r ∧
      ∀ i j,G.Adj (e i).1 (e j).1 ↔ raw r i j=true := by
  classical
  let Q := F\P
  have qc : Q.card=5 := by rw [card_sdiff_of_subset sub,fc,pc]
  let y := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans pc)).symm
  let l := (Fintype.equivFinOfCardEq ((Fintype.card_coe Q).trans qc)).symm
  let yn (i : Fin 3) := (y i).1
  let adjBit (a b : V) := decide (G.Adj a b)
  let bits (z : V) := ElevenBipartite.pack (adjBit (yn 0) z) (adjBit (yn 1) z) (adjBit (yn 2) z)
  let rows (i : Fin 5) := bits (l i).1
  let ord := Tuple.sort rows
  let z (i : Fin 5) := (l (ord i)).1
  let r (i : Fin 5) := bits (z i)
  have ranked : Monotone r := Tuple.monotone_sort rows
  let v : Fin 8 → V := ![yn 0,yn 1,yn 2,z 0,z 1,z 2,z 3,z 4]
  have vs (i : Fin 3) : v (small i)=yn i := by fin_cases i <;> rfl
  have vl (i : Fin 5) : v (large i)=z i := by fin_cases i <;> rfl
  have yp (i) : yn i∈P := (y i).2
  have zq (i) : z i∈Q := (l (ord i)).2
  have vf (i) : v i∈F := by
    rcases covers i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact vs j ▸ sub (yp j)
    · exact vl j ▸ (mem_sdiff.mp (zq j)).1
  let emb (i) : ↥F := ⟨v i,vf i⟩
  have sur : Function.Surjective emb := by
    intro b
    by_cases hm : b.1∈P
    · obtain ⟨i,eq⟩ := y.surjective ⟨b.1,hm⟩
      exact ⟨small i,Subtype.ext ((vs i).trans (congrArg Subtype.val eq))⟩
    · obtain ⟨i,eq⟩ := l.surjective ⟨b.1,mem_sdiff.mpr ⟨b.2,hm⟩⟩
      refine ⟨large (ord.symm i),Subtype.ext ?_⟩
      change v (large (ord.symm i))=b.1
      rw [vl]; simpa [z] using congrArg Subtype.val eq
  let e := Equiv.ofBijective emb ((Fintype.bijective_iff_surjective_and_card emb).mpr ⟨sur,by simp [fc]⟩)
  have cross (i j) : G.Adj (v (small i)) (v (large j)) ↔ raw r (small i) (large j)=true := by
    rw [vs,vl,cross_formula]
    have hb := ElevenBipartite.unpack (adjBit (yn 0) (z j)) (adjBit (yn 1) (z j)) (adjBit (yn 2) (z j))
    change (r j).val.testBit 0=_ ∧ (r j).val.testBit 1=_ ∧ (r j).val.testBit 2=_ at hb
    fin_cases i <;> simp [hb.1,hb.2.1,hb.2.2,adjBit]
  refine ⟨r,e,ranked,?_⟩
  intro i j
  change G.Adj (v i) (v j) ↔ raw r i j=true
  rcases covers i with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases covers j with ⟨b,rfl⟩|⟨b,rfl⟩
  · rw [vs,vs]
    have no := pf _ (yp a) _ (yp b)
    have off : raw r (small a) (small b)=false := by fin_cases a <;> fin_cases b <;> rfl
    simp [no,off]
  · exact cross a b
  · rw [G.adj_comm,show raw r (large a) (small b)=raw r (small b) (large a) by unfold raw; exact Bool.or_comm ..]
    exact cross b a
  · rw [vl,vl]
    have no := qf _ (zq a) _ (zq b)
    have off : raw r (large a) (large b)=false := by fin_cases a <;> fin_cases b <;> rfl
    simp [no,off]

/-- With independent parts of sizes three and five, the residual consists of one isolated vertex and a complete 3-by-4 bipartite graph missing one edge. -/
theorem adjacent_sevens_eleven_three_five_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∀ P⊆F,P.card=3 → (∀ i∈P,∀ j∈P,¬G.Adj i j) →
      (∀ i∈F\P,∀ j∈F\P,¬G.Adj i j) →
      ∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ raw (columns 0) i j=true := by
  classical
  intro F size P sub three pf qf
  have fc := (residual_edge_frame G sat.prop order cap uv du dv).1
  obtain ⟨r,e,ranked,rel⟩ := number G F P sub fc three pf qf
  have count := ElevenBipartite.measure G F e (raw r) rel
  rw [size,mass_identity] at count
  have vec : ![r 0,r 1,r 2,r 3,r 4]=r := by funext i; fin_cases i <;> rfl
  have ⟨inj,links⟩ := atlas (r 0) (r 1) (r 2) (r 3) (r 4)
    (ranked (by decide)) (ranked (by decide)) (ranked (by decide)) (ranked (by decide)) (by omega)
  rw [vec] at links
  let w := certificate (encode (r 0) (r 1) (r 2) (r 3) (r 4))
  let perm := Equiv.ofBijective w.2 ⟨inj,Finite.surjective_of_injective inj⟩
  have adj (i j) : G.Adj ((perm.trans e) i).1 ((perm.trans e) j).1 ↔ raw (columns w.1) i j=true := by
    rw [links]
    exact rel ..
  by_cases zero : w.1=0
  · exact ⟨perm.trans e,zero ▸ adj⟩
  · let k : Fin 10 := ⟨w.1.val-1,by omega⟩
    have index : (⟨k.val+1,by omega⟩ : Fin 11)=w.1 := by apply Fin.ext; dsimp [k]; omega
    exfalso
    apply adjacent_sevens_no_ten_unbalanced_models_86 G sat order mass cap uv du dv size k
    refine ⟨perm.trans e,?_⟩
    simpa only [model,index] using adj

#print axioms adjacent_sevens_eleven_three_five_86

/-- Six independent vertices in any residual with at least eleven edges force a sixteen-deletion global cut. -/
theorem adjacent_sevens_eleven_six_independent_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card≥11 →
    ∀ I⊆F,6≤I.card → (∀ i∈I,∀ j∈I,¬G.Adj i j) → ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  intro F size I sub six free
  by_contra bad
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have limit (x) (xm : x∈F) : (mask G F x).card≤5 := by
    by_contra! high
    exact bad ⟨_,AttachmentCut.residual_sixteen_cut_86 G sat order mass cap uv x xm high⟩
  have cover := (AttachmentCut.cover_count G F I sub free).2
  have h := sum_le_sum (s:=F\I) (fun x xm => limit x (mem_sdiff.mp xm).1)
  rw [sum_const,card_sdiff_of_subset sub,fc,Nat.nsmul_eq_mul] at h
  omega

#print axioms adjacent_sevens_eleven_six_independent_cut_86

omit [Fintype V] in
/-- In the unique 3-by-5 model, move the isolated vertex (number 3) to
the smaller part. The other seven vertices keep their original colors. -/
private theorem balance_model (F : Finset V) (e : Fin 8 ≃ ↥F)
    (adj : ∀ i j,G.Adj (e i).1 (e j).1 ↔ raw (columns 0) i j=true) :
    ∃ P⊆F,P.card=4 ∧ Independent G P ∧ Independent G (F\P) := by
  classical
  let S : Finset (Fin 8) := {0,1,2,3}
  let vert (i : Fin 8) := (e i).1
  let P := S.image vert
  have inj : Function.Injective vert := fun _ _ h => e.injective (Subtype.ext h)
  have mem (i) : vert i∈P ↔ i∈S := by
    constructor
    · intro h
      obtain ⟨j,jm,eq⟩ := mem_image.mp h
      exact inj eq ▸ jm
    · exact fun h => mem_image.mpr ⟨i,h,rfl⟩
  have sub : P⊆F := by
    rintro x xm
    obtain ⟨i,_,rfl⟩ := mem_image.mp xm
    exact (e i).2
  have cardP : P.card=4 := (card_image_of_injective S inj).trans (by decide)
  have off : ∀ i j : Fin 8,(i∈S ↔ j∈S) → raw (columns 0) i j=false := by decide
  have impossible (i j) (same : i∈S ↔ j∈S) : ¬ G.Adj (vert i) (vert j) := by
    intro h
    exact Bool.noConfusion ((off i j same).symm.trans ((adj i j).mp h))
  refine ⟨P,sub,cardP,?_,?_⟩
  · intro x xm y ym
    obtain ⟨i,im,rfl⟩ := mem_image.mp xm
    obtain ⟨j,jm,rfl⟩ := mem_image.mp ym
    exact impossible i j (iff_of_true im jm)
  · intro x xm y ym
    obtain ⟨xf,xp⟩ := mem_sdiff.mp xm
    obtain ⟨yf,yp⟩ := mem_sdiff.mp ym
    obtain ⟨i,ix⟩ := e.surjective ⟨x,xf⟩
    obtain ⟨j,jy⟩ := e.surjective ⟨y,yf⟩
    have hi : vert i=x := congrArg Subtype.val ix
    have hj : vert j=y := congrArg Subtype.val jy
    rw [←hi] at xp ⊢
    rw [←hj] at yp ⊢
    exact impossible i j (iff_of_false (fun h => xp ((mem i).mpr h)) (fun h => yp ((mem j).mpr h)))

/-- Every eleven-edge residual either admits two independent four-vertex
parts or the entire graph admits a cut losing at most sixteen edges. -/
theorem adjacent_sevens_eleven_balanced_or_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    (∃ P⊆F,P.card=4 ∧ (∀ i∈P,∀ j∈P,¬G.Adj i j) ∧ (∀ i∈F\P,∀ j∈F\P,¬G.Adj i j)) ∨
      ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  intro F size
  by_cases cut : ∃ c : V → Bool,lossOn G univ c≤32
  · exact Or.inr cut
  left
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have smallPart (P : Finset V) (sub : P⊆F) (hp : P.card≤4)
      (pf : Independent G P) (qf : Independent G (F\P)) :
      ∃ T⊆F,T.card=4 ∧ Independent G T ∧ Independent G (F\T) := by
    by_cases four : P.card=4
    · exact ⟨P,sub,four,pf,qf⟩
    have hi : (F\P).card≤5 := by
      by_contra! six
      exact cut (adjacent_sevens_eleven_six_independent_cut_86 G sat order mass cap uv du dv
        size.ge _ sdiff_subset six qf)
    rw [card_sdiff_of_subset sub,fc] at hi
    obtain ⟨e,adj⟩ := adjacent_sevens_eleven_three_five_86 G sat order mass cap uv du dv
      size P sub (by omega) pf qf
    exact balance_model G F e adj
  obtain ⟨color,proper⟩ := ElevenBipartite.adjacent_sevens_eleven_bipartite_86 G sat order mass cap uv du dv size
  let P := F.filter (fun i => color i=true)
  have pf : P⊆F := filter_subset ..
  have pp : Independent G P := by
    intro x xm y ym xy
    obtain ⟨xf,hx⟩ := mem_filter.mp xm
    obtain ⟨yf,hy⟩ := mem_filter.mp ym
    exact proper x xf y yf xy (hx.trans hy.symm)
  have qq : Independent G (F\P) := by
    intro x xm y ym xy
    obtain ⟨xf,xp⟩ := mem_sdiff.mp xm
    obtain ⟨yf,yp⟩ := mem_sdiff.mp ym
    have hx := Bool.eq_false_iff.mpr (fun h => xp (mem_filter.mpr ⟨xf,h⟩))
    have hy := Bool.eq_false_iff.mpr (fun h => yp (mem_filter.mpr ⟨yf,h⟩))
    exact proper x xf y yf xy (hx.trans hy.symm)
  by_cases hp : P.card≤4
  · exact smallPart P pf hp pp qq
  · have eq : F\(F\P)=P := by
      ext x
      simp only [mem_sdiff]
      exact ⟨fun h => of_not_not (fun n => h.2 ⟨h.1,n⟩),fun h => ⟨pf h,fun n => n.2 h⟩⟩
    apply smallPart (F\P) sdiff_subset _ qq (eq.symm ▸ pp)
    rw [card_sdiff_of_subset pf,fc]
    omega

#print axioms adjacent_sevens_eleven_balanced_or_cut_86

end ElevenUnbalanced
end Erdos23AdjacentNine
