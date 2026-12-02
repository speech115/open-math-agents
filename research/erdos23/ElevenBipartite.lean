import ElevenFourModels
import Mathlib.Data.Fin.Tuple.Sort

/-! The three vertices outside a degree-four vertex and its neighbours
have three potential internal edges. The four neighbours each have a
three-bit incidence row. Sorting the four rows leaves a small atlas. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenBipartite
private def leaf (i : Fin 4) : Fin 8 := ⟨4+i.val,by omega⟩
private def core (i : Fin 3) : Fin 8 := ⟨1+i.val,by omega⟩
private def pack (a b c : Bool) : Fin 8 :=
  ⟨(if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0),
    by cases a <;> cases b <;> cases c <;> decide⟩
private theorem unpack : ∀ a b c,
    (pack a b c).val.testBit 0=a ∧ (pack a b c).val.testBit 1=b ∧ (pack a b c).val.testBit 2=c := by decide
private def pop (k : Fin 8) := (if k.val.testBit 0 then 1 else 0)+
  (if k.val.testBit 1 then 1 else 0)+(if k.val.testBit 2 then 1 else 0)
private def encode (h a b c d : Fin 8) := (((h.val*8+a.val)*8+b.val)*8+c.val)*8+d.val
private inductive Result
  | triangle (a b c : Fin 8)
  | color (mask : ℕ)
  | independent (mask : ℕ)
  | shape (m : Fin 11) (perm : Fin 8 → Fin 8)
private def cert : ℕ → Result
  | 127 | 191 | 223 | 239 | 247 | 319 | 367 => .color 15
  | 375 | 439 | 607 | 623 | 631 | 671 | 687 => .color 15
  | 695 | 733 | 734 | 743 | 749 | 750 | 758 => .color 15
  | 815 | 823 | 878 | 886 | 950 | 1183 | 1199 => .color 15
  | 1207 | 1245 | 1246 | 1255 | 1261 | 1262 | 1270 => .color 15
  | 1327 | 1335 | 1389 | 1390 | 1398 | 1756 | 1765 => .color 15
  | 1766 | 1831 | 1837 | 1838 | 1846 | 2351 | 2359 => .color 15
  | 2414 | 2422 => .color 15
  | 731 | 1243 | 8411 | 8795 | 8859 | 9371 | 16603 => .color 7
  | 16987 | 17051 | 17563 | 24667 | 24731 | 25163 | 25171 => .color 7
  | 25235 | 25747 => .color 7
  | 877 | 2413 | 4461 | 4717 | 4909 | 6445 | 16749 => .color 11
  | 17005 | 17197 | 18733 | 20589 | 20781 | 21069 | 21093 => .color 11
  | 21285 | 22821 => .color 11
  | 1462 | 2486 | 4534 | 5302 | 5430 | 6454 | 8630 => .color 13
  | 9398 | 9526 | 10550 | 12470 | 12598 | 13462 | 13478 => .color 13
  | 13606 | 14630 => .color 13
  | 4159 | 4191 | 4255 | 4699 | 4701 | 4702 | 4763 => .triangle 1 2 6
  | 4765 | 4766 | 5275 | 5277 | 5278 | 12319 | 12379 => .triangle 1 2 6
  | 12381 | 12382 | 12443 | 12445 | 12446 | 12892 | 12956 => .triangle 1 2 6
  | 13468 | 20511 | 20571 | 20573 | 20574 | 20635 | 20637 => .triangle 1 2 6
  | 20638 | 21084 | 21148 | 21660 => .triangle 1 2 6
  | 4207 | 4215 | 4271 | 4279 | 4399 | 4407 | 4687 => .triangle 1 2 7
  | 4695 | 4711 | 4759 | 4775 | 4903 | 5271 | 5287 => .triangle 1 2 7
  | 5415 | 6439 | 12335 | 12343 | 12367 | 12375 | 12391 => .triangle 1 2 7
  | 12439 | 12455 | 12583 | 12875 | 12883 | 12947 | 13459 => .triangle 1 2 7
  | 20527 | 20535 | 20559 | 20567 | 20583 | 20631 | 20647 => .triangle 1 2 7
  | 20775 | 21067 | 21075 | 21139 | 21651 => .triangle 1 2 7
  | 4315 | 4317 | 4318 | 4327 | 4333 | 4334 | 4342 => .triangle 1 2 5
  | 4828 | 4837 | 4838 | 5340 | 5349 | 5350 | 12508 => .triangle 1 2 5
  | 12517 | 12518 | 13028 | 13540 | 20700 | 20709 | 20710 => .triangle 1 2 5
  | 21220 | 21732 => .triangle 1 2 5
  | 4462 => .shape 0 ![0,1,2,3,4,5,6,7]
  | 4470 => .shape 0 ![0,2,1,3,4,6,7,5]
  | 4718 => .shape 1 ![0,1,2,3,4,5,6,7]
  | 4726 => .shape 2 ![0,1,2,3,4,5,6,7]
  | 4781 => .shape 3 ![0,1,2,3,4,5,6,7]
  | 4782 => .shape 4 ![0,1,2,3,4,5,6,7]
  | 4790 => .shape 3 ![0,2,1,3,5,4,6,7]
  | 4910 => .shape 5 ![0,1,2,3,4,5,6,7]
  | 4918 => .shape 6 ![0,1,2,3,4,5,6,7]
  | 5293 => .shape 2 ![0,2,1,3,4,5,6,7]
  | 5294 => .shape 1 ![0,2,1,3,4,5,7,6]
  | 5421 => .shape 6 ![0,2,1,3,4,5,6,7]
  | 5422 => .shape 5 ![0,2,1,3,4,5,7,6]
  | 5860 | 5925 | 5926 | 14116 | 22308 => .triangle 1 2 4
  | 6446 => .shape 7 ![0,1,2,3,4,5,6,7]
  | 8255 | 8303 | 8367 | 8429 | 8430 | 8495 | 8813 => .triangle 1 3 6
  | 8814 | 8877 | 8878 | 9005 | 9006 | 9389 | 9390 => .triangle 1 3 6
  | 9517 | 9518 | 10541 | 10542 | 12397 | 12398 | 12461 => .triangle 1 3 6
  | 12462 | 12589 | 12590 | 24623 | 24685 | 24686 | 24749 => .triangle 1 3 6
  | 24750 | 24877 | 24878 => .triangle 1 3 6
  | 8287 | 8311 | 8351 | 8375 | 8413 | 8423 | 8503 => .triangle 1 3 7
  | 8783 | 8791 | 8797 | 8807 | 8855 | 8861 | 8871 => .triangle 1 3 7
  | 8933 | 8999 | 9367 | 9373 | 9383 | 9445 | 9511 => .triangle 1 3 7
  | 10021 | 10535 | 12877 | 12885 | 12901 | 12949 | 12965 => .triangle 1 3 7
  | 13093 | 13461 | 13477 | 13605 | 14629 | 24607 | 24631 => .triangle 1 3 7
  | 24655 | 24663 | 24669 | 24679 | 24727 | 24733 | 24743 => .triangle 1 3 7
  | 24805 | 24871 | 25165 | 25173 | 25189 | 25237 | 25253 => .triangle 1 3 7
  | 25381 | 25749 | 25765 | 25893 | 26917 => .triangle 1 3 7
  | 8414 => .shape 0 ![0,1,3,2,4,5,6,7]
  | 8438 => .shape 0 ![0,3,1,2,4,6,7,5]
  | 8557 | 8558 | 8566 => .triangle 1 3 5
  | 8798 => .shape 1 ![0,1,3,2,4,5,6,7]
  | 8822 => .shape 2 ![0,1,3,2,4,5,6,7]
  | 8862 => .shape 5 ![0,1,3,2,4,5,6,7]
  | 8886 => .shape 6 ![0,1,3,2,4,5,6,7]
  | 8924 => .shape 3 ![0,1,3,2,4,7,5,6]
  | 8934 => .shape 4 ![0,1,3,2,4,6,5,7]
  | 9014 => .shape 3 ![0,3,1,2,5,4,6,7]
  | 9374 => .shape 7 ![0,1,3,2,4,5,6,7]
  | 9436 => .shape 6 ![0,3,1,2,7,4,5,6]
  | 9446 => .shape 5 ![0,3,1,2,6,4,7,5]
  | 9956 => .shape 2 ![0,3,1,2,6,7,4,5]
  | 10022 => .shape 1 ![0,3,1,2,5,6,7,4]
  | 12406 => .shape 8 ![0,1,2,3,4,5,6,7]
  | 12878 => .independent 124
  | 12886 => .shape 9 ![0,1,2,3,4,5,6,7]
  | 12902 => .shape 9 ![0,1,3,2,4,5,6,7]
  | 12950 => .shape 1 ![2,0,4,3,5,6,7,1]
  | 12966 => .shape 10 ![0,1,2,3,4,5,6,7]
  | 13094 => .shape 1 ![3,0,4,2,5,6,7,1]
  | 16447 | 16503 | 16567 | 16630 | 16695 | 16758 | 17014 => .triangle 2 3 6
  | 17078 | 17206 | 17590 | 17718 | 18742 | 20598 | 20662 => .triangle 2 3 6
  | 20790 | 24694 | 24758 | 24886 => .triangle 2 3 6
  | 16479 | 16495 | 16543 | 16559 | 16606 | 16615 | 16622 => .triangle 2 3 7
  | 16687 | 16750 | 16975 | 16983 | 16990 | 16999 | 17006 => .triangle 2 3 7
  | 17047 | 17054 | 17063 | 17070 | 17126 | 17191 | 17198 => .triangle 2 3 7
  | 17559 | 17566 | 17575 | 17582 | 17638 | 17703 | 17710 => .triangle 2 3 7
  | 18214 | 18727 | 18734 | 20590 | 20654 | 20782 | 21070 => .triangle 2 3 7
  | 21078 | 21094 | 21142 | 21158 | 21286 | 21654 | 21670 => .triangle 2 3 7
  | 21798 | 22822 | 24670 | 24734 | 24806 | 25166 | 25174 => .triangle 2 3 7
  | 25190 | 25238 | 25254 | 25382 | 25750 | 25766 | 25894 => .triangle 2 3 7
  | 26918 => .triangle 2 3 7
  | 16605 => .shape 0 ![0,2,3,1,4,5,6,7]
  | 16621 => .shape 0 ![0,3,2,1,4,6,7,5]
  | 16822 => .triangle 2 3 5
  | 16989 => .shape 7 ![0,2,3,1,4,5,6,7]
  | 17053 => .shape 5 ![0,2,3,1,5,4,6,7]
  | 17069 => .shape 6 ![0,2,3,1,5,4,6,7]
  | 17116 => .shape 6 ![0,3,2,1,7,4,5,6]
  | 17125 => .shape 5 ![0,3,2,1,6,4,7,5]
  | 17565 => .shape 1 ![0,2,3,1,4,5,6,7]
  | 17581 => .shape 2 ![0,2,3,1,4,5,6,7]
  | 17628 => .shape 3 ![0,2,3,1,4,7,5,6]
  | 17637 => .shape 4 ![0,2,3,1,4,6,5,7]
  | 17709 => .shape 3 ![0,3,2,1,5,4,6,7]
  | 18148 => .shape 2 ![0,3,2,1,6,7,4,5]
  | 18213 => .shape 1 ![0,3,2,1,5,6,7,4]
  | 20653 => .shape 8 ![0,2,1,3,4,5,6,7]
  | 21077 => .shape 1 ![1,0,6,3,4,5,7,2]
  | 21141 => .shape 9 ![0,2,1,3,5,6,4,7]
  | 21157 => .shape 10 ![0,2,1,3,5,4,6,7]
  | 21653 => .independent 122
  | 21669 => .shape 9 ![0,2,3,1,4,5,6,7]
  | 21797 => .shape 1 ![3,0,4,1,5,6,7,2]
  | 24796 => .shape 8 ![0,3,1,2,4,7,5,6]
  | 25180 => .shape 1 ![1,0,7,2,4,5,6,3]
  | 25244 => .shape 10 ![0,3,1,2,7,4,5,6]
  | 25316 => .shape 9 ![0,3,1,2,6,7,4,5]
  | 25756 => .shape 1 ![2,0,7,1,4,5,6,3]
  | 25828 => .shape 9 ![0,3,2,1,6,7,4,5]
  | 26404 => .independent 230
  | 28687 | 28695 | 28699 | 28701 | 28702 | 28711 | 28717 => .triangle 1 2 3
  | 28718 | 28726 | 28747 | 28749 | 28750 | 28755 | 28757 => .triangle 1 2 3
  | 28758 | 28764 | 28773 | 28774 | 28819 | 28821 | 28822 => .triangle 1 2 3
  | 28828 | 28837 | 28838 | 28900 | 28965 | 28966 | 29257 => .triangle 1 2 3
  | 29258 | 29260 | 29266 | 29268 | 29284 | 29330 | 29332 => .triangle 1 2 3
  | 29348 | 29476 | 29842 | 29844 | 29860 | 29988 | 31012 => .triangle 1 2 3
  | _ => .color 0
private def subset (b : ℕ) : Finset (Fin 8) := univ.filter (fun i => b.testBit i.val)
private def valid (g : Fin 8 → Fin 8 → Bool) : Result → Bool
  | .triangle i j k => g i j && g i k && g j k
  | .color b => decide (∀ i j,g i j=true → b.testBit i.val≠b.testBit j.val)
  | .independent b => decide ((subset b).card=5 ∧ ∀ i∈subset b,∀ j∈subset b,g i j=false)
  | .shape m t => decide (Function.Injective t ∧ ∀ i j,model m i j=g (t i) (t j))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem atlas : ∀ h a b c d : Fin 8,a≤b → b≤c → c≤d →
    pop h+pop a+pop b+pop c+pop d=7 →
    valid (raw h ![a,b,c,d]) (cert (encode h a b c d))=true := by
  intro h a; fin_cases h <;> fin_cases a <;> decide +kernel

private theorem mass_identity (h : Fin 8) (r : Fin 4 → Fin 8) :
    (∑ i,∑ j,if raw h r i j then 1 else 0)=2*(4+pop h+pop (r 0)+pop (r 1)+pop (r 2)+pop (r 3)) := by
  have eight (f : Fin 8 → ℕ) : ∑ i,f i =
      f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+f 7)))))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  simp only [eight]
  simp +decide [raw,pop]
  omega

private theorem covers : ∀ i : Fin 8,i=0 ∨ (∃ t,i=core t) ∨ ∃ t,i=leaf t := by decide

private theorem symmetric (h : Fin 8) (r : Fin 4 → Fin 8) (i j : Fin 8) :
    raw h r i j=raw h r j i := by unfold raw; ac_rfl

private theorem core_formula (h : Fin 8) (r : Fin 4 → Fin 8) (i j : Fin 3) :
    raw h r (core i) (core j)=
      (if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then h.val.testBit 0 else
       if (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) then h.val.testBit 1 else
       if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then h.val.testBit 2 else false) := by
  fin_cases i <;> fin_cases j <;> simp [raw,core]

private theorem cross_formula (h : Fin 8) (r : Fin 4 → Fin 8) (i : Fin 3) (j : Fin 4) :
    raw h r (core i) (leaf j)=(r j).val.testBit i.val := by
  fin_cases i <;> fin_cases j <;> simp [raw,core,leaf]

open scoped Classical
open private mask neighbor_independent residual_edge_frame Independent FiveHighParts.induced_volume from AdjacentNine
open private ResidualSupports.row_card from Support13
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem number (ht : G.CliqueFree 3) (F : Finset V) (fc : F.card=8)
    {x : V} (xf : x∈F) (four : (mask G F x).card=4) :
    ∃ (h a b c d : Fin 8) (e : Fin 8 ≃ ↥F),a≤b ∧ b≤c ∧ c≤d ∧
      ∀ i j,G.Adj (e i).1 (e j).1 ↔ raw h ![a,b,c,d] i j=true := by
  classical
  let S := mask G F x
  let T := (F\S).erase x
  have sf : S⊆F := inter_subset_right
  have xs : x∉S := fun m => ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).ne rfl
  have tf : T⊆F := (erase_subset ..).trans sdiff_subset
  have tc : T.card=3 := by
    change ((F\S).erase x).card=3
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨xf,xs⟩),card_sdiff_of_subset sf,fc,four]
  let y := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans tc)).symm
  let l := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans four)).symm
  let yn (i : Fin 3) := (y i).1
  let adjBit (a b : V) := decide (G.Adj a b)
  let h := pack (adjBit (yn 0) (yn 1)) (adjBit (yn 0) (yn 2)) (adjBit (yn 1) (yn 2))
  let bits (z : V) := pack (adjBit (yn 0) z) (adjBit (yn 1) z) (adjBit (yn 2) z)
  let rows (i : Fin 4) := bits (l i).1
  let ord := Tuple.sort rows
  let z (i : Fin 4) := (l (ord i)).1
  let r (i : Fin 4) := bits (z i)
  have ranked : Monotone r := Tuple.monotone_sort rows
  let v : Fin 8 → V := ![x,yn 0,yn 1,yn 2,z 0,z 1,z 2,z 3]
  have vc (i : Fin 3) : v (core i)=yn i := by fin_cases i <;> rfl
  have vl (i : Fin 4) : v (leaf i)=z i := by fin_cases i <;> rfl
  have yf (i) : yn i∈T := (y i).2
  have zs (i) : z i∈S := (l (ord i)).2
  have vf (i) : v i∈F := by
    rcases covers i with rfl|⟨j,rfl⟩|⟨j,rfl⟩
    · exact xf
    · exact vc j ▸ tf (yf j)
    · exact vl j ▸ sf (zs j)
  let emb (i) : ↥F := ⟨v i,vf i⟩
  have sur : Function.Surjective emb := by
    intro b
    by_cases bx : b.1=x
    · exact ⟨0,Subtype.ext bx.symm⟩
    by_cases bs : b.1∈S
    · obtain ⟨i,eq⟩ := l.surjective ⟨b.1,bs⟩
      refine ⟨leaf (ord.symm i),Subtype.ext ?_⟩
      change v (leaf (ord.symm i))=b.1
      rw [vl]; simpa [z] using congrArg Subtype.val eq
    · obtain ⟨i,eq⟩ := y.surjective ⟨b.1,mem_erase.mpr ⟨bx,mem_sdiff.mpr ⟨b.2,bs⟩⟩⟩
      exact ⟨core i,Subtype.ext ((vc i).trans (congrArg Subtype.val eq))⟩
  let e := Equiv.ofBijective emb ((Fintype.bijective_iff_surjective_and_card emb).mpr ⟨sur,by simp [fc]⟩)
  let rel (i j : Fin 8) := G.Adj (v i) (v j) ↔ raw h r i j=true
  have rev (i j) (hij : rel i j) : rel j i := by
    change G.Adj (v j) (v i) ↔ raw h r j i=true
    rw [G.adj_comm,symmetric]; exact hij
  have xx : rel 0 0 := by simp [rel,v,raw]
  have xy (i) : rel 0 (core i) := by
    have yns := (mem_sdiff.mp (mem_erase.mp (yf i)).2).2
    have no : ¬G.Adj x (yn i) := fun a => yns (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr a,tf (yf i)⟩)
    change G.Adj x (v (core i)) ↔ _
    rw [vc]; fin_cases i <;> simp_all [raw,core]
  have xz (i) : rel 0 (leaf i) := by
    have yes := (G.mem_neighborFinset _ _).mp (mem_inter.mp (zs i)).1
    change G.Adj x (v (leaf i)) ↔ _
    rw [vl]; fin_cases i <;> simp_all [raw,leaf]
  have yy (i j) : rel (core i) (core j) := by
    change G.Adj (v _) (v _) ↔ _
    rw [vc,vc,core_formula]
    have hb := unpack (adjBit (yn 0) (yn 1)) (adjBit (yn 0) (yn 2)) (adjBit (yn 1) (yn 2))
    change h.val.testBit 0=_ ∧ h.val.testBit 1=_ ∧ h.val.testBit 2=_ at hb
    fin_cases i <;> fin_cases j <;> simp [hb.1,hb.2.1,hb.2.2,adjBit] <;> exact G.adj_comm ..
  have yz (i j) : rel (core i) (leaf j) := by
    change G.Adj (v _) (v _) ↔ _
    rw [vc,vl,cross_formula]
    have rb := unpack (adjBit (yn 0) (z j)) (adjBit (yn 1) (z j)) (adjBit (yn 2) (z j))
    change (r j).val.testBit 0=_ ∧ (r j).val.testBit 1=_ ∧ (r j).val.testBit 2=_ at rb
    fin_cases i <;> simp [rb.1,rb.2.1,rb.2.2,adjBit]
  have zz (i j) : rel (leaf i) (leaf j) := by
    change G.Adj (v _) (v _) ↔ _
    rw [vl,vl]
    have no := neighbor_independent G ht x (z i) (z j) (mem_inter.mp (zs i)).1 (mem_inter.mp (zs j)).1
    fin_cases i <;> fin_cases j <;> simp_all [raw,leaf]
  refine ⟨h,r 0,r 1,r 2,r 3,e,ranked (by decide : (0:Fin 4)≤1),
    ranked (by decide : (1:Fin 4)≤2),ranked (by decide : (2:Fin 4)≤3),?_⟩
  have vec : ![r 0,r 1,r 2,r 3]=r := by funext i; fin_cases i <;> rfl
  rw [vec]
  intro i j
  change rel i j
  rcases covers i with rfl|⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases covers j with rfl|⟨b,rfl⟩|⟨b,rfl⟩
  · exact xx
  · exact xy b
  · exact xz b
  · exact rev _ _ (xy a)
  · exact yy a b
  · exact yz a b
  · exact rev _ _ (xz a)
  · exact rev _ _ (yz b a)
  · exact zz a b

private theorem measure (F : Finset V) (e : Fin 8 ≃ ↥F) (g : Fin 8 → Fin 8 → Bool)
    (rel : ∀ i j,G.Adj (e i).1 (e j).1 ↔ g i j=true) :
    (∑ i,∑ j,if g i j then 1 else 0)=2*(G.induce (F:Set V)).edgeFinset.card := by
  classical
  let v (i : Fin 8) := (e i).1
  have whole : univ.image v=F := by
    ext z
    constructor
    · rintro hz; obtain ⟨i,_,rfl⟩ := mem_image.mp hz; exact (e i).2
    · intro hz; exact mem_image.mpr ⟨e.symm ⟨z,hz⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)⟩
  rw [←FiveHighParts.induced_volume]
  change _=∑ i∈F,(G.neighborFinset i∩F).card
  conv_rhs => arg 1; rw [←whole]
  rw [sum_image (fun i _ j _ eq => e.injective (Subtype.ext eq))]
  apply sum_congr rfl
  intro i _
  rw [←ResidualSupports.row_card G e (v i),card_filter]
  apply sum_congr rfl
  intro j _
  exact if_congr (rel i j).symm rfl rfl

/-- The eight common nonneighbors of adjacent degree-seven vertices are
bipartite whenever they span exactly eleven edges. -/
theorem adjacent_sevens_eleven_bipartite_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∃ c : V → Bool,∀ i∈F,∀ j∈F,G.Adj i j → c i≠c j := by
  classical
  intro F size
  by_contra bad
  obtain ⟨⟨x,xf,deg⟩,_,alpha⟩ :=
    ElevenFiveSet.adjacent_sevens_eleven_nonbipartite_four_86 G sat order mass cap uv du dv size bad
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  obtain ⟨h,a,b,c,d,e,ab,bc,cd,rel⟩ := number G sat.prop F fc xf deg
  let g := raw h ![a,b,c,d]
  let vertex (i : Fin 8) := (e i).1
  have inj : Function.Injective vertex := fun _ _ eq => e.injective (Subtype.ext eq)
  have count := measure G F e g rel
  rw [size] at count
  have eq := mass_identity h ![a,b,c,d]
  change (∑ i,∑ j,if g i j then 1 else 0)=2*(4+pop h+pop a+pop b+pop c+pop d) at eq
  have proof := atlas h a b c d ab bc cd (by omega)
  change valid g (cert (encode h a b c d))=true at proof
  cases tag : cert (encode h a b c d) with
  | triangle i j k =>
    rw [tag] at proof
    obtain ⟨⟨ij,ik⟩,jk⟩ := Bool.and_eq_true_iff.mp proof |>.imp_left Bool.and_eq_true_iff.mp
    exact sat.prop _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(rel ..).mpr ij,(rel ..).mpr ik,(rel ..).mpr jk⟩)
  | color mask =>
    rw [tag] at proof
    have col : ∀ i j,g i j=true → mask.testBit i.val≠mask.testBit j.val := of_decide_eq_true proof
    apply bad
    let paint (z : V) := if hz : z∈F then mask.testBit (e.symm ⟨z,hz⟩).val else false
    refine ⟨paint,fun i im j jm ij => ?_⟩
    let a' := e.symm ⟨i,im⟩
    let b' := e.symm ⟨j,jm⟩
    have ai : (e a').1=i := congrArg Subtype.val (e.apply_symm_apply ⟨i,im⟩)
    have bj : (e b').1=j := congrArg Subtype.val (e.apply_symm_apply ⟨j,jm⟩)
    simpa only [paint,dif_pos im,dif_pos jm] using col a' b' ((rel a' b').mp (by rwa [ai,bj]))
  | independent mask =>
    rw [tag] at proof
    obtain ⟨five,free⟩ := of_decide_eq_true proof
    let S := (subset mask).image vertex
    have sub : S⊆F := by
      intro i im; obtain ⟨t,_,rfl⟩ := mem_image.mp im; exact (e t).2
    have sc : S.card=5 := (card_image_of_injective _ inj).trans five
    have small := alpha S sub (by
      rintro i hi j hj ij
      obtain ⟨i,ai,rfl⟩ := mem_image.mp hi
      obtain ⟨j,bj,rfl⟩ := mem_image.mp hj
      exact Bool.eq_false_iff.mp (free i ai j bj) ((rel i j).mp ij))
    omega
  | shape m t =>
    rw [tag] at proof
    obtain ⟨injective,iso⟩ := of_decide_eq_true proof
    let perm := Equiv.ofBijective t ⟨injective,Finite.surjective_of_injective injective⟩
    apply adjacent_sevens_no_eleven_four_models_86 G sat order mass cap uv du dv size m
    refine ⟨perm.trans e,fun i j => ?_⟩
    change G.Adj (e (t i)).1 (e (t j)).1 ↔ model m i j=true
    rw [iso]; exact rel ..

#print axioms adjacent_sevens_eleven_bipartite_86

open private shift_into loss_compl_side from AdjacentNine
open private ElevenPartition.empty_edges from ElevenPartition

-- Vertices in the independent set T can move onto W independently.
-- Move exactly those for which this reduces the number of uncut edges.
private theorem improve (W T : Finset V) (sep : Disjoint W T) (free : Independent G T) :
    ∃ c : V → Bool,lossOn G univ c+2*∑ x∈T,(G.degree x-2*(mask G W x).card)=
      lossOn G univ (fun z => decide (z∈W)) := by
  classical
  let gain (x : V) := G.degree x-2*(mask G W x).card
  let moved := T.filter (fun x => 2*(mask G W x).card<G.degree x)
  have sub : moved⊆T := filter_subset ..
  have trim : (∑ x∈moved,gain x)=∑ x∈T,gain x := by
    rw [sum_filter]
    apply sum_congr rfl; intro x _
    split
    · rfl
    · dsimp [gain]; omega
  have total : (∑ x∈moved,gain x)+2*(∑ x∈moved,(mask G W x).card)=∑ x∈moved,G.degree x := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro x xm
    exact Nat.sub_add_cancel (Nat.le_of_lt (mem_filter.mp xm).2)
  rw [trim] at total
  refine ⟨fun z => decide (z∈W∪moved),?_⟩
  have move := shift_into G W moved (sep.mono_right sub) (fun a am b bm => free a (sub am) b (sub bm))
  change _+2*(∑ x∈T,gain x)=_
  omega

/-- Choose the better of the two orientations of a proper residual
partition, then move profitable vertices of its opposite residual side.
The right hand side 42 counts ordered edges. -/
theorem adjacent_sevens_eleven_improved_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let F := (A∪B)ᶜ
    let count (X Y : Finset V) := ∑ x∈X,(G.neighborFinset x∩Y).card
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧
      (∀ i∈P,∀ j∈P,¬G.Adj i j) ∧ (∀ i∈Q,∀ j∈Q,¬G.Adj i j) ∧
      ∃ c : V → Bool,lossOn G univ c+
        2*(∑ x∈Q,(G.degree x-2*(G.neighborFinset x∩(A∪P)).card))+
        (∑ x∈F,(8-G.degree x))+Nat.dist (count P A+count Q B) (count Q A+count P B)=42 := by
  classical
  intro A B F count size
  obtain ⟨color,proper⟩ := adjacent_sevens_eleven_bipartite_86 G sat order mass cap uv du dv size
  let side (b : Bool) := F.filter (fun i => color i=b)
  have join : side true∪side false=F := by ext i; cases h : color i <;> simp [side,h]
  have dis : Disjoint (side true) (side false) := Finset.disjoint_left.mpr (by
    intro x xt xf; exact Bool.noConfusion ((mem_filter.mp xt).2.symm.trans (mem_filter.mp xf).2))
  have ind (b) : Independent G (side b) := fun i im j jm ij =>
    proper i (mem_filter.mp im).1 j (mem_filter.mp jm).1 ij ((mem_filter.mp im).2.trans (mem_filter.mp jm).2.symm)
  let cost (P : Finset V) := lossOn G univ (fun z => decide (z∈A∪P))
  have ordered : ∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧ Independent G P ∧ Independent G Q ∧ cost P≤cost Q := by
    by_cases le : cost (side true)≤cost (side false)
    · exact ⟨_,_,join,dis,ind _,ind _,le⟩
    · exact ⟨_,_,(union_comm ..).trans join,dis.symm,ind _,ind _,le_of_not_ge le⟩
  obtain ⟨P,Q,join,sep,ip,iq,le⟩ := ordered
  have base := AttachmentCut.adjacent_sevens_orientation_identity G sat.prop order cap uv du dv P Q join sep
  change min (cost P) (cost Q)+2*(G.induce (F:Set V)).edgeFinset.card+
    (∑ i∈F,(8-G.degree i))+Nat.dist (count P A+count Q B) (count Q A+count P B)=
      64+2*((G.induce (P:Set V)).edgeFinset.card+(G.induce (Q:Set V)).edgeFinset.card) at base
  rw [min_eq_left le,size,ElevenPartition.empty_edges G P ip,ElevenPartition.empty_edges G Q iq] at base
  have qf : Q⊆F := join ▸ subset_union_right
  have aq : Disjoint A Q := Finset.disjoint_left.mpr (fun _ am qm => mem_compl.mp (qf qm) (mem_union_left B am))
  obtain ⟨c,eq⟩ := improve G (A∪P) Q (disjoint_union_left.mpr ⟨aq,sep⟩) iq
  refine ⟨P,Q,join,sep,ip,iq,c,?_⟩
  change lossOn G univ c+2*(∑ x∈Q,(G.degree x-2*(G.neighborFinset x∩(A∪P)).card))=cost P at eq
  rw [eq]
  omega

#print axioms adjacent_sevens_eleven_improved_cut_86
end ElevenBipartite
end Erdos23AdjacentNine
