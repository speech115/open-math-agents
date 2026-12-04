import TwinHubBudget22
import TwinLeafRows22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwinLeafLedger22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open private N symN from Deficit85
open private mask mask_add Independent FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem transpose (A L : Finset V) :
    (∑ x∈A,(mask G L x).card)=∑ y∈L,(mask G A y).card := by
  classical
  have row (i : V) (Z : Finset V) : (mask G Z i).card=∑ j∈Z,if G.Adj i j then (1:ℕ) else 0 := by
    rw [sum_boole]; congr 1; ext j; simp [mask,and_comm]
  simp_rw [row]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [G.adj_comm j i]))

/-- The three non-hub outer vertices have 24 total degree and ten exterior
incidences. A full row missing both centres can contribute at most one of
their fourteen required incidences from A. -/
theorem ledger {A B : Finset V} (F : Frame G A B) (m : edgesOn G B=22)
    {p q h : V} (ne : p≠q) (same : N G p=N G q)
    (dp : (mask G B p).card=5) (ix : Independent G (mask G B p))
    (hd : h∈B\mask G B p) (pm : p∈(B\mask G B p).erase h) (qm : q∈(B\mask G B p).erase h)
    (pc : ((B\mask G B p).erase h).card=5)
    (hx : (mask G (mask G B p) h).card=2) (dh : (mask G (B\mask G B p) h).card=2)
    (allFull : ∀ x∈(B\mask G B p).erase h,G.degree x=8)
    (full : ∀ x∈mask G B p,(mask G B x).card=4) :
    let L := (B\mask G B p).erase h\{p,q}
    L⊆B ∧ L.card=3 ∧ (∑ u∈A,(mask G L u).card)=14 ∧
    ∀ S⊆B,S.card=5 → Independent G S → p∉S → q∉S → (S∩L).card≤1 := by
  classical
  let X := mask G B p
  let D := B\X
  let C : Finset V := {p,q}
  let O := D\C
  let P := D.erase h
  let L := P\C
  have xb : X⊆B := inter_subset_right
  have db : D⊆B := sdiff_subset
  have xd : Disjoint X D := disjoint_sdiff_self_right
  have cov : X∪D=B := union_sdiff_of_subset xb
  have cp : C⊆P := insert_subset pm (singleton_subset_iff.mpr qm)
  have cd := cp.trans (erase_subset h D)
  have cc : C.card=2 := card_pair ne
  have lc : L.card=3 := by rw [show L=P\C from rfl,card_sdiff_of_subset cp,pc,cc]
  have six : D.card=6 := by rw [show D=B\X from rfl,card_sdiff_of_subset xb,F.sizeB,dp]
  have oc : O.card=4 := by rw [show O=D\C from rfl,card_sdiff_of_subset cd,six,cc]
  have lb : L⊆B := sdiff_subset.trans ((erase_subset _ _).trans db)
  have od : C∪O=D := union_sdiff_of_subset cd
  have pp : C∪L=P := union_sdiff_of_subset cp
  have co : Disjoint C O := disjoint_sdiff_self_right
  have cl : Disjoint C L := disjoint_sdiff_self_right
  have ho : h∈O := mem_sdiff.mpr ⟨hd,fun hc => (mem_erase.mp (cp hc)).1 rfl⟩
  have leq : L=O.erase h := by ext; simp only [L,P,O,mem_sdiff,mem_erase]; tauto
  have xpq (x) (xm : x∈X) : C⊆N G x := by
    have px : x∈N G p := (mem_inter.mp xm).1
    exact insert_subset (symN G px) (singleton_subset_iff.mpr (symN G (same ▸ px : x∈N G q)))
  have xo (x) (xm : x∈X) : (mask G O x).card=2 := by
    have none : mask G X x=∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      ix x xm y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    have both : mask G C x=C := inter_eq_right.mpr (xpq x xm)
    have dx := full x xm
    rw [←cov,mask_add G x X D xd,←od,mask_add G x C O co,none,both,card_empty,cc] at dx
    omega
  have hmiss (y) (ym : y∈mask G D h) : y∉C := by
    intro cm
    have yh := symN G (mem_inter.mp ym).1
    rcases mem_insert.mp cm with rfl|z
    · exact (mem_sdiff.mp hd).2 (mem_inter.mpr ⟨yh,db hd⟩)
    · obtain rfl := mem_singleton.mp z
      exact (mem_sdiff.mp hd).2 (mem_inter.mpr ⟨(show h∈N G p from same.symm ▸ yh),db hd⟩)
  have hl : mask G L h=mask G D h := by
    apply Subset.antisymm (fun y ym => mem_inter.mpr ⟨(mem_inter.mp ym).1,(mem_erase.mp (mem_sdiff.mp (mem_inter.mp ym).2).1).2⟩)
    intro y ym
    exact mem_inter.mpr ⟨(mem_inter.mp ym).1,mem_sdiff.mpr ⟨mem_erase.mpr ⟨
      (show G.Adj h y from (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1).ne.symm,(mem_inter.mp ym).2⟩,hmiss y ym⟩⟩
  refine ⟨lb,lc,?_,?_⟩
  · let d := fun x => (mask G B x).card
    have twin : mask G B q=X := congrArg (fun U : Finset V => U∩B) same.symm
    have ct : (∑ x∈C,d x)=10 := by rw [show C={p,q} from rfl,sum_pair ne]; change (mask G B p).card+(mask G B q).card=10; rw [twin,dp]
    have xt : (∑ x∈X,d x)=20 := by rw [sum_congr rfl full,sum_const,Nat.nsmul_eq_mul,dp]
    have hub : d h=4 := by change (mask G B h).card=4; rw [←cov,mask_add G h X D xd,hx,dh]
    have total := FiveHighParts.induced_volume G B
    change (∑ x∈B,d x)=2*edgesOn G B at total
    rw [m,←cov,sum_union xd,xt,←sum_erase_add D d hd,hub,←show C∪L=D.erase h from pp,sum_union cl,ct] at total
    have all := sum_congr (s₁:=L) rfl (fun x xm => F.degreeB x (lb xm))
    rw [sum_congr rfl (fun x (xm : x∈L) => allFull x (mem_sdiff.mp xm).1),sum_const,Nat.nsmul_eq_mul,lc,sum_add_distrib] at all
    change 3*8=(∑ x∈L,(mask G A x).card)+∑ x∈L,d x at all
    change (∑ x∈A,(mask G L x).card)=14
    rw [transpose]; omega
  · intro S sb sc si np nq
    have span : S⊆X∪O := by
      intro y ym
      rcases mem_union.mp (cov.symm ▸ sb ym : y∈X∪D) with x|d
      · exact mem_union_left _ x
      · exact mem_union_right _ (mem_sdiff.mpr ⟨d,fun m => (mem_insert.mp m).elim
          (fun eq => np (eq ▸ ym)) (fun sm => nq (mem_singleton.mp sm ▸ ym))⟩)
    exact TwinLeafRows22.sparse G (xd.mono_right sdiff_subset) ho leq oc xo hx ((congrArg Finset.card hl).trans dh) span sc si

#print axioms ledger
end Erdos23AdjacentNine.TwinLeafLedger22
