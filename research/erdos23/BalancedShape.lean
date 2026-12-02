import BalancedPairs
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenBalanced
open private ElevenCubic.pack ElevenCubic.bit ElevenCubic.unpack from SubcubicCut
open private ElevenBipartite.measure from ElevenBipartite
open private mask residual_edge_frame Independent from AdjacentNine
private def encode (a b c d : Fin 16) := ((a.val*16+b.val)*16+c.val)*16+d.val
private def present (k : Fin 16) : ℕ :=
  (if k.val.testBit 0=false then 1 else 0)+(if k.val.testBit 1=false then 1 else 0)+
  (if k.val.testBit 2=false then 1 else 0)+(if k.val.testBit 3=false then 1 else 0)
-- Each sorted four-column list with five missing pairs has a certificate
-- relabeling both parts, possibly interchanging the parts.
private def certificate : ℕ → Fin 13 × (Fin 8 → Fin 8)
  | 31 => (0,![0,1,2,3,4,5,6,7])
  | 47 => (0,![1,0,2,3,4,5,6,7])
  | 55 => (1,![0,1,2,3,4,5,6,7])
  | 59 => (1,![0,1,3,2,4,5,6,7])
  | 61 => (3,![0,1,2,3,4,5,6,7])
  | 62 => (3,![1,0,2,3,4,5,6,7])
  | 79 => (0,![2,0,1,3,4,5,6,7])
  | 87 => (1,![0,2,1,3,4,5,6,7])
  | 91 => (3,![0,2,1,3,4,5,6,7])
  | 93 => (1,![0,2,3,1,4,5,6,7])
  | 94 => (3,![2,0,1,3,4,5,6,7])
  | 103 => (1,![1,2,0,3,4,5,6,7])
  | 107 => (3,![1,2,0,3,4,5,6,7])
  | 109 => (3,![2,1,0,3,4,5,6,7])
  | 110 => (1,![1,2,3,0,4,5,6,7])
  | 121 => (3,![0,3,1,2,4,5,7,6])
  | 122 => (3,![1,3,0,2,4,5,7,6])
  | 124 => (3,![2,3,0,1,4,5,7,6])
  | 143 => (0,![3,0,1,2,4,5,6,7])
  | 155 => (1,![0,3,1,2,4,5,6,7])
  | 157 => (1,![0,3,2,1,4,5,6,7])
  | 158 => (3,![3,0,1,2,4,5,6,7])
  | 171 => (1,![1,3,0,2,4,5,6,7])
  | 173 => (3,![3,1,0,2,4,5,6,7])
  | 174 => (1,![1,3,2,0,4,5,6,7])
  | 188 => (3,![3,2,0,1,4,5,7,6])
  | 205 => (1,![2,3,0,1,4,5,6,7])
  | 206 => (1,![2,3,1,0,4,5,6,7])
  | 279 => (2,![0,1,2,3,4,5,6,7])
  | 283 => (2,![0,1,3,2,4,5,6,7])
  | 285 => (2,![0,2,3,1,4,5,6,7])
  | 286 => (4,![0,1,2,3,4,5,6,7])
  | 295 => (5,![0,1,2,3,4,5,6,7])
  | 299 => (5,![0,1,3,2,4,5,6,7])
  | 301 => (6,![0,1,2,3,4,5,6,7])
  | 302 => (6,![1,0,2,3,4,6,5,7])
  | 307 => (1,![6,7,5,4,2,3,1,0])
  | 309 => (5,![6,7,5,4,3,1,2,0])
  | 310 => (7,![0,1,2,3,4,5,6,7])
  | 313 => (5,![6,7,5,4,2,1,3,0])
  | 314 => (7,![0,1,3,2,4,5,6,7])
  | 316 => (8,![0,1,2,3,4,5,6,7])
  | 327 => (5,![0,2,1,3,4,5,6,7])
  | 331 => (6,![0,2,1,3,4,5,6,7])
  | 333 => (5,![0,2,3,1,4,5,6,7])
  | 334 => (6,![2,0,1,3,4,6,5,7])
  | 341 => (1,![6,7,5,4,1,3,2,0])
  | 342 => (7,![0,2,1,3,4,5,6,7])
  | 345 => (5,![6,7,5,4,1,2,3,0])
  | 346 => (8,![0,2,1,3,4,5,6,7])
  | 348 => (7,![0,2,3,1,4,5,6,7])
  | 358 => (9,![0,1,2,3,4,5,6,7])
  | 361 => (8,![0,3,1,2,4,5,7,6])
  | 362 => (10,![0,1,2,3,4,5,6,7])
  | 364 => (10,![0,2,1,3,4,5,6,7])
  | 376 => (6,![0,3,1,2,4,5,7,6])
  | 395 => (5,![0,3,1,2,4,5,6,7])
  | 397 => (5,![0,3,2,1,4,5,6,7])
  | 398 => (6,![3,0,1,2,4,6,5,7])
  | 409 => (1,![6,7,5,4,1,2,3,0])
  | 410 => (7,![0,3,1,2,4,5,6,7])
  | 412 => (7,![0,3,2,1,4,5,6,7])
  | 426 => (9,![0,1,3,2,4,5,6,7])
  | 428 => (10,![0,3,1,2,4,5,6,7])
  | 460 => (9,![0,2,3,1,4,5,6,7])
  | 551 => (2,![1,0,2,3,4,5,6,7])
  | 555 => (2,![1,0,3,2,4,5,6,7])
  | 557 => (4,![1,0,2,3,4,5,6,7])
  | 558 => (2,![1,2,3,0,4,5,6,7])
  | 563 => (1,![6,7,5,4,2,3,0,1])
  | 565 => (7,![1,0,2,3,4,5,6,7])
  | 566 => (5,![6,7,5,4,3,0,2,1])
  | 569 => (7,![1,0,3,2,4,5,6,7])
  | 570 => (5,![6,7,5,4,2,0,3,1])
  | 572 => (8,![1,0,2,3,4,5,6,7])
  | 583 => (5,![1,2,0,3,4,5,6,7])
  | 587 => (6,![1,2,0,3,4,5,6,7])
  | 589 => (6,![2,1,0,3,4,6,5,7])
  | 590 => (5,![1,2,3,0,4,5,6,7])
  | 597 => (9,![1,0,2,3,4,5,6,7])
  | 598 => (7,![1,2,0,3,4,5,7,6])
  | 601 => (10,![1,0,2,3,4,5,6,7])
  | 602 => (8,![1,3,0,2,4,5,7,6])
  | 604 => (10,![1,2,0,3,4,5,6,7])
  | 614 => (1,![6,7,5,4,0,3,2,1])
  | 617 => (8,![1,2,0,3,4,5,6,7])
  | 618 => (5,![6,7,5,4,0,2,3,1])
  | 620 => (7,![1,2,3,0,4,5,6,7])
  | 632 => (6,![1,3,0,2,4,5,7,6])
  | 651 => (5,![1,3,0,2,4,5,6,7])
  | 653 => (6,![3,1,0,2,4,6,5,7])
  | 654 => (5,![1,3,2,0,4,5,6,7])
  | 665 => (9,![1,0,3,2,4,5,6,7])
  | 666 => (7,![1,3,0,2,4,5,7,6])
  | 668 => (10,![1,3,0,2,4,5,6,7])
  | 682 => (1,![6,7,5,4,0,2,3,1])
  | 684 => (7,![1,3,2,0,4,5,6,7])
  | 716 => (9,![1,2,3,0,4,5,6,7])
  | 820 => (9,![2,0,1,3,4,7,5,6])
  | 824 => (9,![3,0,1,2,4,7,5,6])
  | 837 => (7,![2,0,1,3,4,6,7,5])
  | 838 => (7,![2,1,0,3,4,6,7,5])
  | 841 => (10,![2,0,1,3,4,6,5,7])
  | 842 => (10,![2,1,0,3,4,6,5,7])
  | 844 => (8,![2,3,0,1,4,6,7,5])
  | 856 => (10,![3,0,1,2,4,7,5,6])
  | 872 => (10,![3,1,0,2,4,7,5,6])
  | 905 => (7,![3,0,1,2,4,6,7,5])
  | 906 => (7,![3,1,0,2,4,6,7,5])
  | 908 => (8,![3,2,0,1,4,6,7,5])
  | 1095 => (2,![2,0,1,3,4,5,6,7])
  | 1099 => (4,![2,0,1,3,4,5,6,7])
  | 1101 => (2,![2,0,3,1,4,5,6,7])
  | 1102 => (2,![2,1,3,0,4,5,6,7])
  | 1109 => (1,![6,7,5,4,1,3,0,2])
  | 1110 => (5,![6,7,5,4,3,0,1,2])
  | 1113 => (7,![2,0,3,1,4,5,6,7])
  | 1114 => (8,![2,0,1,3,4,5,6,7])
  | 1116 => (5,![6,7,5,4,1,0,3,2])
  | 1126 => (1,![6,7,5,4,0,3,1,2])
  | 1129 => (8,![2,1,0,3,4,5,6,7])
  | 1130 => (7,![2,1,3,0,4,5,6,7])
  | 1132 => (5,![6,7,5,4,0,1,3,2])
  | 1144 => (6,![2,3,0,1,4,5,7,6])
  | 1163 => (6,![3,2,0,1,4,6,5,7])
  | 1165 => (5,![2,3,0,1,4,5,6,7])
  | 1166 => (5,![2,3,1,0,4,5,6,7])
  | 1177 => (9,![2,0,3,1,4,5,6,7])
  | 1178 => (10,![2,3,0,1,4,5,6,7])
  | 1180 => (7,![2,3,0,1,4,5,7,6])
  | 1194 => (9,![2,1,3,0,4,5,6,7])
  | 1196 => (7,![2,3,1,0,4,5,7,6])
  | 1228 => (1,![6,7,5,4,0,1,3,2])
  | 1368 => (9,![3,0,2,1,4,7,5,6])
  | 1384 => (10,![3,2,0,1,4,7,5,6])
  | 1417 => (7,![3,0,2,1,4,6,7,5])
  | 1418 => (8,![3,1,0,2,4,6,7,5])
  | 1420 => (7,![3,2,0,1,4,6,7,5])
  | 1640 => (9,![3,1,2,0,4,7,5,6])
  | 1673 => (8,![3,0,1,2,4,6,7,5])
  | 1674 => (7,![3,1,2,0,4,6,7,5])
  | 1676 => (7,![3,2,1,0,4,6,7,5])
  | 1928 => (4,![3,0,1,2,4,6,7,5])
  | 2187 => (2,![3,0,1,2,4,5,6,7])
  | 2189 => (2,![3,0,2,1,4,5,6,7])
  | 2190 => (2,![3,1,2,0,4,5,6,7])
  | 2201 => (1,![6,7,5,4,1,2,0,3])
  | 2202 => (5,![6,7,5,4,2,0,1,3])
  | 2204 => (5,![6,7,5,4,1,0,2,3])
  | 2218 => (1,![6,7,5,4,0,2,1,3])
  | 2220 => (5,![6,7,5,4,0,1,2,3])
  | 2252 => (1,![6,7,5,4,0,1,2,3])
  | 4371 => (0,![7,4,5,6,2,3,1,0])
  | 4373 => (0,![7,4,5,6,1,3,2,0])
  | 4374 => (4,![7,4,5,6,3,1,2,0])
  | 4377 => (0,![7,4,5,6,1,2,3,0])
  | 4378 => (4,![7,4,5,6,2,1,3,0])
  | 4380 => (4,![7,4,5,6,1,2,3,0])
  | 4387 => (3,![7,6,4,5,2,3,1,0])
  | 4389 => (6,![7,6,4,5,3,2,1,0])
  | 4390 => (8,![7,6,4,5,3,2,1,0])
  | 4393 => (6,![7,6,4,5,2,3,1,0])
  | 4394 => (8,![7,6,4,5,2,3,1,0])
  | 4396 => (11,![0,1,2,3,4,5,6,7])
  | 4404 => (6,![6,7,4,5,3,1,2,0])
  | 4408 => (6,![6,7,4,5,2,1,3,0])
  | 4421 => (3,![7,6,4,5,1,3,2,0])
  | 4422 => (8,![7,6,4,5,3,1,2,0])
  | 4425 => (6,![7,6,4,5,1,3,2,0])
  | 4426 => (11,![0,2,1,3,4,5,6,7])
  | 4428 => (8,![7,6,4,5,1,3,2,0])
  | 4440 => (6,![6,7,4,5,1,2,3,0])
  | 4456 => (11,![0,3,1,2,4,5,7,6])
  | 4489 => (3,![7,6,4,5,1,2,3,0])
  | 4490 => (8,![7,6,4,5,2,1,3,0])
  | 4492 => (8,![7,6,4,5,1,2,3,0])
  | 4643 => (3,![7,4,5,6,2,3,0,1])
  | 4645 => (8,![7,4,5,6,3,2,0,1])
  | 4646 => (6,![7,4,5,6,3,2,0,1])
  | 4649 => (8,![7,4,5,6,2,3,0,1])
  | 4650 => (6,![7,4,5,6,2,3,0,1])
  | 4652 => (11,![1,0,2,3,5,6,4,7])
  | 4660 => (10,![7,6,4,5,3,2,0,1])
  | 4664 => (10,![7,6,4,5,2,3,0,1])
  | 4677 => (10,![5,7,4,6,3,1,0,2])
  | 4678 => (10,![4,7,5,6,3,0,1,2])
  | 4681 => (12,![0,1,2,3,4,5,6,7])
  | 4682 => (12,![1,0,2,3,5,4,6,7])
  | 4684 => (12,![2,0,1,3,6,4,5,7])
  | 4696 => (12,![0,1,3,2,4,5,7,6])
  | 4712 => (12,![1,0,3,2,5,4,7,6])
  | 4745 => (10,![5,7,4,6,2,1,0,3])
  | 4746 => (10,![4,7,5,6,2,0,1,3])
  | 4748 => (12,![3,0,1,2,6,4,5,7])
  | 4932 => (8,![5,4,6,7,3,1,0,2])
  | 4936 => (12,![0,2,3,1,4,6,7,5])
  | 5000 => (8,![5,4,6,7,2,1,0,3])
  | 5189 => (3,![7,4,5,6,1,3,0,2])
  | 5190 => (6,![7,4,5,6,3,1,0,2])
  | 5193 => (8,![7,4,5,6,1,3,0,2])
  | 5194 => (11,![2,0,1,3,5,6,4,7])
  | 5196 => (6,![7,4,5,6,1,3,0,2])
  | 5208 => (10,![7,6,4,5,1,3,0,2])
  | 5224 => (12,![2,0,3,1,5,4,7,6])
  | 5257 => (10,![5,7,4,6,1,2,0,3])
  | 5258 => (12,![3,0,2,1,6,4,5,7])
  | 5260 => (10,![4,7,5,6,1,0,2,3])
  | 5512 => (8,![5,4,6,7,1,2,0,3])
  | 5768 => (11,![3,0,1,2,6,7,4,5])
  | 6281 => (3,![7,4,5,6,1,2,0,3])
  | 6282 => (6,![7,4,5,6,2,1,0,3])
  | 6284 => (6,![7,4,5,6,1,2,0,3])
  | 8739 => (0,![7,4,5,6,2,3,0,1])
  | 8741 => (4,![7,4,5,6,3,0,2,1])
  | 8742 => (0,![7,4,5,6,0,3,2,1])
  | 8745 => (4,![7,4,5,6,2,0,3,1])
  | 8746 => (0,![7,4,5,6,0,2,3,1])
  | 8748 => (4,![7,4,5,6,0,2,3,1])
  | 8756 => (6,![6,7,4,5,3,0,2,1])
  | 8760 => (6,![6,7,4,5,2,0,3,1])
  | 8773 => (8,![7,6,4,5,3,0,2,1])
  | 8774 => (3,![7,6,4,5,0,3,2,1])
  | 8777 => (11,![1,2,0,3,4,5,6,7])
  | 8778 => (6,![7,6,4,5,0,3,2,1])
  | 8780 => (8,![7,6,4,5,0,3,2,1])
  | 8792 => (11,![1,3,0,2,4,5,7,6])
  | 8808 => (6,![6,7,4,5,0,2,3,1])
  | 8841 => (8,![7,6,4,5,2,0,3,1])
  | 8842 => (3,![7,6,4,5,0,2,3,1])
  | 8844 => (8,![7,6,4,5,0,2,3,1])
  | 9028 => (8,![5,4,6,7,3,0,1,2])
  | 9032 => (12,![1,2,3,0,4,6,7,5])
  | 9096 => (8,![5,4,6,7,2,0,1,3])
  | 9285 => (6,![7,4,5,6,3,0,1,2])
  | 9286 => (3,![7,4,5,6,0,3,1,2])
  | 9289 => (11,![2,1,0,3,5,6,4,7])
  | 9290 => (8,![7,4,5,6,0,3,1,2])
  | 9292 => (6,![7,4,5,6,0,3,1,2])
  | 9304 => (12,![2,1,3,0,5,4,7,6])
  | 9320 => (10,![7,6,4,5,0,3,1,2])
  | 9353 => (12,![3,1,2,0,6,4,5,7])
  | 9354 => (10,![5,7,4,6,0,2,1,3])
  | 9356 => (10,![4,7,5,6,0,1,2,3])
  | 9608 => (11,![3,1,0,2,6,7,4,5])
  | 9864 => (8,![5,4,6,7,0,2,1,3])
  | 10377 => (6,![7,4,5,6,2,0,1,3])
  | 10378 => (3,![7,4,5,6,0,2,1,3])
  | 10380 => (6,![7,4,5,6,0,2,1,3])
  | 13380 => (4,![4,5,6,7,3,0,1,2])
  | 13384 => (11,![2,3,0,1,5,6,7,4])
  | 13448 => (11,![3,2,0,1,6,7,5,4])
  | 14472 => (4,![4,5,6,7,2,0,1,3])
  | 17477 => (0,![7,4,5,6,1,3,0,2])
  | 17478 => (0,![7,4,5,6,0,3,1,2])
  | 17481 => (4,![7,4,5,6,1,0,3,2])
  | 17482 => (4,![7,4,5,6,0,1,3,2])
  | 17484 => (0,![7,4,5,6,0,1,3,2])
  | 17496 => (6,![6,7,4,5,1,0,3,2])
  | 17512 => (6,![6,7,4,5,0,1,3,2])
  | 17545 => (8,![7,6,4,5,1,0,3,2])
  | 17546 => (8,![7,6,4,5,0,1,3,2])
  | 17548 => (3,![7,6,4,5,0,1,3,2])
  | 17800 => (8,![5,4,6,7,1,0,2,3])
  | 18056 => (8,![5,4,6,7,0,1,2,3])
  | 18569 => (6,![7,4,5,6,1,0,2,3])
  | 18570 => (6,![7,4,5,6,0,1,2,3])
  | 18572 => (3,![7,4,5,6,0,1,2,3])
  | 22664 => (4,![4,5,6,7,1,0,2,3])
  | 26760 => (4,![4,5,6,7,0,1,2,3])
  | 34953 => (0,![7,4,5,6,1,2,0,3])
  | 34954 => (0,![7,4,5,6,0,2,1,3])
  | 34956 => (0,![7,4,5,6,0,1,2,3])
  | _ => (0,id)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem atlas : ∀ a b c d : Fin 16,a≤b → b≤c → c≤d →
    present a+present b+present c+present d=11 →
    let w := certificate (encode a b c d)
    Function.Injective w.2 ∧ ∀ i j,shape w.1 i j=raw ![a,b,c,d] (w.2 i) (w.2 j) := by
  intro a; fin_cases a <;> decide +kernel
private def small (i : Fin 4) : Fin 8 := ⟨i.val,by omega⟩
private def large (i : Fin 4) : Fin 8 := ⟨4+i.val,by omega⟩
private theorem covers : ∀ i : Fin 8,(∃ t,i=small t) ∨ ∃ t,i=large t := by decide
private theorem cross_formula (r : Fin 4 → Fin 16) (i : Fin 4) (j : Fin 4) :
    raw r (small i) (large j)= (!(r j).val.testBit i.val) := by
  fin_cases i <;> fin_cases j <;> simp [raw,small,large]
private theorem mass_identity (r : Fin 4 → Fin 16) :
    (∑ i,∑ j,if raw r i j then 1 else 0)=2*(present (r 0)+present (r 1)+present (r 2)+present (r 3)) := by
  have eight (f : Fin 8 → ℕ) : ∑ i,f i =
      f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+f 7)))))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  simp only [eight]
  simp +decide [raw,present]
  omega


open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private theorem number (F P : Finset V) (sub : P⊆F) (fc : F.card=8) (pc : P.card=4)
    (pf : Independent G P) (qf : Independent G (F\P)) :
    ∃ (r : Fin 4 → Fin 16) (e : Fin 8 ≃ ↥F),Monotone r ∧
      ∀ i j,G.Adj (e i).1 (e j).1 ↔ raw r i j=true := by
  classical
  let Q := F\P
  have qc : Q.card=4 := by rw [card_sdiff_of_subset sub,fc,pc]
  let y := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans pc)).symm
  let l := (Fintype.equivFinOfCardEq ((Fintype.card_coe Q).trans qc)).symm
  let yn (i : Fin 4) := (y i).1
  let adjBit (a b : V) := decide (¬G.Adj a b)
  let bits (z : V) := ElevenCubic.pack (fun i => adjBit (yn i) z)
  let rows (i : Fin 4) := bits (l i).1
  let ord := Tuple.sort rows
  let z (i : Fin 4) := (l (ord i)).1
  let r (i : Fin 4) := bits (z i)
  have ranked : Monotone r := Tuple.monotone_sort rows
  let v : Fin 8 → V := ![yn 0,yn 1,yn 2,yn 3,z 0,z 1,z 2,z 3]
  have vs (i : Fin 4) : v (small i)=yn i := by fin_cases i <;> rfl
  have vl (i : Fin 4) : v (large i)=z i := by fin_cases i <;> rfl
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
    have hb := ElevenCubic.unpack (fun k => adjBit (yn k) (z j)) i
    change (r j).val.testBit i.val=adjBit (yn i) (z j) at hb
    simp [hb,adjBit]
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

/-- Every balanced eleven-edge residual is the numbered graph with missing
column masks 0, 0, 1 and 15: one isolated vertex and K(3,4) minus one edge. -/
theorem adjacent_sevens_eleven_balanced_shape_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∀ P⊆F,P.card=4 → (∀ i∈P,∀ j∈P,¬G.Adj i j) → (∀ i∈F\P,∀ j∈F\P,¬G.Adj i j) →
      ∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ shape 0 i j=true := by
  classical
  intro F size P sub pc pf qf
  have fc := (residual_edge_frame G sat.prop order cap uv du dv).1
  obtain ⟨r,e,ranked,rel⟩ := number G F P sub fc pc pf qf
  have count := ElevenBipartite.measure G F e (raw r) rel
  rw [size,mass_identity] at count
  have vec : ![r 0,r 1,r 2,r 3]=r := by funext i; fin_cases i <;> rfl
  obtain ⟨inj,links⟩ := atlas (r 0) (r 1) (r 2) (r 3)
    (ranked (by decide)) (ranked (by decide)) (ranked (by decide)) (by omega)
  rw [vec] at links
  let w := certificate (encode (r 0) (r 1) (r 2) (r 3))
  let perm := Equiv.ofBijective w.2 ⟨inj,Finite.surjective_of_injective inj⟩
  have adj (i j) : G.Adj ((perm.trans e) i).1 ((perm.trans e) j).1 ↔ shape w.1 i j=true := by
    rw [links]
    exact rel ..
  have zero := adjacent_sevens_eleven_balanced_model_86 G sat order mass cap uv du dv size w.1 ⟨perm.trans e,adj⟩
  exact ⟨perm.trans e,zero ▸ adj⟩
#print axioms adjacent_sevens_eleven_balanced_shape_86
/-- Without an isolated vertex among the eight common nonneighbors,
eleven residual edges suffice for a global cut with at most sixteen deletions. -/
theorem adjacent_sevens_eleven_no_isolate_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    (∀ x∈F,∃ y∈F,G.Adj x y) → ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  intro F size noIso
  obtain ⟨P,sub,four,pf,qf⟩|cut := ElevenUnbalanced.adjacent_sevens_eleven_balanced_or_cut_86 G sat order mass cap uv du dv size
  · obtain ⟨e,adj⟩ := adjacent_sevens_eleven_balanced_shape_86 G sat order mass cap uv du dv size P sub four pf qf
    obtain ⟨y,ym,xy⟩ := noIso (e 7).1 (e 7).2
    obtain ⟨j,jy⟩ := e.surjective ⟨y,ym⟩
    have off : ∀ j,shape 0 7 j=false := by decide
    exact False.elim (Bool.noConfusion ((off j).symm.trans ((adj 7 j).mp ((congrArg Subtype.val jy).symm ▸ xy))))
  · exact cut
#print axioms adjacent_sevens_eleven_no_isolate_cut_86
end ElevenBalanced
end Erdos23AdjacentNine
