import SubdivisionPalette14
namespace Erdos23AdjacentNine.SubdivisionCases14
open SubdivisionPalette14
open FourWingPalette14 (Starts)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
private theorem e0g2094624 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 2094624 :=
  leaf 7 19 (by decide +kernel)
private theorem e0g2094368 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 2094368 :=
  leaf 56 46 (by decide +kernel)
private theorem e0g1832480 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1832480 :=
  leaf 7 19 (by decide +kernel)
private theorem e0g1831712 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1831712 :=
  leaf 56 44 (by decide +kernel)
private theorem e0g1308448 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1308448 :=
  leaf 7 15 (by decide +kernel)
private theorem e0g1832736 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1832736 :=
  split 1 4 6 (by decide) e0g1832480 e0g1831712 e0g1308448
private theorem e0g2094880 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 2094880 :=
  split 1 4 5 (by decide) e0g2094624 e0g2094368 e0g1832736
private theorem e0g2094864 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 2094864 :=
  leaf 56 44 (by decide +kernel)
private theorem e0g1046320 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1046320 :=
  leaf 7 19 (by decide +kernel)
private theorem e0g2094896 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 2094896 :=
  split 0 5 6 (by decide) e0g2094880 e0g2094864 e0g1046320
private theorem e0g2094600 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 2094600 :=
  leaf 56 44 (by decide +kernel)
private theorem e0g2094344 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 2094344 :=
  leaf 56 46 (by decide +kernel)
private theorem e0g1832456 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1832456 :=
  leaf 56 44 (by decide +kernel)
private theorem e0g1831688 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1831688 :=
  leaf 56 44 (by decide +kernel)
private theorem e0g1308424 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1308424 :=
  leaf 7 15 (by decide +kernel)
private theorem e0g1832712 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1832712 :=
  split 1 4 6 (by decide) e0g1832456 e0g1831688 e0g1308424
private theorem e0g2094856 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 2094856 :=
  split 1 4 5 (by decide) e0g2094600 e0g2094344 e0g1832712
private theorem e0g1570600 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1570600 :=
  leaf 56 45 (by decide +kernel)
private theorem e0g2094888 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 2094888 :=
  split 0 4 6 (by decide) e0g2094880 e0g2094856 e0g1570600
private theorem e0g1832720 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1832720 :=
  leaf 56 44 (by decide +kernel)
private theorem e0g784176 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 784176 :=
  leaf 7 15 (by decide +kernel)
private theorem e0g1832752 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1832752 :=
  split 0 5 6 (by decide) e0g1832736 e0g1832720 e0g784176
private theorem e0g1832472 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1832472 :=
  leaf 56 44 (by decide +kernel)
private theorem e0g1831704 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1831704 :=
  leaf 56 44 (by decide +kernel)
private theorem e0g1308440 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1308440 :=
  leaf 7 15 (by decide +kernel)
private theorem e0g1832728 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1832728 :=
  split 1 4 6 (by decide) e0g1832472 e0g1831704 e0g1308440
private theorem e0g1308472 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1308472 :=
  leaf 7 15 (by decide +kernel)
private theorem e0g1832760 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 1832760 :=
  split 0 4 6 (by decide) e0g1832752 e0g1832728 e0g1308472
private theorem e0g2094904 : Certified [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] 2094904 :=
  split 0 4 5 (by decide) e0g2094896 e0g2094888 e0g1832760
theorem e0 : Good [17891328, 17891328, 16777233, 16777233, 4096, 256, 0] :=
  ⟨2094904,by decide +kernel,e0g2094904⟩
private theorem e1g2094112 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094112 :=
  leaf 7 51 (by decide +kernel)
private theorem e1g2081312 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2081312 :=
  leaf 56 44 (by decide +kernel)
private theorem e1g2073120 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2073120 :=
  leaf 7 51 (by decide +kernel)
private theorem e1g1040928 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1040928 :=
  leaf 7 23 (by decide +kernel)
private theorem e1g2089504 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2089504 :=
  split 2 5 6 (by decide) e1g2081312 e1g2073120 e1g1040928
private theorem e1g2085408 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2085408 :=
  leaf 56 44 (by decide +kernel)
private theorem e1g1831456 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1831456 :=
  leaf 7 51 (by decide +kernel)
private theorem e1g2093600 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2093600 :=
  split 2 4 5 (by decide) e1g2089504 e1g2085408 e1g1831456
private theorem e1g1041952 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1041952 :=
  leaf 7 23 (by decide +kernel)
private theorem e1g1037856 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1037856 :=
  leaf 7 19 (by decide +kernel)
private theorem e1g783904 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 783904 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1046048 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1046048 :=
  split 2 4 5 (by decide) e1g1041952 e1g1037856 e1g783904
private theorem e1g2094624 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094624 :=
  split 1 5 6 (by decide) e1g2094112 e1g2093600 e1g1046048
private theorem e1g2089248 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2089248 :=
  leaf 56 28 (by decide +kernel)
private theorem e1g2081056 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2081056 :=
  leaf 56 28 (by decide +kernel)
private theorem e1g2068768 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2068768 :=
  leaf 7 51 (by decide +kernel)
private theorem e1g1560864 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1560864 :=
  leaf 7 39 (by decide +kernel)
private theorem e1g2085152 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2085152 :=
  split 2 4 6 (by decide) e1g2081056 e1g2068768 e1g1560864
private theorem e1g1831200 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1831200 :=
  leaf 7 51 (by decide +kernel)
private theorem e1g2093344 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2093344 :=
  split 2 4 5 (by decide) e1g2089248 e1g2085152 e1g1831200
private theorem e1g1565984 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1565984 :=
  leaf 7 35 (by decide +kernel)
private theorem e1g1561888 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1561888 :=
  leaf 7 39 (by decide +kernel)
private theorem e1g1307936 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1307936 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1570080 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1570080 :=
  split 2 4 5 (by decide) e1g1565984 e1g1561888 e1g1307936
private theorem e1g2094368 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094368 :=
  split 1 4 6 (by decide) e1g2094112 e1g2093344 e1g1570080
private theorem e1g1832480 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1832480 :=
  leaf 7 51 (by decide +kernel)
private theorem e1g1831712 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1831712 :=
  leaf 67 49 (by decide +kernel)
private theorem e1g1308448 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1308448 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1832736 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1832736 :=
  split 1 4 6 (by decide) e1g1832480 e1g1831712 e1g1308448
private theorem e1g2094880 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094880 :=
  split 1 4 5 (by decide) e1g2094624 e1g2094368 e1g1832736
private theorem e1g2081808 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2081808 :=
  leaf 56 44 (by decide +kernel)
private theorem e1g2073616 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2073616 :=
  leaf 7 51 (by decide +kernel)
private theorem e1g1041424 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1041424 :=
  leaf 7 23 (by decide +kernel)
private theorem e1g2090000 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2090000 :=
  split 2 5 6 (by decide) e1g2081808 e1g2073616 e1g1041424
private theorem e1g2085904 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2085904 :=
  leaf 56 44 (by decide +kernel)
private theorem e1g1831952 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1831952 :=
  leaf 7 51 (by decide +kernel)
private theorem e1g2094096 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094096 :=
  split 2 4 5 (by decide) e1g2090000 e1g2085904 e1g1831952
private theorem e1g2093584 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2093584 :=
  leaf 56 44 (by decide +kernel)
private theorem e1g1041936 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1041936 :=
  leaf 7 23 (by decide +kernel)
private theorem e1g1037840 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1037840 :=
  leaf 7 19 (by decide +kernel)
private theorem e1g783888 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 783888 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1046032 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1046032 :=
  split 2 4 5 (by decide) e1g1041936 e1g1037840 e1g783888
private theorem e1g2094608 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094608 :=
  split 1 5 6 (by decide) e1g2094096 e1g2093584 e1g1046032
private theorem e1g2089232 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2089232 :=
  leaf 56 28 (by decide +kernel)
private theorem e1g2085136 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2085136 :=
  leaf 56 44 (by decide +kernel)
private theorem e1g1827088 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1827088 :=
  leaf 56 28 (by decide +kernel)
private theorem e1g1814800 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1814800 :=
  leaf 7 51 (by decide +kernel)
private theorem e1g1306896 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1306896 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1831184 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1831184 :=
  split 2 4 6 (by decide) e1g1827088 e1g1814800 e1g1306896
private theorem e1g2093328 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2093328 :=
  split 2 4 5 (by decide) e1g2089232 e1g2085136 e1g1831184
private theorem e1g1570064 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1570064 :=
  leaf 56 46 (by decide +kernel)
private theorem e1g2094352 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094352 :=
  split 1 4 6 (by decide) e1g2094096 e1g2093328 e1g1570064
private theorem e1g1831440 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1831440 :=
  leaf 56 44 (by decide +kernel)
private theorem e1g1832464 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1832464 :=
  split 1 5 6 (by decide) e1g1831952 e1g1831440 e1g783888
private theorem e1g1827600 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1827600 :=
  leaf 56 60 (by decide +kernel)
private theorem e1g1815312 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1815312 :=
  leaf 67 48 (by decide +kernel)
private theorem e1g1307408 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1307408 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1831696 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1831696 :=
  split 2 4 6 (by decide) e1g1827600 e1g1815312 e1g1307408
private theorem e1g1308432 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1308432 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1832720 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1832720 :=
  split 1 4 6 (by decide) e1g1832464 e1g1831696 e1g1308432
private theorem e1g2094864 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094864 :=
  split 1 4 5 (by decide) e1g2094608 e1g2094352 e1g1832720
private theorem e1g1041968 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1041968 :=
  leaf 7 23 (by decide +kernel)
private theorem e1g1037872 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1037872 :=
  leaf 7 19 (by decide +kernel)
private theorem e1g783920 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 783920 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1046064 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1046064 :=
  split 2 4 5 (by decide) e1g1041968 e1g1037872 e1g783920
private theorem e1g1041456 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1041456 :=
  leaf 7 23 (by decide +kernel)
private theorem e1g1037360 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1037360 :=
  leaf 7 19 (by decide +kernel)
private theorem e1g783408 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 783408 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1045552 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1045552 :=
  split 2 4 5 (by decide) e1g1041456 e1g1037360 e1g783408
private theorem e1g1044784 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1044784 :=
  leaf 56 29 (by decide +kernel)
private theorem e1g521520 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 521520 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1045808 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1045808 :=
  split 1 4 6 (by decide) e1g1045552 e1g1044784 e1g521520
private theorem e1g784176 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 784176 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1046320 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1046320 :=
  split 1 4 5 (by decide) e1g1046064 e1g1045808 e1g784176
private theorem e1g2094896 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094896 :=
  split 0 5 6 (by decide) e1g2094880 e1g2094864 e1g1046320
private theorem e1g2089992 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2089992 :=
  leaf 56 28 (by decide +kernel)
private theorem e1g2081800 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2081800 :=
  leaf 56 28 (by decide +kernel)
private theorem e1g2069512 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2069512 :=
  leaf 7 51 (by decide +kernel)
private theorem e1g1561608 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1561608 :=
  leaf 7 39 (by decide +kernel)
private theorem e1g2085896 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2085896 :=
  split 2 4 6 (by decide) e1g2081800 e1g2069512 e1g1561608
private theorem e1g1831944 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1831944 :=
  leaf 7 51 (by decide +kernel)
private theorem e1g2094088 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094088 :=
  split 2 4 5 (by decide) e1g2089992 e1g2085896 e1g1831944
private theorem e1g2089480 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2089480 :=
  leaf 56 28 (by decide +kernel)
private theorem e1g2085384 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2085384 :=
  leaf 56 44 (by decide +kernel)
private theorem e1g1827336 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1827336 :=
  leaf 56 28 (by decide +kernel)
private theorem e1g1815048 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1815048 :=
  leaf 7 51 (by decide +kernel)
private theorem e1g1307144 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1307144 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1831432 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1831432 :=
  split 2 4 6 (by decide) e1g1827336 e1g1815048 e1g1307144
private theorem e1g2093576 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2093576 :=
  split 2 4 5 (by decide) e1g2089480 e1g2085384 e1g1831432
private theorem e1g1046024 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1046024 :=
  leaf 56 30 (by decide +kernel)
private theorem e1g2094600 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094600 :=
  split 1 5 6 (by decide) e1g2094088 e1g2093576 e1g1046024
private theorem e1g2093320 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2093320 :=
  leaf 56 28 (by decide +kernel)
private theorem e1g1565960 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1565960 :=
  leaf 7 35 (by decide +kernel)
private theorem e1g1561864 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1561864 :=
  leaf 7 39 (by decide +kernel)
private theorem e1g1307912 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1307912 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1570056 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1570056 :=
  split 2 4 5 (by decide) e1g1565960 e1g1561864 e1g1307912
private theorem e1g2094344 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094344 :=
  split 1 4 6 (by decide) e1g2094088 e1g2093320 e1g1570056
private theorem e1g783880 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 783880 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1832456 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1832456 :=
  split 1 5 6 (by decide) e1g1831944 e1g1831432 e1g783880
private theorem e1g1827592 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1827592 :=
  leaf 56 28 (by decide +kernel)
private theorem e1g1815304 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1815304 :=
  leaf 67 48 (by decide +kernel)
private theorem e1g1307400 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1307400 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1831688 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1831688 :=
  split 2 4 6 (by decide) e1g1827592 e1g1815304 e1g1307400
private theorem e1g1308424 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1308424 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1832712 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1832712 :=
  split 1 4 6 (by decide) e1g1832456 e1g1831688 e1g1308424
private theorem e1g2094856 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094856 :=
  split 1 4 5 (by decide) e1g2094600 e1g2094344 e1g1832712
private theorem e1g1565736 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1565736 :=
  leaf 7 35 (by decide +kernel)
private theorem e1g1561640 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1561640 :=
  leaf 7 39 (by decide +kernel)
private theorem e1g1307688 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1307688 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1569832 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1569832 :=
  split 2 4 5 (by decide) e1g1565736 e1g1561640 e1g1307688
private theorem e1g1569320 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1569320 :=
  leaf 56 45 (by decide +kernel)
private theorem e1g521768 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 521768 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1570344 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1570344 :=
  split 1 5 6 (by decide) e1g1569832 e1g1569320 e1g521768
private theorem e1g1565992 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1565992 :=
  leaf 7 35 (by decide +kernel)
private theorem e1g1561896 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1561896 :=
  leaf 7 39 (by decide +kernel)
private theorem e1g1307944 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1307944 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1570088 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1570088 :=
  split 2 4 5 (by decide) e1g1565992 e1g1561896 e1g1307944
private theorem e1g1308456 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1308456 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1570600 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1570600 :=
  split 1 4 5 (by decide) e1g1570344 e1g1570088 e1g1308456
private theorem e1g2094888 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094888 :=
  split 0 4 6 (by decide) e1g2094880 e1g2094856 e1g1570600
private theorem e1g1832752 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1832752 :=
  split 0 5 6 (by decide) e1g1832736 e1g1832720 e1g784176
private theorem e1g1831960 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1831960 :=
  leaf 67 50 (by decide +kernel)
private theorem e1g1827352 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1827352 :=
  leaf 56 60 (by decide +kernel)
private theorem e1g1815064 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1815064 :=
  leaf 67 48 (by decide +kernel)
private theorem e1g1307160 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1307160 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1831448 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1831448 :=
  split 2 4 6 (by decide) e1g1827352 e1g1815064 e1g1307160
private theorem e1g783896 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 783896 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1832472 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1832472 :=
  split 1 5 6 (by decide) e1g1831960 e1g1831448 e1g783896
private theorem e1g1827608 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1827608 :=
  leaf 56 60 (by decide +kernel)
private theorem e1g1815320 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1815320 :=
  leaf 67 48 (by decide +kernel)
private theorem e1g1307416 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1307416 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1831704 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1831704 :=
  split 2 4 6 (by decide) e1g1827608 e1g1815320 e1g1307416
private theorem e1g1308440 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1308440 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1832728 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1832728 :=
  split 1 4 6 (by decide) e1g1832472 e1g1831704 e1g1308440
private theorem e1g1308472 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1308472 :=
  leaf 7 15 (by decide +kernel)
private theorem e1g1832760 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 1832760 :=
  split 0 4 6 (by decide) e1g1832752 e1g1832728 e1g1308472
private theorem e1g2094904 : Certified [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] 2094904 :=
  split 0 4 5 (by decide) e1g2094896 e1g2094888 e1g1832760
theorem e1 : Good [17891328, 17891328, 16777233, 16777233, 4352, 0, 0] :=
  ⟨2094904,by decide +kernel,e1g2094904⟩
#print axioms e1
end Erdos23AdjacentNine.SubdivisionCases14
