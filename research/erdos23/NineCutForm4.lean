import NinePalette15
namespace Erdos23AdjacentNine.NineCutForm4
open NinePalette15
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g5 : Group 4 [] 8 ((alphabet 4).drop 4) 69485090 :=
  closeGroup [] (by decide +kernel)
private theorem g6 : Group 4 [16781328] 7 ((alphabet 4).drop 3) 52703762 :=
  closeGroup [] (by decide +kernel)
private theorem g4 : Group 4 [] 8 ((alphabet 4).drop 3) 69485090 :=
  fork (a:=16781328) (tail:=(alphabet 4).drop 4) g5 g6
private theorem g9 : Group 4 [16842752] 7 ((alphabet 4).drop 4) 52642338 :=
  closeGroup [] (by decide +kernel)
private theorem g10 : Group 4 [16842752,16781328] 6 ((alphabet 4).drop 3) 35861010 :=
  closeGroup [] (by decide +kernel)
private theorem g8 : Group 4 [16842752] 7 ((alphabet 4).drop 3) 52642338 :=
  fork (a:=16781328) (tail:=(alphabet 4).drop 4) g9 g10
private theorem g11 : Group 4 [16842752,16842752] 6 ((alphabet 4).drop 2) 35799586 :=
  closeGroup [(126670944,14,51),(126670944,14,51),(126670944,14,51)] (by decide +kernel)
private theorem g7 : Group 4 [16842752] 7 ((alphabet 4).drop 2) 52642338 :=
  fork (a:=16842752) (tail:=(alphabet 4).drop 3) g8 g11
private theorem g3 : Group 4 [] 8 ((alphabet 4).drop 2) 69485090 :=
  fork (a:=16842752) (tail:=(alphabet 4).drop 3) g4 g7
private theorem g15 : Group 4 [16842753] 7 ((alphabet 4).drop 4) 52642337 :=
  closeGroup [] (by decide +kernel)
private theorem g16 : Group 4 [16842753,16781328] 6 ((alphabet 4).drop 3) 35861009 :=
  closeGroup [] (by decide +kernel)
private theorem g14 : Group 4 [16842753] 7 ((alphabet 4).drop 3) 52642337 :=
  fork (a:=16781328) (tail:=(alphabet 4).drop 4) g15 g16
private theorem g17 : Group 4 [16842753,16842752] 6 ((alphabet 4).drop 2) 35799585 :=
  closeGroup [(126670944,14,51),(51172432,14,51),(126670944,14,51),(51172432,14,51),(126670944,14,51)] (by decide +kernel)
private theorem g13 : Group 4 [16842753] 7 ((alphabet 4).drop 2) 52642337 :=
  fork (a:=16842752) (tail:=(alphabet 4).drop 3) g14 g17
private theorem g19 : Group 4 [16842753,16842753] 6 ((alphabet 4).drop 2) 35799584 :=
  closeGroup [(126670944,14,51),(51172432,14,51),(126670944,14,51),(126666264,89,48),(51172432,14,51),(126670944,14,51)] (by decide +kernel)
private theorem g20 : Group 4 [16842753,16842753,16842753] 5 ((alphabet 4).drop 1) 18956831 :=
  closeGroup [] (by decide +kernel)
private theorem g18 : Group 4 [16842753,16842753] 6 ((alphabet 4).drop 1) 35799584 :=
  fork (a:=16842753) (tail:=(alphabet 4).drop 2) g19 g20
private theorem g12 : Group 4 [16842753] 7 ((alphabet 4).drop 1) 52642337 :=
  fork (a:=16842753) (tail:=(alphabet 4).drop 2) g13 g18
private theorem g2 : Group 4 [] 8 ((alphabet 4).drop 1) 69485090 :=
  fork (a:=16842753) (tail:=(alphabet 4).drop 2) g3 g12
private theorem g25 : Group 4 [16846848] 7 ((alphabet 4).drop 4) 52638242 :=
  closeGroup [] (by decide +kernel)
private theorem g26 : Group 4 [16846848,16781328] 6 ((alphabet 4).drop 3) 35856914 :=
  closeGroup [] (by decide +kernel)
private theorem g24 : Group 4 [16846848] 7 ((alphabet 4).drop 3) 52638242 :=
  fork (a:=16781328) (tail:=(alphabet 4).drop 4) g25 g26
private theorem g28 : Group 4 [16846848,16842752] 6 ((alphabet 4).drop 3) 35795490 :=
  closeGroup [(129816576,14,59),(129554432,14,59),(128768000,78,50),(128899136,78,50),(129816576,14,59),(54055952,14,27),(129554432,14,59),(129816576,78,50),(186504208,78,112),(128768064,78,50),(128899136,78,50),(186504208,78,112),(128899136,78,50)] (by decide +kernel)
private theorem g29 : Group 4 [16846848,16842752,16842752] 5 ((alphabet 4).drop 2) 18952738 :=
  closeGroup [(126852112,14,55),(126852112,14,55)] (by decide +kernel)
private theorem g27 : Group 4 [16846848,16842752] 6 ((alphabet 4).drop 2) 35795490 :=
  fork (a:=16842752) (tail:=(alphabet 4).drop 3) g28 g29
private theorem g23 : Group 4 [16846848] 7 ((alphabet 4).drop 2) 52638242 :=
  fork (a:=16842752) (tail:=(alphabet 4).drop 3) g24 g27
private theorem g33 : Group 4 [16846848,16842753] 6 ((alphabet 4).drop 4) 35795489 :=
  closeGroup [(129816576,14,59),(129816576,14,59),(52220944,78,50),(128768000,78,50),(128899136,78,50)] (by decide +kernel)
private theorem g35 : Group 4 [16846848,16842753,16781328] 5 ((alphabet 4).drop 4) 19014161 :=
  closeGroup [(54318096,14,27),(129816576,14,59),(54318096,14,27),(129816576,14,59),(54318096,78,50),(129816576,78,50),(186504208,78,114),(186504208,78,114),(187487312,38,95),(128768064,78,50),(128899136,78,50)] (by decide +kernel)
private theorem g36 : Group 4 [16846848,16842753,16781328,16781328] 4 ((alphabet 4).drop 3) 2232833 :=
  closeGroup [(128894488,37,79),(186504208,78,114),(186504208,78,114),(187618384,37,79),(128899136,78,50)] (by decide +kernel)
private theorem g34 : Group 4 [16846848,16842753,16781328] 5 ((alphabet 4).drop 3) 19014161 :=
  fork (a:=16781328) (tail:=(alphabet 4).drop 4) g35 g36
private theorem g32 : Group 4 [16846848,16842753] 6 ((alphabet 4).drop 3) 35795489 :=
  fork (a:=16781328) (tail:=(alphabet 4).drop 4) g33 g34
private theorem g37 : Group 4 [16846848,16842753,16842752] 5 ((alphabet 4).drop 2) 18952737 :=
  closeGroup [(126851088,14,55),(126852112,14,55),(93297680,14,23),(110023192,90,48),(126851088,14,55),(126852112,14,55),(93297680,14,23),(93297680,14,23)] (by decide +kernel)
private theorem g31 : Group 4 [16846848,16842753] 6 ((alphabet 4).drop 2) 35795489 :=
  fork (a:=16842752) (tail:=(alphabet 4).drop 3) g32 g37
private theorem g38 : Group 4 [16846848,16842753,16842753] 5 ((alphabet 4).drop 1) 18952736 :=
  closeGroup [(126852112,14,55),(93297680,14,23),(110024216,38,79),(126801432,38,79),(126852112,14,55),(93297680,14,23),(93297680,14,23)] (by decide +kernel)
private theorem g30 : Group 4 [16846848,16842753] 6 ((alphabet 4).drop 1) 35795489 :=
  fork (a:=16842753) (tail:=(alphabet 4).drop 2) g31 g38
private theorem g22 : Group 4 [16846848] 7 ((alphabet 4).drop 1) 52638242 :=
  fork (a:=16842753) (tail:=(alphabet 4).drop 2) g23 g30
private theorem g43 : Group 4 [16846848,16846848] 6 ((alphabet 4).drop 4) 35791394 :=
  closeGroup [(130007040,14,63),(129990656,14,63),(130007040,14,63),(129941504,78,48),(54117392,14,31),(129679360,14,59),(130007040,78,48),(129945664,14,59),(129683520,14,59),(186500112,78,112),(127848512,78,48),(128897088,49,79),(130013280,6,63)] (by decide +kernel)
private theorem g45 : Group 4 [16846848,16846848,16781328] 5 ((alphabet 4).drop 4) 19010066 :=
  closeGroup [(188597264,78,112),(129814592,14,59),(129945664,14,59),(187548688,14,91),(188335120,14,91),(188273744,38,95),(129552448,14,59),(129683520,14,59),(188597264,78,112),(129945664,49,79),(188601424,78,112),(129947744,14,51)] (by decide +kernel)
private theorem g46 : Group 4 [16846848,16846848,16781328,16781328] 4 ((alphabet 4).drop 3) 2228738 :=
  closeGroup [(130008600,37,15),(188732496,37,15),(130013280,14,51)] (by decide +kernel)
private theorem g44 : Group 4 [16846848,16846848,16781328] 5 ((alphabet 4).drop 3) 19010066 :=
  fork (a:=16781328) (tail:=(alphabet 4).drop 4) g45 g46
private theorem g42 : Group 4 [16846848,16846848] 6 ((alphabet 4).drop 3) 35791394 :=
  fork (a:=16781328) (tail:=(alphabet 4).drop 4) g43 g44
private theorem g47 : Group 4 [16846848,16846848,16842752] 5 ((alphabet 4).drop 2) 18948642 :=
  closeGroup [(129991696,14,63),(129467408,14,63),(129729552,14,31),(96175120,14,31),(128943120,78,52),(128947280,14,55),(211731992,78,112),(126850128,14,55),(128947280,14,55),(212833360,37,79),(130008600,14,60)] (by decide +kernel)
private theorem g41 : Group 4 [16846848,16846848] 6 ((alphabet 4).drop 2) 35791394 :=
  fork (a:=16842752) (tail:=(alphabet 4).drop 3) g42 g47
private theorem g51 : Group 4 [16846848,16846848,16842753] 5 ((alphabet 4).drop 4) 18948641 :=
  closeGroup [(129958928,14,63),(129991696,14,31),(96437264,14,31),(129991696,14,31),(96437264,14,31),(111035928,90,48),(128910352,78,52),(128943120,78,52),(94340112,14,31),(95388688,14,31),(128914512,14,55),(128947280,14,55),(61838416,14,31),(95392848,14,31)] (by decide +kernel)
private theorem g52 : Group 4 [16846848,16846848,16842753,16781328] 4 ((alphabet 4).drop 3) 2167313 :=
  closeGroup [(245286424,38,79),(245253656,78,116),(244209240,37,79),(262063640,38,79),(126817360,14,55),(128914512,14,55),(229479504,49,75),(126850128,14,55),(128947280,14,55),(193958992,14,23),(196056144,37,79),(227513424,14,23),(229610576,14,23)] (by decide +kernel)
private theorem g50 : Group 4 [16846848,16846848,16842753] 5 ((alphabet 4).drop 3) 18948641 :=
  fork (a:=16781328) (tail:=(alphabet 4).drop 4) g51 g52
private theorem g53 : Group 4 [16846848,16846848,16842753,16842752] 4 ((alphabet 4).drop 2) 2105889 :=
  closeGroup [(129992216,14,31),(121587224,14,47)] (by decide +kernel)
private theorem g49 : Group 4 [16846848,16846848,16842753] 5 ((alphabet 4).drop 2) 18948641 :=
  fork (a:=16842752) (tail:=(alphabet 4).drop 3) g50 g53
private theorem g54 : Group 4 [16846848,16846848,16842753,16842753] 4 ((alphabet 4).drop 1) 2105888 :=
  closeGroup [(130008600,14,15),(121619992,14,15),(130008600,14,15)] (by decide +kernel)
private theorem g48 : Group 4 [16846848,16846848,16842753] 5 ((alphabet 4).drop 1) 18948641 :=
  fork (a:=16842753) (tail:=(alphabet 4).drop 2) g49 g54
private theorem g40 : Group 4 [16846848,16846848] 6 ((alphabet 4).drop 1) 35791394 :=
  fork (a:=16842753) (tail:=(alphabet 4).drop 2) g41 g48
private theorem g57 : Group 4 [16846848,16846848,16846848] 5 ((alphabet 4).drop 2) 18944546 :=
  closeGroup [(129930320,14,63),(129406032,14,63),(129668176,14,31),(62559312,14,31),(96113744,14,31),(211600920,78,112),(127833168,78,48),(128881744,37,79),(212767824,37,79),(129997936,38,31),(211736152,37,79),(128949360,14,55),(212835440,37,15),(129947224,37,79)] (by decide +kernel)
private theorem g58 : Group 4 [16846848,16846848,16846848,16842753] 4 ((alphabet 4).drop 1) 2101793 :=
  closeGroup [(129685080,38,15),(112645720,37,79),(121034328,38,15)] (by decide +kernel)
private theorem g56 : Group 4 [16846848,16846848,16846848] 5 ((alphabet 4).drop 1) 18944546 :=
  fork (a:=16842753) (tail:=(alphabet 4).drop 2) g57 g58
private theorem g59 : Group 4 [16846848,16846848,16846848,16846848] 4 ((alphabet 4).drop 0) 2097698 :=
  closeGroup [(130014840,37,15)] (by decide +kernel)
private theorem g55 : Group 4 [16846848,16846848,16846848] 5 ((alphabet 4).drop 0) 18944546 :=
  fork (a:=16846848) (tail:=(alphabet 4).drop 1) g56 g59
private theorem g39 : Group 4 [16846848,16846848] 6 ((alphabet 4).drop 0) 35791394 :=
  fork (a:=16846848) (tail:=(alphabet 4).drop 1) g40 g55
private theorem g21 : Group 4 [16846848] 7 ((alphabet 4).drop 0) 52638242 :=
  fork (a:=16846848) (tail:=(alphabet 4).drop 1) g22 g39
private theorem g1 : Group 4 [] 8 ((alphabet 4).drop 0) 69485090 :=
  fork (a:=16846848) (tail:=(alphabet 4).drop 1) g2 g21
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 8 (alphabet 4) (target 4)) : Good 4 L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.NineCutForm4
