import PairException15
namespace Erdos23AdjacentNine.SevenPairTable15
open PairWords15 PairProfileCheck15 PairException15
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
private theorem g6 : Group exceptions [] 8 (alphabet.drop 5) 69345826 :=
  closeGroup [(130014840,7,63),(130014808,71,48),(130014840,71,48)] (by decide +kernel)
private theorem g7 : Group exceptions [16777232] 7 (alphabet.drop 4) 52568594 :=
  closeGroup [(130014808,71,48),(188730936,71,112),(130010712,71,48),(130012760,56,79),(188735032,71,112),(130014808,56,79),(130014840,71,48),(188604024,71,112),(129949304,56,79),(130014840,56,15),(188735096,56,15),(130014840,56,15)] (by decide +kernel)
private theorem g5 : Group exceptions [] 8 (alphabet.drop 4) 69345826 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g6 g7
private theorem g8 : Group exceptions [16777233] 7 (alphabet.drop 3) 52568593 :=
  closeGroup [(188735032,71,112),(130014744,71,48),(130014808,56,79),(188735032,71,112),(130014808,56,79),(188735032,71,112),(130014808,56,79),(130014840,56,15),(188735096,56,15),(130014840,56,15),(130014840,56,15),(188735096,56,15),(130014840,56,15)] (by decide +kernel)
private theorem g4 : Group exceptions [] 8 (alphabet.drop 3) 69345826 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g5 g8
private theorem g12 : Group exceptions [16781312] 7 (alphabet.drop 5) 52564514 :=
  closeGroup [(130014832,7,63),(130012784,7,61),(130014832,71,49)] (by decide +kernel)
private theorem g13 : Group exceptions [16781312,16777232] 6 (alphabet.drop 4) 35787282 :=
  closeGroup [(130012784,7,61),(188599896,71,112),(188599920,71,112),(129881712,71,49),(129947248,71,49),(188730968,71,112),(188730992,71,112),(130012784,71,49),(130014832,71,49),(186637912,71,112),(186637936,71,112),(128966256,71,49)] (by decide +kernel)
private theorem g11 : Group exceptions [16781312] 7 (alphabet.drop 4) 52564514 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g12 g13
private theorem g15 : Group exceptions [16781312,16777233] 6 (alphabet.drop 4) 35787281 :=
  closeGroup [(188730968,71,112),(188730992,71,112),(130008688,7,61),(130012784,7,61),(188730968,71,112),(188730992,71,112),(130012784,71,49),(188730968,71,112),(188730992,71,112),(130012784,71,49),(130014808,56,15),(188735064,56,15),(188735088,56,15),(130014832,71,49)] (by decide +kernel)
private theorem g16 : Group exceptions [16781312,16777233,16777233] 5 (alphabet.drop 3) 19010048 :=
  closeGroup [(130014808,56,15),(188735064,56,15),(188735088,56,15),(130014832,71,49)] (by decide +kernel)
private theorem g14 : Group exceptions [16781312,16777233] 6 (alphabet.drop 3) 35787281 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g15 g16
private theorem g10 : Group exceptions [16781312] 7 (alphabet.drop 3) 52564514 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g11 g14
private theorem g19 : Group exceptions [16781312,16781312] 6 (alphabet.drop 4) 35783202 :=
  closeGroup [(130014840,7,63),(129949304,7,59),(130014840,7,51),(129949304,7,59),(186506872,71,112),(127852152,7,51),(128900728,7,51),(130014840,7,51)] (by decide +kernel)
private theorem g20 : Group exceptions [16781312,16781312,16777233] 5 (alphabet.drop 3) 19005969 :=
  closeGroup [(188604024,71,112),(129818232,7,59),(129949304,7,59),(188604024,71,112),(129949304,7,51),(188604024,71,112),(129949304,7,51),(130014840,52,15),(188735096,52,15),(130014840,7,51)] (by decide +kernel)
private theorem g18 : Group exceptions [16781312,16781312] 6 (alphabet.drop 3) 35783202 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g19 g20
private theorem g21 : Group exceptions [16781312,16781312,16781312] 5 (alphabet.drop 2) 19001890 :=
  closeGroup [] (by decide +kernel)
private theorem g17 : Group exceptions [16781312,16781312] 6 (alphabet.drop 2) 35783202 :=
  fork (a:=16781312) (tail:=alphabet.drop 3) g18 g21
private theorem g9 : Group exceptions [16781312] 7 (alphabet.drop 2) 52564514 :=
  fork (a:=16781312) (tail:=alphabet.drop 3) g10 g17
private theorem g3 : Group exceptions [] 8 (alphabet.drop 2) 69345826 :=
  fork (a:=16781312) (tail:=alphabet.drop 3) g4 g9
private theorem g26 : Group exceptions [16842752] 7 (alphabet.drop 5) 52503074 :=
  closeGroup [(130014832,7,63),(130012784,7,61),(130014832,71,49)] (by decide +kernel)
private theorem g27 : Group exceptions [16842752,16777232] 6 (alphabet.drop 4) 35725842 :=
  closeGroup [(130012784,7,61),(188599896,71,112),(188599920,71,112),(129881712,71,49),(129947248,71,49),(188730968,71,112),(188730992,71,112),(130012784,71,49),(130014832,71,49),(186637912,71,112),(186637936,71,112),(128966256,71,49)] (by decide +kernel)
private theorem g25 : Group exceptions [16842752] 7 (alphabet.drop 4) 52503074 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g26 g27
private theorem g29 : Group exceptions [16842752,16777233] 6 (alphabet.drop 4) 35725841 :=
  closeGroup [(188730968,71,112),(188730992,71,112),(130008688,7,61),(130012784,7,61),(188730968,71,112),(188730992,71,112),(130012784,71,49),(188730968,71,112),(188730992,71,112),(130012784,71,49),(130014808,56,15),(188735064,56,15),(188735088,56,15),(130014832,71,49)] (by decide +kernel)
private theorem g30 : Group exceptions [16842752,16777233,16777233] 5 (alphabet.drop 3) 18948608 :=
  closeGroup [(130014808,56,15),(188735064,56,15),(188735088,56,15),(130014832,71,49)] (by decide +kernel)
private theorem g28 : Group exceptions [16842752,16777233] 6 (alphabet.drop 3) 35725841 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g29 g30
private theorem g24 : Group exceptions [16842752] 7 (alphabet.drop 3) 52503074 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g25 g28
private theorem g34 : Group exceptions [16842752,16781312] 6 (alphabet.drop 5) 35721762 :=
  closeGroup [(130013808,7,63),(130014320,7,31),(96459888,7,31),(129948272,7,59),(129948784,7,59),(96328816,7,31),(96394352,7,31),(130013808,7,51),(130014320,7,31),(96459888,7,31)] (by decide +kernel)
private theorem g37 : Group exceptions [16842752,16781312,16777232] 5 (alphabet.drop 6) 18944530 :=
  closeGroup [(129948272,7,59),(129948784,7,59),(96328816,7,31),(96394352,7,31)] (by decide +kernel)
private theorem g38 : Group exceptions [16842752,16781312,16777232,16777217] 4 (alphabet.drop 5) 2167313 :=
  closeGroup [(245225048,71,112),(262002264,7,79),(194894936,71,112),(194893424,71,112),(127851120,7,51),(128899696,7,51),(127851632,7,51),(128900208,7,51),(228449392,7,31),(229497968,7,31),(228514928,7,31),(229563504,7,31)] (by decide +kernel)
private theorem g36 : Group exceptions [16842752,16781312,16777232] 5 (alphabet.drop 5) 18944530 :=
  fork (a:=16777217) (tail:=alphabet.drop 6) g37 g38
private theorem g39 : Group exceptions [16842752,16781312,16777232,16777232] 4 (alphabet.drop 4) 2167298 :=
  closeGroup [(130013808,7,51),(130014320,7,31),(96459888,7,31)] (by decide +kernel)
private theorem g35 : Group exceptions [16842752,16781312,16777232] 5 (alphabet.drop 4) 18944530 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g36 g39
private theorem g33 : Group exceptions [16842752,16781312] 6 (alphabet.drop 4) 35721762 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g34 g35
private theorem g43 : Group exceptions [16842752,16781312,16777233] 5 (alphabet.drop 6) 18944529 :=
  closeGroup [(247322200,7,75),(264099416,7,75),(196992088,7,91),(196990576,7,91),(129817200,7,59),(129948272,7,59),(129817712,7,59),(129948784,7,59),(230546544,7,27),(230481008,7,27),(230481008,7,27),(230612080,7,27)] (by decide +kernel)
private theorem g44 : Group exceptions [16842752,16781312,16777233,16777217] 4 (alphabet.drop 5) 2167312 :=
  closeGroup [(247322200,71,112),(264099416,7,75),(196992088,71,112),(196990576,71,112),(129948272,7,51),(129948784,7,51),(230546544,7,27),(230612080,7,27)] (by decide +kernel)
private theorem g42 : Group exceptions [16842752,16781312,16777233] 5 (alphabet.drop 5) 18944529 :=
  fork (a:=16777217) (tail:=alphabet.drop 6) g43 g44
private theorem g45 : Group exceptions [16842752,16781312,16777233,16777232] 4 (alphabet.drop 4) 2167297 :=
  closeGroup [(247322200,71,112),(264099416,7,75),(196992088,71,112),(196990576,71,112),(129948272,7,51),(129948784,7,51),(230546544,7,27),(230612080,7,27)] (by decide +kernel)
private theorem g41 : Group exceptions [16842752,16781312,16777233] 5 (alphabet.drop 4) 18944529 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g42 g45
private theorem g46 : Group exceptions [16842752,16781312,16777233,16777233] 4 (alphabet.drop 3) 2167296 :=
  closeGroup [(247453272,56,15),(264228440,56,15),(264230488,56,15),(197123160,56,15),(197121648,56,15),(130013808,7,51),(130014320,7,51),(230677616,56,15)] (by decide +kernel)
private theorem g40 : Group exceptions [16842752,16781312,16777233] 5 (alphabet.drop 3) 18944529 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g41 g46
private theorem g32 : Group exceptions [16842752,16781312] 6 (alphabet.drop 3) 35721762 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g33 g40
private theorem g49 : Group exceptions [16842752,16781312,16781312] 5 (alphabet.drop 4) 18940450 :=
  closeGroup [(130014832,7,31),(96460400,7,31),(128966256,7,55),(94363248,7,31),(95411824,7,31),(128966256,7,55),(94363248,7,31),(95411824,7,31)] (by decide +kernel)
private theorem g50 : Group exceptions [16842752,16781312,16781312,16777233] 4 (alphabet.drop 3) 2163217 :=
  closeGroup [(245358168,7,71),(262135384,7,71),(126869104,7,55),(128966256,7,55),(228580976,7,23),(227532400,7,23),(227532400,7,23),(229629552,7,23)] (by decide +kernel)
private theorem g48 : Group exceptions [16842752,16781312,16781312] 5 (alphabet.drop 3) 18940450 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g49 g50
private theorem g51 : Group exceptions [16842752,16781312,16781312,16781312] 4 (alphabet.drop 2) 2159138 :=
  closeGroup [] (by decide +kernel)
private theorem g47 : Group exceptions [16842752,16781312,16781312] 5 (alphabet.drop 2) 18940450 :=
  fork (a:=16781312) (tail:=alphabet.drop 3) g48 g51
private theorem g31 : Group exceptions [16842752,16781312] 6 (alphabet.drop 2) 35721762 :=
  fork (a:=16781312) (tail:=alphabet.drop 3) g32 g47
private theorem g23 : Group exceptions [16842752] 7 (alphabet.drop 2) 52503074 :=
  fork (a:=16781312) (tail:=alphabet.drop 3) g24 g31
private theorem g55 : Group exceptions [16842752,16842752] 6 (alphabet.drop 4) 35660322 :=
  closeGroup [(130014840,7,63),(129949304,7,59),(130014840,7,51),(129949304,7,59),(186506872,71,112),(127852152,7,51),(128900728,7,51),(130014840,7,51)] (by decide +kernel)
private theorem g56 : Group exceptions [16842752,16842752,16777233] 5 (alphabet.drop 3) 18883089 :=
  closeGroup [(188604024,71,112),(129818232,7,59),(129949304,7,59),(188604024,71,112),(129949304,7,51),(188604024,71,112),(129949304,7,51),(130014840,44,15),(188735096,44,15),(130014840,7,51)] (by decide +kernel)
private theorem g54 : Group exceptions [16842752,16842752] 6 (alphabet.drop 3) 35660322 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g55 g56
private theorem g59 : Group exceptions [16842752,16842752,16781312] 5 (alphabet.drop 4) 18879010 :=
  closeGroup [(129998456,7,31),(96444024,7,31),(128949880,7,55),(94346872,7,31),(95395448,7,31),(128949880,7,55),(94346872,7,31),(95395448,7,31)] (by decide +kernel)
private theorem g60 : Group exceptions [16842752,16842752,16781312,16777233] 4 (alphabet.drop 3) 2101777 :=
  closeGroup [(245292664,7,71),(262069880,7,71),(126852728,7,55),(128949880,7,55),(228564600,7,23),(227516024,7,23),(227516024,7,23),(229613176,7,23)] (by decide +kernel)
private theorem g58 : Group exceptions [16842752,16842752,16781312] 5 (alphabet.drop 3) 18879010 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g59 g60
private theorem g61 : Group exceptions [16842752,16842752,16781312,16781312] 4 (alphabet.drop 2) 2097698 :=
  closeGroup [(130014840,7,15),(121626232,7,15),(130014840,7,15)] (by decide +kernel)
private theorem g57 : Group exceptions [16842752,16842752,16781312] 5 (alphabet.drop 2) 18879010 :=
  fork (a:=16781312) (tail:=alphabet.drop 3) g58 g61
private theorem g53 : Group exceptions [16842752,16842752] 6 (alphabet.drop 2) 35660322 :=
  fork (a:=16781312) (tail:=alphabet.drop 3) g54 g57
private theorem g62 : Group exceptions [16842752,16842752,16842752] 5 (alphabet.drop 1) 18817570 :=
  closeGroup [] (by decide +kernel)
private theorem g52 : Group exceptions [16842752,16842752] 6 (alphabet.drop 1) 35660322 :=
  fork (a:=16842752) (tail:=alphabet.drop 2) g53 g62
private theorem g22 : Group exceptions [16842752] 7 (alphabet.drop 1) 52503074 :=
  fork (a:=16842752) (tail:=alphabet.drop 2) g23 g52
private theorem g2 : Group exceptions [] 8 (alphabet.drop 1) 69345826 :=
  fork (a:=16842752) (tail:=alphabet.drop 2) g3 g22
private theorem g68 : Group exceptions [16846848] 7 (alphabet.drop 5) 52498978 :=
  closeGroup [(130014816,7,63),(130014832,7,31),(96460400,7,31),(130012768,7,61),(130012784,7,61),(96456304,7,31),(96458352,7,31),(130014816,71,49),(130014832,71,49),(96460400,7,31)] (by decide +kernel)
private theorem g71 : Group exceptions [16846848,16777232] 6 (alphabet.drop 6) 35721746 :=
  closeGroup [(130012768,7,61),(130012784,7,61),(96456304,7,31),(96458352,7,31)] (by decide +kernel)
private theorem g73 : Group exceptions [16846848,16777232,16777217] 5 (alphabet.drop 6) 18944529 :=
  closeGroup [(247320152,71,113),(264097368,67,113),(196988496,71,113),(196988496,71,113),(129881696,71,49),(129947232,71,49),(129881712,71,49),(129947248,71,49),(230542960,67,113),(230608496,71,49),(230545008,71,49),(230610544,56,78)] (by decide +kernel)
private theorem g74 : Group exceptions [16846848,16777232,16777217,16777217] 4 (alphabet.drop 5) 2167312 :=
  closeGroup [(247451224,71,113),(264228440,67,113),(197119568,71,113),(197119568,71,113),(130012768,71,49),(130012784,71,49),(230674032,67,113),(230676080,56,78)] (by decide +kernel)
private theorem g72 : Group exceptions [16846848,16777232,16777217] 5 (alphabet.drop 5) 18944529 :=
  fork (a:=16777217) (tail:=alphabet.drop 6) g73 g74
private theorem g70 : Group exceptions [16846848,16777232] 6 (alphabet.drop 5) 35721746 :=
  fork (a:=16777217) (tail:=alphabet.drop 6) g71 g72
private theorem g75 : Group exceptions [16846848,16777232,16777232] 5 (alphabet.drop 4) 18944514 :=
  closeGroup [(130014816,71,49),(130014832,71,49),(96460400,7,31),(245358168,71,113),(262135384,67,113),(195026512,71,113),(195026512,71,113),(128966240,71,49),(128966256,71,49),(228580976,67,113),(229629552,56,78)] (by decide +kernel)
private theorem g69 : Group exceptions [16846848,16777232] 6 (alphabet.drop 4) 35721746 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g70 g75
private theorem g67 : Group exceptions [16846848] 7 (alphabet.drop 4) 52498978 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g68 g69
private theorem g79 : Group exceptions [16846848,16777233] 6 (alphabet.drop 6) 35721745 :=
  closeGroup [(247451224,71,113),(264228440,7,77),(197119568,71,113),(197119568,71,113),(130008672,7,61),(130012768,7,61),(130008688,7,61),(130012784,7,61),(230674032,7,29),(230671984,7,29),(230671984,7,29),(230676080,7,29)] (by decide +kernel)
private theorem g80 : Group exceptions [16846848,16777233,16777217] 5 (alphabet.drop 5) 18944528 :=
  closeGroup [(247451224,71,113),(264228440,67,113),(197119568,71,113),(197119568,71,113),(130012768,71,49),(130012784,71,49),(230674032,67,113),(230676080,56,78)] (by decide +kernel)
private theorem g78 : Group exceptions [16846848,16777233] 6 (alphabet.drop 5) 35721745 :=
  fork (a:=16777217) (tail:=alphabet.drop 6) g79 g80
private theorem g83 : Group exceptions [16846848,16777233,16777232] 5 (alphabet.drop 6) 18944513 :=
  closeGroup [(247451224,71,113),(264228440,67,113),(197119568,71,113),(197119568,71,113),(130012768,71,49),(130012784,71,49),(230674032,67,113),(230676080,56,78)] (by decide +kernel)
private theorem g84 : Group exceptions [16846848,16777233,16777232,16777217] 4 (alphabet.drop 5) 2167296 :=
  closeGroup [(247455320,71,113),(264232472,56,14),(264232536,56,15),(197123664,71,113),(197123664,71,113),(130014816,71,49),(130014832,71,49),(230678128,56,78)] (by decide +kernel)
private theorem g82 : Group exceptions [16846848,16777233,16777232] 5 (alphabet.drop 5) 18944513 :=
  fork (a:=16777217) (tail:=alphabet.drop 6) g83 g84
private theorem g85 : Group exceptions [16846848,16777233,16777232,16777232] 4 (alphabet.drop 4) 2167281 :=
  closeGroup [] (by decide +kernel)
private theorem g81 : Group exceptions [16846848,16777233,16777232] 5 (alphabet.drop 4) 18944513 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g82 g85
private theorem g77 : Group exceptions [16846848,16777233] 6 (alphabet.drop 4) 35721745 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g78 g81
private theorem g86 : Group exceptions [16846848,16777233,16777233] 5 (alphabet.drop 3) 18944512 :=
  closeGroup [(247455320,71,113),(264232472,56,14),(264232536,56,15),(197123664,71,113),(197123664,71,113),(130014816,71,49),(130014832,71,49),(230678128,56,78)] (by decide +kernel)
private theorem g76 : Group exceptions [16846848,16777233] 6 (alphabet.drop 3) 35721745 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g77 g86
private theorem g66 : Group exceptions [16846848] 7 (alphabet.drop 3) 52498978 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g67 g76
private theorem g90 : Group exceptions [16846848,16781312] 6 (alphabet.drop 5) 35717666 :=
  closeGroup [(130014832,7,31),(96460400,7,31),(129949296,7,59),(96329328,7,31),(96394864,7,31),(130014832,7,31),(96460400,7,31)] (by decide +kernel)
private theorem g91 : Group exceptions [16846848,16781312,16777232] 5 (alphabet.drop 4) 18940434 :=
  closeGroup [(129949296,7,59),(96329328,7,31),(96394864,7,31),(245227096,71,113),(262004312,7,79),(127852144,7,51),(128900720,7,51),(228449904,7,31),(229498480,7,31),(228515440,7,31),(229564016,7,31),(130014832,7,31),(96460400,7,31)] (by decide +kernel)
private theorem g89 : Group exceptions [16846848,16781312] 6 (alphabet.drop 4) 35717666 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g90 g91
private theorem g94 : Group exceptions [16846848,16781312,16777233] 5 (alphabet.drop 5) 18940433 :=
  closeGroup [(247324248,7,75),(264101464,7,75),(129818224,7,59),(129949296,7,59),(230547056,7,27),(230481520,7,27),(230481520,7,27),(230612592,7,27),(247324248,71,113),(0,0,0),(129949296,7,51),(230547056,7,27),(230612592,7,27)] (by decide +kernel)
private theorem g95 : Group exceptions [16846848,16781312,16777233,16777232] 4 (alphabet.drop 4) 2163201 :=
  closeGroup [(247324248,71,113),(0,0,0),(129949296,7,51),(230547056,7,27),(230612592,7,27)] (by decide +kernel)
private theorem g93 : Group exceptions [16846848,16781312,16777233] 5 (alphabet.drop 4) 18940433 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g94 g95
private theorem g96 : Group exceptions [16846848,16781312,16777233,16777233] 4 (alphabet.drop 3) 2163200 :=
  closeGroup [(247455320,71,113),(0,0,0),(130014832,7,51),(230678128,56,78)] (by decide +kernel)
private theorem g92 : Group exceptions [16846848,16781312,16777233] 5 (alphabet.drop 3) 18940433 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g93 g96
private theorem g88 : Group exceptions [16846848,16781312] 6 (alphabet.drop 3) 35717666 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g89 g92
private theorem g97 : Group exceptions [16846848,16781312,16781312] 5 (alphabet.drop 2) 18936354 :=
  closeGroup [] (by decide +kernel)
private theorem g87 : Group exceptions [16846848,16781312] 6 (alphabet.drop 2) 35717666 :=
  fork (a:=16781312) (tail:=alphabet.drop 3) g88 g97
private theorem g65 : Group exceptions [16846848] 7 (alphabet.drop 2) 52498978 :=
  fork (a:=16781312) (tail:=alphabet.drop 3) g66 g87
private theorem g102 : Group exceptions [16846848,16842752] 6 (alphabet.drop 5) 35656226 :=
  closeGroup [(130014832,7,31),(96460400,7,31),(129949296,7,59),(96329328,7,31),(96394864,7,31),(130014832,7,31),(96460400,7,31)] (by decide +kernel)
private theorem g103 : Group exceptions [16846848,16842752,16777232] 5 (alphabet.drop 4) 18878994 :=
  closeGroup [(129949296,7,59),(96329328,7,31),(96394864,7,31),(245227096,71,113),(262004312,7,79),(127852144,7,51),(128900720,7,51),(228449904,7,31),(229498480,7,31),(228515440,7,31),(229564016,7,31),(130014832,7,31),(96460400,7,31)] (by decide +kernel)
private theorem g101 : Group exceptions [16846848,16842752] 6 (alphabet.drop 4) 35656226 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g102 g103
private theorem g106 : Group exceptions [16846848,16842752,16777233] 5 (alphabet.drop 5) 18878993 :=
  closeGroup [(247324248,7,75),(264101464,7,75),(129818224,7,59),(129949296,7,59),(230547056,7,27),(230481520,7,27),(230481520,7,27),(230612592,7,27),(247324248,71,113),(0,0,0),(129949296,7,51),(230547056,7,27),(230612592,7,27)] (by decide +kernel)
private theorem g107 : Group exceptions [16846848,16842752,16777233,16777232] 4 (alphabet.drop 4) 2101761 :=
  closeGroup [(247324248,71,113),(0,0,0),(129949296,7,51),(230547056,7,27),(230612592,7,27)] (by decide +kernel)
private theorem g105 : Group exceptions [16846848,16842752,16777233] 5 (alphabet.drop 4) 18878993 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g106 g107
private theorem g108 : Group exceptions [16846848,16842752,16777233,16777233] 4 (alphabet.drop 3) 2101760 :=
  closeGroup [(247455320,71,113),(0,0,0),(130014832,7,51),(230678128,56,78)] (by decide +kernel)
private theorem g104 : Group exceptions [16846848,16842752,16777233] 5 (alphabet.drop 3) 18878993 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g105 g108
private theorem g100 : Group exceptions [16846848,16842752] 6 (alphabet.drop 3) 35656226 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g101 g104
private theorem g111 : Group exceptions [16846848,16842752,16781312] 5 (alphabet.drop 4) 18874914 :=
  closeGroup [(130014840,7,15),(121626232,7,15),(130014840,7,15),(128966264,7,55),(119529080,7,15),(120577656,7,15),(128966264,7,15),(128966264,7,55),(119529080,7,15),(120577656,7,15),(128966264,7,15)] (by decide +kernel)
private theorem g112 : Group exceptions [16846848,16842752,16781312,16777233] 4 (alphabet.drop 3) 2097681 :=
  closeGroup [(126869112,7,55),(128966264,7,55),(253746808,7,39),(252698232,7,39),(252698232,7,39),(254795384,7,39),(261086840,7,7),(263183992,7,15)] (by decide +kernel)
private theorem g110 : Group exceptions [16846848,16842752,16781312] 5 (alphabet.drop 3) 18874914 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g111 g112
private theorem g113 : Group exceptions [16846848,16842752,16781312,16781312] 4 (alphabet.drop 2) 2093602 :=
  closeGroup [] (by decide +kernel)
private theorem g109 : Group exceptions [16846848,16842752,16781312] 5 (alphabet.drop 2) 18874914 :=
  fork (a:=16781312) (tail:=alphabet.drop 3) g110 g113
private theorem g99 : Group exceptions [16846848,16842752] 6 (alphabet.drop 2) 35656226 :=
  fork (a:=16781312) (tail:=alphabet.drop 3) g100 g109
private theorem g114 : Group exceptions [16846848,16842752,16842752] 5 (alphabet.drop 1) 18813474 :=
  closeGroup [] (by decide +kernel)
private theorem g98 : Group exceptions [16846848,16842752] 6 (alphabet.drop 1) 35656226 :=
  fork (a:=16842752) (tail:=alphabet.drop 2) g99 g114
private theorem g64 : Group exceptions [16846848] 7 (alphabet.drop 1) 52498978 :=
  fork (a:=16842752) (tail:=alphabet.drop 2) g65 g98
private theorem g120 : Group exceptions [16846848,16846848] 6 (alphabet.drop 5) 35652130 :=
  closeGroup [(130014840,7,15),(121626232,7,15),(130014840,7,15),(129949304,7,59),(121495160,7,15),(121560696,7,15),(129949304,7,15),(130014840,7,15),(121626232,7,15),(130014840,7,15)] (by decide +kernel)
private theorem g122 : Group exceptions [16846848,16846848,16777232] 5 (alphabet.drop 5) 18874898 :=
  closeGroup [(129949304,7,59),(121495160,7,15),(121560696,7,15),(129949304,7,15),(127852152,7,51),(128900728,7,51),(253615736,7,15),(254664312,7,15),(253681272,7,15),(254729848,7,15),(262069880,7,15),(263118456,7,15)] (by decide +kernel)
private theorem g123 : Group exceptions [16846848,16846848,16777232,16777232] 4 (alphabet.drop 4) 2097666 :=
  closeGroup [(130014840,7,15),(121626232,7,15),(130014840,7,15)] (by decide +kernel)
private theorem g121 : Group exceptions [16846848,16846848,16777232] 5 (alphabet.drop 4) 18874898 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g122 g123
private theorem g119 : Group exceptions [16846848,16846848] 6 (alphabet.drop 4) 35652130 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g120 g121
private theorem g126 : Group exceptions [16846848,16846848,16777233] 5 (alphabet.drop 5) 18874897 :=
  closeGroup [(129818232,7,59),(129949304,7,59),(255712888,7,43),(255647352,7,43),(255647352,7,43),(255778424,7,43),(264035960,7,11),(264167032,7,15),(129949304,7,51),(255712888,7,43),(255778424,7,43),(0,0,0)] (by decide +kernel)
private theorem g127 : Group exceptions [16846848,16846848,16777233,16777232] 4 (alphabet.drop 4) 2097665 :=
  closeGroup [(129949304,7,51),(255712888,7,43),(255778424,7,43),(0,0,0)] (by decide +kernel)
private theorem g125 : Group exceptions [16846848,16846848,16777233] 5 (alphabet.drop 4) 18874897 :=
  fork (a:=16777232) (tail:=alphabet.drop 5) g126 g127
private theorem g128 : Group exceptions [16846848,16846848,16777233,16777233] 4 (alphabet.drop 3) 2097664 :=
  closeGroup [(130014840,7,51),(0,0,0),(0,0,0)] (by decide +kernel)
private theorem g124 : Group exceptions [16846848,16846848,16777233] 5 (alphabet.drop 3) 18874897 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g125 g128
private theorem g118 : Group exceptions [16846848,16846848] 6 (alphabet.drop 3) 35652130 :=
  fork (a:=16777233) (tail:=alphabet.drop 4) g119 g124
private theorem g129 : Group exceptions [16846848,16846848,16781312] 5 (alphabet.drop 2) 18870818 :=
  closeGroup [] (by decide +kernel)
private theorem g117 : Group exceptions [16846848,16846848] 6 (alphabet.drop 2) 35652130 :=
  fork (a:=16781312) (tail:=alphabet.drop 3) g118 g129
private theorem g130 : Group exceptions [16846848,16846848,16842752] 5 (alphabet.drop 1) 18809378 :=
  closeGroup [] (by decide +kernel)
private theorem g116 : Group exceptions [16846848,16846848] 6 (alphabet.drop 1) 35652130 :=
  fork (a:=16842752) (tail:=alphabet.drop 2) g117 g130
private theorem g131 : Group exceptions [16846848,16846848,16846848] 5 (alphabet.drop 0) 18805282 :=
  closeGroup [] (by decide +kernel)
private theorem g115 : Group exceptions [16846848,16846848] 6 (alphabet.drop 0) 35652130 :=
  fork (a:=16846848) (tail:=alphabet.drop 1) g116 g131
private theorem g63 : Group exceptions [16846848] 7 (alphabet.drop 0) 52498978 :=
  fork (a:=16846848) (tail:=alphabet.drop 1) g64 g115
private theorem g1 : Group exceptions [] 8 (alphabet.drop 0) 69345826 :=
  fork (a:=16846848) (tail:=alphabet.drop 1) g2 g63
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 8 alphabet target) : Good L := by
  rcases g1 L hm with special|ok
  · exact exceptional L special
  · exact ok
#print axioms all_profiles
end Erdos23AdjacentNine.SevenPairTable15
