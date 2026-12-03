import NinePalette15
namespace Erdos23AdjacentNine.NineCutForm0
open NinePalette15
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g5 : Group 0 [] 8 ((alphabet 0).drop 4) 69616160 :=
  closeGroup [(835584,14,51)] (by decide +kernel)
private theorem g7 : Group 0 [16846848] 7 ((alphabet 0).drop 4) 52769312 :=
  closeGroup [(3981312,30,12),(3063808,30,12),(101483536,30,48),(84807680,14,55)] (by decide +kernel)
private theorem g9 : Group 0 [16846848,16846848] 6 ((alphabet 0).drop 4) 35922464 :=
  closeGroup [(4177920,30,12),(4112384,30,12),(4177920,30,12),(104629264,30,40),(87949312,14,63),(103580688,30,40),(85852160,14,55),(86904896,14,55),(126666264,30,48),(120226832,30,48),(129171456,14,63)] (by decide +kernel)
private theorem g10 : Group 0 [16846848,16846848,16846848] 5 ((alphabet 0).drop 3) 19075616 :=
  closeGroup [(104629264,30,40),(87818240,30,8),(87953472,14,63),(104629264,30,40),(87953472,6,63),(126666264,30,48),(120095760,30,48),(120230992,30,48),(129110080,14,63),(126666264,30,48),(120230992,30,48),(129177696,6,63)] (by decide +kernel)
private theorem g8 : Group 0 [16846848,16846848] 6 ((alphabet 0).drop 3) 35922464 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g9 g10
private theorem g6 : Group 0 [16846848] 7 ((alphabet 0).drop 3) 52769312 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g7 g8
private theorem g4 : Group 0 [] 8 ((alphabet 0).drop 3) 69616160 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g5 g6
private theorem g13 : Group 0 [17825792] 7 ((alphabet 0).drop 4) 51790368 :=
  closeGroup [(262256,30,9),(262256,30,9)] (by decide +kernel)
private theorem g15 : Group 0 [17825792,16846848] 6 ((alphabet 0).drop 4) 34943520 :=
  closeGroup [(3932272,30,9),(3932272,30,9),(2359408,30,9),(2359408,30,9),(2359408,30,9),(2359408,30,9),(2359408,30,9),(29639280,30,17),(29639280,30,17),(19005552,30,29),(19005552,30,29),(19005552,30,29),(19005552,30,29),(19005552,30,29)] (by decide +kernel)
private theorem g18 : Group 0 [17825792,16846848,16846848] 5 ((alphabet 0).drop 5) 18096672 :=
  closeGroup [(3932272,30,9),(3932272,30,9),(3932272,30,9),(3932272,30,9),(3932272,30,9),(3407984,30,9),(3407984,30,9),(3407984,30,9),(3407984,30,9),(3407984,30,9)] (by decide +kernel)
private theorem g24 : Group 0 [17825792,16846848,16846848,16842752] 4 ((alphabet 0).drop 9) 1253920 :=
  closeGroup [(29639280,30,17),(29639280,30,17),(29639280,30,17),(29639280,30,17),(29639280,30,17)] (by decide +kernel)
private theorem g25 : Group 0 [17825792,16846848,16846848,16842752,1114112] 3 ((alphabet 0).drop 8) 139808 :=
  closeGroup [(18874480,30,25),(18874480,30,25),(18874480,30,25),(18874480,30,25),(18874480,30,25),(19009648,30,25),(153092208,30,25),(153092208,30,25),(153092208,30,25),(153092208,30,25),(153227376,30,25),(153227376,30,25),(153227376,30,25),(220336240,97,126)] (by decide +kernel)
private theorem g23 : Group 0 [17825792,16846848,16846848,16842752] 4 ((alphabet 0).drop 8) 1253920 :=
  fork (a:=1114112) (tail:=(alphabet 0).drop 9) g24 g25
private theorem g22 : Group 0 [17825792,16846848,16846848,16842752] 4 ((alphabet 0).drop 7) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g23 L m
private theorem g21 : Group 0 [17825792,16846848,16846848,16842752] 4 ((alphabet 0).drop 6) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 0).drop 7) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g22 L m
private theorem g20 : Group 0 [17825792,16846848,16846848,16842752] 4 ((alphabet 0).drop 5) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 0).drop 6) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g21 L m
private theorem g19 : Group 0 [17825792,16846848,16846848,16842752] 4 ((alphabet 0).drop 4) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 0).drop 5) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g20 L m
private theorem g17 : Group 0 [17825792,16846848,16846848] 5 ((alphabet 0).drop 4) 18096672 :=
  fork (a:=16842752) (tail:=(alphabet 0).drop 5) g18 g19
private theorem g32 : Group 0 [17825792,16846848,16846848,16846848] 4 ((alphabet 0).drop 9) 1249824 :=
  closeGroup [(29639280,30,17),(29639280,30,17),(29639280,30,17),(29639280,30,17),(29639280,30,17)] (by decide +kernel)
private theorem g33 : Group 0 [17825792,16846848,16846848,16846848,1114112] 3 ((alphabet 0).drop 8) 135712 :=
  closeGroup [(16777328,30,17),(150995056,30,17),(150995056,30,17),(150995056,30,17),(218103920,30,17),(86118512,30,17),(19009648,30,17),(86118512,97,126),(19009648,30,17),(86118512,97,126),(153227376,30,17),(153227376,97,126),(153227376,97,126),(220336240,97,126)] (by decide +kernel)
private theorem g31 : Group 0 [17825792,16846848,16846848,16846848] 4 ((alphabet 0).drop 8) 1249824 :=
  fork (a:=1114112) (tail:=(alphabet 0).drop 9) g32 g33
private theorem g30 : Group 0 [17825792,16846848,16846848,16846848] 4 ((alphabet 0).drop 7) 1249824 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 1249824 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g31 L m
private theorem g29 : Group 0 [17825792,16846848,16846848,16846848] 4 ((alphabet 0).drop 6) 1249824 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 0).drop 7) 1249824 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g30 L m
private theorem g28 : Group 0 [17825792,16846848,16846848,16846848] 4 ((alphabet 0).drop 5) 1249824 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 0).drop 6) 1249824 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g29 L m
private theorem g27 : Group 0 [17825792,16846848,16846848,16846848] 4 ((alphabet 0).drop 4) 1249824 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 0).drop 5) 1249824 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g28 L m
private theorem g26 : Group 0 [17825792,16846848,16846848,16846848] 4 ((alphabet 0).drop 3) 1249824 := by
  intro L m; change L∈TraceBags15.bags 4 (16846848::(alphabet 0).drop 4) 1249824 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g27 L m
private theorem g16 : Group 0 [17825792,16846848,16846848] 5 ((alphabet 0).drop 3) 18096672 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g17 g26
private theorem g14 : Group 0 [17825792,16846848] 6 ((alphabet 0).drop 3) 34943520 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g15 g16
private theorem g12 : Group 0 [17825792] 7 ((alphabet 0).drop 3) 51790368 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g13 g14
private theorem g36 : Group 0 [17825792,17825792] 6 ((alphabet 0).drop 4) 33964576 :=
  closeGroup [(7800,30,3),(7800,30,3),(7800,30,3)] (by decide +kernel)
private theorem g38 : Group 0 [17825792,17825792,16846848] 5 ((alphabet 0).drop 4) 17117728 :=
  closeGroup [(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3)] (by decide +kernel)
private theorem g39 : Group 0 [17825792,17825792,16846848,16846848] 4 ((alphabet 0).drop 3) 270880 :=
  closeGroup [(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3),(7800,30,3)] (by decide +kernel)
private theorem g37 : Group 0 [17825792,17825792,16846848] 5 ((alphabet 0).drop 3) 17117728 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g38 g39
private theorem g35 : Group 0 [17825792,17825792] 6 ((alphabet 0).drop 3) 33964576 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g36 g37
private theorem g40 : Group 0 [17825792,17825792,17825792] 5 ((alphabet 0).drop 2) 16138784 :=
  closeGroup [] (by decide +kernel)
private theorem g34 : Group 0 [17825792,17825792] 6 ((alphabet 0).drop 2) 33964576 :=
  fork (a:=17825792) (tail:=(alphabet 0).drop 3) g35 g40
private theorem g11 : Group 0 [17825792] 7 ((alphabet 0).drop 2) 51790368 :=
  fork (a:=17825792) (tail:=(alphabet 0).drop 3) g12 g34
private theorem g3 : Group 0 [] 8 ((alphabet 0).drop 2) 69616160 :=
  fork (a:=17825792) (tail:=(alphabet 0).drop 3) g4 g11
private theorem g41 : Group 0 [17825793] 7 ((alphabet 0).drop 1) 51790367 :=
  closeGroup [] (by decide +kernel)
private theorem g2 : Group 0 [] 8 ((alphabet 0).drop 1) 69616160 :=
  fork (a:=17825793) (tail:=(alphabet 0).drop 2) g3 g41
private theorem g46 : Group 0 [17891328] 7 ((alphabet 0).drop 4) 51724832 :=
  closeGroup [(3948544,30,13),(3948544,30,13),(2506752,30,13),(2506752,30,13),(2506752,30,13),(2506752,30,13),(2506752,30,13),(29639168,30,17),(29639168,30,17),(17174592,14,23),(17174592,14,23),(17174592,14,23),(17174592,14,23),(17174592,14,23)] (by decide +kernel)
private theorem g49 : Group 0 [17891328,16846848] 6 ((alphabet 0).drop 5) 34877984 :=
  closeGroup [(4177920,30,13),(4177920,30,13),(4079616,30,13),(4079616,30,13),(4079616,30,13),(4079616,30,13),(4079616,30,13),(3620864,30,13),(3620864,30,13),(3620864,30,13),(3620864,30,13),(3620864,30,13)] (by decide +kernel)
private theorem g52 : Group 0 [17891328,16846848,16842752] 5 ((alphabet 0).drop 6) 18035232 :=
  closeGroup [(33309184,30,25),(33309184,30,25),(20840512,30,13),(20840512,30,13),(20840512,30,13),(20840512,30,13),(20840512,30,13)] (by decide +kernel)
private theorem g57 : Group 0 [17891328,16846848,16842752,16781312] 4 ((alphabet 0).drop 9) 1253920 :=
  closeGroup [(31736320,30,17),(31736320,30,17),(31736320,30,17),(31736320,30,17),(31736320,30,17)] (by decide +kernel)
private theorem g58 : Group 0 [17891328,16846848,16842752,16781312,1114112] 3 ((alphabet 0).drop 8) 139808 :=
  closeGroup [(18219072,30,13),(18219072,30,13),(18219072,30,13),(18219072,30,13),(18219072,30,13),(19271744,30,13),(152436800,14,87),(152436800,14,87),(152436800,14,87),(152436800,30,13),(153489472,14,87),(153489472,30,13),(153489472,30,13),(220598336,97,110)] (by decide +kernel)
private theorem g56 : Group 0 [17891328,16846848,16842752,16781312] 4 ((alphabet 0).drop 8) 1253920 :=
  fork (a:=1114112) (tail:=(alphabet 0).drop 9) g57 g58
private theorem g55 : Group 0 [17891328,16846848,16842752,16781312] 4 ((alphabet 0).drop 7) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g56 L m
private theorem g54 : Group 0 [17891328,16846848,16842752,16781312] 4 ((alphabet 0).drop 6) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 0).drop 7) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g55 L m
private theorem g53 : Group 0 [17891328,16846848,16842752,16781312] 4 ((alphabet 0).drop 5) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 0).drop 6) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g54 L m
private theorem g51 : Group 0 [17891328,16846848,16842752] 5 ((alphabet 0).drop 5) 18035232 :=
  fork (a:=16781312) (tail:=(alphabet 0).drop 6) g52 g53
private theorem g59 : Group 0 [17891328,16846848,16842752,16842752] 4 ((alphabet 0).drop 4) 1192480 :=
  closeGroup [(31867456,30,17),(31867456,30,17),(31867456,30,17),(31867456,30,17),(31867456,30,17),(28508256,14,31),(28508256,14,31),(28508256,14,31),(28508256,14,31),(28508256,14,31)] (by decide +kernel)
private theorem g50 : Group 0 [17891328,16846848,16842752] 5 ((alphabet 0).drop 4) 18035232 :=
  fork (a:=16842752) (tail:=(alphabet 0).drop 5) g51 g59
private theorem g48 : Group 0 [17891328,16846848] 6 ((alphabet 0).drop 4) 34877984 :=
  fork (a:=16842752) (tail:=(alphabet 0).drop 5) g49 g50
private theorem g65 : Group 0 [17891328,16846848,16846848] 5 ((alphabet 0).drop 8) 18031136 :=
  closeGroup [] (by decide +kernel)
private theorem g68 : Group 0 [17891328,16846848,16846848,16777216] 4 ((alphabet 0).drop 9) 1253920 :=
  closeGroup [(33309184,30,25),(33309184,30,25),(33309184,30,25),(33309184,30,25),(33309184,30,25)] (by decide +kernel)
private theorem g69 : Group 0 [17891328,16846848,16846848,16777216,1114112] 3 ((alphabet 0).drop 8) 139808 :=
  closeGroup [(20709440,30,9),(20709440,30,9),(20709440,30,9),(20709440,30,9),(20709440,30,9),(20844608,30,9),(154927168,30,9),(154927168,30,9),(154927168,30,9),(154927168,30,9),(155062336,30,9),(155062336,30,9),(155062336,30,9),(222171200,97,118)] (by decide +kernel)
private theorem g67 : Group 0 [17891328,16846848,16846848,16777216] 4 ((alphabet 0).drop 8) 1253920 :=
  fork (a:=1114112) (tail:=(alphabet 0).drop 9) g68 g69
private theorem g66 : Group 0 [17891328,16846848,16846848,16777216] 4 ((alphabet 0).drop 7) 1253920 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 1253920 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g67 L m
private theorem g64 : Group 0 [17891328,16846848,16846848] 5 ((alphabet 0).drop 7) 18031136 :=
  fork (a:=16777216) (tail:=(alphabet 0).drop 8) g65 g66
private theorem g70 : Group 0 [17891328,16846848,16846848,16777217] 4 ((alphabet 0).drop 6) 1253919 :=
  closeGroup [] (by decide +kernel)
private theorem g63 : Group 0 [17891328,16846848,16846848] 5 ((alphabet 0).drop 6) 18031136 :=
  fork (a:=16777217) (tail:=(alphabet 0).drop 7) g64 g70
private theorem g75 : Group 0 [17891328,16846848,16846848,16781312] 4 ((alphabet 0).drop 9) 1249824 :=
  closeGroup [(32784896,30,25),(32784896,30,25),(32784896,30,25),(32784896,30,25),(32784896,30,25)] (by decide +kernel)
private theorem g76 : Group 0 [17891328,16846848,16846848,16781312,1114112] 3 ((alphabet 0).drop 8) 135712 :=
  closeGroup [(18612288,30,9),(152830016,30,9),(152830016,30,9),(152830016,30,9),(219938880,30,9),(87429184,30,9),(20320320,30,9),(87429184,30,9),(20320320,30,9),(87429184,30,9),(154538048,14,87),(154538048,30,9),(154538048,30,9),(221646912,97,118)] (by decide +kernel)
private theorem g74 : Group 0 [17891328,16846848,16846848,16781312] 4 ((alphabet 0).drop 8) 1249824 :=
  fork (a:=1114112) (tail:=(alphabet 0).drop 9) g75 g76
private theorem g73 : Group 0 [17891328,16846848,16846848,16781312] 4 ((alphabet 0).drop 7) 1249824 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 1249824 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g74 L m
private theorem g72 : Group 0 [17891328,16846848,16846848,16781312] 4 ((alphabet 0).drop 6) 1249824 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 0).drop 7) 1249824 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g73 L m
private theorem g71 : Group 0 [17891328,16846848,16846848,16781312] 4 ((alphabet 0).drop 5) 1249824 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 0).drop 6) 1249824 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g72 L m
private theorem g62 : Group 0 [17891328,16846848,16846848] 5 ((alphabet 0).drop 5) 18031136 :=
  fork (a:=16781312) (tail:=(alphabet 0).drop 6) g63 g71
private theorem g82 : Group 0 [17891328,16846848,16846848,16842752] 4 ((alphabet 0).drop 9) 1188384 :=
  closeGroup [(31736384,30,17),(31736384,30,17),(31736384,30,17),(31736384,30,17),(31736384,30,17),(31871552,30,17),(165954112,30,17),(165954112,30,17),(165954112,30,17),(165954112,30,17),(166089280,30,17),(166089280,30,17),(166089280,30,17),(233198144,97,110)] (by decide +kernel)
private theorem g83 : Group 0 [17891328,16846848,16846848,16842752,1114112] 3 ((alphabet 0).drop 8) 74272 :=
  closeGroup [(128974944,14,63),(95420512,14,63),(95420512,14,63),(28311648,14,31),(95420512,14,31),(95555680,14,63),(28446816,14,31),(95555680,14,31),(28446816,14,31),(95555680,14,31),(162664544,14,31),(162664544,14,31),(162664544,14,31),(229773408,14,31)] (by decide +kernel)
private theorem g81 : Group 0 [17891328,16846848,16846848,16842752] 4 ((alphabet 0).drop 8) 1188384 :=
  fork (a:=1114112) (tail:=(alphabet 0).drop 9) g82 g83
private theorem g80 : Group 0 [17891328,16846848,16846848,16842752] 4 ((alphabet 0).drop 7) 1188384 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 1188384 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g81 L m
private theorem g79 : Group 0 [17891328,16846848,16846848,16842752] 4 ((alphabet 0).drop 6) 1188384 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 0).drop 7) 1188384 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g80 L m
private theorem g78 : Group 0 [17891328,16846848,16846848,16842752] 4 ((alphabet 0).drop 5) 1188384 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 0).drop 6) 1188384 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g79 L m
private theorem g77 : Group 0 [17891328,16846848,16846848,16842752] 4 ((alphabet 0).drop 4) 1188384 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 0).drop 5) 1188384 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g78 L m
private theorem g61 : Group 0 [17891328,16846848,16846848] 5 ((alphabet 0).drop 4) 18031136 :=
  fork (a:=16842752) (tail:=(alphabet 0).drop 5) g62 g77
private theorem g90 : Group 0 [17891328,16846848,16846848,16846848] 4 ((alphabet 0).drop 9) 1184288 :=
  closeGroup [(29639232,30,17),(163856960,30,17),(163856960,30,17),(163856960,30,17),(230965824,30,17),(98980416,30,17),(31871552,30,17),(98980416,30,17),(31871552,30,17),(98980416,30,17),(166089280,30,17),(166089280,30,17),(166089280,30,17),(233198144,97,110)] (by decide +kernel)
private theorem g91 : Group 0 [17891328,16846848,16846848,16846848,1114112] 3 ((alphabet 0).drop 8) 70176 :=
  closeGroup [(128061536,14,63),(60952672,14,63),(94507104,14,63),(60952672,14,63),(94507104,14,63),(195170400,14,31),(161615968,14,31),(161615968,14,31),(228724832,97,110),(129177696,6,63),(95623264,14,31),(95623264,14,31),(162732128,14,31),(229840992,14,31)] (by decide +kernel)
private theorem g89 : Group 0 [17891328,16846848,16846848,16846848] 4 ((alphabet 0).drop 8) 1184288 :=
  fork (a:=1114112) (tail:=(alphabet 0).drop 9) g90 g91
private theorem g88 : Group 0 [17891328,16846848,16846848,16846848] 4 ((alphabet 0).drop 7) 1184288 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 1184288 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g89 L m
private theorem g87 : Group 0 [17891328,16846848,16846848,16846848] 4 ((alphabet 0).drop 6) 1184288 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 0).drop 7) 1184288 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g88 L m
private theorem g86 : Group 0 [17891328,16846848,16846848,16846848] 4 ((alphabet 0).drop 5) 1184288 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 0).drop 6) 1184288 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g87 L m
private theorem g85 : Group 0 [17891328,16846848,16846848,16846848] 4 ((alphabet 0).drop 4) 1184288 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 0).drop 5) 1184288 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g86 L m
private theorem g84 : Group 0 [17891328,16846848,16846848,16846848] 4 ((alphabet 0).drop 3) 1184288 := by
  intro L m; change L∈TraceBags15.bags 4 (16846848::(alphabet 0).drop 4) 1184288 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g85 L m
private theorem g60 : Group 0 [17891328,16846848,16846848] 5 ((alphabet 0).drop 3) 18031136 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g61 g84
private theorem g47 : Group 0 [17891328,16846848] 6 ((alphabet 0).drop 3) 34877984 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g48 g60
private theorem g45 : Group 0 [17891328] 7 ((alphabet 0).drop 3) 51724832 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g46 g47
private theorem g95 : Group 0 [17891328,17825792] 6 ((alphabet 0).drop 5) 33899040 :=
  closeGroup [] (by decide +kernel)
private theorem g97 : Group 0 [17891328,17825792,16842752] 5 ((alphabet 0).drop 5) 17056288 :=
  closeGroup [(3939840,30,11),(3939840,30,11),(3939840,30,11),(2104832,30,11),(2104832,30,11),(2104832,30,11),(2104832,30,11),(2104832,30,11),(2104832,30,11),(2104832,30,11),(2104832,30,11)] (by decide +kernel)
private theorem g98 : Group 0 [17891328,17825792,16842752,16842752] 4 ((alphabet 0).drop 4) 213536 :=
  closeGroup [(2235968,30,15),(2235968,30,15),(2235968,30,15),(2235968,30,15),(2235968,30,15),(2235968,30,15),(2235968,30,15),(2235968,30,15)] (by decide +kernel)
private theorem g96 : Group 0 [17891328,17825792,16842752] 5 ((alphabet 0).drop 4) 17056288 :=
  fork (a:=16842752) (tail:=(alphabet 0).drop 5) g97 g98
private theorem g94 : Group 0 [17891328,17825792] 6 ((alphabet 0).drop 4) 33899040 :=
  fork (a:=16842752) (tail:=(alphabet 0).drop 5) g95 g96
private theorem g102 : Group 0 [17891328,17825792,16846848] 5 ((alphabet 0).drop 6) 17052192 :=
  closeGroup [(3939840,30,11),(3939840,30,11),(3939840,30,11),(3939840,30,11),(3939840,30,11),(3939840,30,11),(3939840,30,11),(3939840,30,11)] (by decide +kernel)
private theorem g103 : Group 0 [17891328,17825792,16846848,16781312] 4 ((alphabet 0).drop 5) 270880 :=
  closeGroup [(3153408,30,11),(3153408,30,11),(3153408,30,11),(3153408,30,11),(3153408,30,11),(3153408,30,11),(3153408,30,11),(3153408,30,11),(3153408,30,11),(3153408,30,11),(3153408,30,11),(3153408,30,11)] (by decide +kernel)
private theorem g101 : Group 0 [17891328,17825792,16846848] 5 ((alphabet 0).drop 5) 17052192 :=
  fork (a:=16781312) (tail:=(alphabet 0).drop 6) g102 g103
private theorem g112 : Group 0 [17891328,17825792,16846848,16842752] 4 ((alphabet 0).drop 12) 209440 :=
  closeGroup [(2104896,30,11),(2104896,30,11),(2104896,30,11),(2104896,30,11),(2104896,30,11),(2104896,30,11),(136322624,30,11),(136322624,30,11),(136322624,30,11),(136322624,30,11),(136453696,30,11),(203562560,30,11),(2104896,30,11),(86122048,30,11)] (by decide +kernel)
private theorem g113 : Group 0 [17891328,17825792,16846848,16842752,69904] 3 ((alphabet 0).drop 11) 139536 :=
  closeGroup [(136322624,30,11),(136322624,30,11),(136322624,30,11),(136322624,30,11),(203562560,30,11),(136322624,30,11),(136322624,30,11),(203562560,30,11),(136322624,30,11),(136322624,30,11),(203562560,30,11),(220339776,97,124),(136322624,30,11),(220339776,97,124)] (by decide +kernel)
private theorem g111 : Group 0 [17891328,17825792,16846848,16842752] 4 ((alphabet 0).drop 11) 209440 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 12) g112 g113
private theorem g110 : Group 0 [17891328,17825792,16846848,16842752] 4 ((alphabet 0).drop 10) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 0).drop 11) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g111 L m
private theorem g109 : Group 0 [17891328,17825792,16846848,16842752] 4 ((alphabet 0).drop 9) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 0).drop 10) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g110 L m
private theorem g108 : Group 0 [17891328,17825792,16846848,16842752] 4 ((alphabet 0).drop 8) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 0).drop 9) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g109 L m
private theorem g107 : Group 0 [17891328,17825792,16846848,16842752] 4 ((alphabet 0).drop 7) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g108 L m
private theorem g106 : Group 0 [17891328,17825792,16846848,16842752] 4 ((alphabet 0).drop 6) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 0).drop 7) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g107 L m
private theorem g105 : Group 0 [17891328,17825792,16846848,16842752] 4 ((alphabet 0).drop 5) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 0).drop 6) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g106 L m
private theorem g104 : Group 0 [17891328,17825792,16846848,16842752] 4 ((alphabet 0).drop 4) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 0).drop 5) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g105 L m
private theorem g100 : Group 0 [17891328,17825792,16846848] 5 ((alphabet 0).drop 4) 17052192 :=
  fork (a:=16842752) (tail:=(alphabet 0).drop 5) g101 g104
private theorem g124 : Group 0 [17891328,17825792,16846848,16846848] 4 ((alphabet 0).drop 13) 205344 :=
  closeGroup [(7744,30,3),(134225472,30,3),(134225472,30,3),(134225472,30,3),(201334336,30,3),(86122048,30,3),(134225472,30,3),(134225472,30,3),(201334336,30,3),(134225472,30,3),(201334336,30,3),(69344832,30,3),(86122048,30,3),(86122048,30,3)] (by decide +kernel)
private theorem g125 : Group 0 [17891328,17825792,16846848,16846848,69888] 3 ((alphabet 0).drop 12) 135456 :=
  closeGroup [(134225472,30,3),(201334336,30,3),(67116608,30,3),(134225472,30,3),(201334336,30,3),(69344832,30,3),(86122048,30,3),(136453696,30,3),(203562560,30,3),(153230912,30,3),(220339776,97,124),(86122048,30,3)] (by decide +kernel)
private theorem g123 : Group 0 [17891328,17825792,16846848,16846848] 4 ((alphabet 0).drop 12) 205344 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 13) g124 g125
private theorem g126 : Group 0 [17891328,17825792,16846848,16846848,69904] 3 ((alphabet 0).drop 11) 135440 :=
  closeGroup [(201334336,30,3),(201334336,30,3),(201334336,30,3),(201334336,30,3),(201334336,30,3),(203562560,30,3),(203562560,30,3),(203562560,30,3),(220339776,97,124),(203562560,30,3),(220339776,97,124),(203562560,30,3),(220339776,97,124),(220339776,97,124)] (by decide +kernel)
private theorem g122 : Group 0 [17891328,17825792,16846848,16846848] 4 ((alphabet 0).drop 11) 205344 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 12) g123 g126
private theorem g121 : Group 0 [17891328,17825792,16846848,16846848] 4 ((alphabet 0).drop 10) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 0).drop 11) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g122 L m
private theorem g120 : Group 0 [17891328,17825792,16846848,16846848] 4 ((alphabet 0).drop 9) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 0).drop 10) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g121 L m
private theorem g119 : Group 0 [17891328,17825792,16846848,16846848] 4 ((alphabet 0).drop 8) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 0).drop 9) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g120 L m
private theorem g118 : Group 0 [17891328,17825792,16846848,16846848] 4 ((alphabet 0).drop 7) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g119 L m
private theorem g117 : Group 0 [17891328,17825792,16846848,16846848] 4 ((alphabet 0).drop 6) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 0).drop 7) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g118 L m
private theorem g116 : Group 0 [17891328,17825792,16846848,16846848] 4 ((alphabet 0).drop 5) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 0).drop 6) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g117 L m
private theorem g115 : Group 0 [17891328,17825792,16846848,16846848] 4 ((alphabet 0).drop 4) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 0).drop 5) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g116 L m
private theorem g114 : Group 0 [17891328,17825792,16846848,16846848] 4 ((alphabet 0).drop 3) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (16846848::(alphabet 0).drop 4) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g115 L m
private theorem g99 : Group 0 [17891328,17825792,16846848] 5 ((alphabet 0).drop 3) 17052192 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g100 g114
private theorem g93 : Group 0 [17891328,17825792] 6 ((alphabet 0).drop 3) 33899040 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g94 g99
private theorem g127 : Group 0 [17891328,17825792,17825792] 5 ((alphabet 0).drop 2) 16073248 :=
  closeGroup [] (by decide +kernel)
private theorem g92 : Group 0 [17891328,17825792] 6 ((alphabet 0).drop 2) 33899040 :=
  fork (a:=17825792) (tail:=(alphabet 0).drop 3) g93 g127
private theorem g44 : Group 0 [17891328] 7 ((alphabet 0).drop 2) 51724832 :=
  fork (a:=17825792) (tail:=(alphabet 0).drop 3) g45 g92
private theorem g128 : Group 0 [17891328,17825793] 6 ((alphabet 0).drop 1) 33899039 :=
  closeGroup [] (by decide +kernel)
private theorem g43 : Group 0 [17891328] 7 ((alphabet 0).drop 1) 51724832 :=
  fork (a:=17825793) (tail:=(alphabet 0).drop 2) g44 g128
private theorem g135 : Group 0 [17891328,17891328] 6 ((alphabet 0).drop 6) 33833504 :=
  closeGroup [(4177920,30,15),(4177920,30,15),(4177920,30,15)] (by decide +kernel)
private theorem g137 : Group 0 [17891328,17891328,16781312] 5 ((alphabet 0).drop 6) 17052192 :=
  closeGroup [(4063232,30,15),(4063232,30,15),(4063232,30,15),(4063232,30,15),(4063232,30,15),(4063232,30,15),(4063232,30,15),(4063232,30,15)] (by decide +kernel)
private theorem g138 : Group 0 [17891328,17891328,16781312,16781312] 4 ((alphabet 0).drop 5) 270880 :=
  closeGroup [(3342336,30,15),(3342336,30,15),(3342336,30,15),(3342336,30,15),(3342336,30,15),(3342336,30,15),(3342336,30,15),(3342336,30,15),(3342336,30,15),(3342336,30,15),(3342336,30,15),(3342336,30,15)] (by decide +kernel)
private theorem g136 : Group 0 [17891328,17891328,16781312] 5 ((alphabet 0).drop 5) 17052192 :=
  fork (a:=16781312) (tail:=(alphabet 0).drop 6) g137 g138
private theorem g134 : Group 0 [17891328,17891328] 6 ((alphabet 0).drop 5) 33833504 :=
  fork (a:=16781312) (tail:=(alphabet 0).drop 6) g135 g136
private theorem g141 : Group 0 [17891328,17891328,16842752] 5 ((alphabet 0).drop 6) 16990752 :=
  closeGroup [(4067392,30,15),(4067392,30,15),(4067392,30,15),(4067392,30,15),(4067392,30,15),(4067392,30,15),(4067392,30,15),(4067392,30,15)] (by decide +kernel)
private theorem g149 : Group 0 [17891328,17891328,16842752,16781312] 4 ((alphabet 0).drop 12) 209440 :=
  closeGroup [(1183808,30,15),(1183808,30,15),(1183808,30,15),(1183808,30,15),(1183808,30,15),(1183808,30,15),(135401536,30,15),(135401536,30,15),(135401536,30,15),(135401536,30,15),(136450112,30,15),(203558976,30,15),(1183808,30,15),(86118464,30,15)] (by decide +kernel)
private theorem g150 : Group 0 [17891328,17891328,16842752,16781312,69904] 3 ((alphabet 0).drop 11) 139536 :=
  closeGroup [(135401536,30,15),(135401536,30,15),(135401536,30,15),(135401536,30,15),(203558976,30,15),(135401536,30,15),(135401536,30,15),(203558976,30,15),(135401536,30,15),(135401536,30,15),(203558976,30,15),(220336192,97,124),(135401536,30,15),(220336192,97,124)] (by decide +kernel)
private theorem g148 : Group 0 [17891328,17891328,16842752,16781312] 4 ((alphabet 0).drop 11) 209440 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 12) g149 g150
private theorem g147 : Group 0 [17891328,17891328,16842752,16781312] 4 ((alphabet 0).drop 10) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 0).drop 11) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g148 L m
private theorem g146 : Group 0 [17891328,17891328,16842752,16781312] 4 ((alphabet 0).drop 9) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 0).drop 10) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g147 L m
private theorem g145 : Group 0 [17891328,17891328,16842752,16781312] 4 ((alphabet 0).drop 8) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 0).drop 9) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g146 L m
private theorem g144 : Group 0 [17891328,17891328,16842752,16781312] 4 ((alphabet 0).drop 7) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g145 L m
private theorem g143 : Group 0 [17891328,17891328,16842752,16781312] 4 ((alphabet 0).drop 6) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 0).drop 7) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g144 L m
private theorem g142 : Group 0 [17891328,17891328,16842752,16781312] 4 ((alphabet 0).drop 5) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 0).drop 6) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g143 L m
private theorem g140 : Group 0 [17891328,17891328,16842752] 5 ((alphabet 0).drop 5) 16990752 :=
  fork (a:=16781312) (tail:=(alphabet 0).drop 6) g141 g142
private theorem g151 : Group 0 [17891328,17891328,16842752,16842752] 4 ((alphabet 0).drop 4) 148000 :=
  closeGroup [(3348576,14,15),(3348576,14,15),(3348576,14,15),(3348576,14,15),(3348576,14,15),(3348576,14,15),(3348576,14,15),(3348576,14,15),(3348576,14,15),(3348576,14,15),(3348576,14,15),(3348576,14,15)] (by decide +kernel)
private theorem g139 : Group 0 [17891328,17891328,16842752] 5 ((alphabet 0).drop 4) 16990752 :=
  fork (a:=16842752) (tail:=(alphabet 0).drop 5) g140 g151
private theorem g133 : Group 0 [17891328,17891328] 6 ((alphabet 0).drop 4) 33833504 :=
  fork (a:=16842752) (tail:=(alphabet 0).drop 5) g134 g139
private theorem g157 : Group 0 [17891328,17891328,16846848] 5 ((alphabet 0).drop 8) 16986656 :=
  closeGroup [] (by decide +kernel)
private theorem g163 : Group 0 [17891328,17891328,16846848,16777216] 4 ((alphabet 0).drop 12) 209440 :=
  closeGroup [(3936320,30,11),(3936320,30,11),(3936320,30,11),(3936320,30,11),(3936320,30,11),(3936320,30,11),(138154048,30,11),(138154048,30,11),(138154048,30,11),(138154048,30,11),(138285120,30,11),(205393984,30,11),(3936320,30,11),(87953472,30,11)] (by decide +kernel)
private theorem g164 : Group 0 [17891328,17891328,16846848,16777216,69904] 3 ((alphabet 0).drop 11) 139536 :=
  closeGroup [(138154048,30,11),(138154048,30,11),(138154048,30,11),(138154048,30,11),(205393984,30,11),(138154048,30,11),(138154048,30,11),(205393984,30,11),(138154048,30,11),(138154048,30,11),(205393984,30,11),(222171200,97,116),(138154048,30,11),(222171200,97,116)] (by decide +kernel)
private theorem g162 : Group 0 [17891328,17891328,16846848,16777216] 4 ((alphabet 0).drop 11) 209440 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 12) g163 g164
private theorem g161 : Group 0 [17891328,17891328,16846848,16777216] 4 ((alphabet 0).drop 10) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 0).drop 11) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g162 L m
private theorem g160 : Group 0 [17891328,17891328,16846848,16777216] 4 ((alphabet 0).drop 9) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 0).drop 10) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g161 L m
private theorem g159 : Group 0 [17891328,17891328,16846848,16777216] 4 ((alphabet 0).drop 8) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 0).drop 9) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g160 L m
private theorem g158 : Group 0 [17891328,17891328,16846848,16777216] 4 ((alphabet 0).drop 7) 209440 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 209440 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g159 L m
private theorem g156 : Group 0 [17891328,17891328,16846848] 5 ((alphabet 0).drop 7) 16986656 :=
  fork (a:=16777216) (tail:=(alphabet 0).drop 8) g157 g158
private theorem g165 : Group 0 [17891328,17891328,16846848,16777217] 4 ((alphabet 0).drop 6) 209439 :=
  closeGroup [] (by decide +kernel)
private theorem g155 : Group 0 [17891328,17891328,16846848] 5 ((alphabet 0).drop 6) 16986656 :=
  fork (a:=16777217) (tail:=(alphabet 0).drop 7) g156 g165
private theorem g174 : Group 0 [17891328,17891328,16846848,16781312] 4 ((alphabet 0).drop 13) 205344 :=
  closeGroup [(1577024,30,11),(135794752,30,11),(135794752,30,11),(135794752,30,11),(202903616,30,11),(87167040,30,11),(135794752,30,11),(135794752,30,11),(202903616,30,11),(135794752,30,11),(202903616,30,11),(70389824,30,11),(87167040,30,11),(87167040,30,11)] (by decide +kernel)
private theorem g175 : Group 0 [17891328,17891328,16846848,16781312,69888] 3 ((alphabet 0).drop 12) 135456 :=
  closeGroup [(135794752,30,11),(202903616,30,11),(68685888,30,11),(135794752,30,11),(202903616,30,11),(70389824,30,11),(87167040,30,11),(137498688,30,11),(204607552,30,11),(154275904,30,11),(221384768,97,116),(87167040,30,11)] (by decide +kernel)
private theorem g173 : Group 0 [17891328,17891328,16846848,16781312] 4 ((alphabet 0).drop 12) 205344 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 13) g174 g175
private theorem g176 : Group 0 [17891328,17891328,16846848,16781312,69904] 3 ((alphabet 0).drop 11) 135440 :=
  closeGroup [(202903616,14,103),(202903616,30,11),(202903616,30,11),(202903616,30,11),(202903616,30,11),(204607552,30,11),(204607552,30,11),(204607552,30,11),(221384768,97,116),(204607552,30,11),(221384768,97,116),(204607552,30,11),(221384768,97,116),(221384768,97,116)] (by decide +kernel)
private theorem g172 : Group 0 [17891328,17891328,16846848,16781312] 4 ((alphabet 0).drop 11) 205344 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 12) g173 g176
private theorem g171 : Group 0 [17891328,17891328,16846848,16781312] 4 ((alphabet 0).drop 10) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 0).drop 11) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g172 L m
private theorem g170 : Group 0 [17891328,17891328,16846848,16781312] 4 ((alphabet 0).drop 9) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 0).drop 10) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g171 L m
private theorem g169 : Group 0 [17891328,17891328,16846848,16781312] 4 ((alphabet 0).drop 8) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 0).drop 9) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g170 L m
private theorem g168 : Group 0 [17891328,17891328,16846848,16781312] 4 ((alphabet 0).drop 7) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g169 L m
private theorem g167 : Group 0 [17891328,17891328,16846848,16781312] 4 ((alphabet 0).drop 6) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 0).drop 7) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g168 L m
private theorem g166 : Group 0 [17891328,17891328,16846848,16781312] 4 ((alphabet 0).drop 5) 205344 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 0).drop 6) 205344 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g167 L m
private theorem g154 : Group 0 [17891328,17891328,16846848] 5 ((alphabet 0).drop 5) 16986656 :=
  fork (a:=16781312) (tail:=(alphabet 0).drop 6) g155 g166
private theorem g186 : Group 0 [17891328,17891328,16846848,16842752] 4 ((alphabet 0).drop 13) 143904 :=
  closeGroup [(103815264,14,47),(70260832,30,11),(70260832,30,11),(3151968,30,11),(70260832,30,11),(87169120,14,63),(103815264,14,47),(103815264,14,47),(70260832,30,11),(70260832,30,11),(70260832,30,11),(70391904,14,47),(87169120,14,47),(87169120,30,11)] (by decide +kernel)
private theorem g187 : Group 0 [17891328,17891328,16846848,16842752,69888] 3 ((alphabet 0).drop 12) 74016 :=
  closeGroup [(103815264,14,47),(36706400,30,11),(70260832,30,11),(103815264,14,47),(70260832,30,11),(70391904,14,47),(87169120,14,47),(137500768,30,11),(204609632,30,11),(154277984,30,11),(221386848,97,116),(87169120,30,11)] (by decide +kernel)
private theorem g185 : Group 0 [17891328,17891328,16846848,16842752] 4 ((alphabet 0).drop 12) 143904 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 13) g186 g187
private theorem g188 : Group 0 [17891328,17891328,16846848,16842752,69904] 3 ((alphabet 0).drop 11) 74000 :=
  closeGroup [(103815264,14,47),(103815264,14,47),(103815264,14,47),(103815264,14,47),(103815264,30,11),(204609632,14,47),(204609632,14,47),(204609632,14,47),(221386848,97,116),(204609632,30,11),(221386848,97,116),(204609632,30,11),(221386848,97,116),(221386848,97,116)] (by decide +kernel)
private theorem g184 : Group 0 [17891328,17891328,16846848,16842752] 4 ((alphabet 0).drop 11) 143904 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 12) g185 g188
private theorem g183 : Group 0 [17891328,17891328,16846848,16842752] 4 ((alphabet 0).drop 10) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 0).drop 11) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g184 L m
private theorem g182 : Group 0 [17891328,17891328,16846848,16842752] 4 ((alphabet 0).drop 9) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 0).drop 10) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g183 L m
private theorem g181 : Group 0 [17891328,17891328,16846848,16842752] 4 ((alphabet 0).drop 8) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 0).drop 9) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g182 L m
private theorem g180 : Group 0 [17891328,17891328,16846848,16842752] 4 ((alphabet 0).drop 7) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g181 L m
private theorem g179 : Group 0 [17891328,17891328,16846848,16842752] 4 ((alphabet 0).drop 6) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 0).drop 7) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g180 L m
private theorem g178 : Group 0 [17891328,17891328,16846848,16842752] 4 ((alphabet 0).drop 5) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 0).drop 6) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g179 L m
private theorem g177 : Group 0 [17891328,17891328,16846848,16842752] 4 ((alphabet 0).drop 4) 143904 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 0).drop 5) 143904 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g178 L m
private theorem g153 : Group 0 [17891328,17891328,16846848] 5 ((alphabet 0).drop 4) 16986656 :=
  fork (a:=16842752) (tail:=(alphabet 0).drop 5) g154 g177
private theorem g201 : Group 0 [17891328,17891328,16846848,16846848] 4 ((alphabet 0).drop 15) 139808 :=
  closeGroup [(125835360,14,63),(117446752,14,63),(125835360,14,63),(117446752,14,63),(50337888,30,3),(83892320,30,3),(125835360,14,63),(100669536,14,47),(117446752,14,47),(117446752,30,3),(117446752,30,3),(125835360,30,3)] (by decide +kernel)
private theorem g202 : Group 0 [17891328,17891328,16846848,16846848,69632] 3 ((alphabet 0).drop 14) 70176 :=
  closeGroup [(119674976,14,63),(52566112,14,63),(86120544,14,63),(52566112,14,63),(86120544,14,63),(186783840,30,3),(153229408,30,3),(153229408,30,3),(220338272,97,124),(129177696,6,63)] (by decide +kernel)
private theorem g200 : Group 0 [17891328,17891328,16846848,16846848] 4 ((alphabet 0).drop 14) 139808 :=
  fork (a:=69632) (tail:=(alphabet 0).drop 15) g201 g202
private theorem g203 : Group 0 [17891328,17891328,16846848,16846848,69648] 3 ((alphabet 0).drop 13) 70160 :=
  closeGroup [(102897760,14,47),(119674976,14,47),(119674976,14,47),(170006624,30,3),(186783840,30,3),(203561056,30,3),(220338272,97,124),(186783840,30,3),(220338272,97,124),(120789088,14,47),(129177696,5,63)] (by decide +kernel)
private theorem g199 : Group 0 [17891328,17891328,16846848,16846848] 4 ((alphabet 0).drop 13) 139808 :=
  fork (a:=69648) (tail:=(alphabet 0).drop 14) g200 g203
private theorem g204 : Group 0 [17891328,17891328,16846848,16846848,69888] 3 ((alphabet 0).drop 12) 69920 :=
  closeGroup [(102897760,14,47),(119674976,14,47),(170006624,30,3),(203561056,30,3),(186783840,30,3),(220338272,97,124),(119674976,14,47),(186783840,30,3),(220338272,97,124),(120789088,14,47),(187897952,14,15),(221452384,97,124),(129177696,3,63)] (by decide +kernel)
private theorem g198 : Group 0 [17891328,17891328,16846848,16846848] 4 ((alphabet 0).drop 12) 139808 :=
  fork (a:=69888) (tail:=(alphabet 0).drop 13) g199 g204
private theorem g205 : Group 0 [17891328,17891328,16846848,16846848,69904] 3 ((alphabet 0).drop 11) 69904 :=
  closeGroup [(237115488,14,47),(237115488,14,47),(237115488,14,47),(253892704,97,124),(237115488,14,47),(253892704,97,124),(237115488,14,47),(253892704,97,124),(253892704,97,124),(238229600,14,47),(255006816,97,124),(255006816,97,124),(255006816,97,124),(263395424,33,63)] (by decide +kernel)
private theorem g197 : Group 0 [17891328,17891328,16846848,16846848] 4 ((alphabet 0).drop 11) 139808 :=
  fork (a:=69904) (tail:=(alphabet 0).drop 12) g198 g205
private theorem g196 : Group 0 [17891328,17891328,16846848,16846848] 4 ((alphabet 0).drop 10) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (1048576::(alphabet 0).drop 11) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g197 L m
private theorem g195 : Group 0 [17891328,17891328,16846848,16846848] 4 ((alphabet 0).drop 9) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (1048577::(alphabet 0).drop 10) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g196 L m
private theorem g194 : Group 0 [17891328,17891328,16846848,16846848] 4 ((alphabet 0).drop 8) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (1114112::(alphabet 0).drop 9) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g195 L m
private theorem g193 : Group 0 [17891328,17891328,16846848,16846848] 4 ((alphabet 0).drop 7) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (16777216::(alphabet 0).drop 8) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g194 L m
private theorem g192 : Group 0 [17891328,17891328,16846848,16846848] 4 ((alphabet 0).drop 6) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (16777217::(alphabet 0).drop 7) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g193 L m
private theorem g191 : Group 0 [17891328,17891328,16846848,16846848] 4 ((alphabet 0).drop 5) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (16781312::(alphabet 0).drop 6) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g192 L m
private theorem g190 : Group 0 [17891328,17891328,16846848,16846848] 4 ((alphabet 0).drop 4) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (16842752::(alphabet 0).drop 5) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g191 L m
private theorem g189 : Group 0 [17891328,17891328,16846848,16846848] 4 ((alphabet 0).drop 3) 139808 := by
  intro L m; change L∈TraceBags15.bags 4 (16846848::(alphabet 0).drop 4) 139808 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g190 L m
private theorem g152 : Group 0 [17891328,17891328,16846848] 5 ((alphabet 0).drop 3) 16986656 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g153 g189
private theorem g132 : Group 0 [17891328,17891328] 6 ((alphabet 0).drop 3) 33833504 :=
  fork (a:=16846848) (tail:=(alphabet 0).drop 4) g133 g152
private theorem g206 : Group 0 [17891328,17891328,17825792] 5 ((alphabet 0).drop 2) 16007712 :=
  closeGroup [] (by decide +kernel)
private theorem g131 : Group 0 [17891328,17891328] 6 ((alphabet 0).drop 2) 33833504 :=
  fork (a:=17825792) (tail:=(alphabet 0).drop 3) g132 g206
private theorem g207 : Group 0 [17891328,17891328,17825793] 5 ((alphabet 0).drop 1) 16007711 :=
  closeGroup [] (by decide +kernel)
private theorem g130 : Group 0 [17891328,17891328] 6 ((alphabet 0).drop 1) 33833504 :=
  fork (a:=17825793) (tail:=(alphabet 0).drop 2) g131 g207
private theorem g208 : Group 0 [17891328,17891328,17891328] 5 ((alphabet 0).drop 0) 15942176 :=
  closeGroup [] (by decide +kernel)
private theorem g129 : Group 0 [17891328,17891328] 6 ((alphabet 0).drop 0) 33833504 :=
  fork (a:=17891328) (tail:=(alphabet 0).drop 1) g130 g208
private theorem g42 : Group 0 [17891328] 7 ((alphabet 0).drop 0) 51724832 :=
  fork (a:=17891328) (tail:=(alphabet 0).drop 1) g43 g129
private theorem g1 : Group 0 [] 8 ((alphabet 0).drop 0) 69616160 :=
  fork (a:=17891328) (tail:=(alphabet 0).drop 1) g2 g42
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 8 (alphabet 0) (target 0)) : Good 0 L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.NineCutForm0
