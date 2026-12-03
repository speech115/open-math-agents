import SevenPalettes14
namespace Erdos23AdjacentNine.SevenTraceTable14_11
open TripleModel14
open SevenPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g3 : Group (model 11) [] 7 (((model 11).alphabet).drop 2) 35922737 :=
  closeGroup (model 11) [(112582,92,12),(235206,39,19),(235206,39,19),(186054,92,12),(111846,35,51),(185574,92,12),(111846,35,51)] (by decide +kernel)
private theorem g6 : Group (model 11) [16846848] 6 (((model 11).alphabet).drop 3) 19075889 :=
  closeGroup (model 11) [(235462,39,19),(235462,39,19),(186310,92,12),(260038,92,12),(247750,88,60),(247750,88,60),(223174,92,12)] (by decide +kernel)
private theorem g7 : Group (model 11) [16846848,16842752] 5 (((model 11).alphabet).drop 2) 2233137 :=
  closeGroup (model 11) [(234726,39,19),(246982,92,12),(234726,39,19),(111846,35,51),(185574,39,19),(246982,92,12),(234726,39,19),(222406,92,12),(111846,35,51),(185574,39,19)] (by decide +kernel)
private theorem g5 : Group (model 11) [16846848] 6 (((model 11).alphabet).drop 2) 19075889 :=
  fork (model 11) (a:=16842752) (tail:=((model 11).alphabet).drop 3) g6 g7
private theorem g8 : Group (model 11) [16846848,16846848] 5 (((model 11).alphabet).drop 1) 2229041 :=
  closeGroup (model 11) [(259302,35,51),(259302,35,51),(238822,39,35),(247014,39,3),(238822,39,35),(247014,39,3),(111846,35,51),(222438,39,35),(238822,39,35),(247014,39,3),(111846,35,51),(222438,39,35)] (by decide +kernel)
private theorem g4 : Group (model 11) [16846848] 6 (((model 11).alphabet).drop 1) 19075889 :=
  fork (model 11) (a:=16846848) (tail:=((model 11).alphabet).drop 2) g5 g8
private theorem g2 : Group (model 11) [] 7 (((model 11).alphabet).drop 1) 35922737 :=
  fork (model 11) (a:=16846848) (tail:=((model 11).alphabet).drop 2) g3 g4
private theorem g12 : Group (model 11) [17825792] 6 (((model 11).alphabet).drop 3) 18096945 :=
  closeGroup (model 11) [(8188,30,7),(8188,30,7),(32636,23,7),(32636,23,7),(20348,23,3),(12156,23,3),(20348,23,3)] (by decide +kernel)
private theorem g13 : Group (model 11) [17825792,16842752] 5 (((model 11).alphabet).drop 2) 1254193 :=
  closeGroup (model 11) [(531580,39,27),(7292,35,27),(662652,35,58),(19580,39,11),(1068156,92,5),(1592444,88,52),(531580,39,27),(7292,35,27),(662652,35,58)] (by decide +kernel)
private theorem g11 : Group (model 11) [17825792] 6 (((model 11).alphabet).drop 2) 18096945 :=
  fork (model 11) (a:=16842752) (tail:=((model 11).alphabet).drop 3) g12 g13
private theorem g20 : Group (model 11) [17825792,16846848] 5 (((model 11).alphabet).drop 7) 1250097 :=
  closeGroup (model 11) [(162940,23,7),(31868,23,7),(162940,23,7),(1079420,30,5),(1734780,104,56),(162940,39,11),(31868,30,5),(162940,30,5)] (by decide +kernel)
private theorem g21 : Group (model 11) [17825792,16846848,1048592] 4 (((model 11).alphabet).drop 6) 201505 :=
  closeGroup (model 11) [(142460,39,11),(150652,39,11),(7292,35,27),(1059964,39,43),(1068156,39,11),(1191036,35,58),(1723516,35,58)] (by decide +kernel)
private theorem g19 : Group (model 11) [17825792,16846848] 5 (((model 11).alphabet).drop 6) 1250097 :=
  fork (model 11) (a:=1048592) (tail:=((model 11).alphabet).drop 7) g20 g21
private theorem g22 : Group (model 11) [17825792,16846848,1048593] 4 (((model 11).alphabet).drop 5) 201504 :=
  closeGroup (model 11) [(1069180,92,5),(1073276,39,35),(1728636,88,60),(142460,39,11),(150652,39,11),(7292,35,27),(1059964,39,43),(1068156,39,11),(1191036,35,58),(1723516,35,58)] (by decide +kernel)
private theorem g18 : Group (model 11) [17825792,16846848] 5 (((model 11).alphabet).drop 5) 1250097 :=
  fork (model 11) (a:=1048593) (tail:=((model 11).alphabet).drop 6) g19 g22
private theorem g17 : Group (model 11) [17825792,16846848] 5 (((model 11).alphabet).drop 4) 1250097 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 11).alphabet).drop 5) 1250097 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g18 L m
private theorem g16 : Group (model 11) [17825792,16846848] 5 (((model 11).alphabet).drop 3) 1250097 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 11).alphabet).drop 4) 1250097 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g17 L m
private theorem g15 : Group (model 11) [17825792,16846848] 5 (((model 11).alphabet).drop 2) 1250097 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 11).alphabet).drop 3) 1250097 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g16 L m
private theorem g14 : Group (model 11) [17825792,16846848] 5 (((model 11).alphabet).drop 1) 1250097 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 11).alphabet).drop 2) 1250097 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g15 L m
private theorem g10 : Group (model 11) [17825792] 6 (((model 11).alphabet).drop 1) 18096945 :=
  fork (model 11) (a:=16846848) (tail:=((model 11).alphabet).drop 2) g11 g14
private theorem g23 : Group (model 11) [17825792,17825792] 5 (((model 11).alphabet).drop 0) 271153 :=
  closeGroup (model 11) [(149502,23,3),(133118,23,3),(149502,23,3),(2046,23,3),(149502,23,3)] (by decide +kernel)
private theorem g9 : Group (model 11) [17825792] 6 (((model 11).alphabet).drop 0) 18096945 :=
  fork (model 11) (a:=17825792) (tail:=((model 11).alphabet).drop 1) g10 g23
private theorem g1 : Group (model 11) [] 7 (((model 11).alphabet).drop 0) 35922737 :=
  fork (model 11) (a:=17825792) (tail:=((model 11).alphabet).drop 1) g2 g9
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 11).alphabet) ((model 11).target)) : Good (model 11) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTable14_11
