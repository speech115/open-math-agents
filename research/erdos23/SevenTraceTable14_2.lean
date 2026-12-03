import SevenPalettes14
namespace Erdos23AdjacentNine.SevenTraceTable14_2
open TripleModel14
open SevenPalettes14 (model)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem g3 : Group (model 2) [] 7 (((model 2).alphabet).drop 2) 40108817 :=
  closeGroup (model 2) [] (by decide +kernel)
private theorem g5 : Group (model 2) [17825792] 6 (((model 2).alphabet).drop 2) 22283025 :=
  closeGroup (model 2) [(1984,39,3),(1984,39,3),(1536,39,3),(1536,39,3),(1536,39,3),(1536,39,3),(1536,39,3),(1536,39,3),(1536,39,3),(1536,39,3)] (by decide +kernel)
private theorem g12 : Group (model 2) [17825792,17825792] 5 (((model 2).alphabet).drop 7) 4457233 :=
  closeGroup (model 2) [] (by decide +kernel)
private theorem g13 : Group (model 2) [17825792,17825792,1114368] 4 (((model 2).alphabet).drop 6) 3342865 :=
  closeGroup (model 2) [(1056,7,31),(1049632,7,31),(1049632,88,44),(1573920,7,63),(1049632,88,60),(1721376,7,63)] (by decide +kernel)
private theorem g11 : Group (model 2) [17825792,17825792] 5 (((model 2).alphabet).drop 6) 4457233 :=
  fork (model 2) (a:=1114368) (tail:=((model 2).alphabet).drop 7) g12 g13
private theorem g10 : Group (model 2) [17825792,17825792] 5 (((model 2).alphabet).drop 5) 4457233 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 2).alphabet).drop 6) 4457233 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g11 L m
private theorem g9 : Group (model 2) [17825792,17825792] 5 (((model 2).alphabet).drop 4) 4457233 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 2).alphabet).drop 5) 4457233 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g10 L m
private theorem g8 : Group (model 2) [17825792,17825792] 5 (((model 2).alphabet).drop 3) 4457233 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 2).alphabet).drop 4) 4457233 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g9 L m
private theorem g7 : Group (model 2) [17825792,17825792] 5 (((model 2).alphabet).drop 2) 4457233 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 2).alphabet).drop 3) 4457233 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g8 L m
private theorem g6 : Group (model 2) [17825792,17825792] 5 (((model 2).alphabet).drop 1) 4457233 := by
  intro L m; change L∈TraceBags15.bags 5 (17825792::((model 2).alphabet).drop 2) 4457233 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g7 L m
private theorem g4 : Group (model 2) [17825792] 6 (((model 2).alphabet).drop 1) 22283025 :=
  fork (model 2) (a:=17825792) (tail:=((model 2).alphabet).drop 2) g5 g6
private theorem g2 : Group (model 2) [] 7 (((model 2).alphabet).drop 1) 40108817 :=
  fork (model 2) (a:=17825792) (tail:=((model 2).alphabet).drop 2) g3 g4
private theorem g18 : Group (model 2) [17891328] 6 (((model 2).alphabet).drop 4) 22217489 :=
  closeGroup (model 2) [(1984,39,3),(1984,39,3),(1984,39,3),(1984,39,3),(1984,39,3),(1984,39,3),(1984,39,3),(1984,39,3)] (by decide +kernel)
private theorem g19 : Group (model 2) [17891328,16842752] 5 (((model 2).alphabet).drop 3) 5374737 :=
  closeGroup (model 2) [(1792,39,3),(1792,39,3),(1792,39,3),(1792,39,3),(1792,39,3),(1792,39,3),(1792,39,3),(1792,39,3),(1792,39,3),(1792,39,3),(1792,39,3),(1792,39,3)] (by decide +kernel)
private theorem g17 : Group (model 2) [17891328] 6 (((model 2).alphabet).drop 3) 22217489 :=
  fork (model 2) (a:=16842752) (tail:=((model 2).alphabet).drop 4) g18 g19
private theorem g20 : Group (model 2) [17891328,16846848] 5 (((model 2).alphabet).drop 2) 5370641 :=
  closeGroup (model 2) [] (by decide +kernel)
private theorem g16 : Group (model 2) [17891328] 6 (((model 2).alphabet).drop 2) 22217489 :=
  fork (model 2) (a:=16846848) (tail:=((model 2).alphabet).drop 3) g17 g20
private theorem g27 : Group (model 2) [17891328,17825792] 5 (((model 2).alphabet).drop 7) 4391697 :=
  closeGroup (model 2) [(1024,7,15),(1024,7,15)] (by decide +kernel)
private theorem g29 : Group (model 2) [17891328,17825792,1114368] 4 (((model 2).alphabet).drop 7) 3277329 :=
  closeGroup (model 2) [(1049600,39,3),(1049600,39,3),(1049600,39,3),(1573888,88,52),(1049600,7,47),(1573888,88,52),(656416,7,31),(656416,7,31),(656416,7,31),(656416,7,31)] (by decide +kernel)
private theorem g31 : Group (model 2) [17891328,17825792,1114368,1114368] 3 (((model 2).alphabet).drop 7) 2162961 :=
  closeGroup (model 2) [(1573888,88,60),(1573888,88,60),(1573888,88,60),(1573888,88,60),(1573888,88,60),(1573888,88,60),(1573920,7,63),(1573920,7,63),(1573920,7,63),(1573920,7,31),(1721376,7,63),(1721376,7,31),(1721376,7,31),(1721376,7,31)] (by decide +kernel)
private theorem g32 : Group (model 2) [17891328,17825792,1114368,1114368,1114368] 2 (((model 2).alphabet).drop 6) 1048593 :=
  closeGroup (model 2) [(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,88,60)] (by decide +kernel)
private theorem g30 : Group (model 2) [17891328,17825792,1114368,1114368] 3 (((model 2).alphabet).drop 6) 2162961 :=
  fork (model 2) (a:=1114368) (tail:=((model 2).alphabet).drop 7) g31 g32
private theorem g28 : Group (model 2) [17891328,17825792,1114368] 4 (((model 2).alphabet).drop 6) 3277329 :=
  fork (model 2) (a:=1114368) (tail:=((model 2).alphabet).drop 7) g29 g30
private theorem g26 : Group (model 2) [17891328,17825792] 5 (((model 2).alphabet).drop 6) 4391697 :=
  fork (model 2) (a:=1114368) (tail:=((model 2).alphabet).drop 7) g27 g28
private theorem g25 : Group (model 2) [17891328,17825792] 5 (((model 2).alphabet).drop 5) 4391697 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 2).alphabet).drop 6) 4391697 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g26 L m
private theorem g24 : Group (model 2) [17891328,17825792] 5 (((model 2).alphabet).drop 4) 4391697 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 2).alphabet).drop 5) 4391697 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g25 L m
private theorem g23 : Group (model 2) [17891328,17825792] 5 (((model 2).alphabet).drop 3) 4391697 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 2).alphabet).drop 4) 4391697 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g24 L m
private theorem g22 : Group (model 2) [17891328,17825792] 5 (((model 2).alphabet).drop 2) 4391697 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 2).alphabet).drop 3) 4391697 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g23 L m
private theorem g21 : Group (model 2) [17891328,17825792] 5 (((model 2).alphabet).drop 1) 4391697 := by
  intro L m; change L∈TraceBags15.bags 5 (17825792::((model 2).alphabet).drop 2) 4391697 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g22 L m
private theorem g15 : Group (model 2) [17891328] 6 (((model 2).alphabet).drop 1) 22217489 :=
  fork (model 2) (a:=17825792) (tail:=((model 2).alphabet).drop 2) g16 g21
private theorem g40 : Group (model 2) [17891328,17891328] 5 (((model 2).alphabet).drop 7) 4326161 :=
  closeGroup (model 2) [(1048576,88,56),(1048576,88,56),(1048576,88,56),(1048576,88,56),(1703936,88,56),(1048576,88,56),(1703936,88,56),(148512,7,15),(148512,7,15),(148512,7,15),(148512,7,15),(148512,7,15)] (by decide +kernel)
private theorem g43 : Group (model 2) [17891328,17891328,1114368] 4 (((model 2).alphabet).drop 8) 3211793 :=
  closeGroup (model 2) [(1572864,88,60),(1572864,88,60),(1703936,88,60),(1572864,88,60),(1703936,88,60),(1572864,88,60),(1703936,88,60),(1703936,88,60),(1572864,88,60),(1703936,88,60)] (by decide +kernel)
private theorem g44 : Group (model 2) [17891328,17891328,1114368,1114112] 3 (((model 2).alphabet).drop 7) 2097681 :=
  closeGroup (model 2) [(1180704,7,47),(1180704,39,11),(1180704,39,11),(1180704,39,11),(1721376,7,63),(1180704,7,47),(1180704,39,11),(1721376,7,47),(1180704,7,47),(1180704,39,11),(1721376,7,47),(1721376,88,60),(1180704,7,47),(1721376,88,60)] (by decide +kernel)
private theorem g42 : Group (model 2) [17891328,17891328,1114368] 4 (((model 2).alphabet).drop 7) 3211793 :=
  fork (model 2) (a:=1114112) (tail:=((model 2).alphabet).drop 8) g43 g44
private theorem g45 : Group (model 2) [17891328,17891328,1114368,1114368] 3 (((model 2).alphabet).drop 6) 2097425 :=
  closeGroup (model 2) [(1573920,7,63),(1573920,7,63),(1573920,7,63),(1573920,39,3),(1573920,39,3),(1721376,7,63),(1721376,7,63),(1721376,7,63),(1721376,88,60),(1721376,7,47),(1721376,88,60),(1721376,7,47),(1721376,88,60),(1721376,88,60)] (by decide +kernel)
private theorem g41 : Group (model 2) [17891328,17891328,1114368] 4 (((model 2).alphabet).drop 6) 3211793 :=
  fork (model 2) (a:=1114368) (tail:=((model 2).alphabet).drop 7) g42 g45
private theorem g39 : Group (model 2) [17891328,17891328] 5 (((model 2).alphabet).drop 6) 4326161 :=
  fork (model 2) (a:=1114368) (tail:=((model 2).alphabet).drop 7) g40 g41
private theorem g38 : Group (model 2) [17891328,17891328] 5 (((model 2).alphabet).drop 5) 4326161 := by
  intro L m; change L∈TraceBags15.bags 5 (16777216::((model 2).alphabet).drop 6) 4326161 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g39 L m
private theorem g37 : Group (model 2) [17891328,17891328] 5 (((model 2).alphabet).drop 4) 4326161 := by
  intro L m; change L∈TraceBags15.bags 5 (16781312::((model 2).alphabet).drop 5) 4326161 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g38 L m
private theorem g36 : Group (model 2) [17891328,17891328] 5 (((model 2).alphabet).drop 3) 4326161 := by
  intro L m; change L∈TraceBags15.bags 5 (16842752::((model 2).alphabet).drop 4) 4326161 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g37 L m
private theorem g35 : Group (model 2) [17891328,17891328] 5 (((model 2).alphabet).drop 2) 4326161 := by
  intro L m; change L∈TraceBags15.bags 5 (16846848::((model 2).alphabet).drop 3) 4326161 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g36 L m
private theorem g34 : Group (model 2) [17891328,17891328] 5 (((model 2).alphabet).drop 1) 4326161 := by
  intro L m; change L∈TraceBags15.bags 5 (17825792::((model 2).alphabet).drop 2) 4326161 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g35 L m
private theorem g33 : Group (model 2) [17891328,17891328] 5 (((model 2).alphabet).drop 0) 4326161 := by
  intro L m; change L∈TraceBags15.bags 5 (17891328::((model 2).alphabet).drop 1) 4326161 at m
  rw [TraceBags15.bags_cons,if_neg (by decide),if_neg (by decide),List.append_nil] at m
  exact g34 L m
private theorem g14 : Group (model 2) [17891328] 6 (((model 2).alphabet).drop 0) 22217489 :=
  fork (model 2) (a:=17891328) (tail:=((model 2).alphabet).drop 1) g15 g33
private theorem g1 : Group (model 2) [] 7 (((model 2).alphabet).drop 0) 40108817 :=
  fork (model 2) (a:=17891328) (tail:=((model 2).alphabet).drop 1) g2 g14
theorem all_profiles (L : List ℕ) (hm : L∈TraceBags15.bags 7 ((model 2).alphabet) ((model 2).target)) : Good (model 2) L :=
  g1 L hm
#print axioms all_profiles
end Erdos23AdjacentNine.SevenTraceTable14_2
