import Residual22LowDegreeData

/-!
Deletion certificates for triangle-free graphs of maximum degree at most four.
At order eleven the edge count is exactly 22. Each extension row lists the
neighborhood of the new vertex, the target graph and a vertex permutation.
The finite audit checks the relabelings and exhausts all legal neighborhoods.
-/
namespace Erdos23Regular22
open Erdos23Residual22
set_option Elab.async false

private def graphs : Nat → Array Nat
  | 0 => #[0x0]
  | 1 => #[0x0]
  | 2 => #[0x21]
  | 3 => #[0x62]
  | 4 => #[0x163,0x263,0x664]
  | 5 => #[0x3165,0x6265,0x3666]
  | 6 => #[0x33167,0x53167,0x8b167,0xc3167,0x33668,0x4b668,
      0xcb669]
  | 7 => #[0x633169,0xa33169,0x1133169,0x1833169,0x3033169,0xc53169,
      0x1853169,0x188b169,0x18c3169,0x93366a,0x193366b,0x114b66a,
      0x304b66a,0xcb669,0x1cb66a,0x19cb66c]
  | 8 => #[0xc463316c,0xe063316c,0x1c063316c,0xc4a3316c,0xe0a3316c,0x144a3316c,
      0x1c0a3316c,0x3913316c,0xe113316c,0xc583316c,0x3b03316c,0xc703316c,
      0x38c5316c,0x1c0c5316c,0x19185316c,0x398c316c,0x2493366c,0x6493366d,
      0xc493366d,0x1c093366d,0x6593366e,0xa593366e,0x18193366d,0x18914b66d,
      0x640cb66c,0x981cb66d,0x999cb66f,0x1999cb670]
  | 9 => #[0x70c463316f,0xb0c463316f,0xe0c463316f,0x190c463316f,0x70e063316f,0xb0e063316f,
      0xe0e063316f,0x182e063316f,0xe1c063316f,0xe0c4a3316f,0xa2e0a3316f,0x182e0a3316f,
      0x188e0a3316f,0xe144a3316f,0x119c0a3316f,0x703913316f,0x1603913316f,0x10ce113316f,
      0x184e113316f,0x10cc583316f,0x623b03316f,0x10cc703316f,0xe064933670,0x70c4933670,
      0xe1c0933670,0xc065933670,0x18065933670,0x1c065933671,0xc0a5933670,0xc98914b670,
      0x4c640cb66f,0x130981cb670,0x180999cb671,0x1999cb670]
  | 10 => #[0x19070c4633172,0x38070c4633172,0xd0b0c4633172,0x190b0c4633172,0x190e0c4633172,0x310e0c4633172,
      0x26190c4633172,0x18270e0633172,0x30270e0633172,0x38070e0633172,0xd0b0e0633172,0x182b0e0633172,
      0x302b0e0633172,0x182e0e0633172,0x23182e0633172,0x26182e0633172,0x302e1c0633172,0x310e1c0633172,
      0x118e0c4a33172,0x218e0c4a33172,0x188a2e0a33172,0x218a2e0a33172,0x22388e0a33172,0x118e144a33172,
      0x218e144a33172,0x308e144a33172,0x28319c0a33172,0x1c07039133172,0x2510ce1133172,0x2510cc5833172,
      0x1c0e064933673,0x30070c4933672,0x38070c4933673,0x112e1c0933673,0x312e1c0933674,0x140c065933672,
      0x120c0a5933672,0x320c0a5933673,0x130c98914b673,0x330c98914b674,0x3804c640cb672,0x28130981cb672]
  | 11 => #[0xe04d0b0e0633176,0xca188a2e0a33176]
  | _ => #[]

private def steps : Nat → Array Nat
  | 0 => #[0x1]
  | 1 => #[0x4000041]
  | 2 => #[0x80400080000000084000042]
  | 3 => #[0xc84020180000000c48010100000000c84010080000000c84000044]
  | 4 => #[0x1084c0003000000108c4000280000010c84000183,0x10c840103000000090c4000240000008d00400183,0x108c042024000000c085000200000010c8402018000000c81040010000000c90040008000000d084000046]
  | 5 => #[0x150c84030600000150c84020440000150c48010300000150c84010280000150c84000185,0x90540c3048000009144c030440000085014c303000000950c4030240000094d00430185,0x150c8406064000014c08505060000014d0840504400000c1485000400000150c840502400000d4085000200000150c840401800000d48104201000000d49004200800000d508400004a]
  | 6 => #[0x1950c84040c00001914c84030a00001914c84020840001950c84030600001950c84020440001950c48010300001950c84010280001950c84000188,0x18c9500450c000019148c406090000148d180410840001950c840606000014c9900410440001950c840503000015188c4010280001590c84010188,0xc09950410a00001490c58020900001490d84020880001950c84070600000d49810410300000d49900410280001590c84020187,0x905814c60900000905940c608800018c1485080840001950c84080600001590c84070440001590c48060300001590c84060280001590c84030188,0x190c0854a0e0000190d4840a0c400018c1485090c00001914c840a0a400018d4085090a000018d5084090840000c19485000800001950c840a064000194c08509060000194d084090440000d81485000400001950c84090240000d94085000200000d9508400004e,0x1950c840c0c00001194c840a098000191480c4b09000019148c04b0880000c189504408000011588c04a0640001950084cb0600001950c840b0440000d814850404000015188c0490240000d94085020200001590c84090180000d58810420100000d58900420080000d9508402004f,
      0x19148c04f0980001490c580a0900001490d840a088000181490c4e0800001950c840f06400015084c18a06000015098c04a0440001941084ce04000015188c04a0240001950084ce0200001590c840a018000191480c4e01000019148c04e0080001950c840e0040001950c840d000f]
  | 7 => #[0x1d950c84021c0001d518c84011a0001d518c8400184001d590c8401160001d590c8400144001d950c84010e0001d950c84000c47,0x1d950c84061c0001d914c8405184001d950c8405144001d950c84040e0001d950c84030c45,0xc1c9950441a00019d50c48051300019d50c84051280015d90c8400118001d950c84080e0001d950c84070386,0xc9d950441840015d90c84011180001884d51c40e0001d950c84090c40014d81c85010385,0x19d50c48061300019d50c84061280019d50c84021180001884d51c10e0001d950c840b0c4001d950c840a0386,0x1d950c840d1c00015c8d180461840015cc9900461440014dc9810460c4001d950c840c0385,
      0x1d950c840e1900015c8d180441840015d90c84041180008d41d85080c40008d9c150480385,0x15c90c58081900015c90d84081880015d90c84081180014c81c59080b00014c81d85080a800159d0c84090980014d81c85080387,0x9505c18c41900009505d80c4188001c850194cf1840008184d51c41180009804d51c4098001d950c840f0386,0x1d950c84131c0000dc1948501180000dd8148501140001d950084d20e0001d950c84120c40018d51c840a0c0001d914c84110a4000d9d4085070a0000d9d508407084001d950c8411064000d95c08507060000d95d08407044001d950c8410024d,0x1d950c8416180000c19c9504b100001d94c085150e0001d94d084150c40019cc1485120c0001d950c84150a40019cd4085120a00019cd508412084000dc1948502080001d950c84140640019d4c085110600019d4d08411044000dd81485000400019d50c8411024000dd9408500020000dd95084000050,0x1d950c4817190001d950c8417188000d81c95046180000dd94085081200015d90c841211800148d185c0511000148d19c405108000d9c1485080c000159cd084120980014c9905c050900014c991c405088001950c9c04c0600014d9d08407018d,
      0x15d188c0531240018c1c550841200015d90c84131180018dc1449041100018dc1485041080018c1c95044104001950c9c04f0c00011d94c84160980018c1c914480900018c1c950480880011d588c0560640018dc1085480600018dc1485080440018c1c950410240018dc148501018f,0xc9945d021900000c995c5021880000d88551c21600000d89d50421440000d9c950421240000dd948502118001d9148c058098001d950c84180648,0xd89505c12190000d8951c4121880018c551c8031800015d084c1961600018dd1484091400018dd508409120000d9d5084121180018dd5048031100018dd508403108001d950c84190980018c9505c000900018c951c4000880018dd50840b0600018dd508400018e,0x1d950c841b198001d490c581a190001d490d841a1880014850dd814180001d590c841a11800149d0c581411000149d0d841410800181d490c59100001d950c841a0980015c90c58140900015c90d84140880019c1490c590800015d90c84140180019d1480c590100019d148c0590080019d50c84180010]
  | 8 => #[0x21d950c8403320021d950c84021c0021d914c84011a0021d950c8401160021d950c84000e05,0x21d950c8407304021d950c84061c0021d914c84051a001e1518c8401184021d950c840516001e1590c8401144021d950c84040e001e1950c84000c48,0x21d950c84081c001e1518c84061a001e1518c840218401e1590c840616001e1590c840214401e1950c84060e001e1950c84020c47,0x18a150c5c033100214dc990049230021d950c84091c00194c86101c30e04,0x21d950c840c310021d950c840b3040182084d51c51c0021d914c840a184021d950c840a1440150c85d82070e00158c86101c30c47,0x1d08e15804a2a002108dd5804d230021d950c840d1c001e1950c840a0e04,
      0x21d950c840e23001c8150e05891c001e1914c840d18401e1950c840d144001a084d51c50e001e1950c84090c46,0x210d5d8840f380021d950c84102c000d6019c85051a0021d950c840f0e04,0x21d950c4812310021d950c8412308021d950c84112180182048d51cc1a0019e150c480a130019e150c840a1280161d90c840111801e1950c840f0388,0x18a150c5c01310018a150dc4013080188d4205d012300188d421c501228021d950c8413218019e150c8401118019cd42085010387,0x8e1d950443040201950c85d42c00214c1d885142840214dc1885142440021884d51c40e0021d950c84140c46,0x186150dc809320018a150c5c02310018a150dc40230801c9950c601423001c9950e0414228021d950c8415218019e150c4809130019e150c8409128019e150c840211801e1950c8414038a,
      0x14608d181cd38001460c9901cd340014a0d9d00503040144e09811cd2c00148e19c10502840148da01d05024400d6181c850e1c0015e08d1804d184015e0c99004d144015ce098104d0c4a,0x15d21884c0e230015e1188c40e228015e190c840e2180151c86180ce1c00161c8d1804e1840161cc99004e1440160dc98104e0c4014e181c850e0388,0x149205c18cc260015e0c99004c244015e1188c40c22801508601d8cc1900161c8d1804c1840161d90c840c118014d9c60108c0c40158e01c490c0388,0x1860dc1508b380018a0dc150473040188e1c1504728401960c1c490b19000a1505d80cb188009951c60c0b18401960c1c85071180194e01c85070988,0xe1c194850438000e1d814850434000c1a1c950442c000d821c950441c04,0x21159c8c05638000c1da09505430000c1a1c95040280021d950c84161c000e1c194850618000de1814850014000e19c1485140c07,
      0xc19ca1504930000dda1408511220019e0c1485161c000de0158850118000de14188501140021d950c84170e001a0d51c84140c000e19d4085100a000e195c085100609,0xd821c9505822400de1500858722000de15188407204021d950c84181c000e1c194850718000e1d814850714001da0c1085560e001da0c1485160c40180c86151c40c001e1914c84160a4018e01d0854f0a001a0d15c840f08401e1950c8416064018e1c10854f06001a0d51c840f044018c21c950440250,0x21d950c841b380021d950c841a3000219d50c841928000c219c95055200021d950c841918000e019c9505510000e1c19485080807,0x18c21c950573000219d14c841c24000c19e095042200021d950c841c18000d821c9504210001a1cc1485170c000de0194850208000e1d81485020408,0x1611884c1d62600161189cc05624400e1d8148503240016119c8c05622400e1d940850322000e1d950840320401e194c0851c0e001e194d0841c0c4018dc12085510c001e1950c841c0a4018dc21085510a0018dc214851108401e1950c8419064018c208551c0060018c209d5040044018c21c950400250,0x219d148c05d26000d9e014850d24000da1d40850d22000de15881052210021d950c841d19000dd8209504d18000d8209d505212000e195c8104d11000da01c950520c000e1589c104d09000d60981c50d060b,
      0x8c5961d083800008e1945d083100008e195c5083080215890c5c1e2900215890dc41e28802159d0c841e2180020c9945d081900020c995c5081880020dd948508118021d950c841e098a,0x14a105cc199340014a11c4c1993200190de148413300021d950c841f2600194dd2084152400194de108415220015e1084c19916001a0dd14841314001a0dd50841312001a0dd508415060a,0x21d950c8420300018215d084df20001a01d490c5f10001a1d50c841e0004,0x21d950c84210001]
  | 9 => #[0x261d950c8401700261d950c84003202,0x261d950c8403320261d950c84021a02,0x261d950c8405620261d950c84043202,0x261d950c84064c0225d950c84041c0225d914c84031a0225d950c8403160225d950c84000e05,0x261d950c8409700261d950c840860425e1950c8407504261d950c84073044,0x261d950c840c60425e1590c840b484261d950c840b304261d950c840a1a01e61518c84021845,
      0x2582084d51cd604261d950c840d3042,0x261d950c840f4c0261d914c840e4a0261d950c840e460225d950c840d1c0225d914c840b1a0225d950c840b160225d950c84070e07,0x261d950c8411620261d950c84106042,0x2609950dc4136201a0a550c5c05610261d950c84134301a4a150c5c06310261d950c84122305,0x248d581e05156100c261c9950544a0261d950c8415430261d950c84143104,0x15d0c865820e4c014919e44e00e4a01491a5c4e00e460188164c61d0c4301a42084d51cc1c01650c85d820e0e06,
      0x15c2484d1a034c01492461c18d44a0261d914c84164841492605c18d4460261d950c84164441641c84d920b1c0225d914c8414184225d950c84141441610c85d824b0e01618c86501c30c4a,0x21904dd64097620261d950c8419610261d950c84184301e508e1580552a0261d950c84172305,0x161085e580d858016109c6580d8540261d950c841a5041c0a550c61934c01da2514c48184841da2550c48184441e48150e05931c01e61914c84181841e61950c8418144025a084d51ca0e01e61950c84130c4b,0xdc21524858b700261d950c841b3800e56019c850b1a03,0xc065c9952135200dd2416085821a02,0x188245cd52015800c1e15248583520261d950c841c4a00d5e012485831a04,
      0x1492461d80d54a01a1e550c4816430195c610e48161a0164c981c61151304,0x261cd418851d580261d950c841d4a02,0xdc26158851c7001866150dc8125202,0xc1e6158851d5201,0xe01a5c95046600261d950c841e38018d025ca145c3000e41a1c950412800e61c194850d1805,0x261d950c8420700261d950c841f6000c1a485d52055000d82486151c53004,
      0x261d950c842262424c1885d522162024c1886151e1604188415261cc860025e1950c84214240de61500858f4200de61518840f404261d950c84212240e5e1500858f2200e5e1518840f2041a4c21c95048024b,0x18d025ca145d600261d950c84232802,0xe61c19485114801,0xc0865961d104000e61c19485100802,0x261d950c84256400e419e0950446000e61d8148504440261d950c84242404,0x261d950c842766025d058e1482664025d1860d48266200d81c656091960025e1950c48264600da5e01449194400da61d404919420261d950c84262600e59e01485192400e5a1d4085192200e560981c519060b,
      0x261d950c84287001,0x261d950c84295001,0x1a61d50c84284001,0x0]
  | 10 => #[0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x2a61d950c8400e041,0x0,
      0x26a1d950c84009a01,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x2a61d950c8401ca01,0x0,0x0,0x0,
      0x0,0x0,0x9a568c61d008e01,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0,
      0x0,0x0,0x0,0x0,0x0,0x0]
  | _ => #[]
private def unpack (x : Nat) : List Nat :=
  (List.range (x%64)).map (fun i => (x >>> (6+60*i)) % (2^60))
def edgeFloor (n : Nat) := (#[0,0,1,2,3,5,7,9,12,15,18,22] : Array Nat)[n]?.getD 0
def modelSize (n : Nat) := (#[1,1,1,1,3,3,7,16,28,34,42,2] : Array Nat)[n]?.getD 0
def spec : CensusSpec :=
  ⟨10,22,10,(fun _ => 6),edgeFloor,modelSize,
    (fun n k => (graphs n)[k]?.getD 0),(fun n k => unpack ((steps n)[k]?.getD 0)),by decide,by decide⟩

def rowDegree : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => rowDegree n f + (f n).toNat

def degreeBound (n g s : Nat) : Bool :=
  (List.range (n+1)).all (fun i => decide (rowDegree (n+1) (newAdj (g/32) s n i) ≤ 4))

def levelCheck (C : CensusSpec) (n k : Nat) : Bool :=
  let g := C.graph n k
  let row := C.row n k
  row.all (halfStep C n g) &&
    (List.range (2^n)).all (fun s =>
      !admits C n g s || row.any (fun r => stepMask C r == s) || !degreeBound n g s)

private def run (p : Nat → Bool) (n : Nat) : Bool :=
  match n with
  | 0 => true
  | m+1 => p m && run p m

private theorem run_get {p : Nat → Bool} {n k : Nat} (h : run p n = true) (hk : k < n) : p k = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    have both := Bool.and_eq_true_iff.mp h
    by_cases eq : k=m
    · simpa only [eq] using both.1
    · exact ih both.2 (by omega)

private theorem v0_0 : levelCheck spec 0 0 = true := by decide +kernel
private theorem all0 : run (levelCheck spec 0) 1 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨v0_0, ?_⟩
  rfl

private theorem v1_0 : levelCheck spec 1 0 = true := by decide +kernel
private theorem all1 : run (levelCheck spec 1) 1 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨v1_0, ?_⟩
  rfl

private theorem v2_0 : levelCheck spec 2 0 = true := by decide +kernel
private theorem all2 : run (levelCheck spec 2) 1 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨v2_0, ?_⟩
  rfl

private theorem v3_0 : levelCheck spec 3 0 = true := by decide +kernel
private theorem all3 : run (levelCheck spec 3) 1 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨v3_0, ?_⟩
  rfl

private theorem v4_0 : levelCheck spec 4 0 = true := by decide +kernel
private theorem v4_1 : levelCheck spec 4 1 = true := by decide +kernel
private theorem v4_2 : levelCheck spec 4 2 = true := by decide +kernel
private theorem all4 : run (levelCheck spec 4) 3 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨v4_2, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v4_1, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v4_0, ?_⟩
  rfl

private theorem v5_0 : levelCheck spec 5 0 = true := by decide +kernel
private theorem v5_1 : levelCheck spec 5 1 = true := by decide +kernel
private theorem v5_2 : levelCheck spec 5 2 = true := by decide +kernel
private theorem all5 : run (levelCheck spec 5) 3 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨v5_2, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v5_1, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v5_0, ?_⟩
  rfl

private theorem v6_0 : levelCheck spec 6 0 = true := by decide +kernel
private theorem v6_1 : levelCheck spec 6 1 = true := by decide +kernel
private theorem v6_2 : levelCheck spec 6 2 = true := by decide +kernel
private theorem v6_3 : levelCheck spec 6 3 = true := by decide +kernel
private theorem v6_4 : levelCheck spec 6 4 = true := by decide +kernel
private theorem v6_5 : levelCheck spec 6 5 = true := by decide +kernel
private theorem v6_6 : levelCheck spec 6 6 = true := by decide +kernel
private theorem all6 : run (levelCheck spec 6) 7 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨v6_6, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v6_5, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v6_4, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v6_3, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v6_2, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v6_1, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v6_0, ?_⟩
  rfl

private theorem v7_0 : levelCheck spec 7 0 = true := by decide +kernel
private theorem v7_1 : levelCheck spec 7 1 = true := by decide +kernel
private theorem v7_2 : levelCheck spec 7 2 = true := by decide +kernel
private theorem v7_3 : levelCheck spec 7 3 = true := by decide +kernel
private theorem v7_4 : levelCheck spec 7 4 = true := by decide +kernel
private theorem v7_5 : levelCheck spec 7 5 = true := by decide +kernel
private theorem v7_6 : levelCheck spec 7 6 = true := by decide +kernel
private theorem v7_7 : levelCheck spec 7 7 = true := by decide +kernel
private theorem v7_8 : levelCheck spec 7 8 = true := by decide +kernel
private theorem v7_9 : levelCheck spec 7 9 = true := by decide +kernel
private theorem v7_10 : levelCheck spec 7 10 = true := by decide +kernel
private theorem v7_11 : levelCheck spec 7 11 = true := by decide +kernel
private theorem v7_12 : levelCheck spec 7 12 = true := by decide +kernel
private theorem v7_13 : levelCheck spec 7 13 = true := by decide +kernel
private theorem v7_14 : levelCheck spec 7 14 = true := by decide +kernel
private theorem v7_15 : levelCheck spec 7 15 = true := by decide +kernel
private theorem all7 : run (levelCheck spec 7) 16 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨v7_15, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_14, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_13, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_12, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_11, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_10, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_9, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_8, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_7, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_6, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_5, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_4, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_3, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_2, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_1, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v7_0, ?_⟩
  rfl

private theorem v8_0 : levelCheck spec 8 0 = true := by decide +kernel
private theorem v8_1 : levelCheck spec 8 1 = true := by decide +kernel
private theorem v8_2 : levelCheck spec 8 2 = true := by decide +kernel
private theorem v8_3 : levelCheck spec 8 3 = true := by decide +kernel
private theorem v8_4 : levelCheck spec 8 4 = true := by decide +kernel
private theorem v8_5 : levelCheck spec 8 5 = true := by decide +kernel
private theorem v8_6 : levelCheck spec 8 6 = true := by decide +kernel
private theorem v8_7 : levelCheck spec 8 7 = true := by decide +kernel
private theorem v8_8 : levelCheck spec 8 8 = true := by decide +kernel
private theorem v8_9 : levelCheck spec 8 9 = true := by decide +kernel
private theorem v8_10 : levelCheck spec 8 10 = true := by decide +kernel
private theorem v8_11 : levelCheck spec 8 11 = true := by decide +kernel
private theorem v8_12 : levelCheck spec 8 12 = true := by decide +kernel
private theorem v8_13 : levelCheck spec 8 13 = true := by decide +kernel
private theorem v8_14 : levelCheck spec 8 14 = true := by decide +kernel
private theorem v8_15 : levelCheck spec 8 15 = true := by decide +kernel
private theorem v8_16 : levelCheck spec 8 16 = true := by decide +kernel
private theorem v8_17 : levelCheck spec 8 17 = true := by decide +kernel
private theorem v8_18 : levelCheck spec 8 18 = true := by decide +kernel
private theorem v8_19 : levelCheck spec 8 19 = true := by decide +kernel
private theorem v8_20 : levelCheck spec 8 20 = true := by decide +kernel
private theorem v8_21 : levelCheck spec 8 21 = true := by decide +kernel
private theorem v8_22 : levelCheck spec 8 22 = true := by decide +kernel
private theorem v8_23 : levelCheck spec 8 23 = true := by decide +kernel
private theorem v8_24 : levelCheck spec 8 24 = true := by decide +kernel
private theorem v8_25 : levelCheck spec 8 25 = true := by decide +kernel
private theorem v8_26 : levelCheck spec 8 26 = true := by decide +kernel
private theorem v8_27 : levelCheck spec 8 27 = true := by decide +kernel
private theorem all8 : run (levelCheck spec 8) 28 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨v8_27, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_26, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_25, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_24, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_23, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_22, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_21, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_20, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_19, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_18, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_17, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_16, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_15, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_14, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_13, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_12, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_11, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_10, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_9, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_8, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_7, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_6, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_5, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_4, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_3, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_2, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_1, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v8_0, ?_⟩
  rfl

private theorem v9_0 : levelCheck spec 9 0 = true := by decide +kernel
private theorem v9_1 : levelCheck spec 9 1 = true := by decide +kernel
private theorem v9_2 : levelCheck spec 9 2 = true := by decide +kernel
private theorem v9_3 : levelCheck spec 9 3 = true := by decide +kernel
private theorem v9_4 : levelCheck spec 9 4 = true := by decide +kernel
private theorem v9_5 : levelCheck spec 9 5 = true := by decide +kernel
private theorem v9_6 : levelCheck spec 9 6 = true := by decide +kernel
private theorem v9_7 : levelCheck spec 9 7 = true := by decide +kernel
private theorem v9_8 : levelCheck spec 9 8 = true := by decide +kernel
private theorem v9_9 : levelCheck spec 9 9 = true := by decide +kernel
private theorem v9_10 : levelCheck spec 9 10 = true := by decide +kernel
private theorem v9_11 : levelCheck spec 9 11 = true := by decide +kernel
private theorem v9_12 : levelCheck spec 9 12 = true := by decide +kernel
private theorem v9_13 : levelCheck spec 9 13 = true := by decide +kernel
private theorem v9_14 : levelCheck spec 9 14 = true := by decide +kernel
private theorem v9_15 : levelCheck spec 9 15 = true := by decide +kernel
private theorem v9_16 : levelCheck spec 9 16 = true := by decide +kernel
private theorem v9_17 : levelCheck spec 9 17 = true := by decide +kernel
private theorem v9_18 : levelCheck spec 9 18 = true := by decide +kernel
private theorem v9_19 : levelCheck spec 9 19 = true := by decide +kernel
private theorem v9_20 : levelCheck spec 9 20 = true := by decide +kernel
private theorem v9_21 : levelCheck spec 9 21 = true := by decide +kernel
private theorem v9_22 : levelCheck spec 9 22 = true := by decide +kernel
private theorem v9_23 : levelCheck spec 9 23 = true := by decide +kernel
private theorem v9_24 : levelCheck spec 9 24 = true := by decide +kernel
private theorem v9_25 : levelCheck spec 9 25 = true := by decide +kernel
private theorem v9_26 : levelCheck spec 9 26 = true := by decide +kernel
private theorem v9_27 : levelCheck spec 9 27 = true := by decide +kernel
private theorem v9_28 : levelCheck spec 9 28 = true := by decide +kernel
private theorem v9_29 : levelCheck spec 9 29 = true := by decide +kernel
private theorem v9_30 : levelCheck spec 9 30 = true := by decide +kernel
private theorem v9_31 : levelCheck spec 9 31 = true := by decide +kernel
private theorem v9_32 : levelCheck spec 9 32 = true := by decide +kernel
private theorem v9_33 : levelCheck spec 9 33 = true := by decide +kernel
private theorem all9 : run (levelCheck spec 9) 34 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨v9_33, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_32, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_31, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_30, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_29, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_28, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_27, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_26, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_25, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_24, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_23, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_22, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_21, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_20, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_19, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_18, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_17, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_16, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_15, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_14, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_13, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_12, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_11, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_10, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_9, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_8, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_7, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_6, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_5, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_4, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_3, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_2, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_1, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v9_0, ?_⟩
  rfl

private theorem v10_0 : levelCheck spec 10 0 = true := by decide +kernel
private theorem v10_1 : levelCheck spec 10 1 = true := by decide +kernel
private theorem v10_2 : levelCheck spec 10 2 = true := by decide +kernel
private theorem v10_3 : levelCheck spec 10 3 = true := by decide +kernel
private theorem v10_4 : levelCheck spec 10 4 = true := by decide +kernel
private theorem v10_5 : levelCheck spec 10 5 = true := by decide +kernel
private theorem v10_6 : levelCheck spec 10 6 = true := by decide +kernel
private theorem v10_7 : levelCheck spec 10 7 = true := by decide +kernel
private theorem v10_8 : levelCheck spec 10 8 = true := by decide +kernel
private theorem v10_9 : levelCheck spec 10 9 = true := by decide +kernel
private theorem v10_10 : levelCheck spec 10 10 = true := by decide +kernel
private theorem v10_11 : levelCheck spec 10 11 = true := by decide +kernel
private theorem v10_12 : levelCheck spec 10 12 = true := by decide +kernel
private theorem v10_13 : levelCheck spec 10 13 = true := by decide +kernel
private theorem v10_14 : levelCheck spec 10 14 = true := by decide +kernel
private theorem v10_15 : levelCheck spec 10 15 = true := by decide +kernel
private theorem v10_16 : levelCheck spec 10 16 = true := by decide +kernel
private theorem v10_17 : levelCheck spec 10 17 = true := by decide +kernel
private theorem v10_18 : levelCheck spec 10 18 = true := by decide +kernel
private theorem v10_19 : levelCheck spec 10 19 = true := by decide +kernel
private theorem v10_20 : levelCheck spec 10 20 = true := by decide +kernel
private theorem v10_21 : levelCheck spec 10 21 = true := by decide +kernel
private theorem v10_22 : levelCheck spec 10 22 = true := by decide +kernel
private theorem v10_23 : levelCheck spec 10 23 = true := by decide +kernel
private theorem v10_24 : levelCheck spec 10 24 = true := by decide +kernel
private theorem v10_25 : levelCheck spec 10 25 = true := by decide +kernel
private theorem v10_26 : levelCheck spec 10 26 = true := by decide +kernel
private theorem v10_27 : levelCheck spec 10 27 = true := by decide +kernel
private theorem v10_28 : levelCheck spec 10 28 = true := by decide +kernel
private theorem v10_29 : levelCheck spec 10 29 = true := by decide +kernel
private theorem v10_30 : levelCheck spec 10 30 = true := by decide +kernel
private theorem v10_31 : levelCheck spec 10 31 = true := by decide +kernel
private theorem v10_32 : levelCheck spec 10 32 = true := by decide +kernel
private theorem v10_33 : levelCheck spec 10 33 = true := by decide +kernel
private theorem v10_34 : levelCheck spec 10 34 = true := by decide +kernel
private theorem v10_35 : levelCheck spec 10 35 = true := by decide +kernel
private theorem v10_36 : levelCheck spec 10 36 = true := by decide +kernel
private theorem v10_37 : levelCheck spec 10 37 = true := by decide +kernel
private theorem v10_38 : levelCheck spec 10 38 = true := by decide +kernel
private theorem v10_39 : levelCheck spec 10 39 = true := by decide +kernel
private theorem v10_40 : levelCheck spec 10 40 = true := by decide +kernel
private theorem v10_41 : levelCheck spec 10 41 = true := by decide +kernel
private theorem all10 : run (levelCheck spec 10) 42 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨v10_41, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_40, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_39, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_38, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_37, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_36, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_35, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_34, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_33, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_32, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_31, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_30, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_29, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_28, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_27, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_26, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_25, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_24, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_23, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_22, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_21, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_20, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_19, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_18, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_17, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_16, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_15, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_14, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_13, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_12, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_11, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_10, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_9, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_8, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_7, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_6, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_5, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_4, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_3, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_2, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_1, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨v10_0, ?_⟩
  rfl

theorem valid (n : Nat) (hn : n < 11) (k : Fin (spec.size n)) : levelCheck spec n k = true := by
  by_cases h0 : n=0
  · subst n
    exact run_get all0 k.isLt
  by_cases h1 : n=1
  · subst n
    exact run_get all1 k.isLt
  by_cases h2 : n=2
  · subst n
    exact run_get all2 k.isLt
  by_cases h3 : n=3
  · subst n
    exact run_get all3 k.isLt
  by_cases h4 : n=4
  · subst n
    exact run_get all4 k.isLt
  by_cases h5 : n=5
  · subst n
    exact run_get all5 k.isLt
  by_cases h6 : n=6
  · subst n
    exact run_get all6 k.isLt
  by_cases h7 : n=7
  · subst n
    exact run_get all7 k.isLt
  by_cases h8 : n=8
  · subst n
    exact run_get all8 k.isLt
  by_cases h9 : n=9
  · subst n
    exact run_get all9 k.isLt
  by_cases h10 : n=10
  · subst n
    exact run_get all10 k.isLt
  omega

#print axioms valid
end Erdos23Regular22
