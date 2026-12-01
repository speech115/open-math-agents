import Residual18TenSteps
namespace Erdos23Restore18
open Erdos23Min19 Finset Erdos23Residual22
private def threeBitsWords (i : Nat) : Nat :=
  (if i < 11 then
   (if i < 5 then
    (if i < 2 then
     (if i < 1 then
      0xa8030a824931271821150492624ea00a2a0924c49c6082541249893a4042a824931275004550492624ea0280e0924c49d80301c1249893 else
      0xe00184860719b1c001490c0e336320482a0924c49cc090541249893a80a0a82493127c00c150492624ec0182a0924c49d2028541249893) else
     (if i < 3 then
      0x980243838c18953024070612624ea0280e0c24c49d80301c1849893981203230931275014064612624ec0180c8c24c49f0024243038cd8 else
      (if i < 4 then
       0xd012062309312750140c4612624ec018188c24c49d8018311849893b002862309312748108c4612624e5040988c24c49d8011311849893 else
       0x8a208427191127c009084e32224f4012109c64449e10242138c8893892044271911278208484e32224ec084109844cc5f004821308998b))) else
    (if i < 8 then
     (if i < 6 then
      0x89204507191127a0048d0718312ac0091a0e306254c012341c60c4a940146838c18952800cd0718312aa082109c64449cc1042138c8893 else
      (if i < 7 then
       0xc8024a438c18955004948718312a6009290e3062544812521c60c4a8c00ca438c18951810548718312a3001a90e30625680242838c8893 else
       0xa8030a830931271820950612624ea008aa0c24c49cc090521c60c4aa80a0a438c1895600c148718312a3006290e3062546042521c60c4a)) else
     (if i < 9 then
      0x84a02e038c189509205c0718312a1220b80e306254a003701c60c4a8c006e038c18953024150612624ec0182a0c24c49d2028541849893 else
      (if i < 10 then
       0xb0024e038c189550049c0718312a6009380e3062560812701c60c4a89024e038c189528019c0718312a3003380e3062543006701c60c4a else
       0xe0088e030839b148111c06107362c00a380c20e6c5800c701841cd8a4204e038c189528409c0718312a3081380e3062542902701c60c4a)))) else
   (if i < 16 then
    (if i < 13 then
     (if i < 12 then
      0xa4208e0309312760051c0612624e1441380c24c49d2042701849893a400ce030931270c205c0612624f8008b80c24c49d8011701849893 else
      0x8c0892230931271810a44612624ea028380c24c49f0030701849893b0060e0309312748421c0612624f800c380c24c49d4018701849893) else
     (if i < 14 then
      0x942096030931270c112c0612624e9021580c24c49c3042b01849893d002360309312760046c0612624e1220d80e3062558030911849893 else
      (if i < 15 then
       0xa8023a030931276042280c22662e4881501844cc5e1042a0308998ba80a160309312728422c0612624ec00c580c24c49cc018b01849893 else
       0xb0205a020173176002b40402e62ec018680c24c49c6108d018498938c209a030931279005340612624e600a680c24c49c6042d01849893))) else
    (if i < 19 then
     (if i < 17 then
      0x40d898840839b003b13108107363104202a81c66c58120d0100b98bb0061a020173176042340402e62ea024680805cc5d2048d0100b98b else
      (if i < 18 then
       0xe00822831839b1c018068b18312a60090d1630625540411a2c60c4ac8031884493126623131081073601c62621020e6c08ac4c42041cd8 else
       0xd000c7058c189521404e0b18312b80180c0c64c49e8030183849893d00423070931271410870b18312b40500a0c64c49f00601418c9893)) else
     (if i < 20 then
      0x8c0850c60931279004948e18312b2001a91c3062546042433860c4a8c0068670c189560410c06307362c0811c16306255800a382c60c4a else
      (if i < 21 then
       0xc2104a4d0c18951821310c12624e3022621824c49e4044c43041cd88c0858470c18959004b08e18312a3001e11c3062546044863049893 else
       0x860850c85831275005304c18624e3081181c3862558104c02861cd8b02086030c39b118408c071c312a3080980e38625700444488c1cd8)))))
def threeBits (t : Nat) := (threeBitsWords (t/8) >>> (55*(t%8))) % 2^55
private def threeMetaWords (i : Nat) : Nat :=
  (if i < 42 then
   (if i < 21 then
    (if i < 10 then
     (if i < 5 then
      (if i < 2 then
       (if i < 1 then
        0x38407b003f001fc00fe0074003e001f000f8007c003 else
        0x3d807c203e101f000f8407c003a101f080f8407c003) else
       (if i < 3 then
        0x2d0077003bc01ff20f8007c003b841fc20fe107ec83 else
        (if i < 4 then
         0x2a00758038c01d400ec0075803b801d600ef0077803 else
         0x230075803a801d600eb0071803ac01d600eb0074803))) else
      (if i < 7 then
       (if i < 6 then
        0x2300748038401d200e20075003a001d600e90075003 else
        0x380078203e001d800e80076003b001d800ec0071803) else
       (if i < 8 then
        0x2f0075803bc01ce00ed0077003bc01f080f0007c003 else
        (if i < 9 then
         0x2500748039801d400ec0077003bc01d600ee0077803 else
         0x270076803b801f400fe007f0039c01d600e30076803)))) else
     (if i < 15 then
      (if i < 12 then
       (if i < 11 then
        0x2700728039801d400ec00770039c01d600ef0077803 else
        0x2520709039881c840e520731039c01cc00e70073903) else
       (if i < 13 then
        0x2c0076803b401ca00e90072803b001da00e72072903 else
        (if i < 14 then
         0x2500748038401ca00e40074003b001da00ec0076803 else
         0x2c007c003f001f800ec807c403d201f900fc8076003))) else
      (if i < 18 then
       (if i < 16 then
        0x324078203c901c900e88078403d201f100ec807e403 else
        (if i < 17 then
         0x224078203c901c400f20078003c801c480f24079203 else
         0x2420720039401ca40e500712038901e480f04078203)) else
       (if i < 19 then
        0x244076203b101d800ec40729039081c040e42072903 else
        (if i < 20 then
         0x320071203c901e480f240792039101e880f4407a203 else
         0x2000710038c01c600e200718038c01c600f04078003))))) else
    (if i < 31 then
     (if i < 26 then
      (if i < 23 then
       (if i < 22 then
        0x2b0071803ac01d600ea0075003e801c600e20071003 else
        0x280076003b001d200e20075003a001d600e90075003) else
       (if i < 24 then
        0x2020709038401c000e100709038481c240e10076003 else
        (if i < 25 then
         0x2c00762038481c240e120701038081c040e12070903 else
         0x2440702039101c880e84076203b101d880e80076003))) else
      (if i < 28 then
       (if i < 27 then
        0x290074003a401d200e10074803a401c200e80074803 else
        0x2c00760038401c200e10070003a001d000e90074003) else
       (if i < 29 then
        0x388074003a201f100f0807c403b001d000ec0076003 else
        (if i < 30 then
         0x2c00718039801c800e600738038c01c600e70073803 else
         0x2520728039001ca00e520729038481ca00e40076003)))) else
     (if i < 36 then
      (if i < 33 then
       (if i < 32 then
        0x2500708039401ca00e400728039101e880e44072003 else
        0x2500708039001c000e500720039401c200e50072803) else
       (if i < 34 then
        0x30807a403d201d800e40076003b001d800e10070803 else
        (if i < 35 then
         0x2300708038801c600e08078403d201c800f00072403 else
         0x2100708038801c000e300718038801c600e30071803))) else
      (if i < 39 then
       (if i < 37 then
        0x2c0074003b001c800ec00760039001d800e30070803 else
        (if i < 38 then
         0x3c007e003f001d800e000760039001c800e80076003 else
         0x2a8075803a801c700eb8071c03ae01d500eb007e003)) else
       (if i < 40 then
        0x214074a03a101d280f9407ca03c401d280f9007c803 else
        (if i < 41 then
         0x3a0074803e001f200fa0079803ec01f600f9007d803 else
         0x2300710038e01c700e380718030001e400fa007d003)))))) else
   (if i < 63 then
    (if i < 52 then
     (if i < 47 then
      (if i < 44 then
       (if i < 43 then
        0x3c007e003e001f800f70070a038101c280f14078803 else
        0x3b007d003ec01f600fb007d0039001e000fc007e003) else
       (if i < 45 then
        0x2200730039801cc00e20073003cc01e200f9007c003 else
        (if i < 46 then
         0x38007e0039001d800e600710039001c000e20073003 else
         0x2a0077003b801d400ee0073003e801c800f0007e003))) else
      (if i < 49 then
       (if i < 48 then
        0x38007d003c801f400fa0076003f001e800e20072003 else
        0x2020721039881c400e600730038881c400f20078003) else
       (if i < 50 then
        0x340074203d101f880fc007a0039881c440e22072103 else
        (if i < 51 then
         0x3a007d003d001cc00e2007a003d801cc00f2007b003 else
         0x2400721039081c040e40071003a001e000f8007c003)))) else
     (if i < 57 then
      (if i < 54 then
       (if i < 53 then
        0x2c40721038081c040e020721039081c800e00072003 else
        0x200078003c001e800f0407a203d101d800f40076003) else
       (if i < 55 then
        0x2a8071003aa01d500ea807d003f441c700e38071c03 else
        (if i < 56 then
         0x280078003e401f200f20079003ec01f600e8007c003 else
         0x2320711038c01c600e20071803e001f100e1007c803))) else
      (if i < 60 then
       (if i < 58 then
        0x2c40762039001d000e44076003a101d800e12070103 else
        (if i < 59 then
         0x2200710038801d800e80076003b001c080ec4076203 else
         0x3a0079003a801f400f800701038881c440e20071003)) else
       (if i < 61 then
        0x2700718038c01ce00e700722039001e000e80078003 else
        (if i < 62 then
         0x2000720038481c040e320709038c01c400e30072003 else
         0x2300708038801c600e040722038101c080e44072003))))) else
    (if i < 74 then
     (if i < 68 then
      (if i < 65 then
       (if i < 64 then
        0x2a40752038801c000e300718038801c600e30071803 else
        0x39807cc03ae01c780ebc074e03a101d480ea0074003) else
       (if i < 66 then
        0x3b8074403e201f000f88074c03e601d200f9007cc03 else
        (if i < 67 then
         0x25807a403d601c380e24071c038f01c680f38075c03 else
         0x20a0701038201c100e000705038281c100f30071c03))) else
      (if i < 71 then
       (if i < 69 then
        0x294074a03a201f000f88070803e401d000f9007c803 else
        (if i < 70 then
         0x23c071e038f01f300f9007cc03a101c200e90070a03 else
         0x31c0792038f01e680e1e070f038601d300f98070e03)) else
       (if i < 72 then
        0x30007c003e001c580e080710038b01c580e18078e03 else
        (if i < 73 then
         0x2800707038201c1c0fb807dc03e801c300f98070003 else
         0x300070803cc01e080e10078003ce01c080f0407c203)))) else
     (if i < 79 then
      (if i < 76 then
       (if i < 75 then
        0x210070803bc41de20e040707038481c3c0f3c079e03 else
        0x3000700038001c000e00077083c001d800fc0078003) else
       (if i < 77 then
        0x2200718038401c400e310738838001e040e00070103 else
        (if i < 78 then
         0x218070203b101c800e84071083a841d000e00071803 else
         0x2040702038481c200e100700039001c300e18072c03))) else
      (if i < 82 then
       (if i < 80 then
        0x210070f03c781e3c0e1c078f038681c300e10070d03 else
        (if i < 81 then
         0x2100700038001c000e10070803f981ecc0fe6070d03 else
         0x20007e003f001f460fa307d1838401c200e10070803)) else
       (if i < 83 then
        0x2000780030001c040e000701038001f500e00074003 else
        (if i < 84 then
         0x600038801c400e200702038101d880ec0076003 else
         0x60003)))))))
def threeMeta (t : Nat) := (threeMetaWords (t/10) >>> (17*(t%10))) % 2^17
private def threeRows (k : Nat) : Nat :=
  (if k < 421 then
   (if k < 210 then
    (if k < 105 then
     (if k < 52 then
      (if k < 26 then
       0x0 else
       (if k < 39 then
        (if k < 32 then
         0x0 else
         (if k < 35 then
          0x0 else
          (if k < 37 then
           (if k < 36 then
            0x2a61d950c84000b001 else
            0x2a61d950c84001a801) else
           (if k < 38 then
            0x26a1d950c840008c01 else
            0x0)))) else
        (if k < 45 then
         (if k < 42 then
          (if k < 40 then
           0x2a61d950c84002a801 else
           (if k < 41 then
            0x2a61d950c84003a401 else
            0x0)) else
          (if k < 43 then
           0x0 else
           (if k < 44 then
            0x0 else
            0x2a61d950c840048c01))) else
         (if k < 48 then
          (if k < 46 then
           0x0 else
           (if k < 47 then
            0x0 else
            0x2a61d950c84005a801)) else
          (if k < 50 then
           (if k < 49 then
            0x0 else
            0x2a61d950c840068c01) else
           (if k < 51 then
            0x2a61d950c84007a801 else
            0x2a61d950c84008a401)))))) else
      (if k < 78 then
       (if k < 65 then
        (if k < 58 then
         (if k < 55 then
          (if k < 53 then
           0x0 else
           (if k < 54 then
            0x2a61d950c8400ae02a61d950c84009b026a1d950c84006a126a1d950c84004a084 else
            0x2a61d950c8400ba801)) else
          (if k < 56 then
           0x2a61d950c8400dc82a61d950c8400c9826a1d950c840088a26a1d950c840038844 else
           (if k < 57 then
            0x26a1d950c8400ca401 else
            0x26a1d950c8400b9426a1d950c840078626a1d950c840058526a1d950c840028444))) else
         (if k < 61 then
          (if k < 59 then
           0x26a1d950c8400da401 else
           (if k < 60 then
            0x26a1d950c840098c01 else
            0x26a1d950c8400a8c01)) else
          0x0)) else
        (if k < 71 then
         (if k < 68 then
          (if k < 66 then
           0x0 else
           (if k < 67 then
            0x0 else
            0x2a61d950c8400ee001)) else
          (if k < 69 then
           0x0 else
           (if k < 70 then
            0x2a61d950c8400fe001 else
            0x2a61d950c84010e001))) else
         (if k < 74 then
          (if k < 72 then
           0x2689d590e04010d02689d58d20400fc42689d590e0400fc22689d590e0040ec0a689d590e0400ec045 else
           0x0) else
          0x0))) else
       (if k < 91 then
        (if k < 84 then
         0x0 else
         (if k < 87 then
          (if k < 85 then
           0x0 else
           (if k < 86 then
            0x2a61d950c84011b001 else
            0x2a61d950c84012a801)) else
          (if k < 89 then
           (if k < 88 then
            0x2a61d950c840139801 else
            0x26a1d950c84013a401) else
           (if k < 90 then
            0x26a1d950c840129401 else
            0x0)))) else
        (if k < 98 then
         (if k < 94 then
          (if k < 92 then
           0x26a1d950c840118c01 else
           0x0) else
          0x0) else
         0x0)))) else
     (if k < 157 then
      (if k < 131 then
       (if k < 118 then
        (if k < 111 then
         (if k < 108 then
          (if k < 106 then
           0x2a61d950c84014b001 else
           (if k < 107 then
            0x2a61d950c84015a801 else
            0x2a61d950c840169801)) else
          (if k < 109 then
           0x26a1d950c840159401 else
           0x0)) else
         (if k < 114 then
          (if k < 112 then
           0x0 else
           (if k < 113 then
            0x2a61d950c840179801 else
            0x0)) else
          (if k < 116 then
           0x0 else
           (if k < 117 then
            0x2291965c408c0f9081 else
            0x0)))) else
        (if k < 124 then
         (if k < 121 then
          (if k < 119 then
           0x26a1d950c840178481 else
           0x0) else
          (if k < 122 then
           0x0 else
           (if k < 123 then
            0x0 else
            0x2a61d950c84018b001))) else
         (if k < 127 then
          (if k < 125 then
           0x2a61d950c840199401 else
           (if k < 126 then
            0x2a61d950c8401aa401 else
            0x1e568e099004199401)) else
          (if k < 129 then
           0x0 else
           (if k < 130 then
            0x2a61d950c8401bb001 else
            0x0))))) else
       (if k < 144 then
        (if k < 137 then
         (if k < 134 then
          (if k < 132 then
           0x2a61d950c8401cb001 else
           (if k < 133 then
            0x0 else
            0x2a61d950c8401db001)) else
          (if k < 135 then
           0x29d64e0990041ee02a61d950c8401ea825d68e09900419a0a6a1d950c84019a044 else
           (if k < 136 then
            0x2a61d950c8401fd01e6288d158401398165d08ea0580099126a1d950c8401a9084 else
            0x26a1d950c8401e9401))) else
         (if k < 140 then
          (if k < 138 then
           0x26a1d950c8401d8c26a1d950c8401c8626a1d950c8401b8526a1d950c840188444 else
           (if k < 139 then
            0x26a1d950c8401fa401 else
            0x1e964e0990041e9401)) else
          0x0)) else
        (if k < 150 then
         (if k < 147 then
          0x0 else
          (if k < 148 then
           0x0 else
           (if k < 149 then
            0x2a61d950c84020e001 else
            0x2a61d950c84021b001))) else
         (if k < 153 then
          0x0 else
          (if k < 155 then
           (if k < 154 then
            0x0 else
            0x26a1d950c84021c201) else
           (if k < 156 then
            0x0 else
            0x26a1d950c840209201)))))) else
      (if k < 183 then
       (if k < 170 then
        (if k < 163 then
         (if k < 160 then
          (if k < 158 then
           0x0 else
           (if k < 159 then
            0x2a61d950c84022c101 else
            0x0)) else
          (if k < 161 then
           0x0 else
           (if k < 162 then
            0x0 else
            0x2a61d950c840238901))) else
         (if k < 166 then
          (if k < 164 then
           0x0 else
           (if k < 165 then
            0x2a61d950c84026e02a61d950c84025d02a61d94d084024c42a61d950c84024c226a1d950c84023c085 else
            0x0)) else
          (if k < 168 then
           (if k < 167 then
            0x2a61d950c84029a82a61d950c84028982a61d94d0840278c2a61d950c840278a26a1d950c840228845 else
            0x0) else
           (if k < 169 then
            0x26a1d950c84027c101 else
            0x26a1d950c840248901)))) else
        (if k < 176 then
         (if k < 173 then
          (if k < 171 then
           0x26a1d950c84028c101 else
           (if k < 172 then
            0x26a1d950c84029c101 else
            0x0)) else
          (if k < 174 then
           0x26a1d950c840258901 else
           (if k < 175 then
            0x26a1d950c840268901 else
            0x2a61d950c8402a9401))) else
         (if k < 179 then
          (if k < 177 then
           0x0 else
           (if k < 178 then
            0x2a61d950c8402b9401 else
            0x2a61d950c8402ed02a61d950c8402db02a61d950c8402c981298a0e541c41a9044)) else
          (if k < 181 then
           (if k < 180 then
            0x268d51da00482e9081 else
            0x0) else
           (if k < 182 then
            0x268d51da00482d9081 else
            0x268d51da00482bc0a6a1d950c8402b82a68d51da00482a81a6a1d950c8402a80c4))))) else
       (if k < 196 then
        (if k < 189 then
         (if k < 186 then
          (if k < 184 then
           0x268d51da00482c9081 else
           0x0) else
          0x0) else
         0x0) else
        (if k < 203 then
         (if k < 199 then
          (if k < 197 then
           0x0 else
           (if k < 198 then
            0x0 else
            0x2a61d950c8402f8901)) else
          (if k < 201 then
           (if k < 200 then
            0x0 else
            0x2254129848dc27e02a61d950c84030d01e89a14c245012c426a1d950c8402fc09e8d15a064081bc045) else
           (if k < 202 then
            0x2694121848dc30c101 else
            0x2a61d950c840318c01))) else
         (if k < 206 then
          (if k < 204 then
           0x2a61d950c840328c01 else
           (if k < 205 then
            0x2a61d950c840338c01 else
            0x2a61d950c84037c82a61d950c84036a82a61d950c84035982a61d9508c40348a2a61d950c840348905)) else
          (if k < 208 then
           (if k < 207 then
            0x2a61d950c840388c01 else
            0x2a61d950c840398c01) else
           (if k < 209 then
            0x26859d14ca0034c820a99d14c2440ba820a9d914c2440c9820a99d14c244018a04 else
            0x26859d14ca0038e02a61d950c8403ab026859d148e0033c226859d14ca0033c126a1d950c840398326a1d950c8403890a6a1d9508c403382a6a1d950c8403381a6859d14ca0031c066859d14ca0032a066a1d950c840329066a1d950c8403180cc)))))))) else
    (if k < 315 then
     (if k < 262 then
      (if k < 236 then
       (if k < 223 then
        (if k < 216 then
         (if k < 213 then
          (if k < 211 then
           0x26859d14ca0036c82a61d950c8403ba80a25d9500e840b8a0a25d950c2840b8904 else
           (if k < 212 then
            0x26859d14ca0035c82a61d950c8403c980a259d500e840c8a0a259d50c2840c8904 else
            0x26a1d950c8403a8c01)) else
          (if k < 214 then
           0x0 else
           (if k < 215 then
            0x0 else
            0x2a61d950c8403da801))) else
         (if k < 219 then
          (if k < 217 then
           0x0 else
           (if k < 218 then
            0x0 else
            0x2a61d950c8403e8c01)) else
          (if k < 221 then
           (if k < 220 then
            0x0 else
            0x2a61d950c8403fa801) else
           (if k < 222 then
            0x2a61d950c84040a401 else
            0x0)))) else
        (if k < 229 then
         (if k < 226 then
          (if k < 224 then
           0x268d195e04803fe02a61d950c84041b026a1d950c8403ea0a68d195e04803da044 else
           (if k < 225 then
            0x268d195e048041a801 else
            0x268d195e048040c82a61d950c840429826a1d950c840408a1e6288d158400c8844)) else
          (if k < 227 then
           0x26a1d950c84042a401 else
           0x0)) else
         (if k < 232 then
          (if k < 230 then
           0x0 else
           (if k < 231 then
            0x0 else
            0x29059d64ca0044a42a61d950c84044942a61d950c840438c2169da508c402a862169da50c8402a8505)) else
          (if k < 234 then
           (if k < 233 then
            0x2a61d950c840458481 else
            0x2a61d950c840468481) else
           (if k < 235 then
            0x2a61d950c840478481 else
            0x1ce4928601942ca42a61d950c8404a942a61d950c840498c2a61d950c840488604))))) else
       (if k < 249 then
        (if k < 242 then
         (if k < 239 then
          (if k < 237 then
           0x16841e24c91838e02a61d950c8404fb02a61d950c8404ea82a61d950c8404d982a61d9508c404cc22a61d9508c404b8a2a61d950c8404cc12a61d950c8404b891a29e550c840398326a1d950c84047c066a1d950c84046a066a1d950c84045904c else
           (if k < 238 then
            0x2a61d950c84053a42a61d950c84052942a61d950c840518c2a61d9508c4050862a61d950c840508505 else
            0x21a9e550c840398481)) else
          (if k < 240 then
           0x26a1d950c84050c09491c660c2980b90a6a1d9508c4048829629da50c8402a80c4 else
           (if k < 241 then
            0x26a1d950c8404b8481 else
            0x26a1d950c8404c8481))) else
         (if k < 245 then
          (if k < 243 then
           0x26a1d950c84051c092558068ca1c3690a6a1d9508c404982a6a1d950c8404981a6a1d950c8404380c5 else
           (if k < 244 then
            0x26a1d950c84052c0a6a1d9508c404a82a6a1d950c8404a81a6a1d950c8404480c4 else
            0x26a1d950c84053c09691c224c8583b908de4928421942c828de4928601942c8192859d64ca004480c5)) else
          (if k < 247 then
           (if k < 246 then
            0x26a1d950c8404d8481 else
            0x26a1d950c8404e8481) else
           (if k < 248 then
            0x26a1d950c8404f8481 else
            0x0)))) else
        (if k < 255 then
         (if k < 252 then
          (if k < 250 then
           0x2a61d950c84054b001 else
           (if k < 251 then
            0x2a61d950c84055b001 else
            0x2a61d950c84057e00d91e0284a5431a82a61d950c84056a4165e08d0285824a0965e08d0298424a045)) else
          0x0) else
         (if k < 258 then
          (if k < 256 then
           0x0 else
           (if k < 257 then
            0x26a1d950c840569101 else
            0x18d1e0284a54319101)) else
          (if k < 260 then
           (if k < 259 then
            0x22428859d50c29c126a1d950c840558526a1d950c84054831a91e4608c141b819a91e4608d401b8145 else
            0x26a1d950c840579101) else
           (if k < 261 then
            0x5e25914a80c48a401 else
            0x2a61d950c84059e02a61d950c84058b01ce2909a54043da818ea165c900402a084)))))) else
      (if k < 288 then
       (if k < 275 then
        (if k < 268 then
         (if k < 265 then
          (if k < 263 then
           0x291e0ca594045a941c5a608d28144b8c2a61d950c8405a861ce5928609404b8504 else
           (if k < 264 then
            0x2a61d950c8405ba401 else
            0x2a61d950c8405ca401)) else
          (if k < 266 then
           0x291e08e558405d941491e8624c18198c161d0e48681819862a61d950c8405d850daa165c9004028445 else
           (if k < 267 then
            0x1cd86249681045a401 else
            0x1ce4928419604da401))) else
         (if k < 271 then
          (if k < 269 then
           0x29da600d08545ee02a61d950c8405eb00d91e42049684ba826a1d950c8405da08de5928609404ba045 else
           (if k < 270 then
            0x2a61d950c8405fa401 else
            0x2a61d950c84061e00d91c660289405b02a61d950c84060a8215d0e48681819a0a6a1d950c8405aa045)) else
          (if k < 273 then
           (if k < 272 then
            0x2a61d950c84062a401 else
            0x2a61d950c84064e02a61d950c84063b00951e8624c1819a085da608d28144ba044) else
           (if k < 274 then
            0x1cc8429966104ce02a61d950c84065a8129e08e558405da0929e0ca594045aa044 else
            0x1e6288d15840169826a1d950c84062c21691e0648c183d8a26a1d950c8405fc1165d08ea058041910de4928419604d830dd86249681045c0a6a1d950c8405c90a6a1d950c8405b81968a421d90c415c05a6288d15c4001885c625914a80c48824c)))) else
        (if k < 281 then
         (if k < 278 then
          (if k < 276 then
           0x26a1d950c840659426a1d950c840608618d1e42049684b850de2909a54043d8444 else
           (if k < 277 then
            0x26a1d950c840638c18d1c6602894058626a1d950c8405e8526a1d950c840588444 else
            0xdc8429966104c9426a1d950c840648c26a1d950c84061861e9a600d08545e8526a1d950c840598445)) else
          0x0) else
         (if k < 284 then
          0x0 else
          (if k < 286 then
           (if k < 285 then
            0x0 else
            0x1cc596a0a50047c201) else
           0x0)))) else
       (if k < 301 then
        (if k < 294 then
         (if k < 291 then
          (if k < 289 then
           0x224941c690d828b01e98a0d6441055a816a49901c60c12a116a49901e04c12a08dc596a0a50047a045 else
           0x0) else
          (if k < 292 then
           0x0 else
           (if k < 293 then
            0x2a61d950c840668c01 else
            0x2a61d950c840678c01))) else
         (if k < 297 then
          (if k < 295 then
           0x0 else
           (if k < 296 then
            0x1e920ca59404589801 else
            0x2689d914e04067d02a61d950c84068b026a1d950c840679126a1d950c840669084)) else
          (if k < 299 then
           (if k < 298 then
            0x1e920ca59404599801 else
            0x26a1d950c840688c01) else
           0x0))) else
        (if k < 308 then
         (if k < 304 then
          (if k < 302 then
           0x0 else
           (if k < 303 then
            0x5699d24ca00449401 else
            0x2a61d950c840698481)) else
          (if k < 306 then
           0x0 else
           (if k < 307 then
            0x6619d14ca804a9401 else
            0x6541e28c9184dd026941a04c91c69b006619d50ca804d9826a1d950c840699044))) else
         (if k < 311 then
          (if k < 309 then
           0x6619d14ca80529401 else
           0x0) else
          (if k < 313 then
           0x0 else
           (if k < 314 then
            0x0 else
            0x1d268e099404289401))))))) else
     (if k < 368 then
      (if k < 341 then
       (if k < 328 then
        (if k < 321 then
         (if k < 318 then
          (if k < 316 then
           0x2a61d950c8406bd02a61d950c8406ab02129d5a48c0458980de91966048006912129d5a48c04189085 else
           (if k < 317 then
            0x96a025d90c4619401 else
            0x2169da50c8405b9401)) else
          (if k < 319 then
           0x2a61d950c8406da41e5a280d0854048c2a61d950c8406c861e5a280d08543e851229d5a48c04188445 else
           (if k < 320 then
            0x21689a501c4c5d9401 else
            0x18dc62496810469401))) else
         (if k < 324 then
          (if k < 322 then
           0x969025c60d8629401 else
           (if k < 323 then
            0x2918e025c4946ea41e5a280d0854068c2a61d950c8406e861ce919660480068444 else
            0x2a61d950c8406f9401)) else
          (if k < 326 then
           (if k < 325 then
            0x2589e940e0506ed02a61d950c84071b02a61d950c840709826a1d950c8406e9126a1d950c8406c9085 else
            0x2a61d950c840729401) else
           (if k < 327 then
            0x2a61d950c84073a826a1d950c84072c20dd628499024588a26a1d950c8406fc114a9025c60d862830d9c6249681046c096289a501c4c5da09629da50c8405b819e8a2415184c3fc054aa025d90c461a05a2688d15c40078851e68e09940428824c else
            0x1cc0649916280dd01200a859d4e440981298e025c4946e9126a1d950c8406d9084)))) else
        (if k < 334 then
         (if k < 331 then
          (if k < 329 then
           0x2100a859d4e440a426a1d950c84070861258e821c4943d851229d5a48c04588444 else
           (if k < 330 then
            0x26a1d950c840739401 else
            0x1e9a240d08540a8c26a1d950c84071861258e821c4943f8526a1d950c8406a8444)) else
          (if k < 332 then
           0xdc0649916280da41e9a240d0854098c1a49e940e0506e861e9a240d0854418526a1d950c8406b8445 else
           0x0)) else
         (if k < 337 then
          0x0 else
          (if k < 339 then
           0x0 else
           (if k < 340 then
            0x2a61d950c84074c201 else
            0x2a61d950c840759201))))) else
       (if k < 354 then
        (if k < 347 then
         (if k < 344 then
          (if k < 342 then
           0x12a165804c9c46c426a1d950c48075c126a1d950c84075c0968625d90c8032c044 else
           (if k < 343 then
            0x2a61d950c84076b01a9ca0d64410559826a1d950c480749126a1d950c840749084 else
            0x0)) else
          (if k < 345 then
           0x26a1d950c84076c201 else
           (if k < 346 then
            0x1254681e0c983a8a128565c20c98458616a5d90c8600138316a5d90ca040138284 else
            0x21865d14a80c488c01))) else
         (if k < 350 then
          (if k < 348 then
           0x219e890d644077c82a61d950c84077a8219e890d64403d982129d5a48c043d8a04 else
           (if k < 349 then
            0x21a468d15c0834a421a688d15c40059421a468d15c084b861d26958a0c04248504 else
            0x1ce590aa0144658c01)) else
          (if k < 352 then
           (if k < 351 then
            0x14a9e460d018208c01 else
            0x2a61d950c840788c01) else
           (if k < 353 then
            0x18dc62496810698c01 else
            0x2a61d950c8407ac80d9029e1486433a82a61d950c84079981a29e410c854408a11e6958a0c04248845)))) else
        (if k < 361 then
         (if k < 357 then
          (if k < 355 then
           0x2a61d950c8407b8c01 else
           (if k < 356 then
            0x2a61d950c8407c8c01 else
            0x2a61d950c8407db026a1d950c8407cc226a1d950c8407bc1128d865c20945f911289425c60d862830d9c6249681069c096a09a501c4c3ea0a6a1d950c84078908969e460d0182081968a025d90c43fc04de590aa014465a05a065d14a80c48824c)) else
          (if k < 359 then
           (if k < 358 then
            0x18c82a1d506434c8125486281d8c79981209425c68d8708a1a2468d15c08348844 else
            0x251486281d8c79a418d245e028943d8626a1d950c84079851a1e890d64403d8444) else
           (if k < 360 then
            0x125486a01d8c5e9400a151d868e4608618d029e14864338526a1d950c840778444 else
            0xd882a1d506434a4125486a01d8c63941258c2a05d48658626a1d950c8407a851a1e890d6440778445))) else
         (if k < 364 then
          (if k < 362 then
           0x26a1d950c8407d8c01 else
           (if k < 363 then
            0x9aa245d50c00eb001 else
            0x2106959e4c8045982106959e4c8069941909c228e5442f921a5e8e0901441a911a5e8e0914041a9085)) else
          (if k < 366 then
           (if k < 365 then
            0x10560289a5cc54b001 else
            0x2a61d950c8407eb001) else
           (if k < 367 then
            0x9669c11a04c1398008dda4691606494019cc9286614649209ea561900c4139104 else
            0x2a61d950c8407fb001)))))) else
      (if k < 394 then
       (if k < 381 then
        (if k < 374 then
         (if k < 371 then
          (if k < 369 then
           0x2a61d950c84081a82a61d950c84080a4181cc928625464a1181cc928661464a09189c228e5442fa045 else
           (if k < 370 then
            0x2a61d950c84082b001 else
            0x2a61d950c84083b001)) else
          (if k < 372 then
           0x55261c28c984fa8080dda46952064a1080dda46916064a09206959e4c8069a044 else
           (if k < 373 then
            0x55261c28c983a9826a1d950c8408092095261c680d80991095261c68c18099084 else
            0x145261c28c984f9426a1d950c84081921a9e4e0901441f911a9e4e0914041f9084))) else
         (if k < 377 then
          (if k < 375 then
           0x2a61d950c84084b001 else
           (if k < 376 then
            0x26a1d950c84084c826a1d950c840838c26a1d950c84082c21a5e890e0414578626a1d950c4807fc126a1d950c4807e8326a1d950c8407fc0a6a1d950c8407e829c6a56190c80178185160289a5cc54c058aa245d50c00e885a5e8d52084020844c else
            0x0)) else
          0x0)) else
        (if k < 387 then
         0x0 else
         (if k < 390 then
          (if k < 388 then
           0x1ea0d09a540418a801 else
           0x0) else
          (if k < 392 then
           0x0 else
           (if k < 393 then
            0x0 else
            0x2a61d950c84085c401))))) else
       (if k < 407 then
        (if k < 400 then
         (if k < 397 then
          0x0 else
          (if k < 398 then
           0x26a1d950c84085a101 else
           (if k < 399 then
            0x0 else
            0x22a5d914c8400e8501))) else
         0x0) else
        (if k < 414 then
         (if k < 410 then
          (if k < 408 then
           0x1e4c86915a001fe001 else
           (if k < 409 then
            0xa69d941204c30a401 else
            0x0)) else
          (if k < 412 then
           0x0 else
           (if k < 413 then
            0x0 else
            0x28410c9d966086c828410c9d9660893828415189ce6086c428055189ce60888c28415189ce60884c2a61890d5c40891c2841159c8e6086c22805159c8e60888a2841159c8e60884a2a609914dc40892a2804d5d8926088862840d5d8926088462841159c8e608a0e2a61d950c8408a3128415189ce6089152841159c8e6089232a61d950c84089072841159c8e2487c0aa61890d5c048830aa619d4d08048821aa61d950c8048811a841159c8e6087c06a61890d5c4088306a619d4d084088216a61d950c84088116a25d950c8408780ea61d950c8408740ea609cd518408620ea61c8d158408610ea61d950c8408601de))) else
         (if k < 417 then
          (if k < 415 then
           0x1ce966099004668c01 else
           0x0) else
          (if k < 419 then
           (if k < 418 then
            0x0 else
            0x2a61d950c8408bc8128c5e16588006a8128dc625588006980de915a0a404668844) else
           (if k < 420 then
            0x26a1c8d158408b8c01 else
            0x1e608e91584086c401))))))))) else
   (if k < 631 then
    (if k < 526 then
     (if k < 473 then
      (if k < 447 then
       (if k < 434 then
        (if k < 427 then
         (if k < 424 then
          (if k < 422 then
           0x0 else
           (if k < 423 then
            0xa69d518e0400f8501 else
            0x25e08e91584086a116a51c1a04c8178916a51e1804c8178322a5d950c8048581a2a5d950c840858145)) else
          (if k < 425 then
           0xa69d518e040108501 else
           0x0)) else
         (if k < 430 then
          (if k < 428 then
           0x1c4ca628191443e001 else
           0x0) else
          (if k < 432 then
           0x0 else
           (if k < 433 then
            0x69525d820c869c80695259c20c846c40dda4914286019c08dda49142a0419c044 else
            0x218c90681e543198210418a8d65c549105cca6281950439085cca6281914439044)))) else
        (if k < 440 then
         0x0 else
         (if k < 443 then
          (if k < 441 then
           0x1c4ca965821052e001 else
           (if k < 442 then
            0x0 else
            0x6550e9c20984cc401)) else
          (if k < 445 then
           (if k < 444 then
            0x0 else
            0x1cea04925580449801) else
           (if k < 446 then
            0x2a5e19508c408cc82a61d950c8408ca81a60a8c115c4668c160e909865c0188a1628d09a45c0188905 else
            0x1828a0e515c45b9801))))) else
       (if k < 460 then
        (if k < 453 then
         (if k < 450 then
          (if k < 448 then
           0x216411da848c6e9801 else
           (if k < 449 then
            0x2a61d950c8408d9801 else
            0xdc2859164a050c80de8059254a050a81aa0a4c115c4688c160e909865c06a8a1628d09a45c06a8905)) else
          (if k < 451 then
           0x1d294ca18640259801 else
           (if k < 452 then
            0x14865e00e91858c814a45e028d1858a8160e909865c0588a1628d09a45c0588904 else
            0x2a61d950c8408ee01e98a500d60440a21e98a500d60408861e89a5014e0440c11e89a5014e04088511e94ca18640258326a1d950c8408d84960251d8688c6e82962411da848c6e81818aa0e551c45bc041a8a0e515c45ba04dea049255804480cc))) else
         (if k < 456 then
          (if k < 454 then
           0x1cc8699650205fd009645e028d1858941ce8059254a05090a6a1d950c8408c9044 else
           (if k < 455 then
            0xdc4a99524205fc81a60a8c115c4678c1a8a24d411c46b8a18e85e164108068904 else
            0x26a1d950c8408e9801)) else
          (if k < 458 then
           0x0 else
           (if k < 459 then
            0x0 else
            0x2a61d950c8408fe001)))) else
        (if k < 466 then
         (if k < 463 then
          (if k < 461 then
           0x0 else
           (if k < 462 then
            0x12606819d4c84fc812a165d804c832c20dda890164601ec08dda890166041ec044 else
            0x1a4aa0d51c4056981ea58d142084849126a1d950c8048f90a6a1d950c8408f9044)) else
          (if k < 464 then
           0x0 else
           (if k < 465 then
            0x211e95a48c045a9801 else
            0x0))) else
         (if k < 469 then
          (if k < 467 then
           0x20e859165c088ca801 else
           0x0) else
          (if k < 471 then
           (if k < 470 then
            0x18d660a841d08ca801 else
            0x1c8c295a461062d01e9a490c205462940d9660a841d08c910e2859165c088c9084) else
           (if k < 472 then
            0x1a4d2821c49415c81aa1e40d0854148c124e96185c08688a1c5164e281884a8844 else
            0x0)))))) else
      (if k < 499 then
       (if k < 486 then
        (if k < 479 then
         (if k < 476 then
          0x0 else
          (if k < 477 then
           0x0 else
           (if k < 478 then
            0x18e1e81248543ec801 else
            0x0))) else
         (if k < 482 then
          (if k < 480 then
           0x2a61d950c84090e001 else
           (if k < 481 then
            0x2a61d950c84091d012a14e58049c33c20d9e282508543ec092604e99d4804bc044 else
            0x269e194d084091c801)) else
          (if k < 484 then
           (if k < 483 then
            0x26a1d950c840909816528c85e0180a8c16690c9c60180a8a12468e1d94802c8844 else
            0x0) else
           (if k < 485 then
            0x216411da848c6c9801 else
            0x21d6518c86807e9801)))) else
        (if k < 492 then
         (if k < 489 then
          (if k < 487 then
           0x1e1254d8868074c80de8059254a051a81aa0a4c115c41d8c2a61d950c840928a1aa0a4d501c4188905 else
           (if k < 488 then
            0x0 else
            0x26a1d950c840929081)) else
          (if k < 490 then
           0x229165c5808c8fc09e16518c86807e849e952588c6007e82962411da848c6c818dea049255804380c5 else
           (if k < 491 then
            0x1ce8059254a0519081 else
            0x0))) else
         0x0)) else
       (if k < 512 then
        (if k < 505 then
         (if k < 502 then
          (if k < 500 then
           0x2a61d950c84093d001 else
           (if k < 501 then
            0x0 else
            0x65da94ca01050c801)) else
          (if k < 503 then
           0x1ea608d15840639801 else
           (if k < 504 then
            0x0 else
            0x2a61d950c84094d001))) else
         (if k < 508 then
          (if k < 506 then
           0x145c260c91a84aa826a1d950c840948c12a4d6185c08668a26a1d950c840938844 else
           (if k < 507 then
            0x1ea608d15840649801 else
            0x0)) else
          (if k < 510 then
           0x0 else
           (if k < 511 then
            0x2a61d950c84095e001 else
            0x21d650c8681875e001)))) else
        (if k < 519 then
         (if k < 515 then
          (if k < 513 then
           0x120985d428e47ed01e8d8a5420507fc11229d964c8406cc08a5e9950e04024c044 else
           (if k < 514 then
            0x1a50c2a05d481eb00e99ca41205475a41a90d6605c0819a08de990a6014464a044 else
            0x1e1650c86818759826a1d950c840958c16a50c9c6018048a12684e19d4802d8844)) else
          (if k < 517 then
           (if k < 516 then
            0x1cca281651845bd00559e248d2808cb01ce2849165802a98148d2985e600029404 else
            0x2118a8c255c478c0a118a8c255c46684895aa0e411c41a8298e89d164204048184) else
           (if k < 518 then
            0x1ce989254204789081 else
            0x2a61d950c840969081))) else
         (if k < 522 then
          (if k < 520 then
           0x2a61d950c84097d0216811da448c1cb0216811da448c7198124d61c58a8005940da89d164204049045 else
           (if k < 521 then
            0xdc25950a8602ed02a61d950c84098b0120c681da5484a98124d61c58a800b94149aa0e411c41a9045 else
            0x18869d650e06fe00de8059254a052a81aa0a4c115c4118c124e15d84a800aa22298a4c115c4958a1254e88619c01f860d9d02a0865473c1168e2459c9000689124d69c1a0482e85092985e5420c818326a1d950c84096c04de98925420478a04c)) else
          (if k < 524 then
           (if k < 523 then
            0x2a61d950c84099b01208681da54c2b98124d61c58a8007941218a8c255c4789044 else
            0x10a985e5420c819081) else
           (if k < 525 then
            0x18dd02a08654739081 else
            0x2108681da54c2bc0a14e8419e5084a84a10c681da5484a82962811da448c71818de2849165802a80c5))))))) else
     (if k < 578 then
      (if k < 552 then
       (if k < 539 then
        (if k < 532 then
         (if k < 529 then
          (if k < 527 then
           0x26a1d950c84099c09214e88659c09384a6a1d950c8409882962811da448c1c819459e248d2808c80c5 else
           (if k < 528 then
            0x165029c6188c94849cc25950a8602e82a6a1d950c84097818dca281651845b80c4 else
            0x180869d650e06f9081)) else
          0x0) else
         (if k < 535 then
          (if k < 533 then
           0x2a61d950c8409ab001 else
           0x0) else
          (if k < 537 then
           (if k < 536 then
            0x0 else
            0x1cca281518645cd001) else
           (if k < 538 then
            0x2118a8c15c643ee01228d6585c0819c22119e80e48543ec11229d5a48c0419c044 else
            0x1828c925c61472e01e89a540e05061c21229d964c8403ec09ce91966048005c044)))) else
        (if k < 545 then
         (if k < 542 then
          (if k < 540 then
           0x1e98a4c1605014a81e98a4c16050008c16a4d0985c20678a22a5d950c84094861e9a240d085414851ea61950c84014830dc9a94260505ca08dca281518645c819668919e00c414a062a499141c4c948856a5d18a0c0467845ea61950c84000824c else
           0x0) else
          0x0) else
         (if k < 548 then
          0x0 else
          (if k < 550 then
           (if k < 549 then
            0x9c0e55a861059c8124e861d5880419800916985e0e4628c1ea248d158400b8844 else
            0x0) else
           0x0)))) else
       (if k < 565 then
        (if k < 558 then
         (if k < 555 then
          (if k < 553 then
           0x0 else
           (if k < 554 then
            0x0 else
            0x1a4d60a841d08ec801)) else
          0x0) else
         (if k < 561 then
          (if k < 559 then
           0x12294e58049c48c216491c2a058c7dc114a1d900e8645cc092628c99d40401c044 else
           (if k < 560 then
            0x169086241d8c78b01690a065c0d87ca8129e08e558405ba094660a9d90c048a044 else
            0x0)) else
          (if k < 563 then
           (if k < 562 then
            0x18e5c4a9160738c161e50c86818758622a5d950c8409085125e8ca19404138444 else
            0x0) else
           (if k < 564 then
            0x0 else
            0x2a61d950c8409b8c01)))) else
        (if k < 571 then
         (if k < 568 then
          (if k < 566 then
           0x11c6958a60c022c81ea114d8864021a81e9950e0864020980de551886280188a0de5518a0680188905 else
           (if k < 567 then
            0x2a61d950c8409c8c01 else
            0x6519d60ca809c8c01)) else
          (if k < 569 then
           0x0 else
           (if k < 570 then
            0x0 else
            0x24519d60ca809ca0a6a1d950c8409c909e029950e4846c829e0299524c846c81a6a1d950c8409b80c5))) else
         (if k < 574 then
          (if k < 572 then
           0x1d06958a60c0228481 else
           (if k < 573 then
            0x21158a4c29c404b001 else
            0x1ce499142a041aa101)) else
          (if k < 576 then
           (if k < 575 then
            0x9e4161868d095b001 else
            0x5e915a0248c929101) else
           (if k < 577 then
            0x1e8c991426041ce00a55e810e18427a81c6915a0248c92a089d94e60690018a044 else
            0x124aa05d94c009981e95890c260411940de8991424601f908de499142a041a9044)))))) else
      (if k < 604 then
       (if k < 591 then
        (if k < 584 then
         (if k < 581 then
          0x0 else
          (if k < 582 then
           0x0 else
           (if k < 583 then
            0x1e96240d09849585128a559c60c004831ca4161868d0958192158a4c29c4048144 else
            0x0))) else
         (if k < 587 then
          0x0 else
          (if k < 589 then
           (if k < 588 then
            0x2a61d950c8409dc818c6289651c047a81ce2849255803198190a28c255c4238c22499d40d2842f8a22499d410e842f8906 else
            0xd8291d6608437c8096411da068c12a82149029d864c249822899d410e44248c09e619500e84128a05) else
           (if k < 590 then
            0x2a61d950c8409ec816085e810e5828a81e990ca0425457980de5518862801b8a0de5518a06801b8905 else
            0x9428d1a5c6082c809d94e60429055a822899d410e44268c1609029c5a4c278a1609029d864c278905)))) else
        (if k < 597 then
         (if k < 594 then
          (if k < 592 then
           0x25c915a8420c89c81c994ea04250569822899d410e44258c22899d40d244308a22899d410e44308905 else
           0x0) else
          (if k < 595 then
           0x1e4915a8420c89a094828d1a5c608290a6a1d950c8409e8498c291d62484378298c291d660843781a6a1d950c8409d80c6 else
           (if k < 596 then
            0x21d90288654c81e001 else
            0x0))) else
         (if k < 600 then
          (if k < 598 then
           0x21459d0ca82446a801 else
           (if k < 599 then
            0x50dd96600a888c801 else
            0x0)) else
          (if k < 602 then
           (if k < 601 then
            0x14a411c5a8e095c414a411d868e095c216059d0ca82446c09e291588640c81c044 else
            0x1295c24c85a09cb0104dd96600a888a112a5d94c84209ca08a69d950e04025a044) else
           0x0)))) else
       (if k < 617 then
        (if k < 610 then
         (if k < 607 then
          0x0 else
          (if k < 608 then
           0x2a61d950c8409f8c01 else
           (if k < 609 then
            0x2a61d950c840a08c01 else
            0x0))) else
         (if k < 613 then
          (if k < 611 then
           0x128561e48c1803d026a099141c4ca0b026a1d950c840a09126a1d950c8409f9084 else
           (if k < 612 then
            0x2a61d950c840a18c01 else
            0x2a61d950c840a2c80e6015d8869020a81a8d422485d083980de5518862801d8a0de5518a06801d8905)) else
          (if k < 615 then
           (if k < 614 then
            0x2a61d950c840a38c01 else
            0x1ce5518a06801d8481) else
           (if k < 616 then
            0x0 else
            0x14501e60ca989ca0a6a1d950c840a3909a9049e4160c7e829a9049e5420c7e81a6a1d950c840a180c5)))) else
        (if k < 624 then
         (if k < 620 then
          (if k < 618 then
           0x26a1d950c840a28481 else
           (if k < 619 then
            0x1450228ca59c2db016268419d0c82d9809699d00e604119409e515a0680c119084 else
            0x2a61d950c840a4c80a6015d8690c26a80c4295d8926088c41286241d94c8a38c0d9d08682254a1c22069159c24c89c8a18a921c4254c85861aa124c85c147fc089d80e6069501da09aa124c85d407fc049d80e6069141da058a9e550e0400f80cc)) else
          (if k < 622 then
           (if k < 621 then
            0x21e4d9142884809821144a8c25d8009421144a8c259c0990a1144a8c25d8099044 else
            0x18dd08682254a19101) else
           (if k < 623 then
            0x12144a8c25d800a1162a51d804c8458314a99d00e460118194a99d00e604118144 else
            0x1e24d914288480a121668419d0c84f85162a51d804c8698321668419d08c2d81a1668419d0c82d8145))) else
         (if k < 627 then
          (if k < 625 then
           0x26a1d950c840a49101 else
           (if k < 626 then
            0x1a5ce90160848185019cd2a04a542f830550228ca5d82d818550228ca59c2d8144 else
            0x9ea6015184c948c01)) else
          (if k < 629 then
           (if k < 628 then
            0x1ce2909a54046bc81caa24d518406ba81e2688d1584067981cea56189004678a04 else
            0x55e8a2590c098c421a688d15c4006941caa1950e44093861d2a558a0c04278504) else
           (if k < 630 then
            0x5628de59080978c01 else
            0x1ce6849158209c8c01)))))))) else
    (if k < 736 then
     (if k < 683 then
      (if k < 657 then
       (if k < 644 then
        (if k < 637 then
         (if k < 634 then
          (if k < 632 then
           0x1e25890c2854a08c01 else
           (if k < 633 then
            0x18dea02508546d8c01 else
            0x214e590681c898c818d2281e44947ba818d2a01e44945f9809e9a54c20506b8a11ea558a0c04278845)) else
          (if k < 635 then
           0x2a61d950c840a58c01 else
           (if k < 636 then
            0x2a61d950c840a68c01 else
            0x26a099141c4ca5b014610e5c289897c226a1d950c840a6a126a1d950c840a5911e269950c8406e830d9ea02508546dc08de5850a28149ca0a1e5890c2854a0908de6849158209c8194628de5908097c05e249914284c6ea05caa6015184c94824c))) else
         (if k < 640 then
          (if k < 638 then
           0x160c1850a5e898a80d8245e90a146b980de1518868246b8a145e8a2590c0988844 else
           0x0) else
          (if k < 642 then
           (if k < 641 then
            0x225d50c8681876e0228d41c8651820b0225d50c8681821a08a55c690e18028a044 else
            0x551c20ca9a432a801) else
           (if k < 643 then
            0x0 else
            0x551c20ca9a445a101)))) else
        (if k < 650 then
         0x0 else
         (if k < 653 then
          (if k < 651 then
           0x0 else
           (if k < 652 then
            0x0 else
            0x669e0d518082ea401)) else
          0x0))) else
       (if k < 670 then
        (if k < 663 then
         0x0 else
         (if k < 666 then
          (if k < 664 then
           0x0 else
           (if k < 665 then
            0x0 else
            0xa91a0255c4c2f8901)) else
          0x0)) else
        (if k < 676 then
         (if k < 673 then
          (if k < 671 then
           0x0 else
           (if k < 672 then
            0x0 else
            0x215da80d24846dc2215da80d24845ca2215da80d24841a8a1490e9865e000386211d8a4d42841a8305)) else
          (if k < 674 then
           0x1ce29950a440328281 else
           (if k < 675 then
            0x1d2a19648c40968281 else
            0x164860c291d891e00d960284925c8eb00d8291d6248436c816a0c41a5d0833981254e1c298484c941a9ca01254c4758c0dd90260869463c109e61950c2841e891a9e090d42441385018a9d14e6043ec051ea19648c4096a04de29950a44032904c))) else
         (if k < 679 then
          (if k < 677 then
           0x94285d924e07fc20951c6a00e587da21a861cd49240988a1690e1c49a400d861a861d14ca402d8305 else
           (if k < 678 then
            0x2a61d950c840a7c218c4249691e02e8a1650e1c49a8008861a861d14ca402e8304 else
            0x26a1d950c840a7a0948285d924e07f909294c5825e0849849244d59e82083481961da80d24846d80c5)) else
          (if k < 681 then
           (if k < 680 then
            0x18c291d62484368281 else
            0x0) else
           (if k < 682 then
            0x0 else
            0x11ce86615880a0b01295c8e60580a5a112a5c8d61840a0a092a60c9d940408a044)))))) else
      (if k < 709 then
       (if k < 696 then
        (if k < 689 then
         (if k < 686 then
          (if k < 684 then
           0x0 else
           (if k < 685 then
            0x1268e05d94088b8c009d4e58692095860d82891e46146f8509ce46951a001f8444 else
            0x0)) else
          0x0) else
         (if k < 692 then
          (if k < 690 then
           0x0 else
           (if k < 691 then
            0x96299025c4c788501 else
            0x950205da8e47ca401)) else
          (if k < 694 then
           (if k < 693 then
            0xd829162485c8dc40d948421e9248d8c125d4ca068181186124a81e194c4118444 else
            0x18d48421e9248da101) else
           0x0))) else
        (if k < 702 then
         0x0 else
         (if k < 705 then
          (if k < 703 then
           0x0 else
           (if k < 704 then
            0x1ea25950c8400e8601 else
            0x0)) else
          0x0))) else
       (if k < 722 then
        (if k < 715 then
         (if k < 712 then
          (if k < 710 then
           0x0 else
           (if k < 711 then
            0x0 else
            0x1e6a1914c840858601)) else
          (if k < 713 then
           0x0 else
           (if k < 714 then
            0x0 else
            0x21869d14ca4036c821a85d14ca4036a8128c821e5584319821a85d14ca404e8c04))) else
         (if k < 718 then
          (if k < 716 then
           0x9d506a00e5863c209d146a00e5863a2124c984229d44d86128c995e2404388284 else
           (if k < 717 then
            0x0 else
            0x2a61d950c840a8e001)) else
          (if k < 720 then
           (if k < 719 then
            0x1d0c82255a849de001 else
            0x1a25cd01688480c41a25cd14288480c21a6290c85c1480c09a6290c85d4080c044) else
           (if k < 721 then
            0x11cc82255a849d981268601d94c8a28c12686019d4c8a28a18a615c4290c108626a1d950c840a8911aa5cd01608482851aa5cd142084828312a5420c85d8a1909a6895c420d0a48192a5420c859ca1905a6895c4210ca48151e608e958408680cc else
            0x0)))) else
        (if k < 729 then
         (if k < 725 then
          (if k < 723 then
           0x1ea61950c840108601 else
           0x0) else
          (if k < 727 then
           0x0 else
           (if k < 728 then
            0x1a8d05e0164816c209d146600e9865a209e259500e84658a1aa1c90c1644168604 else
            0x0))) else
         (if k < 732 then
          (if k < 730 then
           0xdd1a0284a549da8164a01c5a90c26a4164a01d8690c26a20a59ce04295057a08a59ce04291457a045 else
           0x0) else
          (if k < 734 then
           0x0 else
           (if k < 735 then
            0x168601a5d0c839d01469181e60c839c809da9650c42096c089da9650c60096c044 else
            0x1e5a1690c84087a41ea08d9164400f9412695c2184c8178c1ea49590e0400f8604))))))) else
     (if k < 789 then
      (if k < 762 then
       (if k < 749 then
        (if k < 742 then
         (if k < 739 then
          (if k < 737 then
           0x25da1690c84087c101 else
           (if k < 738 then
            0x0 else
            0xdc8069966105994009611d868e46186009ce55a861061850dea109a5404598444)) else
          0x0) else
         (if k < 745 then
          (if k < 743 then
           0x0 else
           (if k < 744 then
            0x5e61914ca80478481 else
            0x0)) else
          (if k < 747 then
           0x0 else
           (if k < 748 then
            0x0 else
            0xa69519c420c54a40a69159c420c54942a61d950c840a98c16690ca059c0228616690ca185c0228518de850a56009d8486)))) else
        (if k < 755 then
         (if k < 752 then
          (if k < 750 then
           0x162458a90c1c29a4162584a90c1c29942a61d950c840aa8c16a50ca059c0298616a50ca185c0298505 else
           (if k < 751 then
            0x108628165d8c82e01086a0165d8c82d01684ca241d909ec21684ca25c1909ec126a1d950c840aac0a6a1d950c840a9c046 else
            0x0)) else
          (if k < 753 then
           0x2a61d950c840abb001 else
           (if k < 754 then
            0x1aa25d50c84054c226a1d950c840abc105e4ca28195051c085e4ca28191451c044 else
            0x0))) else
         (if k < 758 then
          (if k < 756 then
           0x90541e58ea084b012a60419d4c850a812a4601d94c8509816a50581e0c834941a68e1015c84748c16a4519c20c834a21a6a0d141c84748a1a6a1d50c8408f86009cea0659146385009e8e24591463830094660e919c7da080964628d19c7d90966a1c10c85890818d else
           (if k < 757 then
            0x2a61d950c840acb012a60419d4c851a812a4601d94c85198126961c184c837941aa4e1015c84768c126a15d804c837a21aa60d141c84768a0dea59142084848610944da5c2287fa09094c59e42287f9090944da5c2a07fa05094c59e42a07f9054a5da90e0408780cd else
            0xd881e561284a2b014662819d0c853a812a4601d94c8529816a50581e0c8369421aa5d50c840558c212a55d804c8388509a9e550c42098a08daa5d5084202d908966919c600c0a8189a9e550c60098a04daa5d5086002d904966919c60c00a8151ea2594c8400f80cd)) else
          (if k < 760 then
           (if k < 759 then
            0x5410c9daa6089b016a50581e0c8359416a4519c20c835a221a4a8d51c40568621268419d4c84d852124681d94c84d83096a2459d00c0da0896a605d900c0d90a124681d948c2c81896a2459d0c00da0496a605d90c00d906124681d94c82c816124681d94c81780cd else
            0x14410c9daa6089c818c9c2615284a2c418c81e561284a2c226a1d950c840acc1108541e58e2884c0908541e58ea084c046) else
           (if k < 761 then
            0x21299d64c84032a09d1a280e54842f848969d9240e0404828969d924c204048184 else
            0x226915d8408c9ab00e6815d8861076a805228d65d808ab980a619d410e8429942a61d950c840ad8c1aa608d015c41c8a1a6a1d4c904092861aa608d141c41c891a6a1d4d0840928516291a5c408c0f8316085e590e800ea05aa550e085c021904c))))) else
       (if k < 775 then
        (if k < 768 then
         (if k < 765 then
          (if k < 763 then
           0x26a1d950c840adc081 else
           (if k < 764 then
            0x1465c20c91a852981aa248c15c50938c1aa248d41c50938a11e8da4409601086145e50e281885285145e50ea01885283145ea0e5180847909469da4ca01047819465c28c91a0529051ce8866194010885aa61d4d084093845aa61d50c84093824c else
            0x0)) else
          (if k < 766 then
           0x0 else
           (if k < 767 then
            0x211689a5c0c460c8219ca901644c3fa8211689a5c0c43f98219ca901644c608a04 else
            0x124542a099cc71c421a684d15c08339421a684d15c084986121a8d65c4801b8504))) else
         (if k < 771 then
          (if k < 769 then
           0x14aa5c60d018218c01 else
           (if k < 770 then
            0x211a8d65c4805ec82a61d950c840aea80dd645a902080a981a2a5c10c8543f8a211a8d65c4801b8845 else
            0x18e254a841d0998c01)) else
          (if k < 773 then
           (if k < 772 then
            0xd94228925c499b01ca1a540e8507cc20da254a841d099c1129a0d65c4807ba11ca9a540e0507283099e84e560108cc0895d2a05a40c21a089861e4d28148c90896a5c60d0182181929609a5c0c472a05ca6a015184c7c905a269d50c8405a824c else
            0xa81da50e05423e020519e4ca814a1b0219068e55c08a1a112a1da4c84149ba084) else
           (if k < 774 then
            0x0 else
            0x6119e4ca814a18841)))) else
        (if k < 782 then
         (if k < 778 then
          (if k < 776 then
           0x185ce42a0950ada101 else
           (if k < 777 then
            0x656990ca1c0add00a965c10e1842298059ce42a0950ad9089d928660d40229044 else
            0x0)) else
          (if k < 780 then
           (if k < 779 then
            0x0 else
            0x1c66990ca014a98601) else
           (if k < 781 then
            0x0 else
            0x2a61d950c840af8601))) else
         (if k < 785 then
          (if k < 783 then
           0x5668210c99ca88601 else
           (if k < 784 then
            0x5d69a4ca010a9d014648210e99ca8b005e6994ca010a99814668210c99ca89126a1d950c840af9085e6990ca014a99046 else
            0x99c424d16a099d0128c6025d5886fb00941a520e85c76c812882065d94c7c9814520e9c1a484ca216920c9c5a40058a14610e9d824850c11c69a0d50a402b891a5ca150c2841283121e994ca4408cc040a1a8d525c478a051e0864d5a800e904c)) else
          (if k < 787 then
           (if k < 786 then
            0x6619cd50a80a7c4229c9950c24491a41a85e08d5240978c091a85d4260c7e86125cd5a086801d8505 else
            0xd40691da4a07fc412082865d94c1c8c0dda0a5412847f86125cd5a086801c8504) else
           (if k < 788 then
            0x1481a520e85c768481 else
            0xd8805255ea0ada11ea6194d08409a850e69a1141c84218314659cd0a820928194659cd0aa00928145)))))) else
      (if k < 815 then
       (if k < 802 then
        (if k < 795 then
         (if k < 792 then
          (if k < 790 then
           0x0 else
           (if k < 791 then
            0x0 else
            0x1c4982914e6097c4164c2086919c8ea41c69a0914e40978c1caa19500e44308504)) else
          (if k < 793 then
           0x1d0c19662848888601 else
           0x0)) else
         (if k < 798 then
          0x0 else
          (if k < 800 then
           (if k < 799 then
            0x0 else
            0x124418a28d5c7dc4124054e2899c73a400a92059e54c7c8c125481e1868c128504) else
           0x0))) else
        (if k < 808 then
         (if k < 805 then
          (if k < 803 then
           0x0 else
           (if k < 804 then
            0x0 else
            0x16824c85921ca2c418e5e2890414519418e5ea090414518c1ce5aa090414ad861ce5aa090414aa851929e60d4840228446)) else
          (if k < 806 then
           0x1e68994c205091a41268d5a05c081e861e56068d098091851259c2a08d441e8444 else
           (if k < 807 then
            0x119c660e948026e0145e81a48d20a7d018e4215e89040db0018aa06551cc6ec814a068d1e5807ea820e8851a5d408d981ce0a558690034a21ce0255a89047ac10de950258608918316245d928c801ba08dd6518628084a88981d650a28c47c82981d650aa0c462818d else
            0x9501e468e1880e00da241e9094497d00de584a9412009b01261886941cc6bc821294c2585c81da821294c2585c8119821294c2585c863a218e8115e46080aa0a1294c2585c86888a1294c2585c87d82925d582a08c4aec061294c2585c8149061294c2585c841824d))) else
         (if k < 811 then
          (if k < 809 then
           0xdc1a849652038e0121a44a814dc91d00de584a9412041b02129886541cc65a2095e5868c21077c12129886541cc1e8316245d928c805ea0a129886541cc738294a8d01e46185981818928e1e5443fc041a908e5e14415904de5602989040b826129886541cc12814d else
           (if k < 810 then
            0x1cd8068a561038941cc1a8496520388c148125c4e9a0808614901e468e1880851905e24d68082684991c660e9480268446 else
            0x0)) else
          0x0))) else
       (if k < 828 then
        (if k < 821 then
         (if k < 818 then
          0x0 else
          (if k < 819 then
           0x0 else
           (if k < 820 then
            0x8299d660d0473980194ca865d207a94125688601d8c618c121a8c245d4890c20de2915864085e861cc5a562890033c1124e985c20946489051c0a8e55a0578518e5e90609404c830099e60d285465c0966289901c4c4090894e281da50475889925e94a0c0424818d else
            0x10601a964c9c57e01058224e95c857b01ce0905a429435a81ce89658421035a210481e568e1857a0905c0a8e55a057a046))) else
         (if k < 824 then
          (if k < 822 then
           0x211a4c285d48139801960648d1e84094125688601d8c598c168640d18a1c79c1124e985c209459890de8965842103585018a9e14e45016c08de2589028540c90a10a541c68d8138881aa1e50c8544081968a601d90c442c0611a4c285d481690569e60c9900479844d else
           (if k < 823 then
            0x0 else
            0xd9c069524a053e0019c4a9524e05fb0019c689164e05fa80569a1cc92408e9814a0d285a5c06bc418e8a60151c4598c14a0e91865c06bc218e8a25411c4599211e42958608c308609625d90c2848bc10da5d160868068a114a4d285a1c01f8514a4e91861c01f830d)) else
          (if k < 826 then
           (if k < 825 then
            0x56a1d90ca409990856a19cd0a40998892049641a9cc92849204a55829cc928294a610dd86808b8185 else
            0x119c689424e029e012041e48e95898b01908e42861d427a811d660288c5897980185d50a28e47bc4181d68e06490618c14628d19c24899c118c4a56821d050a11ce8250861946f85095d28e45a006ac06104a55829cc92a05d28e1584a408b90581d68e4609095884d) else
           (if k < 827 then
            0x1905c14aa0e429909905d428a0e42988991c4a8164e02984991c689424e0298298c1d16860a4538198dc069524a05380c6 else
            0xdd821068a54a3e00d9c4a42a114a3c400a99605e50ca5a402886519d60ca564105e9601a48ca74c009aa15c64d0a5c20d85e4a82150a3a20284925d94e0a5621069e15824c8a7320069d4c99260a5860c5aa15c2490a3460c699601e508a3260c9201965e84a31911648420de98a70d114a404e1da8a7131285a4dc2148a7071019cd684a24a7a092561e88c418a73081650860e99ca5188d095ea24184a31182562990c85ca509901d94c68a60a7c0526169cc8580a7484152448e29d8a51842615a8d09c4a5114d14a9e60058a3095224c594a9c0a780ce615a8905c0a310ce562990841ca308c114e9e60498a501de)))) else
        (if k < 835 then
         (if k < 831 then
          (if k < 829 then
           0x95c1285a60c1ce0095d02865a0c1cd009d5a60c12841cc209d65a0d02841cc104 else
           (if k < 830 then
            0x25d18868d60088b016a45c8c2118a5a816a5c48e0118a59816a4c8421d908d8c125d60c85a800d92145d28e01a482e86125e14c986800da1145e90e182482e85009e9521864c3083169099c20e44a0a0569189c0e244a09055cca861924085884c else
            0x5650e9d8208acb001)) else
          (if k < 833 then
           (if k < 832 then
            0x51cd69882608ab001 else
            0x0) else
           (if k < 834 then
            0x105cd69882608ac114650c9d82a0ac891068d658821ca88510694e49821ca88314650e9d80a0ac8194650e9d8208ac8146 else
            0x1055cca582a0aca10dca44115aa0a98910564c9d82a0ac850dc689601a50a9830c5295e081a4ac818c5295e08258ac8146))) else
         (if k < 838 then
          0x0 else
          (if k < 840 then
           (if k < 839 then
            0x1604924c29d86fe00dd5868224904fa401d58a8624d05e340116858a4e1c911c16410a185e8c6f1a0c609159e4287d8605c24e9518a055160d68245d90a07d0e0dc24a9518604fc1095d0c6a025883a11684924c21d85f61160e9e4589006f85168e1e4589005f25019e0d248694918306a099d14e4055070108e195e8649148885a41628d1c831896410a985e0c5f128e90a5e005944f0a81c64e9518a05e418290e5e049945e038c5a4162891c7dc041a4691d60c891a04690e5e00994556042a099d14e445e304d5d086a02587d484ea059d14a404f1845d58a8224d05540d659e280d0845f10d659ea00d0846f08de else
            0x54d25e00a9856e0004a59d14ea041d01225c1868c948eb0024859d168e041701215d8284ca48ea80c225d950a843a980e601d9528843a380e421d5928483b540225c58a90d4901c0215d86890e4901a0124ca85a1d490160114e89861e4900e01c5a560ca90796100ca9159c66041450ca2951d82443a070185e560e89079c08288d159e46041448ea0951da4043a06848ea025d518564190e48681a1d48e0590d4a85821e48e0385591e420a8c56a040625d950e88418842605d9528c841284e4a15d1a8403b0a41d1964e0a84792140e2951d864841034191d64e28847980c2a0d51da4484102c49a821e550c5601de) else
           (if k < 841 then
            0x11d421848e6899b0101c6a09658c99c804c9651c22989aa812299c24c854999806590d6a01c89a380480d295da249a3410481a1d4ea4992c124d81e28944991c10946281e4d8991611c14e4861a899c1048c1a1d52a49a43108564dc2298990704d4a281e5189ac09005e594aa0c99a0852a5d5a08c09a8891a255ce8408994891a60428d5c8992890408e95da249942921a884e5c149981865181e28d489a419258c96a01c49903928e005a549c99305149da4068e0992445a255d2880c9a14515ca8c41a60994250ea5d5a04809912441caa0d65909a0652a0d4a5805c994150e684a19d40990546299c250c949a035e else
            0x14588ea1d2442700c9d5842a2503c540168c985e250421c01a14ca85d24428a00d95e84a61042460ea495d805203c0e01a88d61c65042a10c5d94a282503c61020a915a45cc42450dc6896582103c830299d4e48610424302a6151885cc420700959ea0e45042a08e95d864a0103c308dca85a560103c888295d8a4e050421882128a595c4c4214829624991c4c420c8096629d184c42818250aa1d584c42218c56629d18083c058de5868a15003ca04298a615d0c44260421a4a91d4c4425042a499d60d04423040a29d964d0442884c629d9649003c18409ea25590c442824c5ea25590803c42425e289194c4420a5e))))))))))
def threeStep : Step where
  n := 10
  parentCount := 842
  childCount := 176
  target := 18
  parent := fifteenBits
  child := threeBits
  metadata := threeMeta
  rows := threeRows

def threeAdj (t : Fin 176) (i j : Fin 11) := bitAdj (threeBits t) i j
private def threeFamilyWords (i : Nat) : Nat :=
  (if i < 11 then
   (if i < 5 then
    (if i < 2 then
     (if i < 1 then
      0x246344000048c6880000918d100001231a200001894c4000048c6880002908d100001271a2 else
      0xa0c1c4000141838800006253100001231a20000246344001635298c0000918d100000c4a62) else
     (if i < 3 then
      0x7840c400014846880002908d100078507630000e481440001c9028800039205100005060e2 else
      (if i < 4 then
       0x84a344000030b18800039205100007240a20010f68746000109468800006163100007240a2 else
       0xe42144000049c28800009385100007210a2000024e1440001c842880000139d100000273a2))) else
    (if i < 8 then
     (if i < 6 then
      0x60e144000061c1880000c3831004008707200007840c40001e10188002b95c5180007210a2 else
      (if i < 7 then
       0x49c0c40000f0818806043583980003c206200007840c400000a3e8800016303100003070a2 else
       0xa423440000e182880002908d10c165907b4182cb20f6800160c04880001e103100044110e2)) else
     (if i < 9 then
      0x20050e6400040a1e880000147d10010020f320020041e6400023129880002148d100000c4a62 else
      (if i < 10 then
       0xbc1e0c6009162e1cc00070a03100021910620008b200c40021f50f8c00801079900003c2062 else
       0x380864400c0e238cc0043ca1f18005e10e232068f1786840d1e2f0d00080107990000296062)))) else
   (if i < 16 then
    (if i < 13 then
     (if i < 12 then
      0xc28344024232c2cc0001c9051000004ae6200001958c400014846880001160d1000012b0a2 else
      0x1918c400001239880002908d1000060c1a2000085234400084a428800018705100005211a2) else
     (if i < 14 then
      0x84a344000a32b98c0000256310000048e62000084a3440025cd1d8c000b02071000172d1a3 else
      (if i < 15 then
       0x1858c400158ae68c0001109d100002233a200001858c4001a350e8c004b9a3b18005e32e63 else
       0x4487440000890e88002c2811100018442620000c283440004890688048465859800004ae62))) else
    (if i < 19 then
     (if i < 17 then
      0x31d81c600014047880004810f1000481486200002858c40000890e880000a16310000142c62 else
      (if i < 18 then
       0x60c1c4000061c1880001e1031000018706200031880c400063f038c638dc631a00005011e2 else
       0x30e0c40001414388000390851000030d0a2000025a1440001e101880002148d10000848e62)) else
     (if i < 20 then
      0x24634407960b2cd0000016591000186412200030c824400080a38880000c38310000187062 else
      (if i < 21 then
       0x2051e44000048c6880000918d10001024e2200030c82440006190488000c3209100001231a2 else
       0xa6344060432c3cc0003c103100058741e3000be21e460040083cc8002f0b83180005011e2)))))
def threeFamily (t : Nat) := (threeFamilyWords (t/8) >>> (39*(t%8))) % 2^39

def charge (t : Fin 176) := threeFamily t % 16
def count (t : Fin 176) := (threeFamily t >>> 4) % 4
def cuts (t : Fin 176) (j : Fin (count t)) : Finset (Fin 11) :=
  univ.filter (fun i => (threeFamily t).testBit (6+11*j.val+i.val))
end Erdos23Restore18
