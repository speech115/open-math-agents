import Residual18SpokeChecks
namespace Erdos23Spoke18
open Erdos23Puncture21 TriangleFreeNeighborhoodCut
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
private def block (q : Nat) := run (fun j => checkMatrix (Fin.ofNat 2256 (8*q+j))) 8
private theorem b0 : block 0 = true := by decide +kernel
private theorem b1 : block 1 = true := by decide +kernel
private theorem b2 : block 2 = true := by decide +kernel
private theorem b3 : block 3 = true := by decide +kernel
private theorem b4 : block 4 = true := by decide +kernel
private theorem b5 : block 5 = true := by decide +kernel
private theorem b6 : block 6 = true := by decide +kernel
private theorem b7 : block 7 = true := by decide +kernel
private theorem b8 : block 8 = true := by decide +kernel
private theorem b9 : block 9 = true := by decide +kernel
private theorem b10 : block 10 = true := by decide +kernel
private theorem b11 : block 11 = true := by decide +kernel
private theorem b12 : block 12 = true := by decide +kernel
private theorem b13 : block 13 = true := by decide +kernel
private theorem b14 : block 14 = true := by decide +kernel
private theorem b15 : block 15 = true := by decide +kernel
private theorem b16 : block 16 = true := by decide +kernel
private theorem b17 : block 17 = true := by decide +kernel
private theorem b18 : block 18 = true := by decide +kernel
private theorem b19 : block 19 = true := by decide +kernel
private theorem b20 : block 20 = true := by decide +kernel
private theorem b21 : block 21 = true := by decide +kernel
private theorem b22 : block 22 = true := by decide +kernel
private theorem b23 : block 23 = true := by decide +kernel
private theorem b24 : block 24 = true := by decide +kernel
private theorem b25 : block 25 = true := by decide +kernel
private theorem b26 : block 26 = true := by decide +kernel
private theorem b27 : block 27 = true := by decide +kernel
private theorem b28 : block 28 = true := by decide +kernel
private theorem b29 : block 29 = true := by decide +kernel
private theorem b30 : block 30 = true := by decide +kernel
private theorem b31 : block 31 = true := by decide +kernel
private theorem b32 : block 32 = true := by decide +kernel
private theorem b33 : block 33 = true := by decide +kernel
private theorem b34 : block 34 = true := by decide +kernel
private theorem b35 : block 35 = true := by decide +kernel
private theorem b36 : block 36 = true := by decide +kernel
private theorem b37 : block 37 = true := by decide +kernel
private theorem b38 : block 38 = true := by decide +kernel
private theorem b39 : block 39 = true := by decide +kernel
private theorem b40 : block 40 = true := by decide +kernel
private theorem b41 : block 41 = true := by decide +kernel
private theorem b42 : block 42 = true := by decide +kernel
private theorem b43 : block 43 = true := by decide +kernel
private theorem b44 : block 44 = true := by decide +kernel
private theorem b45 : block 45 = true := by decide +kernel
private theorem b46 : block 46 = true := by decide +kernel
private theorem b47 : block 47 = true := by decide +kernel
private theorem b48 : block 48 = true := by decide +kernel
private theorem b49 : block 49 = true := by decide +kernel
private theorem b50 : block 50 = true := by decide +kernel
private theorem b51 : block 51 = true := by decide +kernel
private theorem b52 : block 52 = true := by decide +kernel
private theorem b53 : block 53 = true := by decide +kernel
private theorem b54 : block 54 = true := by decide +kernel
private theorem b55 : block 55 = true := by decide +kernel
private theorem b56 : block 56 = true := by decide +kernel
private theorem b57 : block 57 = true := by decide +kernel
private theorem b58 : block 58 = true := by decide +kernel
private theorem b59 : block 59 = true := by decide +kernel
private theorem b60 : block 60 = true := by decide +kernel
private theorem b61 : block 61 = true := by decide +kernel
private theorem b62 : block 62 = true := by decide +kernel
private theorem b63 : block 63 = true := by decide +kernel
private theorem b64 : block 64 = true := by decide +kernel
private theorem b65 : block 65 = true := by decide +kernel
private theorem b66 : block 66 = true := by decide +kernel
private theorem b67 : block 67 = true := by decide +kernel
private theorem b68 : block 68 = true := by decide +kernel
private theorem b69 : block 69 = true := by decide +kernel
private theorem b70 : block 70 = true := by decide +kernel
private theorem b71 : block 71 = true := by decide +kernel
private theorem b72 : block 72 = true := by decide +kernel
private theorem b73 : block 73 = true := by decide +kernel
private theorem b74 : block 74 = true := by decide +kernel
private theorem b75 : block 75 = true := by decide +kernel
private theorem b76 : block 76 = true := by decide +kernel
private theorem b77 : block 77 = true := by decide +kernel
private theorem b78 : block 78 = true := by decide +kernel
private theorem b79 : block 79 = true := by decide +kernel
private theorem b80 : block 80 = true := by decide +kernel
private theorem b81 : block 81 = true := by decide +kernel
private theorem b82 : block 82 = true := by decide +kernel
private theorem b83 : block 83 = true := by decide +kernel
private theorem b84 : block 84 = true := by decide +kernel
private theorem b85 : block 85 = true := by decide +kernel
private theorem b86 : block 86 = true := by decide +kernel
private theorem b87 : block 87 = true := by decide +kernel
private theorem b88 : block 88 = true := by decide +kernel
private theorem b89 : block 89 = true := by decide +kernel
private theorem b90 : block 90 = true := by decide +kernel
private theorem b91 : block 91 = true := by decide +kernel
private theorem b92 : block 92 = true := by decide +kernel
private theorem b93 : block 93 = true := by decide +kernel
private theorem b94 : block 94 = true := by decide +kernel
private theorem b95 : block 95 = true := by decide +kernel
private theorem b96 : block 96 = true := by decide +kernel
private theorem b97 : block 97 = true := by decide +kernel
private theorem b98 : block 98 = true := by decide +kernel
private theorem b99 : block 99 = true := by decide +kernel
private theorem b100 : block 100 = true := by decide +kernel
private theorem b101 : block 101 = true := by decide +kernel
private theorem b102 : block 102 = true := by decide +kernel
private theorem b103 : block 103 = true := by decide +kernel
private theorem b104 : block 104 = true := by decide +kernel
private theorem b105 : block 105 = true := by decide +kernel
private theorem b106 : block 106 = true := by decide +kernel
private theorem b107 : block 107 = true := by decide +kernel
private theorem b108 : block 108 = true := by decide +kernel
private theorem b109 : block 109 = true := by decide +kernel
private theorem b110 : block 110 = true := by decide +kernel
private theorem b111 : block 111 = true := by decide +kernel
private theorem b112 : block 112 = true := by decide +kernel
private theorem b113 : block 113 = true := by decide +kernel
private theorem b114 : block 114 = true := by decide +kernel
private theorem b115 : block 115 = true := by decide +kernel
private theorem b116 : block 116 = true := by decide +kernel
private theorem b117 : block 117 = true := by decide +kernel
private theorem b118 : block 118 = true := by decide +kernel
private theorem b119 : block 119 = true := by decide +kernel
private theorem b120 : block 120 = true := by decide +kernel
private theorem b121 : block 121 = true := by decide +kernel
private theorem b122 : block 122 = true := by decide +kernel
private theorem b123 : block 123 = true := by decide +kernel
private theorem b124 : block 124 = true := by decide +kernel
private theorem b125 : block 125 = true := by decide +kernel
private theorem b126 : block 126 = true := by decide +kernel
private theorem b127 : block 127 = true := by decide +kernel
private theorem b128 : block 128 = true := by decide +kernel
private theorem b129 : block 129 = true := by decide +kernel
private theorem b130 : block 130 = true := by decide +kernel
private theorem b131 : block 131 = true := by decide +kernel
private theorem b132 : block 132 = true := by decide +kernel
private theorem b133 : block 133 = true := by decide +kernel
private theorem b134 : block 134 = true := by decide +kernel
private theorem b135 : block 135 = true := by decide +kernel
private theorem b136 : block 136 = true := by decide +kernel
private theorem b137 : block 137 = true := by decide +kernel
private theorem b138 : block 138 = true := by decide +kernel
private theorem b139 : block 139 = true := by decide +kernel
private theorem b140 : block 140 = true := by decide +kernel
private theorem b141 : block 141 = true := by decide +kernel
private theorem b142 : block 142 = true := by decide +kernel
private theorem b143 : block 143 = true := by decide +kernel
private theorem b144 : block 144 = true := by decide +kernel
private theorem b145 : block 145 = true := by decide +kernel
private theorem b146 : block 146 = true := by decide +kernel
private theorem b147 : block 147 = true := by decide +kernel
private theorem b148 : block 148 = true := by decide +kernel
private theorem b149 : block 149 = true := by decide +kernel
private theorem b150 : block 150 = true := by decide +kernel
private theorem b151 : block 151 = true := by decide +kernel
private theorem b152 : block 152 = true := by decide +kernel
private theorem b153 : block 153 = true := by decide +kernel
private theorem b154 : block 154 = true := by decide +kernel
private theorem b155 : block 155 = true := by decide +kernel
private theorem b156 : block 156 = true := by decide +kernel
private theorem b157 : block 157 = true := by decide +kernel
private theorem b158 : block 158 = true := by decide +kernel
private theorem b159 : block 159 = true := by decide +kernel
private theorem b160 : block 160 = true := by decide +kernel
private theorem b161 : block 161 = true := by decide +kernel
private theorem b162 : block 162 = true := by decide +kernel
private theorem b163 : block 163 = true := by decide +kernel
private theorem b164 : block 164 = true := by decide +kernel
private theorem b165 : block 165 = true := by decide +kernel
private theorem b166 : block 166 = true := by decide +kernel
private theorem b167 : block 167 = true := by decide +kernel
private theorem b168 : block 168 = true := by decide +kernel
private theorem b169 : block 169 = true := by decide +kernel
private theorem b170 : block 170 = true := by decide +kernel
private theorem b171 : block 171 = true := by decide +kernel
private theorem b172 : block 172 = true := by decide +kernel
private theorem b173 : block 173 = true := by decide +kernel
private theorem b174 : block 174 = true := by decide +kernel
private theorem b175 : block 175 = true := by decide +kernel
private theorem b176 : block 176 = true := by decide +kernel
private theorem b177 : block 177 = true := by decide +kernel
private theorem b178 : block 178 = true := by decide +kernel
private theorem b179 : block 179 = true := by decide +kernel
private theorem b180 : block 180 = true := by decide +kernel
private theorem b181 : block 181 = true := by decide +kernel
private theorem b182 : block 182 = true := by decide +kernel
private theorem b183 : block 183 = true := by decide +kernel
private theorem b184 : block 184 = true := by decide +kernel
private theorem b185 : block 185 = true := by decide +kernel
private theorem b186 : block 186 = true := by decide +kernel
private theorem b187 : block 187 = true := by decide +kernel
private theorem b188 : block 188 = true := by decide +kernel
private theorem b189 : block 189 = true := by decide +kernel
private theorem b190 : block 190 = true := by decide +kernel
private theorem b191 : block 191 = true := by decide +kernel
private theorem b192 : block 192 = true := by decide +kernel
private theorem b193 : block 193 = true := by decide +kernel
private theorem b194 : block 194 = true := by decide +kernel
private theorem b195 : block 195 = true := by decide +kernel
private theorem b196 : block 196 = true := by decide +kernel
private theorem b197 : block 197 = true := by decide +kernel
private theorem b198 : block 198 = true := by decide +kernel
private theorem b199 : block 199 = true := by decide +kernel
private theorem b200 : block 200 = true := by decide +kernel
private theorem b201 : block 201 = true := by decide +kernel
private theorem b202 : block 202 = true := by decide +kernel
private theorem b203 : block 203 = true := by decide +kernel
private theorem b204 : block 204 = true := by decide +kernel
private theorem b205 : block 205 = true := by decide +kernel
private theorem b206 : block 206 = true := by decide +kernel
private theorem b207 : block 207 = true := by decide +kernel
private theorem b208 : block 208 = true := by decide +kernel
private theorem b209 : block 209 = true := by decide +kernel
private theorem b210 : block 210 = true := by decide +kernel
private theorem b211 : block 211 = true := by decide +kernel
private theorem b212 : block 212 = true := by decide +kernel
private theorem b213 : block 213 = true := by decide +kernel
private theorem b214 : block 214 = true := by decide +kernel
private theorem b215 : block 215 = true := by decide +kernel
private theorem b216 : block 216 = true := by decide +kernel
private theorem b217 : block 217 = true := by decide +kernel
private theorem b218 : block 218 = true := by decide +kernel
private theorem b219 : block 219 = true := by decide +kernel
private theorem b220 : block 220 = true := by decide +kernel
private theorem b221 : block 221 = true := by decide +kernel
private theorem b222 : block 222 = true := by decide +kernel
private theorem b223 : block 223 = true := by decide +kernel
private theorem b224 : block 224 = true := by decide +kernel
private theorem b225 : block 225 = true := by decide +kernel
private theorem b226 : block 226 = true := by decide +kernel
private theorem b227 : block 227 = true := by decide +kernel
private theorem b228 : block 228 = true := by decide +kernel
private theorem b229 : block 229 = true := by decide +kernel
private theorem b230 : block 230 = true := by decide +kernel
private theorem b231 : block 231 = true := by decide +kernel
private theorem b232 : block 232 = true := by decide +kernel
private theorem b233 : block 233 = true := by decide +kernel
private theorem b234 : block 234 = true := by decide +kernel
private theorem b235 : block 235 = true := by decide +kernel
private theorem b236 : block 236 = true := by decide +kernel
private theorem b237 : block 237 = true := by decide +kernel
private theorem b238 : block 238 = true := by decide +kernel
private theorem b239 : block 239 = true := by decide +kernel
private theorem b240 : block 240 = true := by decide +kernel
private theorem b241 : block 241 = true := by decide +kernel
private theorem b242 : block 242 = true := by decide +kernel
private theorem b243 : block 243 = true := by decide +kernel
private theorem b244 : block 244 = true := by decide +kernel
private theorem b245 : block 245 = true := by decide +kernel
private theorem b246 : block 246 = true := by decide +kernel
private theorem b247 : block 247 = true := by decide +kernel
private theorem b248 : block 248 = true := by decide +kernel
private theorem b249 : block 249 = true := by decide +kernel
private theorem b250 : block 250 = true := by decide +kernel
private theorem b251 : block 251 = true := by decide +kernel
private theorem b252 : block 252 = true := by decide +kernel
private theorem b253 : block 253 = true := by decide +kernel
private theorem b254 : block 254 = true := by decide +kernel
private theorem b255 : block 255 = true := by decide +kernel
private theorem b256 : block 256 = true := by decide +kernel
private theorem b257 : block 257 = true := by decide +kernel
private theorem b258 : block 258 = true := by decide +kernel
private theorem b259 : block 259 = true := by decide +kernel
private theorem b260 : block 260 = true := by decide +kernel
private theorem b261 : block 261 = true := by decide +kernel
private theorem b262 : block 262 = true := by decide +kernel
private theorem b263 : block 263 = true := by decide +kernel
private theorem b264 : block 264 = true := by decide +kernel
private theorem b265 : block 265 = true := by decide +kernel
private theorem b266 : block 266 = true := by decide +kernel
private theorem b267 : block 267 = true := by decide +kernel
private theorem b268 : block 268 = true := by decide +kernel
private theorem b269 : block 269 = true := by decide +kernel
private theorem b270 : block 270 = true := by decide +kernel
private theorem b271 : block 271 = true := by decide +kernel
private theorem b272 : block 272 = true := by decide +kernel
private theorem b273 : block 273 = true := by decide +kernel
private theorem b274 : block 274 = true := by decide +kernel
private theorem b275 : block 275 = true := by decide +kernel
private theorem b276 : block 276 = true := by decide +kernel
private theorem b277 : block 277 = true := by decide +kernel
private theorem b278 : block 278 = true := by decide +kernel
private theorem b279 : block 279 = true := by decide +kernel
private theorem b280 : block 280 = true := by decide +kernel
private theorem b281 : block 281 = true := by decide +kernel
private theorem allBlocks : run block 282 = true := by
  apply (@Bool.and_eq_true_iff (block 281) (run block 281)).mpr
  refine ⟨b281,?_⟩
  apply (@Bool.and_eq_true_iff (block 280) (run block 280)).mpr
  refine ⟨b280,?_⟩
  apply (@Bool.and_eq_true_iff (block 279) (run block 279)).mpr
  refine ⟨b279,?_⟩
  apply (@Bool.and_eq_true_iff (block 278) (run block 278)).mpr
  refine ⟨b278,?_⟩
  apply (@Bool.and_eq_true_iff (block 277) (run block 277)).mpr
  refine ⟨b277,?_⟩
  apply (@Bool.and_eq_true_iff (block 276) (run block 276)).mpr
  refine ⟨b276,?_⟩
  apply (@Bool.and_eq_true_iff (block 275) (run block 275)).mpr
  refine ⟨b275,?_⟩
  apply (@Bool.and_eq_true_iff (block 274) (run block 274)).mpr
  refine ⟨b274,?_⟩
  apply (@Bool.and_eq_true_iff (block 273) (run block 273)).mpr
  refine ⟨b273,?_⟩
  apply (@Bool.and_eq_true_iff (block 272) (run block 272)).mpr
  refine ⟨b272,?_⟩
  apply (@Bool.and_eq_true_iff (block 271) (run block 271)).mpr
  refine ⟨b271,?_⟩
  apply (@Bool.and_eq_true_iff (block 270) (run block 270)).mpr
  refine ⟨b270,?_⟩
  apply (@Bool.and_eq_true_iff (block 269) (run block 269)).mpr
  refine ⟨b269,?_⟩
  apply (@Bool.and_eq_true_iff (block 268) (run block 268)).mpr
  refine ⟨b268,?_⟩
  apply (@Bool.and_eq_true_iff (block 267) (run block 267)).mpr
  refine ⟨b267,?_⟩
  apply (@Bool.and_eq_true_iff (block 266) (run block 266)).mpr
  refine ⟨b266,?_⟩
  apply (@Bool.and_eq_true_iff (block 265) (run block 265)).mpr
  refine ⟨b265,?_⟩
  apply (@Bool.and_eq_true_iff (block 264) (run block 264)).mpr
  refine ⟨b264,?_⟩
  apply (@Bool.and_eq_true_iff (block 263) (run block 263)).mpr
  refine ⟨b263,?_⟩
  apply (@Bool.and_eq_true_iff (block 262) (run block 262)).mpr
  refine ⟨b262,?_⟩
  apply (@Bool.and_eq_true_iff (block 261) (run block 261)).mpr
  refine ⟨b261,?_⟩
  apply (@Bool.and_eq_true_iff (block 260) (run block 260)).mpr
  refine ⟨b260,?_⟩
  apply (@Bool.and_eq_true_iff (block 259) (run block 259)).mpr
  refine ⟨b259,?_⟩
  apply (@Bool.and_eq_true_iff (block 258) (run block 258)).mpr
  refine ⟨b258,?_⟩
  apply (@Bool.and_eq_true_iff (block 257) (run block 257)).mpr
  refine ⟨b257,?_⟩
  apply (@Bool.and_eq_true_iff (block 256) (run block 256)).mpr
  refine ⟨b256,?_⟩
  apply (@Bool.and_eq_true_iff (block 255) (run block 255)).mpr
  refine ⟨b255,?_⟩
  apply (@Bool.and_eq_true_iff (block 254) (run block 254)).mpr
  refine ⟨b254,?_⟩
  apply (@Bool.and_eq_true_iff (block 253) (run block 253)).mpr
  refine ⟨b253,?_⟩
  apply (@Bool.and_eq_true_iff (block 252) (run block 252)).mpr
  refine ⟨b252,?_⟩
  apply (@Bool.and_eq_true_iff (block 251) (run block 251)).mpr
  refine ⟨b251,?_⟩
  apply (@Bool.and_eq_true_iff (block 250) (run block 250)).mpr
  refine ⟨b250,?_⟩
  apply (@Bool.and_eq_true_iff (block 249) (run block 249)).mpr
  refine ⟨b249,?_⟩
  apply (@Bool.and_eq_true_iff (block 248) (run block 248)).mpr
  refine ⟨b248,?_⟩
  apply (@Bool.and_eq_true_iff (block 247) (run block 247)).mpr
  refine ⟨b247,?_⟩
  apply (@Bool.and_eq_true_iff (block 246) (run block 246)).mpr
  refine ⟨b246,?_⟩
  apply (@Bool.and_eq_true_iff (block 245) (run block 245)).mpr
  refine ⟨b245,?_⟩
  apply (@Bool.and_eq_true_iff (block 244) (run block 244)).mpr
  refine ⟨b244,?_⟩
  apply (@Bool.and_eq_true_iff (block 243) (run block 243)).mpr
  refine ⟨b243,?_⟩
  apply (@Bool.and_eq_true_iff (block 242) (run block 242)).mpr
  refine ⟨b242,?_⟩
  apply (@Bool.and_eq_true_iff (block 241) (run block 241)).mpr
  refine ⟨b241,?_⟩
  apply (@Bool.and_eq_true_iff (block 240) (run block 240)).mpr
  refine ⟨b240,?_⟩
  apply (@Bool.and_eq_true_iff (block 239) (run block 239)).mpr
  refine ⟨b239,?_⟩
  apply (@Bool.and_eq_true_iff (block 238) (run block 238)).mpr
  refine ⟨b238,?_⟩
  apply (@Bool.and_eq_true_iff (block 237) (run block 237)).mpr
  refine ⟨b237,?_⟩
  apply (@Bool.and_eq_true_iff (block 236) (run block 236)).mpr
  refine ⟨b236,?_⟩
  apply (@Bool.and_eq_true_iff (block 235) (run block 235)).mpr
  refine ⟨b235,?_⟩
  apply (@Bool.and_eq_true_iff (block 234) (run block 234)).mpr
  refine ⟨b234,?_⟩
  apply (@Bool.and_eq_true_iff (block 233) (run block 233)).mpr
  refine ⟨b233,?_⟩
  apply (@Bool.and_eq_true_iff (block 232) (run block 232)).mpr
  refine ⟨b232,?_⟩
  apply (@Bool.and_eq_true_iff (block 231) (run block 231)).mpr
  refine ⟨b231,?_⟩
  apply (@Bool.and_eq_true_iff (block 230) (run block 230)).mpr
  refine ⟨b230,?_⟩
  apply (@Bool.and_eq_true_iff (block 229) (run block 229)).mpr
  refine ⟨b229,?_⟩
  apply (@Bool.and_eq_true_iff (block 228) (run block 228)).mpr
  refine ⟨b228,?_⟩
  apply (@Bool.and_eq_true_iff (block 227) (run block 227)).mpr
  refine ⟨b227,?_⟩
  apply (@Bool.and_eq_true_iff (block 226) (run block 226)).mpr
  refine ⟨b226,?_⟩
  apply (@Bool.and_eq_true_iff (block 225) (run block 225)).mpr
  refine ⟨b225,?_⟩
  apply (@Bool.and_eq_true_iff (block 224) (run block 224)).mpr
  refine ⟨b224,?_⟩
  apply (@Bool.and_eq_true_iff (block 223) (run block 223)).mpr
  refine ⟨b223,?_⟩
  apply (@Bool.and_eq_true_iff (block 222) (run block 222)).mpr
  refine ⟨b222,?_⟩
  apply (@Bool.and_eq_true_iff (block 221) (run block 221)).mpr
  refine ⟨b221,?_⟩
  apply (@Bool.and_eq_true_iff (block 220) (run block 220)).mpr
  refine ⟨b220,?_⟩
  apply (@Bool.and_eq_true_iff (block 219) (run block 219)).mpr
  refine ⟨b219,?_⟩
  apply (@Bool.and_eq_true_iff (block 218) (run block 218)).mpr
  refine ⟨b218,?_⟩
  apply (@Bool.and_eq_true_iff (block 217) (run block 217)).mpr
  refine ⟨b217,?_⟩
  apply (@Bool.and_eq_true_iff (block 216) (run block 216)).mpr
  refine ⟨b216,?_⟩
  apply (@Bool.and_eq_true_iff (block 215) (run block 215)).mpr
  refine ⟨b215,?_⟩
  apply (@Bool.and_eq_true_iff (block 214) (run block 214)).mpr
  refine ⟨b214,?_⟩
  apply (@Bool.and_eq_true_iff (block 213) (run block 213)).mpr
  refine ⟨b213,?_⟩
  apply (@Bool.and_eq_true_iff (block 212) (run block 212)).mpr
  refine ⟨b212,?_⟩
  apply (@Bool.and_eq_true_iff (block 211) (run block 211)).mpr
  refine ⟨b211,?_⟩
  apply (@Bool.and_eq_true_iff (block 210) (run block 210)).mpr
  refine ⟨b210,?_⟩
  apply (@Bool.and_eq_true_iff (block 209) (run block 209)).mpr
  refine ⟨b209,?_⟩
  apply (@Bool.and_eq_true_iff (block 208) (run block 208)).mpr
  refine ⟨b208,?_⟩
  apply (@Bool.and_eq_true_iff (block 207) (run block 207)).mpr
  refine ⟨b207,?_⟩
  apply (@Bool.and_eq_true_iff (block 206) (run block 206)).mpr
  refine ⟨b206,?_⟩
  apply (@Bool.and_eq_true_iff (block 205) (run block 205)).mpr
  refine ⟨b205,?_⟩
  apply (@Bool.and_eq_true_iff (block 204) (run block 204)).mpr
  refine ⟨b204,?_⟩
  apply (@Bool.and_eq_true_iff (block 203) (run block 203)).mpr
  refine ⟨b203,?_⟩
  apply (@Bool.and_eq_true_iff (block 202) (run block 202)).mpr
  refine ⟨b202,?_⟩
  apply (@Bool.and_eq_true_iff (block 201) (run block 201)).mpr
  refine ⟨b201,?_⟩
  apply (@Bool.and_eq_true_iff (block 200) (run block 200)).mpr
  refine ⟨b200,?_⟩
  apply (@Bool.and_eq_true_iff (block 199) (run block 199)).mpr
  refine ⟨b199,?_⟩
  apply (@Bool.and_eq_true_iff (block 198) (run block 198)).mpr
  refine ⟨b198,?_⟩
  apply (@Bool.and_eq_true_iff (block 197) (run block 197)).mpr
  refine ⟨b197,?_⟩
  apply (@Bool.and_eq_true_iff (block 196) (run block 196)).mpr
  refine ⟨b196,?_⟩
  apply (@Bool.and_eq_true_iff (block 195) (run block 195)).mpr
  refine ⟨b195,?_⟩
  apply (@Bool.and_eq_true_iff (block 194) (run block 194)).mpr
  refine ⟨b194,?_⟩
  apply (@Bool.and_eq_true_iff (block 193) (run block 193)).mpr
  refine ⟨b193,?_⟩
  apply (@Bool.and_eq_true_iff (block 192) (run block 192)).mpr
  refine ⟨b192,?_⟩
  apply (@Bool.and_eq_true_iff (block 191) (run block 191)).mpr
  refine ⟨b191,?_⟩
  apply (@Bool.and_eq_true_iff (block 190) (run block 190)).mpr
  refine ⟨b190,?_⟩
  apply (@Bool.and_eq_true_iff (block 189) (run block 189)).mpr
  refine ⟨b189,?_⟩
  apply (@Bool.and_eq_true_iff (block 188) (run block 188)).mpr
  refine ⟨b188,?_⟩
  apply (@Bool.and_eq_true_iff (block 187) (run block 187)).mpr
  refine ⟨b187,?_⟩
  apply (@Bool.and_eq_true_iff (block 186) (run block 186)).mpr
  refine ⟨b186,?_⟩
  apply (@Bool.and_eq_true_iff (block 185) (run block 185)).mpr
  refine ⟨b185,?_⟩
  apply (@Bool.and_eq_true_iff (block 184) (run block 184)).mpr
  refine ⟨b184,?_⟩
  apply (@Bool.and_eq_true_iff (block 183) (run block 183)).mpr
  refine ⟨b183,?_⟩
  apply (@Bool.and_eq_true_iff (block 182) (run block 182)).mpr
  refine ⟨b182,?_⟩
  apply (@Bool.and_eq_true_iff (block 181) (run block 181)).mpr
  refine ⟨b181,?_⟩
  apply (@Bool.and_eq_true_iff (block 180) (run block 180)).mpr
  refine ⟨b180,?_⟩
  apply (@Bool.and_eq_true_iff (block 179) (run block 179)).mpr
  refine ⟨b179,?_⟩
  apply (@Bool.and_eq_true_iff (block 178) (run block 178)).mpr
  refine ⟨b178,?_⟩
  apply (@Bool.and_eq_true_iff (block 177) (run block 177)).mpr
  refine ⟨b177,?_⟩
  apply (@Bool.and_eq_true_iff (block 176) (run block 176)).mpr
  refine ⟨b176,?_⟩
  apply (@Bool.and_eq_true_iff (block 175) (run block 175)).mpr
  refine ⟨b175,?_⟩
  apply (@Bool.and_eq_true_iff (block 174) (run block 174)).mpr
  refine ⟨b174,?_⟩
  apply (@Bool.and_eq_true_iff (block 173) (run block 173)).mpr
  refine ⟨b173,?_⟩
  apply (@Bool.and_eq_true_iff (block 172) (run block 172)).mpr
  refine ⟨b172,?_⟩
  apply (@Bool.and_eq_true_iff (block 171) (run block 171)).mpr
  refine ⟨b171,?_⟩
  apply (@Bool.and_eq_true_iff (block 170) (run block 170)).mpr
  refine ⟨b170,?_⟩
  apply (@Bool.and_eq_true_iff (block 169) (run block 169)).mpr
  refine ⟨b169,?_⟩
  apply (@Bool.and_eq_true_iff (block 168) (run block 168)).mpr
  refine ⟨b168,?_⟩
  apply (@Bool.and_eq_true_iff (block 167) (run block 167)).mpr
  refine ⟨b167,?_⟩
  apply (@Bool.and_eq_true_iff (block 166) (run block 166)).mpr
  refine ⟨b166,?_⟩
  apply (@Bool.and_eq_true_iff (block 165) (run block 165)).mpr
  refine ⟨b165,?_⟩
  apply (@Bool.and_eq_true_iff (block 164) (run block 164)).mpr
  refine ⟨b164,?_⟩
  apply (@Bool.and_eq_true_iff (block 163) (run block 163)).mpr
  refine ⟨b163,?_⟩
  apply (@Bool.and_eq_true_iff (block 162) (run block 162)).mpr
  refine ⟨b162,?_⟩
  apply (@Bool.and_eq_true_iff (block 161) (run block 161)).mpr
  refine ⟨b161,?_⟩
  apply (@Bool.and_eq_true_iff (block 160) (run block 160)).mpr
  refine ⟨b160,?_⟩
  apply (@Bool.and_eq_true_iff (block 159) (run block 159)).mpr
  refine ⟨b159,?_⟩
  apply (@Bool.and_eq_true_iff (block 158) (run block 158)).mpr
  refine ⟨b158,?_⟩
  apply (@Bool.and_eq_true_iff (block 157) (run block 157)).mpr
  refine ⟨b157,?_⟩
  apply (@Bool.and_eq_true_iff (block 156) (run block 156)).mpr
  refine ⟨b156,?_⟩
  apply (@Bool.and_eq_true_iff (block 155) (run block 155)).mpr
  refine ⟨b155,?_⟩
  apply (@Bool.and_eq_true_iff (block 154) (run block 154)).mpr
  refine ⟨b154,?_⟩
  apply (@Bool.and_eq_true_iff (block 153) (run block 153)).mpr
  refine ⟨b153,?_⟩
  apply (@Bool.and_eq_true_iff (block 152) (run block 152)).mpr
  refine ⟨b152,?_⟩
  apply (@Bool.and_eq_true_iff (block 151) (run block 151)).mpr
  refine ⟨b151,?_⟩
  apply (@Bool.and_eq_true_iff (block 150) (run block 150)).mpr
  refine ⟨b150,?_⟩
  apply (@Bool.and_eq_true_iff (block 149) (run block 149)).mpr
  refine ⟨b149,?_⟩
  apply (@Bool.and_eq_true_iff (block 148) (run block 148)).mpr
  refine ⟨b148,?_⟩
  apply (@Bool.and_eq_true_iff (block 147) (run block 147)).mpr
  refine ⟨b147,?_⟩
  apply (@Bool.and_eq_true_iff (block 146) (run block 146)).mpr
  refine ⟨b146,?_⟩
  apply (@Bool.and_eq_true_iff (block 145) (run block 145)).mpr
  refine ⟨b145,?_⟩
  apply (@Bool.and_eq_true_iff (block 144) (run block 144)).mpr
  refine ⟨b144,?_⟩
  apply (@Bool.and_eq_true_iff (block 143) (run block 143)).mpr
  refine ⟨b143,?_⟩
  apply (@Bool.and_eq_true_iff (block 142) (run block 142)).mpr
  refine ⟨b142,?_⟩
  apply (@Bool.and_eq_true_iff (block 141) (run block 141)).mpr
  refine ⟨b141,?_⟩
  apply (@Bool.and_eq_true_iff (block 140) (run block 140)).mpr
  refine ⟨b140,?_⟩
  apply (@Bool.and_eq_true_iff (block 139) (run block 139)).mpr
  refine ⟨b139,?_⟩
  apply (@Bool.and_eq_true_iff (block 138) (run block 138)).mpr
  refine ⟨b138,?_⟩
  apply (@Bool.and_eq_true_iff (block 137) (run block 137)).mpr
  refine ⟨b137,?_⟩
  apply (@Bool.and_eq_true_iff (block 136) (run block 136)).mpr
  refine ⟨b136,?_⟩
  apply (@Bool.and_eq_true_iff (block 135) (run block 135)).mpr
  refine ⟨b135,?_⟩
  apply (@Bool.and_eq_true_iff (block 134) (run block 134)).mpr
  refine ⟨b134,?_⟩
  apply (@Bool.and_eq_true_iff (block 133) (run block 133)).mpr
  refine ⟨b133,?_⟩
  apply (@Bool.and_eq_true_iff (block 132) (run block 132)).mpr
  refine ⟨b132,?_⟩
  apply (@Bool.and_eq_true_iff (block 131) (run block 131)).mpr
  refine ⟨b131,?_⟩
  apply (@Bool.and_eq_true_iff (block 130) (run block 130)).mpr
  refine ⟨b130,?_⟩
  apply (@Bool.and_eq_true_iff (block 129) (run block 129)).mpr
  refine ⟨b129,?_⟩
  apply (@Bool.and_eq_true_iff (block 128) (run block 128)).mpr
  refine ⟨b128,?_⟩
  apply (@Bool.and_eq_true_iff (block 127) (run block 127)).mpr
  refine ⟨b127,?_⟩
  apply (@Bool.and_eq_true_iff (block 126) (run block 126)).mpr
  refine ⟨b126,?_⟩
  apply (@Bool.and_eq_true_iff (block 125) (run block 125)).mpr
  refine ⟨b125,?_⟩
  apply (@Bool.and_eq_true_iff (block 124) (run block 124)).mpr
  refine ⟨b124,?_⟩
  apply (@Bool.and_eq_true_iff (block 123) (run block 123)).mpr
  refine ⟨b123,?_⟩
  apply (@Bool.and_eq_true_iff (block 122) (run block 122)).mpr
  refine ⟨b122,?_⟩
  apply (@Bool.and_eq_true_iff (block 121) (run block 121)).mpr
  refine ⟨b121,?_⟩
  apply (@Bool.and_eq_true_iff (block 120) (run block 120)).mpr
  refine ⟨b120,?_⟩
  apply (@Bool.and_eq_true_iff (block 119) (run block 119)).mpr
  refine ⟨b119,?_⟩
  apply (@Bool.and_eq_true_iff (block 118) (run block 118)).mpr
  refine ⟨b118,?_⟩
  apply (@Bool.and_eq_true_iff (block 117) (run block 117)).mpr
  refine ⟨b117,?_⟩
  apply (@Bool.and_eq_true_iff (block 116) (run block 116)).mpr
  refine ⟨b116,?_⟩
  apply (@Bool.and_eq_true_iff (block 115) (run block 115)).mpr
  refine ⟨b115,?_⟩
  apply (@Bool.and_eq_true_iff (block 114) (run block 114)).mpr
  refine ⟨b114,?_⟩
  apply (@Bool.and_eq_true_iff (block 113) (run block 113)).mpr
  refine ⟨b113,?_⟩
  apply (@Bool.and_eq_true_iff (block 112) (run block 112)).mpr
  refine ⟨b112,?_⟩
  apply (@Bool.and_eq_true_iff (block 111) (run block 111)).mpr
  refine ⟨b111,?_⟩
  apply (@Bool.and_eq_true_iff (block 110) (run block 110)).mpr
  refine ⟨b110,?_⟩
  apply (@Bool.and_eq_true_iff (block 109) (run block 109)).mpr
  refine ⟨b109,?_⟩
  apply (@Bool.and_eq_true_iff (block 108) (run block 108)).mpr
  refine ⟨b108,?_⟩
  apply (@Bool.and_eq_true_iff (block 107) (run block 107)).mpr
  refine ⟨b107,?_⟩
  apply (@Bool.and_eq_true_iff (block 106) (run block 106)).mpr
  refine ⟨b106,?_⟩
  apply (@Bool.and_eq_true_iff (block 105) (run block 105)).mpr
  refine ⟨b105,?_⟩
  apply (@Bool.and_eq_true_iff (block 104) (run block 104)).mpr
  refine ⟨b104,?_⟩
  apply (@Bool.and_eq_true_iff (block 103) (run block 103)).mpr
  refine ⟨b103,?_⟩
  apply (@Bool.and_eq_true_iff (block 102) (run block 102)).mpr
  refine ⟨b102,?_⟩
  apply (@Bool.and_eq_true_iff (block 101) (run block 101)).mpr
  refine ⟨b101,?_⟩
  apply (@Bool.and_eq_true_iff (block 100) (run block 100)).mpr
  refine ⟨b100,?_⟩
  apply (@Bool.and_eq_true_iff (block 99) (run block 99)).mpr
  refine ⟨b99,?_⟩
  apply (@Bool.and_eq_true_iff (block 98) (run block 98)).mpr
  refine ⟨b98,?_⟩
  apply (@Bool.and_eq_true_iff (block 97) (run block 97)).mpr
  refine ⟨b97,?_⟩
  apply (@Bool.and_eq_true_iff (block 96) (run block 96)).mpr
  refine ⟨b96,?_⟩
  apply (@Bool.and_eq_true_iff (block 95) (run block 95)).mpr
  refine ⟨b95,?_⟩
  apply (@Bool.and_eq_true_iff (block 94) (run block 94)).mpr
  refine ⟨b94,?_⟩
  apply (@Bool.and_eq_true_iff (block 93) (run block 93)).mpr
  refine ⟨b93,?_⟩
  apply (@Bool.and_eq_true_iff (block 92) (run block 92)).mpr
  refine ⟨b92,?_⟩
  apply (@Bool.and_eq_true_iff (block 91) (run block 91)).mpr
  refine ⟨b91,?_⟩
  apply (@Bool.and_eq_true_iff (block 90) (run block 90)).mpr
  refine ⟨b90,?_⟩
  apply (@Bool.and_eq_true_iff (block 89) (run block 89)).mpr
  refine ⟨b89,?_⟩
  apply (@Bool.and_eq_true_iff (block 88) (run block 88)).mpr
  refine ⟨b88,?_⟩
  apply (@Bool.and_eq_true_iff (block 87) (run block 87)).mpr
  refine ⟨b87,?_⟩
  apply (@Bool.and_eq_true_iff (block 86) (run block 86)).mpr
  refine ⟨b86,?_⟩
  apply (@Bool.and_eq_true_iff (block 85) (run block 85)).mpr
  refine ⟨b85,?_⟩
  apply (@Bool.and_eq_true_iff (block 84) (run block 84)).mpr
  refine ⟨b84,?_⟩
  apply (@Bool.and_eq_true_iff (block 83) (run block 83)).mpr
  refine ⟨b83,?_⟩
  apply (@Bool.and_eq_true_iff (block 82) (run block 82)).mpr
  refine ⟨b82,?_⟩
  apply (@Bool.and_eq_true_iff (block 81) (run block 81)).mpr
  refine ⟨b81,?_⟩
  apply (@Bool.and_eq_true_iff (block 80) (run block 80)).mpr
  refine ⟨b80,?_⟩
  apply (@Bool.and_eq_true_iff (block 79) (run block 79)).mpr
  refine ⟨b79,?_⟩
  apply (@Bool.and_eq_true_iff (block 78) (run block 78)).mpr
  refine ⟨b78,?_⟩
  apply (@Bool.and_eq_true_iff (block 77) (run block 77)).mpr
  refine ⟨b77,?_⟩
  apply (@Bool.and_eq_true_iff (block 76) (run block 76)).mpr
  refine ⟨b76,?_⟩
  apply (@Bool.and_eq_true_iff (block 75) (run block 75)).mpr
  refine ⟨b75,?_⟩
  apply (@Bool.and_eq_true_iff (block 74) (run block 74)).mpr
  refine ⟨b74,?_⟩
  apply (@Bool.and_eq_true_iff (block 73) (run block 73)).mpr
  refine ⟨b73,?_⟩
  apply (@Bool.and_eq_true_iff (block 72) (run block 72)).mpr
  refine ⟨b72,?_⟩
  apply (@Bool.and_eq_true_iff (block 71) (run block 71)).mpr
  refine ⟨b71,?_⟩
  apply (@Bool.and_eq_true_iff (block 70) (run block 70)).mpr
  refine ⟨b70,?_⟩
  apply (@Bool.and_eq_true_iff (block 69) (run block 69)).mpr
  refine ⟨b69,?_⟩
  apply (@Bool.and_eq_true_iff (block 68) (run block 68)).mpr
  refine ⟨b68,?_⟩
  apply (@Bool.and_eq_true_iff (block 67) (run block 67)).mpr
  refine ⟨b67,?_⟩
  apply (@Bool.and_eq_true_iff (block 66) (run block 66)).mpr
  refine ⟨b66,?_⟩
  apply (@Bool.and_eq_true_iff (block 65) (run block 65)).mpr
  refine ⟨b65,?_⟩
  apply (@Bool.and_eq_true_iff (block 64) (run block 64)).mpr
  refine ⟨b64,?_⟩
  apply (@Bool.and_eq_true_iff (block 63) (run block 63)).mpr
  refine ⟨b63,?_⟩
  apply (@Bool.and_eq_true_iff (block 62) (run block 62)).mpr
  refine ⟨b62,?_⟩
  apply (@Bool.and_eq_true_iff (block 61) (run block 61)).mpr
  refine ⟨b61,?_⟩
  apply (@Bool.and_eq_true_iff (block 60) (run block 60)).mpr
  refine ⟨b60,?_⟩
  apply (@Bool.and_eq_true_iff (block 59) (run block 59)).mpr
  refine ⟨b59,?_⟩
  apply (@Bool.and_eq_true_iff (block 58) (run block 58)).mpr
  refine ⟨b58,?_⟩
  apply (@Bool.and_eq_true_iff (block 57) (run block 57)).mpr
  refine ⟨b57,?_⟩
  apply (@Bool.and_eq_true_iff (block 56) (run block 56)).mpr
  refine ⟨b56,?_⟩
  apply (@Bool.and_eq_true_iff (block 55) (run block 55)).mpr
  refine ⟨b55,?_⟩
  apply (@Bool.and_eq_true_iff (block 54) (run block 54)).mpr
  refine ⟨b54,?_⟩
  apply (@Bool.and_eq_true_iff (block 53) (run block 53)).mpr
  refine ⟨b53,?_⟩
  apply (@Bool.and_eq_true_iff (block 52) (run block 52)).mpr
  refine ⟨b52,?_⟩
  apply (@Bool.and_eq_true_iff (block 51) (run block 51)).mpr
  refine ⟨b51,?_⟩
  apply (@Bool.and_eq_true_iff (block 50) (run block 50)).mpr
  refine ⟨b50,?_⟩
  apply (@Bool.and_eq_true_iff (block 49) (run block 49)).mpr
  refine ⟨b49,?_⟩
  apply (@Bool.and_eq_true_iff (block 48) (run block 48)).mpr
  refine ⟨b48,?_⟩
  apply (@Bool.and_eq_true_iff (block 47) (run block 47)).mpr
  refine ⟨b47,?_⟩
  apply (@Bool.and_eq_true_iff (block 46) (run block 46)).mpr
  refine ⟨b46,?_⟩
  apply (@Bool.and_eq_true_iff (block 45) (run block 45)).mpr
  refine ⟨b45,?_⟩
  apply (@Bool.and_eq_true_iff (block 44) (run block 44)).mpr
  refine ⟨b44,?_⟩
  apply (@Bool.and_eq_true_iff (block 43) (run block 43)).mpr
  refine ⟨b43,?_⟩
  apply (@Bool.and_eq_true_iff (block 42) (run block 42)).mpr
  refine ⟨b42,?_⟩
  apply (@Bool.and_eq_true_iff (block 41) (run block 41)).mpr
  refine ⟨b41,?_⟩
  apply (@Bool.and_eq_true_iff (block 40) (run block 40)).mpr
  refine ⟨b40,?_⟩
  apply (@Bool.and_eq_true_iff (block 39) (run block 39)).mpr
  refine ⟨b39,?_⟩
  apply (@Bool.and_eq_true_iff (block 38) (run block 38)).mpr
  refine ⟨b38,?_⟩
  apply (@Bool.and_eq_true_iff (block 37) (run block 37)).mpr
  refine ⟨b37,?_⟩
  apply (@Bool.and_eq_true_iff (block 36) (run block 36)).mpr
  refine ⟨b36,?_⟩
  apply (@Bool.and_eq_true_iff (block 35) (run block 35)).mpr
  refine ⟨b35,?_⟩
  apply (@Bool.and_eq_true_iff (block 34) (run block 34)).mpr
  refine ⟨b34,?_⟩
  apply (@Bool.and_eq_true_iff (block 33) (run block 33)).mpr
  refine ⟨b33,?_⟩
  apply (@Bool.and_eq_true_iff (block 32) (run block 32)).mpr
  refine ⟨b32,?_⟩
  apply (@Bool.and_eq_true_iff (block 31) (run block 31)).mpr
  refine ⟨b31,?_⟩
  apply (@Bool.and_eq_true_iff (block 30) (run block 30)).mpr
  refine ⟨b30,?_⟩
  apply (@Bool.and_eq_true_iff (block 29) (run block 29)).mpr
  refine ⟨b29,?_⟩
  apply (@Bool.and_eq_true_iff (block 28) (run block 28)).mpr
  refine ⟨b28,?_⟩
  apply (@Bool.and_eq_true_iff (block 27) (run block 27)).mpr
  refine ⟨b27,?_⟩
  apply (@Bool.and_eq_true_iff (block 26) (run block 26)).mpr
  refine ⟨b26,?_⟩
  apply (@Bool.and_eq_true_iff (block 25) (run block 25)).mpr
  refine ⟨b25,?_⟩
  apply (@Bool.and_eq_true_iff (block 24) (run block 24)).mpr
  refine ⟨b24,?_⟩
  apply (@Bool.and_eq_true_iff (block 23) (run block 23)).mpr
  refine ⟨b23,?_⟩
  apply (@Bool.and_eq_true_iff (block 22) (run block 22)).mpr
  refine ⟨b22,?_⟩
  apply (@Bool.and_eq_true_iff (block 21) (run block 21)).mpr
  refine ⟨b21,?_⟩
  apply (@Bool.and_eq_true_iff (block 20) (run block 20)).mpr
  refine ⟨b20,?_⟩
  apply (@Bool.and_eq_true_iff (block 19) (run block 19)).mpr
  refine ⟨b19,?_⟩
  apply (@Bool.and_eq_true_iff (block 18) (run block 18)).mpr
  refine ⟨b18,?_⟩
  apply (@Bool.and_eq_true_iff (block 17) (run block 17)).mpr
  refine ⟨b17,?_⟩
  apply (@Bool.and_eq_true_iff (block 16) (run block 16)).mpr
  refine ⟨b16,?_⟩
  apply (@Bool.and_eq_true_iff (block 15) (run block 15)).mpr
  refine ⟨b15,?_⟩
  apply (@Bool.and_eq_true_iff (block 14) (run block 14)).mpr
  refine ⟨b14,?_⟩
  apply (@Bool.and_eq_true_iff (block 13) (run block 13)).mpr
  refine ⟨b13,?_⟩
  apply (@Bool.and_eq_true_iff (block 12) (run block 12)).mpr
  refine ⟨b12,?_⟩
  apply (@Bool.and_eq_true_iff (block 11) (run block 11)).mpr
  refine ⟨b11,?_⟩
  apply (@Bool.and_eq_true_iff (block 10) (run block 10)).mpr
  refine ⟨b10,?_⟩
  apply (@Bool.and_eq_true_iff (block 9) (run block 9)).mpr
  refine ⟨b9,?_⟩
  apply (@Bool.and_eq_true_iff (block 8) (run block 8)).mpr
  refine ⟨b8,?_⟩
  apply (@Bool.and_eq_true_iff (block 7) (run block 7)).mpr
  refine ⟨b7,?_⟩
  apply (@Bool.and_eq_true_iff (block 6) (run block 6)).mpr
  refine ⟨b6,?_⟩
  apply (@Bool.and_eq_true_iff (block 5) (run block 5)).mpr
  refine ⟨b5,?_⟩
  apply (@Bool.and_eq_true_iff (block 4) (run block 4)).mpr
  refine ⟨b4,?_⟩
  apply (@Bool.and_eq_true_iff (block 3) (run block 3)).mpr
  refine ⟨b3,?_⟩
  apply (@Bool.and_eq_true_iff (block 2) (run block 2)).mpr
  refine ⟨b2,?_⟩
  apply (@Bool.and_eq_true_iff (block 1) (run block 1)).mpr
  refine ⟨b1,?_⟩
  apply (@Bool.and_eq_true_iff (block 0) (run block 0)).mpr
  refine ⟨b0,?_⟩
  rfl
theorem checked_matrices (t : Fin 2256) : checkMatrix t = true := by
  have group := run_get (i := t.val/8) allBlocks (by omega)
  have cell := run_get (i := t.val%8) group (by omega)
  have eq : 8*(t.val/8)+t.val%8 = t.val := by omega
  simpa [eq] using cell

#print axioms checked_matrices
end Erdos23Spoke18
