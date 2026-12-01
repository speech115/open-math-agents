import Residual18NineHoles
namespace Erdos23Leaf18
open Erdos23Puncture21 (run run_get)
private def pairBlock (q : Nat) := run (fun i => checkParent (Fin.ofNat 1176 (2*q+i))) 2
private def groupBlock (q : Nat) := run (fun i => pairBlock (16*q+i)) 16
private theorem gather16 (f : Nat → Bool) (h0 : f 0 = true)
    (h1 : f 1 = true)
    (h2 : f 2 = true)
    (h3 : f 3 = true)
    (h4 : f 4 = true)
    (h5 : f 5 = true)
    (h6 : f 6 = true)
    (h7 : f 7 = true)
    (h8 : f 8 = true)
    (h9 : f 9 = true)
    (h10 : f 10 = true)
    (h11 : f 11 = true)
    (h12 : f 12 = true)
    (h13 : f 13 = true)
    (h14 : f 14 = true)
    (h15 : f 15 = true) : run f 16 = true := by
  simp only [run,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,Bool.and_self]

private theorem gather50 (f : Nat → Bool) (h0 : f 0 = true)
    (h1 : f 1 = true)
    (h2 : f 2 = true)
    (h3 : f 3 = true)
    (h4 : f 4 = true)
    (h5 : f 5 = true)
    (h6 : f 6 = true)
    (h7 : f 7 = true)
    (h8 : f 8 = true)
    (h9 : f 9 = true)
    (h10 : f 10 = true)
    (h11 : f 11 = true)
    (h12 : f 12 = true)
    (h13 : f 13 = true)
    (h14 : f 14 = true)
    (h15 : f 15 = true)
    (h16 : f 16 = true)
    (h17 : f 17 = true)
    (h18 : f 18 = true)
    (h19 : f 19 = true)
    (h20 : f 20 = true)
    (h21 : f 21 = true)
    (h22 : f 22 = true)
    (h23 : f 23 = true)
    (h24 : f 24 = true)
    (h25 : f 25 = true)
    (h26 : f 26 = true)
    (h27 : f 27 = true)
    (h28 : f 28 = true)
    (h29 : f 29 = true)
    (h30 : f 30 = true)
    (h31 : f 31 = true)
    (h32 : f 32 = true)
    (h33 : f 33 = true)
    (h34 : f 34 = true)
    (h35 : f 35 = true)
    (h36 : f 36 = true)
    (h37 : f 37 = true)
    (h38 : f 38 = true)
    (h39 : f 39 = true)
    (h40 : f 40 = true)
    (h41 : f 41 = true)
    (h42 : f 42 = true)
    (h43 : f 43 = true)
    (h44 : f 44 = true)
    (h45 : f 45 = true)
    (h46 : f 46 = true)
    (h47 : f 47 = true)
    (h48 : f 48 = true)
    (h49 : f 49 = true) : run f 50 = true := by
  simp only [run,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,Bool.and_self]

private theorem b0 : pairBlock 0 = true := by decide +kernel
private theorem b1 : pairBlock 1 = true := by decide +kernel
private theorem b2 : pairBlock 2 = true := by decide +kernel
private theorem b3 : pairBlock 3 = true := by decide +kernel
private theorem b4 : pairBlock 4 = true := by decide +kernel
private theorem b5 : pairBlock 5 = true := by decide +kernel
private theorem b6 : pairBlock 6 = true := by decide +kernel
private theorem b7 : pairBlock 7 = true := by decide +kernel
private theorem b8 : pairBlock 8 = true := by decide +kernel
private theorem b9 : pairBlock 9 = true := by decide +kernel
private theorem b10 : pairBlock 10 = true := by decide +kernel
private theorem b11 : pairBlock 11 = true := by decide +kernel
private theorem b12 : pairBlock 12 = true := by decide +kernel
private theorem b13 : pairBlock 13 = true := by decide +kernel
private theorem b14 : pairBlock 14 = true := by decide +kernel
private theorem b15 : pairBlock 15 = true := by decide +kernel
private theorem g0 : groupBlock 0 = true :=
  gather16 (fun i => pairBlock (0+i)) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
private theorem b16 : pairBlock 16 = true := by decide +kernel
private theorem b17 : pairBlock 17 = true := by decide +kernel
private theorem b18 : pairBlock 18 = true := by decide +kernel
private theorem b19 : pairBlock 19 = true := by decide +kernel
private theorem b20 : pairBlock 20 = true := by decide +kernel
private theorem b21 : pairBlock 21 = true := by decide +kernel
private theorem b22 : pairBlock 22 = true := by decide +kernel
private theorem b23 : pairBlock 23 = true := by decide +kernel
private theorem b24 : pairBlock 24 = true := by decide +kernel
private theorem b25 : pairBlock 25 = true := by decide +kernel
private theorem b26 : pairBlock 26 = true := by decide +kernel
private theorem b27 : pairBlock 27 = true := by decide +kernel
private theorem b28 : pairBlock 28 = true := by decide +kernel
private theorem b29 : pairBlock 29 = true := by decide +kernel
private theorem b30 : pairBlock 30 = true := by decide +kernel
private theorem b31 : pairBlock 31 = true := by decide +kernel
private theorem g1 : groupBlock 1 = true :=
  gather16 (fun i => pairBlock (16+i)) b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
private theorem b32 : pairBlock 32 = true := by decide +kernel
private theorem b33 : pairBlock 33 = true := by decide +kernel
private theorem b34 : pairBlock 34 = true := by decide +kernel
private theorem b35 : pairBlock 35 = true := by decide +kernel
private theorem b36 : pairBlock 36 = true := by decide +kernel
private theorem b37 : pairBlock 37 = true := by decide +kernel
private theorem b38 : pairBlock 38 = true := by decide +kernel
private theorem b39 : pairBlock 39 = true := by decide +kernel
private theorem b40 : pairBlock 40 = true := by decide +kernel
private theorem b41 : pairBlock 41 = true := by decide +kernel
private theorem b42 : pairBlock 42 = true := by decide +kernel
private theorem b43 : pairBlock 43 = true := by decide +kernel
private theorem b44 : pairBlock 44 = true := by decide +kernel
private theorem b45 : pairBlock 45 = true := by decide +kernel
private theorem b46 : pairBlock 46 = true := by decide +kernel
private theorem b47 : pairBlock 47 = true := by decide +kernel
private theorem g2 : groupBlock 2 = true :=
  gather16 (fun i => pairBlock (32+i)) b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47
private theorem b48 : pairBlock 48 = true := by decide +kernel
private theorem b49 : pairBlock 49 = true := by decide +kernel
private theorem b50 : pairBlock 50 = true := by decide +kernel
private theorem b51 : pairBlock 51 = true := by decide +kernel
private theorem b52 : pairBlock 52 = true := by decide +kernel
private theorem b53 : pairBlock 53 = true := by decide +kernel
private theorem b54 : pairBlock 54 = true := by decide +kernel
private theorem b55 : pairBlock 55 = true := by decide +kernel
private theorem b56 : pairBlock 56 = true := by decide +kernel
private theorem b57 : pairBlock 57 = true := by decide +kernel
private theorem b58 : pairBlock 58 = true := by decide +kernel
private theorem b59 : pairBlock 59 = true := by decide +kernel
private theorem b60 : pairBlock 60 = true := by decide +kernel
private theorem b61 : pairBlock 61 = true := by decide +kernel
private theorem b62 : pairBlock 62 = true := by decide +kernel
private theorem b63 : pairBlock 63 = true := by decide +kernel
private theorem g3 : groupBlock 3 = true :=
  gather16 (fun i => pairBlock (48+i)) b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63
private theorem b64 : pairBlock 64 = true := by decide +kernel
private theorem b65 : pairBlock 65 = true := by decide +kernel
private theorem b66 : pairBlock 66 = true := by decide +kernel
private theorem b67 : pairBlock 67 = true := by decide +kernel
private theorem b68 : pairBlock 68 = true := by decide +kernel
private theorem b69 : pairBlock 69 = true := by decide +kernel
private theorem b70 : pairBlock 70 = true := by decide +kernel
private theorem b71 : pairBlock 71 = true := by decide +kernel
private theorem b72 : pairBlock 72 = true := by decide +kernel
private theorem b73 : pairBlock 73 = true := by decide +kernel
private theorem b74 : pairBlock 74 = true := by decide +kernel
private theorem b75 : pairBlock 75 = true := by decide +kernel
private theorem b76 : pairBlock 76 = true := by decide +kernel
private theorem b77 : pairBlock 77 = true := by decide +kernel
private theorem b78 : pairBlock 78 = true := by decide +kernel
private theorem b79 : pairBlock 79 = true := by decide +kernel
private theorem g4 : groupBlock 4 = true :=
  gather16 (fun i => pairBlock (64+i)) b64 b65 b66 b67 b68 b69 b70 b71 b72 b73 b74 b75 b76 b77 b78 b79
private theorem b80 : pairBlock 80 = true := by decide +kernel
private theorem b81 : pairBlock 81 = true := by decide +kernel
private theorem b82 : pairBlock 82 = true := by decide +kernel
private theorem b83 : pairBlock 83 = true := by decide +kernel
private theorem b84 : pairBlock 84 = true := by decide +kernel
private theorem b85 : pairBlock 85 = true := by decide +kernel
private theorem b86 : pairBlock 86 = true := by decide +kernel
private theorem b87 : pairBlock 87 = true := by decide +kernel
private theorem b88 : pairBlock 88 = true := by decide +kernel
private theorem b89 : pairBlock 89 = true := by decide +kernel
private theorem b90 : pairBlock 90 = true := by decide +kernel
private theorem b91 : pairBlock 91 = true := by decide +kernel
private theorem b92 : pairBlock 92 = true := by decide +kernel
private theorem b93 : pairBlock 93 = true := by decide +kernel
private theorem b94 : pairBlock 94 = true := by decide +kernel
private theorem b95 : pairBlock 95 = true := by decide +kernel
private theorem g5 : groupBlock 5 = true :=
  gather16 (fun i => pairBlock (80+i)) b80 b81 b82 b83 b84 b85 b86 b87 b88 b89 b90 b91 b92 b93 b94 b95
private theorem b96 : pairBlock 96 = true := by decide +kernel
private theorem b97 : pairBlock 97 = true := by decide +kernel
private theorem b98 : pairBlock 98 = true := by decide +kernel
private theorem b99 : pairBlock 99 = true := by decide +kernel
private theorem b100 : pairBlock 100 = true := by decide +kernel
private theorem b101 : pairBlock 101 = true := by decide +kernel
private theorem b102 : pairBlock 102 = true := by decide +kernel
private theorem b103 : pairBlock 103 = true := by decide +kernel
private theorem b104 : pairBlock 104 = true := by decide +kernel
private theorem b105 : pairBlock 105 = true := by decide +kernel
private theorem b106 : pairBlock 106 = true := by decide +kernel
private theorem b107 : pairBlock 107 = true := by decide +kernel
private theorem b108 : pairBlock 108 = true := by decide +kernel
private theorem b109 : pairBlock 109 = true := by decide +kernel
private theorem b110 : pairBlock 110 = true := by decide +kernel
private theorem b111 : pairBlock 111 = true := by decide +kernel
private theorem g6 : groupBlock 6 = true :=
  gather16 (fun i => pairBlock (96+i)) b96 b97 b98 b99 b100 b101 b102 b103 b104 b105 b106 b107 b108 b109 b110 b111
private theorem b112 : pairBlock 112 = true := by decide +kernel
private theorem b113 : pairBlock 113 = true := by decide +kernel
private theorem b114 : pairBlock 114 = true := by decide +kernel
private theorem b115 : pairBlock 115 = true := by decide +kernel
private theorem b116 : pairBlock 116 = true := by decide +kernel
private theorem b117 : pairBlock 117 = true := by decide +kernel
private theorem b118 : pairBlock 118 = true := by decide +kernel
private theorem b119 : pairBlock 119 = true := by decide +kernel
private theorem b120 : pairBlock 120 = true := by decide +kernel
private theorem b121 : pairBlock 121 = true := by decide +kernel
private theorem b122 : pairBlock 122 = true := by decide +kernel
private theorem b123 : pairBlock 123 = true := by decide +kernel
private theorem b124 : pairBlock 124 = true := by decide +kernel
private theorem b125 : pairBlock 125 = true := by decide +kernel
private theorem b126 : pairBlock 126 = true := by decide +kernel
private theorem b127 : pairBlock 127 = true := by decide +kernel
private theorem g7 : groupBlock 7 = true :=
  gather16 (fun i => pairBlock (112+i)) b112 b113 b114 b115 b116 b117 b118 b119 b120 b121 b122 b123 b124 b125 b126 b127
private theorem b128 : pairBlock 128 = true := by decide +kernel
private theorem b129 : pairBlock 129 = true := by decide +kernel
private theorem b130 : pairBlock 130 = true := by decide +kernel
private theorem b131 : pairBlock 131 = true := by decide +kernel
private theorem b132 : pairBlock 132 = true := by decide +kernel
private theorem b133 : pairBlock 133 = true := by decide +kernel
private theorem b134 : pairBlock 134 = true := by decide +kernel
private theorem b135 : pairBlock 135 = true := by decide +kernel
private theorem b136 : pairBlock 136 = true := by decide +kernel
private theorem b137 : pairBlock 137 = true := by decide +kernel
private theorem b138 : pairBlock 138 = true := by decide +kernel
private theorem b139 : pairBlock 139 = true := by decide +kernel
private theorem b140 : pairBlock 140 = true := by decide +kernel
private theorem b141 : pairBlock 141 = true := by decide +kernel
private theorem b142 : pairBlock 142 = true := by decide +kernel
private theorem b143 : pairBlock 143 = true := by decide +kernel
private theorem g8 : groupBlock 8 = true :=
  gather16 (fun i => pairBlock (128+i)) b128 b129 b130 b131 b132 b133 b134 b135 b136 b137 b138 b139 b140 b141 b142 b143
private theorem b144 : pairBlock 144 = true := by decide +kernel
private theorem b145 : pairBlock 145 = true := by decide +kernel
private theorem b146 : pairBlock 146 = true := by decide +kernel
private theorem b147 : pairBlock 147 = true := by decide +kernel
private theorem b148 : pairBlock 148 = true := by decide +kernel
private theorem b149 : pairBlock 149 = true := by decide +kernel
private theorem b150 : pairBlock 150 = true := by decide +kernel
private theorem b151 : pairBlock 151 = true := by decide +kernel
private theorem b152 : pairBlock 152 = true := by decide +kernel
private theorem b153 : pairBlock 153 = true := by decide +kernel
private theorem b154 : pairBlock 154 = true := by decide +kernel
private theorem b155 : pairBlock 155 = true := by decide +kernel
private theorem b156 : pairBlock 156 = true := by decide +kernel
private theorem b157 : pairBlock 157 = true := by decide +kernel
private theorem b158 : pairBlock 158 = true := by decide +kernel
private theorem b159 : pairBlock 159 = true := by decide +kernel
private theorem g9 : groupBlock 9 = true :=
  gather16 (fun i => pairBlock (144+i)) b144 b145 b146 b147 b148 b149 b150 b151 b152 b153 b154 b155 b156 b157 b158 b159
private theorem b160 : pairBlock 160 = true := by decide +kernel
private theorem b161 : pairBlock 161 = true := by decide +kernel
private theorem b162 : pairBlock 162 = true := by decide +kernel
private theorem b163 : pairBlock 163 = true := by decide +kernel
private theorem b164 : pairBlock 164 = true := by decide +kernel
private theorem b165 : pairBlock 165 = true := by decide +kernel
private theorem b166 : pairBlock 166 = true := by decide +kernel
private theorem b167 : pairBlock 167 = true := by decide +kernel
private theorem b168 : pairBlock 168 = true := by decide +kernel
private theorem b169 : pairBlock 169 = true := by decide +kernel
private theorem b170 : pairBlock 170 = true := by decide +kernel
private theorem b171 : pairBlock 171 = true := by decide +kernel
private theorem b172 : pairBlock 172 = true := by decide +kernel
private theorem b173 : pairBlock 173 = true := by decide +kernel
private theorem b174 : pairBlock 174 = true := by decide +kernel
private theorem b175 : pairBlock 175 = true := by decide +kernel
private theorem g10 : groupBlock 10 = true :=
  gather16 (fun i => pairBlock (160+i)) b160 b161 b162 b163 b164 b165 b166 b167 b168 b169 b170 b171 b172 b173 b174 b175
private theorem b176 : pairBlock 176 = true := by decide +kernel
private theorem b177 : pairBlock 177 = true := by decide +kernel
private theorem b178 : pairBlock 178 = true := by decide +kernel
private theorem b179 : pairBlock 179 = true := by decide +kernel
private theorem b180 : pairBlock 180 = true := by decide +kernel
private theorem b181 : pairBlock 181 = true := by decide +kernel
private theorem b182 : pairBlock 182 = true := by decide +kernel
private theorem b183 : pairBlock 183 = true := by decide +kernel
private theorem b184 : pairBlock 184 = true := by decide +kernel
private theorem b185 : pairBlock 185 = true := by decide +kernel
private theorem b186 : pairBlock 186 = true := by decide +kernel
private theorem b187 : pairBlock 187 = true := by decide +kernel
private theorem b188 : pairBlock 188 = true := by decide +kernel
private theorem b189 : pairBlock 189 = true := by decide +kernel
private theorem b190 : pairBlock 190 = true := by decide +kernel
private theorem b191 : pairBlock 191 = true := by decide +kernel
private theorem g11 : groupBlock 11 = true :=
  gather16 (fun i => pairBlock (176+i)) b176 b177 b178 b179 b180 b181 b182 b183 b184 b185 b186 b187 b188 b189 b190 b191
private theorem b192 : pairBlock 192 = true := by decide +kernel
private theorem b193 : pairBlock 193 = true := by decide +kernel
private theorem b194 : pairBlock 194 = true := by decide +kernel
private theorem b195 : pairBlock 195 = true := by decide +kernel
private theorem b196 : pairBlock 196 = true := by decide +kernel
private theorem b197 : pairBlock 197 = true := by decide +kernel
private theorem b198 : pairBlock 198 = true := by decide +kernel
private theorem b199 : pairBlock 199 = true := by decide +kernel
private theorem b200 : pairBlock 200 = true := by decide +kernel
private theorem b201 : pairBlock 201 = true := by decide +kernel
private theorem b202 : pairBlock 202 = true := by decide +kernel
private theorem b203 : pairBlock 203 = true := by decide +kernel
private theorem b204 : pairBlock 204 = true := by decide +kernel
private theorem b205 : pairBlock 205 = true := by decide +kernel
private theorem b206 : pairBlock 206 = true := by decide +kernel
private theorem b207 : pairBlock 207 = true := by decide +kernel
private theorem g12 : groupBlock 12 = true :=
  gather16 (fun i => pairBlock (192+i)) b192 b193 b194 b195 b196 b197 b198 b199 b200 b201 b202 b203 b204 b205 b206 b207
private theorem b208 : pairBlock 208 = true := by decide +kernel
private theorem b209 : pairBlock 209 = true := by decide +kernel
private theorem b210 : pairBlock 210 = true := by decide +kernel
private theorem b211 : pairBlock 211 = true := by decide +kernel
private theorem b212 : pairBlock 212 = true := by decide +kernel
private theorem b213 : pairBlock 213 = true := by decide +kernel
private theorem b214 : pairBlock 214 = true := by decide +kernel
private theorem b215 : pairBlock 215 = true := by decide +kernel
private theorem b216 : pairBlock 216 = true := by decide +kernel
private theorem b217 : pairBlock 217 = true := by decide +kernel
private theorem b218 : pairBlock 218 = true := by decide +kernel
private theorem b219 : pairBlock 219 = true := by decide +kernel
private theorem b220 : pairBlock 220 = true := by decide +kernel
private theorem b221 : pairBlock 221 = true := by decide +kernel
private theorem b222 : pairBlock 222 = true := by decide +kernel
private theorem b223 : pairBlock 223 = true := by decide +kernel
private theorem g13 : groupBlock 13 = true :=
  gather16 (fun i => pairBlock (208+i)) b208 b209 b210 b211 b212 b213 b214 b215 b216 b217 b218 b219 b220 b221 b222 b223
private theorem b224 : pairBlock 224 = true := by decide +kernel
private theorem b225 : pairBlock 225 = true := by decide +kernel
private theorem b226 : pairBlock 226 = true := by decide +kernel
private theorem b227 : pairBlock 227 = true := by decide +kernel
private theorem b228 : pairBlock 228 = true := by decide +kernel
private theorem b229 : pairBlock 229 = true := by decide +kernel
private theorem b230 : pairBlock 230 = true := by decide +kernel
private theorem b231 : pairBlock 231 = true := by decide +kernel
private theorem b232 : pairBlock 232 = true := by decide +kernel
private theorem b233 : pairBlock 233 = true := by decide +kernel
private theorem b234 : pairBlock 234 = true := by decide +kernel
private theorem b235 : pairBlock 235 = true := by decide +kernel
private theorem b236 : pairBlock 236 = true := by decide +kernel
private theorem b237 : pairBlock 237 = true := by decide +kernel
private theorem b238 : pairBlock 238 = true := by decide +kernel
private theorem b239 : pairBlock 239 = true := by decide +kernel
private theorem g14 : groupBlock 14 = true :=
  gather16 (fun i => pairBlock (224+i)) b224 b225 b226 b227 b228 b229 b230 b231 b232 b233 b234 b235 b236 b237 b238 b239
private theorem b240 : pairBlock 240 = true := by decide +kernel
private theorem b241 : pairBlock 241 = true := by decide +kernel
private theorem b242 : pairBlock 242 = true := by decide +kernel
private theorem b243 : pairBlock 243 = true := by decide +kernel
private theorem b244 : pairBlock 244 = true := by decide +kernel
private theorem b245 : pairBlock 245 = true := by decide +kernel
private theorem b246 : pairBlock 246 = true := by decide +kernel
private theorem b247 : pairBlock 247 = true := by decide +kernel
private theorem b248 : pairBlock 248 = true := by decide +kernel
private theorem b249 : pairBlock 249 = true := by decide +kernel
private theorem b250 : pairBlock 250 = true := by decide +kernel
private theorem b251 : pairBlock 251 = true := by decide +kernel
private theorem b252 : pairBlock 252 = true := by decide +kernel
private theorem b253 : pairBlock 253 = true := by decide +kernel
private theorem b254 : pairBlock 254 = true := by decide +kernel
private theorem b255 : pairBlock 255 = true := by decide +kernel
private theorem g15 : groupBlock 15 = true :=
  gather16 (fun i => pairBlock (240+i)) b240 b241 b242 b243 b244 b245 b246 b247 b248 b249 b250 b251 b252 b253 b254 b255
private theorem b256 : pairBlock 256 = true := by decide +kernel
private theorem b257 : pairBlock 257 = true := by decide +kernel
private theorem b258 : pairBlock 258 = true := by decide +kernel
private theorem b259 : pairBlock 259 = true := by decide +kernel
private theorem b260 : pairBlock 260 = true := by decide +kernel
private theorem b261 : pairBlock 261 = true := by decide +kernel
private theorem b262 : pairBlock 262 = true := by decide +kernel
private theorem b263 : pairBlock 263 = true := by decide +kernel
private theorem b264 : pairBlock 264 = true := by decide +kernel
private theorem b265 : pairBlock 265 = true := by decide +kernel
private theorem b266 : pairBlock 266 = true := by decide +kernel
private theorem b267 : pairBlock 267 = true := by decide +kernel
private theorem b268 : pairBlock 268 = true := by decide +kernel
private theorem b269 : pairBlock 269 = true := by decide +kernel
private theorem b270 : pairBlock 270 = true := by decide +kernel
private theorem b271 : pairBlock 271 = true := by decide +kernel
private theorem g16 : groupBlock 16 = true :=
  gather16 (fun i => pairBlock (256+i)) b256 b257 b258 b259 b260 b261 b262 b263 b264 b265 b266 b267 b268 b269 b270 b271
private theorem b272 : pairBlock 272 = true := by decide +kernel
private theorem b273 : pairBlock 273 = true := by decide +kernel
private theorem b274 : pairBlock 274 = true := by decide +kernel
private theorem b275 : pairBlock 275 = true := by decide +kernel
private theorem b276 : pairBlock 276 = true := by decide +kernel
private theorem b277 : pairBlock 277 = true := by decide +kernel
private theorem b278 : pairBlock 278 = true := by decide +kernel
private theorem b279 : pairBlock 279 = true := by decide +kernel
private theorem b280 : pairBlock 280 = true := by decide +kernel
private theorem b281 : pairBlock 281 = true := by decide +kernel
private theorem b282 : pairBlock 282 = true := by decide +kernel
private theorem b283 : pairBlock 283 = true := by decide +kernel
private theorem b284 : pairBlock 284 = true := by decide +kernel
private theorem b285 : pairBlock 285 = true := by decide +kernel
private theorem b286 : pairBlock 286 = true := by decide +kernel
private theorem b287 : pairBlock 287 = true := by decide +kernel
private theorem g17 : groupBlock 17 = true :=
  gather16 (fun i => pairBlock (272+i)) b272 b273 b274 b275 b276 b277 b278 b279 b280 b281 b282 b283 b284 b285 b286 b287
private theorem b288 : pairBlock 288 = true := by decide +kernel
private theorem b289 : pairBlock 289 = true := by decide +kernel
private theorem b290 : pairBlock 290 = true := by decide +kernel
private theorem b291 : pairBlock 291 = true := by decide +kernel
private theorem b292 : pairBlock 292 = true := by decide +kernel
private theorem b293 : pairBlock 293 = true := by decide +kernel
private theorem b294 : pairBlock 294 = true := by decide +kernel
private theorem b295 : pairBlock 295 = true := by decide +kernel
private theorem b296 : pairBlock 296 = true := by decide +kernel
private theorem b297 : pairBlock 297 = true := by decide +kernel
private theorem b298 : pairBlock 298 = true := by decide +kernel
private theorem b299 : pairBlock 299 = true := by decide +kernel
private theorem b300 : pairBlock 300 = true := by decide +kernel
private theorem b301 : pairBlock 301 = true := by decide +kernel
private theorem b302 : pairBlock 302 = true := by decide +kernel
private theorem b303 : pairBlock 303 = true := by decide +kernel
private theorem g18 : groupBlock 18 = true :=
  gather16 (fun i => pairBlock (288+i)) b288 b289 b290 b291 b292 b293 b294 b295 b296 b297 b298 b299 b300 b301 b302 b303
private theorem b304 : pairBlock 304 = true := by decide +kernel
private theorem b305 : pairBlock 305 = true := by decide +kernel
private theorem b306 : pairBlock 306 = true := by decide +kernel
private theorem b307 : pairBlock 307 = true := by decide +kernel
private theorem b308 : pairBlock 308 = true := by decide +kernel
private theorem b309 : pairBlock 309 = true := by decide +kernel
private theorem b310 : pairBlock 310 = true := by decide +kernel
private theorem b311 : pairBlock 311 = true := by decide +kernel
private theorem b312 : pairBlock 312 = true := by decide +kernel
private theorem b313 : pairBlock 313 = true := by decide +kernel
private theorem b314 : pairBlock 314 = true := by decide +kernel
private theorem b315 : pairBlock 315 = true := by decide +kernel
private theorem b316 : pairBlock 316 = true := by decide +kernel
private theorem b317 : pairBlock 317 = true := by decide +kernel
private theorem b318 : pairBlock 318 = true := by decide +kernel
private theorem b319 : pairBlock 319 = true := by decide +kernel
private theorem g19 : groupBlock 19 = true :=
  gather16 (fun i => pairBlock (304+i)) b304 b305 b306 b307 b308 b309 b310 b311 b312 b313 b314 b315 b316 b317 b318 b319
private theorem b320 : pairBlock 320 = true := by decide +kernel
private theorem b321 : pairBlock 321 = true := by decide +kernel
private theorem b322 : pairBlock 322 = true := by decide +kernel
private theorem b323 : pairBlock 323 = true := by decide +kernel
private theorem b324 : pairBlock 324 = true := by decide +kernel
private theorem b325 : pairBlock 325 = true := by decide +kernel
private theorem b326 : pairBlock 326 = true := by decide +kernel
private theorem b327 : pairBlock 327 = true := by decide +kernel
private theorem b328 : pairBlock 328 = true := by decide +kernel
private theorem b329 : pairBlock 329 = true := by decide +kernel
private theorem b330 : pairBlock 330 = true := by decide +kernel
private theorem b331 : pairBlock 331 = true := by decide +kernel
private theorem b332 : pairBlock 332 = true := by decide +kernel
private theorem b333 : pairBlock 333 = true := by decide +kernel
private theorem b334 : pairBlock 334 = true := by decide +kernel
private theorem b335 : pairBlock 335 = true := by decide +kernel
private theorem g20 : groupBlock 20 = true :=
  gather16 (fun i => pairBlock (320+i)) b320 b321 b322 b323 b324 b325 b326 b327 b328 b329 b330 b331 b332 b333 b334 b335
private theorem b336 : pairBlock 336 = true := by decide +kernel
private theorem b337 : pairBlock 337 = true := by decide +kernel
private theorem b338 : pairBlock 338 = true := by decide +kernel
private theorem b339 : pairBlock 339 = true := by decide +kernel
private theorem b340 : pairBlock 340 = true := by decide +kernel
private theorem b341 : pairBlock 341 = true := by decide +kernel
private theorem b342 : pairBlock 342 = true := by decide +kernel
private theorem b343 : pairBlock 343 = true := by decide +kernel
private theorem b344 : pairBlock 344 = true := by decide +kernel
private theorem b345 : pairBlock 345 = true := by decide +kernel
private theorem b346 : pairBlock 346 = true := by decide +kernel
private theorem b347 : pairBlock 347 = true := by decide +kernel
private theorem b348 : pairBlock 348 = true := by decide +kernel
private theorem b349 : pairBlock 349 = true := by decide +kernel
private theorem b350 : pairBlock 350 = true := by decide +kernel
private theorem b351 : pairBlock 351 = true := by decide +kernel
private theorem g21 : groupBlock 21 = true :=
  gather16 (fun i => pairBlock (336+i)) b336 b337 b338 b339 b340 b341 b342 b343 b344 b345 b346 b347 b348 b349 b350 b351
private theorem b352 : pairBlock 352 = true := by decide +kernel
private theorem b353 : pairBlock 353 = true := by decide +kernel
private theorem b354 : pairBlock 354 = true := by decide +kernel
private theorem b355 : pairBlock 355 = true := by decide +kernel
private theorem b356 : pairBlock 356 = true := by decide +kernel
private theorem b357 : pairBlock 357 = true := by decide +kernel
private theorem b358 : pairBlock 358 = true := by decide +kernel
private theorem b359 : pairBlock 359 = true := by decide +kernel
private theorem b360 : pairBlock 360 = true := by decide +kernel
private theorem b361 : pairBlock 361 = true := by decide +kernel
private theorem b362 : pairBlock 362 = true := by decide +kernel
private theorem b363 : pairBlock 363 = true := by decide +kernel
private theorem b364 : pairBlock 364 = true := by decide +kernel
private theorem b365 : pairBlock 365 = true := by decide +kernel
private theorem b366 : pairBlock 366 = true := by decide +kernel
private theorem b367 : pairBlock 367 = true := by decide +kernel
private theorem g22 : groupBlock 22 = true :=
  gather16 (fun i => pairBlock (352+i)) b352 b353 b354 b355 b356 b357 b358 b359 b360 b361 b362 b363 b364 b365 b366 b367
private theorem b368 : pairBlock 368 = true := by decide +kernel
private theorem b369 : pairBlock 369 = true := by decide +kernel
private theorem b370 : pairBlock 370 = true := by decide +kernel
private theorem b371 : pairBlock 371 = true := by decide +kernel
private theorem b372 : pairBlock 372 = true := by decide +kernel
private theorem b373 : pairBlock 373 = true := by decide +kernel
private theorem b374 : pairBlock 374 = true := by decide +kernel
private theorem b375 : pairBlock 375 = true := by decide +kernel
private theorem b376 : pairBlock 376 = true := by decide +kernel
private theorem b377 : pairBlock 377 = true := by decide +kernel
private theorem b378 : pairBlock 378 = true := by decide +kernel
private theorem b379 : pairBlock 379 = true := by decide +kernel
private theorem b380 : pairBlock 380 = true := by decide +kernel
private theorem b381 : pairBlock 381 = true := by decide +kernel
private theorem b382 : pairBlock 382 = true := by decide +kernel
private theorem b383 : pairBlock 383 = true := by decide +kernel
private theorem g23 : groupBlock 23 = true :=
  gather16 (fun i => pairBlock (368+i)) b368 b369 b370 b371 b372 b373 b374 b375 b376 b377 b378 b379 b380 b381 b382 b383
private theorem b384 : pairBlock 384 = true := by decide +kernel
private theorem b385 : pairBlock 385 = true := by decide +kernel
private theorem b386 : pairBlock 386 = true := by decide +kernel
private theorem b387 : pairBlock 387 = true := by decide +kernel
private theorem b388 : pairBlock 388 = true := by decide +kernel
private theorem b389 : pairBlock 389 = true := by decide +kernel
private theorem b390 : pairBlock 390 = true := by decide +kernel
private theorem b391 : pairBlock 391 = true := by decide +kernel
private theorem b392 : pairBlock 392 = true := by decide +kernel
private theorem b393 : pairBlock 393 = true := by decide +kernel
private theorem b394 : pairBlock 394 = true := by decide +kernel
private theorem b395 : pairBlock 395 = true := by decide +kernel
private theorem b396 : pairBlock 396 = true := by decide +kernel
private theorem b397 : pairBlock 397 = true := by decide +kernel
private theorem b398 : pairBlock 398 = true := by decide +kernel
private theorem b399 : pairBlock 399 = true := by decide +kernel
private theorem g24 : groupBlock 24 = true :=
  gather16 (fun i => pairBlock (384+i)) b384 b385 b386 b387 b388 b389 b390 b391 b392 b393 b394 b395 b396 b397 b398 b399
private theorem b400 : pairBlock 400 = true := by decide +kernel
private theorem b401 : pairBlock 401 = true := by decide +kernel
private theorem b402 : pairBlock 402 = true := by decide +kernel
private theorem b403 : pairBlock 403 = true := by decide +kernel
private theorem b404 : pairBlock 404 = true := by decide +kernel
private theorem b405 : pairBlock 405 = true := by decide +kernel
private theorem b406 : pairBlock 406 = true := by decide +kernel
private theorem b407 : pairBlock 407 = true := by decide +kernel
private theorem b408 : pairBlock 408 = true := by decide +kernel
private theorem b409 : pairBlock 409 = true := by decide +kernel
private theorem b410 : pairBlock 410 = true := by decide +kernel
private theorem b411 : pairBlock 411 = true := by decide +kernel
private theorem b412 : pairBlock 412 = true := by decide +kernel
private theorem b413 : pairBlock 413 = true := by decide +kernel
private theorem b414 : pairBlock 414 = true := by decide +kernel
private theorem b415 : pairBlock 415 = true := by decide +kernel
private theorem g25 : groupBlock 25 = true :=
  gather16 (fun i => pairBlock (400+i)) b400 b401 b402 b403 b404 b405 b406 b407 b408 b409 b410 b411 b412 b413 b414 b415
private theorem b416 : pairBlock 416 = true := by decide +kernel
private theorem b417 : pairBlock 417 = true := by decide +kernel
private theorem b418 : pairBlock 418 = true := by decide +kernel
private theorem b419 : pairBlock 419 = true := by decide +kernel
private theorem b420 : pairBlock 420 = true := by decide +kernel
private theorem b421 : pairBlock 421 = true := by decide +kernel
private theorem b422 : pairBlock 422 = true := by decide +kernel
private theorem b423 : pairBlock 423 = true := by decide +kernel
private theorem b424 : pairBlock 424 = true := by decide +kernel
private theorem b425 : pairBlock 425 = true := by decide +kernel
private theorem b426 : pairBlock 426 = true := by decide +kernel
private theorem b427 : pairBlock 427 = true := by decide +kernel
private theorem b428 : pairBlock 428 = true := by decide +kernel
private theorem b429 : pairBlock 429 = true := by decide +kernel
private theorem b430 : pairBlock 430 = true := by decide +kernel
private theorem b431 : pairBlock 431 = true := by decide +kernel
private theorem g26 : groupBlock 26 = true :=
  gather16 (fun i => pairBlock (416+i)) b416 b417 b418 b419 b420 b421 b422 b423 b424 b425 b426 b427 b428 b429 b430 b431
private theorem b432 : pairBlock 432 = true := by decide +kernel
private theorem b433 : pairBlock 433 = true := by decide +kernel
private theorem b434 : pairBlock 434 = true := by decide +kernel
private theorem b435 : pairBlock 435 = true := by decide +kernel
private theorem b436 : pairBlock 436 = true := by decide +kernel
private theorem b437 : pairBlock 437 = true := by decide +kernel
private theorem b438 : pairBlock 438 = true := by decide +kernel
private theorem b439 : pairBlock 439 = true := by decide +kernel
private theorem b440 : pairBlock 440 = true := by decide +kernel
private theorem b441 : pairBlock 441 = true := by decide +kernel
private theorem b442 : pairBlock 442 = true := by decide +kernel
private theorem b443 : pairBlock 443 = true := by decide +kernel
private theorem b444 : pairBlock 444 = true := by decide +kernel
private theorem b445 : pairBlock 445 = true := by decide +kernel
private theorem b446 : pairBlock 446 = true := by decide +kernel
private theorem b447 : pairBlock 447 = true := by decide +kernel
private theorem g27 : groupBlock 27 = true :=
  gather16 (fun i => pairBlock (432+i)) b432 b433 b434 b435 b436 b437 b438 b439 b440 b441 b442 b443 b444 b445 b446 b447
private theorem b448 : pairBlock 448 = true := by decide +kernel
private theorem b449 : pairBlock 449 = true := by decide +kernel
private theorem b450 : pairBlock 450 = true := by decide +kernel
private theorem b451 : pairBlock 451 = true := by decide +kernel
private theorem b452 : pairBlock 452 = true := by decide +kernel
private theorem b453 : pairBlock 453 = true := by decide +kernel
private theorem b454 : pairBlock 454 = true := by decide +kernel
private theorem b455 : pairBlock 455 = true := by decide +kernel
private theorem b456 : pairBlock 456 = true := by decide +kernel
private theorem b457 : pairBlock 457 = true := by decide +kernel
private theorem b458 : pairBlock 458 = true := by decide +kernel
private theorem b459 : pairBlock 459 = true := by decide +kernel
private theorem b460 : pairBlock 460 = true := by decide +kernel
private theorem b461 : pairBlock 461 = true := by decide +kernel
private theorem b462 : pairBlock 462 = true := by decide +kernel
private theorem b463 : pairBlock 463 = true := by decide +kernel
private theorem g28 : groupBlock 28 = true :=
  gather16 (fun i => pairBlock (448+i)) b448 b449 b450 b451 b452 b453 b454 b455 b456 b457 b458 b459 b460 b461 b462 b463
private theorem b464 : pairBlock 464 = true := by decide +kernel
private theorem b465 : pairBlock 465 = true := by decide +kernel
private theorem b466 : pairBlock 466 = true := by decide +kernel
private theorem b467 : pairBlock 467 = true := by decide +kernel
private theorem b468 : pairBlock 468 = true := by decide +kernel
private theorem b469 : pairBlock 469 = true := by decide +kernel
private theorem b470 : pairBlock 470 = true := by decide +kernel
private theorem b471 : pairBlock 471 = true := by decide +kernel
private theorem b472 : pairBlock 472 = true := by decide +kernel
private theorem b473 : pairBlock 473 = true := by decide +kernel
private theorem b474 : pairBlock 474 = true := by decide +kernel
private theorem b475 : pairBlock 475 = true := by decide +kernel
private theorem b476 : pairBlock 476 = true := by decide +kernel
private theorem b477 : pairBlock 477 = true := by decide +kernel
private theorem b478 : pairBlock 478 = true := by decide +kernel
private theorem b479 : pairBlock 479 = true := by decide +kernel
private theorem g29 : groupBlock 29 = true :=
  gather16 (fun i => pairBlock (464+i)) b464 b465 b466 b467 b468 b469 b470 b471 b472 b473 b474 b475 b476 b477 b478 b479
private theorem b480 : pairBlock 480 = true := by decide +kernel
private theorem b481 : pairBlock 481 = true := by decide +kernel
private theorem b482 : pairBlock 482 = true := by decide +kernel
private theorem b483 : pairBlock 483 = true := by decide +kernel
private theorem b484 : pairBlock 484 = true := by decide +kernel
private theorem b485 : pairBlock 485 = true := by decide +kernel
private theorem b486 : pairBlock 486 = true := by decide +kernel
private theorem b487 : pairBlock 487 = true := by decide +kernel
private theorem b488 : pairBlock 488 = true := by decide +kernel
private theorem b489 : pairBlock 489 = true := by decide +kernel
private theorem b490 : pairBlock 490 = true := by decide +kernel
private theorem b491 : pairBlock 491 = true := by decide +kernel
private theorem b492 : pairBlock 492 = true := by decide +kernel
private theorem b493 : pairBlock 493 = true := by decide +kernel
private theorem b494 : pairBlock 494 = true := by decide +kernel
private theorem b495 : pairBlock 495 = true := by decide +kernel
private theorem g30 : groupBlock 30 = true :=
  gather16 (fun i => pairBlock (480+i)) b480 b481 b482 b483 b484 b485 b486 b487 b488 b489 b490 b491 b492 b493 b494 b495
private theorem b496 : pairBlock 496 = true := by decide +kernel
private theorem b497 : pairBlock 497 = true := by decide +kernel
private theorem b498 : pairBlock 498 = true := by decide +kernel
private theorem b499 : pairBlock 499 = true := by decide +kernel
private theorem b500 : pairBlock 500 = true := by decide +kernel
private theorem b501 : pairBlock 501 = true := by decide +kernel
private theorem b502 : pairBlock 502 = true := by decide +kernel
private theorem b503 : pairBlock 503 = true := by decide +kernel
private theorem b504 : pairBlock 504 = true := by decide +kernel
private theorem b505 : pairBlock 505 = true := by decide +kernel
private theorem b506 : pairBlock 506 = true := by decide +kernel
private theorem b507 : pairBlock 507 = true := by decide +kernel
private theorem b508 : pairBlock 508 = true := by decide +kernel
private theorem b509 : pairBlock 509 = true := by decide +kernel
private theorem b510 : pairBlock 510 = true := by decide +kernel
private theorem b511 : pairBlock 511 = true := by decide +kernel
private theorem g31 : groupBlock 31 = true :=
  gather16 (fun i => pairBlock (496+i)) b496 b497 b498 b499 b500 b501 b502 b503 b504 b505 b506 b507 b508 b509 b510 b511
private theorem b512 : pairBlock 512 = true := by decide +kernel
private theorem b513 : pairBlock 513 = true := by decide +kernel
private theorem b514 : pairBlock 514 = true := by decide +kernel
private theorem b515 : pairBlock 515 = true := by decide +kernel
private theorem b516 : pairBlock 516 = true := by decide +kernel
private theorem b517 : pairBlock 517 = true := by decide +kernel
private theorem b518 : pairBlock 518 = true := by decide +kernel
private theorem b519 : pairBlock 519 = true := by decide +kernel
private theorem b520 : pairBlock 520 = true := by decide +kernel
private theorem b521 : pairBlock 521 = true := by decide +kernel
private theorem b522 : pairBlock 522 = true := by decide +kernel
private theorem b523 : pairBlock 523 = true := by decide +kernel
private theorem b524 : pairBlock 524 = true := by decide +kernel
private theorem b525 : pairBlock 525 = true := by decide +kernel
private theorem b526 : pairBlock 526 = true := by decide +kernel
private theorem b527 : pairBlock 527 = true := by decide +kernel
private theorem g32 : groupBlock 32 = true :=
  gather16 (fun i => pairBlock (512+i)) b512 b513 b514 b515 b516 b517 b518 b519 b520 b521 b522 b523 b524 b525 b526 b527
private theorem b528 : pairBlock 528 = true := by decide +kernel
private theorem b529 : pairBlock 529 = true := by decide +kernel
private theorem b530 : pairBlock 530 = true := by decide +kernel
private theorem b531 : pairBlock 531 = true := by decide +kernel
private theorem b532 : pairBlock 532 = true := by decide +kernel
private theorem b533 : pairBlock 533 = true := by decide +kernel
private theorem b534 : pairBlock 534 = true := by decide +kernel
private theorem b535 : pairBlock 535 = true := by decide +kernel
private theorem b536 : pairBlock 536 = true := by decide +kernel
private theorem b537 : pairBlock 537 = true := by decide +kernel
private theorem b538 : pairBlock 538 = true := by decide +kernel
private theorem b539 : pairBlock 539 = true := by decide +kernel
private theorem b540 : pairBlock 540 = true := by decide +kernel
private theorem b541 : pairBlock 541 = true := by decide +kernel
private theorem b542 : pairBlock 542 = true := by decide +kernel
private theorem b543 : pairBlock 543 = true := by decide +kernel
private theorem g33 : groupBlock 33 = true :=
  gather16 (fun i => pairBlock (528+i)) b528 b529 b530 b531 b532 b533 b534 b535 b536 b537 b538 b539 b540 b541 b542 b543
private theorem b544 : pairBlock 544 = true := by decide +kernel
private theorem b545 : pairBlock 545 = true := by decide +kernel
private theorem b546 : pairBlock 546 = true := by decide +kernel
private theorem b547 : pairBlock 547 = true := by decide +kernel
private theorem b548 : pairBlock 548 = true := by decide +kernel
private theorem b549 : pairBlock 549 = true := by decide +kernel
private theorem b550 : pairBlock 550 = true := by decide +kernel
private theorem b551 : pairBlock 551 = true := by decide +kernel
private theorem b552 : pairBlock 552 = true := by decide +kernel
private theorem b553 : pairBlock 553 = true := by decide +kernel
private theorem b554 : pairBlock 554 = true := by decide +kernel
private theorem b555 : pairBlock 555 = true := by decide +kernel
private theorem b556 : pairBlock 556 = true := by decide +kernel
private theorem b557 : pairBlock 557 = true := by decide +kernel
private theorem b558 : pairBlock 558 = true := by decide +kernel
private theorem b559 : pairBlock 559 = true := by decide +kernel
private theorem g34 : groupBlock 34 = true :=
  gather16 (fun i => pairBlock (544+i)) b544 b545 b546 b547 b548 b549 b550 b551 b552 b553 b554 b555 b556 b557 b558 b559
private theorem b560 : pairBlock 560 = true := by decide +kernel
private theorem b561 : pairBlock 561 = true := by decide +kernel
private theorem b562 : pairBlock 562 = true := by decide +kernel
private theorem b563 : pairBlock 563 = true := by decide +kernel
private theorem b564 : pairBlock 564 = true := by decide +kernel
private theorem b565 : pairBlock 565 = true := by decide +kernel
private theorem b566 : pairBlock 566 = true := by decide +kernel
private theorem b567 : pairBlock 567 = true := by decide +kernel
private theorem b568 : pairBlock 568 = true := by decide +kernel
private theorem b569 : pairBlock 569 = true := by decide +kernel
private theorem b570 : pairBlock 570 = true := by decide +kernel
private theorem b571 : pairBlock 571 = true := by decide +kernel
private theorem b572 : pairBlock 572 = true := by decide +kernel
private theorem b573 : pairBlock 573 = true := by decide +kernel
private theorem b574 : pairBlock 574 = true := by decide +kernel
private theorem b575 : pairBlock 575 = true := by decide +kernel
private theorem g35 : groupBlock 35 = true :=
  gather16 (fun i => pairBlock (560+i)) b560 b561 b562 b563 b564 b565 b566 b567 b568 b569 b570 b571 b572 b573 b574 b575
private theorem b576 : pairBlock 576 = true := by decide +kernel
private theorem b577 : pairBlock 577 = true := by decide +kernel
private theorem b578 : pairBlock 578 = true := by decide +kernel
private theorem b579 : pairBlock 579 = true := by decide +kernel
private theorem b580 : pairBlock 580 = true := by decide +kernel
private theorem b581 : pairBlock 581 = true := by decide +kernel
private theorem b582 : pairBlock 582 = true := by decide +kernel
private theorem b583 : pairBlock 583 = true := by decide +kernel
private theorem b584 : pairBlock 584 = true := by decide +kernel
private theorem b585 : pairBlock 585 = true := by decide +kernel
private theorem b586 : pairBlock 586 = true := by decide +kernel
private theorem b587 : pairBlock 587 = true := by decide +kernel
private theorem b588 : pairBlock 588 = true := by decide +kernel
private theorem b589 : pairBlock 589 = true := by decide +kernel
private theorem b590 : pairBlock 590 = true := by decide +kernel
private theorem b591 : pairBlock 591 = true := by decide +kernel
private theorem g36 : groupBlock 36 = true :=
  gather16 (fun i => pairBlock (576+i)) b576 b577 b578 b579 b580 b581 b582 b583 b584 b585 b586 b587 b588 b589 b590 b591
private theorem b592 : pairBlock 592 = true := by decide +kernel
private theorem b593 : pairBlock 593 = true := by decide +kernel
private theorem b594 : pairBlock 594 = true := by decide +kernel
private theorem b595 : pairBlock 595 = true := by decide +kernel
private theorem b596 : pairBlock 596 = true := by decide +kernel
private theorem b597 : pairBlock 597 = true := by decide +kernel
private theorem b598 : pairBlock 598 = true := by decide +kernel
private theorem b599 : pairBlock 599 = true := by decide +kernel
private theorem b600 : pairBlock 600 = true := by decide +kernel
private theorem b601 : pairBlock 601 = true := by decide +kernel
private theorem b602 : pairBlock 602 = true := by decide +kernel
private theorem b603 : pairBlock 603 = true := by decide +kernel
private theorem b604 : pairBlock 604 = true := by decide +kernel
private theorem b605 : pairBlock 605 = true := by decide +kernel
private theorem b606 : pairBlock 606 = true := by decide +kernel
private theorem b607 : pairBlock 607 = true := by decide +kernel
private theorem g37 : groupBlock 37 = true :=
  gather16 (fun i => pairBlock (592+i)) b592 b593 b594 b595 b596 b597 b598 b599 b600 b601 b602 b603 b604 b605 b606 b607
private theorem b608 : pairBlock 608 = true := by decide +kernel
private theorem b609 : pairBlock 609 = true := by decide +kernel
private theorem b610 : pairBlock 610 = true := by decide +kernel
private theorem b611 : pairBlock 611 = true := by decide +kernel
private theorem b612 : pairBlock 612 = true := by decide +kernel
private theorem b613 : pairBlock 613 = true := by decide +kernel
private theorem b614 : pairBlock 614 = true := by decide +kernel
private theorem b615 : pairBlock 615 = true := by decide +kernel
private theorem b616 : pairBlock 616 = true := by decide +kernel
private theorem b617 : pairBlock 617 = true := by decide +kernel
private theorem b618 : pairBlock 618 = true := by decide +kernel
private theorem b619 : pairBlock 619 = true := by decide +kernel
private theorem b620 : pairBlock 620 = true := by decide +kernel
private theorem b621 : pairBlock 621 = true := by decide +kernel
private theorem b622 : pairBlock 622 = true := by decide +kernel
private theorem b623 : pairBlock 623 = true := by decide +kernel
private theorem g38 : groupBlock 38 = true :=
  gather16 (fun i => pairBlock (608+i)) b608 b609 b610 b611 b612 b613 b614 b615 b616 b617 b618 b619 b620 b621 b622 b623
private theorem b624 : pairBlock 624 = true := by decide +kernel
private theorem b625 : pairBlock 625 = true := by decide +kernel
private theorem b626 : pairBlock 626 = true := by decide +kernel
private theorem b627 : pairBlock 627 = true := by decide +kernel
private theorem b628 : pairBlock 628 = true := by decide +kernel
private theorem b629 : pairBlock 629 = true := by decide +kernel
private theorem b630 : pairBlock 630 = true := by decide +kernel
private theorem b631 : pairBlock 631 = true := by decide +kernel
private theorem b632 : pairBlock 632 = true := by decide +kernel
private theorem b633 : pairBlock 633 = true := by decide +kernel
private theorem b634 : pairBlock 634 = true := by decide +kernel
private theorem b635 : pairBlock 635 = true := by decide +kernel
private theorem b636 : pairBlock 636 = true := by decide +kernel
private theorem b637 : pairBlock 637 = true := by decide +kernel
private theorem b638 : pairBlock 638 = true := by decide +kernel
private theorem b639 : pairBlock 639 = true := by decide +kernel
private theorem g39 : groupBlock 39 = true :=
  gather16 (fun i => pairBlock (624+i)) b624 b625 b626 b627 b628 b629 b630 b631 b632 b633 b634 b635 b636 b637 b638 b639
private theorem b640 : pairBlock 640 = true := by decide +kernel
private theorem b641 : pairBlock 641 = true := by decide +kernel
private theorem b642 : pairBlock 642 = true := by decide +kernel
private theorem b643 : pairBlock 643 = true := by decide +kernel
private theorem b644 : pairBlock 644 = true := by decide +kernel
private theorem b645 : pairBlock 645 = true := by decide +kernel
private theorem b646 : pairBlock 646 = true := by decide +kernel
private theorem b647 : pairBlock 647 = true := by decide +kernel
private theorem b648 : pairBlock 648 = true := by decide +kernel
private theorem b649 : pairBlock 649 = true := by decide +kernel
private theorem b650 : pairBlock 650 = true := by decide +kernel
private theorem b651 : pairBlock 651 = true := by decide +kernel
private theorem b652 : pairBlock 652 = true := by decide +kernel
private theorem b653 : pairBlock 653 = true := by decide +kernel
private theorem b654 : pairBlock 654 = true := by decide +kernel
private theorem b655 : pairBlock 655 = true := by decide +kernel
private theorem g40 : groupBlock 40 = true :=
  gather16 (fun i => pairBlock (640+i)) b640 b641 b642 b643 b644 b645 b646 b647 b648 b649 b650 b651 b652 b653 b654 b655
private theorem b656 : pairBlock 656 = true := by decide +kernel
private theorem b657 : pairBlock 657 = true := by decide +kernel
private theorem b658 : pairBlock 658 = true := by decide +kernel
private theorem b659 : pairBlock 659 = true := by decide +kernel
private theorem b660 : pairBlock 660 = true := by decide +kernel
private theorem b661 : pairBlock 661 = true := by decide +kernel
private theorem b662 : pairBlock 662 = true := by decide +kernel
private theorem b663 : pairBlock 663 = true := by decide +kernel
private theorem b664 : pairBlock 664 = true := by decide +kernel
private theorem b665 : pairBlock 665 = true := by decide +kernel
private theorem b666 : pairBlock 666 = true := by decide +kernel
private theorem b667 : pairBlock 667 = true := by decide +kernel
private theorem b668 : pairBlock 668 = true := by decide +kernel
private theorem b669 : pairBlock 669 = true := by decide +kernel
private theorem b670 : pairBlock 670 = true := by decide +kernel
private theorem b671 : pairBlock 671 = true := by decide +kernel
private theorem g41 : groupBlock 41 = true :=
  gather16 (fun i => pairBlock (656+i)) b656 b657 b658 b659 b660 b661 b662 b663 b664 b665 b666 b667 b668 b669 b670 b671
private theorem b672 : pairBlock 672 = true := by decide +kernel
private theorem b673 : pairBlock 673 = true := by decide +kernel
private theorem b674 : pairBlock 674 = true := by decide +kernel
private theorem b675 : pairBlock 675 = true := by decide +kernel
private theorem b676 : pairBlock 676 = true := by decide +kernel
private theorem b677 : pairBlock 677 = true := by decide +kernel
private theorem b678 : pairBlock 678 = true := by decide +kernel
private theorem b679 : pairBlock 679 = true := by decide +kernel
private theorem b680 : pairBlock 680 = true := by decide +kernel
private theorem b681 : pairBlock 681 = true := by decide +kernel
private theorem b682 : pairBlock 682 = true := by decide +kernel
private theorem b683 : pairBlock 683 = true := by decide +kernel
private theorem b684 : pairBlock 684 = true := by decide +kernel
private theorem b685 : pairBlock 685 = true := by decide +kernel
private theorem b686 : pairBlock 686 = true := by decide +kernel
private theorem b687 : pairBlock 687 = true := by decide +kernel
private theorem g42 : groupBlock 42 = true :=
  gather16 (fun i => pairBlock (672+i)) b672 b673 b674 b675 b676 b677 b678 b679 b680 b681 b682 b683 b684 b685 b686 b687
private theorem b688 : pairBlock 688 = true := by decide +kernel
private theorem b689 : pairBlock 689 = true := by decide +kernel
private theorem b690 : pairBlock 690 = true := by decide +kernel
private theorem b691 : pairBlock 691 = true := by decide +kernel
private theorem b692 : pairBlock 692 = true := by decide +kernel
private theorem b693 : pairBlock 693 = true := by decide +kernel
private theorem b694 : pairBlock 694 = true := by decide +kernel
private theorem b695 : pairBlock 695 = true := by decide +kernel
private theorem b696 : pairBlock 696 = true := by decide +kernel
private theorem b697 : pairBlock 697 = true := by decide +kernel
private theorem b698 : pairBlock 698 = true := by decide +kernel
private theorem b699 : pairBlock 699 = true := by decide +kernel
private theorem b700 : pairBlock 700 = true := by decide +kernel
private theorem b701 : pairBlock 701 = true := by decide +kernel
private theorem b702 : pairBlock 702 = true := by decide +kernel
private theorem b703 : pairBlock 703 = true := by decide +kernel
private theorem g43 : groupBlock 43 = true :=
  gather16 (fun i => pairBlock (688+i)) b688 b689 b690 b691 b692 b693 b694 b695 b696 b697 b698 b699 b700 b701 b702 b703
private theorem b704 : pairBlock 704 = true := by decide +kernel
private theorem b705 : pairBlock 705 = true := by decide +kernel
private theorem b706 : pairBlock 706 = true := by decide +kernel
private theorem b707 : pairBlock 707 = true := by decide +kernel
private theorem b708 : pairBlock 708 = true := by decide +kernel
private theorem b709 : pairBlock 709 = true := by decide +kernel
private theorem b710 : pairBlock 710 = true := by decide +kernel
private theorem b711 : pairBlock 711 = true := by decide +kernel
private theorem b712 : pairBlock 712 = true := by decide +kernel
private theorem b713 : pairBlock 713 = true := by decide +kernel
private theorem b714 : pairBlock 714 = true := by decide +kernel
private theorem b715 : pairBlock 715 = true := by decide +kernel
private theorem b716 : pairBlock 716 = true := by decide +kernel
private theorem b717 : pairBlock 717 = true := by decide +kernel
private theorem b718 : pairBlock 718 = true := by decide +kernel
private theorem b719 : pairBlock 719 = true := by decide +kernel
private theorem g44 : groupBlock 44 = true :=
  gather16 (fun i => pairBlock (704+i)) b704 b705 b706 b707 b708 b709 b710 b711 b712 b713 b714 b715 b716 b717 b718 b719
private theorem b720 : pairBlock 720 = true := by decide +kernel
private theorem b721 : pairBlock 721 = true := by decide +kernel
private theorem b722 : pairBlock 722 = true := by decide +kernel
private theorem b723 : pairBlock 723 = true := by decide +kernel
private theorem b724 : pairBlock 724 = true := by decide +kernel
private theorem b725 : pairBlock 725 = true := by decide +kernel
private theorem b726 : pairBlock 726 = true := by decide +kernel
private theorem b727 : pairBlock 727 = true := by decide +kernel
private theorem b728 : pairBlock 728 = true := by decide +kernel
private theorem b729 : pairBlock 729 = true := by decide +kernel
private theorem b730 : pairBlock 730 = true := by decide +kernel
private theorem b731 : pairBlock 731 = true := by decide +kernel
private theorem b732 : pairBlock 732 = true := by decide +kernel
private theorem b733 : pairBlock 733 = true := by decide +kernel
private theorem b734 : pairBlock 734 = true := by decide +kernel
private theorem b735 : pairBlock 735 = true := by decide +kernel
private theorem g45 : groupBlock 45 = true :=
  gather16 (fun i => pairBlock (720+i)) b720 b721 b722 b723 b724 b725 b726 b727 b728 b729 b730 b731 b732 b733 b734 b735
private theorem b736 : pairBlock 736 = true := by decide +kernel
private theorem b737 : pairBlock 737 = true := by decide +kernel
private theorem b738 : pairBlock 738 = true := by decide +kernel
private theorem b739 : pairBlock 739 = true := by decide +kernel
private theorem b740 : pairBlock 740 = true := by decide +kernel
private theorem b741 : pairBlock 741 = true := by decide +kernel
private theorem b742 : pairBlock 742 = true := by decide +kernel
private theorem b743 : pairBlock 743 = true := by decide +kernel
private theorem b744 : pairBlock 744 = true := by decide +kernel
private theorem b745 : pairBlock 745 = true := by decide +kernel
private theorem b746 : pairBlock 746 = true := by decide +kernel
private theorem b747 : pairBlock 747 = true := by decide +kernel
private theorem b748 : pairBlock 748 = true := by decide +kernel
private theorem b749 : pairBlock 749 = true := by decide +kernel
private theorem b750 : pairBlock 750 = true := by decide +kernel
private theorem b751 : pairBlock 751 = true := by decide +kernel
private theorem g46 : groupBlock 46 = true :=
  gather16 (fun i => pairBlock (736+i)) b736 b737 b738 b739 b740 b741 b742 b743 b744 b745 b746 b747 b748 b749 b750 b751
private theorem b752 : pairBlock 752 = true := by decide +kernel
private theorem b753 : pairBlock 753 = true := by decide +kernel
private theorem b754 : pairBlock 754 = true := by decide +kernel
private theorem b755 : pairBlock 755 = true := by decide +kernel
private theorem b756 : pairBlock 756 = true := by decide +kernel
private theorem b757 : pairBlock 757 = true := by decide +kernel
private theorem b758 : pairBlock 758 = true := by decide +kernel
private theorem b759 : pairBlock 759 = true := by decide +kernel
private theorem b760 : pairBlock 760 = true := by decide +kernel
private theorem b761 : pairBlock 761 = true := by decide +kernel
private theorem b762 : pairBlock 762 = true := by decide +kernel
private theorem b763 : pairBlock 763 = true := by decide +kernel
private theorem b764 : pairBlock 764 = true := by decide +kernel
private theorem b765 : pairBlock 765 = true := by decide +kernel
private theorem b766 : pairBlock 766 = true := by decide +kernel
private theorem b767 : pairBlock 767 = true := by decide +kernel
private theorem g47 : groupBlock 47 = true :=
  gather16 (fun i => pairBlock (752+i)) b752 b753 b754 b755 b756 b757 b758 b759 b760 b761 b762 b763 b764 b765 b766 b767
private theorem b768 : pairBlock 768 = true := by decide +kernel
private theorem b769 : pairBlock 769 = true := by decide +kernel
private theorem b770 : pairBlock 770 = true := by decide +kernel
private theorem b771 : pairBlock 771 = true := by decide +kernel
private theorem b772 : pairBlock 772 = true := by decide +kernel
private theorem b773 : pairBlock 773 = true := by decide +kernel
private theorem b774 : pairBlock 774 = true := by decide +kernel
private theorem b775 : pairBlock 775 = true := by decide +kernel
private theorem b776 : pairBlock 776 = true := by decide +kernel
private theorem b777 : pairBlock 777 = true := by decide +kernel
private theorem b778 : pairBlock 778 = true := by decide +kernel
private theorem b779 : pairBlock 779 = true := by decide +kernel
private theorem b780 : pairBlock 780 = true := by decide +kernel
private theorem b781 : pairBlock 781 = true := by decide +kernel
private theorem b782 : pairBlock 782 = true := by decide +kernel
private theorem b783 : pairBlock 783 = true := by decide +kernel
private theorem g48 : groupBlock 48 = true :=
  gather16 (fun i => pairBlock (768+i)) b768 b769 b770 b771 b772 b773 b774 b775 b776 b777 b778 b779 b780 b781 b782 b783
private theorem b784 : pairBlock 784 = true := by decide +kernel
private theorem b785 : pairBlock 785 = true := by decide +kernel
private theorem b786 : pairBlock 786 = true := by decide +kernel
private theorem b787 : pairBlock 787 = true := by decide +kernel
private theorem b788 : pairBlock 788 = true := by decide +kernel
private theorem b789 : pairBlock 789 = true := by decide +kernel
private theorem b790 : pairBlock 790 = true := by decide +kernel
private theorem b791 : pairBlock 791 = true := by decide +kernel
private theorem b792 : pairBlock 792 = true := by decide +kernel
private theorem b793 : pairBlock 793 = true := by decide +kernel
private theorem b794 : pairBlock 794 = true := by decide +kernel
private theorem b795 : pairBlock 795 = true := by decide +kernel
private theorem b796 : pairBlock 796 = true := by decide +kernel
private theorem b797 : pairBlock 797 = true := by decide +kernel
private theorem b798 : pairBlock 798 = true := by decide +kernel
private theorem b799 : pairBlock 799 = true := by decide +kernel
private theorem g49 : groupBlock 49 = true :=
  gather16 (fun i => pairBlock (784+i)) b784 b785 b786 b787 b788 b789 b790 b791 b792 b793 b794 b795 b796 b797 b798 b799
private theorem allGroups : run groupBlock 50 = true :=
  gather50 groupBlock g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30 g31 g32 g33 g34 g35 g36 g37 g38 g39 g40 g41 g42 g43 g44 g45 g46 g47 g48 g49
theorem parents_checked (t : Fin 1176) : checkParent t = true := by
  have group := run_get (i := t.val/32) allGroups (by omega)
  have pair := run_get (i := (t.val/2)%16) group (by omega)
  have cell := run_get (i := t.val%2) pair (by omega)
  have eq : 2*(16*(t.val/32)+(t.val/2)%16)+t.val%2 = t.val := by omega
  simpa [eq] using cell

#print axioms parents_checked
end Erdos23Leaf18
