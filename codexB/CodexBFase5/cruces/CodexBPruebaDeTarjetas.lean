import CodexBArbolDeTarjetas

/- Codex B · Comprobación de las rutas por tramos del árbol.
   El presupuesto de cada ruta es 27 pasos desde la fecha 16. -/
namespace CodexBPruebaDeTarjetas
open CodexBValidaTarjetas (izq der vale junta)
open CodexBArbolDeTarjetas (datos)
set_option maxHeartbeats 400000000
set_option maxRecDepth 50000
set_option Elab.async false

private theorem b128 : vale (izq (izq (izq (izq (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b129 : vale (der (izq (izq (izq (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b130 : vale (izq (der (izq (izq (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b131 : vale (der (der (izq (izq (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b132 : vale (izq (izq (der (izq (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b133 : vale (der (izq (der (izq (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b134 : vale (izq (der (der (izq (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b135 : vale (der (der (der (izq (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b136 : vale (izq (izq (izq (der (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b137 : vale (der (izq (izq (der (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b138 : vale (izq (der (izq (der (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b139 : vale (der (der (izq (der (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b140 : vale (izq (izq (der (der (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b141 : vale (der (izq (der (der (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b142 : vale (izq (der (der (der (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b143 : vale (der (der (der (der (izq (izq (izq datos)))))))=true := by decide +kernel
private theorem b144 : vale (izq (izq (izq (izq (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b145 : vale (der (izq (izq (izq (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b146 : vale (izq (der (izq (izq (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b147 : vale (der (der (izq (izq (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b148 : vale (izq (izq (der (izq (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b149 : vale (der (izq (der (izq (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b150 : vale (izq (der (der (izq (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b151 : vale (der (der (der (izq (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b152 : vale (izq (izq (izq (der (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b153 : vale (der (izq (izq (der (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b154 : vale (izq (der (izq (der (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b155 : vale (der (der (izq (der (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b156 : vale (izq (izq (der (der (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b157 : vale (der (izq (der (der (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b158 : vale (izq (der (der (der (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b159 : vale (der (der (der (der (der (izq (izq datos)))))))=true := by decide +kernel
private theorem b160 : vale (izq (izq (izq (izq (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b161 : vale (der (izq (izq (izq (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b162 : vale (izq (der (izq (izq (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b163 : vale (der (der (izq (izq (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b164 : vale (izq (izq (der (izq (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b165 : vale (der (izq (der (izq (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b166 : vale (izq (der (der (izq (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b167 : vale (der (der (der (izq (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b168 : vale (izq (izq (izq (der (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b169 : vale (der (izq (izq (der (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b170 : vale (izq (der (izq (der (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b171 : vale (der (der (izq (der (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b172 : vale (izq (izq (der (der (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b173 : vale (der (izq (der (der (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b174 : vale (izq (der (der (der (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b175 : vale (der (der (der (der (izq (der (izq datos)))))))=true := by decide +kernel
private theorem b176 : vale (izq (izq (izq (izq (der (der (izq datos)))))))=true := by decide +kernel
private theorem b177 : vale (der (izq (izq (izq (der (der (izq datos)))))))=true := by decide +kernel
private theorem b178 : vale (izq (der (izq (izq (der (der (izq datos)))))))=true := by decide +kernel
private theorem b179 : vale (der (der (izq (izq (der (der (izq datos)))))))=true := by decide +kernel
private theorem b180 : vale (izq (izq (der (izq (der (der (izq datos)))))))=true := by decide +kernel
private theorem b181 : vale (der (izq (der (izq (der (der (izq datos)))))))=true := by decide +kernel
private theorem b182 : vale (izq (der (der (izq (der (der (izq datos)))))))=true := by decide +kernel
private theorem b183 : vale (der (der (der (izq (der (der (izq datos)))))))=true := by decide +kernel
private theorem b184 : vale (izq (izq (izq (der (der (der (izq datos)))))))=true := by decide +kernel
private theorem b185 : vale (der (izq (izq (der (der (der (izq datos)))))))=true := by decide +kernel
private theorem b186 : vale (izq (der (izq (der (der (der (izq datos)))))))=true := by decide +kernel
private theorem b187 : vale (der (der (izq (der (der (der (izq datos)))))))=true := by decide +kernel
private theorem b188 : vale (izq (izq (der (der (der (der (izq datos)))))))=true := by decide +kernel
private theorem b189 : vale (der (izq (der (der (der (der (izq datos)))))))=true := by decide +kernel
private theorem b190 : vale (izq (der (der (der (der (der (izq datos)))))))=true := by decide +kernel
private theorem b191 : vale (der (der (der (der (der (der (izq datos)))))))=true := by decide +kernel
private theorem b192 : vale (izq (izq (izq (izq (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b193 : vale (der (izq (izq (izq (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b194 : vale (izq (der (izq (izq (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b195 : vale (der (der (izq (izq (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b196 : vale (izq (izq (der (izq (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b197 : vale (der (izq (der (izq (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b198 : vale (izq (der (der (izq (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b199 : vale (der (der (der (izq (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b200 : vale (izq (izq (izq (der (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b201 : vale (der (izq (izq (der (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b202 : vale (izq (der (izq (der (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b203 : vale (der (der (izq (der (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b204 : vale (izq (izq (der (der (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b205 : vale (der (izq (der (der (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b206 : vale (izq (der (der (der (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b207 : vale (der (der (der (der (izq (izq (der datos)))))))=true := by decide +kernel
private theorem b208 : vale (izq (izq (izq (izq (der (izq (der datos)))))))=true := by decide +kernel
private theorem b209 : vale (der (izq (izq (izq (der (izq (der datos)))))))=true := by decide +kernel
private theorem b210 : vale (izq (der (izq (izq (der (izq (der datos)))))))=true := by decide +kernel
private theorem b211 : vale (der (der (izq (izq (der (izq (der datos)))))))=true := by decide +kernel
private theorem b212 : vale (izq (izq (der (izq (der (izq (der datos)))))))=true := by decide +kernel
private theorem b213 : vale (der (izq (der (izq (der (izq (der datos)))))))=true := by decide +kernel
private theorem b214 : vale (izq (der (der (izq (der (izq (der datos)))))))=true := by decide +kernel
private theorem b215 : vale (der (der (der (izq (der (izq (der datos)))))))=true := by decide +kernel
private theorem b216 : vale (izq (izq (izq (der (der (izq (der datos)))))))=true := by decide +kernel
private theorem b217 : vale (der (izq (izq (der (der (izq (der datos)))))))=true := by decide +kernel
private theorem b218 : vale (izq (der (izq (der (der (izq (der datos)))))))=true := by decide +kernel
private theorem b219 : vale (der (der (izq (der (der (izq (der datos)))))))=true := by decide +kernel
private theorem b220 : vale (izq (izq (der (der (der (izq (der datos)))))))=true := by decide +kernel
private theorem b221 : vale (der (izq (der (der (der (izq (der datos)))))))=true := by decide +kernel
private theorem b222 : vale (izq (der (der (der (der (izq (der datos)))))))=true := by decide +kernel
private theorem b223 : vale (der (der (der (der (der (izq (der datos)))))))=true := by decide +kernel
private theorem b224 : vale (izq (izq (izq (izq (izq (der (der datos)))))))=true := by decide +kernel
private theorem b225 : vale (der (izq (izq (izq (izq (der (der datos)))))))=true := by decide +kernel
private theorem b226 : vale (izq (der (izq (izq (izq (der (der datos)))))))=true := by decide +kernel
private theorem b227 : vale (der (der (izq (izq (izq (der (der datos)))))))=true := by decide +kernel
private theorem b228 : vale (izq (izq (der (izq (izq (der (der datos)))))))=true := by decide +kernel
private theorem b229 : vale (der (izq (der (izq (izq (der (der datos)))))))=true := by decide +kernel
private theorem b230 : vale (izq (der (der (izq (izq (der (der datos)))))))=true := by decide +kernel
private theorem b231 : vale (der (der (der (izq (izq (der (der datos)))))))=true := by decide +kernel
private theorem b232 : vale (izq (izq (izq (der (izq (der (der datos)))))))=true := by decide +kernel
private theorem b233 : vale (der (izq (izq (der (izq (der (der datos)))))))=true := by decide +kernel
private theorem b234 : vale (izq (der (izq (der (izq (der (der datos)))))))=true := by decide +kernel
private theorem b235 : vale (der (der (izq (der (izq (der (der datos)))))))=true := by decide +kernel
private theorem b236 : vale (izq (izq (der (der (izq (der (der datos)))))))=true := by decide +kernel
private theorem b237 : vale (der (izq (der (der (izq (der (der datos)))))))=true := by decide +kernel
private theorem b238 : vale (izq (der (der (der (izq (der (der datos)))))))=true := by decide +kernel
private theorem b239 : vale (der (der (der (der (izq (der (der datos)))))))=true := by decide +kernel
private theorem b240 : vale (izq (izq (izq (izq (der (der (der datos)))))))=true := by decide +kernel
private theorem b241 : vale (der (izq (izq (izq (der (der (der datos)))))))=true := by decide +kernel
private theorem b242 : vale (izq (der (izq (izq (der (der (der datos)))))))=true := by decide +kernel
private theorem b243 : vale (der (der (izq (izq (der (der (der datos)))))))=true := by decide +kernel
private theorem b244 : vale (izq (izq (der (izq (der (der (der datos)))))))=true := by decide +kernel
private theorem b245 : vale (der (izq (der (izq (der (der (der datos)))))))=true := by decide +kernel
private theorem b246 : vale (izq (der (der (izq (der (der (der datos)))))))=true := by decide +kernel
private theorem b247 : vale (der (der (der (izq (der (der (der datos)))))))=true := by decide +kernel
private theorem b248 : vale (izq (izq (izq (der (der (der (der datos)))))))=true := by decide +kernel
private theorem b249 : vale (der (izq (izq (der (der (der (der datos)))))))=true := by decide +kernel
private theorem b250 : vale (izq (der (izq (der (der (der (der datos)))))))=true := by decide +kernel
private theorem b251 : vale (der (der (izq (der (der (der (der datos)))))))=true := by decide +kernel
private theorem b252 : vale (izq (izq (der (der (der (der (der datos)))))))=true := by decide +kernel
private theorem b253 : vale (der (izq (der (der (der (der (der datos)))))))=true := by decide +kernel
private theorem b254 : vale (izq (der (der (der (der (der (der datos)))))))=true := by decide +kernel
private theorem b255 : vale (der (der (der (der (der (der (der datos)))))))=true := by decide +kernel
private theorem b127 : vale (der (der (der (der (der (der datos))))))=true := junta b254 b255
private theorem b126 : vale (izq (der (der (der (der (der datos))))))=true := junta b252 b253
private theorem b125 : vale (der (izq (der (der (der (der datos))))))=true := junta b250 b251
private theorem b124 : vale (izq (izq (der (der (der (der datos))))))=true := junta b248 b249
private theorem b123 : vale (der (der (izq (der (der (der datos))))))=true := junta b246 b247
private theorem b122 : vale (izq (der (izq (der (der (der datos))))))=true := junta b244 b245
private theorem b121 : vale (der (izq (izq (der (der (der datos))))))=true := junta b242 b243
private theorem b120 : vale (izq (izq (izq (der (der (der datos))))))=true := junta b240 b241
private theorem b119 : vale (der (der (der (izq (der (der datos))))))=true := junta b238 b239
private theorem b118 : vale (izq (der (der (izq (der (der datos))))))=true := junta b236 b237
private theorem b117 : vale (der (izq (der (izq (der (der datos))))))=true := junta b234 b235
private theorem b116 : vale (izq (izq (der (izq (der (der datos))))))=true := junta b232 b233
private theorem b115 : vale (der (der (izq (izq (der (der datos))))))=true := junta b230 b231
private theorem b114 : vale (izq (der (izq (izq (der (der datos))))))=true := junta b228 b229
private theorem b113 : vale (der (izq (izq (izq (der (der datos))))))=true := junta b226 b227
private theorem b112 : vale (izq (izq (izq (izq (der (der datos))))))=true := junta b224 b225
private theorem b111 : vale (der (der (der (der (izq (der datos))))))=true := junta b222 b223
private theorem b110 : vale (izq (der (der (der (izq (der datos))))))=true := junta b220 b221
private theorem b109 : vale (der (izq (der (der (izq (der datos))))))=true := junta b218 b219
private theorem b108 : vale (izq (izq (der (der (izq (der datos))))))=true := junta b216 b217
private theorem b107 : vale (der (der (izq (der (izq (der datos))))))=true := junta b214 b215
private theorem b106 : vale (izq (der (izq (der (izq (der datos))))))=true := junta b212 b213
private theorem b105 : vale (der (izq (izq (der (izq (der datos))))))=true := junta b210 b211
private theorem b104 : vale (izq (izq (izq (der (izq (der datos))))))=true := junta b208 b209
private theorem b103 : vale (der (der (der (izq (izq (der datos))))))=true := junta b206 b207
private theorem b102 : vale (izq (der (der (izq (izq (der datos))))))=true := junta b204 b205
private theorem b101 : vale (der (izq (der (izq (izq (der datos))))))=true := junta b202 b203
private theorem b100 : vale (izq (izq (der (izq (izq (der datos))))))=true := junta b200 b201
private theorem b99 : vale (der (der (izq (izq (izq (der datos))))))=true := junta b198 b199
private theorem b98 : vale (izq (der (izq (izq (izq (der datos))))))=true := junta b196 b197
private theorem b97 : vale (der (izq (izq (izq (izq (der datos))))))=true := junta b194 b195
private theorem b96 : vale (izq (izq (izq (izq (izq (der datos))))))=true := junta b192 b193
private theorem b95 : vale (der (der (der (der (der (izq datos))))))=true := junta b190 b191
private theorem b94 : vale (izq (der (der (der (der (izq datos))))))=true := junta b188 b189
private theorem b93 : vale (der (izq (der (der (der (izq datos))))))=true := junta b186 b187
private theorem b92 : vale (izq (izq (der (der (der (izq datos))))))=true := junta b184 b185
private theorem b91 : vale (der (der (izq (der (der (izq datos))))))=true := junta b182 b183
private theorem b90 : vale (izq (der (izq (der (der (izq datos))))))=true := junta b180 b181
private theorem b89 : vale (der (izq (izq (der (der (izq datos))))))=true := junta b178 b179
private theorem b88 : vale (izq (izq (izq (der (der (izq datos))))))=true := junta b176 b177
private theorem b87 : vale (der (der (der (izq (der (izq datos))))))=true := junta b174 b175
private theorem b86 : vale (izq (der (der (izq (der (izq datos))))))=true := junta b172 b173
private theorem b85 : vale (der (izq (der (izq (der (izq datos))))))=true := junta b170 b171
private theorem b84 : vale (izq (izq (der (izq (der (izq datos))))))=true := junta b168 b169
private theorem b83 : vale (der (der (izq (izq (der (izq datos))))))=true := junta b166 b167
private theorem b82 : vale (izq (der (izq (izq (der (izq datos))))))=true := junta b164 b165
private theorem b81 : vale (der (izq (izq (izq (der (izq datos))))))=true := junta b162 b163
private theorem b80 : vale (izq (izq (izq (izq (der (izq datos))))))=true := junta b160 b161
private theorem b79 : vale (der (der (der (der (izq (izq datos))))))=true := junta b158 b159
private theorem b78 : vale (izq (der (der (der (izq (izq datos))))))=true := junta b156 b157
private theorem b77 : vale (der (izq (der (der (izq (izq datos))))))=true := junta b154 b155
private theorem b76 : vale (izq (izq (der (der (izq (izq datos))))))=true := junta b152 b153
private theorem b75 : vale (der (der (izq (der (izq (izq datos))))))=true := junta b150 b151
private theorem b74 : vale (izq (der (izq (der (izq (izq datos))))))=true := junta b148 b149
private theorem b73 : vale (der (izq (izq (der (izq (izq datos))))))=true := junta b146 b147
private theorem b72 : vale (izq (izq (izq (der (izq (izq datos))))))=true := junta b144 b145
private theorem b71 : vale (der (der (der (izq (izq (izq datos))))))=true := junta b142 b143
private theorem b70 : vale (izq (der (der (izq (izq (izq datos))))))=true := junta b140 b141
private theorem b69 : vale (der (izq (der (izq (izq (izq datos))))))=true := junta b138 b139
private theorem b68 : vale (izq (izq (der (izq (izq (izq datos))))))=true := junta b136 b137
private theorem b67 : vale (der (der (izq (izq (izq (izq datos))))))=true := junta b134 b135
private theorem b66 : vale (izq (der (izq (izq (izq (izq datos))))))=true := junta b132 b133
private theorem b65 : vale (der (izq (izq (izq (izq (izq datos))))))=true := junta b130 b131
private theorem b64 : vale (izq (izq (izq (izq (izq (izq datos))))))=true := junta b128 b129
private theorem b63 : vale (der (der (der (der (der datos)))))=true := junta b126 b127
private theorem b62 : vale (izq (der (der (der (der datos)))))=true := junta b124 b125
private theorem b61 : vale (der (izq (der (der (der datos)))))=true := junta b122 b123
private theorem b60 : vale (izq (izq (der (der (der datos)))))=true := junta b120 b121
private theorem b59 : vale (der (der (izq (der (der datos)))))=true := junta b118 b119
private theorem b58 : vale (izq (der (izq (der (der datos)))))=true := junta b116 b117
private theorem b57 : vale (der (izq (izq (der (der datos)))))=true := junta b114 b115
private theorem b56 : vale (izq (izq (izq (der (der datos)))))=true := junta b112 b113
private theorem b55 : vale (der (der (der (izq (der datos)))))=true := junta b110 b111
private theorem b54 : vale (izq (der (der (izq (der datos)))))=true := junta b108 b109
private theorem b53 : vale (der (izq (der (izq (der datos)))))=true := junta b106 b107
private theorem b52 : vale (izq (izq (der (izq (der datos)))))=true := junta b104 b105
private theorem b51 : vale (der (der (izq (izq (der datos)))))=true := junta b102 b103
private theorem b50 : vale (izq (der (izq (izq (der datos)))))=true := junta b100 b101
private theorem b49 : vale (der (izq (izq (izq (der datos)))))=true := junta b98 b99
private theorem b48 : vale (izq (izq (izq (izq (der datos)))))=true := junta b96 b97
private theorem b47 : vale (der (der (der (der (izq datos)))))=true := junta b94 b95
private theorem b46 : vale (izq (der (der (der (izq datos)))))=true := junta b92 b93
private theorem b45 : vale (der (izq (der (der (izq datos)))))=true := junta b90 b91
private theorem b44 : vale (izq (izq (der (der (izq datos)))))=true := junta b88 b89
private theorem b43 : vale (der (der (izq (der (izq datos)))))=true := junta b86 b87
private theorem b42 : vale (izq (der (izq (der (izq datos)))))=true := junta b84 b85
private theorem b41 : vale (der (izq (izq (der (izq datos)))))=true := junta b82 b83
private theorem b40 : vale (izq (izq (izq (der (izq datos)))))=true := junta b80 b81
private theorem b39 : vale (der (der (der (izq (izq datos)))))=true := junta b78 b79
private theorem b38 : vale (izq (der (der (izq (izq datos)))))=true := junta b76 b77
private theorem b37 : vale (der (izq (der (izq (izq datos)))))=true := junta b74 b75
private theorem b36 : vale (izq (izq (der (izq (izq datos)))))=true := junta b72 b73
private theorem b35 : vale (der (der (izq (izq (izq datos)))))=true := junta b70 b71
private theorem b34 : vale (izq (der (izq (izq (izq datos)))))=true := junta b68 b69
private theorem b33 : vale (der (izq (izq (izq (izq datos)))))=true := junta b66 b67
private theorem b32 : vale (izq (izq (izq (izq (izq datos)))))=true := junta b64 b65
private theorem b31 : vale (der (der (der (der datos))))=true := junta b62 b63
private theorem b30 : vale (izq (der (der (der datos))))=true := junta b60 b61
private theorem b29 : vale (der (izq (der (der datos))))=true := junta b58 b59
private theorem b28 : vale (izq (izq (der (der datos))))=true := junta b56 b57
private theorem b27 : vale (der (der (izq (der datos))))=true := junta b54 b55
private theorem b26 : vale (izq (der (izq (der datos))))=true := junta b52 b53
private theorem b25 : vale (der (izq (izq (der datos))))=true := junta b50 b51
private theorem b24 : vale (izq (izq (izq (der datos))))=true := junta b48 b49
private theorem b23 : vale (der (der (der (izq datos))))=true := junta b46 b47
private theorem b22 : vale (izq (der (der (izq datos))))=true := junta b44 b45
private theorem b21 : vale (der (izq (der (izq datos))))=true := junta b42 b43
private theorem b20 : vale (izq (izq (der (izq datos))))=true := junta b40 b41
private theorem b19 : vale (der (der (izq (izq datos))))=true := junta b38 b39
private theorem b18 : vale (izq (der (izq (izq datos))))=true := junta b36 b37
private theorem b17 : vale (der (izq (izq (izq datos))))=true := junta b34 b35
private theorem b16 : vale (izq (izq (izq (izq datos))))=true := junta b32 b33
private theorem b15 : vale (der (der (der datos)))=true := junta b30 b31
private theorem b14 : vale (izq (der (der datos)))=true := junta b28 b29
private theorem b13 : vale (der (izq (der datos)))=true := junta b26 b27
private theorem b12 : vale (izq (izq (der datos)))=true := junta b24 b25
private theorem b11 : vale (der (der (izq datos)))=true := junta b22 b23
private theorem b10 : vale (izq (der (izq datos)))=true := junta b20 b21
private theorem b9 : vale (der (izq (izq datos)))=true := junta b18 b19
private theorem b8 : vale (izq (izq (izq datos)))=true := junta b16 b17
private theorem b7 : vale (der (der datos))=true := junta b14 b15
private theorem b6 : vale (izq (der datos))=true := junta b12 b13
private theorem b5 : vale (der (izq datos))=true := junta b10 b11
private theorem b4 : vale (izq (izq datos))=true := junta b8 b9
private theorem b3 : vale (der datos)=true := junta b6 b7
private theorem b2 : vale (izq datos)=true := junta b4 b5

theorem todas : vale datos=true := junta b2 b3

end CodexBPruebaDeTarjetas
#print axioms CodexBPruebaDeTarjetas.todas
