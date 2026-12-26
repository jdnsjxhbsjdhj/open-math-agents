import OMAReductions.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a182481.R1.H2.R1.H2.R1.H2.R1 at n = 3300 (cases in [3151, 3300]). -/

namespace OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3151 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3151 - 1) ∧ Nat.Prime (6 * k * 3151 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3152 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3152 - 1) ∧ Nat.Prime (6 * k * 3152 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3153 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3153 - 1) ∧ Nat.Prime (6 * k * 3153 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3154 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3154 - 1) ∧ Nat.Prime (6 * k * 3154 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3155 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3155 - 1) ∧ Nat.Prime (6 * k * 3155 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3156 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3156 - 1) ∧ Nat.Prime (6 * k * 3156 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3157 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3157 - 1) ∧ Nat.Prime (6 * k * 3157 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3158 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3158 - 1) ∧ Nat.Prime (6 * k * 3158 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3159 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3159 - 1) ∧ Nat.Prime (6 * k * 3159 + 1) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3160 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3160 - 1) ∧ Nat.Prime (6 * k * 3160 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3161 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3161 - 1) ∧ Nat.Prime (6 * k * 3161 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3162 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3162 - 1) ∧ Nat.Prime (6 * k * 3162 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3163 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3163 - 1) ∧ Nat.Prime (6 * k * 3163 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3164 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3164 - 1) ∧ Nat.Prime (6 * k * 3164 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3165 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3165 - 1) ∧ Nat.Prime (6 * k * 3165 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3166 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3166 - 1) ∧ Nat.Prime (6 * k * 3166 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3167 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3167 - 1) ∧ Nat.Prime (6 * k * 3167 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3168 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3168 - 1) ∧ Nat.Prime (6 * k * 3168 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3169 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3169 - 1) ∧ Nat.Prime (6 * k * 3169 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3170 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3170 - 1) ∧ Nat.Prime (6 * k * 3170 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3171 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3171 - 1) ∧ Nat.Prime (6 * k * 3171 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3172 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3172 - 1) ∧ Nat.Prime (6 * k * 3172 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3173 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3173 - 1) ∧ Nat.Prime (6 * k * 3173 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3174 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3174 - 1) ∧ Nat.Prime (6 * k * 3174 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3175 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3175 - 1) ∧ Nat.Prime (6 * k * 3175 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3176 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3176 - 1) ∧ Nat.Prime (6 * k * 3176 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3177 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3177 - 1) ∧ Nat.Prime (6 * k * 3177 + 1) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3178 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3178 - 1) ∧ Nat.Prime (6 * k * 3178 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3179 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3179 - 1) ∧ Nat.Prime (6 * k * 3179 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3180 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3180 - 1) ∧ Nat.Prime (6 * k * 3180 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3181 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3181 - 1) ∧ Nat.Prime (6 * k * 3181 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3182 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3182 - 1) ∧ Nat.Prime (6 * k * 3182 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3183 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3183 - 1) ∧ Nat.Prime (6 * k * 3183 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3184 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3184 - 1) ∧ Nat.Prime (6 * k * 3184 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3185 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3185 - 1) ∧ Nat.Prime (6 * k * 3185 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3186 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3186 - 1) ∧ Nat.Prime (6 * k * 3186 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3187 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3187 - 1) ∧ Nat.Prime (6 * k * 3187 + 1) :=
  ⟨65, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3188 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3188 - 1) ∧ Nat.Prime (6 * k * 3188 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3189 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3189 - 1) ∧ Nat.Prime (6 * k * 3189 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3190 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3190 - 1) ∧ Nat.Prime (6 * k * 3190 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3191 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3191 - 1) ∧ Nat.Prime (6 * k * 3191 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3192 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3192 - 1) ∧ Nat.Prime (6 * k * 3192 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3193 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3193 - 1) ∧ Nat.Prime (6 * k * 3193 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3194 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3194 - 1) ∧ Nat.Prime (6 * k * 3194 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3195 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3195 - 1) ∧ Nat.Prime (6 * k * 3195 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3196 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3196 - 1) ∧ Nat.Prime (6 * k * 3196 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3197 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3197 - 1) ∧ Nat.Prime (6 * k * 3197 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3198 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3198 - 1) ∧ Nat.Prime (6 * k * 3198 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3199 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3199 - 1) ∧ Nat.Prime (6 * k * 3199 + 1) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3200 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3200 - 1) ∧ Nat.Prime (6 * k * 3200 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3201 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3201 - 1) ∧ Nat.Prime (6 * k * 3201 + 1) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3202 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3202 - 1) ∧ Nat.Prime (6 * k * 3202 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3203 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3203 - 1) ∧ Nat.Prime (6 * k * 3203 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3204 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3204 - 1) ∧ Nat.Prime (6 * k * 3204 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3205 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3205 - 1) ∧ Nat.Prime (6 * k * 3205 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3206 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3206 - 1) ∧ Nat.Prime (6 * k * 3206 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3207 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3207 - 1) ∧ Nat.Prime (6 * k * 3207 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3208 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3208 - 1) ∧ Nat.Prime (6 * k * 3208 + 1) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3209 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3209 - 1) ∧ Nat.Prime (6 * k * 3209 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3210 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3210 - 1) ∧ Nat.Prime (6 * k * 3210 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3211 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3211 - 1) ∧ Nat.Prime (6 * k * 3211 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3212 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3212 - 1) ∧ Nat.Prime (6 * k * 3212 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3213 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3213 - 1) ∧ Nat.Prime (6 * k * 3213 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3214 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3214 - 1) ∧ Nat.Prime (6 * k * 3214 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3215 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3215 - 1) ∧ Nat.Prime (6 * k * 3215 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3216 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3216 - 1) ∧ Nat.Prime (6 * k * 3216 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3217 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3217 - 1) ∧ Nat.Prime (6 * k * 3217 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3218 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3218 - 1) ∧ Nat.Prime (6 * k * 3218 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3219 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3219 - 1) ∧ Nat.Prime (6 * k * 3219 + 1) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3220 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3220 - 1) ∧ Nat.Prime (6 * k * 3220 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3221 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3221 - 1) ∧ Nat.Prime (6 * k * 3221 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3222 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3222 - 1) ∧ Nat.Prime (6 * k * 3222 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3223 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3223 - 1) ∧ Nat.Prime (6 * k * 3223 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3224 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3224 - 1) ∧ Nat.Prime (6 * k * 3224 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3225 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3225 - 1) ∧ Nat.Prime (6 * k * 3225 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3226 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3226 - 1) ∧ Nat.Prime (6 * k * 3226 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3227 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3227 - 1) ∧ Nat.Prime (6 * k * 3227 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3228 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3228 - 1) ∧ Nat.Prime (6 * k * 3228 + 1) :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3229 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3229 - 1) ∧ Nat.Prime (6 * k * 3229 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3230 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3230 - 1) ∧ Nat.Prime (6 * k * 3230 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3231 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3231 - 1) ∧ Nat.Prime (6 * k * 3231 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3232 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3232 - 1) ∧ Nat.Prime (6 * k * 3232 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3233 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3233 - 1) ∧ Nat.Prime (6 * k * 3233 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3234 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3234 - 1) ∧ Nat.Prime (6 * k * 3234 + 1) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3235 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3235 - 1) ∧ Nat.Prime (6 * k * 3235 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3236 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3236 - 1) ∧ Nat.Prime (6 * k * 3236 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3237 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3237 - 1) ∧ Nat.Prime (6 * k * 3237 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3238 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3238 - 1) ∧ Nat.Prime (6 * k * 3238 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3239 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3239 - 1) ∧ Nat.Prime (6 * k * 3239 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3240 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3240 - 1) ∧ Nat.Prime (6 * k * 3240 + 1) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3241 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3241 - 1) ∧ Nat.Prime (6 * k * 3241 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3242 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3242 - 1) ∧ Nat.Prime (6 * k * 3242 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3243 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3243 - 1) ∧ Nat.Prime (6 * k * 3243 + 1) :=
  ⟨50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3244 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3244 - 1) ∧ Nat.Prime (6 * k * 3244 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3245 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3245 - 1) ∧ Nat.Prime (6 * k * 3245 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3246 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3246 - 1) ∧ Nat.Prime (6 * k * 3246 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3247 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3247 - 1) ∧ Nat.Prime (6 * k * 3247 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3248 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3248 - 1) ∧ Nat.Prime (6 * k * 3248 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3249 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3249 - 1) ∧ Nat.Prime (6 * k * 3249 + 1) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3250 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3250 - 1) ∧ Nat.Prime (6 * k * 3250 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3251 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3251 - 1) ∧ Nat.Prime (6 * k * 3251 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3252 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3252 - 1) ∧ Nat.Prime (6 * k * 3252 + 1) :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3253 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3253 - 1) ∧ Nat.Prime (6 * k * 3253 + 1) :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3254 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3254 - 1) ∧ Nat.Prime (6 * k * 3254 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3255 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3255 - 1) ∧ Nat.Prime (6 * k * 3255 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3256 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3256 - 1) ∧ Nat.Prime (6 * k * 3256 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3257 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3257 - 1) ∧ Nat.Prime (6 * k * 3257 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3258 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3258 - 1) ∧ Nat.Prime (6 * k * 3258 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3259 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3259 - 1) ∧ Nat.Prime (6 * k * 3259 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3260 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3260 - 1) ∧ Nat.Prime (6 * k * 3260 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3261 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3261 - 1) ∧ Nat.Prime (6 * k * 3261 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3262 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3262 - 1) ∧ Nat.Prime (6 * k * 3262 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3263 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3263 - 1) ∧ Nat.Prime (6 * k * 3263 + 1) :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3264 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3264 - 1) ∧ Nat.Prime (6 * k * 3264 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3265 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3265 - 1) ∧ Nat.Prime (6 * k * 3265 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3266 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3266 - 1) ∧ Nat.Prime (6 * k * 3266 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3267 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3267 - 1) ∧ Nat.Prime (6 * k * 3267 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3268 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3268 - 1) ∧ Nat.Prime (6 * k * 3268 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3269 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3269 - 1) ∧ Nat.Prime (6 * k * 3269 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3270 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3270 - 1) ∧ Nat.Prime (6 * k * 3270 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3271 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3271 - 1) ∧ Nat.Prime (6 * k * 3271 + 1) :=
  ⟨78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3272 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3272 - 1) ∧ Nat.Prime (6 * k * 3272 + 1) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3273 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3273 - 1) ∧ Nat.Prime (6 * k * 3273 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3274 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3274 - 1) ∧ Nat.Prime (6 * k * 3274 + 1) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3275 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3275 - 1) ∧ Nat.Prime (6 * k * 3275 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3276 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3276 - 1) ∧ Nat.Prime (6 * k * 3276 + 1) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3277 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3277 - 1) ∧ Nat.Prime (6 * k * 3277 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3278 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3278 - 1) ∧ Nat.Prime (6 * k * 3278 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3279 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3279 - 1) ∧ Nat.Prime (6 * k * 3279 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3280 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3280 - 1) ∧ Nat.Prime (6 * k * 3280 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3281 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3281 - 1) ∧ Nat.Prime (6 * k * 3281 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3282 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3282 - 1) ∧ Nat.Prime (6 * k * 3282 + 1) :=
  ⟨70, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3283 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3283 - 1) ∧ Nat.Prime (6 * k * 3283 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3284 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3284 - 1) ∧ Nat.Prime (6 * k * 3284 + 1) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3285 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3285 - 1) ∧ Nat.Prime (6 * k * 3285 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3286 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3286 - 1) ∧ Nat.Prime (6 * k * 3286 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3287 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3287 - 1) ∧ Nat.Prime (6 * k * 3287 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3288 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3288 - 1) ∧ Nat.Prime (6 * k * 3288 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3289 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3289 - 1) ∧ Nat.Prime (6 * k * 3289 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3290 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3290 - 1) ∧ Nat.Prime (6 * k * 3290 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3291 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3291 - 1) ∧ Nat.Prime (6 * k * 3291 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3292 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3292 - 1) ∧ Nat.Prime (6 * k * 3292 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3293 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3293 - 1) ∧ Nat.Prime (6 * k * 3293 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3294 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3294 - 1) ∧ Nat.Prime (6 * k * 3294 + 1) :=
  ⟨115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3295 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3295 - 1) ∧ Nat.Prime (6 * k * 3295 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3296 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3296 - 1) ∧ Nat.Prime (6 * k * 3296 + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3297 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3297 - 1) ∧ Nat.Prime (6 * k * 3297 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3298 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3298 - 1) ∧ Nat.Prime (6 * k * 3298 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3299 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3299 - 1) ∧ Nat.Prime (6 * k * 3299 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3300 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3300 - 1) ∧ Nat.Prime (6 * k * 3300 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩

private theorem block_3151_3175 (n : ℕ) (hlo : 3151 ≤ n) (hhi : n ≤ 3175) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3151
  · exact exists_3152
  · exact exists_3153
  · exact exists_3154
  · exact exists_3155
  · exact exists_3156
  · exact exists_3157
  · exact exists_3158
  · exact exists_3159
  · exact exists_3160
  · exact exists_3161
  · exact exists_3162
  · exact exists_3163
  · exact exists_3164
  · exact exists_3165
  · exact exists_3166
  · exact exists_3167
  · exact exists_3168
  · exact exists_3169
  · exact exists_3170
  · exact exists_3171
  · exact exists_3172
  · exact exists_3173
  · exact exists_3174
  · exact exists_3175
private theorem block_3176_3200 (n : ℕ) (hlo : 3176 ≤ n) (hhi : n ≤ 3200) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3176
  · exact exists_3177
  · exact exists_3178
  · exact exists_3179
  · exact exists_3180
  · exact exists_3181
  · exact exists_3182
  · exact exists_3183
  · exact exists_3184
  · exact exists_3185
  · exact exists_3186
  · exact exists_3187
  · exact exists_3188
  · exact exists_3189
  · exact exists_3190
  · exact exists_3191
  · exact exists_3192
  · exact exists_3193
  · exact exists_3194
  · exact exists_3195
  · exact exists_3196
  · exact exists_3197
  · exact exists_3198
  · exact exists_3199
  · exact exists_3200
private theorem block_3201_3225 (n : ℕ) (hlo : 3201 ≤ n) (hhi : n ≤ 3225) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3201
  · exact exists_3202
  · exact exists_3203
  · exact exists_3204
  · exact exists_3205
  · exact exists_3206
  · exact exists_3207
  · exact exists_3208
  · exact exists_3209
  · exact exists_3210
  · exact exists_3211
  · exact exists_3212
  · exact exists_3213
  · exact exists_3214
  · exact exists_3215
  · exact exists_3216
  · exact exists_3217
  · exact exists_3218
  · exact exists_3219
  · exact exists_3220
  · exact exists_3221
  · exact exists_3222
  · exact exists_3223
  · exact exists_3224
  · exact exists_3225
private theorem block_3226_3250 (n : ℕ) (hlo : 3226 ≤ n) (hhi : n ≤ 3250) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3226
  · exact exists_3227
  · exact exists_3228
  · exact exists_3229
  · exact exists_3230
  · exact exists_3231
  · exact exists_3232
  · exact exists_3233
  · exact exists_3234
  · exact exists_3235
  · exact exists_3236
  · exact exists_3237
  · exact exists_3238
  · exact exists_3239
  · exact exists_3240
  · exact exists_3241
  · exact exists_3242
  · exact exists_3243
  · exact exists_3244
  · exact exists_3245
  · exact exists_3246
  · exact exists_3247
  · exact exists_3248
  · exact exists_3249
  · exact exists_3250
private theorem block_3251_3275 (n : ℕ) (hlo : 3251 ≤ n) (hhi : n ≤ 3275) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3251
  · exact exists_3252
  · exact exists_3253
  · exact exists_3254
  · exact exists_3255
  · exact exists_3256
  · exact exists_3257
  · exact exists_3258
  · exact exists_3259
  · exact exists_3260
  · exact exists_3261
  · exact exists_3262
  · exact exists_3263
  · exact exists_3264
  · exact exists_3265
  · exact exists_3266
  · exact exists_3267
  · exact exists_3268
  · exact exists_3269
  · exact exists_3270
  · exact exists_3271
  · exact exists_3272
  · exact exists_3273
  · exact exists_3274
  · exact exists_3275
private theorem block_3276_3300 (n : ℕ) (hlo : 3276 ≤ n) (hhi : n ≤ 3300) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3276
  · exact exists_3277
  · exact exists_3278
  · exact exists_3279
  · exact exists_3280
  · exact exists_3281
  · exact exists_3282
  · exact exists_3283
  · exact exists_3284
  · exact exists_3285
  · exact exists_3286
  · exact exists_3287
  · exact exists_3288
  · exact exists_3289
  · exact exists_3290
  · exact exists_3291
  · exact exists_3292
  · exact exists_3293
  · exact exists_3294
  · exact exists_3295
  · exact exists_3296
  · exact exists_3297
  · exact exists_3298
  · exact exists_3299
  · exact exists_3300

private theorem of_range (n : ℕ) (hlo : 3151 ≤ n) (hN : n ≤ 3300) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  rcases Nat.lt_or_ge n 3176 with h3176 | h3176
  · exact block_3151_3175 n hlo (Nat.lt_succ_iff.mp h3176)
  rcases Nat.lt_or_ge n 3201 with h3201 | h3201
  · exact block_3176_3200 n h3176 (Nat.lt_succ_iff.mp h3201)
  rcases Nat.lt_or_ge n 3226 with h3226 | h3226
  · exact block_3201_3225 n h3201 (Nat.lt_succ_iff.mp h3226)
  rcases Nat.lt_or_ge n 3251 with h3251 | h3251
  · exact block_3226_3250 n h3226 (Nat.lt_succ_iff.mp h3251)
  rcases Nat.lt_or_ge n 3276 with h3276 | h3276
  · exact block_3251_3275 n h3251 (Nat.lt_succ_iff.mp h3276)
  exact block_3276_3300 n h3276 hN

def H1 : Prop := ∀ n : ℕ, 3150 < n → n ≤ 3300 → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

def H2 : Prop := ∀ n : ℕ, 3300 < n → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3151 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1
