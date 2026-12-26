import OMAReductions.R_oeis_a387947_R2_H2_R3_H3_R1
import Mathlib

/-! Threshold split for H2 of oeis-a387947.R2.H2.R3.H3.R1 at m = 400 (cases in [251, 400]). -/

namespace OMA.R_oeis_a387947_R2_H2_R3_H3_R1_H2_R1

private theorem exists_251 (ho : Odd 251) (hnp : ¬ Nat.Prime 251) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 251 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 251 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_252 (ho : Odd 252) (hnp : ¬ Nat.Prime 252) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 252 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 252 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_253 (ho : Odd 253) (hnp : ¬ Nat.Prime 253) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 253 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 253 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨11, 23, 103, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_254 (ho : Odd 254) (hnp : ¬ Nat.Prime 254) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 254 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 254 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_255 (ho : Odd 255) (hnp : ¬ Nat.Prime 255) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 255 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 255 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 85, 89, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_256 (ho : Odd 256) (hnp : ¬ Nat.Prime 256) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 256 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 256 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_257 (ho : Odd 257) (hnp : ¬ Nat.Prime 257) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 257 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 257 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_258 (ho : Odd 258) (hnp : ¬ Nat.Prime 258) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 258 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 258 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_259 (ho : Odd 259) (hnp : ¬ Nat.Prime 259) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 259 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 259 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨7, 37, 59, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_260 (ho : Odd 260) (hnp : ¬ Nat.Prime 260) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 260 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 260 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_261 (ho : Odd 261) (hnp : ¬ Nat.Prime 261) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 261 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 261 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 87, 97, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_262 (ho : Odd 262) (hnp : ¬ Nat.Prime 262) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 262 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 262 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_263 (ho : Odd 263) (hnp : ¬ Nat.Prime 263) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 263 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 263 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_264 (ho : Odd 264) (hnp : ¬ Nat.Prime 264) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 264 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 264 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_265 (ho : Odd 265) (hnp : ¬ Nat.Prime 265) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 265 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 265 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 53, 79, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_266 (ho : Odd 266) (hnp : ¬ Nat.Prime 266) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 266 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 266 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_267 (ho : Odd 267) (hnp : ¬ Nat.Prime 267) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 267 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 267 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 89, 191, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_268 (ho : Odd 268) (hnp : ¬ Nat.Prime 268) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 268 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 268 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_269 (ho : Odd 269) (hnp : ¬ Nat.Prime 269) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 269 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 269 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_270 (ho : Odd 270) (hnp : ¬ Nat.Prime 270) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 270 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 270 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_271 (ho : Odd 271) (hnp : ¬ Nat.Prime 271) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 271 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 271 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_272 (ho : Odd 272) (hnp : ¬ Nat.Prime 272) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 272 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 272 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_273 (ho : Odd 273) (hnp : ¬ Nat.Prime 273) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 273 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 273 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 91, 101, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_274 (ho : Odd 274) (hnp : ¬ Nat.Prime 274) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 274 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 274 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_275 (ho : Odd 275) (hnp : ¬ Nat.Prime 275) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 275 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 275 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 55, 71, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_276 (ho : Odd 276) (hnp : ¬ Nat.Prime 276) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 276 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 276 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_277 (ho : Odd 277) (hnp : ¬ Nat.Prime 277) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 277 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 277 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_278 (ho : Odd 278) (hnp : ¬ Nat.Prime 278) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 278 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 278 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_279 (ho : Odd 279) (hnp : ¬ Nat.Prime 279) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 279 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 279 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 93, 109, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_280 (ho : Odd 280) (hnp : ¬ Nat.Prime 280) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 280 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 280 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_281 (ho : Odd 281) (hnp : ¬ Nat.Prime 281) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 281 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 281 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_282 (ho : Odd 282) (hnp : ¬ Nat.Prime 282) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 282 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 282 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_283 (ho : Odd 283) (hnp : ¬ Nat.Prime 283) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 283 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 283 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_284 (ho : Odd 284) (hnp : ¬ Nat.Prime 284) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 284 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 284 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_285 (ho : Odd 285) (hnp : ¬ Nat.Prime 285) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 285 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 285 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 95, 233, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨28, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_286 (ho : Odd 286) (hnp : ¬ Nat.Prime 286) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 286 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 286 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_287 (ho : Odd 287) (hnp : ¬ Nat.Prime 287) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 287 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 287 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨7, 41, 179, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_288 (ho : Odd 288) (hnp : ¬ Nat.Prime 288) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 288 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 288 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_289 (ho : Odd 289) (hnp : ¬ Nat.Prime 289) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 289 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 289 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨17, 17, 137, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨14, by norm_num⟩⟩
private theorem exists_290 (ho : Odd 290) (hnp : ¬ Nat.Prime 290) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 290 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 290 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_291 (ho : Odd 291) (hnp : ¬ Nat.Prime 291) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 291 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 291 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 97, 107, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_292 (ho : Odd 292) (hnp : ¬ Nat.Prime 292) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 292 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 292 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_293 (ho : Odd 293) (hnp : ¬ Nat.Prime 293) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 293 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 293 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_294 (ho : Odd 294) (hnp : ¬ Nat.Prime 294) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 294 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 294 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_295 (ho : Odd 295) (hnp : ¬ Nat.Prime 295) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 295 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 295 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 59, 149, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_296 (ho : Odd 296) (hnp : ¬ Nat.Prime 296) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 296 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 296 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_297 (ho : Odd 297) (hnp : ¬ Nat.Prime 297) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 297 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 297 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 99, 103, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_298 (ho : Odd 298) (hnp : ¬ Nat.Prime 298) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 298 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 298 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_299 (ho : Odd 299) (hnp : ¬ Nat.Prime 299) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 299 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 299 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨13, 23, 37, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_300 (ho : Odd 300) (hnp : ¬ Nat.Prime 300) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 300 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 300 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_301 (ho : Odd 301) (hnp : ¬ Nat.Prime 301) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 301 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 301 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨7, 43, 101, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_302 (ho : Odd 302) (hnp : ¬ Nat.Prime 302) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 302 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 302 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_303 (ho : Odd 303) (hnp : ¬ Nat.Prime 303) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 303 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 303 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 101, 227, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_304 (ho : Odd 304) (hnp : ¬ Nat.Prime 304) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 304 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 304 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_305 (ho : Odd 305) (hnp : ¬ Nat.Prime 305) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 305 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 305 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 61, 107, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_306 (ho : Odd 306) (hnp : ¬ Nat.Prime 306) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 306 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 306 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_307 (ho : Odd 307) (hnp : ¬ Nat.Prime 307) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 307 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 307 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_308 (ho : Odd 308) (hnp : ¬ Nat.Prime 308) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 308 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 308 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_309 (ho : Odd 309) (hnp : ¬ Nat.Prime 309) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 309 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 309 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 103, 107, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_310 (ho : Odd 310) (hnp : ¬ Nat.Prime 310) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 310 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 310 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_311 (ho : Odd 311) (hnp : ¬ Nat.Prime 311) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 311 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 311 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_312 (ho : Odd 312) (hnp : ¬ Nat.Prime 312) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 312 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 312 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_313 (ho : Odd 313) (hnp : ¬ Nat.Prime 313) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 313 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 313 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_314 (ho : Odd 314) (hnp : ¬ Nat.Prime 314) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 314 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 314 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_315 (ho : Odd 315) (hnp : ¬ Nat.Prime 315) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 315 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 315 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 105, 109, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_316 (ho : Odd 316) (hnp : ¬ Nat.Prime 316) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 316 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 316 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_317 (ho : Odd 317) (hnp : ¬ Nat.Prime 317) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 317 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 317 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_318 (ho : Odd 318) (hnp : ¬ Nat.Prime 318) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 318 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 318 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_319 (ho : Odd 319) (hnp : ¬ Nat.Prime 319) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 319 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 319 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨11, 29, 41, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_320 (ho : Odd 320) (hnp : ¬ Nat.Prime 320) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 320 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 320 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_321 (ho : Odd 321) (hnp : ¬ Nat.Prime 321) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 321 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 321 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 107, 233, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_322 (ho : Odd 322) (hnp : ¬ Nat.Prime 322) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 322 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 322 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_323 (ho : Odd 323) (hnp : ¬ Nat.Prime 323) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 323 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 323 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨17, 19, 37, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_324 (ho : Odd 324) (hnp : ¬ Nat.Prime 324) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 324 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 324 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_325 (ho : Odd 325) (hnp : ¬ Nat.Prime 325) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 325 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 325 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 65, 71, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_326 (ho : Odd 326) (hnp : ¬ Nat.Prime 326) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 326 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 326 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_327 (ho : Odd 327) (hnp : ¬ Nat.Prime 327) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 327 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 327 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 109, 113, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_328 (ho : Odd 328) (hnp : ¬ Nat.Prime 328) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 328 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 328 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_329 (ho : Odd 329) (hnp : ¬ Nat.Prime 329) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 329 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 329 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨7, 47, 83, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_330 (ho : Odd 330) (hnp : ¬ Nat.Prime 330) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 330 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 330 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_331 (ho : Odd 331) (hnp : ¬ Nat.Prime 331) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 331 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 331 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_332 (ho : Odd 332) (hnp : ¬ Nat.Prime 332) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 332 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 332 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_333 (ho : Odd 333) (hnp : ¬ Nat.Prime 333) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 333 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 333 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 111, 127, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_334 (ho : Odd 334) (hnp : ¬ Nat.Prime 334) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 334 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 334 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_335 (ho : Odd 335) (hnp : ¬ Nat.Prime 335) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 335 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 335 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 67, 83, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_336 (ho : Odd 336) (hnp : ¬ Nat.Prime 336) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 336 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 336 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_337 (ho : Odd 337) (hnp : ¬ Nat.Prime 337) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 337 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 337 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_338 (ho : Odd 338) (hnp : ¬ Nat.Prime 338) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 338 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 338 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_339 (ho : Odd 339) (hnp : ¬ Nat.Prime 339) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 339 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 339 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 113, 257, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨20, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_340 (ho : Odd 340) (hnp : ¬ Nat.Prime 340) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 340 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 340 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_341 (ho : Odd 341) (hnp : ¬ Nat.Prime 341) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 341 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 341 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨11, 31, 107, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_342 (ho : Odd 342) (hnp : ¬ Nat.Prime 342) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 342 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 342 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_343 (ho : Odd 343) (hnp : ¬ Nat.Prime 343) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 343 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 343 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨7, 49, 71, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_344 (ho : Odd 344) (hnp : ¬ Nat.Prime 344) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 344 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 344 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_345 (ho : Odd 345) (hnp : ¬ Nat.Prime 345) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 345 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 345 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 115, 131, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_346 (ho : Odd 346) (hnp : ¬ Nat.Prime 346) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 346 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 346 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_347 (ho : Odd 347) (hnp : ¬ Nat.Prime 347) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 347 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 347 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_348 (ho : Odd 348) (hnp : ¬ Nat.Prime 348) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 348 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 348 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_349 (ho : Odd 349) (hnp : ¬ Nat.Prime 349) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 349 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 349 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_350 (ho : Odd 350) (hnp : ¬ Nat.Prime 350) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 350 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 350 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_351 (ho : Odd 351) (hnp : ¬ Nat.Prime 351) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 351 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 351 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 117, 127, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_352 (ho : Odd 352) (hnp : ¬ Nat.Prime 352) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 352 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 352 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_353 (ho : Odd 353) (hnp : ¬ Nat.Prime 353) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 353 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 353 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_354 (ho : Odd 354) (hnp : ¬ Nat.Prime 354) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 354 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 354 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_355 (ho : Odd 355) (hnp : ¬ Nat.Prime 355) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 355 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 355 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 71, 97, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_356 (ho : Odd 356) (hnp : ¬ Nat.Prime 356) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 356 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 356 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_357 (ho : Odd 357) (hnp : ¬ Nat.Prime 357) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 357 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 357 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 119, 251, 227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_358 (ho : Odd 358) (hnp : ¬ Nat.Prime 358) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 358 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 358 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_359 (ho : Odd 359) (hnp : ¬ Nat.Prime 359) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 359 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 359 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_360 (ho : Odd 360) (hnp : ¬ Nat.Prime 360) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 360 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 360 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_361 (ho : Odd 361) (hnp : ¬ Nat.Prime 361) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 361 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 361 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨19, 19, 229, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨22, by norm_num⟩⟩
private theorem exists_362 (ho : Odd 362) (hnp : ¬ Nat.Prime 362) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 362 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 362 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_363 (ho : Odd 363) (hnp : ¬ Nat.Prime 363) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 363 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 363 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 121, 131, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_364 (ho : Odd 364) (hnp : ¬ Nat.Prime 364) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 364 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 364 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_365 (ho : Odd 365) (hnp : ¬ Nat.Prime 365) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 365 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 365 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 73, 89, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_366 (ho : Odd 366) (hnp : ¬ Nat.Prime 366) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 366 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 366 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_367 (ho : Odd 367) (hnp : ¬ Nat.Prime 367) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 367 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 367 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_368 (ho : Odd 368) (hnp : ¬ Nat.Prime 368) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 368 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 368 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_369 (ho : Odd 369) (hnp : ¬ Nat.Prime 369) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 369 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 369 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 123, 139, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_370 (ho : Odd 370) (hnp : ¬ Nat.Prime 370) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 370 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 370 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_371 (ho : Odd 371) (hnp : ¬ Nat.Prime 371) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 371 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 371 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨7, 53, 61, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_372 (ho : Odd 372) (hnp : ¬ Nat.Prime 372) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 372 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 372 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_373 (ho : Odd 373) (hnp : ¬ Nat.Prime 373) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 373 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 373 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_374 (ho : Odd 374) (hnp : ¬ Nat.Prime 374) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 374 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 374 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_375 (ho : Odd 375) (hnp : ¬ Nat.Prime 375) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 375 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 375 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 125, 263, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_376 (ho : Odd 376) (hnp : ¬ Nat.Prime 376) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 376 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 376 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_377 (ho : Odd 377) (hnp : ¬ Nat.Prime 377) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 377 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 377 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨13, 29, 43, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_378 (ho : Odd 378) (hnp : ¬ Nat.Prime 378) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 378 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 378 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_379 (ho : Odd 379) (hnp : ¬ Nat.Prime 379) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 379 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 379 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_380 (ho : Odd 380) (hnp : ¬ Nat.Prime 380) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 380 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 380 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_381 (ho : Odd 381) (hnp : ¬ Nat.Prime 381) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 381 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 381 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 127, 149, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_382 (ho : Odd 382) (hnp : ¬ Nat.Prime 382) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 382 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 382 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_383 (ho : Odd 383) (hnp : ¬ Nat.Prime 383) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 383 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 383 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_384 (ho : Odd 384) (hnp : ¬ Nat.Prime 384) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 384 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 384 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_385 (ho : Odd 385) (hnp : ¬ Nat.Prime 385) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 385 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 385 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 77, 83, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_386 (ho : Odd 386) (hnp : ¬ Nat.Prime 386) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 386 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 386 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_387 (ho : Odd 387) (hnp : ¬ Nat.Prime 387) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 387 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 387 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 129, 151, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_388 (ho : Odd 388) (hnp : ¬ Nat.Prime 388) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 388 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 388 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_389 (ho : Odd 389) (hnp : ¬ Nat.Prime 389) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 389 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 389 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_390 (ho : Odd 390) (hnp : ¬ Nat.Prime 390) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 390 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 390 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_391 (ho : Odd 391) (hnp : ¬ Nat.Prime 391) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 391 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 391 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨17, 23, 41, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_392 (ho : Odd 392) (hnp : ¬ Nat.Prime 392) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 392 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 392 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_393 (ho : Odd 393) (hnp : ¬ Nat.Prime 393) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 393 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 393 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 131, 269, 257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_394 (ho : Odd 394) (hnp : ¬ Nat.Prime 394) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 394 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 394 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_395 (ho : Odd 395) (hnp : ¬ Nat.Prime 395) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 395 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 395 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨5, 79, 179, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_396 (ho : Odd 396) (hnp : ¬ Nat.Prime 396) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 396 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 396 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_397 (ho : Odd 397) (hnp : ¬ Nat.Prime 397) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 397 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 397 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd (by norm_num) hnp
private theorem exists_398 (ho : Odd 398) (hnp : ¬ Nat.Prime 398) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 398 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 398 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)
private theorem exists_399 (ho : Odd 399) (hnp : ¬ Nat.Prime 399) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 399 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 399 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  ⟨3, 133, 137, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
private theorem exists_400 (ho : Odd 400) (hnp : ¬ Nat.Prime 400) : ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ 400 = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 400 ∧ a ∣ r - s ∧ b ∣ r + s - 2 :=
  absurd ho (by decide)

private theorem block_251_275 (m : ℕ) (hlo : 251 ≤ m) (hhi : m ≤ 275) (h0 : Odd m) (h1 : ¬ Nat.Prime m) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
  · exact exists_251 h0 h1
  · exact exists_252 h0 h1
  · exact exists_253 h0 h1
  · exact exists_254 h0 h1
  · exact exists_255 h0 h1
  · exact exists_256 h0 h1
  · exact exists_257 h0 h1
  · exact exists_258 h0 h1
  · exact exists_259 h0 h1
  · exact exists_260 h0 h1
  · exact exists_261 h0 h1
  · exact exists_262 h0 h1
  · exact exists_263 h0 h1
  · exact exists_264 h0 h1
  · exact exists_265 h0 h1
  · exact exists_266 h0 h1
  · exact exists_267 h0 h1
  · exact exists_268 h0 h1
  · exact exists_269 h0 h1
  · exact exists_270 h0 h1
  · exact exists_271 h0 h1
  · exact exists_272 h0 h1
  · exact exists_273 h0 h1
  · exact exists_274 h0 h1
  · exact exists_275 h0 h1
private theorem block_276_300 (m : ℕ) (hlo : 276 ≤ m) (hhi : m ≤ 300) (h0 : Odd m) (h1 : ¬ Nat.Prime m) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
  · exact exists_276 h0 h1
  · exact exists_277 h0 h1
  · exact exists_278 h0 h1
  · exact exists_279 h0 h1
  · exact exists_280 h0 h1
  · exact exists_281 h0 h1
  · exact exists_282 h0 h1
  · exact exists_283 h0 h1
  · exact exists_284 h0 h1
  · exact exists_285 h0 h1
  · exact exists_286 h0 h1
  · exact exists_287 h0 h1
  · exact exists_288 h0 h1
  · exact exists_289 h0 h1
  · exact exists_290 h0 h1
  · exact exists_291 h0 h1
  · exact exists_292 h0 h1
  · exact exists_293 h0 h1
  · exact exists_294 h0 h1
  · exact exists_295 h0 h1
  · exact exists_296 h0 h1
  · exact exists_297 h0 h1
  · exact exists_298 h0 h1
  · exact exists_299 h0 h1
  · exact exists_300 h0 h1
private theorem block_301_325 (m : ℕ) (hlo : 301 ≤ m) (hhi : m ≤ 325) (h0 : Odd m) (h1 : ¬ Nat.Prime m) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
  · exact exists_301 h0 h1
  · exact exists_302 h0 h1
  · exact exists_303 h0 h1
  · exact exists_304 h0 h1
  · exact exists_305 h0 h1
  · exact exists_306 h0 h1
  · exact exists_307 h0 h1
  · exact exists_308 h0 h1
  · exact exists_309 h0 h1
  · exact exists_310 h0 h1
  · exact exists_311 h0 h1
  · exact exists_312 h0 h1
  · exact exists_313 h0 h1
  · exact exists_314 h0 h1
  · exact exists_315 h0 h1
  · exact exists_316 h0 h1
  · exact exists_317 h0 h1
  · exact exists_318 h0 h1
  · exact exists_319 h0 h1
  · exact exists_320 h0 h1
  · exact exists_321 h0 h1
  · exact exists_322 h0 h1
  · exact exists_323 h0 h1
  · exact exists_324 h0 h1
  · exact exists_325 h0 h1
private theorem block_326_350 (m : ℕ) (hlo : 326 ≤ m) (hhi : m ≤ 350) (h0 : Odd m) (h1 : ¬ Nat.Prime m) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
  · exact exists_326 h0 h1
  · exact exists_327 h0 h1
  · exact exists_328 h0 h1
  · exact exists_329 h0 h1
  · exact exists_330 h0 h1
  · exact exists_331 h0 h1
  · exact exists_332 h0 h1
  · exact exists_333 h0 h1
  · exact exists_334 h0 h1
  · exact exists_335 h0 h1
  · exact exists_336 h0 h1
  · exact exists_337 h0 h1
  · exact exists_338 h0 h1
  · exact exists_339 h0 h1
  · exact exists_340 h0 h1
  · exact exists_341 h0 h1
  · exact exists_342 h0 h1
  · exact exists_343 h0 h1
  · exact exists_344 h0 h1
  · exact exists_345 h0 h1
  · exact exists_346 h0 h1
  · exact exists_347 h0 h1
  · exact exists_348 h0 h1
  · exact exists_349 h0 h1
  · exact exists_350 h0 h1
private theorem block_351_375 (m : ℕ) (hlo : 351 ≤ m) (hhi : m ≤ 375) (h0 : Odd m) (h1 : ¬ Nat.Prime m) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
  · exact exists_351 h0 h1
  · exact exists_352 h0 h1
  · exact exists_353 h0 h1
  · exact exists_354 h0 h1
  · exact exists_355 h0 h1
  · exact exists_356 h0 h1
  · exact exists_357 h0 h1
  · exact exists_358 h0 h1
  · exact exists_359 h0 h1
  · exact exists_360 h0 h1
  · exact exists_361 h0 h1
  · exact exists_362 h0 h1
  · exact exists_363 h0 h1
  · exact exists_364 h0 h1
  · exact exists_365 h0 h1
  · exact exists_366 h0 h1
  · exact exists_367 h0 h1
  · exact exists_368 h0 h1
  · exact exists_369 h0 h1
  · exact exists_370 h0 h1
  · exact exists_371 h0 h1
  · exact exists_372 h0 h1
  · exact exists_373 h0 h1
  · exact exists_374 h0 h1
  · exact exists_375 h0 h1
private theorem block_376_400 (m : ℕ) (hlo : 376 ≤ m) (hhi : m ≤ 400) (h0 : Odd m) (h1 : ¬ Nat.Prime m) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  interval_cases m
  · exact exists_376 h0 h1
  · exact exists_377 h0 h1
  · exact exists_378 h0 h1
  · exact exists_379 h0 h1
  · exact exists_380 h0 h1
  · exact exists_381 h0 h1
  · exact exists_382 h0 h1
  · exact exists_383 h0 h1
  · exact exists_384 h0 h1
  · exact exists_385 h0 h1
  · exact exists_386 h0 h1
  · exact exists_387 h0 h1
  · exact exists_388 h0 h1
  · exact exists_389 h0 h1
  · exact exists_390 h0 h1
  · exact exists_391 h0 h1
  · exact exists_392 h0 h1
  · exact exists_393 h0 h1
  · exact exists_394 h0 h1
  · exact exists_395 h0 h1
  · exact exists_396 h0 h1
  · exact exists_397 h0 h1
  · exact exists_398 h0 h1
  · exact exists_399 h0 h1
  · exact exists_400 h0 h1

private theorem of_range (m : ℕ) (hlo : 251 ≤ m) (hN : m ≤ 400) (h0 : Odd m) (h1 : ¬ Nat.Prime m) :
    ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2 := by
  rcases Nat.lt_or_ge m 276 with h276 | h276
  · exact block_251_275 m hlo (Nat.lt_succ_iff.mp h276) h0 h1
  rcases Nat.lt_or_ge m 301 with h301 | h301
  · exact block_276_300 m h276 (Nat.lt_succ_iff.mp h301) h0 h1
  rcases Nat.lt_or_ge m 326 with h326 | h326
  · exact block_301_325 m h301 (Nat.lt_succ_iff.mp h326) h0 h1
  rcases Nat.lt_or_ge m 351 with h351 | h351
  · exact block_326_350 m h326 (Nat.lt_succ_iff.mp h351) h0 h1
  rcases Nat.lt_or_ge m 376 with h376 | h376
  · exact block_351_375 m h351 (Nat.lt_succ_iff.mp h376) h0 h1
  exact block_376_400 m h376 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 250 < m → m ≤ 400 → Odd m → ¬ Nat.Prime m → ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2

def H2 : Prop := ∀ m : ℕ, 400 < m → Odd m → ¬ Nat.Prime m → ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 251 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a387947_R2_H2_R3_H3_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 400
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a387947_R2_H2_R3_H3_R1_H2_R1
