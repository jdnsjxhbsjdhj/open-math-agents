import OMAReductions.R_oeis_a092940_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a092940.R1.H2.R1.H2.R1 at m = 390 (cases in [241, 390]). -/

namespace OMA.R_oeis_a092940_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_241 (hp : Nat.Prime (6 * 241 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 241 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 241 ∧ Nat.Prime (6 * (241 - d) + 5) ∧ Nat.Prime (6 * (241 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_242 (hp : Nat.Prime (6 * 242 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 242 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 242 ∧ Nat.Prime (6 * (242 - d) + 5) ∧ Nat.Prime (6 * (242 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_243 (hp : Nat.Prime (6 * 243 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 243 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 243 ∧ Nat.Prime (6 * (243 - d) + 5) ∧ Nat.Prime (6 * (243 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_244 (hp : Nat.Prime (6 * 244 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 244 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 244 ∧ Nat.Prime (6 * (244 - d) + 5) ∧ Nat.Prime (6 * (244 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_245 (hp : Nat.Prime (6 * 245 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 245 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 245 ∧ Nat.Prime (6 * (245 - d) + 5) ∧ Nat.Prime (6 * (245 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_246 (hp : Nat.Prime (6 * 246 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 246 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 246 ∧ Nat.Prime (6 * (246 - d) + 5) ∧ Nat.Prime (6 * (246 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_247 (hp : Nat.Prime (6 * 247 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 247 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 247 ∧ Nat.Prime (6 * (247 - d) + 5) ∧ Nat.Prime (6 * (247 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_248 (hp : Nat.Prime (6 * 248 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 248 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 248 ∧ Nat.Prime (6 * (248 - d) + 5) ∧ Nat.Prime (6 * (248 + d) + 5) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_249 (hp : Nat.Prime (6 * 249 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 249 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 249 ∧ Nat.Prime (6 * (249 - d) + 5) ∧ Nat.Prime (6 * (249 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_250 (hp : Nat.Prime (6 * 250 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 250 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 250 ∧ Nat.Prime (6 * (250 - d) + 5) ∧ Nat.Prime (6 * (250 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_251 (hp : Nat.Prime (6 * 251 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 251 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 251 ∧ Nat.Prime (6 * (251 - d) + 5) ∧ Nat.Prime (6 * (251 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_252 (hp : Nat.Prime (6 * 252 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 252 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 252 ∧ Nat.Prime (6 * (252 - d) + 5) ∧ Nat.Prime (6 * (252 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_253 (hp : Nat.Prime (6 * 253 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 253 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 253 ∧ Nat.Prime (6 * (253 - d) + 5) ∧ Nat.Prime (6 * (253 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_254 (hp : Nat.Prime (6 * 254 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 254 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 254 ∧ Nat.Prime (6 * (254 - d) + 5) ∧ Nat.Prime (6 * (254 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_255 (hp : Nat.Prime (6 * 255 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 255 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 255 ∧ Nat.Prime (6 * (255 - d) + 5) ∧ Nat.Prime (6 * (255 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_256 (hp : Nat.Prime (6 * 256 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 256 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 256 ∧ Nat.Prime (6 * (256 - d) + 5) ∧ Nat.Prime (6 * (256 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_257 (hp : Nat.Prime (6 * 257 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 257 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 257 ∧ Nat.Prime (6 * (257 - d) + 5) ∧ Nat.Prime (6 * (257 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_258 (hp : Nat.Prime (6 * 258 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 258 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 258 ∧ Nat.Prime (6 * (258 - d) + 5) ∧ Nat.Prime (6 * (258 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_259 (hp : Nat.Prime (6 * 259 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 259 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 259 ∧ Nat.Prime (6 * (259 - d) + 5) ∧ Nat.Prime (6 * (259 + d) + 5) :=
  ⟨8, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_260 (hp : Nat.Prime (6 * 260 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 260 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 260 ∧ Nat.Prime (6 * (260 - d) + 5) ∧ Nat.Prime (6 * (260 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_261 (hp : Nat.Prime (6 * 261 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 261 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 261 ∧ Nat.Prime (6 * (261 - d) + 5) ∧ Nat.Prime (6 * (261 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_262 (hp : Nat.Prime (6 * 262 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 262 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 262 ∧ Nat.Prime (6 * (262 - d) + 5) ∧ Nat.Prime (6 * (262 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_263 (hp : Nat.Prime (6 * 263 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 263 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 263 ∧ Nat.Prime (6 * (263 - d) + 5) ∧ Nat.Prime (6 * (263 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_264 (hp : Nat.Prime (6 * 264 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 264 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 264 ∧ Nat.Prime (6 * (264 - d) + 5) ∧ Nat.Prime (6 * (264 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_265 (hp : Nat.Prime (6 * 265 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 265 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 265 ∧ Nat.Prime (6 * (265 - d) + 5) ∧ Nat.Prime (6 * (265 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_266 (hp : Nat.Prime (6 * 266 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 266 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 266 ∧ Nat.Prime (6 * (266 - d) + 5) ∧ Nat.Prime (6 * (266 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_267 (hp : Nat.Prime (6 * 267 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 267 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 267 ∧ Nat.Prime (6 * (267 - d) + 5) ∧ Nat.Prime (6 * (267 + d) + 5) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_268 (hp : Nat.Prime (6 * 268 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 268 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 268 ∧ Nat.Prime (6 * (268 - d) + 5) ∧ Nat.Prime (6 * (268 + d) + 5) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_269 (hp : Nat.Prime (6 * 269 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 269 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 269 ∧ Nat.Prime (6 * (269 - d) + 5) ∧ Nat.Prime (6 * (269 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_270 (hp : Nat.Prime (6 * 270 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 270 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 270 ∧ Nat.Prime (6 * (270 - d) + 5) ∧ Nat.Prime (6 * (270 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_271 (hp : Nat.Prime (6 * 271 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 271 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 271 ∧ Nat.Prime (6 * (271 - d) + 5) ∧ Nat.Prime (6 * (271 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_272 (hp : Nat.Prime (6 * 272 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 272 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 272 ∧ Nat.Prime (6 * (272 - d) + 5) ∧ Nat.Prime (6 * (272 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_273 (hp : Nat.Prime (6 * 273 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 273 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 273 ∧ Nat.Prime (6 * (273 - d) + 5) ∧ Nat.Prime (6 * (273 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_274 (hp : Nat.Prime (6 * 274 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 274 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 274 ∧ Nat.Prime (6 * (274 - d) + 5) ∧ Nat.Prime (6 * (274 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_275 (hp : Nat.Prime (6 * 275 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 275 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 275 ∧ Nat.Prime (6 * (275 - d) + 5) ∧ Nat.Prime (6 * (275 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_276 (hp : Nat.Prime (6 * 276 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 276 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 276 ∧ Nat.Prime (6 * (276 - d) + 5) ∧ Nat.Prime (6 * (276 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_277 (hp : Nat.Prime (6 * 277 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 277 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 277 ∧ Nat.Prime (6 * (277 - d) + 5) ∧ Nat.Prime (6 * (277 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_278 (hp : Nat.Prime (6 * 278 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 278 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 278 ∧ Nat.Prime (6 * (278 - d) + 5) ∧ Nat.Prime (6 * (278 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_279 (hp : Nat.Prime (6 * 279 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 279 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 279 ∧ Nat.Prime (6 * (279 - d) + 5) ∧ Nat.Prime (6 * (279 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_280 (hp : Nat.Prime (6 * 280 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 280 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 280 ∧ Nat.Prime (6 * (280 - d) + 5) ∧ Nat.Prime (6 * (280 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_281 (hp : Nat.Prime (6 * 281 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 281 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 281 ∧ Nat.Prime (6 * (281 - d) + 5) ∧ Nat.Prime (6 * (281 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_282 (hp : Nat.Prime (6 * 282 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 282 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 282 ∧ Nat.Prime (6 * (282 - d) + 5) ∧ Nat.Prime (6 * (282 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_283 (hp : Nat.Prime (6 * 283 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 283 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 283 ∧ Nat.Prime (6 * (283 - d) + 5) ∧ Nat.Prime (6 * (283 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_284 (hp : Nat.Prime (6 * 284 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 284 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 284 ∧ Nat.Prime (6 * (284 - d) + 5) ∧ Nat.Prime (6 * (284 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_285 (hp : Nat.Prime (6 * 285 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 285 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 285 ∧ Nat.Prime (6 * (285 - d) + 5) ∧ Nat.Prime (6 * (285 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_286 (hp : Nat.Prime (6 * 286 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 286 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 286 ∧ Nat.Prime (6 * (286 - d) + 5) ∧ Nat.Prime (6 * (286 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_287 (hp : Nat.Prime (6 * 287 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 287 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 287 ∧ Nat.Prime (6 * (287 - d) + 5) ∧ Nat.Prime (6 * (287 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_288 (hp : Nat.Prime (6 * 288 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 288 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 288 ∧ Nat.Prime (6 * (288 - d) + 5) ∧ Nat.Prime (6 * (288 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_289 (hp : Nat.Prime (6 * 289 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 289 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 289 ∧ Nat.Prime (6 * (289 - d) + 5) ∧ Nat.Prime (6 * (289 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_290 (hp : Nat.Prime (6 * 290 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 290 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 290 ∧ Nat.Prime (6 * (290 - d) + 5) ∧ Nat.Prime (6 * (290 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_291 (hp : Nat.Prime (6 * 291 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 291 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 291 ∧ Nat.Prime (6 * (291 - d) + 5) ∧ Nat.Prime (6 * (291 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_292 (hp : Nat.Prime (6 * 292 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 292 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 292 ∧ Nat.Prime (6 * (292 - d) + 5) ∧ Nat.Prime (6 * (292 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_293 (hp : Nat.Prime (6 * 293 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 293 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 293 ∧ Nat.Prime (6 * (293 - d) + 5) ∧ Nat.Prime (6 * (293 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_294 (hp : Nat.Prime (6 * 294 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 294 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 294 ∧ Nat.Prime (6 * (294 - d) + 5) ∧ Nat.Prime (6 * (294 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_295 (hp : Nat.Prime (6 * 295 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 295 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 295 ∧ Nat.Prime (6 * (295 - d) + 5) ∧ Nat.Prime (6 * (295 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_296 (hp : Nat.Prime (6 * 296 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 296 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 296 ∧ Nat.Prime (6 * (296 - d) + 5) ∧ Nat.Prime (6 * (296 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_297 (hp : Nat.Prime (6 * 297 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 297 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 297 ∧ Nat.Prime (6 * (297 - d) + 5) ∧ Nat.Prime (6 * (297 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_298 (hp : Nat.Prime (6 * 298 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 298 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 298 ∧ Nat.Prime (6 * (298 - d) + 5) ∧ Nat.Prime (6 * (298 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_299 (hp : Nat.Prime (6 * 299 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 299 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 299 ∧ Nat.Prime (6 * (299 - d) + 5) ∧ Nat.Prime (6 * (299 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_300 (hp : Nat.Prime (6 * 300 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 300 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 300 ∧ Nat.Prime (6 * (300 - d) + 5) ∧ Nat.Prime (6 * (300 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_301 (hp : Nat.Prime (6 * 301 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 301 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 301 ∧ Nat.Prime (6 * (301 - d) + 5) ∧ Nat.Prime (6 * (301 + d) + 5) :=
  ⟨13, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_302 (hp : Nat.Prime (6 * 302 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 302 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 302 ∧ Nat.Prime (6 * (302 - d) + 5) ∧ Nat.Prime (6 * (302 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime (6 * 303 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 303 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 303 ∧ Nat.Prime (6 * (303 - d) + 5) ∧ Nat.Prime (6 * (303 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_304 (hp : Nat.Prime (6 * 304 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 304 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 304 ∧ Nat.Prime (6 * (304 - d) + 5) ∧ Nat.Prime (6 * (304 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_305 (hp : Nat.Prime (6 * 305 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 305 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 305 ∧ Nat.Prime (6 * (305 - d) + 5) ∧ Nat.Prime (6 * (305 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime (6 * 306 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 306 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 306 ∧ Nat.Prime (6 * (306 - d) + 5) ∧ Nat.Prime (6 * (306 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_307 (hp : Nat.Prime (6 * 307 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 307 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 307 ∧ Nat.Prime (6 * (307 - d) + 5) ∧ Nat.Prime (6 * (307 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_308 (hp : Nat.Prime (6 * 308 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 308 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 308 ∧ Nat.Prime (6 * (308 - d) + 5) ∧ Nat.Prime (6 * (308 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime (6 * 309 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 309 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 309 ∧ Nat.Prime (6 * (309 - d) + 5) ∧ Nat.Prime (6 * (309 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime (6 * 310 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 310 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 310 ∧ Nat.Prime (6 * (310 - d) + 5) ∧ Nat.Prime (6 * (310 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_311 (hp : Nat.Prime (6 * 311 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 311 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 311 ∧ Nat.Prime (6 * (311 - d) + 5) ∧ Nat.Prime (6 * (311 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_312 (hp : Nat.Prime (6 * 312 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 312 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 312 ∧ Nat.Prime (6 * (312 - d) + 5) ∧ Nat.Prime (6 * (312 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_313 (hp : Nat.Prime (6 * 313 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 313 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 313 ∧ Nat.Prime (6 * (313 - d) + 5) ∧ Nat.Prime (6 * (313 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_314 (hp : Nat.Prime (6 * 314 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 314 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 314 ∧ Nat.Prime (6 * (314 - d) + 5) ∧ Nat.Prime (6 * (314 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_315 (hp : Nat.Prime (6 * 315 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 315 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 315 ∧ Nat.Prime (6 * (315 - d) + 5) ∧ Nat.Prime (6 * (315 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_316 (hp : Nat.Prime (6 * 316 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 316 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 316 ∧ Nat.Prime (6 * (316 - d) + 5) ∧ Nat.Prime (6 * (316 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_317 (hp : Nat.Prime (6 * 317 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 317 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 317 ∧ Nat.Prime (6 * (317 - d) + 5) ∧ Nat.Prime (6 * (317 + d) + 5) :=
  ⟨1, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_318 (hp : Nat.Prime (6 * 318 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 318 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 318 ∧ Nat.Prime (6 * (318 - d) + 5) ∧ Nat.Prime (6 * (318 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_319 (hp : Nat.Prime (6 * 319 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 319 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 319 ∧ Nat.Prime (6 * (319 - d) + 5) ∧ Nat.Prime (6 * (319 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_320 (hp : Nat.Prime (6 * 320 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 320 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 320 ∧ Nat.Prime (6 * (320 - d) + 5) ∧ Nat.Prime (6 * (320 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime (6 * 321 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 321 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 321 ∧ Nat.Prime (6 * (321 - d) + 5) ∧ Nat.Prime (6 * (321 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_322 (hp : Nat.Prime (6 * 322 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 322 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 322 ∧ Nat.Prime (6 * (322 - d) + 5) ∧ Nat.Prime (6 * (322 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_323 (hp : Nat.Prime (6 * 323 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 323 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 323 ∧ Nat.Prime (6 * (323 - d) + 5) ∧ Nat.Prime (6 * (323 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime (6 * 324 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 324 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 324 ∧ Nat.Prime (6 * (324 - d) + 5) ∧ Nat.Prime (6 * (324 + d) + 5) :=
  ⟨8, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_325 (hp : Nat.Prime (6 * 325 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 325 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 325 ∧ Nat.Prime (6 * (325 - d) + 5) ∧ Nat.Prime (6 * (325 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime (6 * 326 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 326 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 326 ∧ Nat.Prime (6 * (326 - d) + 5) ∧ Nat.Prime (6 * (326 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime (6 * 327 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 327 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 327 ∧ Nat.Prime (6 * (327 - d) + 5) ∧ Nat.Prime (6 * (327 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_328 (hp : Nat.Prime (6 * 328 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 328 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 328 ∧ Nat.Prime (6 * (328 - d) + 5) ∧ Nat.Prime (6 * (328 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_329 (hp : Nat.Prime (6 * 329 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 329 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 329 ∧ Nat.Prime (6 * (329 - d) + 5) ∧ Nat.Prime (6 * (329 + d) + 5) :=
  ⟨8, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_330 (hp : Nat.Prime (6 * 330 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 330 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 330 ∧ Nat.Prime (6 * (330 - d) + 5) ∧ Nat.Prime (6 * (330 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_331 (hp : Nat.Prime (6 * 331 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 331 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 331 ∧ Nat.Prime (6 * (331 - d) + 5) ∧ Nat.Prime (6 * (331 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_332 (hp : Nat.Prime (6 * 332 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 332 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 332 ∧ Nat.Prime (6 * (332 - d) + 5) ∧ Nat.Prime (6 * (332 + d) + 5) :=
  ⟨11, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_333 (hp : Nat.Prime (6 * 333 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 333 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 333 ∧ Nat.Prime (6 * (333 - d) + 5) ∧ Nat.Prime (6 * (333 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_334 (hp : Nat.Prime (6 * 334 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 334 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 334 ∧ Nat.Prime (6 * (334 - d) + 5) ∧ Nat.Prime (6 * (334 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_335 (hp : Nat.Prime (6 * 335 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 335 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 335 ∧ Nat.Prime (6 * (335 - d) + 5) ∧ Nat.Prime (6 * (335 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime (6 * 336 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 336 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 336 ∧ Nat.Prime (6 * (336 - d) + 5) ∧ Nat.Prime (6 * (336 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_337 (hp : Nat.Prime (6 * 337 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 337 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 337 ∧ Nat.Prime (6 * (337 - d) + 5) ∧ Nat.Prime (6 * (337 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_338 (hp : Nat.Prime (6 * 338 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 338 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 338 ∧ Nat.Prime (6 * (338 - d) + 5) ∧ Nat.Prime (6 * (338 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime (6 * 339 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 339 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 339 ∧ Nat.Prime (6 * (339 - d) + 5) ∧ Nat.Prime (6 * (339 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_340 (hp : Nat.Prime (6 * 340 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 340 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 340 ∧ Nat.Prime (6 * (340 - d) + 5) ∧ Nat.Prime (6 * (340 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_341 (hp : Nat.Prime (6 * 341 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 341 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 341 ∧ Nat.Prime (6 * (341 - d) + 5) ∧ Nat.Prime (6 * (341 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime (6 * 342 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 342 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 342 ∧ Nat.Prime (6 * (342 - d) + 5) ∧ Nat.Prime (6 * (342 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_343 (hp : Nat.Prime (6 * 343 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 343 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 343 ∧ Nat.Prime (6 * (343 - d) + 5) ∧ Nat.Prime (6 * (343 + d) + 5) :=
  ⟨4, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_344 (hp : Nat.Prime (6 * 344 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 344 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 344 ∧ Nat.Prime (6 * (344 - d) + 5) ∧ Nat.Prime (6 * (344 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_345 (hp : Nat.Prime (6 * 345 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 345 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 345 ∧ Nat.Prime (6 * (345 - d) + 5) ∧ Nat.Prime (6 * (345 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime (6 * 346 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 346 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 346 ∧ Nat.Prime (6 * (346 - d) + 5) ∧ Nat.Prime (6 * (346 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_347 (hp : Nat.Prime (6 * 347 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 347 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 347 ∧ Nat.Prime (6 * (347 - d) + 5) ∧ Nat.Prime (6 * (347 + d) + 5) :=
  ⟨4, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_348 (hp : Nat.Prime (6 * 348 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 348 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 348 ∧ Nat.Prime (6 * (348 - d) + 5) ∧ Nat.Prime (6 * (348 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_349 (hp : Nat.Prime (6 * 349 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 349 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 349 ∧ Nat.Prime (6 * (349 - d) + 5) ∧ Nat.Prime (6 * (349 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_350 (hp : Nat.Prime (6 * 350 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 350 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 350 ∧ Nat.Prime (6 * (350 - d) + 5) ∧ Nat.Prime (6 * (350 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime (6 * 351 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 351 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 351 ∧ Nat.Prime (6 * (351 - d) + 5) ∧ Nat.Prime (6 * (351 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_352 (hp : Nat.Prime (6 * 352 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 352 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 352 ∧ Nat.Prime (6 * (352 - d) + 5) ∧ Nat.Prime (6 * (352 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_353 (hp : Nat.Prime (6 * 353 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 353 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 353 ∧ Nat.Prime (6 * (353 - d) + 5) ∧ Nat.Prime (6 * (353 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_354 (hp : Nat.Prime (6 * 354 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 354 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 354 ∧ Nat.Prime (6 * (354 - d) + 5) ∧ Nat.Prime (6 * (354 + d) + 5) :=
  ⟨30, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_355 (hp : Nat.Prime (6 * 355 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 355 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 355 ∧ Nat.Prime (6 * (355 - d) + 5) ∧ Nat.Prime (6 * (355 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_356 (hp : Nat.Prime (6 * 356 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 356 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 356 ∧ Nat.Prime (6 * (356 - d) + 5) ∧ Nat.Prime (6 * (356 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_357 (hp : Nat.Prime (6 * 357 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 357 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 357 ∧ Nat.Prime (6 * (357 - d) + 5) ∧ Nat.Prime (6 * (357 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime (6 * 358 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 358 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 358 ∧ Nat.Prime (6 * (358 - d) + 5) ∧ Nat.Prime (6 * (358 + d) + 5) :=
  ⟨9, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_359 (hp : Nat.Prime (6 * 359 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 359 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 359 ∧ Nat.Prime (6 * (359 - d) + 5) ∧ Nat.Prime (6 * (359 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_360 (hp : Nat.Prime (6 * 360 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 360 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 360 ∧ Nat.Prime (6 * (360 - d) + 5) ∧ Nat.Prime (6 * (360 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_361 (hp : Nat.Prime (6 * 361 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 361 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 361 ∧ Nat.Prime (6 * (361 - d) + 5) ∧ Nat.Prime (6 * (361 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime (6 * 362 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 362 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 362 ∧ Nat.Prime (6 * (362 - d) + 5) ∧ Nat.Prime (6 * (362 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime (6 * 363 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 363 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 363 ∧ Nat.Prime (6 * (363 - d) + 5) ∧ Nat.Prime (6 * (363 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_364 (hp : Nat.Prime (6 * 364 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 364 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 364 ∧ Nat.Prime (6 * (364 - d) + 5) ∧ Nat.Prime (6 * (364 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_365 (hp : Nat.Prime (6 * 365 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 365 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 365 ∧ Nat.Prime (6 * (365 - d) + 5) ∧ Nat.Prime (6 * (365 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime (6 * 366 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 366 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 366 ∧ Nat.Prime (6 * (366 - d) + 5) ∧ Nat.Prime (6 * (366 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_367 (hp : Nat.Prime (6 * 367 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 367 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 367 ∧ Nat.Prime (6 * (367 - d) + 5) ∧ Nat.Prime (6 * (367 + d) + 5) :=
  ⟨11, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_368 (hp : Nat.Prime (6 * 368 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 368 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 368 ∧ Nat.Prime (6 * (368 - d) + 5) ∧ Nat.Prime (6 * (368 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_369 (hp : Nat.Prime (6 * 369 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 369 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 369 ∧ Nat.Prime (6 * (369 - d) + 5) ∧ Nat.Prime (6 * (369 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime (6 * 370 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 370 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 370 ∧ Nat.Prime (6 * (370 - d) + 5) ∧ Nat.Prime (6 * (370 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_371 (hp : Nat.Prime (6 * 371 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 371 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 371 ∧ Nat.Prime (6 * (371 - d) + 5) ∧ Nat.Prime (6 * (371 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime (6 * 372 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 372 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 372 ∧ Nat.Prime (6 * (372 - d) + 5) ∧ Nat.Prime (6 * (372 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_373 (hp : Nat.Prime (6 * 373 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 373 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 373 ∧ Nat.Prime (6 * (373 - d) + 5) ∧ Nat.Prime (6 * (373 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_374 (hp : Nat.Prime (6 * 374 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 374 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 374 ∧ Nat.Prime (6 * (374 - d) + 5) ∧ Nat.Prime (6 * (374 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime (6 * 375 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 375 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 375 ∧ Nat.Prime (6 * (375 - d) + 5) ∧ Nat.Prime (6 * (375 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_376 (hp : Nat.Prime (6 * 376 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 376 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 376 ∧ Nat.Prime (6 * (376 - d) + 5) ∧ Nat.Prime (6 * (376 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_377 (hp : Nat.Prime (6 * 377 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 377 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 377 ∧ Nat.Prime (6 * (377 - d) + 5) ∧ Nat.Prime (6 * (377 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_378 (hp : Nat.Prime (6 * 378 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 378 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 378 ∧ Nat.Prime (6 * (378 - d) + 5) ∧ Nat.Prime (6 * (378 + d) + 5) :=
  ⟨6, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_379 (hp : Nat.Prime (6 * 379 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 379 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 379 ∧ Nat.Prime (6 * (379 - d) + 5) ∧ Nat.Prime (6 * (379 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_380 (hp : Nat.Prime (6 * 380 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 380 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 380 ∧ Nat.Prime (6 * (380 - d) + 5) ∧ Nat.Prime (6 * (380 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime (6 * 381 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 381 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 381 ∧ Nat.Prime (6 * (381 - d) + 5) ∧ Nat.Prime (6 * (381 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime (6 * 382 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 382 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 382 ∧ Nat.Prime (6 * (382 - d) + 5) ∧ Nat.Prime (6 * (382 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_383 (hp : Nat.Prime (6 * 383 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 383 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 383 ∧ Nat.Prime (6 * (383 - d) + 5) ∧ Nat.Prime (6 * (383 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_384 (hp : Nat.Prime (6 * 384 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 384 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 384 ∧ Nat.Prime (6 * (384 - d) + 5) ∧ Nat.Prime (6 * (384 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_385 (hp : Nat.Prime (6 * 385 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 385 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 385 ∧ Nat.Prime (6 * (385 - d) + 5) ∧ Nat.Prime (6 * (385 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime (6 * 386 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 386 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 386 ∧ Nat.Prime (6 * (386 - d) + 5) ∧ Nat.Prime (6 * (386 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime (6 * 387 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 387 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 387 ∧ Nat.Prime (6 * (387 - d) + 5) ∧ Nat.Prime (6 * (387 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)
private theorem exists_388 (hp : Nat.Prime (6 * 388 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 388 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 388 ∧ Nat.Prime (6 * (388 - d) + 5) ∧ Nat.Prime (6 * (388 + d) + 5) :=
  have _ := hp; absurd h2 (by norm_num)
private theorem exists_389 (hp : Nat.Prime (6 * 389 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 389 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 389 ∧ Nat.Prime (6 * (389 - d) + 5) ∧ Nat.Prime (6 * (389 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, (by norm_num), (by norm_num)⟩
private theorem exists_390 (hp : Nat.Prime (6 * 390 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 390 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 390 ∧ Nat.Prime (6 * (390 - d) + 5) ∧ Nat.Prime (6 * (390 + d) + 5) :=
  have _ := h2; absurd hp (by norm_num)

private theorem block_241_265 (m : ℕ) (hlo : 241 ≤ m) (hhi : m ≤ 265) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_241 h0 h1
  · exact exists_242 h0 h1
  · exact exists_243 h0 h1
  · exact exists_244 h0 h1
  · exact exists_245 h0 h1
  · exact exists_246 h0 h1
  · exact exists_247 h0 h1
  · exact exists_248 h0 h1
  · exact exists_249 h0 h1
  · exact exists_250 h0 h1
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
private theorem block_266_290 (m : ℕ) (hlo : 266 ≤ m) (hhi : m ≤ 290) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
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
private theorem block_291_315 (m : ℕ) (hlo : 291 ≤ m) (hhi : m ≤ 315) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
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
private theorem block_316_340 (m : ℕ) (hlo : 316 ≤ m) (hhi : m ≤ 340) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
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
private theorem block_341_365 (m : ℕ) (hlo : 341 ≤ m) (hhi : m ≤ 365) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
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
private theorem block_366_390 (m : ℕ) (hlo : 366 ≤ m) (hhi : m ≤ 390) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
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

private theorem of_range (m : ℕ) (hlo : 241 ≤ m) (hN : m ≤ 390) (h0 : Nat.Prime (6 * m + 5)) (h1 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  rcases Nat.lt_or_ge m 266 with h266 | h266
  · exact block_241_265 m hlo (Nat.lt_succ_iff.mp h266) h0 h1
  rcases Nat.lt_or_ge m 291 with h291 | h291
  · exact block_266_290 m h266 (Nat.lt_succ_iff.mp h291) h0 h1
  rcases Nat.lt_or_ge m 316 with h316 | h316
  · exact block_291_315 m h291 (Nat.lt_succ_iff.mp h316) h0 h1
  rcases Nat.lt_or_ge m 341 with h341 | h341
  · exact block_316_340 m h316 (Nat.lt_succ_iff.mp h341) h0 h1
  rcases Nat.lt_or_ge m 366 with h366 | h366
  · exact block_341_365 m h341 (Nat.lt_succ_iff.mp h366) h0 h1
  exact block_366_390 m h366 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 240 < m → m ≤ 390 → Nat.Prime (6 * m + 5) → ¬ Nat.Prime (2 * (6 * m + 5) - 3) → ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5)

def H2 : Prop := ∀ m : ℕ, 390 < m → Nat.Prime (6 * m + 5) → ¬ Nat.Prime (2 * (6 * m + 5) - 3) → ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5)

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 241 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a092940_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 390
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a092940_R1_H2_R1_H2_R1_H2_R1
