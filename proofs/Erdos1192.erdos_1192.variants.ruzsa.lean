import FormalConjectures.ErdosProblems.«1192»
import Mathlib.NumberTheory.Bertrand

open Finset Filter Asymptotics
open scoped BigOperators
noncomputable section

namespace OMA.E1192
open scoped Classical

private def curve {p : ℕ} (swap neg : Bool) (x : ZMod p) : ZMod p × ZMod p :=
  let u := if neg then -x else x; let v := if neg then -(x ^ 2) else x ^ 2
  if swap then (v, u) else (u, v)

private def packed {p : ℕ} (xy : ZMod p × ZMod p) : ℕ := xy.1.val + 2 * p * xy.2.val

private lemma packed_sum_eq {p : ℕ} [NeZero p] {u v w z : ZMod p × ZMod p}
    (h : packed u + packed v = packed w + packed z) : u + v = w + z := by
  have hu := ZMod.val_lt u.1; have hv := ZMod.val_lt v.1; have hw := ZMod.val_lt w.1; have hz := ZMod.val_lt z.1
  have h₁ : u.1.val + v.1.val = w.1.val + z.1.val := by
    have hh := congrArg (· % (2 * p)) h; simp only [packed] at hh
    rw [show u.1.val + 2 * p * u.2.val + (v.1.val + 2 * p * v.2.val) = u.1.val + v.1.val + 2 * p * (u.2.val + v.2.val) by ring,
      show w.1.val + 2 * p * w.2.val + (z.1.val + 2 * p * z.2.val) = w.1.val + z.1.val + 2 * p * (w.2.val + z.2.val) by ring,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hh
    exact hh
  have h₂ : u.2.val + v.2.val = w.2.val + z.2.val :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) (NeZero.pos p)) <|
      Nat.add_left_cancel (by unfold packed at h; linear_combination h - h₁)
  exact Prod.ext (by simpa using congrArg (fun n : ℕ => (n : ZMod p)) h₁)
    (by simpa using congrArg (fun n : ℕ => (n : ZMod p)) h₂)

private lemma two_ne {p : ℕ} [Fact p.Prime] (hp : 2 < p) : (2 : ZMod p) ≠ 0 := fun h =>
  (not_le_of_gt hp) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).1 h))

private lemma curve_diff_inj {p : ℕ} [Fact p.Prime] (hp : 2 < p) (swap neg : Bool) {a b c d : ZMod p} (hab : a ≠ b)
    (h : curve swap neg a + curve swap neg d = curve swap neg c + curve swap neg b) : a = c ∧ b = d := by
  have h12 : a - b = c - d ∧ a ^ 2 - b ^ 2 = c ^ 2 - d ^ 2 := by
    cases swap <;> cases neg <;> simp only [curve, Bool.false_eq_true, if_false, if_true, Prod.mk_add_mk, Prod.mk.injEq] at h
    · exact ⟨by linear_combination h.1, by linear_combination h.2⟩
    · exact ⟨by linear_combination -h.1, by linear_combination -h.2⟩
    · exact ⟨by linear_combination h.2, by linear_combination h.1⟩
    · exact ⟨by linear_combination -h.2, by linear_combination -h.1⟩
  have h₄ := mul_left_cancel₀ (sub_ne_zero.2 hab) (show (a - b) * (a + b) = (a - b) * (c + d) by rw [show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring, h12.2, h12.1]; ring)
  exact ⟨mul_left_cancel₀ (two_ne hp) (by linear_combination h12.1 + h₄), mul_left_cancel₀ (two_ne hp) (by linear_combination h₄ - h12.1)⟩

private lemma parabola_cover {p : ℕ} [Fact p.Prime] (hp : 2 < p) (s t : ZMod p) (hs : s ≠ 0) :
    ∃ a b : ZMod p, a - b = s ∧ a ^ 2 - b ^ 2 = t := by
  let a := (t + s ^ 2) / (2 * s)
  exact ⟨a, a - s, by ring, by linear_combination div_mul_cancel₀ (t + s ^ 2) (mul_ne_zero (two_ne hp) hs)⟩

private def uniqueDiff (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a + d = c + b → a = c ∧ b = d

private def hits (S T : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) := (S ×ˢ T).filter fun v => v.1 + v.2 = n

private lemma pair_energy (S T : Finset ℕ) (hS : uniqueDiff S) (hT : uniqueDiff T) (x : ℕ) :
    (∑ n ∈ range (x + 1), (hits S T n).card ^ 2) ≤ 2 * S.card * T.card := by
  let F (n : ℕ) := hits S T n ×ˢ hits S T n
  have hdis : (↑(range (x + 1)) : Set ℕ).PairwiseDisjoint F := fun _ _ _ _ hnm => disjoint_left.2 fun _ hy hy' =>
    hnm ((mem_filter.1 (mem_product.1 hy).1).2.symm.trans (mem_filter.1 (mem_product.1 hy').1).2)
  let C := (range (x + 1)).biUnion F
  have hCard : C.card = ∑ n ∈ range (x + 1), (hits S T n).card ^ 2 := by rw [show C = (range (x + 1)).biUnion F from rfl, card_biUnion hdis]; simp [F, pow_two]
  have hC (z : (ℕ × ℕ) × (ℕ × ℕ)) (hz : z ∈ C) : z.1.1 ∈ S ∧ z.2.1 ∈ S ∧ z.1.2 ∈ T ∧ z.2.2 ∈ T ∧ z.1.1 + z.1.2 = z.2.1 + z.2.2 := by
    obtain ⟨_, _, h⟩ := mem_biUnion.1 hz; obtain ⟨h₁, h₂⟩ := mem_product.1 h
    simp only [hits, mem_filter, mem_product] at h₁ h₂
    exact ⟨h₁.1.1, h₂.1.1, h₁.1.2, h₂.1.2, h₁.2.trans h₂.2.symm⟩
  let D := C.filter fun z => z.1.1 = z.2.1; let E := C.filter fun z => z.1.1 ≠ z.2.1
  have hDiag : D.card ≤ S.card * T.card := by
    rw [← card_product]; refine card_le_card_of_injOn Prod.fst (fun z hz => by have h := hC z (mem_filter.1 hz).1; exact mem_product.2 ⟨h.1, h.2.2.1⟩) ?_
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hz ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hz' he; simp only [Prod.mk.injEq] at he ⊢
    have h₁ : a = c := (mem_filter.1 hz).2; have h₂ : a' = c' := (mem_filter.1 hz').2
    have h₃ : a + b = c + d := (hC _ (mem_filter.1 hz).1).2.2.2.2; have h₄ : a' + b' = c' + d' := (hC _ (mem_filter.1 hz').1).2.2.2.2
    exact ⟨he, by omega, by omega⟩
  have hOffS : E.card ≤ S.card * S.card := by
    rw [← card_product]; refine card_le_card_of_injOn (fun z => (z.1.1, z.2.1)) (fun z hz => by have h := hC z (mem_filter.1 hz).1; exact mem_product.2 ⟨h.1, h.2.1⟩) ?_
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hz ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hz' he; simp only [Prod.mk.injEq] at he ⊢; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨_, _, hb, hd, he⟩ := hC _ (mem_filter.1 hz).1; obtain ⟨_, _, hb', hd', he'⟩ := hC _ (mem_filter.1 hz').1
    have hac : a ≠ c := (mem_filter.1 hz).2
    have hbd := hT b hb d hd b' hb' d' hd' (by dsimp at he; omega) (by dsimp at he he'; omega); simp [hbd.1, hbd.2]
  have hOffT : E.card ≤ T.card * T.card := by
    rw [← card_product]; refine card_le_card_of_injOn (fun z => (z.1.2, z.2.2)) (fun z hz => by have h := hC z (mem_filter.1 hz).1; exact mem_product.2 ⟨h.2.2.1, h.2.2.2.1⟩) ?_
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hz ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hz' he; simp only [Prod.mk.injEq] at he ⊢; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨ha, hc, _, _, he⟩ := hC _ (mem_filter.1 hz).1; obtain ⟨ha', hc', _, _, he'⟩ := hC _ (mem_filter.1 hz').1
    have hac : a ≠ c := (mem_filter.1 hz).2
    have hca := hS a ha c hc a' ha' c' hc' hac (by dsimp at he he'; omega); simp [hca.1, hca.2]
  have hoff : E.card ≤ S.card * T.card := (Nat.le_total S.card T.card).elim (fun h => hOffS.trans (Nat.mul_le_mul_left _ h)) (fun h => hOffT.trans (Nat.mul_le_mul_right _ h))
  rw [← hCard, ← card_filter_add_card_filter_not (s := C) (p := fun z => z.1.1 = z.2.1)]; change D.card + E.card ≤ _; nlinarith

private abbrev Kind := Bool × Bool × Fin 3 × Fin 101
private def offset (p M : ℕ) (g : Kind) : ℕ := M + p * g.2.2.1.val + 2 * p ^ 2 * g.2.2.2.val
private def chunk (p M : ℕ) [NeZero p] (g : Kind) : Finset ℕ := univ.image fun x : ZMod p => offset p M g + packed (curve g.1 g.2.1 x)

private lemma carry {p : ℕ} [NeZero p] {a b : ZMod p} {r : ℕ} (hr : r < p) (h : a + b = (r : ZMod p)) :
    ∃ c : ℕ, c ≤ 1 ∧ a.val + b.val = r + p * c := by
  have hmod : (a.val + b.val) % p = r := by rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h, ZMod.val_natCast_of_lt hr]
  have hlt : a.val + b.val < 2 * p := by have := ZMod.val_lt a; have := ZMod.val_lt b; omega
  exact ⟨(a.val + b.val) / p, by have := (Nat.div_lt_iff_lt_mul (NeZero.pos p)).2 hlt; omega, by rw [← hmod]; exact (Nat.mod_add_div _ _).symm⟩

private lemma chunk_cover (p M : ℕ) [Fact p.Prime] (hp : 2 < p) {n : ℕ}
    (hn₁ : 2 * M + p + 2 * p ^ 2 ≤ n) (hn₂ : n < 2 * M + p + 2 * p ^ 2 + 100 * (2 * p ^ 2)) :
    ∃ g h : Kind, ∃ a ∈ chunk p M g, ∃ b ∈ chunk p M h, a + b = n := by
  let t := n - (2 * M + p + 2 * p ^ 2); let j := t / (2 * p ^ 2); let l := t % (2 * p ^ 2)
  let lo := l % (2 * p); let hi := l / (2 * p); let r := lo % p; let u := lo / p
  have hq : 0 < 2 * p ^ 2 := by positivity
  have h2p : 0 < 2 * p := by positivity
  have hj : j < 100 := (Nat.div_lt_iff_lt_mul hq).2 (by dsimp [t]; omega)
  have hl : l < 2 * p ^ 2 := Nat.mod_lt _ hq; have hlo : lo < 2 * p := Nat.mod_lt _ h2p
  have hhi : hi < p := (Nat.div_lt_iff_lt_mul h2p).2 (by convert hl using 1; ring)
  have hr : r < p := Nat.mod_lt _ (by omega); have hu : u < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 hlo
  have hcc : ∃ swap : Bool, ∃ a b : ZMod p, curve swap false a + curve swap true b = ((r : ZMod p), (hi : ZMod p)) := by
    by_cases hrs : (r : ZMod p) = 0
    · by_cases hts : (hi : ZMod p) = 0
      · exact ⟨false, 0, 0, by simp [curve, hrs, hts]⟩
      · obtain ⟨a, b, h₁, h₂⟩ := parabola_cover hp (hi : ZMod p) (r : ZMod p) hts
        exact ⟨true, a, b, Prod.ext (by simpa [curve, sub_eq_add_neg] using h₂) (by simpa [curve, sub_eq_add_neg] using h₁)⟩
    · obtain ⟨a, b, h₁, h₂⟩ := parabola_cover hp (r : ZMod p) (hi : ZMod p) hrs
      exact ⟨false, a, b, Prod.ext (by simpa [curve, sub_eq_add_neg] using h₁) (by simpa [curve, sub_eq_add_neg] using h₂)⟩
  obtain ⟨swap, a, b, hab⟩ := hcc
  let A := curve swap false a; let B := curve swap true b
  obtain ⟨c₁, hc₁le, hc₁val⟩ := carry hr (congrArg Prod.fst hab)
  obtain ⟨c₂, hc₂le, hc₂val⟩ := carry hhi (congrArg Prod.snd hab)
  let U : Fin 3 := ⟨u + 1 - c₁, by omega⟩; let J : Fin 101 := ⟨j + 1 - c₂, by omega⟩
  let g : Kind := (swap, false, U, J); let h : Kind := (swap, true, 0, 0)
  refine ⟨g, h, offset p M g + packed A, mem_image.2 ⟨a, mem_univ _, rfl⟩, offset p M h + packed B, mem_image.2 ⟨b, mem_univ _, rfl⟩, ?_⟩
  have hU : U.val + c₁ = u + 1 := Nat.sub_add_cancel (hc₁le.trans (Nat.le_add_left 1 u))
  have hJ : J.val + c₂ = j + 1 := Nat.sub_add_cancel (hc₂le.trans (Nat.le_add_left 1 j))
  have hdecomp₁ : l + 2 * p ^ 2 * j = t := Nat.mod_add_div _ _
  have hdecomp₂ : lo + 2 * p * hi = l := Nat.mod_add_div _ _
  have hdecomp₃ : r + p * u = lo := Nat.mod_add_div _ _
  have hdecomp : t + (2 * M + p + 2 * p ^ 2) = n := by dsimp [t]; omega
  change M + p * U.val + 2 * p ^ 2 * J.val + (A.1.val + 2 * p * A.2.val) + (M + p * 0 + 2 * p ^ 2 * 0 + (B.1.val + 2 * p * B.2.val)) = n
  calc _ = 2 * M + p * (U.val + c₁) + 2 * p ^ 2 * (J.val + c₂) + (r + 2 * p * hi) := by
        have H : (p : ℤ) * (A.2.val + B.2.val) = (p : ℤ) * (hi + p * c₂) := by exact_mod_cast congrArg (p * ·) hc₂val
        zify at hc₁val ⊢; linear_combination hc₁val + 2 * H
    _ = n := by rw [hU, hJ]; linear_combination hdecomp + hdecomp₁ + hdecomp₂ + hdecomp₃

private def primeAt (i : ℕ) : ℕ := (Nat.bertrand (4 ^ (i + 1)) (by positivity)).choose
private lemma primeAt_spec (i : ℕ) : (primeAt i).Prime ∧ 4 ^ (i + 1) < primeAt i ∧ primeAt i ≤ 2 * 4 ^ (i + 1) :=
  (Nat.bertrand (4 ^ (i + 1)) (by positivity)).choose_spec
private local instance primeAt_fact (i : ℕ) : Fact (primeAt i).Prime := ⟨(primeAt_spec i).1⟩
private def scale (i : ℕ) : ℕ := 16 ^ (i + 1)
private def blockOf (k : ℕ × Kind) : Finset ℕ := chunk (primeAt k.1) (scale k.1) k.2
private def basis : Set ℕ := {n | ∃ i g, n ∈ blockOf (i, g)}
private def indices (x : ℕ) : Finset (ℕ × Kind) := range (Nat.log 16 x + 1) ×ˢ (univ : Finset Kind)
private def combined (k : (ℕ × Kind) × (ℕ × Kind)) (n : ℕ) : ℝ := (hits (blockOf k.1) (blockOf k.2) n).card
private def weight (k : ℕ × Kind) : ℝ := 2 ^ (k.1 + 1)

private lemma eventually_cover : ∀ᶠ n : ℕ in atTop, ∃ a ∈ basis, ∃ b ∈ basis, a + b = n := by
  filter_upwards [eventually_ge_atTop 192] with n hn
  let j := Nat.log 16 (n / 12)
  have hj : 1 ≤ j := (Nat.le_log_iff_pow_le (by decide) (by omega : n / 12 ≠ 0)).2 (by simpa using (by omega : 16 ≤ n / 12))
  set i := j - 1
  have hs : (4 ^ (i + 1) : ℕ) ^ 2 = scale i := by rw [scale, ← pow_mul, mul_comm, pow_mul]; rfl
  have hp := primeAt_spec i
  have h4 : (4 : ℕ) ≤ 4 ^ (i + 1) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 ≤ i + 1)
  have hp₁ : scale i ≤ (primeAt i) ^ 2 := hs ▸ Nat.pow_le_pow_left hp.2.1.le 2
  have hp₂ : (primeAt i) ^ 2 ≤ 4 * scale i := by have H := Nat.pow_le_pow_left hp.2.2 2; rwa [mul_pow, hs] at H
  have hp₃ : primeAt i ≤ scale i := by nlinarith [hp.2.2]
  have hsc : scale i = 16 ^ j := by rw [scale, Nat.sub_add_cancel hj]
  have hsc1 : scale (i + 1) = 16 * scale i := by rw [scale, scale, pow_succ, mul_comm]
  have ha : 16 ^ j ≤ n / 12 := Nat.pow_log_le_self _ (by omega)
  have hb : n < 12 * scale (i + 1) := by
    rw [show i + 1 = j by omega, scale]
    exact ((Nat.div_lt_iff_lt_mul (by decide : 0 < 12)).1 (Nat.lt_pow_succ_log_self (by decide) (n / 12))).trans_eq (mul_comm _ _)
  obtain ⟨g, h, a, ha', b, hb', hab⟩ := chunk_cover (primeAt i) (scale i) (by omega) (n := n) (by omega) (by omega)
  exact ⟨a, ⟨i, g, ha'⟩, b, ⟨i, h, hb'⟩, hab⟩

private def firstTwo (v : Fin 2 → ℕ) : ℕ × ℕ := (v 0, v 1)
private lemma firstTwo_inj : Function.Injective firstTwo := fun _ _ h => funext fun i => by fin_cases i; exact congrArg Prod.fst h; exact congrArg Prod.snd h

private lemma bound_sum {x : ℕ} (hx : x ≠ 0) :
    (∑ n ∈ range (x + 1), (Erdos1192.f_r basis 2 n : ℝ) ^ 2) ≤ (8 * 1212 ^ 4 * 16 ^ 2 : ℝ) * x := by
  let I := indices x ×ˢ indices x
  have hreps : ∀ n ≤ x, (Erdos1192.f_r basis 2 n : ℝ) ≤ ∑ k ∈ I, combined k n := fun n hn => by
    let R : Finset (ℕ × ℕ) := I.biUnion fun k => hits (blockOf k.1) (blockOf k.2) n
    have hmap : Set.MapsTo firstTwo {v : Fin 2 → ℕ | (∀ i, v i ∈ basis) ∧ ∑ i, v i = n} (R : Set (ℕ × ℕ)) := fun v ⟨hin, hs⟩ => by
      simp only [Fin.sum_univ_two] at hs
      obtain ⟨i, g, hi⟩ := hin 0; obtain ⟨j, h, hj⟩ := hin 1
      have hidx : ∀ a (k : ℕ × Kind), a ≤ x → a ∈ blockOf k → k ∈ indices x := fun a k hax ha => by
        obtain ⟨_, _, rfl⟩ := mem_image.1 ha
        have he : 16 ^ (k.1 + 1) ≤ x := (show scale k.1 ≤ offset _ (scale k.1) k.2 + _ by unfold offset; omega).trans hax
        exact mem_product.2 ⟨mem_range.2 (by have := (Nat.le_log_iff_pow_le (by decide : 1 < 16) hx).2 he; omega), mem_univ _⟩
      exact mem_biUnion.2 ⟨((i, g), (j, h)), mem_product.2 ⟨hidx _ _ (by omega) hi, hidx _ _ (by omega) hj⟩, mem_filter.2 ⟨mem_product.2 ⟨hi, hj⟩, hs⟩⟩
    have h := Set.ncard_le_ncard_of_injOn firstTwo hmap firstTwo_inj.injOn R.finite_toSet
    rw [Set.ncard_coe_finset] at h; unfold Erdos1192.f_r combined
    exact_mod_cast h.trans (card_biUnion_le (s := I) (t := fun k => hits (blockOf k.1) (blockOf k.2) n))
  have hsidon (k : ℕ × Kind) : uniqueDiff (blockOf k) := fun a ha b hb c hc d hd hab hsum => by
    obtain ⟨a, -, rfl⟩ := mem_image.1 ha; obtain ⟨b, -, rfl⟩ := mem_image.1 hb
    obtain ⟨c, -, rfl⟩ := mem_image.1 hc; obtain ⟨d, -, rfl⟩ := mem_image.1 hd
    have h4 : (4 : ℕ) ≤ 4 ^ (k.1 + 1) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 ≤ k.1 + 1)
    have hgt : 2 < primeAt k.1 := by have := (primeAt_spec k.1).2.1; omega
    have he : packed (curve k.2.1 k.2.2.1 a) + packed (curve k.2.1 k.2.2.1 d) = packed (curve k.2.1 k.2.2.1 c) + packed (curve k.2.1 k.2.2.1 b) := by omega
    obtain ⟨rfl, rfl⟩ := curve_diff_inj hgt k.2.1 k.2.2.1 (by rintro rfl; exact hab rfl) (packed_sum_eq he)
    exact ⟨rfl, rfl⟩
  have hcard (k : ℕ × Kind) : ((blockOf k).card : ℝ) ≤ 2 * (weight k) ^ 2 := by
    have h' : ((blockOf k).card : ℝ) ≤ 2 * (4 : ℝ) ^ (k.1 + 1) := by
      exact_mod_cast (card_image_le.trans_eq (by simp [ZMod.card])).trans (primeAt_spec k.1).2.2
    rwa [show (weight k) ^ 2 = (4 : ℝ) ^ (k.1 + 1) by unfold weight; rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  have henergy (k : (ℕ × Kind) × (ℕ × Kind)) : (∑ n ∈ range (x + 1), combined k n ^ 2) ≤ 8 * (weight k.1 * weight k.2) ^ 2 := by
    have h' : (∑ n ∈ range (x + 1), combined k n ^ 2) ≤ 2 * ((blockOf k.1).card : ℝ) * ((blockOf k.2).card : ℝ) := by
      unfold combined; exact_mod_cast pair_energy (blockOf k.1) (blockOf k.2) (hsidon _) (hsidon _) x
    exact h'.trans ((by gcongr; exact hcard k.1; exact hcard k.2 : _ ≤ (2 : ℝ) * (2 * weight k.1 ^ 2) * (2 * weight k.2 ^ 2)).trans_eq (by ring))
  let w (k : (ℕ × Kind) × (ℕ × Kind)) := weight k.1 * weight k.2
  have hsumE : (∑ n ∈ range (x + 1), (∑ k ∈ I, combined k n) ^ 2) ≤ 8 * (∑ k ∈ I, w k) ^ 2 := by
    have hp (k l : (ℕ × Kind) × (ℕ × Kind)) : (∑ n ∈ range (x + 1), combined k n * combined l n) ≤ 8 * w k * w l :=
      le_of_pow_le_pow_left₀ (n := 2) (by decide) (by dsimp [w, weight]; positivity) <|
        (sum_mul_sq_le_sq_mul_sq _ _ _).trans ((by gcongr; exact henergy k; exact henergy l : _ ≤ (8 * w k ^ 2) * (8 * w l ^ 2)).trans_eq (by ring))
    calc _ = ∑ k ∈ I, ∑ l ∈ I, ∑ n ∈ range (x + 1), combined k n * combined l n := by
          simp_rw [pow_two, sum_mul, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ k ∈ I, ∑ l ∈ I, 8 * w k * w l := sum_le_sum fun k _ => sum_le_sum fun l _ => hp k l
      _ = _ := by simp_rw [← mul_sum, ← sum_mul]; rw [← mul_sum, pow_two]; ring
  have hgeom : ∀ m : ℕ, (∑ i ∈ range m, (2 : ℝ) ^ (i + 1)) ≤ 2 ^ (m + 1) := fun m => by
    induction m with | zero => norm_num | succ m hm => rw [sum_range_succ, pow_succ' _ (m + 1)]; linarith
  have hw : (∑ k ∈ indices x, weight k) ≤ 1212 * (2 : ℝ) ^ (Nat.log 16 x + 2) := by
    unfold indices; rw [sum_product]; simp_rw [weight]
    have hk : Fintype.card Kind = 1212 := by norm_num [Kind, Fintype.card_prod]
    simp only [sum_const, card_univ, hk, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
  have hpow : ((16 : ℝ) ^ (Nat.log 16 x)) ≤ x := by exact_mod_cast Nat.pow_log_le_self 16 hx
  calc _ ≤ ∑ n ∈ range (x + 1), (∑ k ∈ I, combined k n) ^ 2 := sum_le_sum fun n hn => by gcongr; exact hreps n (by have := mem_range.1 hn; omega)
    _ ≤ 8 * (∑ k ∈ I, w k) ^ 2 := hsumE
    _ = 8 * (∑ k ∈ indices x, weight k) ^ 4 := by dsimp [I, w]; rw [sum_product]; simp [← mul_sum, ← sum_mul]; ring
    _ ≤ 8 * (1212 * (2 : ℝ) ^ (Nat.log 16 x + 2)) ^ 4 := by gcongr; exact sum_nonneg fun _ _ => by unfold weight; positivity
    _ = (8 * 1212 ^ 4 * 16 ^ 2 : ℝ) * 16 ^ (Nat.log 16 x) := by rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, pow_add]; ring
    _ ≤ _ := by gcongr

end OMA.E1192

open Finset Filter OMA.E1192 in
theorem OMA.solution : type_of% @Erdos1192.erdos_1192.variants.ruzsa := by
  refine ⟨basis, eventually_cover.mono fun n ⟨a, ha, b, hb, hab⟩ => ?_, Asymptotics.IsBigO.of_bound (8 * 1212 ^ 4 * 16 ^ 2) ?_⟩
  · unfold Erdos1192.f_r
    have hfin : {v : Fin 2 → ℕ | (∀ i, v i ∈ basis) ∧ ∑ i, v i = n}.Finite :=
      Set.Finite.of_injOn (f := firstTwo) (t := Set.Iic n ×ˢ Set.Iic n)
        (fun v ⟨_, hs⟩ => by simp only [Fin.sum_univ_two] at hs; exact ⟨by change v 0 ≤ n; omega, by change v 1 ≤ n; omega⟩)
        firstTwo_inj.injOn ((Set.finite_Iic n).prod (Set.finite_Iic n))
    exact (Set.ncard_pos hfin).2 ⟨![a, b], fun i => by fin_cases i <;> assumption, by simpa [Fin.sum_univ_two] using hab⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
    have hs : (0 : ℝ) ≤ ∑ n ∈ range (x + 1), (Erdos1192.f_r basis 2 n : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x)] using bound_sum (by omega)
