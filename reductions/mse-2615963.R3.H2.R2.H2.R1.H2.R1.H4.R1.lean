import OMAReductions.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H4_R1

open Finset

private theorem left_period {b l r : ℕ} (hn : 1 ≤ b * l * r)
    (hl : (l * (l + 1)) ∣ (b * r + 1)) : (l + 1) ∣ (b * l * r - 1) := by
  have h := Int.natCast_dvd_natCast.mpr ((dvd_mul_left (l + 1) l).trans hl)
  push_cast at h
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_sub hn]
  push_cast
  convert dvd_sub (dvd_mul_left ((l : ℤ) + 1) ((b : ℤ) * r)) h using 1 <;> first | rfl | ring

private theorem right_period {b l r : ℕ} (hn : 1 ≤ b * l * r) (hbl : 1 ≤ b * l)
    (hr : 1 ≤ r) (hd : (r * (r - 1)) ∣ (b * l - 1)) :
    (r - 1) ∣ (b * l * r - 1) := by
  have h := Int.natCast_dvd_natCast.mpr ((dvd_mul_left (r - 1) r).trans hd)
  push_cast [Nat.cast_sub hr, Nat.cast_sub hbl] at h
  apply Int.natCast_dvd_natCast.mp
  push_cast [Nat.cast_sub hr, Nat.cast_sub hn]
  convert dvd_add (h.mul_left (r : ℤ)) (dvd_refl ((r : ℤ) - 1)) using 1 <;> first | rfl | ring

def H1 : Prop :=
  ∀ (t : Finset ℕ) (n : ℕ) (e : ℕ → ℤ),
    (∏ p ∈ t, p) = n → (∀ p ∈ t, p.Prime ∧ 5 ≤ p) →
    50 ≤ n → Odd n → t.card ≤ 9 → (∀ p ∈ t,
        (e p = 1 ∧ (p - 1) ∣ (n - 1) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
      (e p = -1 ∧ (p + 1) ∣ (n - 1) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1))) →
    (∑ p ∈ t, e p * (n / p : ℕ)) = 1 ∧ t.card % 2 = 1 ∧
    (n % 4 = 3 → t.card % 4 = 1)

def H2 : Prop :=
  ∀ (s : Finset ℕ) (l r : ℕ) (e : ℕ → ℤ),
    let b := ∏ p ∈ s, p
    let n := b * l * r
    ((l.Prime ∧ 5 ≤ l ∧ 3 ≤ s.card ∧ (∀ p ∈ s, p.Prime ∧ Odd p ∧ p < l) ∧
      b.Coprime (l * (l + 1)) ∧
      (∀ p ∈ s, (b * l).Coprime (p - 1) ∨ (b * l).Coprime (p + 1))) ∧
    37 < l ∧ r ∈ (b * l - 1).primeFactors ∧ l < r ∧
    (r * (r - 1)) ∣ (b * l - 1) ∧ (l * (l + 1)) ∣ (b * r + 1) ∧
    ¬ ((l - 1) ∣ (n - 1)) ∧ ¬ ((r + 1) ∣ (n - 1)) ∧
    (s.card = 3 → 5 ∉ s) ∧
    (3 ∈ s → 101 ≤ s.card + 2 ∧ l % 12 = 1 ∧ r % 12 = 11 ∧
      ∀ p ∈ s, p = 3 ∨ p % 12 = 1 ∨ p % 12 = 11) ∧
    (∀ p ∈ s,
      ((p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
      ((p + 1) ∣ (n - 1) ∧ ¬ ((p - 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1)))) → 3 ∉ s →
    (s.card = 3 ∨ s.card = 5 ∨ s.card = 7) →
    let t := insert r (insert l s)
    (n % 4 = 3 → s.card = 3 ∨ s.card = 7) →
    e l = -1 → e r = 1 →
    (∀ p ∈ t,
        (e p = 1 ∧ (p - 1) ∣ (n - 1) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
      (e p = -1 ∧ (p + 1) ∣ (n - 1) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1))) →
    (∑ p ∈ t, e p * (n / p : ℕ)) = 1 → False

def H3 : Prop :=
  ∀ (s : Finset ℕ) (l r : ℕ),
    let b := ∏ p ∈ s, p
    let n := b * l * r
    ((l.Prime ∧ 5 ≤ l ∧ 3 ≤ s.card ∧ (∀ p ∈ s, p.Prime ∧ Odd p ∧ p < l) ∧
      b.Coprime (l * (l + 1)) ∧
      (∀ p ∈ s, (b * l).Coprime (p - 1) ∨ (b * l).Coprime (p + 1))) ∧
    37 < l ∧ r ∈ (b * l - 1).primeFactors ∧ l < r ∧
    (r * (r - 1)) ∣ (b * l - 1) ∧ (l * (l + 1)) ∣ (b * r + 1) ∧
    ¬ ((l - 1) ∣ (n - 1)) ∧ ¬ ((r + 1) ∣ (n - 1)) ∧
    (s.card = 3 → 5 ∉ s) ∧
    (3 ∈ s → 101 ≤ s.card + 2 ∧ l % 12 = 1 ∧ r % 12 = 11 ∧
      ∀ p ∈ s, p = 3 ∨ p % 12 = 1 ∨ p % 12 = 11) ∧
    (∀ p ∈ s,
      ((p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
      ((p + 1) ∣ (n - 1) ∧ ¬ ((p - 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1)))) → 8 ≤ s.card → False

theorem main : H1 → H2 → H3 → OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 s l
  dsimp only
  intro pref llarge r rmem lr rd ld
  intro lex rex nofive three gs
  let b := ∏ p ∈ s, p
  let n := b * l * r
  have cand :
    (l.Prime ∧ 5 ≤ l ∧ 3 ≤ s.card ∧ (∀ p ∈ s, p.Prime ∧ Odd p ∧ p < l) ∧
      b.Coprime (l * (l + 1)) ∧
      (∀ p ∈ s, (b * l).Coprime (p - 1) ∨ (b * l).Coprime (p + 1))) ∧
    37 < l ∧ r ∈ (b * l - 1).primeFactors ∧ l < r ∧
    (r * (r - 1)) ∣ (b * l - 1) ∧ (l * (l + 1)) ∣ (b * r + 1) ∧
    ¬ ((l - 1) ∣ (n - 1)) ∧ ¬ ((r + 1) ∣ (n - 1)) ∧
    (s.card = 3 → 5 ∉ s) ∧
    (3 ∈ s → 101 ≤ s.card + 2 ∧ l % 12 = 1 ∧ r % 12 = 11 ∧
      ∀ p ∈ s, p = 3 ∨ p % 12 = 1 ∨ p % 12 = 11) ∧
    (∀ p ∈ s,
      ((p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
      ((p + 1) ∣ (n - 1) ∧ ¬ ((p - 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1))) :=
    ⟨pref, llarge, rmem, lr, rd, ld, lex, rex, nofive, three, gs⟩
  by_cases big : 8 ≤ s.card
  · exact h3 s l r cand big
  have no3 : 3 ∉ s := fun h => by have := (three h).1; omega
  obtain ⟨lp, hl, many, members, _, _⟩ := pref
  have rp : r.Prime := Nat.prime_of_mem_primeFactors rmem
  have rl : r ∉ s := fun h => by have := (members r h).2.2; omega
  have ll : l ∉ s := fun h => (lt_irrefl l) (members l h).2.2
  have rls : r ∉ insert l s := by simp [rl, ne_of_gt lr]
  let t := insert r (insert l s)
  have prod_eq : (∏ p ∈ t, p) = n := by
    dsimp [t, n, b]
    rw [prod_insert rls, prod_insert ll]
    ring
  have count : t.card = s.card + 2 := by
    simp [t, card_insert_of_notMem, rls, ll]
  have smallPrimes : ∀ p ∈ s, p.Prime ∧ 5 ≤ p := by
    intro p hp
    obtain ⟨pp, po, _⟩ := members p hp
    have p2 := pp.two_le
    have mod2 := Nat.odd_iff.mp po
    have p3 : p ≠ 3 := fun eq => no3 (eq ▸ hp)
    exact ⟨pp, by omega⟩
  have primes : ∀ p ∈ t, p.Prime ∧ 5 ≤ p := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨rp, by omega⟩
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨lp, hl⟩
    · exact smallPrimes p hp
  have bpos : 0 < b := Finset.prod_pos fun p hp => (members p hp).1.pos
  have hbl : 1 ≤ b * l := Nat.mul_pos bpos lp.pos
  have hn : 50 ≤ n := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ b from bpos)
      (show 38 ≤ l by omega)) (show 39 ≤ r by omega)
    change 50 ≤ b * l * r
    omega
  have oddn : Odd n := by
    have ob : Odd b := by
      have h : ∀ p ∈ s, p ≡ 1 [MOD 2] := fun p hp => Nat.odd_iff.mp (members p hp).2.1
      exact Nat.odd_iff.mpr (Nat.ModEq.prod_one h)
    have ol : Odd l := lp.odd_of_ne_two (by omega)
    have oright : Odd r := rp.odd_of_ne_two (by omega)
    exact (ob.mul ol).mul oright
  have ql : n / l = b * r := by
    rw [show n = (b * r) * l by dsimp [n]; ring, Nat.mul_div_cancel _ lp.pos]
  have qr : n / r = b * l := Nat.mul_div_cancel _ rp.pos
  have hld : l ∣ b * r + 1 := (dvd_mul_right _ _).trans ld
  have hrd : r ∣ b * l - 1 := (dvd_mul_right _ _).trans rd
  have hlmod : Int.ModEq (l : ℤ) ((n / l : ℕ) : ℤ) (-1) := by
    rw [ql]
    have hz := Int.natCast_dvd_natCast.mpr hld
    push_cast at hz
    apply Int.ModEq.symm
    exact Int.modEq_iff_dvd.mpr hz
  have hrmod : Int.ModEq (r : ℤ) ((n / r : ℕ) : ℤ) 1 := by
    rw [qr]
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    have hz := Int.natCast_dvd_natCast.mpr hrd
    push_cast [Nat.cast_sub hbl] at hz
    exact hz
  let Signed (n p : ℕ) (e : ℤ) : Prop :=
    (e = 1 ∧ (p - 1) ∣ (n - 1) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
    (e = -1 ∧ (p + 1) ∣ (n - 1) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1))
  have topL : Signed n l (-1) :=
    Or.inr ⟨rfl, left_period (by omega) ld, hlmod⟩
  have topR : Signed n r 1 :=
    Or.inl ⟨rfl, right_period (by omega) hbl (by omega) rd, hrmod⟩
  have ex : ∀ p ∈ t, ∃ e, Signed n p e := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨1, topR⟩
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨-1, topL⟩
    rcases gs p hp with ⟨per, _, modp⟩ | ⟨per, _, modp⟩
    · exact ⟨1, Or.inl ⟨rfl, per, modp⟩⟩
    · exact ⟨-1, Or.inr ⟨rfl, per, modp⟩⟩
  classical
  let e (p : ℕ) : ℤ := if hp : p ∈ t then Classical.choose (ex p hp) else 1
  have periods : ∀ p ∈ t, Signed n p (e p) := by
    intro p hp
    simpa only [e, dif_pos hp] using Classical.choose_spec (ex p hp)
  have esl : e l = -1 := by
    rcases periods l (mem_insert_of_mem (mem_insert_self _ _)) with ⟨_, hp, _⟩ | h
    · exact (lex hp).elim
    · exact h.1
  have esr : e r = 1 := by
    rcases periods r (mem_insert_self _ _) with h | ⟨_, hp, _⟩
    · exact h.1
    · exact (rex hp).elim
  obtain ⟨sum, parity, mod4⟩ := h1 t n e prod_eq primes hn oddn (by omega) periods
  have hs : s.card = 3 ∨ s.card = 5 ∨ s.card = 7 := by omega
  have hs4 : n % 4 = 3 → s.card = 3 ∨ s.card = 7 := by
    intro h
    have := mod4 h
    omega
  exact h2 s l r e cand no3 hs hs4 esl esr periods sum

end OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H4_R1
