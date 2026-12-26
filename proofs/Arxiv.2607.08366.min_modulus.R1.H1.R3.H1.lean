import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R3
import Mathlib

-- Source: reductions/Arxiv.2607.08366.min_modulus.R1.H1.R3.lean
-- Credit: @bigdegenenergy

/-
# Odd-modulus bound for sets of size at most 5 in `Arxiv.2607.08366`

Proof of `OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3.H1`.
For odd `N`, any valid set `A ⊆ ZMod N` is a Sidon set (every nonzero difference `a - b` is
distinct), forcing `#A * (#A - 1) + 1 ≤ N`. This immediately proves `2 ^ #A ≤ N + 1` for
`#A ≤ 3`, leaving only `(4, 13)` and `(5, N)` with `N ∈ {21, 23, 25, 27, 29}`. Shifting by
the start of a minimum cyclic gap normalizes `0 ∈ A` and `min (A \ {0}) ≤ 5`, and
allocation-free incremental Sidon pruning eliminates every remaining tuple in `decide +kernel`.
-/

namespace Arxiv260708366H1

open Finset Arxiv.«2607.08366»

private lemma isValidMod_translate {N : ℕ} {A : Finset (ZMod N)} (t : ZMod N)
    (hA : IsValidMod A) : IsValidMod (A.image (fun x => x - t)) := by
  intro m hcard hsum y hy
  have hinj : Function.Injective (fun x : ZMod N => x - t) := fun x1 x2 h => by
    simpa using congrArg (· + t) h
  have hcard_img : #(A.image (fun x => x - t)) = #A :=
    Finset.card_image_of_injective A hinj
  let m' : ZMod N → ℕ := fun x => m (x - t)
  have hm'_card : ∑ x ∈ A, m' x = #A := by
    have := Finset.sum_image (f := m) (g := fun x : ZMod N => x - t) (s := A)
      (fun a _ b _ h => hinj h)
    rw [← this, hcard, hcard_img]
  have hm'_sum : ∑ x ∈ A, (m' x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 : ∑ x ∈ A, (m' x : ZMod N) * (x - t) = ∑ x ∈ A, (x - t) := by
      have hl := Finset.sum_image (f := fun z => (m z : ZMod N) * z)
        (g := fun x : ZMod N => x - t) (s := A) (fun a _ b _ h => hinj h)
      have hr := Finset.sum_image (f := fun z : ZMod N => z)
        (g := fun x : ZMod N => x - t) (s := A) (fun a _ b _ h => hinj h)
      simpa [m', hl, hr] using hsum
    have hlhs : ∑ x ∈ A, (m' x : ZMod N) * (x - t) =
        (∑ x ∈ A, (m' x : ZMod N) * x) - (∑ x ∈ A, (m' x : ZMod N)) * t := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hrhs : ∑ x ∈ A, (x - t) = (∑ x ∈ A, x) - (#A : ZMod N) * t := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum_m' : ∑ x ∈ A, (m' x : ZMod N) = (#A : ZMod N) := by
      rw [← Nat.cast_sum, hm'_card]
    rw [hlhs, hrhs, hsum_m'] at h1
    exact sub_left_inj.mp h1
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact hA m' hm'_card hm'_sum x hx

private lemma two_mul_eq_zero_of_odd {N : ℕ} (hodd : N % 2 = 1) {z : ZMod N}
    (hz : (2 : ZMod N) * z = 0) : z = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hcop : Nat.Coprime 2 N :=
    (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
  have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).mpr hcop
  exact hu.mul_right_eq_zero.mp hz

private lemma isValidMod_sidon {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hA : IsValidMod A) {a b c d : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : a - b = c - d) : a = c ∧ b = d := by
  by_contra hne
  have had_eq_bc : a + d = b + c := by
    have := congrArg (· + b + d) heq
    simpa [sub_add_cancel, add_assoc, add_comm, add_left_comm] using this
  have hbc : b ≠ c ∨ a ≠ d := by
    by_contra hall
    push Not at hall
    obtain ⟨rfl, rfl⟩ := hall
    have h2 : (2 : ZMod N) * (a - b) = 0 := by
      have : a + a = b + b := had_eq_bc
      linear_combination this
    exact hab (sub_eq_zero.mp (two_mul_eq_zero_of_odd hodd h2))
  rcases hbc with hbc_ne | had_ne
  · let m : ZMod N → ℕ := fun x =>
      (if x = b ∨ x = c then 0 else 1) + (if x = a then 1 else 0) + (if x = d then 1 else 0)
    have hcard : ∑ x ∈ A, m x = #A := by
      simp only [m, Finset.sum_add_distrib, Finset.sum_ite_eq', ha, hd, ↓reduceIte]
      have h0 : ∑ x ∈ A, (if x = b ∨ x = c then 0 else 1) = #A - 2 := by
        have hsub : ({b, c} : Finset (ZMod N)) ⊆ A := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hfilt : (A.filter fun x => ¬ (x = b ∨ x = c)) = A \ {b, c} := by
          ext x; simp [Finset.mem_sdiff]
        calc ∑ x ∈ A, (if x = b ∨ x = c then 0 else 1)
            = ∑ x ∈ A, (if ¬ (x = b ∨ x = c) then 1 else 0) :=
              Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
          _ = #(A.filter fun x => ¬ (x = b ∨ x = c)) := by simp [Finset.sum_boole]
          _ = #(A \ {b, c}) := by rw [hfilt]
          _ = #A - #{b, c} := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
          _ = #A - 2 := by rw [Finset.card_pair hbc_ne]
      have h2le : 2 ≤ #A := by
        have hsub : ({b, c} : Finset (ZMod N)) ⊆ A := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        simpa [Finset.card_pair hbc_ne] using Finset.card_le_card hsub
      omega
    have hsum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
      have hrewrite : ∀ x ∈ A, (m x : ZMod N) * x =
          x + (if x = a then x else 0) + (if x = d then x else 0) -
            (if x = b then x else 0) - (if x = c then x else 0) := by
        intro x _
        simp only [m]
        by_cases hxb : x = b
        · subst hxb; simp [hbc_ne]; split_ifs <;> ring
        · by_cases hxc : x = c
          · subst hxc; simp [hxb]; split_ifs <;> ring
          · simp [hxb, hxc]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hrewrite]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ha, hb, hc, hd, ↓reduceIte]
      linear_combination had_eq_bc
    have hall1 := hA m hcard hsum
    have hmb := hall1 b hb
    simp only [m, true_or, ↓reduceIte, zero_add] at hmb
    have hba : b ≠ a := hab.symm
    simp only [hba, ↓reduceIte, zero_add] at hmb
    have hbd : b = d := by by_contra h; simp [h] at hmb
    subst hbd
    have hac : a = c := by linear_combination had_eq_bc
    exact hne ⟨hac, rfl⟩
  · let m : ZMod N → ℕ := fun x =>
      (if x = a ∨ x = d then 0 else 1) + (if x = b then 1 else 0) + (if x = c then 1 else 0)
    have hcard : ∑ x ∈ A, m x = #A := by
      simp only [m, Finset.sum_add_distrib, Finset.sum_ite_eq', hb, hc, ↓reduceIte]
      have h0 : ∑ x ∈ A, (if x = a ∨ x = d then 0 else 1) = #A - 2 := by
        have hsub : ({a, d} : Finset (ZMod N)) ⊆ A := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hfilt : (A.filter fun x => ¬ (x = a ∨ x = d)) = A \ {a, d} := by
          ext x; simp [Finset.mem_sdiff]
        calc ∑ x ∈ A, (if x = a ∨ x = d then 0 else 1)
            = ∑ x ∈ A, (if ¬ (x = a ∨ x = d) then 1 else 0) :=
              Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
          _ = #(A.filter fun x => ¬ (x = a ∨ x = d)) := by simp [Finset.sum_boole]
          _ = #(A \ {a, d}) := by rw [hfilt]
          _ = #A - #{a, d} := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
          _ = #A - 2 := by rw [Finset.card_pair had_ne]
      have h2le : 2 ≤ #A := by
        have hsub : ({a, d} : Finset (ZMod N)) ⊆ A := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        simpa [Finset.card_pair had_ne] using Finset.card_le_card hsub
      omega
    have hsum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
      have hrewrite : ∀ x ∈ A, (m x : ZMod N) * x =
          x + (if x = b then x else 0) + (if x = c then x else 0) -
            (if x = a then x else 0) - (if x = d then x else 0) := by
        intro x _
        simp only [m]
        by_cases hxa : x = a
        · subst hxa; simp [had_ne]; split_ifs <;> ring
        · by_cases hxd : x = d
          · subst hxd; simp [hxa]; split_ifs <;> ring
          · simp [hxa, hxd]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hrewrite]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ha, hb, hc, hd, ↓reduceIte]
      linear_combination -had_eq_bc
    have hall1 := hA m hcard hsum
    have hma := hall1 a ha
    simp only [m, true_or, ↓reduceIte, zero_add] at hma
    simp only [hab, ↓reduceIte, zero_add] at hma
    have hac : a = c := by by_contra h; simp [h] at hma
    subst hac
    have hbd : b = d := by linear_combination -had_eq_bc
    exact hne ⟨rfl, hbd⟩

private lemma sidon_card_bound {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hA : IsValidMod A) : #A * (#A - 1) + 1 ≤ N := by
  have : NeZero N := ⟨by omega⟩
  set P := A.offDiag
  have hinj : Set.InjOn (fun p : ZMod N × ZMod N => p.1 - p.2) (P : Set (ZMod N × ZMod N)) := by
    intro p hp q hq heq
    rw [Finset.mem_coe, Finset.mem_offDiag] at hp hq
    obtain ⟨h1, h2⟩ := isValidMod_sidon hodd hA hp.1 hp.2.1 hq.1 hq.2.1 hp.2.2 heq
    exact Prod.ext h1 h2
  have hsub : P.image (fun p => p.1 - p.2) ⊆ Finset.univ.erase (0 : ZMod N) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_offDiag] at hp
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hp.2.2, Finset.mem_univ _⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.offDiag_card,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hle
  have hmul : #A * (#A - 1) = #A * #A - #A := by
    cases h : #A with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  rw [hmul]
  omega

-- Allocation-free Nat loops and incremental Sidon pruning
private def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allLt k f

private lemma allLt_spec {n : ℕ} {f : ℕ → Bool} (h : allLt n f = true) :
    ∀ k, k < n → f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [allLt, Bool.and_eq_true] at h
    intro k hk
    by_cases hkn : k = n
    · subst hkn; exact h.1
    · exact ih h.2 k (by omega)

private def anyLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | k + 1, f => f k || anyLt k f

private lemma anyLt_spec {n : ℕ} {f : ℕ → Bool} (h : anyLt n f = true) :
    ∃ k, k < n ∧ f k = true := by
  induction n with
  | zero => simp [anyLt] at h
  | succ n ih =>
    simp only [anyLt, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨n, Nat.lt_succ_self n, h1⟩
    · obtain ⟨k, hk, hf⟩ := ih h2
      exact ⟨k, Nat.lt_succ_of_lt hk, hf⟩

private def ok2 (N x y : ℕ) : Bool := decide (x ≠ y) && decide (x + y ≠ N)

private lemma ok2_of_sidon {N : ℕ} [NeZero N] (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hA : IsValidMod A) {p q r s : ℕ}
    (hp : p < N) (hq : q < N) (hr : r < N) (hs : s < N)
    (hpq : q < p) (hrs : s < r) (hne : p ≠ r ∨ q ≠ s)
    (hpA : (p : ZMod N) ∈ A) (hqA : (q : ZMod N) ∈ A)
    (hrA : (r : ZMod N) ∈ A) (hsA : (s : ZMod N) ∈ A) :
    ok2 N (p - q) (r - s) = true := by
  simp only [ok2, Bool.and_eq_true, decide_eq_true_eq]
  have ne_cast : ∀ {x y : ℕ}, x < y → y < N → (x : ZMod N) ≠ (y : ZMod N) := by
    intro x y hxy hyN h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hyN] at hv
    omega
  constructor
  · intro heq
    have hZ : (p : ZMod N) - (q : ZMod N) = (r : ZMod N) - (s : ZMod N) := by
      have h1 : ((p - q : ℕ) : ZMod N) = (p : ZMod N) - (q : ZMod N) := Nat.cast_sub (by omega)
      have h2 : ((r - s : ℕ) : ZMod N) = (r : ZMod N) - (s : ZMod N) := Nat.cast_sub (by omega)
      rw [← h1, ← h2, heq]
    obtain ⟨hpr, hqs⟩ := isValidMod_sidon hodd hA hpA hqA hrA hsA (ne_cast hpq hp).symm hZ
    have hprN : p = r := by
      have hv := congrArg ZMod.val hpr
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hr] at hv; exact hv
    have hqsN : q = s := by
      have hv := congrArg ZMod.val hqs
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hs] at hv; exact hv
    rcases hne with h | h <;> exact h (by assumption)
  · intro hsum
    have hZ : (p : ZMod N) - (q : ZMod N) = (s : ZMod N) - (r : ZMod N) := by
      have h1 : ((p - q : ℕ) : ZMod N) = (p : ZMod N) - (q : ZMod N) := Nat.cast_sub (by omega)
      have h2 : ((r - s : ℕ) : ZMod N) = (r : ZMod N) - (s : ZMod N) := Nat.cast_sub (by omega)
      have h3 : ((p - q : ℕ) : ZMod N) + ((r - s : ℕ) : ZMod N) = 0 := by
        rw [← Nat.cast_add, hsum, ZMod.natCast_self]
      rw [h1, h2] at h3
      linear_combination h3
    obtain ⟨hps, hqr⟩ := isValidMod_sidon hodd hA hpA hqA hsA hrA (ne_cast hpq hp).symm hZ
    have hpsN : p = s := by
      have hv := congrArg ZMod.val hps
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hs] at hv; exact hv
    have hqrN : q = r := by
      have hv := congrArg ZMod.val hqr
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hr] at hv; exact hv
    omega

private def sid3 (N a b : ℕ) : Bool :=
  ok2 N a b && ok2 N a (b - a) && ok2 N b (b - a)

private def sid4 (N a b c : ℕ) : Bool :=
  sid3 N a b &&
  ok2 N a c && ok2 N b c && ok2 N (b - a) c &&
  ok2 N a (c - a) && ok2 N b (c - a) && ok2 N (b - a) (c - a) && ok2 N c (c - a) &&
  ok2 N a (c - b) && ok2 N b (c - b) && ok2 N (b - a) (c - b) && ok2 N c (c - b) && ok2 N (c - a) (c - b)

private def sid5 (N a b c d : ℕ) : Bool :=
  ok2 N a d && ok2 N b d && ok2 N (b - a) d && ok2 N c d && ok2 N (c - a) d && ok2 N (c - b) d &&
  ok2 N a (d - a) && ok2 N b (d - a) && ok2 N (b - a) (d - a) && ok2 N c (d - a) && ok2 N (c - a) (d - a) && ok2 N (c - b) (d - a) && ok2 N d (d - a) &&
  ok2 N a (d - b) && ok2 N b (d - b) && ok2 N (b - a) (d - b) && ok2 N c (d - b) && ok2 N (c - a) (d - b) && ok2 N (c - b) (d - b) && ok2 N d (d - b) && ok2 N (d - a) (d - b) &&
  ok2 N a (d - c) && ok2 N b (d - c) && ok2 N (b - a) (d - c) && ok2 N c (d - c) && ok2 N (c - a) (d - c) && ok2 N (c - b) (d - c) && ok2 N d (d - c) && ok2 N (d - a) (d - c) && ok2 N (d - b) (d - c)

private lemma sid3_of_valid {N : ℕ} [NeZero N] (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hA : IsValidMod A) {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < N)
    (h0 : (0 : ZMod N) ∈ A) (haA : (a : ZMod N) ∈ A) (hbA : (b : ZMod N) ∈ A) :
    sid3 N a b = true := by
  have hz : (0 : ℕ) < N := by omega
  have h0' : ((0 : ℕ) : ZMod N) ∈ A := by simpa using h0
  simp only [sid3, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa using ok2_of_sidon hodd hA (by omega) hz hb hz ha (by omega) (Or.inl (by omega)) haA h0' hbA h0'
  · simpa using ok2_of_sidon hodd hA (by omega) hz hb (by omega) ha hab (Or.inl (by omega)) haA h0' hbA haA
  · simpa using ok2_of_sidon hodd hA hb hz hb (by omega) (by omega) hab (Or.inr (by omega)) hbA h0' hbA haA

private lemma sid4_of_valid {N : ℕ} [NeZero N] (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hA : IsValidMod A) {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < N)
    (h0 : (0 : ZMod N) ∈ A) (haA : (a : ZMod N) ∈ A) (hbA : (b : ZMod N) ∈ A) (hcA : (c : ZMod N) ∈ A) :
    sid4 N a b c = true := by
  have hz : (0 : ℕ) < N := by omega
  have h0' : ((0 : ℕ) : ZMod N) ∈ A := by simpa using h0
  have h3 := sid3_of_valid hodd hA ha hab (by omega) h0 haA hbA
  simp only [sid4, h3, Bool.true_and, Bool.and_eq_true]
  repeat' constructor
  · simpa using ok2_of_sidon hodd hA (by omega) hz hc hz ha (by omega) (Or.inl (by omega)) haA h0' hcA h0'
  · simpa using ok2_of_sidon hodd hA (by omega) hz hc hz (by omega) (by omega) (Or.inl (by omega)) hbA h0' hcA h0'
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hc hz hab (by omega) (Or.inl (by omega)) hbA haA hcA h0'
  · simpa using ok2_of_sidon hodd hA (by omega) hz hc (by omega) ha (by omega) (Or.inl (by omega)) haA h0' hcA haA
  · simpa using ok2_of_sidon hodd hA (by omega) hz hc (by omega) (by omega) (by omega) (Or.inl (by omega)) hbA h0' hcA haA
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hc (by omega) hab (by omega) (Or.inl (by omega)) hbA haA hcA haA
  · simpa using ok2_of_sidon hodd hA hc hz hc (by omega) (by omega) (by omega) (Or.inr (by omega)) hcA h0' hcA haA
  · simpa using ok2_of_sidon hodd hA (by omega) hz hc (by omega) ha hbc (Or.inl (by omega)) haA h0' hcA hbA
  · simpa using ok2_of_sidon hodd hA (by omega) hz hc (by omega) (by omega) hbc (Or.inl (by omega)) hbA h0' hcA hbA
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hc (by omega) hab hbc (Or.inl (by omega)) hbA haA hcA hbA
  · simpa using ok2_of_sidon hodd hA hc hz hc (by omega) (by omega) hbc (Or.inr (by omega)) hcA h0' hcA hbA
  · simpa using ok2_of_sidon hodd hA hc (by omega) hc (by omega) (by omega) hbc (Or.inr (by omega)) hcA haA hcA hbA

private lemma sid5_of_valid {N : ℕ} [NeZero N] (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hA : IsValidMod A) {a b c d : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N)
    (h0 : (0 : ZMod N) ∈ A) (haA : (a : ZMod N) ∈ A) (hbA : (b : ZMod N) ∈ A)
    (hcA : (c : ZMod N) ∈ A) (hdA : (d : ZMod N) ∈ A) :
    sid5 N a b c d = true := by
  have hz : (0 : ℕ) < N := by omega
  have h0' : ((0 : ℕ) : ZMod N) ∈ A := by simpa using h0
  simp only [sid5, Bool.and_eq_true]
  repeat' constructor
  · simpa using ok2_of_sidon hodd hA (by omega) hz hd hz ha (by omega) (Or.inl (by omega)) haA h0' hdA h0'
  · simpa using ok2_of_sidon hodd hA (by omega) hz hd hz (by omega) (by omega) (Or.inl (by omega)) hbA h0' hdA h0'
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hd hz hab (by omega) (Or.inl (by omega)) hbA haA hdA h0'
  · simpa using ok2_of_sidon hodd hA (by omega) hz hd hz (by omega) (by omega) (Or.inl (by omega)) hcA h0' hdA h0'
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hd hz (by omega) (by omega) (Or.inl (by omega)) hcA haA hdA h0'
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hd hz hbc (by omega) (Or.inl (by omega)) hcA hbA hdA h0'
  · simpa using ok2_of_sidon hodd hA (by omega) hz hd (by omega) ha (by omega) (Or.inl (by omega)) haA h0' hdA haA
  · simpa using ok2_of_sidon hodd hA (by omega) hz hd (by omega) (by omega) (by omega) (Or.inl (by omega)) hbA h0' hdA haA
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hd (by omega) hab (by omega) (Or.inl (by omega)) hbA haA hdA haA
  · simpa using ok2_of_sidon hodd hA (by omega) hz hd (by omega) (by omega) (by omega) (Or.inl (by omega)) hcA h0' hdA haA
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hd (by omega) (by omega) (by omega) (Or.inl (by omega)) hcA haA hdA haA
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hd (by omega) hbc (by omega) (Or.inl (by omega)) hcA hbA hdA haA
  · simpa using ok2_of_sidon hodd hA hd hz hd (by omega) (by omega) (by omega) (Or.inr (by omega)) hdA h0' hdA haA
  · simpa using ok2_of_sidon hodd hA (by omega) hz hd (by omega) ha (by omega) (Or.inl (by omega)) haA h0' hdA hbA
  · simpa using ok2_of_sidon hodd hA (by omega) hz hd (by omega) (by omega) (by omega) (Or.inl (by omega)) hbA h0' hdA hbA
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hd (by omega) hab (by omega) (Or.inl (by omega)) hbA haA hdA hbA
  · simpa using ok2_of_sidon hodd hA (by omega) hz hd (by omega) (by omega) (by omega) (Or.inl (by omega)) hcA h0' hdA hbA
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hd (by omega) (by omega) (by omega) (Or.inl (by omega)) hcA haA hdA hbA
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hd (by omega) hbc (by omega) (Or.inl (by omega)) hcA hbA hdA hbA
  · simpa using ok2_of_sidon hodd hA hd hz hd (by omega) (by omega) (by omega) (Or.inr (by omega)) hdA h0' hdA hbA
  · simpa using ok2_of_sidon hodd hA hd (by omega) hd (by omega) (by omega) (by omega) (Or.inr (by omega)) hdA haA hdA hbA
  · simpa using ok2_of_sidon hodd hA (by omega) hz hd (by omega) ha hcd (Or.inl (by omega)) haA h0' hdA hcA
  · simpa using ok2_of_sidon hodd hA (by omega) hz hd (by omega) (by omega) hcd (Or.inl (by omega)) hbA h0' hdA hcA
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hd (by omega) hab hcd (Or.inl (by omega)) hbA haA hdA hcA
  · simpa using ok2_of_sidon hodd hA (by omega) hz hd (by omega) (by omega) hcd (Or.inl (by omega)) hcA h0' hdA hcA
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hd (by omega) (by omega) hcd (Or.inl (by omega)) hcA haA hdA hcA
  · simpa using ok2_of_sidon hodd hA (by omega) (by omega) hd (by omega) hbc hcd (Or.inl (by omega)) hcA hbA hdA hcA
  · simpa using ok2_of_sidon hodd hA hd hz hd (by omega) (by omega) hcd (Or.inr (by omega)) hdA h0' hdA hcA
  · simpa using ok2_of_sidon hodd hA hd (by omega) hd (by omega) (by omega) hcd (Or.inr (by omega)) hdA haA hdA hcA
  · simpa using ok2_of_sidon hodd hA hd (by omega) hd (by omega) (by omega) hcd (Or.inr (by omega)) hdA hbA hdA hcA

private def hasWitness4 (N a b c : ℕ) : Bool :=
  let tgt := (a + b + c) % N
  anyLt 5 fun c1 =>
    anyLt (5 - c1) fun c2 =>
      anyLt (5 - c1 - c2) fun c3 =>
        let c0 := 4 - c1 - c2 - c3
        !(c0 == 1 && c1 == 1 && c2 == 1 && c3 == 1) &&
          ((c1 * a + c2 * b + c3 * c) % N == tgt)

private def check4 (N : ℕ) : Bool :=
  allLt (N - 1) fun a0 =>
    let a := a0 + 1
    allLt (N - 1 - a) fun b0 =>
      let b := a + 1 + b0
      if !sid3 N a b then true
      else allLt (N - 1 - b) fun c0 =>
        let c := b + 1 + c0
        if !sid4 N a b c then true
        else hasWitness4 N a b c

private lemma h_check4_13 : check4 13 = true := by decide +kernel

private def hasWitness5 (N a b c d : ℕ) : Bool :=
  let tgt := (a + b + c + d) % N
  anyLt 6 fun c1 =>
    anyLt (6 - c1) fun c2 =>
      anyLt (6 - c1 - c2) fun c3 =>
        anyLt (6 - c1 - c2 - c3) fun c4 =>
          let c0 := 5 - c1 - c2 - c3 - c4
          !(c0 == 1 && c1 == 1 && c2 == 1 && c3 == 1 && c4 == 1) &&
            ((c1 * a + c2 * b + c3 * c + c4 * d) % N == tgt)

private def check5A (N a : ℕ) : Bool :=
  allLt (N - 1 - a) fun b0 =>
    let b := a + 1 + b0
    if !sid3 N a b then true
    else allLt (N - 1 - b) fun c0 =>
      let c := b + 1 + c0
      if !sid4 N a b c then true
      else allLt (N - 1 - c) fun d0 =>
        let d := c + 1 + d0
        if !sid5 N a b c d then true
        else hasWitness5 N a b c d

private lemma h_check5_21 : allLt 5 (fun a0 => check5A 21 (a0 + 1)) = true := by decide +kernel
private lemma h_check5_23 : allLt 5 (fun a0 => check5A 23 (a0 + 1)) = true := by decide +kernel
private lemma h_check5_25 : allLt 5 (fun a0 => check5A 25 (a0 + 1)) = true := by decide +kernel
private lemma h_check5_27_1 : check5A 27 1 = true := by decide +kernel
private lemma h_check5_27_2 : check5A 27 2 = true := by decide +kernel
private lemma h_check5_27_3 : check5A 27 3 = true := by decide +kernel
private lemma h_check5_27_4 : check5A 27 4 = true := by decide +kernel
private lemma h_check5_27_5 : check5A 27 5 = true := by decide +kernel
private lemma h_check5_29_1 : check5A 29 1 = true := by decide +kernel
private lemma h_check5_29_2 : check5A 29 2 = true := by decide +kernel
private lemma h_check5_29_3 : check5A 29 3 = true := by decide +kernel
private lemma h_check5_29_4 : check5A 29 4 = true := by decide +kernel
private lemma h_check5_29_5 : check5A 29 5 = true := by decide +kernel

private lemma false_of_hasWitness4 {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : IsValidMod A) {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < N)
    (hAeq : A = {(0 : ZMod N), (a : ZMod N), (b : ZMod N), (c : ZMod N)})
    (hw : hasWitness4 N a b c = true) : False := by
  obtain ⟨c1, hc1, hw⟩ := anyLt_spec hw
  obtain ⟨c2, hc2, hw⟩ := anyLt_spec hw
  obtain ⟨c3, hc3, hw⟩ := anyLt_spec hw
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, beq_iff_eq] at hw
  obtain ⟨hne, hmod⟩ := hw
  set c0 := 4 - c1 - c2 - c3
  have ne_of_lt : ∀ {x y : ℕ}, x < y → y < N → (x : ZMod N) ≠ (y : ZMod N) := by
    intro x y hxy hyN h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hyN] at this
    omega
  have h0a := ne_of_lt ha (by omega); have h0b := ne_of_lt (by omega : 0 < b) (by omega)
  have h0c := ne_of_lt (by omega : 0 < c) hc; have habZ := ne_of_lt hab (by omega)
  have hacZ := ne_of_lt (by omega : a < c) hc; have hbcZ := ne_of_lt hbc hc
  simp only [Nat.cast_zero] at h0a h0b h0c
  let m : ZMod N → ℕ := fun x =>
    if x = 0 then c0 else if x = (a : ZMod N) then c1 else if x = (b : ZMod N) then c2 else c3
  have hmcard : ∑ x ∈ A, m x = #A := by
    rw [hAeq]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Finset.card_insert_of_notMem, Finset.card_singleton, h0a, h0b, h0c, habZ, hacZ, hbcZ,
      or_self, not_false_eq_true, m, ↓reduceIte, habZ.symm, hacZ.symm, hbcZ.symm,
      h0a.symm, h0b.symm, h0c.symm]
    omega
  have hmsum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    rw [hAeq]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      h0a, h0b, h0c, habZ, hacZ, hbcZ, or_self, not_false_eq_true, m, ↓reduceIte,
      habZ.symm, hacZ.symm, hbcZ.symm, h0a.symm, h0b.symm, h0c.symm, mul_zero, zero_add]
    have hnat : ((c1 * a + c2 * b + c3 * c : ℕ) : ZMod N) = ((a + b + c : ℕ) : ZMod N) := by
      rw [← ZMod.natCast_mod (c1 * a + c2 * b + c3 * c), hmod, ZMod.natCast_mod]
    push_cast at hnat
    linear_combination hnat
  have hall := hA m hmcard hmsum
  have h0 := hall 0 (by rw [hAeq]; simp)
  have h1 := hall (a : ZMod N) (by rw [hAeq]; simp)
  have h2 := hall (b : ZMod N) (by rw [hAeq]; simp)
  have h3 := hall (c : ZMod N) (by rw [hAeq]; simp)
  simp only [m, ↓reduceIte, h0a.symm, h0b.symm, h0c.symm, habZ.symm, hacZ.symm, hbcZ.symm] at h0 h1 h2 h3
  rcases hne with ((h | h) | h) | h <;> exact h (by assumption)

private lemma false_of_hasWitness5 {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : IsValidMod A) {a b c d : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N)
    (hAeq : A = {(0 : ZMod N), (a : ZMod N), (b : ZMod N), (c : ZMod N), (d : ZMod N)})
    (hw : hasWitness5 N a b c d = true) : False := by
  obtain ⟨c1, hc1, hw⟩ := anyLt_spec hw
  obtain ⟨c2, hc2, hw⟩ := anyLt_spec hw
  obtain ⟨c3, hc3, hw⟩ := anyLt_spec hw
  obtain ⟨c4, hc4, hw⟩ := anyLt_spec hw
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, beq_iff_eq] at hw
  obtain ⟨hne, hmod⟩ := hw
  set c0 := 5 - c1 - c2 - c3 - c4
  have ne_of_lt : ∀ {x y : ℕ}, x < y → y < N → (x : ZMod N) ≠ (y : ZMod N) := by
    intro x y hxy hyN h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hyN] at this
    omega
  have h0a := ne_of_lt ha (by omega); have h0b := ne_of_lt (by omega : 0 < b) (by omega)
  have h0c := ne_of_lt (by omega : 0 < c) (by omega); have h0d := ne_of_lt (by omega : 0 < d) hd
  have habZ := ne_of_lt hab (by omega); have hacZ := ne_of_lt (by omega : a < c) (by omega)
  have hadZ := ne_of_lt (by omega : a < d) hd; have hbcZ := ne_of_lt hbc (by omega)
  have hbdZ := ne_of_lt (by omega : b < d) hd; have hcdZ := ne_of_lt hcd hd
  simp only [Nat.cast_zero] at h0a h0b h0c h0d
  let m : ZMod N → ℕ := fun x =>
    if x = 0 then c0 else if x = (a : ZMod N) then c1 else if x = (b : ZMod N) then c2
    else if x = (c : ZMod N) then c3 else c4
  have hmcard : ∑ x ∈ A, m x = #A := by
    rw [hAeq]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Finset.card_insert_of_notMem, Finset.card_singleton, h0a, h0b, h0c, h0d, habZ, hacZ, hadZ,
      hbcZ, hbdZ, hcdZ, or_self, not_false_eq_true, m, ↓reduceIte,
      h0a.symm, h0b.symm, h0c.symm, h0d.symm, habZ.symm, hacZ.symm, hadZ.symm, hbcZ.symm, hbdZ.symm, hcdZ.symm]
    omega
  have hmsum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    rw [hAeq]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      h0a, h0b, h0c, h0d, habZ, hacZ, hadZ, hbcZ, hbdZ, hcdZ, or_self, not_false_eq_true, m, ↓reduceIte,
      h0a.symm, h0b.symm, h0c.symm, h0d.symm, habZ.symm, hacZ.symm, hadZ.symm, hbcZ.symm, hbdZ.symm, hcdZ.symm,
      mul_zero, zero_add]
    have hnat : ((c1 * a + c2 * b + c3 * c + c4 * d : ℕ) : ZMod N) = ((a + b + c + d : ℕ) : ZMod N) := by
      rw [← ZMod.natCast_mod (c1 * a + c2 * b + c3 * c + c4 * d), hmod, ZMod.natCast_mod]
    push_cast at hnat
    linear_combination hnat
  have hall := hA m hmcard hmsum
  have h0 := hall 0 (by rw [hAeq]; simp)
  have h1 := hall (a : ZMod N) (by rw [hAeq]; simp)
  have h2 := hall (b : ZMod N) (by rw [hAeq]; simp)
  have h3 := hall (c : ZMod N) (by rw [hAeq]; simp)
  have h4 := hall (d : ZMod N) (by rw [hAeq]; simp)
  simp only [m, ↓reduceIte, h0a.symm, h0b.symm, h0c.symm, h0d.symm, habZ.symm, hacZ.symm, hadZ.symm,
    hbcZ.symm, hbdZ.symm, hcdZ.symm] at h0 h1 h2 h3 h4
  rcases hne with (((h | h) | h) | h) | h <;> exact h (by assumption)

private lemma false_of_check4 {N : ℕ} [NeZero N] (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hcard : #A = 4) (hA : IsValidMod A) (hchk : check4 N = true) : False := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := hne
  set B := A.image (fun x => x - t)
  have hB : IsValidMod B := isValidMod_translate t hA
  have hBcard : #B = 4 := by
    rw [Finset.card_image_of_injective A (fun x1 x2 h => by simpa using congrArg (· + t) h), hcard]
  have h0B : (0 : ZMod N) ∈ B := Finset.mem_image.mpr ⟨t, ht, sub_self t⟩
  set S := (B.erase 0).image ZMod.val
  have hScard : #S = 3 := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective N), Finset.card_erase_of_mem h0B, hBcard]
  set L := S.sort (· ≤ ·)
  have hLlen : L.length = 3 := by rw [Finset.length_sort, hScard]
  have hLnd : L.Nodup := S.sort_nodup (· ≤ ·)
  have hLpw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  rcases hL : L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [hL] at hLlen
  rw [hL] at hLnd hLpw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.nodup_cons] at hLnd hLpw
  have hmemS : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c := by
    intro x; rw [← Finset.mem_sort (r := (· ≤ ·))]; change x ∈ L ↔ _; rw [hL]; simp
  have hpos_lt : ∀ x ∈ S, 0 < x ∧ x < N := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
    refine ⟨Nat.pos_of_ne_zero fun h0 => hz0 (ZMod.val_injective N (by rw [h0, ZMod.val_zero])), ZMod.val_lt z⟩
  have ha_pl := hpos_lt a ((hmemS a).mpr (Or.inl rfl))
  have hb_pl := hpos_lt b ((hmemS b).mpr (Or.inr (Or.inl rfl)))
  have hc_pl := hpos_lt c ((hmemS c).mpr (Or.inr (Or.inr rfl)))
  have hab : a < b := lt_of_le_of_ne hLpw.1.1 (fun h => hLnd.1 (Or.inl h))
  have hbc : b < c := lt_of_le_of_ne hLpw.2.1 (fun h => hLnd.2.1 h)
  have hBeq : B = {(0 : ZMod N), (a : ZMod N), (b : ZMod N), (c : ZMod N)} := by
    ext z
    by_cases hz0 : z = 0
    · subst hz0; simp [h0B]
    · simp only [Finset.mem_insert, Finset.mem_singleton, hz0, false_or]
      constructor
      · intro hzB
        have hzv : z.val ∈ S := Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hz0, hzB⟩, rfl⟩
        rcases (hmemS z.val).mp hzv with h | h | h
        · left; rw [← h, ZMod.natCast_zmod_val]
        · right; left; rw [← h, ZMod.natCast_zmod_val]
        · right; right; rw [← h, ZMod.natCast_zmod_val]
      · rintro (rfl | rfl | rfl)
        · obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp ((hmemS a).mpr (Or.inl rfl))
          rw [← hzv, ZMod.natCast_zmod_val]; exact (Finset.mem_erase.mp hz).2
        · obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp ((hmemS b).mpr (Or.inr (Or.inl rfl)))
          rw [← hzv, ZMod.natCast_zmod_val]; exact (Finset.mem_erase.mp hz).2
        · obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp ((hmemS c).mpr (Or.inr (Or.inr rfl)))
          rw [← hzv, ZMod.natCast_zmod_val]; exact (Finset.mem_erase.mp hz).2
  have haB : (a : ZMod N) ∈ B := by rw [hBeq]; simp
  have hbB : (b : ZMod N) ∈ B := by rw [hBeq]; simp
  have hcB : (c : ZMod N) ∈ B := by rw [hBeq]; simp
  have hs3 : sid3 N a b = true := sid3_of_valid hodd hB ha_pl.1 hab hb_pl.2 h0B haB hbB
  have hs4 : sid4 N a b c = true := sid4_of_valid hodd hB ha_pl.1 hab hbc hc_pl.2 h0B haB hbB hcB
  have h1 := allLt_spec hchk (a - 1) (by omega)
  have heqa : a - 1 + 1 = a := by omega
  simp only [heqa] at h1
  have h2 := allLt_spec h1 (b - a - 1) (by omega)
  have heqb : a + 1 + (b - a - 1) = b := by omega
  simp only [heqb, hs3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := allLt_spec h2 (c - b - 1) (by omega)
  have heqc : b + 1 + (c - b - 1) = c := by omega
  simp only [heqc, hs4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
  exact false_of_hasWitness4 hB ha_pl.1 hab hbc hc_pl.2 hBeq h3

private lemma exists_small_gap5 {N : ℕ} [NeZero N] (hN : N ≤ 29) {A : Finset (ZMod N)}
    (hcard : #A = 5) : ∃ t ∈ A, ∃ u ∈ A, 0 < (u - t).val ∧ (u - t).val ≤ 5 := by
  set S := A.image ZMod.val
  have hScard : #S = 5 := by rw [Finset.card_image_of_injective A (ZMod.val_injective N), hcard]
  set L := S.sort (· ≤ ·)
  have hLlen : L.length = 5 := by rw [Finset.length_sort, hScard]
  have hLnd : L.Nodup := S.sort_nodup (· ≤ ·)
  have hLpw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  rcases hL : L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp [hL] at hLlen
  rw [hL] at hLnd hLpw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.nodup_cons] at hLnd hLpw
  have hmemS : ∀ x, x ∈ S ↔ x = x0 ∨ x = x1 ∨ x = x2 ∨ x = x3 ∨ x = x4 := by
    intro x; rw [← Finset.mem_sort (r := (· ≤ ·))]; change x ∈ L ↔ _; rw [hL]; simp
  have getA : ∀ x ∈ S, (x : ZMod N) ∈ A ∧ x < N := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨by simpa [ZMod.natCast_zmod_val] using hz, ZMod.val_lt z⟩
  obtain ⟨h0A, h0N⟩ := getA x0 ((hmemS x0).mpr (by simp))
  obtain ⟨h1A, h1N⟩ := getA x1 ((hmemS x1).mpr (by simp))
  obtain ⟨h2A, h2N⟩ := getA x2 ((hmemS x2).mpr (by simp))
  obtain ⟨h3A, h3N⟩ := getA x3 ((hmemS x3).mpr (by simp))
  obtain ⟨h4A, h4N⟩ := getA x4 ((hmemS x4).mpr (by simp))
  have h01 : x0 < x1 := lt_of_le_of_ne hLpw.1.1 (fun h => hLnd.1 (Or.inl h))
  have h12 : x1 < x2 := lt_of_le_of_ne hLpw.2.1.1 (fun h => hLnd.2.1 (Or.inl h))
  have h23 : x2 < x3 := lt_of_le_of_ne hLpw.2.2.1.1 (fun h => hLnd.2.2.1 (Or.inl h))
  have h34 : x3 < x4 := lt_of_le_of_ne hLpw.2.2.2.1 (fun h => hLnd.2.2.2.1 h)
  have sub_val : ∀ {p q : ℕ}, p < q → q < N → ((q : ZMod N) - (p : ZMod N)).val = q - p := by
    intro p q hpq hqN
    have hcast : ((q - p : ℕ) : ZMod N) = (q : ZMod N) - (p : ZMod N) := Nat.cast_sub (by omega)
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have wrap_val : ((x0 : ZMod N) - (x4 : ZMod N)).val = N + x0 - x4 := by
    have hcast : ((N + x0 - x4 : ℕ) : ZMod N) = (x0 : ZMod N) - (x4 : ZMod N) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hgap : (x1 - x0 ≤ 5) ∨ (x2 - x1 ≤ 5) ∨ (x3 - x2 ≤ 5) ∨ (x4 - x3 ≤ 5) ∨ (N + x0 - x4 ≤ 5) := by omega
  rcases hgap with h | h | h | h | h
  · exact ⟨(x0 : ZMod N), h0A, (x1 : ZMod N), h1A, by rw [sub_val h01 h1N]; omega⟩
  · exact ⟨(x1 : ZMod N), h1A, (x2 : ZMod N), h2A, by rw [sub_val h12 h2N]; omega⟩
  · exact ⟨(x2 : ZMod N), h2A, (x3 : ZMod N), h3A, by rw [sub_val h23 h3N]; omega⟩
  · exact ⟨(x3 : ZMod N), h3A, (x4 : ZMod N), h4A, by rw [sub_val h34 h4N]; omega⟩
  · exact ⟨(x4 : ZMod N), h4A, (x0 : ZMod N), h0A, by rw [wrap_val]; omega⟩

private lemma false_of_check5A {N : ℕ} [NeZero N] (hodd : N % 2 = 1) (hN : N ≤ 29)
    {A : Finset (ZMod N)} (hcard : #A = 5) (hA : IsValidMod A)
    (hchk : ∀ a, 1 ≤ a → a ≤ 5 → check5A N a = true) : False := by
  obtain ⟨t, ht, u, hu, huv_pos, huv_le⟩ := exists_small_gap5 hN hcard
  set B := A.image (fun x => x - t)
  have hB : IsValidMod B := isValidMod_translate t hA
  have hBcard : #B = 5 := by
    rw [Finset.card_image_of_injective A (fun x1 x2 h => by simpa using congrArg (· + t) h), hcard]
  have h0B : (0 : ZMod N) ∈ B := Finset.mem_image.mpr ⟨t, ht, sub_self t⟩
  have huB : u - t ∈ B := Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have huB_ne0 : u - t ≠ 0 := fun h0 => by rw [h0, ZMod.val_zero] at huv_pos; omega
  set S := (B.erase 0).image ZMod.val
  have hScard : #S = 4 := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective N), Finset.card_erase_of_mem h0B, hBcard]
  have huv_memS : (u - t).val ∈ S := Finset.mem_image.mpr ⟨u - t, Finset.mem_erase.mpr ⟨huB_ne0, huB⟩, rfl⟩
  set L := S.sort (· ≤ ·)
  have hLlen : L.length = 4 := by rw [Finset.length_sort, hScard]
  have hLnd : L.Nodup := S.sort_nodup (· ≤ ·)
  have hLpw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  rcases hL : L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp [hL] at hLlen
  rw [hL] at hLnd hLpw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.nodup_cons] at hLnd hLpw
  have hmemS : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x; rw [← Finset.mem_sort (r := (· ≤ ·))]; change x ∈ L ↔ _; rw [hL]; simp
  have hpos_lt : ∀ x ∈ S, 0 < x ∧ x < N := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
    refine ⟨Nat.pos_of_ne_zero fun h0 => hz0 (ZMod.val_injective N (by rw [h0, ZMod.val_zero])), ZMod.val_lt z⟩
  have ha_pl := hpos_lt a ((hmemS a).mpr (Or.inl rfl))
  have hb_pl := hpos_lt b ((hmemS b).mpr (Or.inr (Or.inl rfl)))
  have hc_pl := hpos_lt c ((hmemS c).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have hd_pl := hpos_lt d ((hmemS d).mpr (Or.inr (Or.inr (Or.inr rfl))))
  have hab : a < b := lt_of_le_of_ne hLpw.1.1 (fun h => hLnd.1 (Or.inl h))
  have hbc : b < c := lt_of_le_of_ne hLpw.2.1.1 (fun h => hLnd.2.1 (Or.inl h))
  have hcd : c < d := lt_of_le_of_ne hLpw.2.2.1 (fun h => hLnd.2.2.1 h)
  have ha_le5 : a ≤ 5 := by
    rcases (hmemS (u - t).val).mp huv_memS with h | h | h | h <;> omega
  have hBeq : B = {(0 : ZMod N), (a : ZMod N), (b : ZMod N), (c : ZMod N), (d : ZMod N)} := by
    ext z
    by_cases hz0 : z = 0
    · subst hz0; simp [h0B]
    · simp only [Finset.mem_insert, Finset.mem_singleton, hz0, false_or]
      constructor
      · intro hzB
        have hzv : z.val ∈ S := Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hz0, hzB⟩, rfl⟩
        rcases (hmemS z.val).mp hzv with h | h | h | h
        · left; rw [← h, ZMod.natCast_zmod_val]
        · right; left; rw [← h, ZMod.natCast_zmod_val]
        · right; right; left; rw [← h, ZMod.natCast_zmod_val]
        · right; right; right; rw [← h, ZMod.natCast_zmod_val]
      · rintro (rfl | rfl | rfl | rfl)
        · obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp ((hmemS a).mpr (Or.inl rfl))
          rw [← hzv, ZMod.natCast_zmod_val]; exact (Finset.mem_erase.mp hz).2
        · obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp ((hmemS b).mpr (Or.inr (Or.inl rfl)))
          rw [← hzv, ZMod.natCast_zmod_val]; exact (Finset.mem_erase.mp hz).2
        · obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp ((hmemS c).mpr (Or.inr (Or.inr (Or.inl rfl))))
          rw [← hzv, ZMod.natCast_zmod_val]; exact (Finset.mem_erase.mp hz).2
        · obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp ((hmemS d).mpr (Or.inr (Or.inr (Or.inr rfl))))
          rw [← hzv, ZMod.natCast_zmod_val]; exact (Finset.mem_erase.mp hz).2
  have haB : (a : ZMod N) ∈ B := by rw [hBeq]; simp
  have hbB : (b : ZMod N) ∈ B := by rw [hBeq]; simp
  have hcB : (c : ZMod N) ∈ B := by rw [hBeq]; simp
  have hdB : (d : ZMod N) ∈ B := by rw [hBeq]; simp
  have hs3 := sid3_of_valid hodd hB ha_pl.1 hab hb_pl.2 h0B haB hbB
  have hs4 := sid4_of_valid hodd hB ha_pl.1 hab hbc hc_pl.2 h0B haB hbB hcB
  have hs5 := sid5_of_valid hodd hB ha_pl.1 hab hbc hcd hd_pl.2 h0B haB hbB hcB hdB
  have h1 := hchk a ha_pl.1 ha_le5
  have h2 := allLt_spec h1 (b - a - 1) (by omega)
  have heqb : a + 1 + (b - a - 1) = b := by omega
  simp only [heqb, hs3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := allLt_spec h2 (c - b - 1) (by omega)
  have heqc : b + 1 + (c - b - 1) = c := by omega
  simp only [heqc, hs4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
  have h4 := allLt_spec h3 (d - c - 1) (by omega)
  have heqd : c + 1 + (d - c - 1) = d := by omega
  simp only [heqd, hs5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
  exact false_of_hasWitness5 hB ha_pl.1 hab hbc hcd hd_pl.2 hBeq h4

end Arxiv260708366H1

theorem OMA.solution :
    OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3.H1 := by
  intro N A hodd hle hvalid
  have hsid := Arxiv260708366H1.sidon_card_bound hodd hvalid
  by_contra hlt
  push Not at hlt
  have hcard_cases : A.card = 4 ∨ A.card = 5 := by
    have : A.card ≤ 5 := hle
    interval_cases h : A.card <;> simp_all <;> omega
  rcases hcard_cases with hc4 | hc5
  · rw [hc4] at hsid hlt
    have hN : N = 13 := by omega
    subst hN
    exact Arxiv260708366H1.false_of_check4 hodd hc4 hvalid Arxiv260708366H1.h_check4_13
  · rw [hc5] at hsid hlt
    have hN : N = 21 ∨ N = 23 ∨ N = 25 ∨ N = 27 ∨ N = 29 := by omega
    rcases hN with rfl | rfl | rfl | rfl | rfl
    · exact Arxiv260708366H1.false_of_check5A hodd (by omega) hc5 hvalid (fun a h1 h5 => by
        simpa [show a - 1 + 1 = a by omega] using Arxiv260708366H1.allLt_spec Arxiv260708366H1.h_check5_21 (a - 1) (by omega))
    · exact Arxiv260708366H1.false_of_check5A hodd (by omega) hc5 hvalid (fun a h1 h5 => by
        simpa [show a - 1 + 1 = a by omega] using Arxiv260708366H1.allLt_spec Arxiv260708366H1.h_check5_23 (a - 1) (by omega))
    · exact Arxiv260708366H1.false_of_check5A hodd (by omega) hc5 hvalid (fun a h1 h5 => by
        simpa [show a - 1 + 1 = a by omega] using Arxiv260708366H1.allLt_spec Arxiv260708366H1.h_check5_25 (a - 1) (by omega))
    · exact Arxiv260708366H1.false_of_check5A hodd (by omega) hc5 hvalid (fun a h1 h5 => by
        interval_cases a
        · exact Arxiv260708366H1.h_check5_27_1
        · exact Arxiv260708366H1.h_check5_27_2
        · exact Arxiv260708366H1.h_check5_27_3
        · exact Arxiv260708366H1.h_check5_27_4
        · exact Arxiv260708366H1.h_check5_27_5)
    · exact Arxiv260708366H1.false_of_check5A hodd (by omega) hc5 hvalid (fun a h1 h5 => by
        interval_cases a
        · exact Arxiv260708366H1.h_check5_29_1
        · exact Arxiv260708366H1.h_check5_29_2
        · exact Arxiv260708366H1.h_check5_29_3
        · exact Arxiv260708366H1.h_check5_29_4
        · exact Arxiv260708366H1.h_check5_29_5)
