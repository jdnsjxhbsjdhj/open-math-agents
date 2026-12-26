import OMAReductions.R_oeis_a292581_R1
import Mathlib

/-!
# Three small shifts and a uniform bound for the larger ones

A counterexample gives a prime p congruent to 1 modulo 24. At a shift c
write 4x = p+c. Opposite divisor residues of px modulo c would give two
more unit fractions. For c = 3 and 7 the divisors must all be squares
modulo c. At c = 11 write x = 3m. Either all divisors of m are squares
modulo 11, or they all belong to {1,2,6} with at least one nonsquare.

At every higher shift coprime to p, the stabilizer H of the divisor
residues is a subgroup of the units avoiding -1. Every factor outside H
costs a full coset, counting multiplicities. The proof uses sets of
residues that stay in the divisor set after multiplication by every
divisor of a given suffix. Removing one factor relaxes this condition.
A factor outside H gives an explicit coset of newly allowed residues.

Background on prescribed shifts and obstructions: Dahan as discussed in
hexagonmath.org/pdf/2612.00589v2, and the stabilizer method in Dahan,
arXiv:2611.08717. See also chasebryan/centl, Q11-TYPE-I-COMPANION.md
for the two targets at 11, and the LTS reduction Erdos242.erdos_242.R1.H1.R3
for related results with distinct denominators. The hypotheses below
only ask for a pair of divisors at some higher shift on the two classes
of survivors. Both remain open.

Credit: @winsid96
-/

namespace OMA.R_oeis_a292581_R1_H2_R2

open Finset
/-- The quadratic residue case at 11. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → p % 24 = 1 → p + 11 = 12 * m →
    (∀ d : ℕ, d ∣ p * ((p + 3) / 4) → d % 3 = 1) →
    (∀ d : ℕ, d ∣ p * ((p + 7) / 4) → d % 7 = 1 ∨ d % 7 = 2 ∨ d % 7 = 4) →
    (∀ d : ℕ, d ∣ m → d % 11 = 1 ∨ d % 11 = 3 ∨ d % 11 = 4 ∨
      d % 11 = 5 ∨ d % 11 = 9) →
    (∀ c x : ℕ, 11 < c → p + c = 4 * x → ¬p ∣ c →
      ∃ H : Finset (ZMod c), 1 ∈ H ∧ (-1 : ZMod c) ∉ H ∧
        (∀ h ∈ H, IsUnit h) ∧ (∀ h ∈ H, ∀ k ∈ H, h * k ∈ H) ∧
        ∀ l : List ℕ, l.prod ∣ p * x → (∀ q ∈ l, (q : ZMod c) ∉ H) →
          2 * ((l.length + 1) * H.card) ≤ c.totient) →
    ∃ c x d e : ℕ, 11 < c ∧ p + c = 4 * x ∧ d ∣ p * x ∧ e ∣ p * x ∧ c ∣ d + e

/-- The exceptional case at 11. At most one prime factor with residue 2
and at most one with residue 6, counted with multiplicity. -/
def H2 : Prop :=
  ∀ p m : ℕ, p.Prime → p % 24 = 1 → p + 11 = 12 * m →
    (∀ d : ℕ, d ∣ p * ((p + 3) / 4) → d % 3 = 1) →
    (∀ d : ℕ, d ∣ p * ((p + 7) / 4) → d % 7 = 1 ∨ d % 7 = 2 ∨ d % 7 = 4) →
    ((∃ r : ℕ, r ∣ m ∧ (r % 11 = 2 ∨ r % 11 = 6)) ∧
      ∀ d : ℕ, d ∣ m → d % 11 = 1 ∨ d % 11 = 2 ∨ d % 11 = 6) →
    (∀ c x : ℕ, 11 < c → p + c = 4 * x → ¬p ∣ c →
      ∃ H : Finset (ZMod c), 1 ∈ H ∧ (-1 : ZMod c) ∉ H ∧
        (∀ h ∈ H, IsUnit h) ∧ (∀ h ∈ H, ∀ k ∈ H, h * k ∈ H) ∧
        ∀ l : List ℕ, l.prod ∣ p * x → (∀ q ∈ l, (q : ZMod c) ∉ H) →
          2 * ((l.length + 1) * H.card) ≤ c.totient) →
    ∃ c x d e : ℕ, 11 < c ∧ p + c = 4 * x ∧ d ∣ p * x ∧ e ∣ p * x ∧ c ∣ d + e

/-- A unit taking a finite set into itself permutes it. -/
lemma stable {c : ℕ} {S : Finset (ZMod c)} {h : ZMod c} (hu : IsUnit h)
    (ha : ∀ z ∈ S, h * z ∈ S) (z : ZMod c) : h * z ∈ S ↔ z ∈ S := by
  have he : S.image (h * ·) = S := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      exact ha w hw
    · exact (card_image_of_injOn (fun _ _ _ _ heq => hu.mul_right_inj.mp heq)).ge
  refine ⟨fun hz => ?_, ha z⟩
  obtain ⟨w, hw, hwz⟩ := mem_image.mp (show h * z ∈ S.image (h * ·) by rwa [he])
  exact hu.mul_right_inj.mp hwz ▸ hw

/-- Pass one factor from the still required suffix to the free prefix.
An exceptional factor opens at least an entire new coset. -/
lemma new_coset {c N a b q : ℕ} (heq : a * (q * b) = N) (hc : N.Coprime c)
    (S H : Finset (ZMod c)) (T : ℕ → Finset (ZMod c))
    (hs : ∀ z, z ∈ S ↔ ∃ d : ℕ, d ∣ N ∧ z = d)
    (hh : ∀ h, h ∈ H ↔ ∀ z ∈ S, h * z ∈ S)
    (ht : ∀ m z, z ∈ T m ↔ ∀ d : ℕ, d ∣ m → z * d ∈ S)
    (hq : (q : ZMod c) ∉ H) :
    (T (q * b)).card + H.card ≤ (T b).card := by
  have hu : ∀ z ∈ S, IsUnit z := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := (hs z).mp hz
    exact (ZMod.isUnit_iff_coprime d c).mpr (hc.of_dvd_left hd)
  have ho : (1 : ZMod c) ∈ S := (hs 1).mpr ⟨1, one_dvd _, by simp⟩
  rw [hh] at hq
  push Not at hq
  obtain ⟨z, hz, hbad⟩ := hq
  obtain ⟨d, hd, rfl⟩ := (hs z).mp hz
  rw [← heq] at hd
  obtain ⟨i, j, hi, hj, rfl⟩ := Nat.dvd_mul.mp hd
  let w := (q : ZMod c) * i
  have hw : ∀ k : ℕ, k ∣ b → w * k ∈ S := by
    intro k hk
    refine (hs _).mpr ⟨i * (q * k), heq ▸ Nat.mul_dvd_mul hi (Nat.mul_dvd_mul_left q hk), ?_⟩
    dsimp [w]
    push_cast
    ac_rfl
  have hw1 : w ∈ S := by simpa using hw 1 (one_dvd _)
  have hwj : w * j ∉ S := by
    dsimp [w]
    rwa [mul_assoc, ← Nat.cast_mul]
  let A := H.image (· * w)
  have hcard : A.card = H.card :=
    card_image_of_injOn (fun _ _ _ _ he => (hu w hw1).mul_left_inj.mp he)
  have hdis : Disjoint (T (q * b)) A := by
    rw [disjoint_left]
    intro y hy hA
    obtain ⟨h, hH, rfl⟩ := mem_image.mp hA
    have hst := (hh h).mp hH
    have hh1 : h ∈ S := by simpa using hst 1 ho
    have hmem := (ht _ _).mp hy j hj
    rw [mul_assoc] at hmem
    exact hwj ((stable (hu h hh1) hst _).mp hmem)
  have hsub : T (q * b) ∪ A ⊆ T b := by
    intro y hy
    apply (ht b y).mpr
    intro k hk
    rcases mem_union.mp hy with hm | hm
    · exact (ht _ _).mp hm k (dvd_mul_of_dvd_right hk _)
    · obtain ⟨h, hH, rfl⟩ := mem_image.mp hm
      rw [mul_assoc]
      exact (hh _).mp hH _ (hw k hk)
  simpa only [card_union_of_disjoint hdis, hcard] using card_le_card hsub

/-- A uniform bound includes multiplicity and arbitrary composite blocks.
There is no need to choose a preferred ordering of the prime factors. -/
lemma coset_bound {c N : ℕ} [NeZero c] (hc : N.Coprime c)
    (S H : Finset (ZMod c))
    (hs : ∀ z, z ∈ S ↔ ∃ d : ℕ, d ∣ N ∧ z = d)
    (hh : ∀ h, h ∈ H ↔ ∀ z ∈ S, h * z ∈ S)
    (l : List ℕ) (hl : l.prod ∣ N) (he : ∀ q ∈ l, (q : ZMod c) ∉ H) :
    (l.length + 1) * H.card ≤ S.card := by
  classical
  let T := fun (m : ℕ) => univ.filter fun z : ZMod c => ∀ d : ℕ, d ∣ m → z * d ∈ S
  have ht : ∀ m z, z ∈ T m ↔ ∀ d : ℕ, d ∣ m → z * d ∈ S := by simp [T]
  have hb : H ⊆ T l.prod := by
    intro h hh'
    refine (ht _ _).mpr (fun d hd => (hh h).mp hh' _ ?_)
    exact (hs _).mpr ⟨d, hd.trans hl, rfl⟩
  rw [add_mul, one_mul]
  apply le_trans (Nat.add_le_add_left (card_le_card hb) _)
  clear hb
  induction l with
  | nil =>
    simp only [List.length_nil, List.prod_nil, zero_mul, zero_add]
    apply card_le_card
    intro z hz
    simpa using (ht _ _).mp hz 1 (one_dvd _)
  | cons q l ih =>
    rw [List.prod_cons] at hl
    obtain ⟨a, ha⟩ := hl
    have hq := he q (by simp)
    have hstep := new_coset (by rw [mul_comm a]; exact ha.symm : a * (q * l.prod) = N)
      hc S H T hs hh ht hq
    have il := ih (by rw [ha]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (fun r hr => he r (List.mem_cons_of_mem _ hr))
    rw [List.length_cons, List.prod_cons, add_mul, one_mul, add_assoc, add_comm H.card]
    exact (Nat.add_le_add_left hstep _).trans il

lemma unit_count {c : ℕ} [NeZero c] (A : Finset (ZMod c)) (hu : ∀ z ∈ A, IsUnit z) :
    A.card ≤ c.totient := by
  have hsub : A ⊆ (univ : Finset (ZMod c)ˣ).image (fun u : (ZMod c)ˣ => (u : ZMod c)) := by
    intro z hz
    obtain ⟨u, rfl⟩ := hu z hz
    exact mem_image.mpr ⟨u, mem_univ _, rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by
    rw [card_univ, ZMod.card_units_eq_totient]))

/-- In the absence of opposite divisor residues, all but a bounded number
of factors lie in a common subgroup excluding -1. -/
theorem concentration {c N : ℕ} [NeZero c] (hc : N.Coprime c)
    (hno : ∀ d : ℕ, d ∣ N → ∀ e : ℕ, e ∣ N → ¬c ∣ d + e) :
    ∃ H : Finset (ZMod c), 1 ∈ H ∧ (-1 : ZMod c) ∉ H ∧
      (∀ h ∈ H, IsUnit h) ∧ (∀ h ∈ H, ∀ k ∈ H, h * k ∈ H) ∧
      ∀ l : List ℕ, l.prod ∣ N → (∀ q ∈ l, (q : ZMod c) ∉ H) →
        2 * ((l.length + 1) * H.card) ≤ c.totient := by
  classical
  let S := univ.filter fun z : ZMod c => ∃ d : ℕ, d ∣ N ∧ z = d
  let H := univ.filter fun h : ZMod c => ∀ z ∈ S, h * z ∈ S
  have hs : ∀ z, z ∈ S ↔ ∃ d : ℕ, d ∣ N ∧ z = d := by simp [S]
  have hh : ∀ h, h ∈ H ↔ ∀ z ∈ S, h * z ∈ S := by simp [H]
  have ho : (1 : ZMod c) ∈ S := (hs 1).mpr ⟨1, one_dvd _, by simp⟩
  have hu : ∀ z ∈ S, IsUnit z := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := (hs z).mp hz
    exact (ZMod.isUnit_iff_coprime d c).mpr (hc.of_dvd_left hd)
  have hn : ∀ z ∈ S, -z ∉ S := by
    intro z hz hz'
    obtain ⟨d, hd, rfl⟩ := (hs z).mp hz
    obtain ⟨e, he, heq⟩ := (hs _).mp hz'
    apply hno d hd e he
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← heq, add_neg_cancel]
  have sub : H ⊆ S := by
    intro h hem
    simpa using (hh h).mp hem 1 ho
  refine ⟨H, (hh _).mpr (by simp), fun hm => hn 1 ho (sub hm),
    fun h hm => hu _ (sub hm), ?_, ?_⟩
  · intro h hm k km
    apply (hh _).mpr
    intro z hz
    rw [mul_assoc]
    exact (hh _).mp hm _ ((hh _).mp km z hz)
  intro l hl he
  have hd : Disjoint S (S.image Neg.neg) := by
    rw [disjoint_left]
    intro z hz hnz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hnz
    exact hn w hw hz
  have hcard : (S.image Neg.neg).card = S.card :=
    card_image_of_injOn (fun _ _ _ _ heq => neg_injective heq)
  have hct := unit_count (S ∪ S.image Neg.neg) (by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact hu z h
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      exact (hu w hw).neg)
  rw [card_union_of_disjoint hd, hcard, ← two_mul] at hct
  exact (Nat.mul_le_mul_left _ (coset_bound hc S H hs hh l hl he)).trans hct

/-- Complete a prescribed denominator using two divisors of its product
with the input. The divisors may overlap. -/
lemma complete {p c x d e : ℕ} (hp : 0 < p) (hc : 0 < c) (hx : p + c = 4 * x)
    (hd : d ∣ p * x) (he : e ∣ p * x) (hs : c ∣ d + e) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  have xp : 0 < x := by omega
  have dp := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hp xp)
  have ep := Nat.pos_of_dvd_of_pos he (Nat.mul_pos hp xp)
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := he
  obtain ⟨k, hk⟩ := hs
  have ap : 0 < a := Nat.pos_of_ne_zero (fun h => by
    rw [h, mul_zero] at ha
    exact (Nat.mul_pos hp xp).ne' ha)
  have bp : 0 < b := Nat.pos_of_ne_zero (fun h => by
    rw [h, mul_zero] at hb
    exact (Nat.mul_pos hp xp).ne' hb)
  have kp : 0 < k := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hk; omega)
  refine ⟨k * a, k * b, Nat.mul_pos kp ap, Nat.mul_pos kp bp, ?_⟩
  have ax : (p : ℚ) * x = d * (a : ℚ) := by exact_mod_cast ha
  have bx : (p : ℚ) * x = e * (b : ℚ) := by exact_mod_cast hb
  have sk : (d : ℚ) + e = c * (k : ℚ) := by exact_mod_cast hk
  have fx : (p : ℚ) + c = 4 * x := by exact_mod_cast hx
  have h1 : (1 : ℚ) / (k * (a : ℚ)) = d / ((p : ℚ) * x * k) := by
    rw [ax]
    field_simp
  have h2 : (1 : ℚ) / (k * (b : ℚ)) = e / ((p : ℚ) * x * k) := by
    rw [bx]
    field_simp
  rw [Nat.cast_mul, Nat.cast_mul, h1, h2, add_assoc, ← add_div, sk]
  field_simp
  linarith

lemma no_pair {p : ℕ} (hp : 0 < p) (hn : ¬(∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z))
    {c x : ℕ} (hc : 0 < c) (hx : p + c = 4 * x) :
    ∀ d : ℕ, d ∣ p * x → ∀ e : ℕ, e ∣ p * x → ¬c ∣ d + e := by
  intro d hd e he hs
  obtain ⟨y, z, hy, hz, eq⟩ := complete hp hc hx hd he hs
  exact hn ⟨x, y, z, by omega, hy, hz, eq⟩

/-- Scale a solution from any divisor. Adapted from the argument for
Erdős 242, reduction R1, scale_expansion (LTS Wiki 929497). -/
lemma scale_pair {p n : ℕ} (hn : 0 < n) (hd : p ∣ n)
    (h : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hk; omega)
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  refine ⟨x*k, y*k, z*k, Nat.mul_pos hx hk0, Nat.mul_pos hy hk0, Nat.mul_pos hz hk0, ?_⟩
  simpa only [hk, Nat.cast_mul, div_div, add_div] using congrArg (fun r : ℚ => r / k) he

/-- The shifts 3 and 7 restrict every divisor of the respective products. -/
lemma first_shifts {p : ℕ} (hp : p.Prime) (hn : ¬(∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z)) :
    p % 24 = 1 ∧
    (∀ d : ℕ, d ∣ p * ((p + 3) / 4) → d % 3 = 1) ∧
    (∀ d : ℕ, d ∣ p * ((p + 7) / 4) → d % 7 = 1 ∨ d % 7 = 2 ∨ d % 7 = 4) := by
  have hp2 := hp.two_le
  have ho : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with he | he
    · subst p
      exact (hn ⟨1,2,2, by decide, by decide, by decide, by norm_num⟩).elim
    exact he
  have h4 : p % 4 = 1 := by
    by_contra h
    exact no_pair hp.pos hn (by decide : 0 < 1)
      (show p + 1 = 4 * ((p + 1) / 4) by omega) 1 (one_dvd _) 1 (one_dvd _) (one_dvd _)
  have h3 := no_pair hp.pos hn (by decide : 0 < 3)
    (show p + 3 = 4 * ((p + 3) / 4) by omega)
  have h3' : ∀ d : ℕ, d ∣ p * ((p + 3) / 4) → d % 3 = 1 := by
    intro d hd
    have ha := h3 1 (one_dvd _) d hd
    have hb := h3 d hd d hd
    omega
  have h24 : p % 24 = 1 := by
    have h31 := h3' p (dvd_mul_right _ _)
    have h8 : ¬2 ∣ (p + 3) / 4 := fun h => by
      have := h3' 2 (dvd_mul_of_dvd_right h _)
      omega
    omega
  refine ⟨h24, h3', ?_⟩
  have h7 := no_pair hp.pos hn (by decide : 0 < 7)
    (show p + 7 = 4 * ((p + 7) / 4) by omega)
  have ht : 2 ∣ p * ((p + 7) / 4) := dvd_mul_of_dvd_right (by omega) _
  intro d hd
  have ha := h7 1 (one_dvd _) d hd
  have hb := h7 2 ht d hd
  have h0 := h7 d hd d hd
  have hu6 : d % 7 ≠ 6 := fun he =>
    ha (Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod, he]))
  have hu5 : d % 7 ≠ 5 := fun he =>
    hb (Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod, he]))
  have hu0 : d % 7 ≠ 0 := fun he =>
    h0 (Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod, he]))
  by_contra h
  have hr : d % 7 = 3 := by omega
  by_cases he : 2 ∣ d
  · obtain ⟨k, hk⟩ := he
    have := h7 2 ht k (dvd_trans (by rw [hk]; exact dvd_mul_left _ _) hd)
    rw [hk, Nat.mul_mod] at hr
    have hk7 : k % 7 = 5 := by omega
    exact this (Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod, hk7]))
  · have hu := Nat.prime_two.coprime_iff_not_dvd.mpr he
    have := h7 1 (one_dvd _) (2 * d) (hu.mul_dvd_of_dvd_of_dvd ht hd)
    exact this (Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod, Nat.mul_mod, hr]))

lemma eleven_pair {M a b : ℕ}
    (hn : ∀ d : ℕ, d ∣ 3 * M → ∀ e : ℕ, e ∣ 3 * M → ¬11 ∣ d + e)
    (ha : a ∣ M) (hb : b ∣ M) :
    (a % 11 + b % 11) % 11 ≠ 0 ∧
    (3 * (a % 11) + b % 11) % 11 ≠ 0 ∧
    (a % 11 + 3 * (b % 11)) % 11 ≠ 0 := by
  have h1 := hn a (dvd_mul_of_dvd_right ha _) b (dvd_mul_of_dvd_right hb _)
  have h2 := hn (3 * a) (Nat.mul_dvd_mul_left _ ha) b (dvd_mul_of_dvd_right hb _)
  have h3 := hn a (dvd_mul_of_dvd_right ha _) (3 * b) (Nat.mul_dvd_mul_left _ hb)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at h1
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.mod_add_mod] at h2
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.add_mod_mod] at h3
  exact ⟨h1, h2, h3⟩

/-- The two remaining exceptional residues cut the possible support down
to four classes. In each case the fourth class is then impossible for a
divisor of m, by testing its complement and its multiple by p. -/
lemma exceptional {p m r : ℕ} (hm : p + 11 = 12 * m)
    (hn : ∀ d : ℕ, d ∣ 3 * (p * m) → ∀ e : ℕ, e ∣ 3 * (p * m) → ¬11 ∣ d + e)
    (hr : r ∣ m) (he : r % 11 = 2 ∨ r % 11 = 6) :
    ∀ d : ℕ, d ∣ m → d % 11 = 1 ∨ d % 11 = 2 ∨ d % 11 = 6 := by
  let A := fun i t : ℕ => t = 1 ∨ t = 2 ∨ t = 6 ∨ (i = 2 ∧ t = 4) ∨ (i = 6 ∧ t = 3)
  have table : ∀ i t : Fin 11, (i.val = 2 ∨ i.val = 6) →
      (t.val + t.val) % 11 ≠ 0 →
      ((1 + t.val) % 11 ≠ 0 ∧ (3 * 1 + t.val) % 11 ≠ 0 ∧
        (1 + 3 * t.val) % 11 ≠ 0) →
      ((i.val + t.val) % 11 ≠ 0 ∧ (3 * i.val + t.val) % 11 ≠ 0 ∧
        (i.val + 3 * t.val) % 11 ≠ 0) → A i.val t.val := by
    unfold A
    decide
  have allA : ∀ d : ℕ, d ∣ p * m → A (r % 11) (d % 11) := by
    intro d hd
    exact table ⟨r % 11, by omega⟩ ⟨d % 11, by omega⟩ he (eleven_pair hn hd hd).1
      (eleven_pair hn (one_dvd _) hd) (eleven_pair hn (dvd_mul_of_dvd_right hr _) hd)
  have key : ∀ i t s : Fin 11, (i.val = 2 ∨ i.val = 6) →
      A i.val t.val → A i.val s.val → A i.val ((t.val * s.val) % 11) →
      A i.val (((t.val * s.val) % 11 * t.val) % 11) →
      t.val = 1 ∨ t.val = 2 ∨ t.val = 6 := by
    unfold A
    decide
  intro d hd
  have hd' := allA d (dvd_mul_of_dvd_right hd _)
  have hp' := allA p (dvd_mul_right _ _)
  have hpd := allA (p * d) (Nat.mul_dvd_mul_left _ hd)
  obtain ⟨s, hs⟩ := hd
  have hs' := allA s (dvd_mul_of_dvd_right (by rw [hs]; exact dvd_mul_left _ _) _)
  have heq : p % 11 = (d % 11 * (s % 11)) % 11 := by
    rw [← Nat.mul_mod, ← hs]
    omega
  rw [Nat.mul_mod, heq] at hpd
  rw [heq] at hp'
  exact key ⟨r % 11, by omega⟩ ⟨d % 11, by omega⟩ ⟨s % 11, by omega⟩ he hd' hs' hp' hpd

lemma eleven_split {p m : ℕ} (hm : p + 11 = 12 * m)
    (hn : ∀ d : ℕ, d ∣ 3 * (p * m) → ∀ e : ℕ, e ∣ 3 * (p * m) → ¬11 ∣ d + e) :
    (∀ d : ℕ, d ∣ m → d % 11 = 1 ∨ d % 11 = 3 ∨ d % 11 = 4 ∨
      d % 11 = 5 ∨ d % 11 = 9) ∨
    ((∃ r : ℕ, r ∣ m ∧ (r % 11 = 2 ∨ r % 11 = 6)) ∧
      ∀ d : ℕ, d ∣ m → d % 11 = 1 ∨ d % 11 = 2 ∨ d % 11 = 6) := by
  by_cases he : ∃ r : ℕ, r ∣ m ∧ (r % 11 = 2 ∨ r % 11 = 6)
  · refine Or.inr ⟨he, ?_⟩
    obtain ⟨r, hr, her⟩ := he
    exact exceptional hm hn hr her
  left
  intro d hd
  have hh : ∀ t : Fin 11, (t.val + t.val) % 11 ≠ 0 →
      ((1 + t.val) % 11 ≠ 0 ∧ (3 * 1 + t.val) % 11 ≠ 0 ∧
        (1 + 3 * t.val) % 11 ≠ 0) → ¬(t.val = 2 ∨ t.val = 6) →
      t.val = 1 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 5 ∨ t.val = 9 := by decide
  have hd' : d ∣ p * m := dvd_mul_of_dvd_right hd _
  exact hh ⟨d % 11, by omega⟩ (eleven_pair hn hd' hd').1
    (eleven_pair hn (one_dvd _) hd') (fun h => he ⟨d, hd, h⟩)

theorem main : H1 → H2 → OMA.R_oeis_a292581_R1.H2 := by
  intro h1 h2 n _ hn
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  apply scale_pair (by omega) (Nat.minFac_dvd n)
  change ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z
  by_contra he
  obtain ⟨h24, ha, hb⟩ := first_shifts hp he
  let m := (p + 11) / 12
  have hm : p + 11 = 12 * m := by dsimp [m]; omega
  have h11 := no_pair hp.pos he (by decide : 0 < 11)
    (show p + 11 = 4 * (3 * m) by omega)
  rw [show p * (3 * m) = 3 * (p * m) by ac_rfl] at h11
  have goal : ∃ c x d e : ℕ, 11 < c ∧ p + c = 4 * x ∧
      d ∣ p * x ∧ e ∣ p * x ∧ c ∣ d + e := by
    suffices h : ∀ c x : ℕ, 11 < c → p + c = 4 * x → ¬p ∣ c →
        ∃ H : Finset (ZMod c), 1 ∈ H ∧ (-1 : ZMod c) ∉ H ∧
          (∀ y ∈ H, IsUnit y) ∧ (∀ y ∈ H, ∀ k ∈ H, y * k ∈ H) ∧
          ∀ l : List ℕ, l.prod ∣ p * x → (∀ q ∈ l, (q : ZMod c) ∉ H) →
            2 * ((l.length + 1) * H.card) ≤ c.totient by
      rcases eleven_split hm h11 with hqr | hex
      · exact h1 p m hp h24 hm ha hb hqr h
      · exact h2 p m hp h24 hm ha hb hex h
    intro c x hc hx hpc
    have : NeZero c := ⟨by omega⟩
    have hc1 : p.Coprime c := hp.coprime_iff_not_dvd.mpr hpc
    have hc2 : x.Coprime c :=
      (Nat.coprime_add_self_left.mpr hc1).of_dvd_left (by rw [hx]; exact dvd_mul_left _ _)
    exact concentration (hc1.mul_left hc2) (no_pair hp.pos he (by omega) hx)
  obtain ⟨c, x, d, e, hc, hx, hd, he', hs⟩ := goal
  exact no_pair hp.pos he (by omega : 0 < c) hx d hd e he' hs

end OMA.R_oeis_a292581_R1_H2_R2
