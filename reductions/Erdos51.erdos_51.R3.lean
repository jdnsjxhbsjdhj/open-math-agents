import FormalConjectures.ErdosProblems.«51»

-- Reduction Erdos51.erdos_51.R3 of Erdős Problem 51
-- Credit: @Ethant35

/-!
# Recurrence and congruence restrictions on shifted primes for Erdős 51

Suppose every positive totient value has a preimage below k times that
value. Fix a finite prime base S containing 2. Test values of the form

  (∏ p ∈ S, (p - 1)) * ∏ p ∈ S, p ^ w(x,p).

Only the exponent at 2 needs a uniform upper bound. For each cutoff, the
set of primes above it must eventually have Euler ratio at least k.
The set above that cutoff can change with x.

The lemma packet gives a finite choice of retained support R, divisor d
and number t of external primes. It keeps the entire product of the t shifts,
the support of the leftover factor z and the exact cost inequality. Applying
H1 makes one choice work recursively on a set of nonempty finite sums.
For each old index x, a core of r < t primes persists along its row.
The others can simultaneously avoid any finite set. Iterating the extension
with F equal to all preceding sums gives arbitrarily long finite-sums patterns.

There is a further arithmetic restriction. Give a finite list of functions
f tending to infinity whose values return modulo each m along suitable
progressions through each index. For example, one can use the integer parts
of positive rational multiples of the index. On every new row, every new
prime q avoids all relations

  b * (q - 1) = a * ∏ p ∈ E, p ^ f_p(x)

with E a subset of S, the f_p chosen independently from the list, and
a,b within any prescribed bound with b positive. The first translation
makes it possible to absorb b. The second respects all the Euler periods
needed to produce proper divisors. This works with a whole finite family
of rows at once, even if the original w has no modular regularity at all.

H1 is a finite-colour lemma for bounded labels. One proof uses an idempotent
ultrafilter U on the given finite sums. Take C(x) to consist of the labels
present at x+y for U-almost all y. The equation U+U=U gives persistence of
these cores, and fixing their cardinality upgrades inclusion to equality.
H2 asks for a base and exponent choices excluding such recurrent products
for each k. That arithmetic obstruction remains open. The argument proves
sufficiency only.
-/

namespace OMA.R_Erdos51_erdos_51_R3

open Filter Finset
open scoped Nat Classical

/-- A finite-colour recurrence lemma for bounded finite labels. The core at a
positive index persists along its row. All other labels in that row can be made
simultaneously fresh. Here FS denotes the nonempty finite sums. -/
def H1 : Prop :=
  ∀ (I : Type) (B : Finset I) (b : ℕ) (a : Stream' ℕ), 0 ∉ Hindman.FS a →
  ∀ P : I → ℕ → Finset ℕ → Prop,
    (∀ x ∈ Hindman.FS a, ∃ i ∈ B, ∃ L, P i x L ∧ L.card ≤ b) →
    ∃ i ∈ B, ∃ (A : Set ℕ) (L C : ℕ → Finset ℕ) (r : ℕ),
      A ⊆ Hindman.FS a ∧
      (∀ x ∈ A, P i x (L x) ∧ C 0 ⊆ C x ∧ C x ⊆ L x ∧ (C x).card = r) ∧
      ∀ (F D : Finset ℕ), (↑F : Set ℕ) ⊆ A → ∀ N : ℕ,
        ∃ v > N, N.factorial ∣ v ∧ v ∈ A ∧ L v ∩ D ⊆ C 0 ∧
          ∀ u ∈ F, u + v ∈ A ∧ C (u + v) = C u ∧ L (u + v) ∩ D ⊆ C u

/-- A shifted-prime product obstruction. A single choice of a base, an exponent
trajectory and a finite-sums set must rule out the indicated recurrent arrays.
This is the open arithmetic input. It contains no reference to the totient. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ (S : Finset ℕ) (a : Stream' ℕ) (w : ℕ → ℕ → ℕ) (H : ℕ),
    2 ∈ S ∧ (∀ p ∈ S, Nat.Prime p) ∧ 0 ∉ Hindman.FS a ∧ (∀ x, w x 2 ≤ H) ∧
    (∀ N : ℕ, ∀ᶠ x in atTop,
      let U := S.filter (fun p => N < w x p)
      k * (∏ p ∈ U, (p - 1)) ≤ ∏ p ∈ U, p) ∧
    ¬ ∃ (R : Finset ℕ) (d t : ℕ) (A : Set ℕ) (L C : ℕ → Finset ℕ) (r : ℕ),
      R ⊆ S ∧ (∏ p ∈ R, p) < k * ∏ p ∈ R, (p - 1) ∧
      d ∣ (∏ p ∈ S \ R, (p - 1)) ∧ 2 ^ t ∣ d * 2 ^ H ∧ r < t ∧ A ⊆ Hindman.FS a ∧
      (∀ x ∈ A, C 0 ⊆ C x ∧ C x ⊆ L x ∧ (C x).card = r ∧
        (L x).card = t ∧ (∀ q ∈ L x, Nat.Prime q ∧ q ∉ S) ∧
        ∃ u z : ℕ, u ∣ (∏ p ∈ R, p ^ w x p) ∧
        (∏ q ∈ L x, (q - 1)) = d * u * ∏ p ∈ S \ R, p ^ w x p ∧
        z * (d * u) = (∏ p ∈ S \ R, (p - 1)) * ∏ p ∈ R, p ^ w x p ∧
        z.primeFactors ⊆ R ∪ L x ∧
        (∏ p ∈ R, p) * ∏ q ∈ L x, q <
          k * (∏ p ∈ R, (p - 1)) * ∏ q ∈ L x, (q - 1)) ∧
      ∀ (F D : Finset ℕ), (↑F : Set ℕ) ⊆ A → ∀ N : ℕ,
        ∀ B : Finset (ℕ → ℕ), (∀ f ∈ B, Tendsto f atTop atTop ∧
          ∀ m x : ℕ, 0 < m → ∃ d > 0, ∀ z, d ∣ z → m ∣ f (x + z) - f x) →
        ∃ v > N, N.factorial ∣ v ∧ v ∈ A ∧ L v ∩ D ⊆ C 0 ∧
          (∀ u ∈ F, u + v ∈ A ∧ C (u + v) = C u ∧ L (u + v) ∩ D ⊆ C u) ∧
          ∀ x ∈ insert 0 F, ∀ q ∈ L (x + v) \ C x, ∀ E ⊆ S,
            ∀ e : ℕ → ℕ → ℕ, (∀ p ∈ E, e p ∈ B) →
            ∀ a ≤ N, ∀ b ∈ Icc 1 N, b * (q - 1) ≠ a * ∏ p ∈ E, p ^ e p (x + v)

lemma dropPos {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p) :
    0 < ∏ p ∈ A, (p - 1) :=
  prod_pos fun p hp => Nat.sub_pos_of_lt (hA p hp).one_lt

lemma wordPos {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (w : ℕ → ℕ) :
    0 < ∏ p ∈ S, p ^ w p :=
  prod_pos fun p hp => pow_pos (hS p hp).pos _

lemma attachedWord (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (w : ℕ → ℕ) :
    φ ((∏ p ∈ S, p ^ w p) * ∏ p ∈ S, p) =
      (∏ p ∈ S, p ^ w p) * ∏ p ∈ S, (p - 1) := by
  have aux (U : Finset ℕ) (hu : U ⊆ S) (n : ℕ) (hn : ∀ p ∈ S, p ∣ n) :
      φ ((∏ p ∈ U, p ^ w p) * n) = (∏ p ∈ U, p ^ w p) * φ n := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert p U hp ih =>
      have hps := hu (mem_insert_self p U)
      have hd : p ∣ (∏ q ∈ U, q ^ w q) * n := dvd_mul_of_dvd_right (hn p hps) _
      rw [prod_insert hp, mul_assoc, mul_assoc,
        ← ih (fun q hq => hu (mem_insert_of_mem hq))]
      generalize w p = k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', mul_assoc, Nat.totient_mul_of_prime_of_dvd (hS p hps)
          (dvd_mul_of_dvd_right hd _), ihk, mul_assoc]
  rw [aux S (Subset.refl _) _ (fun p hp => Finset.dvd_prod_of_mem (fun x => x) hp),
    Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod hS,
    Nat.div_self (Finset.prod_pos fun p hp => (hS p hp).pos), one_mul]

lemma twoCost {S T : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (ht : ∀ q ∈ T, Nat.Prime q ∧ q ≠ 2) (w : ℕ → ℕ) {H : ℕ} (hw : w 2 ≤ H)
    {d : ℕ} (hd : (∏ q ∈ T, (q - 1)) ∣ d * ∏ p ∈ S, p ^ w p) :
    2 ^ T.card ∣ d * 2 ^ H := by
  have h2 : 2 ^ T.card ∣ ∏ q ∈ T, (q - 1) := by
    rw [← Finset.prod_const]
    refine prod_dvd_prod_of_dvd (fun _ => 2) (fun q => q - 1) fun q hq => ?_
    have hp := (ht q hq).1.eq_two_or_odd.resolve_left (ht q hq).2
    omega
  have hodd : Nat.Coprime 2 (∏ p ∈ S.erase 2, p ^ w p) := by
    refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
    obtain ⟨hne, hmem⟩ := mem_erase.mp hp
    exact ((Nat.coprime_primes Nat.prime_two (hS p hmem)).mpr (Ne.symm hne)).pow_right _
  apply (hodd.pow_left _).dvd_of_dvd_mul_right
  apply (h2.trans hd).trans
  rw [mul_assoc d]
  apply Nat.mul_dvd_mul_left
  by_cases h : 2 ∈ S
  · rw [← mul_prod_erase S (fun p => p ^ w p) h]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hw) (dvd_refl _)
  · rw [erase_eq_of_notMem h]
    exact dvd_mul_left _ _

lemma growthOfRetained {R T : Finset ℕ} {k : ℕ}
    (h : (∏ p ∈ R, p) * ∏ q ∈ T, q <
      k * (∏ p ∈ R, (p - 1)) * ∏ q ∈ T, (q - 1)) :
    (∏ p ∈ R, p) < k * ∏ p ∈ R, (p - 1) := by
  have hle : (∏ q ∈ T, (q - 1)) ≤ ∏ q ∈ T, q :=
    prod_le_prod' (s := T) (f := fun q => q - 1) (g := fun q => q) fun q _ => Nat.sub_le q 1
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) h)
    (Nat.zero_le _)

/-- Eliminate a cheap preimage. The divisor d can be fixed independently of the
word later. The whole outside product, not an isolated prime, is constrained. -/
lemma packet {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (h2 : 2 ∈ S)
    {k m : ℕ} {w : ℕ → ℕ} {H : ℕ} (hw : w 2 ≤ H)
    (heq : φ m = (∏ p ∈ S, p ^ w p) * ∏ p ∈ S, (p - 1))
    (hcheap : m < k * φ m) :
    ∃ (R : Finset ℕ) (d t : ℕ),
      R ⊆ S ∧ (∏ p ∈ R, p) < k * ∏ p ∈ R, (p - 1) ∧
      d ∣ (∏ p ∈ S \ R, (p - 1)) ∧ 2 ^ t ∣ d * 2 ^ H ∧
      ∃ (T : Finset ℕ) (u z : ℕ),
      T.card = t ∧ (∀ q ∈ T, Nat.Prime q ∧ q ∉ S) ∧
      u ∣ (∏ p ∈ R, p ^ w p) ∧
      (∏ q ∈ T, (q - 1)) = d * u * ∏ p ∈ S \ R, p ^ w p ∧
      z * (d * u) = (∏ p ∈ S \ R, (p - 1)) * ∏ p ∈ R, p ^ w p ∧
      z.primeFactors ⊆ R ∪ T ∧
      (∏ p ∈ R, p) * ∏ q ∈ T, q <
        k * (∏ p ∈ R, (p - 1)) * ∏ q ∈ T, (q - 1) := by
  let R := m.primeFactors ∩ S
  let J := S \ R
  let T := m.primeFactors \ S
  let z := m / ∏ p ∈ m.primeFactors, p
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hcheap
  have hR : R ⊆ S := inter_subset_right
  have hJ : J ⊆ S := sdiff_subset
  have hT : ∀ q ∈ T, Nat.Prime q ∧ q ∉ S := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1, (mem_sdiff.mp hq).2⟩
  have hzp : z.primeFactors ⊆ m.primeFactors :=
    Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd m)) hm
  have hzr : z.primeFactors ⊆ R ∪ T := by
    intro p hp
    by_cases h : p ∈ S
    · exact mem_union_left _ (mem_inter.mpr ⟨hzp hp, h⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hzp hp, h⟩)
  have hprod (f : ℕ → ℕ) :
      (∏ p ∈ R, f p) * ∏ q ∈ T, f q = ∏ p ∈ m.primeFactors, f p :=
    prod_inter_mul_prod_sdiff _ _ _
  have hbase (f : ℕ → ℕ) :
      (∏ p ∈ J, f p) * ∏ p ∈ R, f p = ∏ p ∈ S, f p :=
    prod_sdiff hR
  have hms : z * ((∏ p ∈ R, p) * ∏ q ∈ T, q) = m := by
    rw [hprod (fun p => p)]
    exact Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)
  have hphi : z * ((∏ p ∈ R, (p - 1)) * ∏ q ∈ T, (q - 1)) = φ m := by
    rw [hprod (fun p => p - 1)]
    exact (Nat.totient_eq_div_primeFactors_mul m).symm
  have hcost : (∏ p ∈ R, p) * ∏ q ∈ T, q <
      k * (∏ p ∈ R, (p - 1)) * ∏ q ∈ T, (q - 1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le z)
    rw [hms, mul_assoc k, mul_left_comm z k, hphi]
    exact hcheap
  have hz : 0 < z := Nat.pos_of_ne_zero fun h => hm (by rw [← hms, h, zero_mul])
  have hcop : Nat.Coprime (∏ p ∈ J, p ^ w p) z := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.Coprime.pow_left _ ?_
    have hpS := hJ hp
    apply (hs p hpS).coprime_iff_not_dvd.mpr
    intro hd
    exact (mem_sdiff.mp hp).2 (mem_inter.mpr
      ⟨hzp (Nat.mem_primeFactors.mpr ⟨hs p hpS, hd, hz.ne'⟩), hpS⟩)
  have hid : z * (∏ q ∈ T, (q - 1)) =
      (∏ p ∈ J, p ^ w p) * ((∏ p ∈ J, (p - 1)) * ∏ p ∈ R, p ^ w p) := by
    apply Nat.eq_of_mul_eq_mul_right (dropPos (fun p hp => hs p (hR hp)))
    calc
      _ = φ m := by rw [mul_assoc, mul_comm (∏ q ∈ T, (q - 1)), hphi]
      _ = _ := by
        rw [heq, ← hbase (fun p => p ^ w p), ← hbase (fun p => p - 1)]
        ac_rfl
  have hjpos := wordPos (fun p hp => hs p (hJ hp)) w
  have hdvd : (∏ p ∈ J, p ^ w p) ∣ ∏ q ∈ T, (q - 1) :=
    hcop.dvd_of_dvd_mul_left (by rw [hid]; exact dvd_mul_right _ _)
  obtain ⟨c, hc⟩ := hdvd
  have hcan : z * c = (∏ p ∈ J, (p - 1)) * ∏ p ∈ R, p ^ w p := by
    apply Nat.eq_of_mul_eq_mul_left hjpos
    rw [← hid, hc, mul_left_comm]
  obtain ⟨d, u, hd, hu, hdu⟩ := Nat.dvd_mul.mp
    (show c ∣ (∏ p ∈ J, (p - 1)) * ∏ p ∈ R, p ^ w p from
      by rw [← hcan]; exact dvd_mul_left _ _)
  subst c
  have ht : 2 ^ T.card ∣ d * 2 ^ H := by
    apply twoCost hs (fun q hq => ⟨(hT q hq).1, fun h => (hT q hq).2 (h ▸ h2)⟩) w hw
    rw [hc, ← hbase (fun p => p ^ w p), mul_left_comm d]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ hu)
  exact ⟨R, d, T.card, hR, growthOfRetained hcost, hd, ht, T, u, z, rfl,
    hT, hu, hc.trans (mul_comm _ _), hcan, hzr, hcost⟩

/-- A cheap support cannot retain every coordinate in a high-cost block. -/
lemma missingHigh {S R : Finset ℕ} {k N : ℕ} {w : ℕ → ℕ}
    (hs : let U := S.filter (fun p => N < w p)
          k * (∏ p ∈ U, (p - 1)) ≤ ∏ p ∈ U, p)
    (hc : (∏ p ∈ R, p) < k * ∏ p ∈ R, (p - 1)) :
    ∃ p ∈ S \ R, N < w p := by
  let U := S.filter (fun p => N < w p)
  by_contra! bad
  have sub : U ⊆ R := by
    intro p hp
    obtain ⟨hpS, hgt⟩ := mem_filter.mp hp
    by_contra hn
    exact hgt.not_ge (bad p (mem_sdiff.mpr ⟨hpS, hn⟩))
  apply (not_lt_of_ge hs)
  apply growthOfRetained (T := R \ U)
  rw [mul_assoc k, mul_comm (∏ p ∈ U, p), mul_comm (∏ p ∈ U, (p - 1)),
    prod_sdiff sub, prod_sdiff sub]
  exact hc

/-- A missing power supplies a lower bound for the product of all shifts. -/
lemma escapes {S R T : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {p : ℕ} (hp : p ∈ S \ R) {w : ℕ → ℕ → ℕ}
    {x d u : ℕ} (ht : ∀ q ∈ T, Nat.Prime q ∧ q ∉ S)
    (he : (∏ q ∈ T, (q - 1)) = d * u * ∏ p ∈ S \ R, p ^ w x p) :
    w x p < ∏ q ∈ T, (q - 1) := by
  have hprime := hs p (mem_sdiff.mp hp).1
  have hd : p ^ w x p ∣ ∏ q ∈ T, (q - 1) := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q => q ^ w x q) hp) _
  calc
    w x p < 2 ^ w x p := Nat.lt_two_pow_self
    _ ≤ p ^ w x p := Nat.pow_le_pow_left hprime.two_le _
    _ ≤ _ := Nat.le_of_dvd (dropPos fun q hq => (ht q hq).1) hd

/-- A small denominator dividing a large prime power can be absorbed at the
shorter exponent. Extend to products one prime at a time. -/
lemma lowerDenom {E : Finset ℕ} {f g : ℕ → ℕ} {a b : ℕ} (hb : 0 < b)
    (hE : ∀ p ∈ E, Nat.Prime p) (hbig : ∀ p ∈ E, b ≤ f p)
    (hd : b ∣ a * ∏ p ∈ E, p ^ g p) : b ∣ a * ∏ p ∈ E, p ^ f p := by
  induction E using Finset.induction_on generalizing b with
  | empty => simpa using hd
  | @insert p E hp ih =>
    have hpr := hE _ (mem_insert_self p E)
    rw [prod_insert hp, mul_left_comm] at hd ⊢
    obtain ⟨c, e, hc, he, hce⟩ := Nat.dvd_mul.mp hd
    have hc' : c ≤ b := Nat.le_of_dvd hb (by rw [← hce]; exact dvd_mul_right _ _)
    have he' : e ≤ b := Nat.le_of_dvd hb (by rw [← hce]; exact dvd_mul_left _ _)
    have hpos : 0 < e := Nat.pos_of_ne_zero fun h => by rw [← hce, h, mul_zero] at hb; omega
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hpr).mp hc
    have hj : j ≤ f p :=
      Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hpr.two_le _).trans
        (hc'.trans (hbig p (mem_insert_self p E))))
    rw [← hce]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p hj)
      (ih hpos (fun q hq => hE _ (mem_insert_of_mem hq))
        (fun q hq => he'.trans (hbig _ (mem_insert_of_mem hq))) he)

/-- Shift a corner back to smaller exponents. Since the denominator is small,
the putative smaller shift is integral and still divisible by every base prime
in the corner. Euler periodicity then gives a proper divisor of the new prime. -/
lemma noCorner {E : Finset ℕ} {f g : ℕ → ℕ} {M a b q : ℕ}
    (hE : ∀ p ∈ E, Nat.Prime p) (hbig : ∀ p ∈ E, b ≤ f p)
    (hg : ∀ p ∈ E, f p < g p) (hper : ∀ p ∈ E, M.factorial ∣ g p - f p)
    (hb : 0 < b) (hbnd : a * (∏ p ∈ E, p ^ f p) + 1 ≤ M)
    (hq : Nat.Prime q) (hlarge : a + 1 < q) :
    b * (q - 1) ≠ a * ∏ p ∈ E, p ^ g p := by
  intro he
  have hd : b ∣ a * ∏ p ∈ E, p ^ g p := by rw [← he]; exact dvd_mul_right _ _
  obtain ⟨c, hc⟩ := lowerDenom hb hE hbig hd
  have heq : q - 1 = c * ∏ p ∈ E, p ^ (g p - f p) := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [he, ← mul_assoc, ← hc, mul_assoc, ← prod_mul_distrib]
    exact congrArg (fun x => a * x) (prod_congr rfl fun p hp =>
      by rw [← pow_add, Nat.add_sub_of_le (hg p hp).le])
  have hcpos : 0 < c := by
    have hq' := hq.one_lt
    by_contra! bad
    rw [show c = 0 by omega, zero_mul] at heq
    omega
  have hsmall : c + 1 ≤ M := by
    rw [hc] at hbnd
    have := Nat.le_mul_of_pos_left c hb
    omega
  have hcp (p : ℕ) (hp : p ∈ E) : Nat.Coprime p (c + 1) := by
    have hdv : p ^ f p ∣ b * c := by
      rw [← hc]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p ^ f p) hp) _
    have hpc : p ∣ c := by
      by_contra hn
      have hdvb := (((hE p hp).coprime_iff_not_dvd.mpr hn).pow_left _).dvd_of_dvd_mul_right hdv
      have hle := Nat.le_of_dvd hb hdvb
      have hlt := Nat.lt_two_pow_self (n := f p)
      have hpow := Nat.pow_le_pow_left (hE p hp).two_le (f p)
      have := hbig p hp
      omega
    exact Nat.Coprime.of_dvd_left hpc (Nat.coprime_self_add_right.mpr (by simp))
  have hmod : (∏ p ∈ E, p ^ (g p - f p)) ≡ 1 [MOD c + 1] := by
    have hφ : φ (c + 1) ∣ M.factorial :=
      Nat.dvd_factorial (Nat.totient_pos.mpr (by omega)) ((Nat.totient_le _).trans hsmall)
    suffices (∏ p ∈ E, p ^ (g p - f p)) ≡ (∏ _p ∈ E, (1 : ℕ)) [MOD c + 1] by
      simpa using this
    refine Nat.ModEq.prod (fun p hp => ?_)
    obtain ⟨j, hj⟩ := hφ.trans (hper p hp)
    rw [hj, pow_mul]
    simpa using (Nat.ModEq.pow_totient (hcp p hp)).pow j
  have hmq := (hmod.mul_left c).add_right 1
  rw [← heq, Nat.sub_add_cancel hq.one_lt.le, mul_one] at hmq
  have hdiv : c + 1 ∣ q := (hmq.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hlt : c + 1 < q := by
    rcases E.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp only [prod_empty, mul_one] at hc
      have := Nat.le_mul_of_pos_left c hb
      omega
    · have hdv : p ∣ ∏ p ∈ E, p ^ (g p - f p) :=
        (dvd_pow_self _ (Nat.sub_pos_of_lt (hg p hp)).ne').trans
          (dvd_prod_of_mem (fun p => p ^ (g p - f p)) hp)
      have htwo : 2 ≤ ∏ p ∈ E, p ^ (g p - f p) :=
        (hE p hp).two_le.trans (Nat.le_of_dvd (wordPos hE (fun p => g p - f p)) hdv)
      have := Nat.mul_le_mul_left c htwo
      omega
  rcases (Nat.dvd_prime hq).mp hdiv with h | h <;> omega

/-- Two successive applications of recurrence. The first raises all starting
exponents above the allowed denominators. The second preserves the finitely
many periods needed at those starting points. -/
lemma cornerExtension {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {A : Set ℕ} {L C : ℕ → Finset ℕ} (hsub : ∀ x ∈ A, C x ⊆ L x)
    (hpr : ∀ x ∈ A, ∀ q ∈ L x, Nat.Prime q)
    (hext : ∀ (F D : Finset ℕ), (↑F : Set ℕ) ⊆ A → ∀ N : ℕ,
        ∃ v > N, N.factorial ∣ v ∧ v ∈ A ∧ L v ∩ D ⊆ C 0 ∧
          ∀ u ∈ F, u + v ∈ A ∧ C (u + v) = C u ∧ L (u + v) ∩ D ⊆ C u) :
    ∀ (F D : Finset ℕ), (↑F : Set ℕ) ⊆ A → ∀ N : ℕ,
      ∀ B : Finset (ℕ → ℕ), (∀ f ∈ B, Tendsto f atTop atTop ∧
        ∀ m x : ℕ, 0 < m → ∃ d > 0, ∀ z, d ∣ z → m ∣ f (x + z) - f x) →
      ∃ v > N, N.factorial ∣ v ∧ v ∈ A ∧ L v ∩ D ⊆ C 0 ∧
        (∀ u ∈ F, u + v ∈ A ∧ C (u + v) = C u ∧ L (u + v) ∩ D ⊆ C u) ∧
        ∀ x ∈ insert 0 F, ∀ q ∈ L (x + v) \ C x, ∀ E ⊆ S,
          ∀ e : ℕ → ℕ → ℕ, (∀ p ∈ E, e p ∈ B) →
          ∀ a ≤ N, ∀ b ∈ Icc 1 N, b * (q - 1) ≠ a * ∏ p ∈ E, p ^ e p (x + v) := by
  intro F D hF N B hB
  have htend : ∀ᶠ j in atTop, ∀ f ∈ B, N ≤ f j :=
    (eventually_all_finset B).mpr fun f hf => (hB f hf).1.eventually (eventually_ge_atTop N)
  obtain ⟨n, hn⟩ := eventually_atTop.mp htend
  let D' := D ∪ range (N + 2)
  obtain ⟨y, hy, hyd, hyA, hyD, hyF⟩ := hext F D' hF (n + N)
  let G := (insert 0 F).image (fun x => x + y)
  have hG : (↑G : Set ℕ) ⊆ A := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    rcases mem_insert.mp hx with rfl | h
    · simpa using hyA
    · exact (hyF x h).1
  let W (j : ℕ) := B.sup fun f => f j
  let M (j : ℕ) := N * (∏ p ∈ S, p ^ W j) + 1
  have hready : ∀ᶠ l : ℕ in atTop, ∀ j ∈ G, ∀ f ∈ B,
      ∀ z > l, l.factorial ∣ z → f j < f (j + z) ∧ (M j).factorial ∣ f (j + z) - f j := by
    refine (eventually_all_finset G).mpr fun j _ => (eventually_all_finset B).mpr fun f hf => ?_
    obtain ⟨d, hd, hper⟩ := (hB f hf).2 _ j (Nat.factorial_pos (M j))
    obtain ⟨l, hl⟩ := eventually_atTop.mp ((hB f hf).1.eventually (eventually_gt_atTop (f j)))
    filter_upwards [eventually_ge_atTop d, eventually_ge_atTop l] with k hdk hlk
    intro z hz hdiv
    exact ⟨hl _ (show l ≤ j + z by omega), hper z ((Nat.dvd_factorial hd hdk).trans hdiv)⟩
  obtain ⟨l, hnl, hl⟩ := ((eventually_ge_atTop N).and hready).exists
  obtain ⟨z, hz, hzM, -, -, hzG⟩ := hext G D' hG l
  have hstep (x : ℕ) (hx : x ∈ insert 0 F) :
      x + (y + z) ∈ A ∧ L (x + (y + z)) ∩ D' ⊆ C x := by
    obtain ⟨ha, -, hD⟩ := hzG (x + y) (mem_image_of_mem _ hx)
    rw [← add_assoc]
    refine ⟨ha, ?_⟩
    intro q hq
    have hqC := hD hq
    rcases mem_insert.mp hx with rfl | h
    · rw [zero_add] at hqC
      exact hyD (mem_inter.mpr ⟨hsub _ hyA hqC, (mem_inter.mp hq).2⟩)
    · rwa [(hyF x h).2.1] at hqC
  have hzero := hstep 0 (mem_insert_self _ _)
  rw [zero_add] at hzero
  have hsD : D ⊆ D' := subset_union_left
  have hfact : N.factorial ∣ y + z := dvd_add
    ((Nat.factorial_dvd_factorial (Nat.le_add_left N n)).trans hyd)
    ((Nat.factorial_dvd_factorial hnl).trans hzM)
  refine ⟨y + z, by omega, hfact, hzero.1, (inter_subset_inter (Subset.refl _) hsD).trans hzero.2, ?_, ?_⟩
  · intro u hu
    obtain ⟨huA, huD⟩ := hstep u (mem_insert_of_mem hu)
    have hgu : u + y ∈ G := mem_image_of_mem _ (mem_insert_of_mem hu)
    refine ⟨huA, ?_, (inter_subset_inter (Subset.refl _) hsD).trans huD⟩
    rw [← add_assoc, (hzG _ hgu).2.1, (hyF _ hu).2.1]
  · intro x hx q hq E hE e he a ha b hb
    obtain ⟨hql, hqc⟩ := mem_sdiff.mp hq
    obtain ⟨hxa, hxd⟩ := hstep x hx
    have hprime := hpr _ hxa q hql
    have hlarge : a + 1 < q := by
      by_contra! bad
      exact hqc (hxd (mem_inter.mpr ⟨hql, mem_union_right D (mem_range.mpr (by omega))⟩))
    have hxG : x + y ∈ G := mem_image_of_mem _ hx
    have hnext (p : ℕ) (hp : p ∈ E) := hl _ hxG _ (he p hp) z hz hzM
    obtain ⟨hb0, hbn⟩ := mem_Icc.mp hb
    rw [← add_assoc]
    apply noCorner (M := M (x + y)) (f := fun p => e p (x + y))
      (fun p hp => hs p (hE hp)) _ _ _ hb0 _ hprime hlarge
    · intro p hp
      exact hbn.trans (hn (x + y) (by omega) _ (he p hp))
    · exact fun p hp => (hnext p hp).1
    · exact fun p hp => (hnext p hp).2
    · have hpw : (∏ p ∈ E, p ^ e p (x + y)) ≤ ∏ p ∈ S, p ^ W (x + y) := by
        refine Nat.le_of_dvd (wordPos hs (fun _ => W (x + y))) ?_
        refine Dvd.dvd.trans ?_ (prod_dvd_prod_of_subset E S (fun p => p ^ W (x + y)) hE)
        exact prod_dvd_prod_of_dvd _ _ fun p hp =>
          Nat.pow_dvd_pow p (le_sup (f := fun f => f (x + y)) (he p hp))
      exact Nat.add_le_add_right (Nat.mul_le_mul ha hpw) 1

/-- Pass from threshold witnesses to a limit, adapting the merged least-witness
argument to keep all auxiliary definitions local. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/proofs/Erdos51.erdos_51.R1.H1.lean#L57-L85 (via LTS Wiki)
-- Adapted from the argument of @PieLord757.
lemma bridge (h : ∀ k : ℕ, ∃ a : ℕ, 0 < a ∧ (∃ m, φ m = a) ∧
    ∀ n, φ n = a → k * a ≤ n) : type_of% @Erdos51.erdos_51 := by
  let mf (a : ℕ) := if h : ∃ m, φ m = a then Nat.find h else 0
  have spec {a : ℕ} (he : ∃ m, φ m = a) : IsLeast (φ ⁻¹' {a}) (mf a) := by
    dsimp only [mf]
    rw [dif_pos he]
    exact ⟨Nat.find_spec he, fun n hn => Nat.find_min' he hn⟩
  let s (k : ℕ) := Nat.find (h k)
  have good (k : ℕ) : 0 < s k ∧ (∃ m, φ m = s k) ∧ k * s k ≤ mf (s k) := by
    obtain ⟨ha, he, hb⟩ := Nat.find_spec (h k)
    exact ⟨ha, he, hb _ (spec he).1⟩
  have mono : Monotone s := by
    intro i j hij
    obtain ⟨ha, he, hb⟩ := Nat.find_spec (h j)
    exact Nat.find_min' (h i) ⟨ha, he, fun n hn => (Nat.mul_le_mul_right _ hij).trans (hb n hn)⟩
  refine ⟨Set.range s, fun a => mf a, ?_, ?_, ?_⟩
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    let k := 1 + ∑ a ∈ range (N + 1), mf a
    refine ⟨s k, ⟨k, rfl⟩, ?_⟩
    by_contra! hle
    have hmem : s k ∈ range (N + 1) := mem_range.mpr (by omega)
    have hsum : mf (s k) ≤ ∑ a ∈ range (N + 1), mf a :=
      single_le_sum (fun _ _ => Nat.zero_le _) hmem
    have hk : k ≤ mf (s k) :=
      (Nat.le_mul_of_pos_right k (good k).1).trans (good k).2.2
    omega
  · rintro ⟨a, k, rfl⟩
    exact spec (good k).2.1
  · rw [tendsto_atTop]
    intro B
    rw [eventually_atTop]
    refine ⟨⟨s ⌈B⌉₊, ⟨_, rfl⟩⟩, ?_⟩
    rintro ⟨a, j, rfl⟩ hle
    change s ⌈B⌉₊ ≤ s j at hle
    have hK : ⌈B⌉₊ * s j ≤ mf (s j) := by
      rcases le_total ⌈B⌉₊ j with hj | hj
      · exact le_trans (Nat.mul_le_mul_right _ hj) (good j).2.2
      · rw [le_antisymm (mono hj) hle]
        exact (good _).2.2
    have h0 : (0 : ℝ) < (s j : ℝ) := by exact_mod_cast (good j).1
    have hK' : ((⌈B⌉₊ : ℕ) : ℝ) * (s j : ℝ) ≤ (mf (s j) : ℝ) := by exact_mod_cast hK
    show B ≤ (mf (s j) : ℝ) / (s j : ℝ)
    rw [le_div_iff₀ h0]
    exact (mul_le_mul_of_nonneg_right (Nat.le_ceil B) h0.le).trans hK'

theorem main : H1 → H2 → type_of% @Erdos51.erdos_51 := by
  intro hrec hgap
  apply bridge
  intro k
  obtain ⟨S, a, w, H, htwo, hs, ha, hw, hlarge, hno⟩ := hgap k
  by_contra! cheap
  let b := ∏ p ∈ S, (p - 1)
  let bound := b * 2 ^ H
  let B := (S.powerset ×ˢ b.divisors ×ˢ range (bound + 1)).filter
    (fun i => (∏ p ∈ i.1, p) < k * (∏ p ∈ i.1, (p - 1)) ∧
      i.2.1 ∣ (∏ p ∈ S \ i.1, (p - 1)) ∧ 2 ^ i.2.2 ∣ i.2.1 * 2 ^ H)
  let P : (Finset ℕ × ℕ × ℕ) → ℕ → Finset ℕ → Prop := fun i x L =>
    L.card = i.2.2 ∧ (∀ q ∈ L, Nat.Prime q ∧ q ∉ S) ∧
    ∃ u z : ℕ, u ∣ (∏ p ∈ i.1, p ^ w x p) ∧
      (∏ q ∈ L, (q - 1)) = i.2.1 * u * ∏ p ∈ S \ i.1, p ^ w x p ∧
      z * (i.2.1 * u) = (∏ p ∈ S \ i.1, (p - 1)) * ∏ p ∈ i.1, p ^ w x p ∧
      z.primeFactors ⊆ i.1 ∪ L ∧
      (∏ p ∈ i.1, p) * ∏ q ∈ L, q <
        k * (∏ p ∈ i.1, (p - 1)) * ∏ q ∈ L, (q - 1)
  have hcover : ∀ x ∈ Hindman.FS a, ∃ i ∈ B, ∃ L, P i x L ∧ L.card ≤ bound := by
    intro x _
    let v := (∏ p ∈ S, p ^ w x p) * b
    have hv : 0 < v := Nat.mul_pos (wordPos hs (w x)) (dropPos hs)
    have hex : ∃ m, φ m = v := ⟨_, attachedWord S hs (w x)⟩
    obtain ⟨m, hm, hlt⟩ := cheap v hv hex
    obtain ⟨R, d, t, hr, hc, hd, ht, L, u, z, hlt', hL, hu, he, hz, hzp, hcost⟩ :=
      packet hs htwo (hw x) hm (by rw [hm]; exact hlt)
    have hdb : d ∈ b.divisors := Nat.mem_divisors.mpr
      ⟨hd.trans (prod_dvd_prod_of_subset _ S (fun p => p - 1) sdiff_subset), (dropPos hs).ne'⟩
    have htb : t ≤ bound := by
      have ht' := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors hdb) (by positivity)) ht
      exact (Nat.lt_two_pow_self.le.trans ht').trans
        (Nat.mul_le_mul_right _ (Nat.le_of_dvd (dropPos hs) (Nat.mem_divisors.mp hdb).1))
    refine ⟨(R, d, t), mem_filter.mpr ⟨?_, hc, hd, ht⟩, L,
      ⟨hlt', hL, u, z, hu, he, hz, hzp, hcost⟩, hlt' ▸ htb⟩
    exact mem_product.mpr ⟨mem_powerset.mpr hr,
      mem_product.mpr ⟨hdb, mem_range.mpr (Nat.lt_succ_of_le htb)⟩⟩
  obtain ⟨⟨R, d, t⟩, hi, A, L, C, r, hA, hrow, hext⟩ := hrec _ B bound a ha P hcover
  obtain ⟨hmem, hcheap, hd, ht⟩ := mem_filter.mp hi
  have hr : R ⊆ S := mem_powerset.mp (mem_product.mp hmem).1
  have hrt : r < t := by
    obtain ⟨x, -, -, hx, -⟩ := hext ∅ ∅ (by simp) 0
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hlarge (∏ q ∈ C x, (q - 1)))
    obtain ⟨v, hv, -, -, -, hsum⟩ := hext {x} ∅ (by simpa using hx) n
    obtain ⟨p, hp, hgt⟩ := missingHigh (hn (x + v) (by omega)) hcheap
    obtain ⟨hadd, heC, -⟩ := hsum x (mem_singleton_self x)
    obtain ⟨⟨hcard, hout, u, z, -, he, -⟩, -, hsub, hcore⟩ := hrow _ hadd
    change (L (x + v)).card = t at hcard
    rw [← hcore, ← hcard]
    refine card_lt_card ⟨hsub, fun hback => ?_⟩
    have hsame : L (x + v) = C x := (Subset.antisymm hback hsub).trans heC
    have hesc := escapes hs hp hout he
    rw [hsame] at hesc
    omega
  apply hno
  refine ⟨R, d, t, A, L, C, r, hr, hcheap, hd, ht, hrt, hA, ?_, ?_⟩
  · intro x hx
    obtain ⟨hpkt, h0, hc, hr⟩ := hrow x hx
    exact ⟨h0, hc, hr, hpkt⟩
  · exact cornerExtension hs (fun x hx => (hrow x hx).2.2.1)
      (fun x hx q hq => ((hrow x hx).1.2.1 q hq).1) hext

end OMA.R_Erdos51_erdos_51_R3
