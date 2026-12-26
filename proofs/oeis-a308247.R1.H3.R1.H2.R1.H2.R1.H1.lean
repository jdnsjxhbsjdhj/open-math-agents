import OMAReductions.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a308247.R1.H3.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ A B : Finset ℕ, A ⊆ (30 : ℕ).primesBelow → B ⊆ (30 : ℕ).primesBelow →     A.Nonempty → Disjoint A B →     ∃ m : ℕ, ∃ X Y : Finset ℕ, 1 < m ∧       (∏ p ∈ A, p) % m ∈ X ∧ (∏ p ∈ B, p) % m ∈ Y ∧       (∀ r ∈ X, ∀ p ∈ A, r * p % m ∈ X) ∧       (∀ r ∈ Y, ∀ p ∈ B, r * p % m ∈ Y) ∧       ∀ r ∈ Y, (r + 10772123) % m ∉ X

-- Source: Esteban Crespi de Valldaura, https://oeis.org/A308247
-- Source: my 19-smooth and 23-smooth arguments at https://lefttosolve.com/r/147575 and https://lefttosolve.com/r/147628
-- Credit: @Dugongue for the statement, @jeremymccartycollective-ai for this reduction
-- Credit: @evelyn-pearce3 for the original computational solution, the residue
-- sieve and the formal reduction from the smooth-number problem
-- Source: https://github.com/evelyn-pearce3/open-math-agents/tree/ee54305c0777281d1b76fd0f550733b9c0d1a39b/research/oeis-a308247/six-terms
-- Credit: @TataSatyaPratheek for the formal power tests in the seventh case
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a308247.R1.H1.lean (via LTS Wiki)

/-!
# A single modular obstruction for all differences of 29-smooth numbers

For D = 10772123, the residues of the positive 29-smooth numbers are
disjoint from their translate by D modulo TwentyNine.data.base. Thus in
the requested statement we can use the same modulus and the same set
on both sides, independently of the supports. The nonexistence result
does not require an upper bound on either operand.

* A common support prime would divide D. The ternary tree covers all
  59049 assignments of the ten primes, including empty supports.
* At period k a representative a on one side describes actual values
  a*z^k. Each support prime already divides a. Passing from k to k*m
  takes each exponent of z modulo m and absorbs that part into a.
* If p^(k*h+1) is congruent to p modulo q for each support prime p,
  the h-th power of the actual value agrees with a^h modulo q. This
  also works for p dividing q. Tables of allowed pairs of powers are
  checked at all residues, so a missing bit excludes the pair.
* A prime power test allows a second outcome, zero, for an operand
  containing the distinguished prime. This handles small exponents
  as well as all larger ones.
* Here D = 1949 * 5527. At period 2 both sides have matching
  powers modulo each of these two factors. At period 6 we can test
  the 921st powers modulo 5527 and at period 12 the 487th powers
  modulo 1949. This exploits two more restrictions on potential pairs.
* For a prime power q with distinguished prime t, suppose t divides
  the old representative b. If multiplying t by any p^k gives t or
  zero modulo q, the operand b*z^k is b or zero modulo q. This lets
  us discard some individual lifts before taking the product of lists.
* At periods 2, 6, 12, 24 and 48 the search exhausts the possibilities.
  The computation uses ordinary reduction in the kernel. All bounds,
  tables and branching rules needed for soundness are checked below.
-/

namespace SmoothGap

/-- All data, including the common modulus, are explicit. -/
structure Data where
  ps : List ℕ
  gap : ℕ
  base : ℕ

/-- A product with arbitrary nonnegative exponents on its support. -/
def pv (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps => p ^ f p * pv f ps

/-- At period k, a retains all mandatory prime factors. -/
def Fits (d : Data) (us : List ℕ) (a k x : ℕ) : Prop :=
  (∀ p ∈ us, p ∈ d.ps ∧ p ∣ a) ∧ ∃ f, x = a * (pv f us) ^ k

/-- Products giving all lifts from k to k*m, m = 2 or 3. -/
def factors (k m : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let s := factors k m ps
    let w := Nat.pow p k
    if m = 3 then s ++ (s.map (Nat.mul w) ++ s.map (Nat.mul (Nat.mul w w))) else s ++ s.map (Nat.mul w)

theorem factors_mem (k m : ℕ) (hm : m = 2 ∨ m = 3) (f : ℕ → ℕ) (us : List ℕ) :
    (pv (fun p => f p % m) us) ^ k ∈ factors k m us := by
  induction us with
  | nil => simp [pv, factors]
  | cons p ps ih =>
    rw [pv, mul_pow, ← pow_mul, Nat.mul_comm (f p % m) k, pow_mul]
    have hr := Nat.mod_lt (f p) (show 0 < m by omega)
    simp only [factors]
    split <;> simp only [List.mem_append, List.mem_map]
    · rename_i h
      rcases (show f p % m = 0 ∨ f p % m = 1 ∨ f p % m = 2 by omega) with e | e | e
      · exact Or.inl (by simpa only [e, pow_zero, one_mul] using ih)
      · exact Or.inr (Or.inl ⟨_, ih, by rw [e, pow_one]; rfl⟩)
      · exact Or.inr (Or.inr ⟨_, ih, by rw [e, pow_two]; rfl⟩)
    · rcases (show f p % m = 0 ∨ f p % m = 1 by omega) with e | e
      · exact Or.inl (by simpa only [e, pow_zero, one_mul] using ih)
      · exact Or.inr ⟨_, ih, by rw [e, pow_one]; rfl⟩

theorem split_pv (m : ℕ) (f : ℕ → ℕ) (us : List ℕ) :
    pv f us = pv (fun p => f p % m) us * (pv (fun p => f p / m) us) ^ m := by
  induction us with
  | nil => simp [pv]
  | cons p ps ih =>
    simp only [pv, ih, mul_pow]
    have hpow : p ^ (f p % m) * (p ^ (f p / m)) ^ m = p ^ f p := by
      rw [← pow_mul, Nat.mul_comm (f p / m) m, ← pow_add, Nat.mod_add_div]
    rw [← hpow]
    ac_rfl

variable {d : Data} {us : List ℕ} {a k x q t : ℕ}

theorem Fits.lift (hx : Fits d us a k x) {m : ℕ} (hm : m = 2 ∨ m = 3) :
    ∃ v ∈ factors k m us, Fits d us (a*v) (k*m) x := by
  obtain ⟨hd, f, e⟩ := hx
  refine ⟨_, factors_mem k m hm f us, fun p hp => ⟨(hd p hp).1,
    dvd_mul_of_dvd_left (hd p hp).2 _⟩, fun p => f p / m, ?_⟩
  rw [e, split_pv m f us, mul_pow, ← pow_mul, Nat.mul_comm m k, mul_assoc]

end SmoothGap

namespace SmoothGap

/-- Multiplying c by z leaves c unchanged modulo q, except that the result
may be zero if E holds. This property is closed under multiplication in z. -/
def Keeps (q c : ℕ) (E : Prop) (z : ℕ) : Prop :=
  c * z ≡ c [MOD q] ∨ (E ∧ c * z ≡ 0 [MOD q])

variable {q a z w : ℕ} {E : Prop}

theorem Keeps.mul (hz : Keeps q a E z) (hw : Keeps q a E w) :
    Keeps q a E (z*w) := by
  unfold Keeps
  rw [← mul_assoc]
  rcases hz with hz | ⟨he, hz⟩
  · rcases hw with hw | ⟨he, hw⟩
    · exact .inl ((hz.mul_right w).trans hw)
    · exact .inr ⟨he, (hz.mul_right w).trans hw⟩
  · exact .inr ⟨he, by simpa only [zero_mul] using hz.mul_right w⟩

theorem Keeps.pow (hz : Keeps q a E z) (n : ℕ) : Keeps q a E (z^n) := by
  induction n with
  | zero => exact .inl (by rw [pow_zero, mul_one])
  | succ n ih => rw [pow_succ]; exact ih.mul hz

theorem keeps_pv {us : List ℕ} {k : ℕ} (f : ℕ → ℕ)
    (hs : ∀ p ∈ us, Keeps q a E (p^k)) : Keeps q a E ((pv f us)^k) := by
  induction us with
  | nil => exact .inl (by rw [pv, one_pow, mul_one])
  | cons p ps ih =>
    rw [pv, mul_pow, ← pow_mul, Nat.mul_comm (f p) k, pow_mul]
    exact ((hs p (.head _)).pow _).mul (ih fun t ht => hs t (.tail _ ht))

variable {d : Data} {us : List ℕ} {k x t : ℕ}

/-- A period test on the primes suffices, including primes dividing q. -/
def Stable (d : Data) (q k : ℕ) : Prop :=
  ∀ p ∈ d.ps, p^(k+1) ≡ p [MOD q]

theorem Fits.fixed (hx : Fits d us a k x) {j : ℕ} (hj : 0 < j)
    (hs : Stable d q (k*j)) : x^j ≡ a^j [MOD q] := by
  obtain ⟨h, f, rfl⟩ := hx
  rw [mul_pow, ← pow_mul]
  have h1 : ∀ p ∈ us, Keeps q (a^j) False (p^(k*j)) := by
    intro p hp
    obtain ⟨hi, hd⟩ := h p hp
    obtain ⟨b, hb⟩ := dvd_pow hd hj.ne'
    left
    rw [hb, mul_comm p b, mul_assoc, mul_comm p, ← pow_succ]
    exact (hs p hi).mul_left _
  exact (keeps_pv f h1).resolve_right fun h => h.1

theorem Fits.residue (hx : Fits d us a k x) (hs : Stable d q k) :
    x ≡ a [MOD q] := by
  simpa only [pow_one] using hx.fixed (q := q) (show (0 : ℕ) < 1 by decide) (by simpa only [mul_one] using hs)

/-- A prime power may distinguish a low exponent of t from a large one. -/
def Special (d : Data) (q k t : ℕ) : Prop :=
  ∀ p ∈ d.ps, p^(k+1) ≡ p [MOD q] ∨ (p = t ∧ p^(k+1) ≡ 0 [MOD q])

theorem Fits.special (hx : Fits d us a k x) (hs : Special d q k t) :
    x ≡ a [MOD q] ∨ (t ∣ a ∧ x ≡ 0 [MOD q]) := by
  obtain ⟨h, f, rfl⟩ := hx
  apply keeps_pv
  intro p hp
  obtain ⟨hi, hd⟩ := h p hp
  obtain ⟨b, hb⟩ := hd
  unfold Keeps
  rw [hb, mul_comm p b, mul_assoc, mul_comm p, ← pow_succ]
  rcases hs p hi with h1 | ⟨rfl, h1⟩
  · exact .inl (h1.mul_left _)
  · exact .inr ⟨dvd_mul_left _ _, by simpa only [mul_zero] using h1.mul_left b⟩

end SmoothGap

namespace SmoothGap

/-- A rule indexes a bit table by the powers of two residues. Different
residues may share a slot. For soundness it suffices that every actual
pair sets a bit, which we check directly for all residues modulo q. -/
structure Rule where
  q : ℕ
  h : ℕ
  s : ℕ
  bits : ℕ

def Rule.key (r : Rule) (u : ℕ) : ℕ := Nat.mod (Nat.mod (Nat.pow (Nat.mod u r.q) r.h) r.q) r.s

def Rule.hit (r : Rule) (u v : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.shiftRight r.bits (Nat.add (Nat.mul (r.key u) r.s) (r.key v))) 2) 1

def Rule.OK (d : Data) (k : ℕ) (r : Rule) : Prop :=
  0 < r.q ∧ 0 < r.h ∧ r.q ∣ d.base ∧ Stable d r.q (k*r.h) ∧
    (List.range r.q).all (fun z => r.hit (z+d.gap) z) = true

variable {d : Data} {us vs : List ℕ} {k a b x y : ℕ} {r : Rule}

theorem Rule.key_eq {u v : ℕ} (h : u ^ r.h ≡ v ^ r.h [MOD r.q]) :
    r.key u = r.key v := by
  change (u % r.q) ^ r.h % r.q % r.s = (v % r.q) ^ r.h % r.q % r.s
  rw [← Nat.pow_mod, ← Nat.pow_mod, show u ^ r.h % r.q = v ^ r.h % r.q from h]

theorem Rule.OK.actual (hf : Rule.OK d k r) (hc : x ≡ y + d.gap [MOD d.base]) :
    r.hit x y = true := by
  obtain ⟨hq, _, hd, _, ht⟩ := hf
  have hy : y ≡ y % r.q [MOD r.q] := (Nat.mod_mod y r.q).symm
  have hx := (hc.of_dvd hd).trans (hy.add_right d.gap)
  have hz := List.all_eq_true.mp ht _ (List.mem_range.mpr (Nat.mod_lt y hq))
  unfold hit at hz ⊢
  rwa [key_eq (hx.pow r.h), key_eq (hy.pow r.h)]

theorem Rule.OK.joint (hf : Rule.OK d k r) (hc : x ≡ y + d.gap [MOD d.base])
    (hx : Fits d us a k x) (hy : Fits d vs b k y) : r.hit a b = true := by
  have hh := hf.actual hc
  unfold hit at hh ⊢
  rwa [key_eq (hx.fixed hf.2.1 hf.2.2.2.1), key_eq (hy.fixed hf.2.1 hf.2.2.2.1)] at hh

theorem Fits.inherits (h : Fits d us a k x) : a ∣ x := by
  obtain ⟨_, f, rfl⟩ := h
  exact dvd_mul_right _ _

/-- One-sided eliminations apply before forming any pairs. -/
def needed (b : ℕ) (tests : List Rule) : List Rule :=
  tests.filter (fun r => Nat.beq (Nat.mod b r.q) 0)

def testOne (left : Bool) (b a : ℕ) (tests : List Rule) : Bool :=
  (needed b tests).all (fun r => if left then r.hit a 0 else r.hit 0 a)

theorem passOne {tests : List Rule} (hf : ∀ r ∈ tests, Rule.OK d k r)
    (hc : x ≡ y + d.gap [MOD d.base]) (hx : Fits d us a k x) (hy : Fits d vs b k y)
    {a₀ b₀ : ℕ} (hax : a₀ ∣ x) (hby : b₀ ∣ y) :
    testOne true b₀ a tests = true ∧ testOne false a₀ b tests = true := by
  constructor <;> apply List.all_eq_true.mpr <;> intro r hr <;>
    obtain ⟨hin, e⟩ := List.mem_filter.mp hr <;> rw [Nat.beq_eq] at e
  · change r.hit a 0 = true
    have hz : y ≡ 0 [MOD r.q] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_trans (Nat.dvd_of_mod_eq_zero e) hby)
    have ht := (hf r hin).actual hc
    unfold Rule.hit at ht ⊢
    rwa [Rule.key_eq (hx.fixed (hf r hin).2.1 (hf r hin).2.2.2.1),
      Rule.key_eq (hz.pow r.h)] at ht
  · change r.hit 0 b = true
    have hz : x ≡ 0 [MOD r.q] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_trans (Nat.dvd_of_mod_eq_zero e) hax)
    have ht := (hf r hin).actual hc
    unfold Rule.hit at ht ⊢
    rwa [Rule.key_eq (hz.pow r.h),
      Rule.key_eq (hy.fixed (hf r hin).2.1 (hf r hin).2.2.2.1)] at ht

end SmoothGap

namespace SmoothGap

structure Stage where
  m : ℕ
  main : ℕ
  special : ℕ
  prime : ℕ
  single : List Rule
  pair : List Rule

/-- A new prime power can already constrain the opposite side before
the lifts are paired. If t divides b, remove that single factor for
the check on the previous period k. -/
def Early (d : Data) (q k t : ℕ) : Prop :=
  k = 1 ∨ ∀ p ∈ d.ps, t * p ^ k ≡ t [MOD q] ∨ t * p ^ k ≡ 0 [MOD q]

def Stage.OK (d : Data) (k : ℕ) (s : Stage) : Prop :=
  (s.m = 2 ∨ s.m = 3) ∧ s.main ∣ d.base ∧ s.special ∣ d.base ∧
  d.gap % s.special ≠ 0 ∧ Stable d s.main (k*s.m) ∧
  Special d s.special (k*s.m) s.prime ∧
  (∀ r ∈ s.single, Rule.OK d (k*s.m) r) ∧ (∀ r ∈ s.pair, Rule.OK d (k*s.m) r) ∧ Early d s.special k s.prime

def valid (d : Data) : ℕ → List Stage → Prop
  | _, [] => True
  | k, s::ss => Stage.OK d k s ∧ valid d (k*s.m) ss

def compatible (d : Data) (s : Stage) (a b : ℕ) : Bool :=
  Nat.beq (Nat.mod a s.main) (Nat.mod (Nat.add b d.gap) s.main) &&
  (Nat.beq (Nat.mod a s.special) (Nat.mod (Nat.add b d.gap) s.special) ||
    (Nat.beq (Nat.mod a s.prime) 0 && Nat.beq (Nat.mod (Nat.add b d.gap) s.special) 0) ||
    (Nat.beq (Nat.mod b s.prime) 0 && Nat.beq (Nat.mod a s.special) (Nat.mod d.gap s.special))) &&
  s.pair.all (fun r => r.hit a b)

variable {d : Data} {us vs : List ℕ} {k a b x y : ℕ} {s : Stage}

theorem Fits.early (hx : Fits d us a k x) {t q : ℕ} (ht : Early d q k t)
    (hk : k ≠ 1) (ha : t ∣ a) : x ≡ a [MOD q] ∨ x ≡ 0 [MOD q] := by
  obtain ⟨hs, f, rfl⟩ := hx
  have hkeep : ∀ p ∈ us, Keeps q t True (p^k) := by
    intro p hp
    rcases ht.resolve_left hk p (hs p hp).1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨trivial, h⟩
  obtain ⟨b, rfl⟩ := ha
  rw [mul_comm t b, mul_assoc]
  rcases keeps_pv f hkeep with h | ⟨_,h⟩
  · exact Or.inl (h.mul_left _)
  · exact Or.inr (by simpa only [mul_zero] using h.mul_left b)

def ahead (d : Data) (s : Stage) (left : Bool) (k b a : ℕ) : Bool :=
  if k = 1 then true else if b % s.prime = 0 then
  (if left then
    Nat.beq (Nat.mod a s.special) (Nat.mod (Nat.add b d.gap) s.special) ||
    Nat.beq (Nat.mod a s.special) (Nat.mod d.gap s.special)
   else
    Nat.beq (Nat.mod (Nat.add a d.gap) s.special) (Nat.mod b s.special) ||
    Nat.beq (Nat.mod (Nat.add a d.gap) s.special) 0) ||
  Nat.beq (Nat.mod a s.prime) 0 else true

theorem ahead_sound (hs : Stage.OK d k s) (hc : x ≡ y + d.gap [MOD d.base])
    (hx : Fits d us a k x) (hy : Fits d vs b k y) {u v : ℕ}
    (hx' : Fits d us u (k*s.m) x) (hy' : Fits d vs v (k*s.m) y) :
    ahead d s true k b u = true ∧ ahead d s false k a v = true := by
  obtain ⟨_, _, hp, _, _, ht, _, _, he⟩ := hs
  have hw := hc.of_dvd hp
  by_cases hk : k = 1
  · simp [ahead, hk]
  constructor
  · simp only [ahead, if_neg hk, if_true]
    split
    · rename_i hb
      simp only [Bool.or_eq_true, Nat.beq_eq]
      rcases hx'.special ht with hu | ⟨hu,_⟩
      · have e := hu.symm.trans hw
        rcases hy.early he hk (Nat.dvd_of_mod_eq_zero hb) with g | g
        · exact Or.inl (Or.inl (e.trans (g.add_right d.gap)))
        · have t := e.trans (g.add_right d.gap)
          rw [zero_add] at t
          exact Or.inl (Or.inr t)
      · exact Or.inr (Nat.mod_eq_zero_of_dvd hu)
    · rfl
  · simp only [ahead, if_neg hk, Bool.false_eq_true, if_false]
    split
    · rename_i ha
      simp only [Bool.or_eq_true, Nat.beq_eq]
      rcases hy'.special ht with gv | ⟨gv,_⟩
      · have e := (hw.trans (gv.add_right d.gap)).symm
        rcases hx.early he hk (Nat.dvd_of_mod_eq_zero ha) with h | h
        · exact Or.inl (Or.inl (e.trans h))
        · have t : (v+d.gap)%s.special = 0%s.special := e.trans h
          exact Or.inl (Or.inr (t.trans (Nat.zero_mod _)))
      · exact Or.inr (Nat.mod_eq_zero_of_dvd gv)
    · rfl


theorem compatible_of (hs : Stage.OK d k s) (hc : x ≡ y + d.gap [MOD d.base])
    (hx : Fits d us a (k*s.m) x) (hy : Fits d vs b (k*s.m) y) :
    compatible d s a b = true := by
  obtain ⟨_, hm, hp, hn, hr, ht, _, hpair, _⟩ := hs
  have hmain := (hx.residue hr).symm.trans ((hc.of_dvd hm).trans
    ((hy.residue hr).add_right d.gap))
  simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, List.all_eq_true]
  refine ⟨⟨hmain, ?_⟩, fun r h => (hpair r h).joint hc hx hy⟩
  have hw := hc.of_dvd hp
  rcases hx.special ht with h | ⟨ha, h⟩ <;>
    rcases hy.special ht with g | ⟨hb, g⟩ <;>
    have v := h.symm.trans (hw.trans (g.add_right d.gap))
  · exact Or.inl (Or.inl v)
  · rw [zero_add] at v
    exact Or.inr ⟨Nat.mod_eq_zero_of_dvd hb, v⟩
  · have he : (b+d.gap) % s.special = 0 % s.special := v.symm
    exact Or.inl (Or.inr ⟨Nat.mod_eq_zero_of_dvd ha, he.trans (Nat.zero_mod _)⟩)
  · rw [zero_add] at v
    exact (hn (Eq.trans (show d.gap % s.special = 0 % s.special from v.symm)
      (Nat.zero_mod _))).elim

/-- Try the shorter support first so that an empty list can stop the test. -/
def checkAll (front : Bool) (xs ys : List ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  if front then xs.all fun x => ys.all (f x)
  else ys.all fun y => xs.all fun x => f x y

theorem checkAll_of {xs ys : List ℕ} {f : ℕ → ℕ → Bool} {front : Bool}
    (hc : checkAll front xs ys f = true) (ha : a ∈ xs) (hb : b ∈ ys) :
    f a b = true := by
  unfold checkAll at hc
  split at hc
  · exact List.all_eq_true.mp (List.all_eq_true.mp hc _ ha) _ hb
  · exact List.all_eq_true.mp (List.all_eq_true.mp hc _ hb) _ ha

def lifts (d : Data) (s : Stage) (left : Bool) (us : List ℕ) (a b k : ℕ) : List ℕ :=
  ((factors k s.m us).map (Nat.mul a)).filter fun z =>
    ahead d s left k b z && testOne left b z s.single

/-- True means every lift was eliminated at some stage. -/
def search (d : Data) (us vs : List ℕ) : List Stage → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | s::ss, k, a, b =>
    checkAll (Nat.ble us.length vs.length) (lifts d s true us a b k) (lifts d s false vs b a k)
      (fun u v => !(compatible d s u v) || search d us vs ss (Nat.mul k s.m) u v)

theorem search_sound {ss : List Stage} (hv : valid d k ss)
    (hc : x ≡ y + d.gap [MOD d.base]) (hx : Fits d us a k x) (hy : Fits d vs b k y)
    (he : search d us vs ss k a b = true) : False := by
  induction ss generalizing k a b with
  | nil => simp [search] at he
  | cons s ss ih =>
    obtain ⟨hs, hv'⟩ := hv
    obtain ⟨z, hz, hx'⟩ := hx.lift hs.1
    obtain ⟨w, hw, hy'⟩ := hy.lift hs.1
    obtain ⟨hsx, hsy⟩ := passOne hs.2.2.2.2.2.2.1 hc hx' hy' hx.inherits hy.inherits
    obtain ⟨hu, hvv⟩ := ahead_sound hs hc hx hy hx' hy'
    have hl : a*z ∈ lifts d s true us a b k :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hz, rfl⟩, by rw [Bool.and_eq_true]; exact ⟨hu, hsx⟩⟩
    have hr : b*w ∈ lifts d s false vs b a k :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hw, rfl⟩, by rw [Bool.and_eq_true]; exact ⟨hvv, hsy⟩⟩
    rw [search] at he
    have he' := checkAll_of he hl hr
    simp only [compatible_of hs hc hx' hy', Bool.not_true, Bool.false_or] at he'
    exact ih hv' hx' hy' he'

end SmoothGap

namespace SmoothGap

/-- Each prime is absent, on the left, or on the right. Both empty
supports are allowed. The support product accounts for the first copy. -/
def tree (d : Data) (ss : List Stage) :
    List ℕ → List ℕ → List ℕ → ℕ → ℕ → Bool
  | [], us, vs, a, b => search d us vs ss 1 a b
  | p::ps, us, vs, a, b =>
    tree d ss ps us vs a b &&
    (tree d ss ps (p::us) vs (Nat.mul a p) b && tree d ss ps us (p::vs) a (Nat.mul b p))

def Part (d : Data) (f : ℕ → ℕ) (ps us : List ℕ) (a x : ℕ) : Prop :=
  (∀ p ∈ us, p ∈ d.ps ∧ p ∣ a) ∧
  x = a * pv (fun i => f i - 1) us * pv f ps

variable {d : Data} {ss : List Stage} {us vs ps : List ℕ}
  {p a b x y : ℕ} {f g : ℕ → ℕ}

theorem Part.skip (h : Part d f (p::ps) us a x) (hf : f p = 0) :
    Part d f ps us a x := by
  exact ⟨h.1, by simpa only [pv, hf, pow_zero, one_mul] using h.2⟩

theorem Part.take (h : Part d f (p::ps) us a x) (hp : p ∈ d.ps) (hf : f p ≠ 0) :
    Part d f ps (p::us) (a*p) x := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · exact ⟨hp, dvd_mul_left _ _⟩
    · exact ⟨(h.1 q ht).1, dvd_mul_of_dvd_left (h.1 q ht).2 _⟩
  · have hpow : p ^ f p = p ^ (f p - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hf)]
    rw [h.2]
    simp only [pv, hpow]
    ac_rfl

theorem Part.done (h : Part d f [] us a x) : Fits d us a 1 x :=
  ⟨h.1, (fun i => f i - 1), by simpa only [pv, mul_one, pow_one] using h.2⟩

theorem tree_sound (hv : valid d 1 ss) (hc : x ≡ y + d.gap [MOD d.base])
    (hp : ∀ p ∈ ps, p ∈ d.ps ∧ (f p = 0 ∨ g p = 0))
    (hx : Part d f ps us a x) (hy : Part d g ps vs b y)
    (he : tree d ss ps us vs a b = true) : False := by
  induction ps generalizing us vs a b with
  | nil => exact search_sound hv hc hx.done hy.done he
  | cons p ps ih =>
    have h := hp p (.head _)
    have ht := fun q (h : q ∈ ps) => hp q (.tail _ h)
    rw [tree, Bool.and_eq_true, Bool.and_eq_true] at he
    by_cases hf : f p = 0
    · by_cases hg : g p = 0
      · exact ih ht (hx.skip hf) (hy.skip hg) he.1
      · exact ih ht (hx.skip hf) (hy.take h.1 hg) he.2.2
    · exact ih ht (hx.take h.1 hf) (hy.skip (h.2.resolve_left hf)) he.2.1

theorem excludes (hv : valid d 1 ss) (he : tree d ss d.ps [] [] 1 1 = true)
    (hp : ∀ p ∈ d.ps, f p = 0 ∨ g p = 0) :
    ¬ pv f d.ps ≡ pv g d.ps + d.gap [MOD d.base] := by
  intro hc
  exact tree_sound (f := f) (g := g) hv hc (fun p h => ⟨h, hp p h⟩) (by simp [Part, pv]) (by simp [Part, pv]) he

theorem branch {d : Data} {ss : List Stage} {p : ℕ} {ps us vs : List ℕ} {a b : ℕ}
    (skip : tree d ss ps us vs a b = true)
    (left : tree d ss ps (p::us) vs (a*p) b = true)
    (right : tree d ss ps us (p::vs) a (b*p) = true) :
    tree d ss (p::ps) us vs a b = true := by
  rw [tree, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨skip, left, right⟩

end SmoothGap

namespace SmoothGap

def operand (A : Finset ℕ) (f : ℕ → ℕ) : ℕ := ∏ p ∈ A, p ^ (f p + 1)

noncomputable def states (m : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter (fun r => ∃ f, operand A f % m = r)

theorem mem_states {m r : ℕ} {A : Finset ℕ} (hm : 0 < m) :
    r ∈ states m A ↔ ∃ f, operand A f % m = r := by
  classical
  rw [states, Finset.mem_filter]
  exact ⟨And.right, fun ⟨f, h⟩ =>
    ⟨Finset.mem_range.mpr (h ▸ Nat.mod_lt _ hm), f, h⟩⟩

theorem initial {m : ℕ} (hm : 0 < m) (A : Finset ℕ) :
    (∏ p ∈ A, p) % m ∈ states m A := by
  exact (mem_states hm).mpr ⟨fun _ => 0, by simp [operand]⟩

theorem closed {m : ℕ} (hm : 0 < m) (A : Finset ℕ) :
    ∀ r ∈ states m A, ∀ p ∈ A, r * p % m ∈ states m A := by
  intro r hr p hp
  obtain ⟨f, rfl⟩ := (mem_states hm).mp hr
  refine (mem_states hm).mpr ⟨fun i => f i + if i = p then 1 else 0, ?_⟩
  have hh (i : ℕ) : i ^ (f i + (if i = p then 1 else 0) + 1) =
      i ^ (f i + 1) * (if i = p then i else 1) := by
    split
    · rw [pow_succ]
    · simp
  simp only [operand, hh, Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos hp]
  rw [Nat.mod_mul_mod]

def extend (A : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) := if i ∈ A then f i + 1 else 0

theorem operand_eq {ps : List ℕ} {A : Finset ℕ} (hd : ps.Nodup)
    (ha : A ⊆ ps.toFinset) (f : ℕ → ℕ) : operand A f = pv (extend A f) ps := by
  have e : A = ps.toFinset.filter (· ∈ A) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨ha h, h⟩, And.right⟩
  have eq (p : ℕ) : (if p ∈ A then p ^ (f p + 1) else 1) = p ^ extend A f p := by
    unfold extend
    split <;> simp
  unfold operand
  conv_lhs => rw [e, Finset.prod_filter]
  simp only [eq, List.prod_toFinset _ hd]
  generalize extend A f = g
  clear e ha hd
  induction ps with
  | nil => simp [pv]
  | cons p ps ih => simp only [List.map_cons, List.prod_cons, pv, ih]

theorem separation {d : Data} {ss : List Stage}
    (hm : 1 < d.base) (hd : d.ps.Nodup) (hv : valid d 1 ss)
    (he : tree d ss d.ps [] [] 1 1 = true) {A B : Finset ℕ}
    (ha : A ⊆ d.ps.toFinset) (hb : B ⊆ d.ps.toFinset) (hab : Disjoint A B) :
    ∀ r ∈ states d.base B, (r + d.gap) % d.base ∉ states d.base A := by
  have hm' := Nat.zero_lt_of_lt hm
  intro r hr h
  obtain ⟨g, rfl⟩ := (mem_states hm').mp hr
  obtain ⟨f, hf⟩ := (mem_states hm').mp h
  rw [operand_eq hd ha f, operand_eq hd hb g, Nat.mod_add_mod] at hf
  apply excludes (f := extend A f) (g := extend B g) hv he _ hf
  intro p _
  by_cases hp : p ∈ A
  · exact Or.inr (if_neg (Finset.disjoint_left.mp hab hp))
  · exact Or.inl (if_neg hp)

end SmoothGap

namespace SmoothGap

/-- The same modulus separates *all* smooth residues from their translates.
A common support prime would divide both the modulus and the gap. -/
theorem universal {d : Data} {ss : List Stage} {n : ℕ}
    (hm : 1 < d.base) (hd : d.ps.Nodup) (hs : d.ps.toFinset = n.primesBelow)
    (hr : ∀ p ∈ d.ps, p ∣ d.base ∧ ¬p ∣ d.gap)
    (hv : valid d 1 ss) (he : tree d ss d.ps [] [] 1 1 = true)
    {x y : ℕ} (hx : x ∈ n.smoothNumbers) (hy : y ∈ n.smoothNumbers) :
    ¬ x ≡ y + d.gap [MOD d.base] := by
  intro hc
  have ax : x.primeFactors ⊆ d.ps.toFinset := by
    rw [hs]; exact Nat.primeFactors_subset_of_mem_smoothNumbers hx
  have ay : y.primeFactors ⊆ d.ps.toFinset := by
    rw [hs]; exact Nat.primeFactors_subset_of_mem_smoothNumbers hy
  have hne : Disjoint x.primeFactors y.primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p hpx hpy
    obtain ⟨hp, hg⟩ := hr p (List.mem_toFinset.mp (ax hpx))
    exact hg ((Nat.dvd_add_right (Nat.mem_primeFactors.mp hpy).2.1).mp
      ((hc.dvd_iff hp).mp (Nat.mem_primeFactors.mp hpx).2.1))
  have hm' := Nat.zero_lt_of_lt hm
  have mx := OMA.R_oeis_a308247_R1.actual_residue (Nat.mem_smoothNumbers.mp hx).1
    (initial hm' _) (closed hm' _)
  have my := OMA.R_oeis_a308247_R1.actual_residue (Nat.mem_smoothNumbers.mp hy).1
    (initial hm' _) (closed hm' _)
  apply separation hm hd hv he ax ay hne _ my
  rw [Nat.mod_add_mod, ← show x % d.base = (y+d.gap) % d.base from hc]
  exact mx

/-- The residue set, independent of either support. -/
noncomputable def allStates (m n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter (fun r => ∃ x ∈ n.smoothNumbers, x % m = r)

theorem allStates_mem {m n r : ℕ} (hm : 0 < m) :
    r ∈ allStates m n ↔ ∃ x ∈ n.smoothNumbers, x % m = r := by
  classical
  rw [allStates, Finset.mem_filter]
  exact ⟨And.right, fun ⟨x, hx, e⟩ =>
    ⟨Finset.mem_range.mpr (e ▸ Nat.mod_lt x hm), x, hx, e⟩⟩

theorem witness {m n gap : ℕ} (hm : 1 < m) (hn : 1 < n)
    (he : ∀ {x y : ℕ}, x ∈ n.smoothNumbers → y ∈ n.smoothNumbers →
      ¬ x ≡ y + gap [MOD m]) :
    (∀ A : Finset ℕ, A ⊆ n.primesBelow → (∏ p ∈ A, p) % m ∈ allStates m n) ∧
    (∀ r ∈ allStates m n, ∀ p ∈ n.primesBelow, r*p % m ∈ allStates m n) ∧
    ∀ r ∈ allStates m n, (r+gap) % m ∉ allStates m n := by
  have hm' := Nat.zero_lt_of_lt hm
  have hp : ∀ p ∈ n.primesBelow, p ∈ n.smoothNumbers := fun p h =>
    Nat.mem_smoothNumbers_of_lt (Nat.mem_primesBelow.mp h).2.pos (Nat.mem_primesBelow.mp h).1
  refine ⟨?_, ?_, ?_⟩
  · intro A ha
    exact (allStates_mem hm').mpr ⟨_, Finset.prod_induction (s := A) (fun p => p)
      (fun x => x ∈ n.smoothNumbers) (fun _ _ => Nat.mul_mem_smoothNumbers)
      (Nat.mem_smoothNumbers_of_lt Nat.one_pos hn) (fun p h => hp p (ha h)), rfl⟩
  · intro r hr p h
    obtain ⟨x, hx, rfl⟩ := (allStates_mem hm').mp hr
    exact (allStates_mem hm').mpr ⟨_, Nat.mul_mem_smoothNumbers hx (hp _ h),
      (Nat.mod_mul_mod x p m).symm⟩
  · intro r hr hh
    obtain ⟨y, hy, rfl⟩ := (allStates_mem hm').mp hr
    obtain ⟨x, hx, h⟩ := (allStates_mem hm').mp hh
    rw [Nat.mod_add_mod] at h
    exact he hx hy h

end SmoothGap

namespace TwentyNine
open SmoothGap

def data : Data := ⟨[2, 3, 5, 7, 11, 13, 17, 19, 23, 29], 10772123,
  145229554577704192438000526954218037450038871326372549886022918571275124644799894289034578399040⟩

def test2 : Stage := ⟨2, 6, 8, 2,
  [⟨3, 1, 3, 0x62⟩,
   ⟨5, 2, 5, 0x300250⟩,
   ⟨7, 3, 4, 0x762⟩,
   ⟨11, 5, 4, 0x762⟩,
   ⟨13, 6, 5, 0x1cc4⟩,
   ⟨17, 8, 6, 0x13000490⟩,
   ⟨19, 9, 4, 0x674⟩,
   ⟨23, 11, 4, 0x674⟩,
   ⟨29, 14, 5, 0x58148⟩],
  [⟨1949, 974, 5, 0x40041⟩,
   ⟨5527, 2763, 4, 0x421⟩,
   ⟨5, 2, 5, 0x300250⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test2_ok : Stage.OK data 1 test2 := by
  unfold Stage.OK Special Rule.OK Stable Early
  decide +kernel

def test6 : Stage := ⟨3, 7, 9, 3,
  [⟨7, 1, 7, 0x80c04040404⟩,
   ⟨13, 2, 13, 0x600000402200400000000000000092080000404010⟩,
   ⟨19, 3, 13, 0x1820011800000088005100022040000000002300100⟩],
  [⟨5527, 921, 8, 0x40201008040201⟩,
   ⟨13, 2, 13, 0x600000402200400000000000000092080000404010⟩,
   ⟨19, 3, 13, 0x1820011800000088005100022040000000002300100⟩,
   ⟨31, 5, 9, 0x14a5432e5400d1003c080⟩,
   ⟨37, 6, 14, 0xe006d02d0099020001502000000000000000000000740a000⟩,
   ⟨43, 7, 8, 0xf4f4b67600c2f104⟩,
   ⟨73, 12, 10, 0x4db2600000cd23600336c5c02⟩,
   ⟨61, 10, 9, 0xdcbc7e1f1f8fc40⟩,
   ⟨109, 18, 10, 0x7a0015a4ed7a5e8005e820⟩,
   ⟨67, 11, 16, 0x606660660000000000000000000000006066606600000000606460670004⟩,
   ⟨79, 13, 10, 0x17b0017a5e97a5e8001e802⟩,
   ⟨97, 16, 11, 0x1ce39c7380000039c738e6802⟩,
   ⟨139, 23, 10, 0x1ce739c60000073dce73840⟩,
   ⟨157, 26, 10, 0x7e1f87e1f87e1f402⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test6_ok : Stage.OK data 2 test6 := by
  unfold Stage.OK Special Rule.OK Stable Early
  decide +kernel

def test12 : Stage := ⟨2, 65, 16, 2,
  [⟨13, 1, 13, 0x2000c00100040010004001000400100040010004⟩,
   ⟨5, 1, 5, 0x20c104⟩,
   ⟨17, 4, 7, 0x540560148b40⟩,
   ⟨29, 7, 10, 0x18661c00000000010661804⟩],
  [⟨1949, 487, 13, 0x400000000010000000000000100000000004001⟩,
   ⟨37, 3, 24, 0x502000000000000000000000000000000000000000000000000000d0000000000404200108800102400000000002800088200044480400100000080408080104000080c000100⟩,
   ⟨61, 5, 22, 0x4130800000000000004d80000005005800000200c028100480000094000e524000000000000091022006008000000128800130400000010830800040⟩,
   ⟨73, 6, 17, 0x18c6106190c1c91800000088604834d08a68820000000000611538138208c6180010⟩,
   ⟨97, 8, 33, 0x40020814200304987001000600000000000000000008104940000000000000000009020818000000000000000000000000000000000000000003000804a31208001000000000000000000000000000000000000000000c480001400000000000000000880401280000000000000000110081231c10000302483049040000000⟩,
   ⟨109, 9, 24, 0x208110621232111330000000000000321112519320211213000000000000511312000000000000538022230230000000000000329002631022000000000000730302400000⟩,
   ⟨157, 13, 20, 0x36a01b5b40000019594096a6000001b6361b7141b5a2193b600000007b61a386000001a7b40a79510000⟩,
   ⟨181, 15, 32, 0xc1b0016041300b40000000000000000000000000000000000000000041b40b00c1340b0000000000c1340a6081b40360000000008010096000000000000000000000000000000000000000000000000001b0037000000000c1840b60c0a403600000000041b40220c19403600004000⟩,
   ⟨193, 16, 29, 0x6b44020770201072d1008b4e880440000000e6200112b51008bc280007674402200000005bc10008000000000000000000000795000880000000000000000000000000000000000000000000000000000000003da080040000000000000000000000de880440200000⟩,
   ⟨17, 4, 7, 0x540560148b40⟩,
   ⟨229, 19, 16, 0xded3ded600005ade54ded2decece00001ede18d800005edc5e9ede16cede0040⟩,
   ⟨241, 20, 26, 0x8e456800000000000000000008164568000000000000027914a816456a27111a8984568000000000000227914800000000000000000002279148000000226914a000000223800b89e456800000089e0168000010⟩,
   ⟨277, 23, 37, 0x6801918313402c8c088000000000d00a230620000000000000000000000000000000000000000000000000000000000000000000000000068059182100000000012016460c4d00b030620000000000000000001a016460c00000000000000000000000000001801640084d0092306200000000000000000000000000000000000000000000003402c8c109a016420860000000000000000000000000000a016460c4000002000⟩,
   ⟨313, 26, 30, 0xc314c8800000000000000000000008c214cca30c51320000000000000000000000000000008c1144ca10c53220000000000000000000000230c13220000000230c533200000000000000088114cca30c53320000000000000008c314cc830813230000000000000008c314cc80000010⟩,
   ⟨349, 29, 31, 0x1a40252ab48009540000000092010d54000000000000000680092aa00000000000000000000000000000000000000000000000000000000000000d2002d54000000000000000490096aa0000000184021aaf4804b5500000000d2012554000000034804b5500000000d2012d54000000034804b5520000000⟩,
   ⟨337, 28, 25, 0x29658d34b2c68000000d2ca1a0000000000001a1963400000069650d34b2c6800000000000069658d0000001a59634c24a130000000000000000000d2cb1a69650d0000001a59630000100⟩,
   ⟨29, 7, 10, 0x18661c00000000010661804⟩,
   ⟨41, 10, 6, 0x1e5de788⟩,
   ⟨373, 31, 41, 0x2808600161340430809280000000000d010c202ca000000000000000000000000000000000000000000000000000000000000000000000000d010c2028a00000000000000000000000000000000000000000680841016534043080b2800000000000000000000000000000000000000001a021840594000000000000000000000000000000000000000000000000000000000000000000000001a0218405940000000000680861016514043080a2c00000000000000000000680861016500000000001a0218405148000000000⟩,
   ⟨397, 33, 27, 0x1049f9200000005127a48000000000000000000005127e4800000000000002893f2400000000000001449f9208937245127648a24f491449f932893f2400000000000001449f9200000000000000a24fc90000800⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test12_ok : Stage.OK data 6 test12 := by
  unfold Stage.OK Special Rule.OK Stable Early
  decide +kernel

def test24 : Stage := ⟨2, 1, 32, 2,
  [⟨17, 2, 10, 0x60210000a442209000611100⟩],
  [⟨73, 3, 68, 0x20000080000000200000000000002200080000000004000008220000400000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000400001000000000000000000000000000000000000000000000000000001000000000000010810008000040000000000000000000000000000008000100001000000000000000000000000000000000000000000000800000800000000000000000000000000000000000000000000042020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000001000080000000000000000000000000000000000008000000000000401000000000000000000000000000000000010100000000020000000000000000000004000008000040000048000000000000010000000000000000000000000000000000000000000000000000400020000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001040000000000400002000000600000000000000000004900011800000000000000000000000000000000000000000000000010000000000020408000000000000402000000000082001002001000000100000000000400000000000⟩,
   ⟨97, 4, 68, 0x200080020000020000000000000000000040000000000000921000000100041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013800000000000000000000000000000000000000000000000000000000000000000018000820000000000000000000000000000000000100000000010100800000000000000000000000000000000000000000000000000000000008000200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000a00000040000000010000100900000000000000000010000001011000000000000000000000000000000000000000000000000000000000000000000000000000004000020010004000000000000000000000000000000000000004008000010200000044800200000000000440000000020200200000000000020100000000000000000000000000120020200000000000000000000000000000000000000000000000000000200080080000020000000000000000000000000000000000000000008000290000000000000000000000000000000000000000000000000000000010000000000410000000000000000000000400480080000000000000001010000030000000000009000420400000080000004200000000000000000000000000000000000400400000000003000000000000400000⟩,
   ⟨17, 2, 10, 0x60210000a442209000611100⟩,
   ⟨193, 8, 52, 0x48020020002800000000000000000000000000200050020108000000000000000000000000000208110420010000000000000000000000000000001001401020800000000000000000000000000000000000000000803340008020000000000000040022601090020015200101100481220000112000000000000000000220008920001750000a000011030000802000000000000000914000009880000440200228000000000000000000000000000000000000000248000200109200000000000000000000000000000000000000000000000000000010600001a180000000000000000000000000000000000000000400000210198000147401080000000000000000010022010112008070400122004000442010280000000000000200000200018100003402112002010006011082000000000000000011502002080000000000020⟩,
   ⟨241, 10, 38, 0x1002740500244043a60018820618000000000000000000004069833000000000021200808344101870800000000000000000000180208c1a22019800508000000000000000000112220012224892043100000000008510a0024000000000000000000021200010c6a4900021130240001540000000002000211a440100024a0400000000044800068c19064041406010a420c000221d1024511000a421400842a2000000000384021d0026019040150000000800⟩,
   ⟨313, 13, 66, 0x404e008004c8040000000000000000000000000000000000000000000000000002000a00c8800004000000000000000008241400400440814000000000000000000000000000000000001412810210100420000000000000000020011802001000500000000000000000000000000000000000000000000000000001010001031300520000000000000000208002800200320520000000000000000000000000000000008851060408800010800003013210320408a4004008880080c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010420102013006200000000000000000000000000000000082010204c0800808a00051010000020230000000000000000000000000000000008841440480c008000000000000000000000000000000000000000000000000000082404c0440440008200412812001100500000000000000000000000000000000000000000000000000008402801200020720000000000000000000000000000000008010000008404008020443800021100600000000000000000000000000000000000240000400c4c80c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002844300222010012080142008044801c008450802230020220000000000000000000000000000000008a410c0000c4800000000000000020000⟩,
   ⟨337, 14, 89, 0x80000002c0402004450000000000000000000000000221010800800a00011140000000000000000000000040080400080802020040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200420884005000040008a0000000000000000000000000402200000403010022000000000000000000000000a8012000000180100108000000000000000000000000000000000000000000000000022001082030120021010000000000000000000000010020440200240282000410000000000000000000000000000000000000000000000000000000000000000000040a0404008040282000010000000000000000000000000000000000000000000000000000000000000000000100810402000c0400084040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008040a0200410014004200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008002080400500c04008820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002804020010412004000202000000000000000000000008815200801010050010000400094440002000800044500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040021004008000000000058a010220104040141040000000000000000000000000020012880400580404100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002205022000400014100002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012008400100500000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054029004208240000000040000000000000000000000000000000000000000000000000000000000000000000500a040000804000008004000000000000000000000000000000000000000000000000000000000000000000050081004000240402004410000000000000000000000150201100020101008200100000000000000080000000⟩,
   ⟨41, 5, 15, 0x14830000150a0001003890354030000000000000008c0054121840008⟩,
   ⟨89, 11, 14, 0x5b0b6d000034d2cb48000db43682000265000000005a4c010⟩,
   ⟨113, 14, 12, 0xa5e000b5e257000b1e000b5ea5eb5eb5c100⟩,
   ⟨137, 17, 22, 0x2a5408000002a4448000002a544800000000000a9512000000a95020000002951200000000000000000a95130000000000022500800002⟩,
   ⟨257, 32, 13, 0x1ada96d00035b4000d6d6b68001ad8d6d0003596002⟩,
   ⟨233, 29, 14, 0xe4cbd32f4cbd330003d320000000f4cbd320000000f4ca000⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test24_ok : Stage.OK data 12 test24 := by
  unfold Stage.OK Special Rule.OK Stable Early
  decide +kernel

def test48 : Stage := ⟨2, 17, 64, 2,
  [⟨17, 1, 17, 0x80002000080002000080002000080002000080002000080003000040001000040001000⟩],
  [⟨97, 2, 97, 0x1000000010000000000001000000000000001080000004000000000000000080000000400000000000000000000000000000000000000000000000000000080002000000000000000000000000000000040000080000000000000000000030000000000000000000000000000000000000000000000000000000000400004000040000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000800000000000000000000000000000000000000000000000000000020008000000000000000000000000000000000000000000000000000000000000000000000000000000000100200000000000000000000000000000000000000020000000000000010000000010000000000000002000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000000000000000000000000840000000000000000100000000000020000004000000000000000000000080000000000000000000000000080000000000000000000041400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000100000000800000000000004000000000000000000000000000000000000000000000000000008800000000000000000000000000000000100002000001000000040000000000000000000000000000000804000000000000000000000000000000000000000000000000000000000000000000000010200000000000000000100000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000800000000000000000000000000100000020000000000000000000000000000000000000000100000000200400000000010000000000000000000000000000020010000000000000000000000000000000000000000000000000000000000000000000000000000000010000004000000000000000000000000000000000000000002000000200000000000000000020002000000000000000000000000000000000000000020000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000020000000000000000000000000010000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000010000000200000000000020000000000000000000000000000000000000004000010000000000008000000000000000000800000000000000000000000000000000000002020000000000000000000000000000000000000000040000000000010000000000080000000000000800000000000100000000040001000000800000000000000000000000000000000200000000⟩,
   ⟨193, 4, 152, 0x40400001000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000010000000202000000000000000000000000000000000000000000000000000000000000c00040000000002000000000010000003000000000080000000000000000000000000002000000040000020010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000010000000000000800000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080008000000000000000000000000081000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000020000000000000000000100000024000000000000000000000080000000000000100000000000000002200000080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104000000100000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000040000000001840000000010000001000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100020000000000000000000001000000020001000000001000000000000000004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000800200000000000000000000000002000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000008002000000000000000000000001000400000080020000000000000000000100000000000040800000000000000000000000000000000000000000000000000000000000000000000000000000000404000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000100200100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000200002020000000000000000000000000000250000002000000000000000000000008000400000200008000000000000000000000000000000000000000200000000200000000000000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000100020000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000001000000200000000000000010000000000000000000000000000000000000000000000000000000000010000000000801000000100000000000000000000000000200100020100000000000000000000000000080082100000000000000000000000000000000000000000000000000000000000000000000800200000020400000000000000000000000000000000000000000000000000000000000000000020050000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000002010080000080000000000100000000000000800001000004000001000000000000000000010002000000000000000000000000000000000000000000080000000000000020000008000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001002420000000000440000000000000000000000100000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040010000003000000000000000000000000000000000000000000000000000000000000040000004000000a04000000000000000000000080000000810000000800000000000000000000080002020000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000002200000004000000000000000000000000000000000000000000000000000000000000000000000001c00000000000400000000000000000000000000000000000000000020000000000000000000000020000000140000000000000200000000000000000401001000000000000002000000000000001000020000002000000000000000000000000000000000000000800080000000000000000000400000000000800000400000000000000000000000000000000⟩,
   ⟨241, 5, 183, 0x10000000000100000000000000000000080200000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000040000000002000000000000000000000004004020000000000000000000000000000000000680000000000000000000000020000000000000000001000004800040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000020000400000000000000000008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000005000000000000008000000000200004000001000000000000000000000000008000000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000004002040000000040000000000000000000000000000000000000000000000000000002000000000020000000100000000000040000000000000000000000000000000000000000000000000000000000000000000000400000004000000000002440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000000000002002000200000001000000000000000200000000000210400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000200000000000000000000000000000080011000000000000000000000000000000000000000000000000110000000000008000000000000000000000000000000200000000000000000000000000000000000000000000000000000600000000000000000020000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000180000040000000000000000000000000000400000000000010000040000100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001100000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000010000000000000040020000000400000200000000000140000000000000000000000000000010000000000000000000000004000002028000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000100000000000000000004100000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008820040000040000000000000000100000000020000020000800000000800000000000000000000000000000000000000000000000008000000000000000000000000000208000000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000800000000005000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400040000000008000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000080014080000000000000000008000000000000000000020008002000400000008000000000000000000000200000000006200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000004000008000002800000000000000010000200000000000000001000000400040000000000000000000000000000000000000000000000000000000000400000000000000020200040000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000010001200000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000002201000104000000000000000000000000000000000000000000000000000000000000040000000000000000200000110008000000000000000000000000000000000000000000000000000000008000000002000000000400008000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000440002000000000000000000000000000000000000000000000000000000000000000000000000020000000000010000800000000000000000000000000010000000000002008000002000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000580100000000000000000000000000000000000900202000800080000000000000000000000000000800004000000204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000810800000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000000000000000000000000000000880000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000200000003000000000000000000008000000000000000000000000000000000000000000000000000000010008000000000000200000400000000000000000000080000000000000000000000000000000000000a22000080000000000000000000000000000000000000000100000⟩,
   ⟨337, 7, 131, 0x100000000000000003000120011000000000420000004100080000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001041000000000008000400000002040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000808041080000100800000000000000003080200000800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000200000000300000010840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000001020080400000000200040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000200000410010040000000002004000000000040000c008002000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000010000100000102000002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010010040001000000000000001010200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400080a0200000080000006010800000010002000000000001000000000000000000000000000000000000000000000000000000000000000000800000000080008080000001000020000010000000000008100200020000081000000000000020021004002804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020080000500000020000200000000000000000000000000000000000000040801000400000000400000000002001000100000001000000800010000118000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000420000040020000002020000000000000080010004018000008080080000000800801000000004080010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400008800410008000000100000000100000000020420002000200000000000000000000000000000000000000000000000000000000000000000000000000000000000004400010200400080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000200022000200000000000000000000000000000000000000000000000000000000808080000c004040000000000000000000000000000000000000001000000000100000020010000080051000000208000020000200000000100000000000000000000000000000000000000000000000000800040000c1400020000000000000000000100000500a02000020000000000000000000000000000000000000100400400020010000040000000000008000020000000800000180008010000000000000000000000000000000000010000000100200000000400400200000800000000000000000000000000000000040000008000000010000000000004022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000020004000000000000402010040000000000000000000000000000000000000000000000000000000000000000000004000000040000900040000020000000000000400000001002000000002030000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000010200000000a0000004000000201000040100000010000410000000008000004000000040004000400c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008008200000000000000000900000000180000400000000000022010008021000000000000000000000000000000000000020000040000000020100000000400001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000082000000020004000108000000080000000001000002000820028000000100000000000100000a0008040000200000000000000000000000000000⟩,
   ⟨433, 9, 166, 0x100200000100044000000000800000001008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000800040000000080900000000000000010200400000000088000000000004000400008000800810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018001003000000000020002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100040000000402100220000000000004000040000000000000000000000000000000000000000000000000000010000000000100010020003002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000080010010100008020100000020000000002002000208000008000020008010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000100200080000000000805800000000000000000000000000000000000000000000000000000000000000000406000000008004c000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000200000020040008000000000c0000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000800000000200000000000010005408002000000000000408040000004000000c00010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010004000008000001000100004000002040000000000000000000000000000000000000000000000000000102000800040a000001000000000000200040000004002000000400000008400000000400004080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200010000200000004280000100000800000000000000000000000000000000000000000000000000002400000000000000040008001020000808000100000000000000000000000000000000000000000000060000000040010020040484000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002008000000900010001000000102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200180000a0000001004000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000080801a02000000000000021008000001102000000200004000005000080000000000000000000000000000000000000000000000000000020010000020004020000800000000808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004004088000000400000000400000000000080120010010020090000000000010000000000100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400000000000a004088001008000000000000001004400000000000000000000000020000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000002000a030000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100200100040800020100000800100000000000000000000000000000000000000000000000000000000060000000008810000001002000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000400000000001000004010805000000000000000000000000000000000000000000000040000080000000200060040000200000100800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000400000000400400000000040081010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000404040080808000000c0000000400000000000008100000000210020050400000000000000000000000000000000000000000000000000000000000000000000000000000000000800000008802000002000000c00000000000009000000100000808000008001200000000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080040080000000000002000000202000200040000000000000000000000000000000000000000000000001000000000100110002001000020002000400000004000004000000000080404000004018010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400008002000100000200000002000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080004040020020010000020000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000800002000000000008001012024000000000000000000000000000000000000000000000010000408000000028000000000000210002000200000000000000000000000000000000000000000000000000000000010000003000100a00000020002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000600088000800000000000000000060000000040000000200000200020040010000004400001000000000000000000000000100000000000000000⟩,
   ⟨577, 12, 116, 0x4050000081c004000801080000000000000000000000000000000000010000024001024602000100008008000000000000000000000000000000000000421003000100340001022000000000000000000000000000000000000000000000000000000000000000000400000410202300000210000040000080404000000108012a00000000000000000000000000000001011042000000000004010800000a0000000000000000000000000000010044020020420400000000010002000000000000000000000000000000001002000103008104000008000800000400030800400080108000a020000000000000000000000000000000000000000000000000000000000000420202018300000404000088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004054400080004080080400010008000000000000000000000000000000000000000000000000000000000005200000000004281082000000220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100040001001000000340108010000000000000000000000000000000101000200108006000800080100080000000000000000000000000000000012000000c00503080008002800010020002808002000005010002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400440000082000104000008800a100024000b102040000000100a000101100000200041000800080820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005014400001800082002000012000010044002000002800401000180000000000000000000000000000000004300024000400108082000080800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140120000a080020000010800000a04000004090010480000101010808002000000204041000a0000002000000040240000302000024000081000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400a002401002b20000000000000000000000000000000420000002002000900040000a920010040040210000020a040008000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100020240a04041010000080002000004440000101000004000001000a002000000000001010210000800010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000420002408800100108000001200000200000000023400000100000000000000000000000000000000100042021000008b001000000300000000000000000000000000000001414200001001060000000000820200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101420000a0400400080000000002000000000000000000000000000000000000000000000000000000000000000000210800208002000008920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400020140400102200000210000000000000000000000000000000000000000000000000000000000000111002008003020004000000080a040004000018100820001010009200000000000000000000000000000000300000020c2010a000000080300000000000000000000000000000000010240002000420a00000101802000000000000000000000000000000011020040100000080805000020200020000020000008a00140108a02000000000000000000000000000000000000000000000000000000000000100000400000000a000001008b200000000000000000000000000000004044020081000601040000010002000000000000000000000000000000005200000100040004010801000800000000000000000020000000000⟩,
   ⟨673, 14, 135, 0x212000100002080001000000040101200606000020002000000a0000000800402000000000000000000000000000000000004018800090009040004000000000080100803000000001000200510000114000004000000000000000000000000000000000000000000000000000000000000000000008111000000001020402800000801000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005900080880400000002090200000080101b000001020000000508000001200030020000000000000000000000000000000000000000000000000000000000000000000081008001000010210000100001200881102002100200000042901000011302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021001000000242000000412100200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002008100a0000260006402000000000000000000000000000000000000000000010000001284090001180100080003010010081028000110000000220000000000000000000000000000000000000000000000000000000000000000000000000001800000000001284080000180008121a02000112000020040000040010000020000000000000000000000000000000000000000000000000000000000000000000001008001080001000280010000900090080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400020000204810080000222044600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000009000800002408020000000010000000000000000000000000000000000000000000000000000000000000000000000091010000100000200000102080210080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808804000016040800011000800a000000000000000000000000000000000024000002000000080000040020000000220080c420002008201020000000000000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000801881100008100000000000801000820000000000000000000000000000000000004020100010004008000000020044220000040008c80040902004000004000000400000000000000000000000000000000000001100222000000000000040314212002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040200044000204800000000000040204c24880020002000000000001000100044900000000000000000000000000000000001920100900000000040010000020200004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102000320000020000110000030000014000000000000000000000000000000000000000000000000000000000000000000000011001010009040000000000021100810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080400400008000410000048500c804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001108000802080000000400002301200000000000000000000000000000000000000000000000000000000000000000000000000850000001000800002011001808101211008020800002d0000000020011000000000000000000000000000000000000000000000000000000000000000000000000009801110000100000880001800080820100110230080000010010040004000120000000000000000000000000000000000064008000000008000410081000500080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100800800401001484810008000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085800400000400010209001100001202200802000020010000041320000004000000000000000000000000000000000000000000000000000000000000000000004008004010400000080000200021008810001200020081200080c000001000020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002804020012300020100000000000000000000000000000000000000000000000000000000000000000000090110001800000200060000080800000a0800000a02000028040010040000001120000000000000000000000000000000000004800000800000808034400000800400800009080000001020084010001000010010000000000000008000000000000000000⟩,
   ⟨769, 16, 201, 0x200800200000001022010004000000002000004800008a0000000000000000000000000000000000000000000000000000010008020400020014001840000084000000000002000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000008002c000000044008000008800000801100000001a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000620000000000400000080000008200000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080000006000000020040200080020000204800090000010000000000000000000000000000000000000000000000000000800000008c0000080000000000000000021c10000000003410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400011400000000004800000000000004408008000081400002008118000000001220000040000000020040000000040020000001000000080001040000210000020400080000000420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002008110008000000200000040000000002000000080488000200041808000000208010800001000000800080000401400000000000000000000000000000000000000000000000000002008004040000002000000020008002000064000000010008c04040020009000000001002000002000000280010000000204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000080001160000200080020000000000000250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000080009000000000000000c1000020000207000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808200808001002010000021000000040000008004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000020000000040010000008800010480000000000910000000000000000000000000000000000000000000000000001404002000000001004020810000201000018004000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000010900008000100200004200000028201000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200040003200101000200482000000000000040000100008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000406000100200004140000044000082000000100000880000000000000000000000000000000000000000000000000000000000040004000008012000001008000001020000000007010000000800020000100820000000040010080140100001308080800000120000000020400000000000004440800801001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400002000a00001001020000000200000428000004000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040008080648020000004000000000000000009100000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800001020000000a205020000000000010000009000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080800000100000200800400000004000001000000101005880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400002000200801001000c00000000000000000000800040e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008020200020000100090400000000000081100020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800100060000000020042000000000001448200101004000000202800a000080050020000000000000020040040080040000000040408000400088000800011000001000080000402400000000000000000000000000000000000000000000000000002000000060400000008000c0000000000086448000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504200001000024140000800000004400200000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100080000000040000000000100000010880100100000338000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000c0000000004003800010000001040104000000010800000000000000000000000000000000000000000000000000000000000890000000010040000000000002820400000806cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000008080000020000001840000800000040100012020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00001000000000000011000000110800210000002004010200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0000080000010000001000021d000802400024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010002084000020004081000000004000020804000020090008080010012000000080000000000400000400020090000c00000000000000000000000000000000000000000000000000000802000404c00000000000300000010000004020800004000100000000040802004010409000000080000040114000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800001010800404000000408002000800000020800000000000000000020c0002001000a04000088400000010400200000002000001040401010000001c00008402000000088000000010000002000000000000000000000000000000000000000000000⟩,
   ⟨113, 7, 45, 0x11001100800200000000000540040400420000000000010020504010000000000000000000000000000000000000000000000020008024081000000000002a1000810000000000000000000000000000000000000000000000000008054400080000000000010281040008800000000000008150080200000000000010080450040000000000000100044001000000000000050000142008000000000000000000000000010a0040050000000000000000000000000000000000000000000000000000000000000000000100a010001200000000000000000000000020420a0000400000000000200022200118000000000002100028005000000100000⟩,
   ⟨257, 16, 22, 0x7d16d2f6826cd96d3368a6f126d3c6d94000003f481274b4d0000005da65292514000002b2d14bc208800000f8825ab6d24000003f2d3051028c00002⟩,
   ⟨353, 22, 43, 0x101290d142800000000000000000000000000000001161090d112000000000000584a4245400b090840a940000000000000000000000000000000000000000001161000d15200000000000000000000008300480089600000000002280500a2a50000000000000000000001160200d052800000000000000000000000000000000000000000022c20208025440424244420000000000114109051528000000000000000000000000000000011612805142000000000004184240454a00000000000161290d042800000000000000000000089094848a8400000000002040521a0a500008000000⟩,
   ⟨401, 25, 36, 0x146788a16000000000046718a1a000000000000000000000000000146790a1614639881600000000000000000014639821e146398a0e146598a16146608a1e000000000000000000100798a1e144798a1c000000000000000000000000000144798a1a000000000146798216000000000000000000000000000000000000142798a1c10679821f046580816146698a0e000000004⟩,
   ⟨449, 28, 36, 0x9255703a00000000008255703a000000000a9251303a00000000000000000088245503a000000000000000000a9255703a000000000000000000a9215303a000000000a8251303a000000000a1245703a000000000a9254303a000000000a1204300ba8255701aa9255703a000000000000000000000000000000000000000000000000000000a92551028a9255301aa9255703a000000000a92557018000004000⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem test48_ok : Stage.OK data 24 test48 := by
  unfold Stage.OK Special Rule.OK Stable Early
  decide +kernel

def stages : List Stage := [test2, test6, test12, test24, test48]

theorem certified : valid data 1 stages :=
  ⟨test2_ok, test6_ok, test12_ok, test24_ok, test48_ok, trivial⟩

theorem full : data.ps.toFinset = Nat.primesBelow 30 := by decide +kernel

theorem allowed : ∀ p ∈ data.ps, p ∣ data.base ∧ ¬p ∣ data.gap := by decide +kernel

end TwentyNine

namespace TwentyNine
open SmoothGap

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case00 : tree data stages [5, 7, 11, 13, 17, 19, 23, 29] [] [] 1 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case01 : tree data stages [5, 7, 11, 13, 17, 19, 23, 29] [3] [] 3 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case02 : tree data stages [5, 7, 11, 13, 17, 19, 23, 29] [] [3] 1 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case100 : tree data stages [7, 11, 13, 17, 19, 23, 29] [2] [] 2 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case101 : tree data stages [7, 11, 13, 17, 19, 23, 29] [5, 2] [] 10 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case102 : tree data stages [7, 11, 13, 17, 19, 23, 29] [2] [5] 2 5 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1100 : tree data stages [11, 13, 17, 19, 23, 29] [3, 2] [] 6 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1101 : tree data stages [11, 13, 17, 19, 23, 29] [7, 3, 2] [] 42 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1102 : tree data stages [11, 13, 17, 19, 23, 29] [3, 2] [7] 6 7 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1110 : tree data stages [11, 13, 17, 19, 23, 29] [5, 3, 2] [] 30 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11110 : tree data stages [13, 17, 19, 23, 29] [7, 5, 3, 2] [] 210 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11111 : tree data stages [13, 17, 19, 23, 29] [11, 7, 5, 3, 2] [] 2310 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case111120 : tree data stages [17, 19, 23, 29] [7, 5, 3, 2] [11] 210 11 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case111121 : tree data stages [17, 19, 23, 29] [13, 7, 5, 3, 2] [11] 2730 11 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case111122 : tree data stages [17, 19, 23, 29] [7, 5, 3, 2] [13, 11] 210 143 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11120 : tree data stages [13, 17, 19, 23, 29] [5, 3, 2] [7] 30 7 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case111210 : tree data stages [17, 19, 23, 29] [11, 5, 3, 2] [7] 330 7 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case111211 : tree data stages [17, 19, 23, 29] [13, 11, 5, 3, 2] [7] 4290 7 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case111212 : tree data stages [17, 19, 23, 29] [11, 5, 3, 2] [13, 7] 330 91 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case111220 : tree data stages [17, 19, 23, 29] [5, 3, 2] [11, 7] 30 77 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case111221 : tree data stages [17, 19, 23, 29] [13, 5, 3, 2] [11, 7] 390 77 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case111222 : tree data stages [17, 19, 23, 29] [5, 3, 2] [13, 11, 7] 30 1001 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1120 : tree data stages [11, 13, 17, 19, 23, 29] [3, 2] [5] 6 5 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11210 : tree data stages [13, 17, 19, 23, 29] [7, 3, 2] [5] 42 5 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11211 : tree data stages [13, 17, 19, 23, 29] [11, 7, 3, 2] [5] 462 5 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11212 : tree data stages [13, 17, 19, 23, 29] [7, 3, 2] [11, 5] 42 55 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11220 : tree data stages [13, 17, 19, 23, 29] [3, 2] [7, 5] 6 35 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case112210 : tree data stages [17, 19, 23, 29] [11, 3, 2] [7, 5] 66 35 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case112211 : tree data stages [17, 19, 23, 29] [13, 11, 3, 2] [7, 5] 858 35 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case112212 : tree data stages [17, 19, 23, 29] [11, 3, 2] [13, 7, 5] 66 455 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case11222 : tree data stages [13, 17, 19, 23, 29] [3, 2] [11, 7, 5] 6 385 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1200 : tree data stages [11, 13, 17, 19, 23, 29] [2] [3] 2 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1201 : tree data stages [11, 13, 17, 19, 23, 29] [7, 2] [3] 14 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1202 : tree data stages [11, 13, 17, 19, 23, 29] [2] [7, 3] 2 21 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1210 : tree data stages [11, 13, 17, 19, 23, 29] [5, 2] [3] 10 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12110 : tree data stages [13, 17, 19, 23, 29] [7, 5, 2] [3] 70 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case121110 : tree data stages [17, 19, 23, 29] [11, 7, 5, 2] [3] 770 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case121111 : tree data stages [17, 19, 23, 29] [13, 11, 7, 5, 2] [3] 10010 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case121112 : tree data stages [17, 19, 23, 29] [11, 7, 5, 2] [13, 3] 770 39 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case121120 : tree data stages [17, 19, 23, 29] [7, 5, 2] [11, 3] 70 33 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case121121 : tree data stages [17, 19, 23, 29] [13, 7, 5, 2] [11, 3] 910 33 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case121122 : tree data stages [17, 19, 23, 29] [7, 5, 2] [13, 11, 3] 70 429 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12120 : tree data stages [13, 17, 19, 23, 29] [5, 2] [7, 3] 10 21 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12121 : tree data stages [13, 17, 19, 23, 29] [11, 5, 2] [7, 3] 110 21 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12122 : tree data stages [13, 17, 19, 23, 29] [5, 2] [11, 7, 3] 10 231 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12200 : tree data stages [13, 17, 19, 23, 29] [2] [5, 3] 2 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12201 : tree data stages [13, 17, 19, 23, 29] [11, 2] [5, 3] 22 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12202 : tree data stages [13, 17, 19, 23, 29] [2] [11, 5, 3] 2 165 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12210 : tree data stages [13, 17, 19, 23, 29] [7, 2] [5, 3] 14 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case122110 : tree data stages [17, 19, 23, 29] [11, 7, 2] [5, 3] 154 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1221110 : tree data stages [19, 23, 29] [13, 11, 7, 2] [5, 3] 2002 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1221111 : tree data stages [19, 23, 29] [17, 13, 11, 7, 2] [5, 3] 34034 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case1221112 : tree data stages [19, 23, 29] [13, 11, 7, 2] [17, 5, 3] 2002 255 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case122112 : tree data stages [17, 19, 23, 29] [11, 7, 2] [13, 5, 3] 154 195 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case122120 : tree data stages [17, 19, 23, 29] [7, 2] [11, 5, 3] 14 165 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case122121 : tree data stages [17, 19, 23, 29] [13, 7, 2] [11, 5, 3] 182 165 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case122122 : tree data stages [17, 19, 23, 29] [7, 2] [13, 11, 5, 3] 14 2145 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12220 : tree data stages [13, 17, 19, 23, 29] [2] [7, 5, 3] 2 105 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case12221 : tree data stages [13, 17, 19, 23, 29] [11, 2] [7, 5, 3] 22 105 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case122220 : tree data stages [17, 19, 23, 29] [2] [11, 7, 5, 3] 2 1155 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case122221 : tree data stages [17, 19, 23, 29] [13, 2] [11, 7, 5, 3] 26 1155 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case122222 : tree data stages [17, 19, 23, 29] [2] [13, 11, 7, 5, 3] 2 15015 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case200 : tree data stages [7, 11, 13, 17, 19, 23, 29] [] [2] 1 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case201 : tree data stages [7, 11, 13, 17, 19, 23, 29] [5] [2] 5 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case202 : tree data stages [7, 11, 13, 17, 19, 23, 29] [] [5, 2] 1 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2100 : tree data stages [11, 13, 17, 19, 23, 29] [3] [2] 3 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2101 : tree data stages [11, 13, 17, 19, 23, 29] [7, 3] [2] 21 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2102 : tree data stages [11, 13, 17, 19, 23, 29] [3] [7, 2] 3 14 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2110 : tree data stages [11, 13, 17, 19, 23, 29] [5, 3] [2] 15 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21110 : tree data stages [13, 17, 19, 23, 29] [7, 5, 3] [2] 105 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21111 : tree data stages [13, 17, 19, 23, 29] [11, 7, 5, 3] [2] 1155 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211120 : tree data stages [17, 19, 23, 29] [7, 5, 3] [11, 2] 105 22 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211121 : tree data stages [17, 19, 23, 29] [13, 7, 5, 3] [11, 2] 1365 22 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211122 : tree data stages [17, 19, 23, 29] [7, 5, 3] [13, 11, 2] 105 286 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21120 : tree data stages [13, 17, 19, 23, 29] [5, 3] [7, 2] 15 14 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211210 : tree data stages [17, 19, 23, 29] [11, 5, 3] [7, 2] 165 14 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211211 : tree data stages [17, 19, 23, 29] [13, 11, 5, 3] [7, 2] 2145 14 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case211212 : tree data stages [17, 19, 23, 29] [11, 5, 3] [13, 7, 2] 165 182 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21122 : tree data stages [13, 17, 19, 23, 29] [5, 3] [11, 7, 2] 15 154 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2120 : tree data stages [11, 13, 17, 19, 23, 29] [3] [5, 2] 3 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21210 : tree data stages [13, 17, 19, 23, 29] [7, 3] [5, 2] 21 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21211 : tree data stages [13, 17, 19, 23, 29] [11, 7, 3] [5, 2] 231 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212120 : tree data stages [17, 19, 23, 29] [7, 3] [11, 5, 2] 21 110 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212121 : tree data stages [17, 19, 23, 29] [13, 7, 3] [11, 5, 2] 273 110 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212122 : tree data stages [17, 19, 23, 29] [7, 3] [13, 11, 5, 2] 21 1430 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21220 : tree data stages [13, 17, 19, 23, 29] [3] [7, 5, 2] 3 70 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212210 : tree data stages [17, 19, 23, 29] [11, 3] [7, 5, 2] 33 70 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212211 : tree data stages [17, 19, 23, 29] [13, 11, 3] [7, 5, 2] 429 70 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case212212 : tree data stages [17, 19, 23, 29] [11, 3] [13, 7, 5, 2] 33 910 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case21222 : tree data stages [13, 17, 19, 23, 29] [3] [11, 7, 5, 2] 3 770 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2200 : tree data stages [11, 13, 17, 19, 23, 29] [] [3, 2] 1 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2201 : tree data stages [11, 13, 17, 19, 23, 29] [7] [3, 2] 7 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2202 : tree data stages [11, 13, 17, 19, 23, 29] [] [7, 3, 2] 1 42 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22100 : tree data stages [13, 17, 19, 23, 29] [5] [3, 2] 5 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22101 : tree data stages [13, 17, 19, 23, 29] [11, 5] [3, 2] 55 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22102 : tree data stages [13, 17, 19, 23, 29] [5] [11, 3, 2] 5 66 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22110 : tree data stages [13, 17, 19, 23, 29] [7, 5] [3, 2] 35 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221110 : tree data stages [17, 19, 23, 29] [11, 7, 5] [3, 2] 385 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221111 : tree data stages [17, 19, 23, 29] [13, 11, 7, 5] [3, 2] 5005 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221112 : tree data stages [17, 19, 23, 29] [11, 7, 5] [13, 3, 2] 385 78 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221120 : tree data stages [17, 19, 23, 29] [7, 5] [11, 3, 2] 35 66 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221121 : tree data stages [17, 19, 23, 29] [13, 7, 5] [11, 3, 2] 455 66 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case221122 : tree data stages [17, 19, 23, 29] [7, 5] [13, 11, 3, 2] 35 858 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22120 : tree data stages [13, 17, 19, 23, 29] [5] [7, 3, 2] 5 42 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22121 : tree data stages [13, 17, 19, 23, 29] [11, 5] [7, 3, 2] 55 42 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22122 : tree data stages [13, 17, 19, 23, 29] [5] [11, 7, 3, 2] 5 462 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2220 : tree data stages [11, 13, 17, 19, 23, 29] [] [5, 3, 2] 1 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22210 : tree data stages [13, 17, 19, 23, 29] [7] [5, 3, 2] 7 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222110 : tree data stages [17, 19, 23, 29] [11, 7] [5, 3, 2] 77 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2221110 : tree data stages [19, 23, 29] [13, 11, 7] [5, 3, 2] 1001 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2221111 : tree data stages [19, 23, 29] [17, 13, 11, 7] [5, 3, 2] 17017 30 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2221112 : tree data stages [19, 23, 29] [13, 11, 7] [17, 5, 3, 2] 1001 510 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222112 : tree data stages [17, 19, 23, 29] [11, 7] [13, 5, 3, 2] 77 390 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222120 : tree data stages [17, 19, 23, 29] [7] [11, 5, 3, 2] 7 330 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2221210 : tree data stages [19, 23, 29] [13, 7] [11, 5, 3, 2] 91 330 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22212110 : tree data stages [23, 29] [17, 13, 7] [11, 5, 3, 2] 1547 330 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22212111 : tree data stages [23, 29] [19, 17, 13, 7] [11, 5, 3, 2] 29393 330 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22212112 : tree data stages [23, 29] [17, 13, 7] [19, 11, 5, 3, 2] 1547 6270 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2221212 : tree data stages [19, 23, 29] [13, 7] [17, 11, 5, 3, 2] 91 5610 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222122 : tree data stages [17, 19, 23, 29] [7] [13, 11, 5, 3, 2] 7 4290 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case22220 : tree data stages [13, 17, 19, 23, 29] [] [7, 5, 3, 2] 1 210 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222210 : tree data stages [17, 19, 23, 29] [11] [7, 5, 3, 2] 11 210 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222211 : tree data stages [17, 19, 23, 29] [13, 11] [7, 5, 3, 2] 143 210 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222212 : tree data stages [17, 19, 23, 29] [11] [13, 7, 5, 3, 2] 11 2730 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222220 : tree data stages [17, 19, 23, 29] [] [11, 7, 5, 3, 2] 1 2310 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case222221 : tree data stages [17, 19, 23, 29] [13] [11, 7, 5, 3, 2] 13 2310 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2222220 : tree data stages [19, 23, 29] [] [13, 11, 7, 5, 3, 2] 1 30030 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2222221 : tree data stages [19, 23, 29] [17] [13, 11, 7, 5, 3, 2] 17 30030 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem case2222222 : tree data stages [19, 23, 29] [] [17, 13, 11, 7, 5, 3, 2] 1 510510 = true := by decide +kernel

theorem case0 : tree data stages [3, 5, 7, 11, 13, 17, 19, 23, 29] [] [] 1 1 = true := 
  branch case00 case01 case02

theorem case10 : tree data stages [5, 7, 11, 13, 17, 19, 23, 29] [2] [] 2 1 = true := 
  branch case100 case101 case102

theorem case110 : tree data stages [7, 11, 13, 17, 19, 23, 29] [3, 2] [] 6 1 = true := 
  branch case1100 case1101 case1102

theorem case11112 : tree data stages [13, 17, 19, 23, 29] [7, 5, 3, 2] [11] 210 11 = true := 
  branch case111120 case111121 case111122

theorem case1111 : tree data stages [11, 13, 17, 19, 23, 29] [7, 5, 3, 2] [] 210 1 = true := 
  branch case11110 case11111 case11112

theorem case11121 : tree data stages [13, 17, 19, 23, 29] [11, 5, 3, 2] [7] 330 7 = true := 
  branch case111210 case111211 case111212

theorem case11122 : tree data stages [13, 17, 19, 23, 29] [5, 3, 2] [11, 7] 30 77 = true := 
  branch case111220 case111221 case111222

theorem case1112 : tree data stages [11, 13, 17, 19, 23, 29] [5, 3, 2] [7] 30 7 = true := 
  branch case11120 case11121 case11122

theorem case111 : tree data stages [7, 11, 13, 17, 19, 23, 29] [5, 3, 2] [] 30 1 = true := 
  branch case1110 case1111 case1112

theorem case1121 : tree data stages [11, 13, 17, 19, 23, 29] [7, 3, 2] [5] 42 5 = true := 
  branch case11210 case11211 case11212

theorem case11221 : tree data stages [13, 17, 19, 23, 29] [11, 3, 2] [7, 5] 66 35 = true := 
  branch case112210 case112211 case112212

theorem case1122 : tree data stages [11, 13, 17, 19, 23, 29] [3, 2] [7, 5] 6 35 = true := 
  branch case11220 case11221 case11222

theorem case112 : tree data stages [7, 11, 13, 17, 19, 23, 29] [3, 2] [5] 6 5 = true := 
  branch case1120 case1121 case1122

theorem case11 : tree data stages [5, 7, 11, 13, 17, 19, 23, 29] [3, 2] [] 6 1 = true := 
  branch case110 case111 case112

theorem case120 : tree data stages [7, 11, 13, 17, 19, 23, 29] [2] [3] 2 3 = true := 
  branch case1200 case1201 case1202

theorem case12111 : tree data stages [13, 17, 19, 23, 29] [11, 7, 5, 2] [3] 770 3 = true := 
  branch case121110 case121111 case121112

theorem case12112 : tree data stages [13, 17, 19, 23, 29] [7, 5, 2] [11, 3] 70 33 = true := 
  branch case121120 case121121 case121122

theorem case1211 : tree data stages [11, 13, 17, 19, 23, 29] [7, 5, 2] [3] 70 3 = true := 
  branch case12110 case12111 case12112

theorem case1212 : tree data stages [11, 13, 17, 19, 23, 29] [5, 2] [7, 3] 10 21 = true := 
  branch case12120 case12121 case12122

theorem case121 : tree data stages [7, 11, 13, 17, 19, 23, 29] [5, 2] [3] 10 3 = true := 
  branch case1210 case1211 case1212

theorem case1220 : tree data stages [11, 13, 17, 19, 23, 29] [2] [5, 3] 2 15 = true := 
  branch case12200 case12201 case12202

theorem case122111 : tree data stages [17, 19, 23, 29] [13, 11, 7, 2] [5, 3] 2002 15 = true := 
  branch case1221110 case1221111 case1221112

theorem case12211 : tree data stages [13, 17, 19, 23, 29] [11, 7, 2] [5, 3] 154 15 = true := 
  branch case122110 case122111 case122112

theorem case12212 : tree data stages [13, 17, 19, 23, 29] [7, 2] [11, 5, 3] 14 165 = true := 
  branch case122120 case122121 case122122

theorem case1221 : tree data stages [11, 13, 17, 19, 23, 29] [7, 2] [5, 3] 14 15 = true := 
  branch case12210 case12211 case12212

theorem case12222 : tree data stages [13, 17, 19, 23, 29] [2] [11, 7, 5, 3] 2 1155 = true := 
  branch case122220 case122221 case122222

theorem case1222 : tree data stages [11, 13, 17, 19, 23, 29] [2] [7, 5, 3] 2 105 = true := 
  branch case12220 case12221 case12222

theorem case122 : tree data stages [7, 11, 13, 17, 19, 23, 29] [2] [5, 3] 2 15 = true := 
  branch case1220 case1221 case1222

theorem case12 : tree data stages [5, 7, 11, 13, 17, 19, 23, 29] [2] [3] 2 3 = true := 
  branch case120 case121 case122

theorem case1 : tree data stages [3, 5, 7, 11, 13, 17, 19, 23, 29] [2] [] 2 1 = true := 
  branch case10 case11 case12

theorem case20 : tree data stages [5, 7, 11, 13, 17, 19, 23, 29] [] [2] 1 2 = true := 
  branch case200 case201 case202

theorem case210 : tree data stages [7, 11, 13, 17, 19, 23, 29] [3] [2] 3 2 = true := 
  branch case2100 case2101 case2102

theorem case21112 : tree data stages [13, 17, 19, 23, 29] [7, 5, 3] [11, 2] 105 22 = true := 
  branch case211120 case211121 case211122

theorem case2111 : tree data stages [11, 13, 17, 19, 23, 29] [7, 5, 3] [2] 105 2 = true := 
  branch case21110 case21111 case21112

theorem case21121 : tree data stages [13, 17, 19, 23, 29] [11, 5, 3] [7, 2] 165 14 = true := 
  branch case211210 case211211 case211212

theorem case2112 : tree data stages [11, 13, 17, 19, 23, 29] [5, 3] [7, 2] 15 14 = true := 
  branch case21120 case21121 case21122

theorem case211 : tree data stages [7, 11, 13, 17, 19, 23, 29] [5, 3] [2] 15 2 = true := 
  branch case2110 case2111 case2112

theorem case21212 : tree data stages [13, 17, 19, 23, 29] [7, 3] [11, 5, 2] 21 110 = true := 
  branch case212120 case212121 case212122

theorem case2121 : tree data stages [11, 13, 17, 19, 23, 29] [7, 3] [5, 2] 21 10 = true := 
  branch case21210 case21211 case21212

theorem case21221 : tree data stages [13, 17, 19, 23, 29] [11, 3] [7, 5, 2] 33 70 = true := 
  branch case212210 case212211 case212212

theorem case2122 : tree data stages [11, 13, 17, 19, 23, 29] [3] [7, 5, 2] 3 70 = true := 
  branch case21220 case21221 case21222

theorem case212 : tree data stages [7, 11, 13, 17, 19, 23, 29] [3] [5, 2] 3 10 = true := 
  branch case2120 case2121 case2122

theorem case21 : tree data stages [5, 7, 11, 13, 17, 19, 23, 29] [3] [2] 3 2 = true := 
  branch case210 case211 case212

theorem case220 : tree data stages [7, 11, 13, 17, 19, 23, 29] [] [3, 2] 1 6 = true := 
  branch case2200 case2201 case2202

theorem case2210 : tree data stages [11, 13, 17, 19, 23, 29] [5] [3, 2] 5 6 = true := 
  branch case22100 case22101 case22102

theorem case22111 : tree data stages [13, 17, 19, 23, 29] [11, 7, 5] [3, 2] 385 6 = true := 
  branch case221110 case221111 case221112

theorem case22112 : tree data stages [13, 17, 19, 23, 29] [7, 5] [11, 3, 2] 35 66 = true := 
  branch case221120 case221121 case221122

theorem case2211 : tree data stages [11, 13, 17, 19, 23, 29] [7, 5] [3, 2] 35 6 = true := 
  branch case22110 case22111 case22112

theorem case2212 : tree data stages [11, 13, 17, 19, 23, 29] [5] [7, 3, 2] 5 42 = true := 
  branch case22120 case22121 case22122

theorem case221 : tree data stages [7, 11, 13, 17, 19, 23, 29] [5] [3, 2] 5 6 = true := 
  branch case2210 case2211 case2212

theorem case222111 : tree data stages [17, 19, 23, 29] [13, 11, 7] [5, 3, 2] 1001 30 = true := 
  branch case2221110 case2221111 case2221112

theorem case22211 : tree data stages [13, 17, 19, 23, 29] [11, 7] [5, 3, 2] 77 30 = true := 
  branch case222110 case222111 case222112

theorem case2221211 : tree data stages [19, 23, 29] [17, 13, 7] [11, 5, 3, 2] 1547 330 = true := 
  branch case22212110 case22212111 case22212112

theorem case222121 : tree data stages [17, 19, 23, 29] [13, 7] [11, 5, 3, 2] 91 330 = true := 
  branch case2221210 case2221211 case2221212

theorem case22212 : tree data stages [13, 17, 19, 23, 29] [7] [11, 5, 3, 2] 7 330 = true := 
  branch case222120 case222121 case222122

theorem case2221 : tree data stages [11, 13, 17, 19, 23, 29] [7] [5, 3, 2] 7 30 = true := 
  branch case22210 case22211 case22212

theorem case22221 : tree data stages [13, 17, 19, 23, 29] [11] [7, 5, 3, 2] 11 210 = true := 
  branch case222210 case222211 case222212

theorem case222222 : tree data stages [17, 19, 23, 29] [] [13, 11, 7, 5, 3, 2] 1 30030 = true := 
  branch case2222220 case2222221 case2222222

theorem case22222 : tree data stages [13, 17, 19, 23, 29] [] [11, 7, 5, 3, 2] 1 2310 = true := 
  branch case222220 case222221 case222222

theorem case2222 : tree data stages [11, 13, 17, 19, 23, 29] [] [7, 5, 3, 2] 1 210 = true := 
  branch case22220 case22221 case22222

theorem case222 : tree data stages [7, 11, 13, 17, 19, 23, 29] [] [5, 3, 2] 1 30 = true := 
  branch case2220 case2221 case2222

theorem case22 : tree data stages [5, 7, 11, 13, 17, 19, 23, 29] [] [3, 2] 1 6 = true := 
  branch case220 case221 case222

theorem case2 : tree data stages [3, 5, 7, 11, 13, 17, 19, 23, 29] [] [2] 1 2 = true := 
  branch case20 case21 case22

theorem exhaustive : tree data stages [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] [] [] 1 1 = true := 
  branch case0 case1 case2

end TwentyNine

namespace TwentyNine
open SmoothGap

theorem no_congruence {x y : ℕ} (hx : x ∈ Nat.smoothNumbers 30)
    (hy : y ∈ Nat.smoothNumbers 30) :
    ¬ x ≡ y + 10772123 [MOD data.base] :=
  universal (by decide +kernel) (by decide +kernel) full allowed certified exhaustive hx hy

theorem no_difference {x y : ℕ} (hx : x ∈ Nat.smoothNumbers 30)
    (hy : y ∈ Nat.smoothNumbers 30) : x ≠ y + 10772123 := by
  intro h
  exact no_congruence hx hy (by rw [h])

end TwentyNine

open TwentyNine SmoothGap in
theorem OMA.solution : OMA.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro A B hA hB _ _
  have hm : 1 < data.base := by decide +kernel
  obtain ⟨initials, mult, sep⟩ :=
    witness (n := 30) (gap := 10772123) hm (by decide) no_congruence
  exact ⟨data.base, allStates data.base 30, allStates data.base 30, hm, initials A hA,
    initials B hB, fun r hr p hp => mult r hr p (hA hp),
    fun r hr p hp => mult r hr p (hB hp), sep⟩
