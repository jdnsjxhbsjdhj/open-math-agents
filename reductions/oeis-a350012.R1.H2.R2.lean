import OMAReductions.R_oeis_a350012_R1

-- Reduction oeis-a350012.R1.H2.R2 of step oeis-a350012.R1.H2
-- Credit: @marksbuild

/-!
# Prime support and rigid families for Sun's A350012

The three hypotheses together are equivalent to the assigned step.
Remove powers of sixteen and replace the binary quadratic form by
a prime-support test up to multiplication by a square. Two sets of
progressions permit at most three shifts each. At 62 and 316 mod 320
an additional factor of five can be forced.

The square in the test matters. For the entire family 133756 * 16^k
we prove uniqueness, and every admissible square is divisible by 625.
All four variables must grow together. The even-seed scaling law and
the four solutions at 34302 provide a second rigid family.

The proof of the prime-support test uses a square of lattice points
and a collision modulo p. A difference of norm 2p works as well as
one of norm p, by extracting a factor of two.
-/

namespace OMA.R_oeis_a350012_R1_H2_R2

/-- Most residue classes, after removing powers of sixteen. -/
def H1 : Prop := ∀ n : ℕ, 200 < n → ¬16 ∣ n →
    n%16 ≠ 14 → n%64 ≠ 56 → n%64 ≠ 60 →
    ∃ x w d r : ℕ, 8*x^4+4^w+d^2*r = 2*n ∧
      ∀ p : ℕ, p.Prime → p ∣ r → p = 2 ∨ p%8 = 1 ∨ p%8 = 3

/-- In this progression only three shifts need testing, and the middle
one drops out on a subprogression. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → n%16 = 14 →
    ∃ x c d r : ℕ, 8*x^4+c+d^2*r = 2*n ∧
      (c = 1 ∨ (c = 4 ∧ n%64 ≠ 62) ∨ c = 16) ∧
      (n%320 = 62 → 5 ∣ x ∨ 5 ∣ d) ∧
      ∀ p : ℕ, p.Prime → p ∣ r → p = 2 ∨ p%8 = 1 ∨ p%8 = 3

/-- Two remaining progressions with a different triple of shifts. -/
def H3 : Prop := ∀ n : ℕ, 200 < n → (n%64 = 56 ∨ n%64 = 60) →
    ∃ x c d r : ℕ, 8*x^4+c+d^2*r = 2*n ∧
      (c = 4 ∨ c = 16 ∨ c = 64) ∧ (n%64 = 60 → ¬2 ∣ x) ∧
      (n%320 = 316 → c = 16 ∨ 5 ∣ x ∨ 5 ∣ d) ∧
      ∀ p : ℕ, p.Prime → p ∣ r → p = 2 ∨ p%8 = 1 ∨ p%8 = 3

lemma smaller (p a b : ℕ) (ha : a^2 < p) (hb : b^2 < p)
    (hne : a ≠ 0 ∨ b ≠ 0) (hd : p ∣ a^2+2*b^2) :
    ∃ x y : ℕ, x^2+2*y^2 = p := by
  obtain ⟨k,hk⟩ := hd
  have pos : 0 < a^2+2*b^2 := by rcases hne with h|h <;> positivity
  have low : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk; omega)
  have hi : k < 3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    omega
  interval_cases k
  · exact ⟨a,b,by omega⟩
  · have he : 2 ∣ a := (Nat.prime_two.dvd_of_dvd_pow (n := 2)) (by omega)
    obtain ⟨c,rfl⟩ := he
    exact ⟨b,c,by nlinarith⟩

/-- Two points in a square of side floor(sqrt p) have the same image
under (a,b) ↦ a + zb. Their difference has norm p or 2p. -/
lemma root (p : ℕ) (hp : 0 < p) (h : IsSquare (-2 : ZMod p)) :
    ∃ x y : ℕ, x^2+2*y^2 = p := by
  let : NeZero p := ⟨hp.ne'⟩
  by_cases eq : p.sqrt*p.sqrt = p
  · exact ⟨p.sqrt,0,by simp [pow_two,eq]⟩
  have lt := lt_of_le_of_ne (Nat.sqrt_le p) eq
  obtain ⟨z,hz⟩ := h
  let f (q : Fin (p.sqrt+1) × Fin (p.sqrt+1)) : ZMod p :=
    (q.1.val : ZMod p) + z * q.2.val
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [ZMod.card,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_sqrt p)
  let a : ℤ := (i.1.val : ℤ) - j.1.val
  let b : ℤ := (i.2.val : ℤ) - j.2.val
  have ha : a.natAbs ≤ p.sqrt := by dsimp [a]; omega
  have hb : b.natAbs ≤ p.sqrt := by dsimp [b]; omega
  have ee : (a : ZMod p) + z*(b : ZMod p) = 0 := by
    dsimp [a,b]
    push_cast
    dsimp [f] at he
    linear_combination he
  have en : (a : ZMod p)^2 + 2*(b : ZMod p)^2 = 0 := by
    rw [eq_neg_of_add_eq_zero_left ee, neg_sq,mul_pow, sq z, ←hz]
    ring
  apply smaller p a.natAbs b.natAbs
  · rw [sq]
    exact lt_of_le_of_lt (Nat.mul_le_mul ha ha) lt
  · rw [sq]
    exact lt_of_le_of_lt (Nat.mul_le_mul hb hb) lt
  · by_contra hf
    push Not at hf
    apply hij
    dsimp [a,b] at hf
    ext <;> omega
  · rw [← ZMod.natCast_eq_zero_iff, ← Int.cast_natCast]
    have nn : ((a.natAbs^2 + 2*b.natAbs^2 : ℕ) : ℤ) = a^2+2*b^2 := by
      push_cast
      rw [sq_abs,sq_abs]
    rw [nn]
    push_cast
    exact en

lemma splitPrime (p : ℕ) (hp : p.Prime) (good : p = 2 ∨ p%8 = 1 ∨ p%8 = 3) :
    ∃ x y : ℕ, x^2+2*y^2 = p := by
  by_cases he : p = 2
  · exact ⟨0,1,by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  exact root p hp.pos ((ZMod.exists_sq_eq_neg_two_iff he).mpr (good.resolve_left he))

lemma product (m n : ℕ) (hm : ∃ a b : ℕ, a^2+2*b^2 = m)
    (hn : ∃ a b : ℕ, a^2+2*b^2 = n) : ∃ x y : ℕ, x^2+2*y^2 = m*n := by
  obtain ⟨a,b,rfl⟩ := hm
  obtain ⟨c,d,rfl⟩ := hn
  refine ⟨((a : ℤ)*c-2*b*d).natAbs,a*d+b*c,?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  rw [sq_abs]
  ring

lemma fromFactors (r : ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∣ r → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) :
    ∃ x y : ℕ, x^2+2*y^2 = r := by
  induction r using induction_on_primes with
  | zero => exact ⟨0,0,rfl⟩
  | one => exact ⟨1,0,rfl⟩
  | prime_mul p r hp ih =>
    apply product p r (splitPrime p hp (h p hp (dvd_mul_right _ _)))
    exact ih fun q hq hqr => h q hq (hqr.trans (dvd_mul_left _ _))

lemma primitive (u v : ℕ) (hc : u.Coprime v) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ u^2+2*v^2) : p = 2 ∨ p%8 = 1 ∨ p%8 = 3 := by
  by_cases h2 : p = 2
  · exact Or.inl h2
  have : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at he
  have hv : (v : ZMod p) ≠ 0 := by
    intro hz
    have hu : (u : ZMod p) = 0 := by
      rw [hz] at he
      simpa using he
    have hdv := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hdu := (ZMod.natCast_eq_zero_iff _ _).mp hu
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hdu hdv)
  refine Or.inr ((ZMod.exists_sq_eq_neg_two_iff h2).mp ⟨(u : ZMod p)/v,?_⟩)
  field_simp
  linear_combination -he

/-- Characterization by a square factor and a restricted prime support.
The square factor is unrestricted and may be zero. -/
theorem normCriterion (m : ℕ) : (∃ x y : ℕ, x^2+2*y^2 = m) ↔
    ∃ d r : ℕ, d^2*r = m ∧
      ∀ p : ℕ, p.Prime → p ∣ r → p = 2 ∨ p%8 = 1 ∨ p%8 = 3 := by
  constructor
  · rintro ⟨x,y,rfl⟩
    by_cases hz : x.gcd y = 0
    · obtain ⟨rfl,rfl⟩ := Nat.gcd_eq_zero_iff.mp hz
      exact ⟨0,1,rfl,fun _ hp h => (hp.not_dvd_one h).elim⟩
    obtain ⟨d,u,v,_,hc,rfl,rfl⟩ := Nat.exists_coprime' (Nat.pos_of_ne_zero hz)
    exact ⟨d,u^2+2*v^2,by ring,primitive u v hc⟩
  · rintro ⟨d,r,rfl,h⟩
    exact product _ _ ⟨d,0,by simp⟩ (fromFactors r h)

lemma takeFour (u v : ℕ) (h : 4 ∣ u^2+2*v^2) :
    ∃ a b : ℕ, u = 2*a ∧ v = 2*b ∧ u^2+2*v^2 = 4*(a^2+2*b^2) := by
  have du : 2 ∣ u := Nat.prime_two.dvd_of_dvd_pow (n := 2) (by omega)
  obtain ⟨a,rfl⟩ := du
  rw [mul_pow] at h
  have dv : 2 ∣ v := Nat.prime_two.dvd_of_dvd_pow (n := 2) (by omega)
  obtain ⟨b,rfl⟩ := dv
  exact ⟨a,b,rfl,rfl,by ring⟩

lemma basic (u v : ℕ) :
    (u^2+2*v^2)%8 ≠ 5 ∧ (u^2+2*v^2)%8 ≠ 7 ∧
    (u^2+2*v^2)%16 ≠ 10 ∧ (u^2+2*v^2)%16 ≠ 14 := by
  have h : ∀ a b : Fin 16, (a.val^2+2*b.val^2)%16 ∉ [5,7,10,13,14,15] := by decide
  have hh := h ⟨u%16,by omega⟩ ⟨v%16,by omega⟩
  have eq : (u^2+2*v^2)%16 = ((u%16)^2+2*(v%16)^2)%16 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod u, Nat.pow_mod v]
    simp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  rw [← eq] at hh
  omega

lemma avoid (u v : ℕ) :
    (u^2+2*v^2)%8 ≠ 7 ∧
    (u^2+2*v^2)%32 ≠ 20 ∧ (u^2+2*v^2)%32 ≠ 28 ∧
    (u^2+2*v^2)%64 ≠ 40 ∧ (u^2+2*v^2)%64 ≠ 56 ∧
    (u^2+2*v^2)%128 ≠ 112 := by
  have h := basic u v
  by_cases hd : 4 ∣ u^2+2*v^2
  · obtain ⟨a,b,_,_,he⟩ := takeFour u v hd
    have hh := basic a b
    by_cases h' : 4 ∣ a^2+2*b^2
    · obtain ⟨c,d,_,_,hee⟩ := takeFour a b h'
      have hhh := basic c d
      omega
    · omega
  · omega

lemma quartic (x : ℕ) :
    (8*x^4%128 = 0 ∧ 2 ∣ x) ∨ (8*x^4%128 = 8 ∧ ¬2 ∣ x) := by
  have h : ∀ a : Fin 16, (a.val^4%16 = 0 ∧ 2 ∣ a.val) ∨
      (a.val^4%16 = 1 ∧ ¬2 ∣ a.val) := by decide
  have hh := h ⟨x%16,by omega⟩
  change ((x%16)^4%16 = 0 ∧ 2 ∣ x%16) ∨ ((x%16)^4%16 = 1 ∧ ¬2 ∣ x%16) at hh
  rw [← Nat.pow_mod] at hh
  omega

lemma powers (w : ℕ) : (w = 0 ∧ 4^w = 1) ∨ (w = 1 ∧ 4^w = 4) ∨
    (w = 2 ∧ 4^w = 16) ∨ (w = 3 ∧ 4^w = 64) ∨ (4 ≤ w ∧ 128 ∣ 4^w) := by
  by_cases hw : 4 ≤ w
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hw,dvd_trans (by decide : 128 ∣ 4^4)
      (pow_dvd_pow 4 hw)⟩)))
  interval_cases w <;> decide

lemma lift16 (n : ℕ) (h : ∃ x y z w : ℕ, 8*x^4+2*y^2+z^2+4^w = 2*n) :
    ∃ x y z w : ℕ, 8*x^4+2*y^2+z^2+4^w = 2*(16*n) := by
  obtain ⟨x,y,z,w,he⟩ := h
  exact ⟨2*x,4*y,4*z,w+2,by rw [pow_add]; linear_combination 16*he⟩

/-- At every even starting value, the lift is forced on all solutions. -/
lemma forced (n x y z w : ℕ) (hn : 2 ∣ n)
    (he : 8*x^4+2*y^2+z^2+4^w = 2*(16*n)) :
    ∃ a b c e : ℕ, x = 2*a ∧ y = 4*b ∧ z = 4*c ∧ w = e+2 ∧
      8*a^4+2*b^2+c^2+4^e = 2*n := by
  have h := avoid z y
  have hx := quartic x
  have hw := powers w
  have aux : 2 ∣ x ∧ 2 ≤ w ∧ 16 ∣ z^2+2*y^2 := by omega
  obtain ⟨⟨a,rfl⟩,hle,hd⟩ := aux
  obtain ⟨c',b',rfl,rfl,ee⟩ := takeFour z y (by omega)
  obtain ⟨c,b,rfl,rfl,_⟩ := takeFour c' b' (by omega)
  obtain ⟨e,he'⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm] at he'
  refine ⟨a,b,c,e,rfl,by ring,by ring,he',?_⟩
  rw [he', pow_add] at he
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16)
  linear_combination he

lemma class62 (n x y z w : ℕ) (hn : n%64 = 62)
    (he : 8*x^4+2*y^2+z^2+4^w = 2*n) : w = 0 ∨ w = 2 := by
  have h := avoid z y
  have hx := quartic x
  have hw := powers w
  omega

lemma class60 (n x y z w : ℕ) (hn : n%64 = 60)
    (he : 8*x^4+2*y^2+z^2+4^w = 2*n) : (w = 1 ∨ w = 2 ∨ w = 3) ∧ ¬2 ∣ x := by
  have h := avoid z y
  have hx := quartic x
  have hw := powers w
  omega

lemma takeFive (u v : ℕ) (h : 5 ∣ u^2+2*v^2) :
    ∃ a b : ℕ, u = 5*a ∧ v = 5*b ∧ u^2+2*v^2 = 25*(a^2+2*b^2) := by
  have check : ∀ a b : Fin 5, (a.val^2+2*b.val^2)%5 = 0 →
      a.val = 0 ∧ b.val = 0 := by decide
  have eq : ((u%5)^2+2*(v%5)^2)%5 = 0 := by
    have hh := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod u, Nat.pow_mod v] at hh
    simpa using hh
  have aux := check ⟨u%5,by omega⟩ ⟨v%5,by omega⟩ eq
  obtain ⟨a,rfl⟩ := Nat.dvd_of_mod_eq_zero aux.1
  obtain ⟨b,rfl⟩ := Nat.dvd_of_mod_eq_zero aux.2
  exact ⟨a,b,rfl,rfl,by ring⟩

lemma obstruct (m : ℕ) (block : ∃ p ∈ [5,7,13,23,29,31,37,47,6719,7759],
    p ∣ m ∧ ¬p^2 ∣ m) : ¬∃ x y : ℕ, x^2+2*y^2 = m := by
  obtain ⟨p,hp,hd,hn⟩ := block
  have check : ∀ q ∈ [5,7,13,23,29,31,37,47,6719,7759],
      Nat.Prime q ∧ ¬(q = 2 ∨ q%8 = 1 ∨ q%8 = 3) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro q h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨prime,bad⟩ := check p hp
  rw [normCriterion]
  rintro ⟨d,r,rfl,h⟩
  rcases prime.dvd_mul.mp hd with h1|h2
  · exact hn (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow h1) 2) _)
  · exact bad (h p prime h2)

lemma onlyPair (z y : ℕ) (h : z^2+2*y^2 = 267500) : y = 350 ∧ z = 150 := by
  obtain ⟨c,b,rfl,rfl,ee⟩ := takeFive z y (by omega)
  obtain ⟨v,u,rfl,rfl,ff⟩ := takeFive c b (by omega)
  have hh : v^2+2*u^2 = 428 := by omega
  have bound : u < 15 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  have bv : v < 21 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  have check : ∀ i : Fin 15, ∀ j : Fin 21,
      j.val^2+2*i.val^2 = 428 → i.val = 14 ∧ j.val = 6 := by decide +kernel
  obtain ⟨hu,hv⟩ := check ⟨u,bound⟩ ⟨v,bv⟩ hh
  change u = 14 at hu
  change v = 6 at hv
  omega

set_option maxHeartbeats 800000 in
lemma uniqueSeed (x y z w : ℕ) (h : 8*x^4+2*y^2+z^2+4^w = 2*133756) :
    x = 1 ∧ y = 350 ∧ z = 150 ∧ w = 1 := by
  have ⟨hw,hx⟩ := class60 133756 x y z w (by decide) h
  have bound : x < 14 := by
    by_contra! h'
    have low : 8*14^4 ≤ 2*133756 := by
      rw [← h]
      exact le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h' 4))
        (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    exact (by decide : ¬8*14^4 ≤ 2*133756) low
  have check : ∀ i : Fin 14, ∀ j : Fin 4, ¬2 ∣ i.val → 0 < j.val →
      (i.val = 1 ∧ j.val = 1) ∨
      ∃ p ∈ [5,7,13,23,29,31,37,47,6719,7759],
        p ∣ 267512-8*i.val^4-4^j.val ∧ ¬p^2 ∣ 267512-8*i.val^4-4^j.val := by decide +kernel
  rcases check ⟨x,bound⟩ ⟨w,by omega⟩ hx (by dsimp; omega) with hh|bad
  · have ex : x = 1 := hh.1
    have ew : w = 1 := hh.2
    rw [ex,ew] at h
    obtain ⟨ey,ez⟩ := onlyPair z y (by omega)
    exact ⟨ex,ey,ez,ew⟩
  · exact (obstruct _ bad ⟨z,y,by dsimp; omega⟩).elim

theorem uniqueFamily (k x y z w : ℕ) :
    8*x^4+2*y^2+z^2+4^w = 2*(16^k*133756) ↔
      x = 2^k ∧ y = 4^k*350 ∧ z = 4^k*150 ∧ w = 2*k+1 := by
  induction k generalizing x y z w with
  | zero =>
    simp only [pow_zero,one_mul,mul_zero,zero_add]
    exact ⟨uniqueSeed x y z w,by rintro ⟨rfl,rfl,rfl,rfl⟩; decide⟩
  | succ k ih =>
    rw [pow_succ' 16,mul_assoc]
    constructor
    · intro h
      obtain ⟨a,b,c,e,rfl,rfl,rfl,rfl,ee⟩ :=
        forced _ x y z w (dvd_mul_of_dvd_right (by decide : 2 ∣ 133756) _) h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := (ih a b c e).mp ee
      simp only [pow_succ']
      refine ⟨trivial,by ring,by ring,by ring⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩
      have hh := (ih (2^k) (4^k*350) (4^k*150) (2*k+1)).mpr ⟨rfl,rfl,rfl,rfl⟩
      rw [pow_succ' 2,pow_succ' 4,show 2*(k+1)+1 = (2*k+1)+2 by ring,pow_add]
      linear_combination 16*hh

lemma fourPairs (z y : ℕ) (h : z^2+2*y^2 = 68475) :
    (y = 65 ∧ z = 245) ∨ (y = 115 ∧ z = 205) ∨
    (y = 175 ∧ z = 85) ∨ (y = 185 ∧ z = 5) := by
  obtain ⟨v,u,rfl,rfl,ee⟩ := takeFive z y (by omega)
  have hh : v^2+2*u^2 = 2739 := by omega
  have bu : u < 38 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  have bv : v < 53 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  have check : ∀ i : Fin 38, ∀ j : Fin 53, j.val^2+2*i.val^2 = 2739 →
      (i.val = 13 ∧ j.val = 49) ∨ (i.val = 23 ∧ j.val = 41) ∨
      (i.val = 35 ∧ j.val = 17) ∨ (i.val = 37 ∧ j.val = 1) := by decide +kernel
  have aux := check ⟨u,bu⟩ ⟨v,bv⟩ hh
  dsimp only at aux
  omega

set_option maxHeartbeats 800000 in
lemma fourSeed (x y z w : ℕ) :
    8*x^4+2*y^2+z^2+4^w = 2*34302 ↔ x = 2 ∧ w = 0 ∧
      ((y = 65 ∧ z = 245) ∨ (y = 115 ∧ z = 205) ∨
       (y = 175 ∧ z = 85) ∨ (y = 185 ∧ z = 5)) := by
  constructor
  · intro h
    have hw := class62 34302 x y z w (by decide) h
    have bound : x < 10 := by
      by_contra! h'
      have low : 8*10^4 ≤ 2*34302 := by
        rw [← h]
        exact le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h' 4))
          (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      exact (by decide : ¬8*10^4 ≤ 2*34302) low
    have check : ∀ i : Fin 10, ∀ j : Fin 3, (j.val = 0 ∨ j.val = 2) →
        (i.val = 2 ∧ j.val = 0) ∨
        ∃ p ∈ [5,7,13,23,29,31,37,47,6719,7759],
          p ∣ 68604-8*i.val^4-4^j.val ∧ ¬p^2 ∣ 68604-8*i.val^4-4^j.val := by decide +kernel
    rcases check ⟨x,bound⟩ ⟨w,by omega⟩ hw with hh|bad
    · have ex : x = 2 := hh.1
      have ew : w = 0 := hh.2
      rw [ex,ew] at h
      exact ⟨ex,ew,fourPairs z y (by omega)⟩
    · exact (obstruct _ bad ⟨z,y,by dsimp; omega⟩).elim
  · rintro ⟨rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> decide

/-- All solutions above an even seed are obtained uniquely by scaling. -/
theorem scaleIff (n k x y z w : ℕ) (hn : 2 ∣ n) :
    8*x^4+2*y^2+z^2+4^w = 2*(16^k*n) ↔
      ∃ a b c e : ℕ, 8*a^4+2*b^2+c^2+4^e = 2*n ∧
        x = 2^k*a ∧ y = 4^k*b ∧ z = 4^k*c ∧ w = 2*k+e := by
  induction k generalizing x y z w with
  | zero =>
    simp only [pow_zero,one_mul,mul_zero,zero_add]
    exact ⟨fun h => ⟨x,y,z,w,h,rfl,rfl,rfl,rfl⟩,by rintro ⟨a,b,c,e,h,rfl,rfl,rfl,rfl⟩; exact h⟩
  | succ k ih =>
    rw [pow_succ' 16,mul_assoc]
    constructor
    · intro h
      obtain ⟨a,b,c,e,rfl,rfl,rfl,rfl,ee⟩ := forced _ x y z w (dvd_mul_of_dvd_right hn _) h
      obtain ⟨i,j,l,t,q,rfl,rfl,rfl,rfl⟩ := (ih a b c e).mp ee
      refine ⟨i,j,l,t,q,?_,?_,?_,?_⟩ <;> ring
    · rintro ⟨a,b,c,e,h,rfl,rfl,rfl,rfl⟩
      have hh := (ih (2^k*a) (4^k*b) (4^k*c) (2*k+e)).mpr ⟨a,b,c,e,h,rfl,rfl,rfl,rfl⟩
      rw [pow_succ' 2,pow_succ' 4,show 2*(k+1)+e = (2*k+e)+2 by ring,pow_add]
      linear_combination 16*hh

lemma class14 (n x y z w : ℕ) (hn : n%16 = 14)
    (he : 8*x^4+2*y^2+z^2+4^w = 2*n) : w = 0 ∨ w = 1 ∨ w = 2 := by
  have h := avoid z y
  have hx := quartic x
  have hw := powers w
  omega

lemma class56 (n x y z w : ℕ) (hn : n%64 = 56)
    (he : 8*x^4+2*y^2+z^2+4^w = 2*n) : w = 1 ∨ w = 2 ∨ w = 3 := by
  have h := avoid z y
  have hx := quartic x
  have hw := powers w
  omega

lemma forcedFive (n x c d r : ℕ) (he : 8*x^4+c+d^2*r = 2*n)
    (hr : ∀ p : ℕ, p.Prime → p ∣ r → p = 2 ∨ p%8 = 1 ∨ p%8 = 3)
    (hn : (n%320 = 62 ∧ (c = 1 ∨ c = 16)) ∨
      (n%320 = 316 ∧ (c = 4 ∨ c = 64))) : 5 ∣ x ∨ 5 ∣ d := by
  by_cases hx : 5 ∣ x
  · exact Or.inl hx
  have hp : Nat.Prime 5 := by decide
  have q : ∀ i : Fin 5, i.val ≠ 0 → i.val^4%5 = 1 := by decide
  have xx : (x%5)^4%5 = 1 := q ⟨x%5,by omega⟩ (by dsimp; omega)
  rw [← Nat.pow_mod] at xx
  have hd : 5 ∣ d^2*r := by omega
  rcases hp.dvd_mul.mp hd with h|h
  · exact Or.inr (hp.dvd_of_dvd_pow h)
  · have := hr 5 hp h
    omega

/- A small witness table is needed because division by sixteen can leave
the range of the assigned hypothesis. -/
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
lemma seeds (n : ℕ) (hn : 0 < n) (hu : n ≤ 200) :
    ∃ x y z w : ℕ, 8*x^4+2*y^2+z^2+4^w = 2*n := by
  let table : List (ℕ × ℕ × ℕ × ℕ) := [
    (0,0,1,0), (0,1,1,0), (0,1,0,1), (0,0,2,1), (0,0,3,0), (0,1,3,0), (1,1,0,1), (0,2,2,1),
    (0,2,3,0), (0,3,1,0), (0,1,4,1), (0,2,0,2), (0,0,5,0), (0,1,5,0), (1,1,4,1), (0,0,4,2),
    (0,2,5,0), (0,4,0,1), (0,3,4,1), (0,0,6,1), (0,4,3,0), (0,3,5,0), (1,3,4,1), (0,2,6,1),
    (0,0,7,0), (0,1,7,0), (0,5,0,1), (1,2,6,1), (0,2,7,0), (0,5,3,0), (1,5,0,1), (0,4,4,2),
    (0,5,0,2), (0,3,7,0), (0,1,8,1), (0,4,6,1), (0,6,1,0), (0,5,5,0), (1,1,8,1), (0,6,2,1),
    (0,0,9,0), (0,1,9,0), (0,3,8,1), (0,2,8,2), (0,2,9,0), (0,6,4,1), (1,3,8,1), (0,4,0,3),
    (0,6,5,0), (0,3,9,0), (0,7,0,1), (0,0,10,1), (0,1,10,1), (0,7,3,0), (1,7,0,1), (0,2,10,1),
    (0,4,9,0), (0,0,10,2), (0,5,8,1), (1,2,10,1), (0,0,11,0), (0,1,11,0), (1,5,8,1), (0,0,8,3),
    (0,2,11,0), (0,5,9,0), (0,3,10,2), (0,4,10,1), (0,8,3,0), (0,3,11,0), (1,3,10,2), (0,8,0,2),
    (0,3,8,3), (0,7,7,0), (0,1,12,1), (0,6,8,2), (0,4,11,0), (0,2,12,1), (1,1,12,1), (0,0,12,2),
    (0,1,12,2), (0,9,1,0), (0,3,12,1), (0,8,6,1), (0,0,13,0), (0,1,13,0), (1,3,12,1), (0,6,10,1),
    (0,2,13,0), (0,7,9,0), (0,9,4,1), (1,6,10,1), (1,2,13,0), (0,3,13,0), (1,9,4,1), (0,4,12,2),
    (0,6,11,0), (0,8,8,1), (0,5,12,1), (0,0,14,1), (0,4,13,0), (0,10,0,1), (1,5,12,1), (0,2,14,1),
    (0,8,9,0), (0,9,7,0), (0,1,14,2), (0,10,0,2), (0,3,14,1), (0,5,13,0), (1,1,14,2), (1,10,0,2),
    (0,0,15,0), (0,1,15,0), (0,9,8,1), (0,4,14,1), (0,2,15,0), (0,6,10,3), (1,9,8,1), (0,10,6,1),
    (0,6,13,0), (0,3,15,0), (0,7,12,1), (1,10,6,1), (0,8,11,0), (0,11,3,0), (1,7,12,1), (0,8,8,3),
    (0,4,15,0), (0,0,16,1), (0,1,16,1), (0,10,0,3), (0,9,10,1), (0,7,13,0), (1,1,16,1), (0,6,14,1),
    (0,1,16,2), (0,5,15,0), (0,3,16,1), (0,2,16,2), (0,10,9,0), (0,9,11,0), (1,3,16,1), (0,8,12,2),
    (0,0,17,0), (0,1,17,0), (0,11,6,2), (0,12,2,1), (0,2,17,0), (0,10,6,3), (1,11,6,2), (0,10,10,1),
    (0,7,12,3), (0,3,17,0), (0,5,16,1), (1,10,10,1), (0,12,5,0), (0,10,10,2), (1,5,16,1), (0,12,4,2),
    (0,4,17,0), (0,7,15,0), (0,9,10,3), (0,0,18,1), (0,1,18,1), (0,9,13,0), (1,9,10,3), (0,2,18,1),
    (0,12,7,0), (0,5,17,0), (0,13,0,1), (0,6,16,2), (0,3,18,1), (0,13,3,0), (1,13,0,1), (0,4,16,3),
    (0,8,15,0), (0,12,8,1), (0,7,16,1), (0,4,18,1), (0,0,19,0), (0,1,19,0), (1,7,16,1), (0,12,8,2),
    (0,2,19,0), (0,4,18,2), (0,9,14,2), (1,12,8,2), (0,5,18,1), (0,3,19,0), (1,9,14,2), (0,8,0,4),
    (1,5,18,1), (0,7,17,0), (0,11,12,1), (0,12,10,1), (0,4,19,0), (0,14,0,1), (1,11,12,1), (0,6,18,1)]
  have check : ∀ i : Fin 200, let v := table.getD i.val (0,0,0,0)
      8*v.1^4+2*v.2.1^2+v.2.2.1^2+4^v.2.2.2 = 2*(i.val+1) := by
    unfold table
    decide +kernel
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨_,_,_,_,check ⟨m,by omega⟩⟩

/-- Explicit solutions of the base cases missed by the sieve without an extra square factor. -/
lemma exceptional (n : ℕ) (hn : n ∈ [34302, 133756, 153982, 201596, 380476, 432062, 511102, 548542,
    746556, 810622, 896316, 913662, 1247422, 1305662, 11183996]) :
    ∃ x y z w : ℕ, 8*x^4+2*y^2+z^2+4^w = 2*n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,65,245,0,by decide⟩
  · exact ⟨1,350,150,1,by decide⟩
  · exact ⟨9,15,505,0,by decide⟩
  · exact ⟨13,270,170,1,by decide⟩
  · exact ⟨3,510,490,1,by decide⟩
  · exact ⟨1,540,530,2,by decide⟩
  · exact ⟨2,655,405,0,by decide⟩
  · exact ⟨6,270,970,2,by decide⟩
  · exact ⟨7,70,1210,1,by decide⟩
  · exact ⟨17,35,975,0,by decide⟩
  · exact ⟨17,20,1060,3,by decide⟩
  · exact ⟨1,680,950,2,by decide⟩
  · exact ⟨19,155,1185,0,by decide⟩
  · exact ⟨1,1140,110,2,by decide⟩
  · exact ⟨39,220,1940,3,by decide⟩

/-- No one of the four variables can be bounded uniformly, even if the
other three are allowed to be arbitrarily large. -/
theorem beyond (B : ℕ) :
    ∃ n : ℕ, 200 < n ∧ (∃ x y z w : ℕ, 8*x^4+2*y^2+z^2+4^w = 2*n) ∧
      ∀ x y z w : ℕ, 8*x^4+2*y^2+z^2+4^w = 2*n →
        B < x ∧ B < y ∧ B < z ∧ B < w := by
  refine ⟨16^B*133756,?_,⟨2^B,4^B*350,4^B*150,2*B+1,
      (uniqueFamily B _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl⟩⟩,?_⟩
  · have : 0 < (16:ℕ)^B := by positivity
    omega
  · intro x y z w h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (uniqueFamily B x y z w).mp h
    clear h
    have low : B < 2^B := by
      induction B with
      | zero => decide
      | succ B ih =>
        rw [pow_succ]
        omega
    have high := Nat.pow_le_pow_left (by decide : 2 ≤ 4) B
    omega

/-- On the unique family, the auxiliary square must carry 5^4. -/
theorem forcedSquare (k x w d r : ℕ) (he : 8*x^4+4^w+d^2*r = 2*(16^k*133756))
    (hr : ∀ p : ℕ, p.Prime → p ∣ r → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) : 25 ∣ d := by
  obtain ⟨z,y,hh⟩ := (normCriterion _).mpr ⟨d,r,rfl,hr⟩
  obtain ⟨_,rfl,rfl,_⟩ := (uniqueFamily k x y z w).mp (by omega)
  have no : ¬5 ∣ r := by
    intro hd
    have := hr 5 (by decide) hd
    omega
  have huge : 625 ∣ d^2*r :=
    ⟨(4^k)^2*428,by rw [← hh]; ring⟩
  have hp : Nat.Prime 5 := by decide
  have aux (a : ℕ) (ha : 5 ∣ a^2*r) : 5 ∣ a :=
    hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ha).resolve_right no)
  obtain ⟨a,rfl⟩ := aux d (dvd_trans (by decide : 5 ∣ 625) huge)
  rw [mul_pow,mul_assoc] at huge
  obtain ⟨b,rfl⟩ := aux a (by omega)
  exact ⟨b,by ring⟩

lemma realize (n x w d r : ℕ) (he : 8*x^4+4^w+d^2*r = 2*n)
    (hr : ∀ p : ℕ, p.Prime → p ∣ r → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) :
    ∃ a b c e : ℕ, 8*a^4+2*b^2+c^2+4^e = 2*n := by
  obtain ⟨z,y,hh⟩ := (normCriterion _).mpr ⟨d,r,rfl,hr⟩
  exact ⟨x,y,z,w,by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a350012_R1.H2 := by
  intro h1 h2 h3 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn _
    by_cases h16 : 16 ∣ n
    · obtain ⟨m,rfl⟩ := h16
      apply lift16
      by_cases hm : 200 < m
      · exact ih m (by omega) hm (by omega)
      · exact seeds m (by omega) (by omega)
    by_cases h14 : n%16 = 14
    · obtain ⟨x,c,d,r,he,hc,_,hr⟩ := h2 n hn h14
      rcases hc with rfl|⟨rfl,_⟩|rfl
      · exact realize n x 0 d r he hr
      · exact realize n x 1 d r he hr
      · exact realize n x 2 d r he hr
    by_cases h56 : n%64 = 56 ∨ n%64 = 60
    · obtain ⟨x,c,d,r,he,hc,_,_,hr⟩ := h3 n hn h56
      rcases hc with rfl|rfl|rfl
      · exact realize n x 1 d r he hr
      · exact realize n x 2 d r he hr
      · exact realize n x 3 d r he hr
    obtain ⟨x,w,d,r,he,hr⟩ := h1 n hn h16 h14 (by omega) (by omega)
    exact realize n x w d r he hr

lemma extractFactors (n x y z w : ℕ) (he : 8*x^4+2*y^2+z^2+4^w = 2*n) :
    ∃ d r : ℕ, 8*x^4+4^w+d^2*r = 2*n ∧
      ∀ p : ℕ, p.Prime → p ∣ r → p = 2 ∨ p%8 = 1 ∨ p%8 = 3 := by
  obtain ⟨d,r,h,hr⟩ := (normCriterion _).mp ⟨z,y,rfl⟩
  exact ⟨d,r,by omega,hr⟩

/-- None of the residue or support conditions strengthens the problem. -/
theorem necessary (h : OMA.R_oeis_a350012_R1.H2) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩
  · intro n hn _ _ _ _
    obtain ⟨x,y,z,w,he⟩ := h n hn (by omega)
    exact ⟨x,w,extractFactors n x y z w he⟩
  · intro n hn h14
    obtain ⟨x,y,z,w,he⟩ := h n hn (by omega)
    obtain ⟨d,r,hq,hr⟩ := extractFactors n x y z w he
    have hw := class14 n x y z w h14 he
    have h62 := fun (ht : n%64 = 62) => class62 n x y z w ht he
    have hd : 4^w = 1 ∨ (4^w = 4 ∧ n%64 ≠ 62) ∨ 4^w = 16 := by
      have := powers w
      by_cases ht : n%64 = 62
      · have := h62 ht
        omega
      · omega
    refine ⟨x,4^w,d,r,hq,hd,?_,hr⟩
    intro ht
    exact forcedFive n x _ d r hq hr (Or.inl ⟨ht,by omega⟩)
  · intro n hn hn'
    obtain ⟨x,y,z,w,he⟩ := h n hn (by omega)
    obtain ⟨d,r,hq,hr⟩ := extractFactors n x y z w he
    have h60 := fun (ht : n%64 = 60) => class60 n x y z w ht he
    have hw : w = 1 ∨ w = 2 ∨ w = 3 := by
      rcases hn' with h56|ht
      · exact class56 n x y z w h56 he
      · exact (h60 ht).1
    have hc : 4^w = 4 ∨ 4^w = 16 ∨ 4^w = 64 := by
      have := powers w
      omega
    refine ⟨x,4^w,d,r,hq,hc,fun ht => (h60 ht).2,?_,hr⟩
    intro ht
    by_cases h16 : 4^w = 16
    · exact Or.inl h16
    · exact Or.inr (forcedFive n x _ d r hq hr (Or.inr ⟨ht,by omega⟩))

end OMA.R_oeis_a350012_R1_H2_R2
