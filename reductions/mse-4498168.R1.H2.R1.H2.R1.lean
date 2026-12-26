import OMAReductions.R_mse_4498168_R1_H2_R1

-- Reduction mse-4498168.R1.H2.R1.H2.R1 of step mse-4498168.R1.H2.R1.H2
-- Credit: @marksbuild

/-!
# Prime powers in equal sums of eighth powers

Starting from the large square gap of Sovexe (PR 301839), recover two
representations of a common odd integer N. Remove the common content of
all four entries, retaining the square gap. Then:

* Every prime divisor of N is 1 modulo 16. For each such prime p at least
  one of the representations is primitive at p.
* For every power q of p dividing N, if both representations are primitive
  at p then q squared is strictly less than N. Work in the ring modulo q
  and separate zero products using explicit unit combinations. This gives
  five possible relations, each of degree four. In two difference cases
  use order or parity to rule out equality in the integers. In the three
  sum cases the sum is even, giving the crucial factor of two.
* Hence in the doubly primitive case at least three primes are required.
  Otherwise a prime at least 17 divides both entries on one side and
  contributes at least its eighth power.
* The larger odd base C must exceed 512, with no assumed bound on the
  even bases. Indeed, below this threshold the two odd bases sum to 512,
  and the eighth-power gap bounds the larger even base by 1279.
  A monotone merge of two lists checks the 128 remaining odd pairs
  in the kernel.

The prime-power estimate itself (smallPower) does not require the large
square gap and applies to the whole mixed-parity case.
-/

namespace OMA.R_mse_4498168_R1_H2_R1_H2_R1

section
/-- Two zero divisors cannot generate the unit ideal in the ring modulo a
prime power. A unit linear combination therefore separates a zero product. -/
theorem splitPower {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {x y : ZMod (p^k)} (xy : x*y=0) (a b : ZMod (p^k)) (h : IsUnit (a*x+b*y)) :
    x=0 ∨ y=0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let π := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have lift (z : ZMod (p^k)) (hz : π z ≠ 0) : IsUnit z := by
    rw [←ZMod.natCast_zmod_val z] at hz ⊢
    rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff] at hz
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hz
  have hn := (h.map π).ne_zero
  rw [map_add,map_mul,map_mul] at hn
  by_cases hx : π x=0
  · have hy : π y ≠ 0 := by intro e; simp [hx,e] at hn
    exact Or.inl ((lift _ hy).mul_right_cancel (by simpa using xy : x*y=0*y))
  · exact Or.inr ((lift _ hx).mul_left_cancel (by simpa using xy : x*y=x*0))

/- Five possible small relations for a prime power dividing an equal sum.
The fourth-power difference gives two alternatives. In the other branch we
use the reciprocal product AC versus BD, and then two mixed quartics. -/
set_option maxHeartbeats 850000 in
theorem crossRelations {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {A B C D : ZMod (p^k)}
    (ht : IsUnit (2 : ZMod (p^k))) (ha : IsUnit A) (hb : IsUnit B) (hc : IsUnit C)
    (h : A^8+B^8=0) (g : C^8+D^8=0) :
    (B*C)^2=(A*D)^2 ∨ (B*C)^2+(A*D)^2=0 ∨ (A*C)^2=(B*D)^2 ∨
    A*D^3+B*C^3=0 ∨ A^3*D+B^3*C=0 := by
  have e : ((B*C)^4-(A*D)^4)*((B*C)^4+(A*D)^4)=0 := by
    linear_combination C^8*h - A^8*g
  have w : IsUnit (1*((B*C)^4-(A*D)^4)+1*((B*C)^4+(A*D)^4)) := by
    convert ht.mul ((hb.mul hc).pow 4) using 1
    ring
  rcases splitPower hp hk e 1 1 w with e|e
  · have e' : ((B*C)^2-(A*D)^2)*((B*C)^2+(A*D)^2)=0 := by linear_combination e
    have w' : IsUnit (1*((B*C)^2-(A*D)^2)+1*((B*C)^2+(A*D)^2)) := by
      convert ht.mul ((hb.mul hc).pow 2) using 1
      ring
    rcases splitPower hp hk e' 1 1 w' with hh|hh
    · exact Or.inl (sub_eq_zero.mp hh)
    · exact Or.inr (Or.inl hh)
  right
  right
  have e' : ((A*C)^2-(B*D)^2)*((A*C)^2+(B*D)^2) = 0 := by
    apply (ha.pow 4).mul_left_cancel
    linear_combination C^4*h - B^4*e
  have w' : IsUnit (1*((A*C)^2-(B*D)^2)+1*((A*C)^2+(B*D)^2)) := by
    convert ht.mul ((ha.mul hc).pow 2) using 1
    ring
  rcases splitPower hp hk e' 1 1 w' with hh|hh
  · exact Or.inl (sub_eq_zero.mp hh)
  right
  have ef : (A*D^3+B*C^3)*(A^3*D+B^3*C)=0 := by
    linear_combination e + A*B*C*D*hh
  apply splitPower hp hk ef (A^2) (-(D^2))
  have eq : A^2*(A*D^3+B*C^3)+ -(D^2)*(A^3*D+B^3*C) = 2*(B*C)*(A*C)^2 := by
    linear_combination -B*C*hh
  rw [eq]
  exact (ht.mul (hb.mul hc)).mul ((ha.mul hc).pow 2)

end

section
theorem noCoordinate {A B p : ℕ} (hp : p.Prime) (hd : p ∣ A^8+B^8)
    (h : ¬ p ∣ Nat.gcd A B) : ¬ p ∣ A ∧ ¬ p ∣ B := by
  constructor
  · intro ha
    have hb := (Nat.dvd_add_iff_right (dvd_pow ha (by decide : (8:ℕ)≠0))).mpr hd
    exact h (Nat.dvd_gcd ha (hp.dvd_of_dvd_pow hb))
  · intro hb
    have ha := (Nat.dvd_add_iff_left (dvd_pow hb (by decide : (8:ℕ)≠0))).mpr hd
    exact h (Nat.dvd_gcd (hp.dvd_of_dvd_pow ha) hb)

/-- An even positive sum divisible by an odd number is at least twice that number. -/
theorem sumLimit {q x y M : ℕ} (hq : Odd q) (hx : x ≤ M) (hy : y ≤ M) (hp : 0 < x)
    (he : Even x) (hf : Even y) (hz : (x : ZMod q)+y=0) : q ≤ M := by
  rw [←Nat.cast_add,ZMod.natCast_eq_zero_iff] at hz
  have hd := hq.coprime_two_right.mul_dvd_of_dvd_of_dvd hz (even_iff_two_dvd.mp (he.add hf))
  have := Nat.le_of_dvd (by omega : 0 < x+y) hd
  omega

theorem differenceLimit {q x y M : ℕ} (hx : x ≤ M) (hy : y ≤ M) (hne : x ≠ y)
    (hz : (x : ZMod q) = y) : q ≤ M := by
  by_contra! h
  exact hne ((ZMod.natCast_eq_natCast_iff x y q).mp hz |>.eq_of_lt_of_lt (by omega) (by omega))

theorem crossLimit {q A B C D : ℕ} (hq : Odd q)
    (ha : Odd A) (hb : Even B) (hc : Odd C) (hd : Even D)
    (pd : 0 < D) (ac : A < C) (db : D < B)
    (rel :
      ((↑((B*C)^2 : ℕ) : ZMod q) = ↑((A*D)^2 : ℕ) ∨
      (↑((B*C)^2 : ℕ) : ZMod q) + ↑((A*D)^2 : ℕ) = 0 ∨
      (↑((A*C)^2 : ℕ) : ZMod q) = ↑((B*D)^2 : ℕ) ∨
      (↑(A*D^3 : ℕ) : ZMod q) + ↑(B*C^3 : ℕ) = 0 ∨
      (↑(A^3*D : ℕ) : ZMod q) + ↑(B^3*C : ℕ) = 0)) :
    q ≤ (max B C)^4 := by
  let M := max B C
  have bm : B ≤ M := le_max_left _ _
  have cm : C ≤ M := le_max_right _ _
  have am := ac.le.trans cm
  have dm := db.le.trans bm
  have pa := ha.pos
  have pb := pd.trans db
  have pc := hc.pos
  have square {x y : ℕ} (hx : x ≤ M) (hy : y ≤ M) : (x*y)^2 ≤ M^4 := by
    calc
      _ ≤ (M*M)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul hx hy) _
      _ = _ := by ring
  have cube {x y : ℕ} (hx : x ≤ M) (hy : y ≤ M) : x*y^3 ≤ M^4 := by
    calc
      _ ≤ M*M^3 := Nat.mul_le_mul hx (Nat.pow_le_pow_left hy _)
      _ = _ := by ring
  rcases rel with he|he|he|he|he
  · have hlt : A*D < B*C := calc
      A*D < C*B := Nat.mul_lt_mul_of_lt_of_lt ac db
      _ = _ := mul_comm _ _
    exact differenceLimit (square bm cm) (square am dm)
      (pow_lt_pow_left₀ hlt (by omega) (by decide : (2:ℕ) ≠ 0)).ne' he
  · exact sumLimit hq (square bm cm) (square am dm) (by positivity)
      ((hb.mul_right C).pow_of_ne_zero (by decide)) ((hd.mul_left A).pow_of_ne_zero (by decide)) he
  · have hn : (A*C)^2 ≠ (B*D)^2 := by
      intro h
      have hh : Odd ((A*C)^2) := (ha.mul hc).pow
      rw [h] at hh
      exact (Nat.not_even_iff_odd.mpr hh) ((hb.mul_right D).pow_of_ne_zero (by decide))
    exact differenceLimit (square am cm) (square bm dm) hn he
  · exact sumLimit hq (cube am dm) (cube bm cm) (by positivity)
      ((hd.pow_of_ne_zero (by decide)).mul_left A) (hb.mul_right _) he
  · exact sumLimit hq (by rw [mul_comm]; exact cube dm am) (by rw [mul_comm]; exact cube cm bm)
      (by positivity) (hd.mul_left _) ((hb.pow_of_ne_zero (by decide)).mul_right C) he

/-- A prime power not meeting a common divisor of either representation is
strictly below the square root of the common value. -/
theorem smallPower {A B C D p k : ℕ} (ha : Odd A) (hb : Even B) (hc : Odd C) (hd : Even D)
    (pd : 0 < D) (ac : A < C) (db : D < B) (eq : A^8+B^8=C^8+D^8)
    (hp : p.Prime) (hk : 0 < k) (hdiv : p^k ∣ A^8+B^8)
    (h1 : ¬ p ∣ Nat.gcd A B) (h2 : ¬ p ∣ Nat.gcd C D) :
    (p^k)^2 < A^8+B^8 := by
  have hpn := dvd_trans (dvd_pow_self p hk.ne') hdiv
  have ho : Odd (A^8+B^8) := ha.pow.add_even (hb.pow_of_ne_zero (by decide))
  have odd := ho.of_dvd_nat hdiv
  have hpt : ¬p ∣ 2 := by
    intro h
    have d := (Nat.dvd_prime Nat.prime_two).mp h
    have hpo := ho.of_dvd_nat hpn
    rcases d with d|rfl
    · exact hp.ne_one d
    · exact (by decide : ¬Odd (2:ℕ)) hpo
  obtain ⟨ua,ub⟩ := noCoordinate hp hpn h1
  have uc := (noCoordinate hp (eq ▸ hpn) h2).1
  have ht : IsUnit (2 : ZMod (p^k)) := by
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hpt
  have link := crossRelations hp hk (D := (D : ZMod (p^k))) ht
    ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr ua)
    ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr ub)
    ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr uc)
    (by rw [←Nat.cast_pow,←Nat.cast_pow,←Nat.cast_add,ZMod.natCast_eq_zero_iff]; exact hdiv)
    (by rw [←Nat.cast_pow,←Nat.cast_pow,←Nat.cast_add,ZMod.natCast_eq_zero_iff,←eq]; exact hdiv)
  have bd := crossLimit odd ha hb hc hd pd ac db (by push_cast; exact link)
  apply (Nat.pow_le_pow_left bd 2).trans_lt
  rw [←pow_mul]
  change (max B C)^8 < _
  rcases le_total B C with h|h
  · rw [max_eq_right h,eq]
    exact Nat.lt_add_of_pos_right (by positivity)
  · rw [max_eq_left h]
    exact Nat.lt_add_of_pos_left (pow_pos ha.pos _)

end

section
open Finset

/-- A primitive representation at p gives an element of order 16. -/
theorem oneModSixteen {A B p : ℕ} (hp : p.Prime) (ho : Odd p) (h : p ∣ A^8+B^8)
    (hu : ¬ p ∣ Nat.gcd A B) : 16 ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨pa,pb⟩ := noCoordinate hp h hu
  have a : (A : ZMod p) ≠ 0 := by rwa [ne_eq,ZMod.natCast_eq_zero_iff]
  have b : (B : ZMod p) ≠ 0 := by rwa [ne_eq,ZMod.natCast_eq_zero_iff]
  have odd : (2 : ZMod p) ≠ 0 := by
    have nd : ¬p ∣ 2 := by
      intro hd
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with hh|rfl
      · exact hp.ne_one hh
      · exact (by decide : ¬Odd (2:ℕ)) ho
    simpa only [ne_eq,Nat.cast_ofNat] using (mt (ZMod.natCast_eq_zero_iff 2 p).mp nd)
  have e : (A:ZMod p)^8+(B:ZMod p)^8=0 := by
    rw [←Nat.cast_pow,←Nat.cast_pow,←Nat.cast_add,ZMod.natCast_eq_zero_iff]
    exact h
  let r := (A:ZMod p)/B
  have er : r^8 = -1 := by
    dsimp only [r]
    rw [div_pow,div_eq_iff (pow_ne_zero _ b)]
    linear_combination e
  have ne : ¬ r ^ (2^3) = 1 := by
    change ¬ r^8 = 1
    rw [er]
    intro h'
    exact odd (by linear_combination -h')
  have yes : r ^ (2^(3+1)) = 1 := by
    change r^(8*2) = 1
    rw [pow_mul,er]
    norm_num
  have o : orderOf r = 16 := orderOf_eq_prime_pow ne yes
  rw [←o]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (div_ne_zero a b))

theorem atLeastThree {N : ℕ} (hn : 1 < N)
    (small : ∀ p : ℕ, ∀ k : ℕ, Nat.Prime p → 0 < k → p^k ∣ N → (p^k)^2 < N) :
    3 ≤ N.primeFactors.card := by
  have hn' : N ≠ 0 := by omega
  have h := Nat.prod_factorization_pow_eq_self hn'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  have s (p : ℕ) (hp : p ∈ N.primeFactors) : (p^N.factorization p)^2 < N := by
    obtain ⟨h1,h2,h3⟩ := Nat.mem_primeFactors.mp hp
    exact small p _ h1 (h1.factorization_pos_of_dvd h3 h2) (Nat.ordProj_dvd N p)
  by_contra! hle
  have cases : N.primeFactors.card=0 ∨ N.primeFactors.card=1 ∨ N.primeFactors.card=2 := by omega
  rcases cases with hc|hc|hc
  · have := Nat.primeFactors_eq_empty.mp (card_eq_zero.mp hc)
    omega
  · obtain ⟨p,hp⟩ := card_eq_one.mp hc
    have u := s p (by simp [hp])
    rw [hp,prod_singleton] at h
    rw [h] at u
    nlinarith
  · obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp hc
    have u := s p (by simp [he])
    have v := s q (by simp [he])
    rw [he,prod_insert (by simpa using hpq),prod_singleton] at h
    have z := Nat.mul_lt_mul_of_lt_of_lt u v
    rw [←mul_pow,h,pow_two] at z
    exact (lt_irrefl _ z)

theorem primitiveConsequences {A B C D : ℕ} (ha : Odd A) (hb : Even B) (hc : Odd C) (hd : Even D)
    (pd : 0 < D) (ac : A < C) (db : D < B) (eq : A^8+B^8=C^8+D^8)
    (hu : Nat.Coprime (Nat.gcd A B) (Nat.gcd C D)) :
    (∀ p ∈ (A^8+B^8).primeFactors, 16 ∣ p-1) ∧
    ((∃ p : ℕ, p.Prime ∧ 17 ≤ p ∧ p^8 ∣ A^8+B^8 ∧
      (p ∣ Nat.gcd A B ∨ p ∣ Nat.gcd C D)) ∨
     (Nat.Coprime A B ∧ Nat.Coprime C D ∧ 3 ≤ (A^8+B^8).primeFactors.card ∧
      ∀ p k : ℕ, p.Prime → 0 < k → p^k ∣ A^8+B^8 → (p^k)^2 < A^8+B^8)) := by
  have pa := ha.pos
  have pb := pd.trans db
  have hn : 1 < A^8+B^8 := by have := pow_pos pa 8; have := pow_pos pb 8; omega
  have mods (p : ℕ) (h : p ∈ (A^8+B^8).primeFactors) : 16 ∣ p-1 := by
    obtain ⟨hp,div,_⟩ := Nat.mem_primeFactors.mp h
    have ho : Odd (A^8+B^8) := ha.pow.add_even (hb.pow_of_ne_zero (by decide))
    have po := ho.of_dvd_nat div
    by_cases h1 : p ∣ Nat.gcd A B
    · have h2 : ¬p ∣ Nat.gcd C D := fun hh =>
        hp.ne_one (Nat.dvd_one.mp (hu.gcd_eq_one ▸ Nat.dvd_gcd h1 hh))
      exact oneModSixteen hp po (eq ▸ div) h2
    exact oneModSixteen hp po div h1
  refine ⟨mods,?_⟩
  by_cases h : Nat.Coprime A B ∧ Nat.Coprime C D
  · have bound (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hdiv : p^k ∣ A^8+B^8) :
        (p^k)^2 < A^8+B^8 := smallPower ha hb hc hd pd ac db eq hp hk hdiv
      (by rw [h.1.gcd_eq_one]; exact hp.not_dvd_one) (by rw [h.2.gcd_eq_one]; exact hp.not_dvd_one)
    exact Or.inr ⟨h.1,h.2,atLeastThree hn bound,bound⟩
  left
  have ex : ∃ p : ℕ, p.Prime ∧ (p ∣ Nat.gcd A B ∨ p ∣ Nat.gcd C D) := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one] at h
    by_cases he : Nat.gcd A B = 1
    · exact ⟨_,Nat.minFac_prime (show Nat.gcd C D ≠ 1 from fun he' => h ⟨he,he'⟩),
        Or.inr (Nat.minFac_dvd _)⟩
    exact ⟨_,Nat.minFac_prime he,Or.inl (Nat.minFac_dvd _)⟩
  obtain ⟨p,hp,e⟩ := ex
  have pow {x y : ℕ} (hd : p ∣ Nat.gcd x y) : p^8 ∣ x^8+y^8 :=
    dvd_add (pow_dvd_pow_of_dvd (hd.trans (Nat.gcd_dvd_left _ _)) _)
      (pow_dvd_pow_of_dvd (hd.trans (Nat.gcd_dvd_right _ _)) _)
  have div : p^8 ∣ A^8+B^8 := e.elim pow (fun h => eq.symm ▸ pow h)
  have hm := mods p (Nat.mem_primeFactors.mpr
    ⟨hp,(dvd_pow_self p (by decide : (8:ℕ)≠0)).trans div,by omega⟩)
  have hpt := hp.two_le
  have hq := Nat.le_of_dvd (by omega : 0 < p-1) hm
  exact ⟨p,hp,by omega,div,e⟩

end

section
/-- Cancel the common factor of all four entries while retaining the square
congruence, since the common factor is odd. -/
theorem cancelAll {A B C D : ℕ} (ha : Odd A) (hb : Even B) (hc : Odd C) (hd : Even D)
    (pd : 0 < D) (ac : A < C) (db : D < B) (eq : A^8+B^8=C^8+D^8)
    (gap : 1024 ∣ C^2-A^2) :
    ∃ a b c d : ℕ, Odd a ∧ Even b ∧ Odd c ∧ Even d ∧ 0 < d ∧ a < c ∧ d < b ∧
      a^8+b^8=c^8+d^8 ∧ 1024 ∣ c^2-a^2 ∧
      Nat.Coprime (Nat.gcd a b) (Nat.gcd c d) := by
  let g := Nat.gcd (Nat.gcd A B) (Nat.gcd C D)
  have eg : Nat.gcd (Nat.gcd A B) (Nat.gcd C D) = g := rfl
  have ga : g ∣ A := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have gb : g ∣ B := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have gc : g ∣ C := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have gd : g ∣ D := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have go := ha.of_dvd_nat ga
  have pg := go.pos
  obtain ⟨a,ae⟩ := ga
  obtain ⟨b,be⟩ := gb
  obtain ⟨c,ce⟩ := gc
  obtain ⟨d,de⟩ := gd
  rw [ae] at ha
  rw [be] at hb
  rw [ce] at hc
  rw [de] at hd pd
  rw [ae,ce] at ac
  rw [de,be] at db
  rw [ae,be,ce,de,mul_pow,mul_pow,mul_pow,mul_pow,←Nat.left_distrib,←Nat.left_distrib] at eq
  rw [ae,ce,mul_pow,mul_pow,←Nat.mul_sub] at gap
  rw [ae,be,ce,de,Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left] at eg
  refine ⟨a,b,c,d,ha.of_dvd_nat (dvd_mul_left _ _),?_,hc.of_dvd_nat (dvd_mul_left _ _),?_,
    pos_of_mul_pos_right pd (Nat.zero_le _),Nat.lt_of_mul_lt_mul_left ac,
    Nat.lt_of_mul_lt_mul_left db,Nat.mul_left_cancel (pow_pos pg 8) eq,?_,?_⟩
  · exact even_iff_two_dvd.mpr (go.coprime_two_left.dvd_of_dvd_mul_left (even_iff_two_dvd.mp hb))
  · exact even_iff_two_dvd.mpr (go.coprime_two_left.dvd_of_dvd_mul_left (even_iff_two_dvd.mp hd))
  · have cp : Nat.Coprime 1024 (g^2) := (go.coprime_two_left.pow_right 2).pow_left 10
    exact cp.dvd_of_dvd_mul_left gap
  · exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.mul_left_cancel pg (eg.trans (Nat.mul_one g).symm))

theorem largeGap {a c : ℕ} (ha : Odd a) (hc : Odd c) (ac : a < c)
    (gap : 1024 ∣ c^2-a^2) :
    257 ≤ c ∧ (512 ∣ c-a ∨ 512 ∣ c+a) := by
  have e : c^2-a^2=(c-a)*(c+a) := by
    rw [sq,sq,Nat.sub_mul,Nat.mul_add,Nat.mul_add,mul_comm c a]
    omega
  rw [e] at gap
  have ao := Nat.odd_iff.mp ha
  have co := Nat.odd_iff.mp hc
  have s (x y : ℕ) (h : x%4=2) (d : 1024 ∣ x*y) : 512 ∣ y := by
    let r := x/2
    have hr : Odd r := Nat.odd_iff.mpr (by dsimp only [r]; omega)
    have er : x = 2*r := by dsimp only [r]; omega
    rw [er,mul_assoc] at d
    have he : 512 ∣ r*y := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp d
    exact (show Nat.Coprime 512 r from hr.coprime_two_left.pow_left 9).dvd_of_dvd_mul_left he
  have alt : 512 ∣ c-a ∨ 512 ∣ c+a := by
    by_cases h : (c-a)%4=2
    · exact Or.inr (s _ _ h gap)
    · rw [mul_comm] at gap
      exact Or.inl (s _ _ (by omega : (c+a)%4=2) gap)
  exact ⟨by omega,alt⟩

theorem restore {x y v m : ℕ} (py : 0 < y) (yx : y < x) (hv : Odd v) (pm : 0 < m)
    (dm : 16 ∣ m) (hs : IsSquare (v^2+64*m))
    (h : x^8 = y^8 + m*(v^2+32*m)*((v^2+32*m)^2+(32*m)^2)) :
    ∃ A B C D : ℕ, Odd A ∧ Even B ∧ Odd C ∧ Even D ∧ 0 < D ∧ A < C ∧ D < B ∧
      A^8+B^8=C^8+D^8 ∧ 1024 ∣ C^2-A^2 := by
  obtain ⟨u,hu⟩ := hs
  rw [←pow_two] at hu
  have odd : Odd (u^2) := hu ▸ hv.pow.add_even (by exact ⟨32*m, by omega⟩)
  have ho : Odd u := odd.of_dvd_nat (dvd_pow_self u (by decide : (2:ℕ)≠0))
  have vu : v < u := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  refine ⟨v,2*x,u,2*y,hv,even_iff_two_dvd.mpr (dvd_mul_right _ _),ho,
    even_iff_two_dvd.mpr (dvd_mul_right _ _),by omega,vu,by omega,?_,by omega⟩
  rw [mul_pow,mul_pow,h,show u^8=(u^2)^4 by ring,←hu]
  ring

end

section
/-- Search two sorted lists for an equality. Once an equality is encountered,
both positions stay fixed. In particular a genuine solution bounds the
positions at every step. -/
theorem mergeOut (N L : ℕ) (f : Fin L → ℕ)
    (ok : ∀ i : Fin L,
      let T := f i
      let z := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
        (fun _ z =>
          if (2*z.1)^8 < (2*z.2)^8+T then (z.1+1,z.2)
          else if (2*z.2)^8+T < (2*z.1)^8 then (z.1,z.2+1)
          else z) (2*N)
      2*N < z.1+z.2) : ∀ i : Fin L, ∀ b d : ℕ, 0 < b → 0 < d → b ≤ N → d ≤ N →
      (2*b)^8 ≠ (2*d)^8+f i := by
  intro i b d pb pd hb hd eq
  let T := f i
  specialize ok i
  change (2*b)^8 = (2*d)^8+T at eq
  let step := fun z : ℕ × ℕ =>
    if (2*z.1)^8 < (2*z.2)^8+T then (z.1+1,z.2)
    else if (2*z.2)^8+T < (2*z.1)^8 then (z.1,z.2+1)
    else z
  let R (n : ℕ) := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => step z) n
  have inv (n) : (R n).1 ≤ b ∧ (R n).2 ≤ d := by
    induction n with
    | zero => exact ⟨pb,pd⟩
    | succ n ih =>
      change (step (R n)).1 ≤ b ∧ (step (R n)).2 ≤ d
      unfold step
      split
      · rename_i h
        have := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 ih.2) 8
        exact ⟨Nat.lt_of_not_ge (fun he => by
          have := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 he) 8
          omega),ih.2⟩
      · split
        · rename_i h
          have := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 ih.1) 8
          exact ⟨ih.1,Nat.lt_of_not_ge (fun he => by
            have := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 he) 8
            omega)⟩
        · exact ih
  change 2*N < (R (2*N)).1+(R (2*N)).2 at ok
  have := inv (2*N)
  omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem noEarly : ∀ i : Fin 128, ∀ b d : ℕ, 0 < b → 0 < d → b ≤ 640 → d ≤ 640 →
    (2*b)^8 ≠ (2*d)^8+((257+2*i.val)^8-(255-2*i.val)^8) := by
  apply mergeOut 640 128 (fun i => (257+2*i.val)^8-(255-2*i.val)^8)
  decide +kernel

end

section
theorem larger {A B C D : ℕ} (ha : Odd A) (hb : Even B) (hc : Odd C) (hd : Even D)
    (pd : 0 < D) (ac : A < C) (db : D < B) (eq : A^8+B^8=C^8+D^8)
    (lo : 257 ≤ C) (alt : 512 ∣ C-A ∨ 512 ∣ C+A) : 513 ≤ C := by
  by_contra! h
  have pa := ha.pos
  have oc := Nat.odd_iff.mp hc
  have s : C+A=512 := by omega
  have ub : B < 1280 := by
    by_contra! hB
    have low := Nat.pow_le_pow_left hB 7
    have high := Nat.pow_le_pow_left (by omega : C ≤ 512) 8
    have gap : B^7+D^8 ≤ B^8 := calc
      _ ≤ B^7+B^7*D := by rw [pow_succ D 7]; gcongr
      _ = B^7*(D+1) := by ring
      _ ≤ B^7*B := Nat.mul_le_mul_left _ db
      _ = _ := by ring
    norm_num at low high
    omega
  let i : Fin 128 := ⟨(C-257)/2,by omega⟩
  have ec : 257+2*i.val=C := by dsimp only [i]; omega
  have ea : 255-2*i.val=A := by dsimp only [i]; omega
  obtain ⟨b,eb⟩ := even_iff_two_dvd.mp hb
  obtain ⟨d,ed⟩ := even_iff_two_dvd.mp hd
  apply noEarly i b d (by omega) (by omega) (by omega) (by omega)
  rw [ea,ec,←eb,←ed]
  have := Nat.pow_le_pow_left ac.le 8
  omega

end

/-- Some prime occurs in both entries on one side. It occurs to at least
the eighth power in the total. Any prime power at least the square root
of the total must also come from a shared prime on one side. -/
def H1 : Prop := ∀ A B C D : ℕ, Odd A → Even B → Odd C → Even D → 0 < D →
    A < C → D < B → 513 ≤ C → (512 ∣ C-A ∨ 512 ∣ C+A) →
    Nat.Coprime (Nat.gcd A B) (Nat.gcd C D) →
    (∀ p ∈ (A^8+B^8).primeFactors, 16 ∣ p-1) →
    (∃ p : ℕ, p.Prime ∧ 17 ≤ p ∧ p^8 ∣ A^8+B^8 ∧
        (p ∣ Nat.gcd A B ∨ p ∣ Nat.gcd C D)) →
    (∀ p k : ℕ, p.Prime → 0 < k → p^k ∣ A^8+B^8 → A^8+B^8 ≤ (p^k)^2 →
        p ∣ Nat.gcd A B ∨ p ∣ Nat.gcd C D) →
    A^8+B^8 ≠ C^8+D^8

/-- Both representations are primitive. At least three primes must contribute
and no single prime contributes even the square root of the total. -/
def H2 : Prop := ∀ A B C D : ℕ, Odd A → Even B → Odd C → Even D → 0 < D →
    A < C → D < B → 513 ≤ C → (512 ∣ C-A ∨ 512 ∣ C+A) →
    Nat.Coprime A B → Nat.Coprime C D →
    (∀ p ∈ (A^8+B^8).primeFactors, 16 ∣ p-1) →
    3 ≤ (A^8+B^8).primeFactors.card →
    (∀ p k : ℕ, p.Prime → 0 < k → p^k ∣ A^8+B^8 → (p^k)^2 < A^8+B^8) →
    A^8+B^8 ≠ C^8+D^8

theorem main : H1 → H2 → OMA.R_mse_4498168_R1_H2_R1.H2 := by
  intro h₁ h₂ x y v m py yx hv pm dm hs
  dsimp only
  intro he
  obtain ⟨A,B,C,D,ha,hb,hc,hd,pd,ac,db,eq,gap⟩ := restore py yx hv pm dm hs he
  obtain ⟨a,b,c,d,ha,hb,hc,hd,pd,ac,db,eq,gap,hu⟩ := cancelAll ha hb hc hd pd ac db eq gap
  obtain ⟨lo,alt⟩ := largeGap ha hc ac gap
  have big := larger ha hb hc hd pd ac db eq lo alt
  obtain ⟨mods,case1|⟨ca,cb,many,bd⟩⟩ := primitiveConsequences ha hb hc hd pd ac db eq hu
  · apply h₁ a b c d ha hb hc hd pd ac db big alt hu mods case1 _ eq
    intro p k hp hk hdiv hlarge
    by_contra! h
    exact (smallPower ha hb hc hd pd ac db eq hp hk hdiv h.1 h.2).not_ge hlarge
  · exact h₂ a b c d ha hb hc hd pd ac db big alt ca cb mods many bd eq

end OMA.R_mse_4498168_R1_H2_R1_H2_R1
