import OMAStatements.S_oeis_a190213

/-!
# A190213. A size bound for every complementary factor

For @jarrettbranch's formulation of the OEIS conjecture, suppose the odd
exponent m survives both tests and M = 2^m - 1 is composite. The first
test makes m divide the exponent E of the second. Consequently 2 and
m-2 are both E-th roots of unity modulo M. At a prime factor q of M
their orders divide the same g, computed using only the cofactor C = M/q.

A rectangle of distinct products 2^i (m-2)^j below q gives a lower
bound for g. Its upper bound is strictly less than m C^2. Combining
these yields m <= 4 C^2 (floor(log2 m)+1) + 2 C. In particular every
fixed cofactor leaves only finitely many possible exponents.

The companion argument counts the roots in the prime field. The local
tests also retain prime power information, even at repeated factors.
-/

namespace MTest

/-- When a prime does not divide the exponent, the order modulo its power
already divides the prime minus one. -/
theorem localOrder {q a x E : ℕ} (hp : q.Prime) (ha : 0 < a) (hE : ¬ q ∣ E)
    (h : x^E ≡ 1 [MOD q^a]) : x^(Nat.gcd (q-1) E) ≡ 1 [MOD q^a] := by
  have ep : 0 < E := Nat.pos_of_ne_zero (fun e => hE (e ▸ dvd_zero q))
  have cp : Nat.Coprime x (q^a) := by
    apply Nat.coprime_of_mul_modEq_one (x^(E-1))
    rw [← pow_succ', Nat.sub_add_cancel ep]
    exact h
  have ht := Nat.ModEq.pow_totient cp
  rw [Nat.totient_prime_pow hp ha] at ht
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one,
    ← orderOf_dvd_iff_pow_eq_one] at h ht ⊢
  have cop : Nat.Coprime (orderOf (x : ZMod (q^a))) (q^(a-1)) :=
    (Nat.Coprime.of_dvd_left h (hp.coprime_iff_not_dvd.mpr hE).symm).pow_right _
  exact Nat.dvd_gcd (cop.dvd_of_dvd_mul_left ht) h

end MTest
namespace MTest

theorem mult {m M : ℕ} (h : m ∣ (M-1)^2) :
    m ∣ (M-1)*(1+M*(m-1)) := by
  by_cases hm : m = 0
  · subst m; simp at h; simp [h]
  by_cases hM : M = 0
  · simp [hM]
  rw [show 1+M*(m-1)=m+(M-1)*(m-1) by
        rw [Nat.sub_mul,one_mul];have := Nat.mul_le_mul_right (m-1) (by omega : 1 ≤ M)
        rw [one_mul] at this;omega,
      mul_add, ← mul_assoc, ← sq]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left h _)

theorem reduced {m M q C a : ℕ} (hp : q.Prime) (ha : 0<a) (hc : 0<C)
    (eq : M=q^a*C) (x : ℕ) (pow : x^((M-1)*(1+M*(m-1))) ≡ 1 [MOD M]) :
    x^(Nat.gcd (q-1) ((C-1)*(1+C*(m-1)))) ≡ 1 [MOD q^a] := by
  have d : q^a ∣ M := ⟨C,eq⟩
  have qd := (dvd_pow_self q ha.ne').trans d
  have hM : 0 < M := by rw [eq];exact Nat.mul_pos (pow_pos hp.pos _) hc
  have hE : ¬ q ∣ (M-1)*(1+M*(m-1)) := by
    intro bad
    apply hp.not_dvd_one
    rcases hp.dvd_mul.mp bad with f|f
    · have w : q ∣ M-1+1 := by rwa [Nat.sub_add_cancel hM]
      exact (Nat.dvd_add_right f).mp w
    · exact (Nat.dvd_add_left (dvd_mul_of_dvd_left qd (m-1))).mp f
  have eq1 : M ≡ C [MOD q-1] := by
    have z := ((Nat.modEq_sub (a:=q) (b:=1) hp.one_le).pow a).mul_right C
    simpa only [eq, one_pow, one_mul] using z
  have t : (M-1)*(1+M*(m-1)) ≡ (C-1)*(1+C*(m-1)) [MOD q-1] :=
    (eq1.sub_right hM hc).mul ((eq1.mul_right (m-1)).add_left 1)
  have b := localOrder hp ha hE (pow.of_dvd d)
  rw [Nat.gcd_comm (q-1),t.gcd_eq,Nat.gcd_comm] at b
  exact b
end MTest

namespace MTest

private theorem strip_two {p a d : ℕ} (hp : p.Prime) (ho : Odd p)
    (pd : p^a ∣ d+1) (h : d+1 ∣ (2^(d+1)-2)^2) : p^a ∣ (2^d-1)^2 := by
  have p2 : ¬p ∣ 2 := by
    intro hd
    have le2 := Nat.le_of_dvd (by decide : 0<2) hd
    have := hp.two_le
    obtain ⟨i,hi⟩ := ho
    omega
  have p2s : ¬p ∣ 2^2 := fun h2 => p2 (hp.dvd_of_dvd_pow h2)
  have factor : 2^(d+1)-2 = 2*((2:ℕ)^d-1) := by
    rw [pow_succ]
    have hpos : 0 < (2:ℕ)^d := by positivity
    omega
  have hh := pd.trans h
  rw [factor,mul_pow] at hh
  exact hp.prime.pow_dvd_of_dvd_mul_left a p2s hh

theorem wieferich {p a m : ℕ} (hp : p.Prime) (ho : Odd p) (ha : 0 < a) (hm : 0 < m)
    (pd : p^a ∣ m) (h : m ∣ (2^m-2)^2) : p^a ∣ (2^(p-1)-1)^2 := by
  obtain ⟨d,rfl⟩ : ∃ d, m=d+1 := ⟨m-1,by omega⟩
  have p2 : ¬p ∣ 2 := by
    intro hd
    have le2 := Nat.le_of_dvd (by decide : 0<2) hd
    have := hp.two_le
    obtain ⟨i,hi⟩ := ho
    omega
  have hd : ¬p ∣ d := by
    intro h0
    have hh : p ∣ d+1 := (dvd_pow_self p ha.ne').trans pd
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right h0).mpr hh)
  have stripped := strip_two hp ho pd h
  let X := (2:ℕ)^(p-1)
  have Xpos : 0 < X := by dsimp [X]; positivity
  have hX : X ≡ 1 [MOD p] := by
    have hh := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr p2).symm
    simpa [X,Nat.totient_prime hp] using hh
  have cross : (2^d-1) ∣ X^d-1 := by
    dsimp [X]
    rw [← pow_mul, Nat.mul_comm (p-1) d,pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  have high := stripped.trans (pow_dvd_pow_of_dvd cross 2)
  have gs (k : ℕ) : (∑ i ∈ Finset.range k, X^i) ≡ k [MOD p] := by
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      simpa only [Finset.sum_range_succ, one_pow, Nat.succ_eq_add_one] using ih.add (hX.pow k)
  let S := ∑ i ∈ Finset.range d, X^i
  have noS : ¬p ∣ S^2 := by
    intro hS
    have hz : S ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (hp.dvd_of_dvd_pow hS)
    exact hd (Nat.modEq_zero_iff_dvd.mp ((gs d).symm.trans hz))
  have prod : X^d-1 = S*(X-1) := by
    have he := geom_sum_mul_add (X-1) d
    rw [Nat.sub_add_cancel (by omega : 1 ≤ X)] at he
    change (∑ i ∈ Finset.range d, X^i)*(X-1)+1=X^d at he
    dsimp [S]
    omega
  rw [prod,mul_pow] at high
  exact hp.prime.pow_dvd_of_dvd_mul_left a noS high

theorem strong {p a m : ℕ} (hp : p.Prime) (ho : Odd p) (ha : 0 < a) (hm : 1 < m)
    (pd : p^a ∣ m) (h : m ∣ (2^m-2)^2) :
    p^a ∣ (2^(Nat.gcd (p-1) (m-1))-1)^2 := by
  have hx := wieferich hp ho ha (by omega : 0 < m) pd h
  obtain ⟨d,rfl⟩ : ∃ d, m=d+1 := ⟨m-1,by omega⟩
  have hy := strip_two hp ho pd h
  simp only [Nat.add_sub_cancel] at *
  rw [← Nat.pow_sub_one_gcd_pow_sub_one]
  let x := (2:ℕ)^(p-1)-1
  let y := (2:ℕ)^d-1
  change p^a ∣ x^2 at hx
  change p^a ∣ y^2 at hy
  change p^a ∣ (x.gcd y)^2
  have x0 : x≠0 := by
    have := hp.two_le
    have ht := Nat.one_lt_pow (show p-1 ≠ 0 by omega) (by decide : 1 < 2)
    dsimp [x]; omega
  have y0 : y≠0 := by
    have ht := Nat.one_lt_pow (show d ≠ 0 by omega) (by decide : 1 < 2)
    dsimp [y]; omega
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 x0)] at hx
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 y0)] at hy
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 (Nat.gcd_ne_zero_left x0))]
  simp only [Nat.factorization_pow, Nat.factorization_gcd x0 y0, Finsupp.smul_apply,
    Finsupp.inf_apply, smul_eq_mul] at hx hy ⊢
  omega

end MTest
namespace OMA.R_oeis_a190213_R1
open MTest OMA.S_oeis_a190213

/-- A rectangle of products below a prime power cannot exceed the common
exponent when that exponent divides the prime minus one. -/
def H1 : Prop := ∀ q a g x u v : ℕ, q.Prime → 0 < a → 0 < g → g ∣ q-1 →
  Odd x → 1 < x → 2^g ≡ 1 [MOD q^a] → x^g ≡ 1 [MOD q^a] →
  2^u*x^v < q^a → (u+1)*(v+1) ≤ g

/-- Find one obstructing prime power. The first sieve has exponents below
each p, and at q^a the exponent depends only on q, m and the complementary
factor C. For small C there is no modular powering left to do. -/
def H2 : Prop := ∀ m : ℕ, 3 < m → Odd m →
  (∀ p a : ℕ, p.Prime → 0 < a → p^a ∣ m → p^a ∣ (2^(Nat.gcd (p-1) (m-1))-1)^2) →
  ¬ (2^m-1).Prime →
  ∃ q a C : ℕ, q.Prime ∧ 0 < a ∧ 1 < C ∧ 2^m-1 = q^a*C ∧
    (4*C^2*(Nat.log 2 m + 1) + 2*C < m ∨
      (∃ u v : ℕ, 2^u*(m-2)^v < q^a ∧
        Nat.gcd (q-1) ((C-1)*(1+C*(m-1))) < (u+1)*(v+1)) ∨
      ¬ (m-2)^(Nat.gcd (q-1) ((C-1)*(1+C*(m-1)))) ≡ 1 [MOD q^a])

theorem size_bound (grid : H1) {q a C m : ℕ} (hp : q.Prime) (ha : 0 < a)
    (hc : 1 < C) (hm : 3 < m) (odd : Odd m)
    (eq : 2^m-1 = q^a*C)
    (one : 2^(Nat.gcd (q-1) ((C-1)*(1+C*(m-1)))) ≡ 1 [MOD q^a])
    (two : (m-2)^(Nat.gcd (q-1) ((C-1)*(1+C*(m-1)))) ≡ 1 [MOD q^a]) :
    m ≤ 4*C^2*(Nat.log 2 m + 1) + 2*C := by
  let g := Nat.gcd (q-1) ((C-1)*(1+C*(m-1)))
  have pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by have := hp.two_le;omega)
  have upper : g < C^2*m := by
    have small : 1+C*(m-1) ≤ C*m := by
      rw [Nat.mul_sub, mul_one]
      have : 0 < C*m := by positivity
      omega
    calc
      g ≤ (C-1)*(1+C*(m-1)) := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.gcd_dvd_right _ _)
      _ ≤ (C-1)*(C*m) := Nat.mul_le_mul_left _ small
      _ < C*(C*m) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = C^2*m := by ring
  have low : q^a ≤ 2^(m/2)*(m-2)^(2*C^2) := by
    by_contra! h
    have ox : Odd (m-2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd;omega)
    have mid := grid q a g (m-2) (m/2) (2*C^2) hp ha pos (Nat.gcd_dvd_left _ _)
      ox (by omega) one two h
    have below : C^2*m ≤ (m/2+1)*(2*C^2+1) := by
      calc
        _ ≤ C^2*(2*(m/2+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = (m/2+1)*(2*C^2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    exact (not_lt_of_ge (below.trans mid)) upper
  let k := Nat.log 2 m + 1
  have b : m-2 < 2^k := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_pow_succ_log_self (by decide) m)
  have max : q^a*C < 2^(m/2+k*(2*C^2)+C) := by
    rw [pow_add,pow_add, pow_mul]
    apply Nat.mul_lt_mul_of_le_of_lt _ (Nat.lt_two_pow_self (n:=C)) (by positivity)
    exact low.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b.le _))
  have z : 2^m ≤ 2^(m/2+k*(2*C^2)+C) := by omega
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp z
  change m ≤ 4*C^2*k+2*C
  rw [show 4*C^2*k=2*(k*(2*C^2)) by ring]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a190213.main := by
  intro grid obstruction m hm ho h
  by_cases low : m ≤ 3
  · have eq : m=3 := by have := Nat.odd_iff.mp ho; omega
    subst m; decide
  obtain ⟨first,second⟩ := h
  have sieve : ∀ p a : ℕ, p.Prime → 0 < a → p^a ∣ m → p^a ∣ (2^(Nat.gcd (p-1) (m-1))-1)^2 := by
    intro p a hp ha pd
    have oddp := ho.of_dvd_nat ((dvd_pow_self p ha.ne').trans pd)
    exact strong hp oddp ha hm pd first
  by_contra bad
  obtain ⟨q,a,C,hp,ha,hc,eq,obs⟩ := obstruction m (by omega) ho sieve bad
  have pos : 1 < 2^m-1 := by have := Nat.lt_two_pow_self (n:=m);omega
  have se : (m-2)^((2^m-1-1)*(1+(2^m-1)*(m-1))) ≡ 1 [MOD 2^m-1] := by
    change _ % _ = 1 % _
    rwa [Nat.mod_eq_of_lt pos]
  have h1 : 2^m ≡ 1 [MOD 2^m-1] := Nat.modEq_sub Nat.one_le_two_pow
  have div := mult (m:=m) (M:=2^m-1) (by rw [Nat.sub_sub];exact first)
  have he : 2^((2^m-1-1)*(1+(2^m-1)*(m-1))) ≡ 1 [MOD 2^m-1] := by
    obtain ⟨t,ht⟩ := div
    rw [ht,pow_mul]
    simpa only [one_pow] using h1.pow t
  have x := reduced hp ha (by omega) eq _ se
  have y := reduced hp ha (by omega) eq _ he
  rcases obs with h|⟨u,v,b,gap⟩|h
  · exact (not_lt_of_ge (size_bound grid hp ha hc (by omega) ho eq y x)) h
  · have ox : Odd (m-2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho;omega)
    have gp : 0 < q-1 := by have := hp.two_le;omega
    exact (not_lt_of_ge (grid q a _ (m-2) u v hp ha (Nat.gcd_pos_of_pos_left _ gp)
      (Nat.gcd_dvd_left _ _) ox (by omega) y x b)) gap
  · exact h x

end OMA.R_oeis_a190213_R1
