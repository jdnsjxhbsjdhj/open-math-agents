import OMAReductions.R_oeis_a336280_R1

-- Reduction oeis-a336280.R1.H1.R1 of step oeis-a336280.R1.H1
-- Credit: @erubboli

/-!
Frobenius obstructions for the Wendt circulant. A prime divisor yields
adjacent p-th roots x and 1+x over an algebraic closure. Translation by
one cannot carry a root to a Frobenius conjugate: iterating p-1 times
would make p-1 zero in characteristic q. This also applies to x inverse.

If a conjugate of x is the inverse of 1+x, iteration acts instead by
the fractional transformation u ↦ 1/(1+u). The resulting Fibonacci
recurrence forces q to divide F_(p-1); its fixed points are excluded
separately. This leaves a Fibonacci-prime-divisor case and a separated
case in which neither orientation of the adjacent pair has such a return.
-/

namespace OMA.R_oeis_a336280_R1_H1_R1

open OMA.S_oeis_a336280 Matrix Finset

/-- The inverse return, with an additional integer divisibility constraint. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → ∀ hq : q.Prime, p < q → q % p ≠ 1 →
    (∀ k : ℕ, ¬ p ∣ q^k + 1) → q ∣ Nat.fib (p-1) →
    letI : Fact q.Prime := ⟨hq⟩
    ∀ x : AlgebraicClosure (ZMod q), x^p = 1 → (1+x)^p = 1 → x^2+x ≠ 1 →
      ∀ k : ℕ, x^(q^k)*(1+x) ≠ 1

/-- Separated adjacent pairs in both orientations. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → ∀ hq : q.Prime, p < q → q % p ≠ 1 →
    (∀ k : ℕ, ¬ p ∣ q^k + 1) →
    letI : Fact q.Prime := ⟨hq⟩
    ∀ x : AlgebraicClosure (ZMod q), x^p = 1 → (1+x)^p = 1 →
      (∀ y ∈ ({x,x⁻¹} : Set (AlgebraicClosure (ZMod q))),
        y ≠ 1 ∧ y^2+y ≠ 1 ∧ ∀ k : ℕ, y^(q^k) ≠ 1+y ∧ y^(q^k)*(1+y) ≠ 1) → False

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0512c2ae55cea7ec96fd2a71e2f39a5b35bd045b/proofs/oeis-a335970.lean (via LTS Wiki)
-- Credit: @BillyBlaz (row eigenvector identity and Vandermonde argument, adapted)
/-- Row eigenvector identity for the Wendt circulant. -/
lemma eig_sum {R : Type*} [CommRing R] (k : ℕ) (ω : R) (hω : ω ^ k = 1) (j : Fin k) :
    ∑ i : Fin k, ω ^ (i : ℕ) * ((k.choose ((i - j : Fin k) : ℕ) : ℕ) : R) =
      ((1 + ω) ^ k - 1) * ω ^ (j : ℕ) := by
  have : NeZero k := ⟨by have := j.2; omega⟩
  rw [← Equiv.sum_comp (Equiv.addRight j) (fun i : Fin k =>
    ω ^ (i : ℕ) * ((k.choose ((i - j : Fin k) : ℕ) : ℕ) : R))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have h1 : ∀ m : Fin k, ω ^ ((m + j : Fin k) : ℕ) = ω ^ (m : ℕ) * ω ^ (j : ℕ) := by
    intro m
    rw [Fin.val_add, ← pow_eq_pow_mod _ hω, pow_add]
  simp_rw [h1]
  have h2 : ∑ m : Fin k, ω ^ (m : ℕ) * ω ^ (j : ℕ) * ((k.choose (m : ℕ) : ℕ) : R)
      = (∑ m ∈ range k, ω ^ m * ((k.choose m : ℕ) : R)) * ω ^ (j : ℕ) := by
    rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun m => ω ^ m * ((k.choose m : ℕ) : R) *
      ω ^ (j : ℕ)) k]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [h2]
  congr 1
  have h3 := add_pow ω (1 : R) k
  rw [Finset.sum_range_succ] at h3
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at h3
  rw [add_comm (1 : R) ω, h3, hω]
  ring

lemma adjacent {p q : ℕ} (hp : p.Prime) [Fact q.Prime] (hlt : p < q)
    (hdiv : (q : ℤ) ∣ wendt p) :
    ∃ x : AlgebraicClosure (ZMod q), x^p = 1 ∧ (1+x)^p = 1 := by
  let K := AlgebraicClosure (ZMod q)
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p : K) := ⟨fun h => hlt.not_ge (Nat.le_of_dvd hp.pos
    ((CharP.cast_eq_zero_iff K q p).mp h))⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K p
  let C : Matrix (Fin p) (Fin p) K := Matrix.circulant (fun i : Fin p => (p.choose i.val : K))
  have hC : C.det = 0 := by
    have hz : (wendt p : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
    have h := congrArg (algebraMap (ZMod q) K) hz
    simp only [map_intCast, map_zero] at h
    change Int.castRingHom K (wendt p) = 0 at h
    rw [wendt, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_circulant] at h
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using h
  let V := Matrix.vandermonde (fun s : Fin p => ζ ^ (s : ℕ))
  have hV : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    exact Fin.ext (hζ.pow_inj a.isLt b.isLt hab)
  have root (s : Fin p) : (ζ ^ s.val)^p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hVC : V * C = Matrix.diagonal (fun s : Fin p => (1 + ζ ^ s.val) ^ p - 1) * V := by
    ext s j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [V, C, Matrix.vandermonde_apply, Matrix.circulant_apply]
    exact eig_sum p _ (root s) j
  have eq := congrArg Matrix.det hVC
  rw [Matrix.det_mul, Matrix.det_mul, hC, mul_zero, Matrix.det_diagonal] at eq
  have hz := (mul_eq_zero.mp eq.symm).resolve_right hV
  obtain ⟨s,_,hs⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨_, root s, sub_eq_zero.mp hs⟩

section Orbits

variable {K : Type} [Field K] {p q : ℕ} [Fact q.Prime]

lemma return_power (hp : p.Prime) (hlt : p < q) {x : K} (hx : x^p = 1) (k : ℕ) :
    x^((q^k)^(p-1)) = x := by
  have hq := (Fact.out : q.Prime)
  have hc : q.Coprime p := (Nat.coprime_primes hq hp).mpr hlt.ne'
  have h := Nat.ModEq.pow_card_sub_one_eq_one hp (hc.pow_left k)
  simpa using pow_eq_pow_of_modEq h hx

variable [CharP K q]

lemma no_translate (hp : p.Prime) (hlt : p < q) {x : K} (hx : x^p = 1) (k : ℕ) :
    x^(q^k) ≠ 1+x := by
  intro he
  have step (n : ℕ) : x^((q^k)^n) = (n:K) + x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, ih, add_pow_char_pow, he,
        ← iterateFrobenius_def, map_natCast, Nat.cast_succ]
      ring
  have eq := step (p-1)
  rw [return_power hp hlt hx k] at eq
  have hz : ((p-1 : ℕ) : K) = 0 := by linear_combination -eq
  have hp' := hp.two_le
  exact (show ¬ q ≤ p-1 by omega)
    (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff K q _).mp hz))

lemma no_fixed {q : ℕ} (hp : p.Prime) (hns : q % p ≠ 1) {x : K} (hx : x^p = 1) (hne : x ≠ 1) :
    x^q ≠ x := by
  intro he
  have : Fact p.Prime := ⟨hp⟩
  have prim : IsPrimitiveRoot x p := by
    have h := IsPrimitiveRoot.orderOf x
    rwa [orderOf_eq_prime hx hne] at h
  apply hns
  exact prim.pow_inj (Nat.mod_lt q hp.pos) hp.one_lt (by rw [← pow_eq_pow_mod _ hx, he, pow_one])

lemma separated (hp : p.Prime) (hlt : p < q) (hns : q % p ≠ 1) (ho : Odd p)
    {x : K} (hx : x^p = 1) (hy : (1+x)^p = 1) : x ≠ 1 ∧ x^2+x ≠ 1 := by
  have add : (1+x)^q = 1 + x^q := by simpa using add_pow_char_pow (1 : K) x q 1
  have hx0 : x ≠ 0 := by rintro rfl; simp [hp.ne_zero] at hx
  have ne : x ≠ 1 := by
    intro he
    apply no_fixed hp hns hy (by simpa using hx0)
    rw [add, he, one_pow]
  refine ⟨ne,?_⟩
  intro h
  have hf : (x^q)^2 + x^q = 1 := by
    have hf := congrArg (frobenius K q) h
    rw [map_add, map_pow, map_one, frobenius_def] at hf
    exact hf
  have eq : (x^q-x)*(x^q+x+1) = 0 := by linear_combination hf - h
  have hh := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr (no_fixed hp hns hx ne))
  have hq : x^q = -(1+x) := by linear_combination hh
  have hbad : (-1 : K) = 1 := by
    calc
      (-1 : K) = (x^q)^p := by rw [hq, ho.neg_pow, hy]
      _ = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow]
  have ht : ((2:ℕ):K) = 0 := by push_cast; linear_combination -hbad
  have := Nat.le_of_dvd (by decide : 0 < 2) ((CharP.cast_eq_zero_iff K q _).mp ht)
  have := hp.two_le
  omega

lemma fibonacci_return (hp : p.Prime) (hlt : p < q) {x : K} (hx : x^p = 1)
    (hfixed : x^2+x ≠ 1) {k : ℕ} (h : x^(q^k)*(1+x) = 1) : q ∣ Nat.fib (p-1) := by
  let y (n : ℕ) := x^((q^k)^n)
  have step (n : ℕ) : y (n+1) * (1 + y n) = 1 := by
    have hh := congrArg (fun a : K => a ^ (q^(k*n))) h
    rw [mul_pow, add_pow_char_pow, one_pow, pow_mul q k n] at hh
    unfold y
    rw [pow_succ', pow_mul x]
    exact hh
  let A (n : ℕ) := (Nat.fib (n+1) : K)*x + Nat.fib n*(1-x)
  let B (n : ℕ) := (Nat.fib n : K)*x + Nat.fib (n+1)
  have rep (n : ℕ) : y n * B n = A n := by
    induction n with
    | zero => simp [A,B,y]
    | succ n ih =>
      have ha : A (n+1) = B n := by
        unfold A B
        rw [Nat.fib_add_two, Nat.cast_add]
        ring
      have hb : B (n+1) = B n + A n := by
        unfold B A
        rw [Nat.fib_add_two, Nat.cast_add]
        ring
      rw [ha,hb,← ih,← one_add_mul,← mul_assoc,step,one_mul]
  have ht := rep (p-1)
  dsimp only [y,A,B] at ht
  rw [return_power hp hlt hx k] at ht
  have hc : (Nat.fib (p-1) : K) * (x^2+x-1) = 0 := by linear_combination ht
  exact (CharP.cast_eq_zero_iff K q _).mp ((mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hfixed))

end Orbits

theorem main : H1 → H2 → OMA.R_oeis_a336280_R1.H1 := by
  intro exceptional generic p q hp hq hlt noNeg hdiv
  have : Fact q.Prime := ⟨hq⟩
  by_contra hns
  have ho : Odd p := hp.odd_of_ne_two (fun he => noNeg 0 (by rw [he, pow_zero]))
  obtain ⟨x,hx,hy⟩ := adjacent hp hlt hdiv
  apply generic p q hp hq hlt hns noNeg x hx hy
  intro y hmem
  have hroot : y^p = 1 ∧ (1+y)^p = 1 := by
    rcases Set.mem_insert_iff.mp hmem with he | he
    · rw [he]; exact ⟨hx,hy⟩
    rw [Set.mem_singleton_iff.mp he]
    have hx0 : x ≠ 0 := by intro e; rw [e,zero_pow hp.ne_zero] at hx; exact zero_ne_one hx
    rw [inv_pow, hx, inv_one, show 1+x⁻¹ = (1+x)/x by field_simp; ring,div_pow,hy,hx]
    simp
  obtain ⟨hne,hf⟩ := separated hp hlt hns ho hroot.1 hroot.2
  refine ⟨hne,hf,fun k => ⟨no_translate hp hlt hroot.1 k,?_⟩⟩
  intro h
  exact exceptional p q hp hq hlt hns noNeg (fibonacci_return hp hlt hroot.1 hf h)
    y hroot.1 hroot.2 hf k h

end OMA.R_oeis_a336280_R1_H1_R1
