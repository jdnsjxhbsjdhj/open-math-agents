import OMAStatements.S_oeis_a373443

/-!
# Two prime quotients for the single hexagonal problem
Source: https://oeis.org/A373443
Credit: @MonMothma1ABY

Write H(x) = x(2x-1) and take the largest power of two m with 2m² ≤ n.
The first quotient at index k < m has to be prime. At the second scale
h = m/2 choose k+h whenever H(k+h) < n, and k-h otherwise. Switching by
height forces the odd quotient below 16h, so it too has to be prime.
The two hypotheses below are the remaining prime-pair problems.

The first scale and the earlier second-scale cofactor bound are discussed at
https://github.com/ddanila/lefttosolve/blob/main/problems/a373443/README.md
The practical multiplier argument uses the disjointness observation in
https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons
-/

namespace OMA.R_oeis_a373443_R2

open OMA.S_oeis_a373443 Finset

/-- Upper shift. A possible exception has two prime quotients at
indices k and k+h. Here 2h is the large binary scale. -/
def H1 : Prop :=
  ∀ h k p q : ℕ, (∃ e : ℕ, h = 2^e) → 200 ≤ h → k < 2*h →
    p.Prime → 4*h < p → p ≤ 4*k+4*h-1 →
    q.Prime → 2*h < q → q ≤ 14*h-5 → q % 4 = 3 →
    q+4*k+2*h = 2*p+1 → 1332329 < k*(2*k-1) + 2*h*p →
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1) + 2*h*p = a + b*(2*b-1)

/-- Lower shift. Only k in the final quarter of the residue interval
remains, with prime quotients at k and k-h. -/
def H2 : Prop :=
  ∀ h k p q : ℕ, (∃ e : ℕ, h = 2^e) → 200 ≤ h → 3*h < 2*k → k < 2*h →
    p.Prime → 4*h < p → p ≤ 5*h-3 →
    q.Prime → 12*h+5 ≤ q → q ≤ 16*h-11 → q % 4 = 1 →
    q+2*h+1 = 2*p+4*k → 2*p < 4*k+2*h-1 →
    1332329 < k*(2*k-1) + 2*h*p →
    ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1) + 2*h*p = a + b*(2*b-1)

/-- If the divisors of D cover [0,2D), multiplication by any t in [1,2D]
preserves this property. The remainder uses only divisors below t. -/
lemma extend_cover {D t : ℕ} (ht : 0 < t) (hle : t ≤ 2*D)
    (hc : ∀ m : ℕ, m < 2*D → ∃ s ⊆ D.divisors, ∑ d ∈ s, d = m) :
    ∀ m : ℕ, m < 2*(D*t) → ∃ s ⊆ (D*t).divisors, ∑ d ∈ s, d = m := by
  intro m hm
  have hD : 0 < D := by omega
  have hdt : 0 < D*t := Nat.mul_pos hD ht
  obtain ⟨r, hr, er⟩ := hc (m % t) ((Nat.mod_lt _ ht).trans_le hle)
  obtain ⟨s, hs, es⟩ := hc (m / t) ((Nat.div_lt_iff_lt_mul ht).mpr (by rwa [mul_assoc]))
  have hdis : Disjoint r (s.image (fun x => t*x)) := by
    rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    have hp := Nat.pos_of_mem_divisors (hs hy)
    have hm' := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hx
    rw [er] at hm'
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right t hp)) (hm'.trans_lt (Nat.mod_lt _ ht))
  refine ⟨r ∪ (s.image (fun x => t*x)), ?_, ?_⟩
  · intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hdt.ne'⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Nat.dvd_of_mem_divisors (hr hx)).trans (Nat.dvd_mul_right _ _)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [mul_comm D]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (hs hy))
  · rw [Finset.sum_union hdis, er, Finset.sum_image, ← Finset.mul_sum, es]
    · exact Nat.mod_add_div m t
    · exact fun _ _ _ _ he => Nat.mul_left_cancel ht he

lemma binary_cover (e : ℕ) :
    ∀ m : ℕ, m < 2*2^e → ∃ s ⊆ (2^e : ℕ).divisors, ∑ d ∈ s, d = m := by
  induction e with
  | zero =>
    intro m hm
    norm_num at hm
    interval_cases m
    · exact ⟨∅, empty_subset _, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ e ih =>
    rw [pow_succ]
    have h : 0 < (2:ℕ)^e := by positivity
    exact extend_cover (by decide) (by omega) ih

/-- An obstruction at scale D. At the first scale the quotient is below
8D. At the second it is odd and below 16D. Both force a prime. -/
lemma prime_test {D u : ℕ} (hD : 8 ≤ D) (hu : 0 < u)
    (hc : ∀ m : ℕ, m < 2*D → ∃ s ⊆ D.divisors, ∑ d ∈ s, d = m)
    (hsize : u ≤ 8*D ∨ (u % 2 = 1 ∧ u ≤ 16*D))
    (hfail : ¬IsPractical (D*u)) : 2*D < u ∧ u.Prime := by
  have hu' : 2*D < u := by
    by_contra! h
    exact hfail ⟨by positivity, fun m hm => extend_cover hu h hc m (by omega)⟩
  refine ⟨hu', ?_⟩
  by_contra hnp
  let a := u.minFac
  have ha : 2 ≤ a := (Nat.minFac_prime (by omega : u ≠ 1)).two_le
  have hsq : a^2 ≤ u := Nat.minFac_sq_le_self hu hnp
  have ha' : a ≤ 2*D := by
    have h : u ≤ 16*D := by omega
    nlinarith
  obtain ⟨b, hb⟩ := Nat.minFac_dvd u
  change u = a * b at hb
  have hbpos : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hu : 0 < a*b)
  have hab : b ≤ 2*(D*a) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < a)
    rw [← hb, show a*(2*(D*a)) = 2*D*a^2 by ring]
    rcases hsize with h | ⟨hodd, h⟩
    · exact h.trans (by nlinarith [Nat.mul_le_mul_left (2*D) (show 4 ≤ a^2 by nlinarith)])
    · have h3 : 3 ≤ a := by
        by_contra! hf
        rw [show a = 2 by omega] at hb
        omega
      exact h.trans (by nlinarith [Nat.mul_le_mul_left (2*D) (show 9 ≤ a^2 by nlinarith)])
  have hh := extend_cover hbpos hab (extend_cover (by omega : 0 < a) ha' hc)
  rw [hb, ← mul_assoc] at hfail
  exact hfail ⟨by positivity, fun m hm => hh m (by omega)⟩

/-- Exact increment of a hexagonal number, including at index zero. -/
lemma hex_add (k t : ℕ) (ht : 0 < t) :
    (k+t)*(2*(k+t)-1) = k*(2*k-1) + t*(4*k+2*t-1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [show 2*(k+1+t)-1 = 2*k+2*t+1 by omega,
        show 2*(k+1)-1 = 2*k+1 by omega,
        show 4*(k+1)+2*t-1 = 4*k+2*t+3 by omega]
    ring

/-- Choose a residue at a power of two by lifting a single binary digit. -/
lemma hex_root (n e : ℕ) :
    ∃ k : ℕ, k < 2^e ∧ k*(2*k-1) ≡ n [MOD 2^e] := by
  induction e with
  | zero => exact ⟨0, by decide, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ e ih =>
    obtain ⟨k,hk,he⟩ := ih
    let t := 2^e
    have ht : 0 < t := by unfold t; positivity
    rw [pow_succ]
    change k < t at hk
    change k*(2*k-1) ≡ n [MOD t] at he
    have h : ∃ j : ℕ, j < 2 ∧ k*(2*k-1) + t*j ≡ n [MOD t*2] := by
      have hc : k*(2*k-1) + t*((n/t + k*(2*k-1)/t)%2) ≡ n [MOD t*2] := by
        have hbase : k*(2*k-1) + t*(n/t + k*(2*k-1)/t) =
            n + t*2*(k*(2*k-1)/t) := by
          have hmod : k*(2*k-1)%t = n%t := he
          have hx := Nat.mod_add_div (k*(2*k-1)) t
          have hn := Nat.mod_add_div n t
          rw [mul_add, mul_assoc t 2, mul_left_comm t 2, two_mul (t*_)]
          omega
        refine ((Nat.mod_modEq _ 2).mul_left' t |>.add_left _).trans ?_
        rw [hbase]
        simp [Nat.ModEq]
      exact ⟨_, Nat.mod_lt _ (by decide : 0 < 2), hc⟩
    obtain ⟨j,hj,hh⟩ := h
    interval_cases j
    · refine ⟨k, by change k < t*2; omega, ?_⟩
      simpa using hh
    · refine ⟨k+t, by change k+t < t*2; omega, ?_⟩
      rw [hex_add k t ht]
      have ho : 4*k+2*t-1 ≡ 1 [MOD 2] := by
        unfold Nat.ModEq
        omega
      exact ((ho.mul_left' t).add_left _).trans hh

lemma hex_scale (n : ℕ) (hn : 1332329 < n) :
    ∃ e : ℕ, 200 ≤ 2^e ∧ (2^e : ℕ) % 2 = 0 ∧
      2*(2*2^e)^2 ≤ n ∧ n < 8*(2*2^e)^2 := by
  obtain ⟨e, he, he'⟩ := exists_nat_pow_near (by omega : 1 ≤ n / 8) (by decide : 1 < (4:ℕ))
  rw [show (4 : ℕ)^e = (2^e)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at he
  rw [pow_succ, show (4 : ℕ)^e = (2^e)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at he'
  have hl : 200 ≤ (2:ℕ)^e := by
    by_contra! h
    have h' : (2:ℕ)^e ≤ 199 := by omega
    have := Nat.pow_le_pow_left h' 2
    omega
  have hev : (2:ℕ)^e % 2 = 0 := by
    cases e with
    | zero => norm_num at hl
    | succ d => rw [pow_succ]; omega
  exact ⟨e, hl, hev, by rw [mul_pow]; omega, by rw [mul_pow]; omega⟩

/-- The first scale. Only the last root below the height bound can
survive. Its quotient is a prime between 2m and 4k+2m. -/
lemma first_scale {n m e : ℕ} (hs : n ∈ S)
    (hm : m = 2^e) (hl : 8 ≤ m) (hlo : 2*m^2 ≤ n) (hhi : n < 8*m^2) :
    ∃ k p : ℕ, k < m ∧ n = k*(2*k-1) + m*p ∧
      2*m < p ∧ p.Prime ∧ p ≤ 4*k+2*m-1 := by
  obtain ⟨k,hk,hc⟩ := hex_root n e
  rw [← hm] at hk hc
  have hk' : k*(2*k-1) < n := by
    have h := Nat.mul_le_mul_left k (Nat.sub_le (2*k) 1)
    nlinarith
  obtain ⟨p, hp⟩ := (Nat.modEq_iff_dvd' hk'.le).mp hc
  have he : n = k*(2*k-1)+m*p := by omega
  have hp0 : 0 < p := Nat.pos_of_mul_pos_left (by omega : 0 < m*p)
  have hp8 : p < 8*m := by
    apply (Nat.mul_lt_mul_left (by omega : 0 < m)).mp
    nlinarith
  have hnb : ¬IsPractical (m*p) := fun h => hs.2 ⟨_, k, h, he.trans (add_comm _ _)⟩
  have hc' := binary_cover e
  rw [← hm] at hc'
  obtain ⟨hlp,hpr⟩ := prime_test hl hp0 hc' (Or.inl hp8.le) hnb
  refine ⟨k, p, hk, he, hlp, hpr, ?_⟩
  by_contra! hf
  obtain ⟨u,hu⟩ := hpr.odd_of_ne_two (by omega)
  let t := u + 1 - (2*k+m)
  have ht : 0 < t := by unfold t; omega
  have heq : p = (4*k+2*m-1)+2*t := by unfold t; omega
  have hc2 := binary_cover (e+1)
  rw [pow_succ, ← hm] at hc2
  have hc3 := extend_cover ht (by omega : t ≤ 2*(m*2)) hc2
  have hpt : IsPractical (m*2*t) := ⟨by positivity, fun x hx => hc3 x (by omega)⟩
  apply hs.2
  refine ⟨_, k+m, hpt, ?_⟩
  rw [hex_add k m (by omega), he, heq]
  ring

lemma bounded (h₁ : H1) (h₂ : H2) (n : ℕ) (hs : n ∈ S) : n ≤ 1332329 := by
  by_contra! hn
  obtain ⟨e,he,hev,hl,hu⟩ := hex_scale n hn
  let h := 2^e
  have hm : 2*h = 2^(e+1) := by rw [pow_succ, mul_comm]
  obtain ⟨k,p,hk,heq,hp,hpr,hlim⟩ := first_scale hs hm (by unfold h; omega) hl hu
  change 200 ≤ h at he
  change h % 2 = 0 at hev
  have hodd := hpr.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := hodd
  have hsnd (j q : ℕ) (hq : n = j*(2*j-1) + h*q)
      (hoddq : q % 2 = 1) (hub : q ≤ 16*h) : 2*h < q ∧ q.Prime := by
    have hnpr : ¬IsPractical (h*q) := fun hw => hs.2 ⟨_, j, hw, hq.trans (add_comm _ _)⟩
    exact prime_test (by omega) (by omega) (binary_cover e) (Or.inr ⟨hoddq, hub⟩) hnpr
  apply hs.2
  rw [heq]
  by_cases hx : 4*k+2*h-1 < 2*p
  · let q := 2*p - (4*k+2*h-1)
    have hq : q + (4*k+2*h-1) = 2*p := Nat.sub_add_cancel hx.le
    have heq' : n = (k+h)*(2*(k+h)-1) + h*q := by
      rw [hex_add k h (by omega), heq]
      rw [show 2*h*p = h*(2*p) by ring, ← hq]
      ring
    obtain ⟨hqlo, hqp⟩ := hsnd (k+h) q heq' (by omega) (by omega)
    exact h₁ h k p q ⟨e, rfl⟩ he hk hpr (by omega) (by omega) hqp hqlo
      (by omega) (by omega) (by omega) (by omega)
  · have hk' : k-h+h = k := by omega
    let q := 2*p + (4*(k-h)+2*h-1)
    have hq : q = 2*p + (4*(k-h)+2*h-1) := rfl
    have heq' : n = (k-h)*(2*(k-h)-1) + h*q := by
      have he' := hex_add (k-h) h (by omega)
      rw [hk'] at he'
      rw [heq, he', hq]
      ring
    obtain ⟨_,hqp⟩ := hsnd (k-h) q heq' (by omega) (by omega)
    exact h₂ h k p q ⟨e, rfl⟩ he (by omega) hk hpr (by omega) (by omega) hqp
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f83680965bc414ea52fa780727be5b1e9997d06/proofs/oeis-a373443.R1.H1.lean (via LTS Wiki)
-- Credit: @Blueteeth0711 (PR #131393), following @ehsanmok (PR #87301).
lemma last_exception : 1332329 ∈ S := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨p, k, ⟨-, hp⟩, hn⟩
  have hk : k < 817 := by
    by_contra h
    have := Nat.mul_le_mul (not_lt.1 h) (by omega : 1633 ≤ 2 * k - 1)
    omega
  have c : ∀ k < 817, let x := 1332329 - k * (2 * k - 1); let m := (x ^^^ (x - 1)) + 1
      m < x ∧ ∑ d ∈ (range (m + 1)).filter (· ∣ x), d < m := by decide +kernel
  obtain ⟨hm, hs⟩ := c k hk
  rw [show 1332329 - k * (2 * k - 1) = p by omega] at hm hs
  generalize (p ^^^ (p - 1)) + 1 = m at hm hs
  obtain ⟨s, hsub, rfl⟩ := hp _ hm
  have h : s ⊆ (range (∑ d ∈ s, d + 1)).filter (· ∣ p) := fun d hd => by
    have := single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hd
    simp only [mem_filter, mem_range]
    exact ⟨by omega, Nat.dvd_of_mem_divisors (hsub hd)⟩
  have := sum_le_sum_of_subset (f := fun d => d) h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373443.main := by
  intro h₁ h₂
  have hb := bounded h₁ h₂
  have hfin : S.Finite := (Set.finite_le_nat 1332329).subset fun n hn => hb n hn
  exact ⟨hfin, last_exception, fun {n} hn => hb n hn⟩

end OMA.R_oeis_a373443_R2
