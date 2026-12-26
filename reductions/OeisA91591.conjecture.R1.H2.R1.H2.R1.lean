import OMAReductions.R_OeisA91591_conjecture_R1_H2_R1

-- Reduction OeisA91591.conjecture.R1.H2.R1.H2.R1 of step OeisA91591.conjecture.R1.H2.R1.H2
-- Credit: @kumagi

/-!
# A fixed sieve for tail records of twin-prime gaps

For the gap step of https://oeis.org/A091591, take strict gap records
as in https://oeis.org/A113275 but restart the records at 450².

Write n = floor(sqrt p). Throughout the window (p, p + 2n], an integer
coprime to n! is prime with just one possible exception, (n + 1)².
In a surviving pair this square can only come second, by reduction
modulo 3. Thus only the records with an exceptional survivor need
a multiplicity estimate. The converse uses no infinitude assumption.
-/

namespace OMA.R_OeisA91591_conjecture_R1_H2_R1_H2_R1


/-- Nonemptiness of the sieve on strict tail records. -/
def H1 : Prop := ∀ p q : ℕ, 500 ^ 2 ≤ p → p < q →
    (p.Prime ∧ (p+2).Prime) → (q.Prime ∧ (q+2).Prime) →
    (∀ r : ℕ, p < r → r < q → ¬ (r.Prime ∧ (r+2).Prime)) →
    (∀ a b : ℕ, 450 ^ 2 ≤ a → a < p → a < b →
      (a.Prime ∧ (a+2).Prime) → (b.Prime ∧ (b+2).Prime) →
      (∀ r : ℕ, a < r → r < b → ¬ (r.Prime ∧ (r+2).Prime)) → b-a < q-p) →
    ∀ n : ℕ, n = p.sqrt →
    ∃ x : ℕ, p < x ∧ x+2 ≤ p+2*n ∧ Nat.Coprime (x*(x+2)) n.factorial

/-- A second survivor only in the exceptional prime-square configuration. -/
def H2 : Prop := ∀ p q : ℕ, 500 ^ 2 ≤ p → p < q →
    (p.Prime ∧ (p+2).Prime) → (q.Prime ∧ (q+2).Prime) →
    (∀ r : ℕ, p < r → r < q → ¬ (r.Prime ∧ (r+2).Prime)) →
    (∀ a b : ℕ, 450 ^ 2 ≤ a → a < p → a < b →
      (a.Prime ∧ (a+2).Prime) → (b.Prime ∧ (b+2).Prime) →
      (∀ r : ℕ, a < r → r < b → ¬ (r.Prime ∧ (r+2).Prime)) → b-a < q-p) →
    ∀ n : ℕ, n = p.sqrt →
    (n+1).Prime → ((n+1)^2-2).Prime → p+2 < (n+1)^2 → (n+1)^2 ≤ p+2*n →
    2 ≤ ((Finset.Ioc p (p+2*n-2)).filter
      fun x => Nat.Coprime (x*(x+2)) n.factorial).card

theorem large_factor {m n d : ℕ} (hc : Nat.Coprime m n.factorial)
    (hd : d ∣ m) (h : 2 ≤ d) : n < d := by
  by_contra! le
  have := (Nat.Coprime.of_dvd_left hd hc).eq_one_of_dvd (Nat.dvd_factorial (by omega) le)
  omega

theorem sieve {m n : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) (bound : m ≤ n*n + 4*n)
    (hc : Nat.Coprime m n.factorial) : m.Prime ∨ (m = (n+1)^2 ∧ (n+1).Prime) := by
  by_cases h : m.Prime
  · exact Or.inl h
  right
  obtain ⟨a, ha, ha2, alt⟩ := (Nat.not_prime_iff_exists_dvd_lt hm).mp h
  obtain ⟨b, hb⟩ := ha
  have hb2 : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all
  have da : a ∣ m := ⟨b,hb⟩
  have db : b ∣ m := ⟨a,by rw [hb, Nat.mul_comm]⟩
  have la := large_factor hc da ha2
  have lb := large_factor hc db hb2
  have ua : a < n+3 := by
    by_contra! h
    have := Nat.mul_le_mul h lb
    nlinarith
  have ub : b < n+3 := by
    by_contra! h
    have := Nat.mul_le_mul la h
    nlinarith
  have odd : ¬ 2 ∣ m := fun d => by have := large_factor hc d le_rfl; omega
  have eq : a = b := by
    by_contra neq
    have : 2 ∣ a ∨ 2 ∣ b := by omega
    exact odd (this.elim (fun d => d.trans da) (fun d => d.trans db))
  have e : a = n+1 := by
    by_contra ne
    have : a = n+2 := by omega
    rw [← eq, this] at hb
    nlinarith
  refine ⟨by rw [hb, ← eq, e, pow_two], Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩⟩
  intro d hd lt dv
  rw [e] at da
  have := large_factor hc (dv.trans da) hd
  omega

theorem classify {n p x : ℕ} (hp : 450^2 ≤ p) (en : n = p.sqrt)
    (lo : p < x) (hi : x+2 ≤ p+2*n) (hc : Nat.Coprime (x*(x+2)) n.factorial) :
    x.Prime ∧ ((x+2).Prime ∨ (x+2 = (n+1)^2 ∧ (n+1).Prime)) := by
  have hn : 3 ≤ n := by rw [en, Nat.le_sqrt]; omega
  have top : p < (n+1)*(n+1) := by rw [en]; exact Nat.lt_succ_sqrt _
  have bound : x+2 ≤ n*n + 4*n := by nlinarith
  obtain ⟨c,d⟩ := Nat.coprime_mul_iff_left.mp hc
  refine ⟨?_, sieve hn (by omega) bound d⟩
  rcases sieve hn (by omega) (by omega) c with h | ⟨e,_⟩
  · exact h
  exfalso
  have three : ¬ 3 ∣ x := fun dv => by have := large_factor c dv (by decide); omega
  have plus : ¬ 3 ∣ x+2 := fun dv => by have := large_factor d dv (by decide); omega
  rw [Nat.dvd_iff_mod_eq_zero] at three plus
  have r : x % 3 = 0 ∨ x % 3 = 1 := by
    rw [e, pow_two, Nat.mul_mod]
    have lt := Nat.mod_lt (n+1) (by decide : 0 < 3)
    interval_cases (n+1)%3 <;> decide
  omega

theorem pair_survives {n x : ℕ} (h : n < x) (t : x.Prime ∧ (x+2).Prime) :
    Nat.Coprime (x*(x+2)) n.factorial := by
  rw [Nat.coprime_mul_iff_left, t.1.coprime_iff_not_dvd, t.2.coprime_iff_not_dvd,
    t.1.dvd_factorial, t.2.dvd_factorial]
  omega

theorem necessary (h : OMA.R_OeisA91591_conjecture_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro p q hp hq tp tq gap _ n en
    have bound := h p q (by omega) hq tp tq gap
    have s : n*n ≤ p := Nat.le_sqrt.mp en.le
    exact ⟨q, hq, by omega, pair_survives (by nlinarith) tq⟩
  · intro p q hp hq tp tq gap _ n en pr pre l u
    have bound := h p q (by omega) hq tp tq gap
    have s : n*n ≤ p := Nat.le_sqrt.mp en.le
    have ex : Nat.Coprime (((n+1)^2-2)*((n+1)^2-2+2)) n.factorial := by
      rw [Nat.sub_add_cancel (by omega), Nat.coprime_mul_iff_left,
        pre.coprime_iff_not_dvd, pre.dvd_factorial]
      have np : n ≤ p := by nlinarith
      exact ⟨by omega, Nat.Coprime.pow_left 2
        (pr.coprime_iff_not_dvd.mpr (by rw [pr.dvd_factorial]; omega))⟩
    apply Finset.one_lt_card.mpr
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq, by omega⟩,
      pair_survives (by nlinarith) tq⟩, (n+1)^2-2,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega), ex⟩, ?_⟩
    intro eq
    have he : q+2 = (n+1)*(n+1) := by rw [← pow_two]; omega
    exact Nat.not_prime_mul (by omega : n+1 ≠ 1) (by omega : n+1 ≠ 1) (he ▸ tq.2)

/-- A chain of twin starts with successive jumps at most 898 covers
every possible left endpoint in the initial interval. -/
theorem bridge {p : ℕ} (hp : p < 500^2) (xs : List ℕ) (a : ℕ) (ha : a ≤ p)
    (cert : (xs.foldr (fun b (f : ℕ → Bool) u =>
      decide (b+2 ≤ u+900 ∧ 2 ≤ b ∧ b.minFac = b ∧ (b+2).minFac = b+2) && f b)
      (fun u => decide (500^2 ≤ u))) a = true) :
    ∃ b : ℕ, p < b ∧ b+2 ≤ p+900 ∧ b.Prime ∧ (b+2).Prime := by
  induction xs generalizing a with
  | nil =>
    simp only [List.foldr_nil, decide_eq_true_eq] at cert
    omega
  | cons b xs ih =>
    simp only [List.foldr_cons, Bool.and_eq_true, decide_eq_true_eq] at cert
    by_cases h : b ≤ p
    · exact ih b h cert.2
    obtain ⟨⟨lim,lo,first,second⟩,_⟩ := cert
    exact ⟨b, by omega, by omega, Nat.prime_def_minFac.mpr ⟨lo,first⟩,
      Nat.prime_def_minFac.mpr ⟨by omega,second⟩⟩

set_option maxRecDepth 4000 in
theorem initial {p : ℕ} (hp : 450^2 ≤ p) (lt : p < 500^2) :
    ∃ b : ℕ, p < b ∧ b+2 ≤ p+900 ∧ b.Prime ∧ (b+2).Prime := by
  apply bridge lt
    [203381, 204161, 205031, 205661, 206411, 207239, 208001, 208889,
       209717, 210599, 211229, 211931, 212669, 213359, 214211, 214787,
       215459, 216317, 217199, 218081, 218969, 219797, 220511, 221399,
       222197, 223061, 223919, 224129, 224909, 225779, 226547, 227231,
       227651, 228521, 229247, 229979, 230861, 231611, 232457, 233327,
       234191, 235007, 235889, 236771, 237161, 238037, 238919, 239711,
       240587, 241391, 242171, 242729, 243587, 244379, 245171, 245981,
       246809, 247691, 248291, 249131, 249971, 250751]
    (450^2) hp
  decide +kernel

theorem main : H1 → H2 → OMA.R_OeisA91591_conjecture_R1_H2_R1.H2 := by
  intro nonempty extra
  change ∀ p q : ℕ, 450^2 ≤ p → p < q →
    (p.Prime ∧ (p+2).Prime) → (q.Prime ∧ (q+2).Prime) →
    (∀ r : ℕ, p < r → r < q → ¬ (r.Prime ∧ (r+2).Prime)) →
    q+2 ≤ p+2*p.sqrt
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro q hp hq tp tq gap
    by_contra! bad
    have threshold : 500^2 ≤ p := by
      by_contra! lt
      obtain ⟨b,lo,hi,t⟩ := initial hp lt
      have s : 450 ≤ p.sqrt := Nat.le_sqrt.mpr hp
      exact gap b lo (by omega) t
    -- A first failure must strictly beat every earlier gap on this tail.
    have record : ∀ a b : ℕ, 450 ^ 2 ≤ a → a < p → a < b →
        (a.Prime ∧ (a+2).Prime) → (b.Prime ∧ (b+2).Prime) →
        (∀ r : ℕ, a < r → r < b → ¬ (r.Prime ∧ (r+2).Prime)) → b-a < q-p := by
      intro a b ha lt ab ta tb g
      have prev := ih a lt b ha ab ta tb g
      have mono := Nat.sqrt_le_sqrt lt.le
      omega
    let n := p.sqrt
    -- In a violating window every surviving start is the same integer.
    have only (x : ℕ) (lo : p < x) (hi : x+2 ≤ p+2*n)
        (hc : Nat.Coprime (x*(x+2)) n.factorial) :
        x.Prime ∧ x+2 = (n+1)^2 ∧ (n+1).Prime := by
      obtain ⟨pr, good | ex⟩ := classify hp (show n = p.sqrt from rfl) lo hi hc
      · exact False.elim (gap x lo (by unfold n at hi; omega) ⟨pr,good⟩)
      · exact ⟨pr,ex⟩
    obtain ⟨x,lo,hi,hc⟩ := nonempty p q threshold hq tp tq gap record n rfl
    obtain ⟨pr,eq,sq⟩ := only x lo hi hc
    have two := extra p q threshold hq tp tq gap record n rfl sq
      (by rwa [← eq, Nat.add_sub_cancel]) (by omega) (by omega)
    obtain ⟨y,hy,z,hz,ne⟩ := Finset.one_lt_card.mp two
    obtain ⟨⟨yl,yu⟩,cy⟩ := (Finset.mem_filter.trans
      (and_congr_left' Finset.mem_Ioc)).mp hy
    obtain ⟨⟨zl,zu⟩,cz⟩ := (Finset.mem_filter.trans
      (and_congr_left' Finset.mem_Ioc)).mp hz
    have ey := (only y yl (by omega) cy).2.1
    have ez := (only z zl (by omega) cz).2.1
    omega


end OMA.R_OeisA91591_conjecture_R1_H2_R1_H2_R1
