import OMAReductions.R_oeis_a380415_R1

/-!
# A380415. Finite returns and a large-prime density test

Credit: @billylubanski with Codex (GPT-6). OEIS A380415 was formalized
by @mradon1337. The parent R1 reduction is by @Cryptokraken974.

Read the tail from outside in to locate the first return T_k ≤ 4k²
after index 400. Before this return the inputs x_i = 2i+1+T_{i+1}
satisfy x_i > 4i². The potential x_i+i² is nondecreasing with i and
its increments are the exact totient losses x_i−φ(x_i).

H1 isolates the short finite calculation in the crossing variable j=k−1.
A separate numerical sieve found a return within 15 steps for every one
of the 6,249,146,208 even states. H1 remains an explicit proof obligation.

For k ≥ 50002 look only at the top roughly 8 percent of the excursion.
A loss below 80k forces the input to be a prime or a product of two
primes greater than 3. In six consecutive cheap steps, ending at a
multiple of six, one of two designated inputs must be prime. The proof
accounts for repeated factors in both the mod 3 and mod 4 arguments.
The potential budget then forces more than a quarter of the blocks to
contain a designated large prime. H2 asks for the opposite upper bound
on this short orbit, independently of the original nesting depth.
-/

namespace OMA.R_oeis_a380415_R1_H3_R1
open OMA.S_oeis_a380415

/-- A finite return test on short windows, independent of the nesting depth.
For fixed j only 5*j+2 initial values are possible. The recurrence below
determines all relevant values from t j. -/
def H1 : Prop := ∀ (j : ℕ) (t : ℕ → ℕ), 657 ≤ j → j ≤ 50000 →
    Even (t j) → 4*j^2 < t j → t j ≤ 4*(j+1)^2+2*j →
    (∀ i, j-15 ≤ i → i < j → t i = (2*i+1+t (i+1)).totient) →
    ∃ i, j-15 ≤ i ∧ i < j ∧ t i ≤ 4*i^2

/-- Long windows. Count hits among two specified slots of each six-site
block. Only primes above the local parabola count. The orbit can start
at an arbitrary odd input in the band, without any zero-seed condition. -/
def H2 : Prop := ∀ (k : ℕ) (x : ℕ → ℕ), 50002 ≤ k →
    Odd (x (k-1)) → 4*(k-1)^2 < (x (k-1)).totient → x (k-1) ≤ 4*k^2+2*(k-1)+1 →
    let m := k/75
    let a := 6*((k-1)/6-m)
    (∀ i, a ≤ i → i+1 < k → x i = 2*i+1+(x (i+1)).totient) →
    4 * ((Finset.range m).filter fun r =>
    (4*(a+6*(r+1)-1)^2 < x (a+6*(r+1)-1) ∧ (x (a+6*(r+1)-1)).Prime) ∨
    (4*(a+6*(r+1)-4)^2 < x (a+6*(r+1)-4) ∧ (x (a+6*(r+1)-4)).Prime)).card ≤ m

/-- Uniform factor loss, including the case when the prime divides the cofactor. -/
theorem defect_factor {p : ℕ} (hp : p.Prime) (q : ℕ) :
    (p*q).totient + q ≤ p*q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : q = 0
    · simp [hq]
    by_cases hd : p ∣ q
    · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      obtain ⟨r, hr⟩ := hd
      have hr0 : r ≠ 0 := by intro he; simp [he] at hr; contradiction
      have hrlt : r < q := by nlinarith [hp.two_le, Nat.pos_of_ne_zero hr0]
      have h := Nat.mul_le_mul_left p (ih r hrlt)
      rw [hr]
      simpa only [Nat.mul_add] using h
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      have h := Nat.mul_le_mul_left (p-1) (Nat.totient_le q)
      have he : p - 1 + 1 = p := by have := hp.pos; omega
      nlinarith [congrArg (fun x => x*q) he]

theorem factor_barrier {m p : ℕ} (hp : p.Prime) (hd : p ∣ m) :
    m ≤ p * (m - m.totient) := by
  obtain ⟨q, rfl⟩ := hd
  exact Nat.mul_le_mul_left p (by have := defect_factor hp q; omega)

theorem short_factorization {m : ℕ} (hm : 1 < m)
    (hhi : 3 * (m-m.totient) < m)
    (hc : (m-m.totient)^3 < m^2) :
    m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ 3 < q ∧ m = p*q := by
  by_cases hp : m.Prime
  · exact Or.inl hp
  right
  let p := m.minFac
  let q := m / p
  have hpm : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ m := Nat.minFac_dvd m
  have hr : m = p*q := (Nat.mul_div_cancel' hpd).symm
  have h3 : 3 < p := by
    by_contra! he
    exact (Nat.not_le.mpr hhi) ((factor_barrier hpm hpd).trans (Nat.mul_le_mul_right _ he))
  have hq : p ≤ q := Nat.minFac_le_div (by omega) hp
  refine ⟨p, q, hpm, ?_, h3, h3.trans_le hq, hr⟩
  by_contra hq'
  have hmq : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (n := q) (by omega)).two_le
      ((Nat.minFac_dvd q).trans (by rw [hr]; exact dvd_mul_left _ _))
  have hb : p^2 ≤ q := (Nat.pow_le_pow_left hmq 2).trans
    (Nat.minFac_sq_le_self (by omega) hq')
  have hqD : q ≤ m - m.totient := by
    have h := defect_factor hpm q
    rw [← hr] at h
    omega
  have h' : m^2 ≤ (m-m.totient)^3 := calc
    m^2 = p^2 * q^2 := by rw [hr, mul_pow]
    _ ≤ q * q^2 := Nat.mul_le_mul_right _ hb
    _ = q^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hqD 3
  exact (Nat.not_le.mpr hc) h'


theorem tail_recurrence (n i : ℕ) (hi : i < n) :
    nest (((List.range n).drop i).map (fun r : ℕ => 2*r+1)) =
    (2*i+1+nest (((List.range n).drop (i+1)).map (fun r : ℕ => 2*r+1))).totient := by
  rw [List.drop_eq_getElem_cons (by simpa using hi : i < (List.range n).length),
      List.getElem_range, List.map_cons, nest]

/-- Stop at the first index k ≥ 400 under the parabola. -/
theorem crossing {n : ℕ} (hn : 400 ≤ n) (t : ℕ → ℕ) (hz : t n = 0)
    (hs : ∀ i, i < n → t i = (2*i+1+t (i+1)).totient)
    (hbad : 2000000 < t 400) :
    ∃ k, 658 ≤ k ∧ k ≤ n ∧ t k ≤ 4*k^2 ∧
      (∀ i, 400 ≤ i → i < k → 4*i^2 < t i) ∧
      (∀ i, i ≤ k → t i + i^2 ≤ 5*k^2) := by
  have hex : ∃ k ≥ 400, t k ≤ 4*k^2 := ⟨n, hn, by rw [hz]; omega⟩
  let k := Nat.find hex
  obtain ⟨hl, hk⟩ : 400 ≤ k ∧ t k ≤ 4*k^2 := Nat.find_spec hex
  have hkn : k ≤ n := Nat.find_min' hex ⟨hn, by rw [hz]; omega⟩
  have hu : ∀ i, i ≤ k → t i + i^2 ≤ 5*k^2 := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => omega
    | of_succ i hi ih =>
      have hh := hs i (by omega)
      have he := Nat.totient_le (2*i+1+t (i+1))
      nlinarith
  have hlow : 658 ≤ k := by
    have hp := hu 400 hl
    by_contra! hc
    have := Nat.pow_le_pow_left (show k ≤ 657 by omega) 2
    omega
  refine ⟨k, hlow, hkn, hk, ?_, hu⟩
  intro i hlo hi
  exact Nat.lt_of_not_le (fun h => Nat.find_min hex hi ⟨hlo, h⟩)



private theorem phi_sq {p : ℕ} (hp : Nat.Prime p) :
    (p*p).totient = p*(p-1) := by
  simpa only [show (1:ℕ)+1 = 2 by rfl, pow_two, pow_one] using Nat.totient_prime_pow_succ hp 1

private theorem phi_pair {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    (p*q).totient = (p-1)*(q-1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp, Nat.totient_prime hq]

private theorem pair_residue {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h3 : ¬3 ∣ p*q) :
    ((p*q).totient % 3 ≠ 0 → (p*q)%3 = 1) ∧ ((p*q).totient % 3 = 2 → p = q) := by
  have hp3 : ¬3 ∣ p := fun h => h3 (dvd_mul_of_dvd_left h q)
  have hq3 : ¬3 ∣ q := fun h => h3 (dvd_mul_of_dvd_right h p)
  have rp : p%3 = 1 ∨ p%3 = 2 := by omega
  have rq : q%3 = 1 ∨ q%3 = 2 := by omega
  by_cases he : p = q
  · subst q
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rw [Nat.mul_mod]
    rcases rp with h|h <;> rw [h]
  rw [phi_pair hp hq he, Nat.mul_mod (p-1) (q-1), Nat.mul_mod p q]
  rcases rp with h|h <;> rcases rq with k|k <;>
    have h' : (p-1)%3 = p%3-1 := by omega
  all_goals
    have k' : (q-1)%3 = q%3-1 := by omega
    rw [h', k', h, k]
    norm_num

private theorem forced_square {i a b c : ℕ} (hi : 2 ≤ i) (hm : 3 ∣ i)
    (hb : b = 2*(i-1)+1+a.totient) (hc : c = 2*(i-2)+1+b.totient)
    (ha3 : ¬3 ∣ a) (hb3 : ¬3 ∣ b) (hc3 : ¬3 ∣ c)
    (hta : Nat.Prime a ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 3 < p ∧ 3 < q ∧ a = p*q)
    (htb : Nat.Prime b ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 3 < p ∧ 3 < q ∧ b = p*q)
    (hnp : ¬ Nat.Prime b) :
    a.totient % 3 = 2 ∧ ∃ p : ℕ, Nat.Prime p ∧ 3 < p ∧ a = p*p := by
  have hr : b%3 = 1 := by
    obtain ⟨p,q,hp,hq,_,_,rfl⟩ := htb.resolve_left hnp
    exact (pair_residue hp hq hb3).1 (by omega)
  have ht : a.totient % 3 = 2 := by omega
  refine ⟨ht,?_⟩
  rcases hta with h|⟨p,q,hp,hq,hp',_,rfl⟩
  · rw [Nat.totient_prime h] at ht
    omega
  · have he := (pair_residue hp hq ha3).2 ht
    exact ⟨p,hp,hp',by rw [he]⟩

private theorem pair_loss {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp' : 3 < p) (hq' : 3 < q) (hne : p ≠ q) :
    4 ∣ (p*q).totient ∧ p*q ≤ 2*(p*q).totient := by
  rw [phi_pair hp hq hne]
  constructor
  · obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := hq.odd_of_ne_two (by omega)
    refine ⟨a*b,?_⟩
    rw [show p-1 = 2*a by omega, show q-1 = 2*b by omega]
    ring
  · have h1 : p = (p-1)+1 := by omega
    have h2 : q = (q-1)+1 := by omega
    have h3 : 3 ≤ p-1 := by omega
    have h4 : 3 ≤ q-1 := by omega
    calc
      p*q = ((p-1)+1)*((q-1)+1) := by rw [← h1,← h2]
      _ ≤ _ := by nlinarith [Nat.mul_le_mul h3 (Nat.le_refl (q-1)), Nat.mul_le_mul (Nat.le_refl (p-1)) h4]

private theorem sq_next {p : ℕ} (hp : Nat.Prime p) (hp' : 3 < p) :
    (p*p).totient + p = p*p := by
  rw [phi_sq hp, ← Nat.mul_succ, show (p-1).succ = p by omega]

private theorem sq_gap {u v : ℕ} (h : u < v) : u*u + v ≤ v*v := by
  calc
    _ ≤ u*v + v := Nat.add_le_add_right (Nat.mul_le_mul_left u h.le) v
    _ = (u+1)*v := by ring
    _ ≤ _ := Nat.mul_le_mul_right v h

private theorem sq_mon {u v : ℕ} (h : u*u ≤ v*v) : u ≤ v := by
  by_contra! hh
  have := sq_gap hh
  omega

theorem six_step (x : ℕ → ℕ) {j : ℕ} (hj : 6 ≤ j) (h6 : 6 ∣ j)
    (hx : ∀ i, j-5 ≤ i → i < j → x i = 2*i+1+(x (i+1)).totient)
    (h3 : ∀ i, j-5 ≤ i → i ≤ j → ¬ 3 ∣ x i)
    (ht : ∀ i, j-5 ≤ i → i ≤ j →
      Nat.Prime (x i) ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 3 < p ∧ 3 < q ∧ x i = p*q)
    (hbig : 4*j^2 ≤ x j) :
    Nat.Prime (x (j-1)) ∨ Nat.Prime (x (j-4)) := by
  by_contra! h
  have hA := hx (j-1) (by omega) (by omega)
  have hB := hx (j-2) (by omega) (by omega)
  have hC := hx (j-3) (by omega) (by omega)
  have hD := hx (j-4) (by omega) (by omega)
  have hE := hx (j-5) (by omega) (by omega)
  rw [show j-1+1 = j by omega] at hA
  rw [show j-2+1 = j-1 by omega] at hB
  rw [show j-3+1 = j-2 by omega] at hC
  rw [show j-4+1 = j-3 by omega] at hD
  rw [show j-5+1 = j-4 by omega] at hE
  obtain ⟨_,p,hp,hp',hP⟩ :=
    forced_square (i:=j) (by omega) (by omega) hA hB
      (h3 _ (by omega) (by omega)) (h3 _ (by omega) (by omega)) (h3 _ (by omega) (by omega))
      (ht _ (by omega) (by omega)) (ht _ (by omega) (by omega)) h.1
  obtain ⟨hmod,t,hpt,_,hT⟩ :=
    forced_square (i:=j-3) (by omega) (by omega) hD hE
      (h3 _ (by omega) (by omega)) (h3 _ (by omega) (by omega)) (h3 _ (by omega) (by omega))
      (ht _ (by omega) (by omega)) (ht _ (by omega) (by omega)) h.2
  have hpl : 2*j ≤ p := by
    apply sq_mon
    rw [hP] at hbig
    rwa [show 2*j*(2*j) = 4*j^2 by ring]
  have hpp := sq_next hp hp'
  rw [hP] at hA
  obtain ⟨a,b,ha,hb,ha',hb',hab⟩ := (ht (j-1) (by omega) (by omega)).resolve_left h.1
  have hne : a ≠ b := by
    intro he
    subst b
    have hl : a < p := by
      have hw : a*a < p*p := by omega
      by_contra! hpa
      have := Nat.mul_self_le_mul_self hpa
      omega
    have := sq_gap hl
    omega
  have hf := pair_loss ha hb ha' hb' hne
  rw [← hab] at hf
  have hsize : j*j ≤ x (j-2) := by
    rw [hP,pow_two] at hbig
    have hh := Nat.mul_le_mul_right p (show 2 ≤ p by omega)
    omega
  have h4 : x (j-2)%4 = 1 := by omega
  have ht4 : x (j-3)%4 = 1 := by
    obtain ⟨d,hd⟩ := hpt.odd_of_ne_two (by omega)
    have hk : t%4 = 1 ∨ t%4 = 3 := by omega
    rw [hT,Nat.mul_mod]
    rcases hk with hk|hk <;> rw [hk]
  have hn4 : ¬4 ∣ (x (j-2)).totient := by omega
  rcases ht (j-2) (by omega) (by omega) with hprime|⟨u,v,hu,hv,hu',hv',huv⟩
  · rw [Nat.totient_prime hprime] at hn4
    omega
  by_cases htne : u = v
  · subst v
    rw [huv] at hsize hC
    have huj : j ≤ u := sq_mon hsize
    have hsq := sq_next hu hu'
    have htlo : t ≤ u := by
      by_contra! hl
      have hprod := Nat.mul_self_le_mul_self (show u+1 ≤ t by omega)
      rw [show (u+1)*(u+1) = u*u+2*u+1 by ring] at hprod
      omega
    have hthi : u ≤ t := by
      by_contra! hl
      have := sq_gap hl
      omega
    have he : x (j-2) = x (j-3) := by rw [huv,hT,show u=t by omega]
    rw [← huv,he] at hC
    have hzero := h3 (j-3) (by omega) (by omega)
    omega
  · rw [huv] at hn4
    exact hn4 (pair_loss hu hv hu' hv' htne).1



theorem cheap_step {k i m : ℕ} (hk : 50000 ≤ k) (hi : 11*k ≤ 12*i)
    (hbig : 4*i^2 < m) (hcheap : m - m.totient < 80*k) :
    ¬3 ∣ m ∧ (m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ 3 < q ∧ m = p*q) := by
  have hb : 10*k^2 ≤ 3*m := by nlinarith [Nat.pow_le_pow_left hi 2]
  have hg := Nat.mul_le_mul_right k hk
  have h3 : 3*(m - m.totient) < m := by nlinarith
  refine ⟨fun h => (Nat.not_le.mpr h3) (factor_barrier Nat.prime_three h),
    short_factorization (by nlinarith) h3 ?_⟩
  have hpow := Nat.pow_le_pow_left hb 2
  have hcube := Nat.mul_le_mul_right (k^3) hk
  have hcc : (80*k)^3 ≤ m^2 := by nlinarith only [hpow, hcube]
  exact (Nat.pow_lt_pow_left hcheap (by decide : 3 ≠ 0)).trans_le hcc

/-- A block not paying the full loss supplies a prime in one of two particular slots. -/
theorem block_charge {k j : ℕ} (hk : 50000 ≤ k) (hj : 11*k ≤ 12*(j-5)) (h6 : 6 ∣ j)
    (x : ℕ → ℕ)
    (hs : ∀ i, j-6 ≤ i → i < j → x i = 2*i+1+(x (i+1)).totient)
    (hbig : ∀ i, j-5 ≤ i → i ≤ j → 4*i^2 < x i) :
    x (j-6) + (j-6)^2 + 80*k ≤ x j + j^2 ∨
      (4*(j-1)^2 < x (j-1) ∧ (x (j-1)).Prime) ∨
      (4*(j-4)^2 < x (j-4) ∧ (x (j-4)).Prime) := by
  by_cases he : x (j-6) + (j-6)^2 + 80*k ≤ x j + j^2
  · exact Or.inl he
  right
  have hwalk : ∀ a b, j-6 ≤ a → a ≤ b → b ≤ j →
      x a + a^2 ≤ x b + b^2 := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ b hb ih =>
      intro hbj
      have hh := hs b (by omega) (by omega)
      have hy := Nat.totient_le (x (b+1))
      exact (ih (by omega)).trans (by nlinarith)
  have ht : ∀ i, j-5 ≤ i → i ≤ j →
      ¬3 ∣ x i ∧ ((x i).Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ 3 < q ∧ x i = p*q) := by
    intro i hi hi'
    have hu := hwalk (j-6) (i-1) (le_refl _) (by omega) (by omega)
    have hv := hwalk i j (by omega) hi' (le_refl _)
    have hx := hs (i-1) (by omega) (by omega)
    have hi1 : i - 1 + 1 = i := by omega
    rw [hi1] at hx
    apply cheap_step hk (by omega) (hbig i hi hi')
    have hue : x (i-1) + (i-1)^2 = (x i).totient + i^2 := by
      rw [hx]
      nlinarith [congrArg (fun r : ℕ => r^2) hi1]
    omega
  have h := six_step x (j := j) (by omega) h6
    (fun i h₁ h₂ => hs i (by omega) h₂)
    (fun i h₁ h₂ => (ht i h₁ h₂).1)
    (fun i h₁ h₂ => (ht i h₁ h₂).2) (hbig j (by omega) (le_refl _)).le
  exact h.imp (fun hp => ⟨hbig _ (by omega) (by omega), hp⟩)
    (fun hp => ⟨hbig _ (by omega) (by omega), hp⟩)


theorem account (w : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] (L m : ℕ)
    (hw : ∀ r < m, w r ≤ w (r+1))
    (he : ∀ r < m, w r + L ≤ w (r+1) ∨ P r) :
    w 0 + L*m ≤ w m + L * ((Finset.range m).filter P).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun r hr => hw r (by omega)) (fun r hr => he r (by omega))
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hP : P m
    · rw [if_pos hP, Finset.card_insert_of_notMem (by simp), Nat.mul_succ, Nat.mul_succ]
      have := hw m (by omega)
      omega
    · rw [if_neg hP, Nat.mul_succ]
      have hh := (he m (by omega)).resolve_right hP
      omega

theorem budget {a k m : ℕ} (hk : 50000 ≤ k) (hm : m = k/75)
    (ha : a = 6*((k-1)/6 - m)) : 5*k^2 ≤ 5*a^2 + 60*k*m := by
  have hm0 : 666 ≤ m := by omega
  have hm1 : k ≤ 75*m+74 := by omega
  have h₁ := Nat.mul_le_mul_right (k+a) (show k ≤ a + (6*m+6) by omega)
  have h₂ := Nat.mul_le_mul_left (6*m+6) (show k+a+6*m ≤ 2*k by omega)
  have h₃ := Nat.mul_le_mul_left m hm0
  nlinarith only [hm0, hm1, h₁, h₂, h₃]


/-- More than one quarter of the aligned blocks must hit one of the two prime slots. -/
theorem forced_mass {k : ℕ} (hk : 50000 ≤ k) (x : ℕ → ℕ)
    (hs : ∀ i, i+1 < k → x i = 2*i+1+(x (i+1)).totient)
    (hbig : ∀ i, 400 ≤ i → i < k → 4*i^2 < x i)
    (hup : ∀ i, i < k → x i + i^2 ≤ 5*k^2) :
    let m := k/75
    let a := 6*((k-1)/6-m)
    m < 4 * ((Finset.range m).filter fun r =>
    (4*(a+6*(r+1)-1)^2 < x (a+6*(r+1)-1) ∧ (x (a+6*(r+1)-1)).Prime) ∨
    (4*(a+6*(r+1)-4)^2 < x (a+6*(r+1)-4) ∧ (x (a+6*(r+1)-4)).Prime)).card := by
  intro m a
  have hm : m = k/75 := rfl
  have ha : a = 6*((k-1)/6-m) := rfl
  have h₀ : 400 ≤ a := by omega
  have h₁ : a+6*m < k := by omega
  have h₂ : 11*k ≤ 12*a := by omega
  let w := fun r => x (a+6*r)+(a+6*r)^2
  have hw : ∀ r < m, w r ≤ w (r+1) := by
    intro r hr
    have hw' : ∀ b, a+6*r ≤ b → b < k → w r ≤ x b + b^2 := by
      intro b hb
      induction b, hb using Nat.le_induction with
      | base => intro; exact le_rfl
      | succ b _ ih =>
        intro hbk
        have he := hs b hbk
        have ht := Nat.totient_le (x (b+1))
        exact (ih (by omega)).trans (by nlinarith)
    exact hw' _ (by omega) (by omega)
  let P := fun r =>
    (4*(a+6*(r+1)-1)^2 < x (a+6*(r+1)-1) ∧ (x (a+6*(r+1)-1)).Prime) ∨
    (4*(a+6*(r+1)-4)^2 < x (a+6*(r+1)-4) ∧ (x (a+6*(r+1)-4)).Prime)
  have he : ∀ r < m, w r + 80*k ≤ w (r+1) ∨ P r := by
    intro r hr
    have h := block_charge (j := a+6*(r+1)) hk (by omega) (by omega) x
      (fun i _ hi => hs i (by omega))
      (fun i hl hi => hbig i (by omega) (by omega))
    rw [show a+6*(r+1)-6 = a+6*r by omega] at h
    exact h
  let inst : DecidablePred P := fun r => inferInstanceAs (Decidable
    ((4*(a+6*(r+1)-1)^2 < x (a+6*(r+1)-1) ∧ (x (a+6*(r+1)-1)).Prime) ∨
    (4*(a+6*(r+1)-4)^2 < x (a+6*(r+1)-4) ∧ (x (a+6*(r+1)-4)).Prime)))
  have hacc := account w P (80*k) m hw he
  have hb := budget hk hm ha
  have hstart : 5*a^2 < w 0 := by
    simp only [w, Nat.mul_zero, Nat.add_zero]
    have := hbig a h₀ (by omega)
    omega
  have hend : w m ≤ 5*k^2 := hup _ h₁
  by_contra! hno
  have hno' : 4*((Finset.range m).filter P).card ≤ m := hno
  have hn := Nat.mul_le_mul_left (20*k) hno'
  nlinarith only [hacc,hb,hstart,hend,hn]

theorem main : H1 → H2 → OMA.R_oeis_a380415_R1.H3 := by
  intro hfinite hdensity n hn
  let t := fun i => nest (((List.range n).drop i).map (fun r : ℕ => 2*r+1))
  have hz : t n = 0 := by
    have hd : (List.range n).drop n = [] := List.drop_eq_nil_of_le (by simp)
    simp only [t, hd, List.map_nil, nest]
  let x := fun i => 2*i+1+t (i+1)
  have hs : ∀ i, i < n → t i = (x i).totient := tail_recurrence n
  have heven : ∀ i, 400 ≤ i → i ≤ n → Even (t i) := by
    intro i hi hi'
    rcases hi'.eq_or_lt with rfl|hl
    · rw [hz]; exact ⟨0, rfl⟩
    rw [hs i hl]
    exact Nat.totient_even (by dsimp [x]; omega)
  change t 400 ≤ 2000000
  by_contra! hbad
  obtain ⟨k,hk,hkn,hend,hlo,hup⟩ := crossing (n := n) (by omega) t hz hs hbad
  have hj : k-1+1 = k := by omega
  have he := hs (k-1) (by omega)
  have he' : x (k-1) = 2*(k-1)+1+t k := by simp only [x, hj]
  have ht := hlo (k-1) (by omega) (by omega)
  by_cases hsmall : k ≤ 50001
  · have hu := Nat.totient_lt (x (k-1)) (by omega)
    obtain ⟨i,hi,hi',hh⟩ := hfinite (k-1) t (by omega) (by omega)
      (heven (k-1) (by omega) (by omega)) ht (by rw [hj]; omega)
      (fun i _ h => hs i (by omega))
    exact Nat.not_le.mpr (hlo i (by omega) (by omega)) hh
  have hrec : ∀ i, i+1 < k → x i = 2*i+1+(x (i+1)).totient := by
    intro i hi
    change 2*i+1+t (i+1) = _
    rw [hs (i+1) (by omega)]
  have hbig : ∀ i, 400 ≤ i → i < k → 4*i^2 < x i := by
    intro i h1 h2
    have hb := hlo i h1 h2
    rw [hs i (by omega)] at hb
    exact hb.trans_le (Nat.totient_le _)
  have hu : ∀ i, i < k → x i + i^2 ≤ 5*k^2 := by
    intro i hi
    dsimp only [x]
    nlinarith only [hup (i+1) hi]
  have hodd : Odd (x (k-1)) := by
    obtain ⟨u,hu'⟩ := heven k (by omega) hkn
    exact ⟨k-1+u, by omega⟩
  have hlow := forced_mass (k:=k) (by omega) x hrec hbig hu
  have hhigh := hdensity k x (by omega) hodd (by omega) (by omega)
    (fun i _ h => hrec i h)
  exact (Nat.not_le.mpr hlow) hhigh

end OMA.R_oeis_a380415_R1_H3_R1
