import OMAReductions.R_oeis_a379441_R1

/-!
# A379441 and simultaneous recurrence of bounded valuations

If a positive integer is missing, there exists C such that for each b
every sufficiently late term has an exponent above b at some prime ≤ C.
In particular the whole image would have natural density zero. The proof
uses neither the neighbor pattern nor any hypothesis on the first square.
The two open steps concern single primes and simultaneous returns.

Credit to @perturbedmuffin for R1 and @ilpoli and @ddanila for R2.
The preliminary results through recurrent_hit are from the merged file
reductions/oeis-a379441.R2.lean, with its attributions below.
The argument starting with peel is new (team note 2781260).
-/

namespace OMA.R_oeis_a379441_R1_H3_R2

/-- A fixed prime exponent does not tend to infinity. -/
def H1 : Prop := ∀ p : ℕ, p.Prime →
    ∃ b : ℕ, ∀ t : ℕ, ∃ i : ℕ, t ≤ i ∧
      ((OMA.S_oeis_a379441.terms i).headD 0).factorization p ≤ b

/-- If bounded valuations recur simultaneously below p and separately
at p, they recur together up to p. The new bound may be larger. -/
def H2 : Prop := ∀ p : ℕ, p.Prime →
    (∃ b : ℕ, ∀ t : ℕ, ∃ i : ℕ, t ≤ i ∧ ∀ q : ℕ, q.Prime → q < p →
      ((OMA.S_oeis_a379441.terms i).headD 0).factorization q ≤ b) →
    (∃ b : ℕ, ∀ t : ℕ, ∃ i : ℕ, t ≤ i ∧
      ((OMA.S_oeis_a379441.terms i).headD 0).factorization p ≤ b) →
    ∃ b : ℕ, ∀ t : ℕ, ∃ i : ℕ, t ≤ i ∧ ∀ q : ℕ, q.Prime → q ≤ p →
      ((OMA.S_oeis_a379441.terms i).headD 0).factorization q ≤ b

-- Adapted from @ilpoli, desk notes #2390656, #2390658, #2390659,
-- #2390661, #2390662 and #2390663 on https://lefttosolve.com/p/oeis-a379441.
open OMA.S_oeis_a379441 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/155880 (@perturbedmuffin)
lemma a_one : a 1 = 1 := rfl

lemma a_two : a 2 = 2 := rfl

lemma a_add_three (k : ℕ) : a (k + 3) = next (terms k) := by
  show (if k + 3 ≤ 2 then k + 3 else (terms (k + 3 - 2)).headD 0) = next (terms k)
  rw [if_neg (by omega), show k + 3 - 2 = k + 1 by omega]
  rfl

lemma mem_terms : ∀ k i, 1 ≤ i → i ≤ k + 2 → a i ∈ terms k := by
  intro k
  induction k with
  | zero =>
    intro i hi hik
    interval_cases i
    · rw [a_one]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self 1)
    · rw [a_two]
      exact List.mem_cons_self
  | succ k ih =>
    intro i hi hik
    show a i ∈ next (terms k) :: terms k
    rcases Nat.lt_or_ge i (k + 3) with h | h
    · exact List.mem_cons_of_mem _ (ih i hi (by omega))
    · obtain rfl : i = k + 3 := by omega
      rw [a_add_three]
      exact List.mem_cons_self

lemma ne_of_lt' (h1 : (∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k)) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases Nat.lt_or_ge j 3 with h | h
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = 2 := by omega
    rw [a_one, a_two]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    rw [a_add_three]
    intro heq
    have hmem := mem_terms k i hi (by omega)
    rw [heq] at hmem
    exact (h1 k).2 hmem

-- The radical witness follows @perturbedmuffin and the earlier work by @ANaka.
private theorem exists_unused_admissible (L : List ℕ) {h : ℕ} (hh : 1 < h) :
    ∃ m : ℕ, m ∉ L ∧ Adm h m := by
  let rad := ∏ p ∈ h.primeFactors, p
  let q := h * (L.sum + 1) + 1
  have hhpos : 0 < h := by omega
  have hradpos : 0 < rad := by
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hqpos : 0 < q := by dsimp [q]; omega
  have hq_large : L.sum < q := by
    have h := Nat.le_mul_of_pos_left (L.sum + 1) hhpos
    dsimp [q]
    omega
  refine ⟨h * rad * q, ?_, by positivity, ?_, ?_⟩
  · intro hmem
    have hle := List.le_sum_of_mem hmem
    exact (hq_large.trans_le (Nat.le_mul_of_pos_left q (by positivity : 0 < h * rad))).not_ge hle
  · have hd : h ∣ h * rad * q := ⟨rad * q, by rw [mul_assoc]⟩
    rw [Nat.gcd_eq_right hd]
    omega
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ h := Nat.dvd_of_mem_primeFactors hp
    have hrad : rad.factorization p = 1 := by
      dsimp [rad]
      rw [Nat.factorization_prod_apply (fun l hl => (Nat.prime_of_mem_primeFactors hl).ne_zero)]
      rw [Finset.sum_eq_single p]
      · exact hprime.factorization_self
      · intro l hl hne
        rw [(Nat.prime_of_mem_primeFactors hl).factorization]
        simp [hne.symm]
      · exact fun h => (h hp).elim
    have hq : q.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      show ¬ p ∣ h * (L.sum + 1) + 1
      rw [Nat.dvd_add_right (dvd_mul_of_dvd_left hp_dvd _)]
      exact hprime.not_dvd_one
    rw [Nat.factorization_mul (mul_ne_zero hhpos.ne' hradpos.ne') hqpos.ne',
      Nat.factorization_mul hhpos.ne' hradpos.ne', Finsupp.add_apply, Finsupp.add_apply, hrad, hq]
    push_cast
    simp

private theorem next_spec (L : List ℕ) (h : 1 < L.headD 0) :
    next L ∉ L ∧ Adm (L.headD 0) (next L) := by
  exact Nat.sInf_mem (exists_unused_admissible L h)

theorem heads (k : ℕ) : 1 < (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hnew, hpos, _⟩ := next_spec (terms k) ih
    have hm : 1 ∈ terms k := by simpa only [a_one] using mem_terms k 1 le_rfl (by omega)
    have hne : next (terms k) ≠ 1 := fun e => hnew (e.symm ▸ hm)
    change 1 < next (terms k)
    omega

lemma step_ok : (∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k) := fun k => ⟨(next_spec _ (heads k)).2.1, (next_spec _ (heads k)).1⟩

lemma seen_mem {k m : ℕ} (hm : m ∈ terms k) (hm1 : 1 < m) : (∃ k, (terms k).headD 0 = m) := by
  induction k with
  | zero =>
    simp [terms] at hm
    exact ⟨0, show 2 = m by omega⟩
  | succ k ih =>
    rw [terms, List.mem_cons] at hm
    exact hm.elim (fun h => ⟨k+1,h.symm⟩) ih

lemma head_eq (k : ℕ) : (terms k).headD 0 = a (k+2) := by
  cases k with
  | zero => rfl
  | succ k => exact (a_add_three k).symm

lemma step {k h m : ℕ} (hk : (terms k).headD 0 = h) (ad : Adm h m) (un : m ∉ terms k) :
    Adm h (next (terms k)) ∧ next (terms k) ≤ m := by
  subst h
  have he : ∃ v, v ∉ terms k ∧ Adm ((terms k).headD 0) v := ⟨m, un, ad⟩
  exact ⟨(Nat.sInf_mem he).2,Nat.sInf_le (s := {v | v ∉ terms k ∧ Adm ((terms k).headD 0) v}) ⟨un,ad⟩⟩

lemma common {m h p : ℕ} (pp : p.Prime) (a : p ∣ m) (b : p ∣ h) : Nat.gcd m h ≠ 1 :=
  Nat.not_coprime_of_dvd_of_dvd pp.one_lt a b

lemma transport {h m r : ℕ} (hh : 1 < h) (ad : Adm h m) (pr : r.Prime) (rh : h < r)
    (rm : m < r) : Adm (h*r) m ∧ Adm h (m*r) := by
  have hn : h ≠ 0 := by omega
  have mn := ad.1.ne'
  have r1 := pr.one_lt
  have rc : ¬r ∣ h := Nat.not_dvd_of_pos_of_lt (by omega) rh
  have f (p : ℕ) (hp : p ∈ h.primeFactors) : r.factorization p = 0 := by
    have ne : p ≠ r := fun e => rc (e ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [pr.factorization]
    simp [ne]
  constructor
  · refine ⟨ad.1,fun hc => ad.2.1 (Nat.Coprime.of_dvd_right (dvd_mul_right h r) hc),?_⟩
    intro p hp
    rw [Nat.factorization_mul hn pr.ne_zero,Finsupp.add_apply]
    rw [Nat.primeFactors_mul hn pr.ne_zero,Finset.mem_union,pr.primeFactors,Finset.mem_singleton] at hp
    rcases hp with hp|rfl
    · rw [f p hp,add_zero]
      exact ad.2.2 p hp
    · rw [pr.factorization_self,Nat.factorization_eq_zero_of_not_dvd rc,
        Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ad.1 rm)]
      decide
  · refine ⟨Nat.mul_pos ad.1 pr.pos,fun hc => ad.2.1 (Nat.Coprime.of_dvd_left (dvd_mul_right m r) hc),?_⟩
    intro p hp
    rw [Nat.factorization_mul mn pr.ne_zero,Finsupp.add_apply,f p hp,add_zero]
    exact ad.2.2 p hp

lemma esc (b : ℕ) : ∃ t, ∀ k ≥ t, b < next (terms k) := by
    induction b with
    | zero => exact ⟨0,fun k _ => (step_ok k).1⟩
    | succ b ih =>
      obtain ⟨t,ht⟩ := ih
      by_cases e : ∃ i ≥ t, next (terms i) = b+1
      · obtain ⟨i,hi,he⟩ := e
        refine ⟨i+1,fun k hk => ?_⟩
        have ne := ne_of_lt' step_ok (i+3) (k+3) (by omega) (by omega)
        rw [a_add_three,a_add_three,he] at ne
        have := ht k (by omega)
        omega
      · push Not at e
        exact ⟨t,fun k hk => by have := ht k hk; have := e k hk; omega⟩

lemma force {h m : ℕ} (hh : 1 < h) (mh : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = h * q)) (ad : Adm h m) : (∃ k, (terms k).headD 0 = m) := by
  have hm : 1 < m := lt_of_le_of_ne ad.1 (fun e => ad.2.1 (by rw [← e]; simp))
  by_contra miss
  have many (t : ℕ) : ∃ k ≥ t, next (terms k) ≤ m := by
    obtain ⟨q,hq,pq,k,hk⟩ := mh ((terms t).sum+h+m)
    refine ⟨k,?_,(step hk (transport hh ad pq (by omega) (by omega)).1
      (fun he => miss (seen_mem he hm))).2⟩
    by_contra! hkt
    rw [head_eq] at hk
    have hm' := mem_terms t (k+2) (by omega) (by omega)
    rw [hk] at hm'
    have := List.le_sum_of_mem hm'
    have := Nat.le_mul_of_pos_left q (show 0<h by omega)
    omega
  obtain ⟨t,ht⟩ := esc m
  obtain ⟨k,hk,hkm⟩ := many t
  exact (ht k hk).not_ge hkm
lemma propagate {h m : ℕ} (hh : 1 < h) (mh : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = h * q)) (ad : Adm h m) : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = m * q) := by
  intro B
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (h+m+B+1)
  exact ⟨q,by omega,pq,force hh mh (transport hh ad pq (by omega) (by omega)).2⟩

lemma pair_val {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (i j : ℕ) :
    (p^i*q^j).factorization p = i ∧ (p^i*q^j).factorization q = j := by
  rw [Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) (pow_ne_zero _ pq.ne_zero),
    Nat.factorization_pow,Nat.factorization_pow,pp.factorization,pq.factorization]
  simp [ne,Ne.symm ne]

lemma prime_move {p m : ℕ} (pp : p.Prime) (hm : 0 < m) (val : m.factorization p = 2) :
    Adm p m := by
  refine ⟨hm,common pp (Nat.dvd_of_factorization_pos (by omega : m.factorization p ≠ 0)) dvd_rfl,?_⟩
  rw [pp.primeFactors]
  simpa only [Finset.mem_singleton,forall_eq,val,pp.factorization_self] using
    (by decide : ((↑(2:ℕ) : ℤ) - ↑(1:ℕ)).natAbs = 1)

lemma pair_move {p q m : ℕ} (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (i j : ℕ)
    (hm : 0 < m) (vp : m.factorization p = i) (vq : m.factorization q = j) (hj : 0 < j) :
    Adm (p^(i+1)*q^(j+1)) m := by
  refine ⟨hm, common pq (Nat.dvd_of_factorization_pos (by omega : m.factorization q ≠ 0))
    (dvd_mul_of_dvd_right (dvd_pow_self q (by omega : j+1 ≠ 0)) _),?_⟩
  intro r hr
  rw [Nat.primeFactors_mul (pow_ne_zero _ pp.ne_zero) (pow_ne_zero _ pq.ne_zero),
    Nat.primeFactors_pow _ (by omega : i+1 ≠ 0),Nat.primeFactors_pow _ (by omega : j+1 ≠ 0),
    pp.primeFactors,pq.primeFactors,Finset.mem_union,Finset.mem_singleton,Finset.mem_singleton] at hr
  obtain ⟨h1,h2⟩ := pair_val pp pq ne (i+1) (j+1)
  rcases hr with rfl|rfl <;> omega

lemma spread {p q m : ℕ} (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (mp : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = p * q))
    (hm : 0 < m) (nd : ¬ p ∣ m) (dv : q ∣ m) : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = m * q) ∧ (∃ k, (terms k).headD 0 = m) := by
  let e := m.factorization q
  have ep : 0 < e := (Nat.Prime.factorization_pos_of_dvd pq hm.ne' dv)
  have ppos := pp.pos
  have qpos := pq.pos
  have a1 : Adm p (p^2*q^(e+2)) :=
    prime_move pp (by positivity) (pair_val pp pq ne 2 (e+2)).1
  have a2 : Adm (p^2*q^(e+2)) (p^1*q^(e+1)) :=
    pair_move pp pq ne 1 (e+1) (by positivity) (pair_val pp pq ne 1 (e+1)).1
      (pair_val pp pq ne 1 (e+1)).2 (by omega)
  have a3 : Adm (p^1*q^(e+1)) m :=
    pair_move pp pq ne 0 e hm (Nat.factorization_eq_zero_of_not_dvd nd) rfl ep
  have h1 : 1 < p^2*q^(e+2) := by
    exact (one_lt_pow₀ pp.one_lt (by decide : 2 ≠ 0)).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have h2 : 1 < p^1*q^(e+1) := by
    exact (one_lt_pow₀ pp.one_lt (by decide : 1 ≠ 0)).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have middle := propagate h1 (propagate pp.one_lt mp a1) a2
  exact ⟨propagate h2 middle a3,force h2 middle a3⟩

lemma all_seen {p : ℕ} (pp : p.Prime) (mp : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = p * q)) (m : ℕ) (hm : 1 < m) : (∃ k, (terms k).headD 0 = m) := by
  obtain ⟨q,pq,qd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨r,hr,pr⟩ := Nat.exists_infinite_primes (p+q+m+1)
  have mr := spread pp pr (by omega) mp pr.pos
    ((Nat.prime_dvd_prime_iff_eq pp pr).not.mpr (by omega)) (dvd_refl r)
  exact (spread pr pq (by omega) mr.1 (by omega : 0 < m)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) qd).2

lemma follow {h m : ℕ} (sh : (∃ k, (terms k).headD 0 = h)) (hm : 1 < m) (ad : Adm h m) (miss : ¬(∃ k, (terms k).headD 0 = m)) :
    ∃ k, (terms k).headD 0 = h ∧ Adm h (next (terms k)) ∧ next (terms k) < m := by
  obtain ⟨k,hk⟩ := sh
  obtain ⟨ok,le⟩ := step hk ad (fun ht => miss (seen_mem ht hm))
  exact ⟨k,hk,ok,lt_of_le_of_ne le (fun e => miss ⟨k+1,e⟩)⟩

lemma exp_drop {p h m : ℕ} (pr : p.Prime) (ad : Adm h m) (v : h.factorization p = 2) :
    p ∣ m := by
  have pm := ad.2.2 p (Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos (by omega : h.factorization p ≠ 0),
    by intro e; rw [e] at v; simp at v⟩)
  exact Nat.dvd_of_factorization_pos (by omega)

lemma exp_rise {p m : ℕ} (pr : p.Prime) (ad : Adm p m) : p^2 ∣ m := by
  have pd : p ∣ m := by
    by_contra no
    exact ad.2.1 ((pr.coprime_iff_not_dvd.mpr no).symm.gcd_eq_one)
  have f := ad.2.2 p (by simp [pr.primeFactors])
  have := pr.factorization_pos_of_dvd ad.1.ne' pd
  rw [pr.factorization_self] at f
  exact (Nat.Prime.pow_dvd_iff_le_factorization pr ad.1.ne').mpr (by omega)

lemma either_multiple {p : ℕ} (pr : p.Prime) (hp : 3 < p) (sp : (∃ k, (terms k).headD 0 = p)) :
    (∃ k, (terms k).headD 0 = (2*p)) ∨ (∃ k, (terms k).headD 0 = (3*p)) := by
  by_contra! no
  have pv := pr.pos
  have sq : (p^2).factorization p = 2 := by simp [Nat.factorization_pow,pr.factorization_self]
  have v2 := pair_val Nat.prime_two pr (by omega) 1 1
  have v3 := pair_val Nat.prime_three pr (by omega) 1 1
  have vd := pair_val Nat.prime_two pr (by omega) 1 2
  simp only [pow_one] at v2 v3 vd
  have a2 : Adm (p^2) (2*p) := by
    refine ⟨by omega,common pr (dvd_mul_left _ _) (dvd_pow_self _ (by decide : 2 ≠ 0)),?_⟩
    rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0),pr.primeFactors]
    intro r hr
    rw [Finset.mem_singleton] at hr
    subst r
    omega
  have ss : (∃ k, (terms k).headD 0 = (p^2)) := by
    by_contra miss
    obtain ⟨k,hk,ad,lt⟩ := follow sp (one_lt_pow₀ pr.one_lt (by decide : 2 ≠ 0))
      (prime_move pr (by positivity) sq) miss
    exact lt.not_ge (Nat.le_of_dvd ad.1 (exp_rise pr ad))
  obtain ⟨i,hi,ai,li⟩ := follow ss (by omega : 1 < 2*p) a2 (not_exists.mpr no.1)
  have ei : next (terms i) = p := by
    obtain ⟨c,hc⟩ := exp_drop pr ai sq
    have := ai.1
    rcases c with _|_|c
    · simp at hc; omega
    · simpa using hc
    · have := Nat.mul_le_mul_left p (show 2 ≤ c+1+1 by omega)
      omega
  have sd : (∃ k, (terms k).headD 0 = (2*p^2)) := by
    by_contra miss
    have pp := one_lt_pow₀ pr.one_lt (by decide : 2 ≠ 0)
    obtain ⟨k,hk,ad,lt⟩ := follow sp (by omega : 1 < 2*p^2) (prime_move pr (by positivity) vd.2) miss
    obtain ⟨c,hc⟩ := exp_rise pr ad
    have hn := ad.1
    have eq : next (terms k) = p^2 := by
      rcases c with _|_|c
      · simp at hc; omega
      · simpa using hc
      · have := Nat.mul_le_mul_left (p^2) (show 2 ≤ c+1+1 by omega)
        omega
    have he : a (k+2) = a (i+3) := by rw [← head_eq,hk,a_add_three,ei]
    have he' : a (k+3) = a (i+2) := by rw [← head_eq i,hi,a_add_three,eq]
    by_cases h : k < i+1
    · exact ne_of_lt' step_ok _ _ (by omega) (by omega) he
    · exact ne_of_lt' step_ok _ _ (by omega) (by omega) he'.symm
  have a3 : Adm (2*p^2) (3*p) := by
    have val : (3*p).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [Nat.prime_two.dvd_mul,Nat.prime_dvd_prime_iff_eq Nat.prime_two pr]
      omega
    simpa only [Nat.zero_add,pow_one] using (pair_move Nat.prime_two pr (by omega) 0 1
      (by omega : 0 < 3*p) val v3.2 (by decide))
  obtain ⟨j,hj,aj,lj⟩ := follow sd (by omega : 1 < 3*p) a3 (not_exists.mpr no.2)
  have ej : next (terms j) = p := by
    obtain ⟨c,hc⟩ := exp_drop pr aj vd.2
    have := aj.1
    rcases c with _|_|_|c
    · simp at hc; omega
    · simpa using hc
    · exact False.elim (no.1 (j+1) (hc.trans (mul_comm _ _)))
    · have := Nat.mul_le_mul_left p (show 3 ≤ c+1+1+1 by omega)
      omega
  have same : a (i+3) = a (j+3) := by rw [a_add_three,a_add_three,ei,ej]
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · exact ne_of_lt' step_ok _ _ (by omega) (by omega) same
  · have := sq
    have := one_lt_pow₀ pr.one_lt (by decide : 2 ≠ 0)
    omega
  · exact ne_of_lt' step_ok _ _ (by omega) (by omega) same.symm
theorem coverage (many : (∀ B : ℕ, ∃ p > B, Nat.Prime p ∧ (∃ k, (terms k).headD 0 = p))) : (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  have cases : (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = 2 * q) ∨ (∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = 3 * q) := by
    by_contra h
    push Not at h
    obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := h
    obtain ⟨p,hp,pr,sp⟩ := many (b+c+3)
    exact (either_multiple pr (by omega) sp).elim (not_exists.mpr (hb p (by omega) pr)) (not_exists.mpr (hc p (by omega) pr))
  intro m hm
  rcases eq_or_lt_of_le hm with rfl|hm'
  · exact ⟨1,by decide,a_one⟩
  have sm := cases.elim (fun h => all_seen Nat.prime_two h m hm')
    (fun h => all_seen Nat.prime_three h m hm')
  obtain ⟨k,hk⟩ := sm
  exact ⟨k+2,by omega,(head_eq k).symm.trans hk⟩

lemma square_extension {h m p : ℕ} (ad : Adm h m) (pr : p.Prime) (big : m < p) :
    Adm h (m*p^2) := by
  refine ⟨Nat.mul_pos ad.1 (pow_pos pr.pos _),fun hc =>
    ad.2.1 (Nat.Coprime.of_dvd_left (dvd_mul_right m _) hc),?_⟩
  intro r hr
  have he := ad.2.2 r hr
  rw [Nat.factorization_mul ad.1.ne' (pow_ne_zero _ pr.ne_zero),
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases e : r = p
  · subst r
    rw [Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ad.1 big)] at he ⊢
    rw [pr.factorization_self]
    omega
  · rw [pr.factorization]
    simpa [e,Ne.symm e] using he

lemma recurrent_hit {m : ℕ} (recurs : ∀ t : ℕ, ∃ k ≥ t, Adm ((terms k).headD 0) m) :
    ∃ k, (terms k).headD 0 = m := by
  by_contra miss
  obtain ⟨t,ht⟩ := esc m
  obtain ⟨k,hk,ad⟩ := recurs t
  have hm : 1 < m := lt_of_le_of_ne ad.1 (fun e => ad.2.1 (by rw [← e]; simp))
  exact (ht k hk).not_ge (step rfl ad (fun h => miss (seen_mem h hm))).2



private theorem val_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]

private theorem val_sq (q p : ℕ) : (q^2).factorization p = 2*q.factorization p := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

private theorem val_other {p q : ℕ} (hq : q.Prime) (ne : p ≠ q) :
    q.factorization p = 0 := by
  rw [hq.factorization]
  simp [ne,Ne.symm ne]

private theorem val_one (p : ℕ) : Nat.factorization 1 p = 0 := by
  simp

/-- Divide by the radical. Each positive exponent decreases by one. -/
lemma peel {x : ℕ} (hx : 1 < x) :
    ∃ d : ℕ, 0 < d ∧ d < x ∧ ∀ p : ℕ, p.Prime →
      d.factorization p = x.factorization p - 1 := by
  let r := ∏ p ∈ x.primeFactors, p
  have hr : r ∣ x := Nat.prod_primeFactors_dvd x
  obtain ⟨d,he⟩ := hr
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at he; omega)
  have rp : 0 < r := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at he; omega)
  have xn : x ≠ 0 := by omega
  have val (p : ℕ) (mem : p ∈ x.primeFactors) : r.factorization p = 1 := by
    dsimp [r]
    rw [Nat.factorization_prod_apply (fun l hl => (Nat.prime_of_mem_primeFactors hl).ne_zero)]
    rw [Finset.sum_eq_single p]
    · exact (Nat.prime_of_mem_primeFactors mem).factorization_self
    · intro l hl ne
      rw [(Nat.prime_of_mem_primeFactors hl).factorization]
      simp [ne.symm]
    · exact fun h => (h mem).elim
  obtain ⟨f,pf,fx⟩ := Nat.exists_prime_and_dvd (ne_of_gt hx)
  have vr := val f (Nat.mem_primeFactors.mpr ⟨pf,fx,xn⟩)
  have fr : f ∣ r := Nat.dvd_of_factorization_pos (by omega : r.factorization f ≠ 0)
  have rbig := pf.one_lt.trans_le (Nat.le_of_dvd rp fr)
  have dl : d < x := by
    have a := Nat.mul_lt_mul_of_pos_right rbig dp
    rw [one_mul,← he] at a
    exact a
  refine ⟨d,dp,dl,?_⟩
  intro p pp
  by_cases dv : p ∣ x
  · have eq : x.factorization p = r.factorization p + d.factorization p := by
      rw [he,val_mul rp dp]
    have := val p (Nat.mem_primeFactors.mpr ⟨pp,dv,xn⟩)
    omega
  · have dn : ¬ p ∣ d := fun h => dv (by rw [he]; exact Nat.dvd_trans h (Nat.dvd_mul_left _ _))
    simp only [Nat.factorization_eq_zero_of_not_dvd dv,Nat.factorization_eq_zero_of_not_dvd dn,Nat.zero_sub]

lemma peeled_move {x d : ℕ} (hx : 1 < x) (hd : 1 < d)
    (v : ∀ p : ℕ, p.Prime → d.factorization p = x.factorization p - 1) :
    Adm x d ∧ ∀ y, Adm x y → d ∣ y := by
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hd)
  have dn : d ≠ 0 := by omega
  have xn : x ≠ 0 := by omega
  have px : p ∣ x := by
    have := pp.factorization_pos_of_dvd dn pd
    have := v p pp
    exact Nat.dvd_of_factorization_pos (by omega)
  constructor
  · refine ⟨by omega,common pp pd px,?_⟩
    intro q hq
    have pq := Nat.prime_of_mem_primeFactors hq
    have := pq.factorization_pos_of_dvd xn (Nat.dvd_of_mem_primeFactors hq)
    have := v q pq
    omega
  · intro y hy
    apply (Nat.factorization_prime_le_iff_dvd dn hy.1.ne').mp
    intro q pq
    rw [v q pq]
    by_cases qx : q ∣ x
    · have := hy.2.2 q (Nat.mem_primeFactors.mpr ⟨pq,qx,xn⟩)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd qx]
      omega

/-- The stripped value is either earlier or forced at the next step. -/
lemma peeled_hit {x d : ℕ} (hx : 1 < x) (hd : 1 < d)
    (v : ∀ p : ℕ, p.Prime → d.factorization p = x.factorization p - 1)
    (sx : ∃ k, (terms k).headD 0 = x) : ∃ k, (terms k).headD 0 = d := by
  obtain ⟨ad,low⟩ := peeled_move hx hd v
  apply Classical.byContradiction
  intro miss
  obtain ⟨k,_,ok,lt⟩ := follow sx hd ad miss
  exact lt.not_ge (Nat.le_of_dvd ok.1 (low _ ok))

lemma flat_move {x p : ℕ} (flat : ∀ q : ℕ, q.Prime → x.factorization q ≤ 1)
    (pp : p.Prime) (dv : p ∣ x) : Adm x (p^2) := by
  refine ⟨pow_pos pp.pos _,common pp (dvd_pow_self _ (by decide : 2 ≠ 0)) dv,?_⟩
  intro q hq
  have pq := Nat.prime_of_mem_primeFactors hq
  have a := flat q pq
  have b := pq.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hq).2.2
    (Nat.dvd_of_mem_primeFactors hq)
  rw [val_sq]
  by_cases eq : q = p
  · subst q
    rw [pp.factorization_self]
    omega
  · rw [val_other pp eq]
    omega

lemma square_down {p : ℕ} (pp : p.Prime) : Adm (p^2) p := by
  refine ⟨pp.pos,common pp dvd_rfl (dvd_pow_self _ (by decide : 2 ≠ 0)),?_⟩
  intro q hq
  rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0),pp.primeFactors,Finset.mem_singleton] at hq
  subst q
  have vs : (p^2).factorization p = 2 := by rw [val_sq,pp.factorization_self] <;> decide
  rw [vs,pp.factorization_self]
  decide

/-- At least one prime divisor of each head has itself occurred somewhere.
Choose a factor shared with the actual successor in the squarefree case. -/
lemma seen_factor (x : ℕ) (sx : ∃ k, (terms k).headD 0 = x) :
    ∃ p, Nat.Prime p ∧ p ∣ x ∧ (∃ k, (terms k).headD 0 = p) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    obtain ⟨i,hi⟩ := sx
    have hx : 1 < x := hi ▸ heads i
    obtain ⟨d,dp,lt,v⟩ := peel hx
    by_cases big : 1 < d
    · obtain ⟨p,pp,pd,sp⟩ := ih d lt (peeled_hit hx big v ⟨i,hi⟩)
      have := pp.factorization_pos_of_dvd dp.ne' pd
      have := v p pp
      exact ⟨p,pp,Nat.dvd_of_factorization_pos (by omega),sp⟩
    have flat (q : ℕ) (pq : q.Prime) : x.factorization q ≤ 1 := by
      have a := v q pq
      rw [show d = 1 by omega] at a
      rw [val_one] at a
      omega
    have ok : Adm x (next (terms i)) := by
      rw [← hi]
      exact (next_spec _ (heads i)).2
    obtain ⟨p,pp,pg⟩ := Nat.exists_prime_and_dvd ok.2.1
    have px := pg.trans (Nat.gcd_dvd_right _ _)
    have py := pg.trans (Nat.gcd_dvd_left _ _)
    have v1 := pp.factorization_pos_of_dvd (show x ≠ 0 by omega) px
    have v2 := pp.factorization_pos_of_dvd ok.1.ne' py
    have v3 := ok.2.2 p (Nat.mem_primeFactors.mpr ⟨pp,px,by omega⟩)
    have v4 := flat p pp
    have sq : p^2 ∣ next (terms i) :=
      (Nat.Prime.pow_dvd_iff_le_factorization pp ok.1.ne').mpr (by omega)
    have sm := Nat.one_lt_pow (by decide : 2 ≠ 0) pp.one_lt
    have ss : ∃ k, (terms k).headD 0 = p^2 := by
      by_cases earlier : p^2 ∈ terms i
      · exact seen_mem earlier sm
      have le := (step hi (flat_move flat pp px) earlier).2
      exact ⟨i+1,le_antisymm le (Nat.le_of_dvd ok.1 sq)⟩
    refine ⟨p,pp,px,?_⟩
    apply Classical.byContradiction
    intro miss
    obtain ⟨k,_,ad,l⟩ := follow ss pp.one_lt (square_down pp) miss
    have ps : (p^2).factorization p = 2 := by rw [val_sq,pp.factorization_self] <;> decide
    exact l.not_ge (Nat.le_of_dvd ad.1 (exp_drop pp ad ps))


/-- Prime multiples of any fixed h > 1 suffice, since a legal path
from h to a prime can always be built by stripping exponents. -/
lemma model_covers (h : ℕ) (hh : 1 < h)
    (model : ∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = h*q) :
    OMA.R_oeis_a379441_R1.H3 := by
  induction h using Nat.strongRecOn with
  | ind x ih =>
    obtain ⟨d,dp,lt,v⟩ := peel hh
    by_cases big : 1 < d
    · exact ih d lt big (propagate hh model (peeled_move hh big v).1)
    have flat (q : ℕ) (pq : q.Prime) : x.factorization q ≤ 1 := by
      have a := v q pq
      rw [show d = 1 by omega] at a
      rw [val_one] at a
      omega
    obtain ⟨p,pp,px⟩ := Nat.exists_prime_and_dvd (ne_of_gt hh)
    have ms := propagate hh model (flat_move flat pp px)
    have mp := propagate (Nat.one_lt_pow (by decide : 2 ≠ 0) pp.one_lt) ms (square_down pp)
    intro m hm
    rcases eq_or_lt_of_le hm with rfl|ltm
    · exact ⟨1,by decide,a_one⟩
    obtain ⟨i,hi⟩ := all_seen pp mp m ltm
    exact ⟨i+2,by omega,(head_eq _).symm.trans hi⟩

/-- This removes the first-square hypothesis from the surjectivity
direction of R2. A repeated move m gives m*q^2, then D(m)*q. -/
theorem recurrent_covers (m : ℕ)
    (many : ∀ t : ℕ, ∃ i ≥ t, Adm ((terms i).headD 0) m) :
    OMA.R_oeis_a379441_R1.H3 := by
  obtain ⟨i,hi⟩ := recurrent_hit many
  have hm : 1 < m := hi ▸ heads i
  obtain ⟨d,dp,lt,v⟩ := peel hm
  have tagged (B : ℕ) : ∃ q > B, Nat.Prime q ∧ ∃ k, (terms k).headD 0 = d*q := by
    obtain ⟨q,high,pq⟩ := Nat.exists_infinite_primes (B+m+1)
    have qm : m < q := by omega
    have seen : ∃ k, (terms k).headD 0 = m*q^2 := by
      apply recurrent_hit
      intro t
      obtain ⟨j,hj,ad⟩ := many t
      exact ⟨j,hj,square_extension ad pq qm⟩
    have h1 := Nat.lt_of_lt_of_le hm (Nat.le_mul_of_pos_right m (Nat.pow_pos (n := 2) pq.pos))
    have h2 := Nat.lt_of_lt_of_le pq.one_lt (Nat.le_mul_of_pos_left q dp)
    refine ⟨q,by omega,pq,peeled_hit h1 h2 ?_ seen⟩
    intro p pp
    rw [val_mul dp pq.pos,val_mul (show 0 < m by omega) (Nat.pow_pos (n := 2) pq.pos),val_sq]
    have := v p pp
    by_cases eq : p = q
    · subst p
      rw [pq.factorization_self]
      have z := Nat.factorization_eq_zero_of_not_dvd
        (Nat.not_dvd_of_pos_of_lt (show 0 < m by omega) qm)
      omega
    · rw [val_other pq eq]
      omega
  by_cases big : 1 < d
  · exact model_covers d big tagged
  apply coverage
  intro B
  obtain ⟨q,hq,pq,sq⟩ := tagged B
  rw [show d = 1 by omega,one_mul] at sq
  exact ⟨q,hq,pq,sq⟩

/- A finite prefix has a value bound. -/
private theorem value_cap (u : Nat → Nat) (n : Nat) :
    ∃ M, ∀ i, i < n → u i ≤ M := by
  induction n with
  | zero => exact ⟨0,by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨M,hm⟩ := ih
    refine ⟨M+u n,?_⟩
    intro i hi
    by_cases h : i < n
    · have := hm i h
      omega
    · have e : i = n := by omega
      rw [e]
      omega

/- In the absence of a recurrent move, eventually no move below any
fixed cutoff is admissible, irrespective of previous use. -/
private theorem avoid_small (A : Nat → Nat → Prop)
    (gone : ∀ m, ∃ N, ∀ i, N ≤ i → ¬ A i m) (B : Nat) :
    ∃ N, ∀ i, N ≤ i → ∀ m, m ≤ B → ¬ A i m := by
  induction B with
  | zero =>
    obtain ⟨N,h⟩ := gone 0
    exact ⟨N,fun i hi m hm => by rw [show m = 0 by omega]; exact h i hi⟩
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨K,hK⟩ := gone (B+1)
    refine ⟨N+K,?_⟩
    intro i hi m hm
    by_cases le : m ≤ B
    · exact hN i (by omega) m le
    · rw [show m = B+1 by omega]
      exact hK i (by omega)

/-- Descent by one exponent level forces uniform escape on a finite set
of primes. The base case needs only one of those primes in each head. -/
private theorem levels (u : Nat → Nat) (A : Nat → Nat → Prop)
    (P : Nat → Prop) (v : Nat → Nat → Nat) (C : Nat)
    (gone : ∀ m, ∃ N, ∀ i, N ≤ i → ¬ A i m)
    (base : ∀ i, ∃ p, P p ∧ p ≤ C ∧ 0 < v (u i) p)
    (lower : ∀ i k, (∀ p, P p → p ≤ C → v (u i) p ≤ k+1) →
      ∃ m, A i m ∧ (m ≤ C*C ∨ ∃ j, u j = m ∧ ∀ p, P p → p ≤ C → v m p ≤ k))
    (k : Nat) :
    ∃ N, ∀ i, N ≤ i → ∃ p, P p ∧ p ≤ C ∧ k < v (u i) p := by
  induction k with
  | zero => exact ⟨0,fun i _ => base i⟩
  | succ k ih =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨B,hB⟩ := value_cap u L
    obtain ⟨N,hN⟩ := avoid_small A gone (C*C+B)
    refine ⟨N,?_⟩
    intro i hi
    apply Classical.byContradiction
    intro miss
    have small (p : Nat) (hp : P p) (hc : p ≤ C) : v (u i) p ≤ k+1 := by
      by_cases high : k+1 < v (u i) p
      · exact False.elim (miss ⟨p,hp,hc,high⟩)
      omega
    obtain ⟨m,ad,opt⟩ := lower i k small
    apply hN i hi m _ ad
    rcases opt with le | older
    · omega
    · obtain ⟨j,e,b⟩ := older
      by_cases jlow : j < L
      · have := hB j jlow
        omega
      · obtain ⟨p,hp,hc,tall⟩ := hL j (by omega)
        rw [e] at tall
        exact False.elim (Nat.not_le_of_lt tall (b p hp hc))

/-- Extend bounded subsequences one prime at a time. The cutoff is
on the primes, never on the size or position of a term. -/
private theorem simultaneous (P : Nat → Prop) (f : Nat → Nat → Nat)
    (notzero : ¬ P 0)
    (single : ∀ p, P p → ∃ b, ∀ t, ∃ i, t ≤ i ∧ f i p ≤ b)
    (join : ∀ p, P p →
      (∃ b, ∀ t, ∃ i, t ≤ i ∧ ∀ q, P q → q < p → f i q ≤ b) →
      (∃ b, ∀ t, ∃ i, t ≤ i ∧ f i p ≤ b) →
      ∃ b, ∀ t, ∃ i, t ≤ i ∧ ∀ q, P q → q ≤ p → f i q ≤ b)
    (C : Nat) : ∃ b, ∀ t, ∃ i, t ≤ i ∧ ∀ p, P p → p ≤ C → f i p ≤ b := by
  induction C with
  | zero =>
    refine ⟨0,fun t => ⟨t,Nat.le_refl _,?_⟩⟩
    intro p hp le
    rw [show p = 0 by omega] at hp
    exact False.elim (notzero hp)
  | succ C ih =>
    by_cases pr : P (C+1)
    · apply join (C+1) pr _ (single _ pr)
      obtain ⟨b,hb⟩ := ih
      refine ⟨b,?_⟩
      intro t
      obtain ⟨i,hi,low⟩ := hb t
      exact ⟨i,hi,fun q hq lt => low q hq (by omega)⟩
    obtain ⟨b,hb⟩ := ih
    refine ⟨b,?_⟩
    intro t
    obtain ⟨i,hi,low⟩ := hb t
    refine ⟨i,hi,?_⟩
    intro q hq le
    have ne : q ≠ C+1 := fun e => pr (e ▸ hq)
    exact low q hq (by omega)


/-- In a counterexample, the maximum valuation over one fixed finite
set of primes must tend to infinity. The cutoff C is independent of b. -/
theorem concentration (miss : ¬ OMA.R_oeis_a379441_R1.H3) :
    ∃ C : ℕ, ∀ b : ℕ, ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      ∃ p : ℕ, p.Prime ∧ p ≤ C ∧ b < ((terms i).headD 0).factorization p := by
  have few : ∃ C : ℕ, ∀ p : ℕ, C < p → p.Prime → ∀ i, (terms i).headD 0 ≠ p := by
    apply Classical.byContradiction
    intro no
    apply miss
    apply coverage
    intro B
    apply Classical.byContradiction
    intro h
    exact no ⟨B,fun p hp pp i hi => h ⟨p,hp,pp,i,hi⟩⟩
  obtain ⟨C,cap⟩ := few
  let u := fun i : ℕ => (terms i).headD 0
  have base (i : ℕ) : ∃ p : ℕ, p.Prime ∧ p ≤ C ∧ 0 < (u i).factorization p := by
    obtain ⟨p,pp,px,sp⟩ := seen_factor (u i) ⟨i,rfl⟩
    have pc : p ≤ C := by
      apply Nat.le_of_not_lt
      intro h
      obtain ⟨k,hk⟩ := sp
      exact cap p h pp k hk
    exact ⟨p,pp,pc,pp.factorization_pos_of_dvd (show u i ≠ 0 by have : 1 < u i := heads i; omega) px⟩
  have gone (m : ℕ) : ∃ t : ℕ, ∀ i : ℕ, t ≤ i → ¬ Adm (u i) m := by
    apply Classical.byContradiction
    intro h
    apply miss
    apply recurrent_covers m
    intro t
    apply Classical.byContradiction
    intro no
    exact h ⟨t,fun i hi ad => no ⟨i,hi,ad⟩⟩
  refine ⟨C,fun b => levels u (fun i => Adm (u i)) Nat.Prime
    (fun x p => x.factorization p) C gone base ?_ b⟩
  intro i k small
  have hx : 1 < u i := heads i
  obtain ⟨d,dp,lt,v⟩ := peel hx
  by_cases big : 1 < d
  · obtain ⟨j,hj⟩ := peeled_hit hx big v ⟨i,rfl⟩
    refine ⟨d,(peeled_move hx big v).1,Or.inr ⟨j,hj,?_⟩⟩
    intro p pp pc
    have := small p pp pc
    rw [v p pp]
    omega
  · have flat (q : ℕ) (pq : q.Prime) : (u i).factorization q ≤ 1 := by
      have a := v q pq
      rw [show d = 1 by omega] at a
      rw [val_one] at a
      omega
    obtain ⟨p,pp,pc,pv⟩ := base i
    exact ⟨p^2,flat_move flat pp (Nat.dvd_of_factorization_pos pv.ne'),
      Or.inl (by rw [pow_two]; exact Nat.mul_le_mul pc pc)⟩

/-- The same small prime works throughout a whole window of any
prescribed finite length, although it can depend on the window. -/
theorem block_concentration (miss : ¬ OMA.R_oeis_a379441_R1.H3) :
    ∃ C : ℕ, ∀ b L : ℕ, ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      ∃ p : ℕ, p.Prime ∧ p ≤ C ∧ ∀ j : ℕ, j ≤ L → p^b ∣ a (i+j+2) := by
  obtain ⟨C,high⟩ := concentration miss
  refine ⟨C,?_⟩
  intro b L
  obtain ⟨N,hN⟩ := high (b+L)
  refine ⟨N,?_⟩
  intro i hi
  obtain ⟨p,pp,pc,tall⟩ := hN i hi
  have bound (j : ℕ) : b+L < ((terms (i+j)).headD 0).factorization p + j := by
    induction j with
    | zero => exact tall
    | succ j ih =>
      by_cases dv : p ∣ (terms (i+j)).headD 0
      · have hn := heads (i+j)
        have ad := (next_spec _ hn).2
        have rel := ad.2.2 p (Nat.mem_primeFactors.mpr ⟨pp,dv,by omega⟩)
        change b+L < (next (terms (i+j))).factorization p + (j+1)
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd dv] at ih
        omega
  refine ⟨p,pp,pc,?_⟩
  intro j hj
  rw [← head_eq (i+j)]
  apply (Nat.Prime.pow_dvd_iff_le_factorization pp (show (terms (i+j)).headD 0 ≠ 0 by
    have := heads (i+j)
    omega)).mpr
  have := bound j
  omega

theorem main : H1 → H2 → OMA.R_oeis_a379441_R1.H3 := by
  intro single together
  apply Classical.byContradiction
  intro miss
  obtain ⟨C,high⟩ := concentration miss
  obtain ⟨b,low⟩ := simultaneous Nat.Prime
    (fun i p => ((terms i).headD 0).factorization p) (by decide) single together C
  obtain ⟨t,ht⟩ := high b
  obtain ⟨i,hi,h⟩ := low t
  obtain ⟨p,pp,pc,pv⟩ := ht i hi
  exact Nat.not_le_of_lt pv (h p pp pc)

end OMA.R_oeis_a379441_R1_H3_R2
