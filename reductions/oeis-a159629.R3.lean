import OMAStatements.S_oeis_a159629

-- Reduction oeis-a159629.R3. Square samples at different ranks.
-- Credit: @Geespe
-- Scaling and greedy lemmas adapted from @anywheredoor.
-- Uses note #863398
-- Uses note #863399
-- Uses note #863400

namespace OMA.R_oeis_a159629_R3

open OMA.S_oeis_a159629
open Finset

/-- For each seed, along arbitrarily long prefixes, at most a third
of the square inputs have output gap greater than B times the root. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 < m → ∃ B : ℕ, ∀ L : ℕ, ∃ K ≥ L,
    3 * ((range K).filter fun i =>
      seq 4 ((i+1)^2-1) + B*(i+1) < seq (m^2) ((i+1)^2-1)).card ≤ K

/-- For arbitrarily large seeds and arbitrarily large sample spacings,
at least half the values of the two samples coincide as sets for every
sufficiently large sample size. The matching ranks need not agree. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ m ≥ M, ∀ B : ℕ, ∃ d > B, ∃ L : ℕ, ∀ N ≥ L,
    ∃ s : Finset ℕ, N ≤ 2*s.card ∧ ∀ i ∈ s, i < N ∧ ∃ j < N,
      seq (m^2) (((i+1)*d)^2-1) = seq 4 (((j+1)*d)^2-1)

section

private theorem represents_four (n : ℕ) : (∃ f : Fin 4 → ℕ, ∑ i, (f i)^2 = n) := by
  obtain ⟨a, b, d, e, h⟩ := Nat.sum_four_squares n
  refine ⟨![a, b, d, e], ?_⟩
  simpa [Fin.sum_univ_succ, Nat.add_assoc] using h

private theorem represents_c (n : ℕ) : (∃ f : Fin (c n) → ℕ, ∑ i, (f i)^2 = n) := by
  exact @Nat.sInf_mem {k : ℕ | (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)} ⟨4, represents_four n⟩

private theorem c_le {n k : ℕ} (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)) : c n ≤ k :=
  Nat.sInf_le h

private theorem c_le_four (n : ℕ) : c n ≤ 4 := c_le (represents_four n)

private theorem sq_mod_four (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  rw [show a = 2 * (a / 2) + a % 2 by omega]
  generalize a / 2 = b
  have hg : (2 * b + a % 2) ^ 2 = 4 * (b ^ 2 + b * (a % 2)) + (a % 2)^2 := by ring
  rw [hg]
  have hm : a % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 2 <;> omega

private theorem sum_sq_mod_four (k : ℕ) (f : Fin k → ℕ) :
    (∑ i, (f i) ^ 2) % 4 = (∑ i, f i % 2) % 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Nat.add_mod, Nat.add_mod (f 0 % 2)]
    rw [sq_mod_four, ih]
    have : f 0 % 2 < 4 := by omega
    rw [Nat.mod_eq_of_lt this]

private theorem represents_scale_up {n k : ℕ} (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)) : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = (4*n)) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => 2 * f i, ?_⟩
  simp only [mul_pow]
  norm_num
  rw [← Finset.mul_sum, hf]

private theorem represents_scale_down {n k : ℕ} (hk : k < 4) (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = (4*n))) :
    (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n) := by
  obtain ⟨f, hf⟩ := h
  have hle : (∑ i, f i % 2) ≤ k := by
    calc
      (∑ i, f i % 2) ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun _ _ => by omega
      _ = k := by simp
  have hz : (∑ i, f i % 2) % 4 = 0 := by
    rw [← sum_sq_mod_four, hf]
    omega
  have hzero : (∑ i, f i % 2) = 0 := by omega
  have heven (i : Fin k) : f i % 2 = 0 := by
    have hterm := Finset.single_le_sum (f := fun i => f i % 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨fun i => f i / 2, ?_⟩
  have hsum : (∑ i, (f i) ^ 2) = 4 * ∑ i, (f i / 2) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hdiv : f i = 2 * (f i / 2) := by have := heven i; omega
    nth_rw 1 [hdiv]
    ring
  rw [hsum] at hf
  change (∑ i, (f i / 2) ^ 2) = n
  omega

private theorem c_four_mul (n : ℕ) : c (4*n) = c n := by
  refine le_antisymm (c_le (represents_scale_up (represents_c n))) ?_

  by_cases h : c (4*n) < 4
  · exact c_le (represents_scale_down h (represents_c (4*n)))
  · exact (c_le_four n).trans (by omega)

private theorem c_four_pow_mul (j n : ℕ) : c (4^j*n) = c n := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, c_four_mul, ih]

private theorem c_class_unbounded {n : ℕ} (hn : 0 < n) (L : ℕ) :
    ∃ l : ℕ, L < l ∧ c l = c n := by
  refine ⟨4^(L+1)*n, ?_, c_four_pow_mul _ _⟩
  have hp : L+1 ≤ 4^(L+1) := Nat.le_of_lt (Nat.lt_pow_self (by decide))
  have hm : 4^(L+1) ≤ 4^(L+1)*n := Nat.le_mul_of_pos_right _ hn
  omega

private theorem seq_next_mem (s k : ℕ) :
    seq s k < seq s (k+1) ∧ c (seq s (k+1)) = c (k+2) := by
  rw [seq]
  exact @Nat.sInf_mem {l : ℕ | seq s k < l ∧ c l = c (k+2)}
    (c_class_unbounded (by omega) (seq s k))

private theorem seq_next_min {s k l : ℕ} (h : seq s k < l) (hc : c l = c (k+2)) :
    seq s (k+1) ≤ l := by
  rw [seq]
  exact @Nat.sInf_le {l : ℕ | seq s k < l ∧ c l = c (k+2)} l ⟨h, hc⟩

private theorem seq_strictMono (s : ℕ) : StrictMono (seq s) :=
  strictMono_nat_of_lt_succ fun k => (seq_next_mem s k).1

private theorem seq_seed_mono (k : ℕ) : Monotone fun s => seq s k := by
  induction k with
  | zero => intro a b hab; exact hab
  | succ k ih =>
    intro a b hab
    obtain ⟨hlt, hc⟩ := seq_next_mem b k
    exact seq_next_min ((ih hab).trans_lt hlt) hc

private theorem seq_eq_of_eq_later {a b k j : ℕ} (h : seq a k = seq b k) (hkj : k ≤ j) :
    seq a j = seq b j := by
  induction j, hkj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [seq, seq, ih]


end

/-- A meeting of the outside seeds catches the entire interval. -/
theorem interval_merge {a b t : ℕ} (h : seq (a^2) t = seq (b^2) t)
    {r : ℕ} (hl : a ≤ r) (hu : r ≤ b) : seq (r^2) t = seq (a^2) t := by
  have h₁ : seq (a^2) t ≤ seq (r^2) t := seq_seed_mono t (Nat.pow_le_pow_left hl 2)
  have h₂ : seq (r^2) t ≤ seq (b^2) t := seq_seed_mono t (Nat.pow_le_pow_left hu 2)
  exact le_antisymm (h₂.trans h.ge) h₁

private theorem advance (s : ℕ) {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
    seq s (u^2-1) + v^2 ≤ seq s (v^2-1) + u^2 := by
  have hp : 0 < u^2 := by positivity
  have h := Nat.pow_le_pow_left huv 2
  have grow (a b : ℕ) (hab : a ≤ b) : seq s a + b ≤ seq s b + a := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      have := (seq_next_mem s b).1
      omega
  have := grow (u^2-1) (v^2-1) (by omega)
  omega

/-- A common value at distinct square ranks forces separation at
every intermediate square, including both endpoints. -/
theorem between {s u v k : ℕ} (hu : 0 < u) (hl : u ≤ k) (hr : k ≤ v)
    (h : seq s (u^2-1) = seq 4 (v^2-1)) :
    seq 4 (k^2-1) + v^2 ≤ seq s (k^2-1) + u^2 := by
  have a := advance s hu hl
  have b := advance 4 (hu.trans_le hl) hr
  omega

/-- If the walks have never agreed at equal ranks, a shared sample
forces the next d roots to have gap greater than B times the root. -/
theorem hit_block {s i j B d k : ℕ} (hd : B < d)
    (hne : ∀ t, seq 4 t < seq s t)
    (h : seq s (((i+1)*d)^2-1) = seq 4 (((j+1)*d)^2-1))
    (hl : (i+1)*d ≤ k) (hr : k ≤ (i+1)*d+d) :
    seq 4 (k^2-1) + B*k < seq s (k^2-1) := by
  have hij : i < j := by
    by_contra! he
    have hpow := Nat.pow_le_pow_left (Nat.mul_le_mul_right d
      (show j+1 ≤ i+1 by omega)) 2
    have hle := (seq_strictMono 4).monotone (Nat.sub_le_sub_right hpow 1)
    have := hne (((i+1)*d)^2-1)
    omega
  have hv : (i+1)*d+d ≤ (j+1)*d := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right d (by omega)
  have hu : 0 < (i+1)*d := Nat.mul_pos (by omega) (by omega)
  have hb := between hu hl (hr.trans hv) h
  have hk : B*k < d*k := Nat.mul_lt_mul_of_pos_right hd (hu.trans_le hl)
  have he := Nat.mul_le_mul_left d hr
  have hw := Nat.pow_le_pow_left hv 2
  have hx : ((i+1)*d)^2 + d*((i+1)*d+d) ≤ ((i+1)*d+d)^2 := by
    generalize (i+1)*d = u
    nlinarith [Nat.zero_le (d*u)]
  omega

private theorem slots {a b x y d : ℕ} (hx : x < d) (hy : y < d)
    (h : (a+1)*d+x = (b+1)*d+y) : a = b ∧ x = y := by
  have aux (p q : ℕ) (hpq : p < q) : (p+1)*d+d ≤ (q+1)*d := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right d (by omega)
  rcases lt_trichotomy a b with ha|ha|ha
  · have := aux a b ha
    omega
  · subst b
    exact ⟨rfl, by omega⟩
  · have := aux b a ha
    omega

/-- Quantitative inequality for arbitrary finite samples. The second
rank of a hit may even be outside the sampled prefix. -/
theorem count_hits {s B d N K : ℕ} (hd : B < d) (hK : (N+1)*d ≤ K)
    (hne : ∀ t, seq 4 t < seq s t)
    (I : Finset ℕ) (hits : ∀ i ∈ I, i < N ∧ ∃ j : ℕ,
      seq s (((i+1)*d)^2-1) = seq 4 (((j+1)*d)^2-1)) :
    I.card * d ≤ ((range K).filter fun i =>
      seq 4 ((i+1)^2-1) + B*(i+1) < seq s ((i+1)^2-1)).card := by
  let f : ℕ × ℕ → ℕ := fun p => (p.1+1)*d+p.2
  rw [← card_range d, ← card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨i,t⟩ hp
    obtain ⟨hi,ht⟩ := mem_product.mp hp
    obtain ⟨hiN,j,hj⟩ := hits i hi
    have ht' := mem_range.mp ht
    have hmax := Nat.mul_le_mul_right d (show i+1 ≤ N by omega)
    rw [Nat.succ_mul N] at hK
    change (i+1)*d+t ∈ _
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by omega),hit_block hd hne hj (by omega) (by omega)⟩
  · rintro ⟨a,x⟩ ha ⟨b,y⟩ hb he
    have hx := mem_range.mp (mem_product.mp ha).2
    have hy := mem_range.mp (mem_product.mp hb).2
    obtain ⟨rfl,rfl⟩ := slots (a := a) (b := b) hx hy he
    rfl

/-- Both observations follow from eventual agreement. -/
theorem necessary (h : type_of% @OMA.S_oeis_a159629.main) : H1 ∧ H2 := by
  constructor
  · intro m hm
    obtain ⟨T,hT⟩ := h m hm
    refine ⟨0,fun L => ⟨L+3*T,by omega,?_⟩⟩
    have sub : ((range (L+3*T)).filter fun i =>
        seq 4 ((i+1)^2-1) + 0*(i+1) < seq (m^2) ((i+1)^2-1)) ⊆ range T := by
      intro i hi
      have he := (mem_filter.mp hi).2
      apply mem_range.mpr
      by_contra! hiT
      have := Nat.le_self_pow (by decide : 2 ≠ 0) (i+1)
      rw [hT ((i+1)^2) (by omega)] at he
      omega
    have hh := card_le_card sub
    rw [card_range] at hh
    omega
  · intro M
    obtain ⟨T,hT⟩ := h (M+3) (by omega)
    refine ⟨M+3,by omega,?_⟩
    intro B
    let d := B+T+1
    refine ⟨d,by unfold d; omega,0,?_⟩
    intro N _
    refine ⟨range N,by rw [card_range]; omega,?_⟩
    intro i hi
    refine ⟨mem_range.mp hi,i,mem_range.mp hi,hT _ ?_⟩
    have hle : d ≤ (i+1)*d := Nat.le_mul_of_pos_left _ (by omega)
    exact lt_of_lt_of_le (show T < d by unfold d; omega)
      (hle.trans (Nat.le_self_pow (by decide) _))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159629.main := by
  intro gap overlap m hm
  obtain ⟨r,hr,ho⟩ := overlap m
  obtain ⟨B,hB⟩ := gap r (by omega)
  obtain ⟨d,hd,L,hL⟩ := ho B
  suffices hex : ∃ t, seq 4 t = seq (r^2) t by
    obtain ⟨t,ht⟩ := hex
    have eq := interval_merge (a := 2) (b := r) ht hm.le hr
    exact ⟨t,fun n hn => seq_eq_of_eq_later eq (by omega)⟩
  by_contra! hne
  have hlt (t : ℕ) : seq 4 t < seq (r^2) t := by
    have h4 : 4 ≤ r^2 := Nat.pow_le_pow_left (show 2 ≤ r by omega) 2
    exact lt_of_le_of_ne (seq_seed_mono t h4) (hne t)
  obtain ⟨K,hK,hfew⟩ := hB ((L+5)*d)
  let N := K/d-1
  have hd' : 0 < d := by omega
  have hq : L+5 ≤ K/d := (Nat.le_div_iff_mul_le hd').mpr hK
  have h1 : (N+1)*d ≤ K := by
    rw [show N+1 = K/d by unfold N; omega]
    exact Nat.div_mul_le_self K d
  have h2 : K < (N+2)*d := by
    rw [show N+2 = K/d+1 by unfold N; omega, Nat.succ_mul]
    have := Nat.mod_add_div K d
    have := Nat.mod_lt K hd'
    rw [Nat.mul_comm (K/d) d]
    omega
  obtain ⟨I,hI,hits⟩ := hL N (by unfold N; omega)
  have hcount := count_hits hd h1 hlt I (by
    intro i hi
    obtain ⟨hiN,j,_,hj⟩ := hits i hi
    exact ⟨hiN,j,hj⟩)
  have hb : N ≤ 2*I.card := hI
  have hlarge : N+2 ≤ 3*I.card := by unfold N at *; omega
  have hmul := Nat.mul_le_mul_right d hlarge
  rw [Nat.mul_assoc] at hmul
  omega

end OMA.R_oeis_a159629_R3
