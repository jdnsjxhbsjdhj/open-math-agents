import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R3 of step CollatzConjecture.collatz_conjecture.R2.H2.R2.H2
-- Credit: @winsid96

/-!
Pair an odd Collatz step with its compulsory halving. A window of l shortcut
steps contains exactly l ordinary halvings. Write O for its odd input count.
The desired ordinary ratio holds when 27 O ≤ 17 l.

The total weight 2^O over the 2^l residues is 3^l. A bound on visits to
each residue therefore bounds the average of 2^O over a sample of windows.
The inequality (d + 1) 2^t ≤ 2^d + t 2^t turns this into a bound on
the average odd count. For an injective orbit sample disjoint blocks.
For a cycle, average over all phases and repeat the period enough times
to absorb the transient segment. Both dispersion estimates remain open.

The independent exceptional_count and exceptional_rate bounds hold on
every arithmetic progression of odd stride without either hypothesis.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R3

open Finset Function CollatzConjecture

/-- One sample of disjoint windows on a trajectory without a repeated value. -/
def H1 : Prop :=
  let F := (fun n : ℕ => if n % 2 = 0 then n / 2 else (3*n+1) / 2)
  ∀ n : ℕ, 1000 ≤ n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    n % 3 ≠ 2 →
    Function.Injective (fun i : ℕ => F^[i] n) →
    ∃ k m B : ℕ, 0 < k ∧ 0 < m ∧ B * 3^(27*k) < m * 2^(17*k) ∧
      ∀ r < 2^(27*k), ((Finset.range m).filter
        (fun i => F^[27*k*i] n % 2^(27*k) = r)).card ≤ B

/-- On a cycle above the trivial one, count all phases in a full period. -/
def H2 : Prop :=
  let F := (fun n : ℕ => if n % 2 = 0 then n / 2 else (3*n+1) / 2)
  ∀ n p : ℕ, 2 < n → 0 < p → F^[p] n = n →
    ∃ k B : ℕ, 0 < k ∧ B * 3^(27*k) < p * 2^(17*k) ∧
      ∀ r < 2^(27*k), ((Finset.range p).filter (fun i => F^[i] n % 2^(27*k) = r)).card ≤ B

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca5525092227ae53e234d4b5bfbae2698ce0cab7/proofs/CollatzConjecture.collatz_conjecture.R3.H1.R2.H1.lean (via LTS Wiki)
-- Credit: @ilpoli (TerrasDensity, adapted below)
theorem pair_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; omega

theorem lift_step (F : ℕ → ℕ)
    (hf : ∀ n, F n = if n % 2 = 0 then n / 2 else (3*n+1) / 2) (a x : ℕ) : F (a + 2 * x) =
    F a + (if a % 2 = 0 then 1 else 3) * x := by
  rw [hf,hf]
  by_cases h : a % 2 = 0 <;> simp [Nat.add_mod, h] <;> omega

theorem child_sum (F : ℕ → ℕ)
    (hf : ∀ n, F n = if n % 2 = 0 then n / 2 else (3*n+1) / 2)
    (O : ℕ → ℕ → ℕ)
    (hs : ∀ k n, O (k+1) n = n%2 + O k (F n)) (k a d : ℕ) (hd : Odd d)
    (ih : ∀ b e : ℕ, Odd e → ∑ i ∈ range (2 ^ k), 2 ^ O k (b + e * i) = 3 ^ k) :
    ∑ i ∈ range (2 ^ k), 2 ^ O (k + 1) (a + 2 * (d * i)) = 2 ^ (a % 2) * 3 ^ k := by
  let e := if a % 2 = 0 then d else 3 * d
  have he : Odd e := by
    unfold e
    split
    · exact hd
    · exact (by decide : Odd 3).mul hd
  have eqn (i : ℕ) : 2 ^ O (k + 1) (a + 2 * (d * i)) = 2 ^ (a % 2) * 2 ^ O k (F a + e * i) := by
    simp only [hs, lift_step F hf, Nat.add_mul_mod_self_left, pow_add]
    by_cases h : a % 2 = 0 <;> simp [e, h, Nat.mul_assoc]
  simp_rw [eqn]
  rw [← mul_sum, ih _ _ he]

/-- Splitting the progression into its even and odd positions gives two odd-step
progressions. Their weights acquire factors 1 and 2, respectively, in some order. -/
theorem parity_weight_sum (F : ℕ → ℕ)
    (hf : ∀ n, F n = if n % 2 = 0 then n / 2 else (3*n+1) / 2)
    (O : ℕ → ℕ → ℕ) (hz : ∀ n, O 0 n = 0)
    (hs : ∀ k n, O (k+1) n = n%2 + O k (F n)) (k b d : ℕ) (hd : Odd d) :
    ∑ i ∈ range (2 ^ k), 2 ^ O k (b + d * i) = 3 ^ k := by
  induction k generalizing b d with
  | zero => simp [hz]
  | succ k ih =>
    rw [pow_succ', pair_sum, sum_add_distrib]
    have even_seed (i : ℕ) : b + d * (2 * i) = b + 2 * (d * i) := by ring
    have odd_seed (i : ℕ) : b + d * (2 * i + 1) = (b + d) + 2 * (d * i) := by ring
    simp_rw [even_seed, odd_seed]
    rw [child_sum F hf O hs k b d hd ih, child_sum F hf O hs k (b + d) d hd ih, pow_succ]
    obtain ⟨t, ht⟩ := hd
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · rw [h, show (b + d) % 2 = 1 by omega]; ring
    · rw [h, show (b + d) % 2 = 0 by omega]; ring

theorem odd_period (F : ℕ → ℕ)
    (hf : ∀ n, F n = if n % 2 = 0 then n / 2 else (3*n+1) / 2)
    (O : ℕ → ℕ → ℕ) (hz : ∀ n, O 0 n = 0)
    (hs : ∀ k n, O (k+1) n = n%2 + O k (F n))
    (k n q : ℕ) : O k (n + 2^k*q) = O k n := by
  induction k generalizing n q with
  | zero => rw [hz,hz]
  | succ k ih =>
    rw [hs,hs,pow_succ',mul_assoc,lift_step F hf,Nat.add_mul_mod_self_left]
    rw [mul_left_comm _ (2^k) q,ih]

theorem odd_residue (F : ℕ → ℕ)
    (hf : ∀ n, F n = if n % 2 = 0 then n / 2 else (3*n+1) / 2)
    (O : ℕ → ℕ → ℕ) (hz : ∀ n, O 0 n = 0)
    (hs : ∀ k n, O (k+1) n = n%2 + O k (F n))
    (k n : ℕ) : O k (n % 2^k) = O k n := by
  have h := odd_period F hf O hz hs k (n%2^k) (n/2^k)
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem tangent (t d : ℕ) : (d+1)*2^t ≤ 2^d + t*2^t := by
  by_cases h : t ≤ d
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    have hh : j+1 ≤ 2^j := Nat.lt_two_pow_self
    rw [pow_add]
    nlinarith only [Nat.mul_le_mul_right (2^t) hh]
  · exact le_trans (Nat.mul_le_mul_right _ (show d+1 ≤ t by omega)) (Nat.le_add_left _ _)

theorem below_average (f : ℕ → ℕ) (m t : ℕ)
    (h : ∑ i ∈ range m, 2^(f i) < m*2^t) : ∑ i ∈ range m, f i < m*t := by
  have a := sum_le_sum (s := range m) (fun i _ => tangent t (f i))
  rw [← sum_mul,sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_range,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at a
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^t))
  nlinarith only [a,h]

theorem collect (f w : ℕ → ℕ) (m q : ℕ) (hq : 0 < q) :
    ∑ i ∈ range m, w (f i % q) =
    ∑ r ∈ range q, ((range m).filter (fun i => f i % q = r)).card * w r := by
  simp_rw [← Nat.nsmul_eq_mul,← sum_const, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [Nat.mod_lt (f i) hq]

theorem visits (F : ℕ → ℕ)
    (hf : ∀ n, F n = if n % 2 = 0 then n / 2 else (3*n+1) / 2)
    (O : ℕ → ℕ → ℕ) (hz : ∀ n, O 0 n = 0)
    (hs : ∀ k n, O (k+1) n = n%2 + O k (F n))
    (a : ℕ → ℕ) (l t m B : ℕ) (h : B * 3^l < m * 2^t)
    (cap : ∀ r < 2^l, ((range m).filter (fun i => a i % 2^l = r)).card ≤ B) :
    ∑ i ∈ range m, O l (a i) < m*t := by
  apply below_average (fun i => O l (a i)) m t
  have mass : ∑ r ∈ range (2^l), 2^O l r = 3^l := by
    simpa using parity_weight_sum F hf O hz hs l 0 1 (by decide)
  apply lt_of_le_of_lt _ h
  calc
    _ = ∑ i ∈ range m, 2^O l (a i % 2^l) := by
      apply sum_congr rfl
      intro i _
      rw [odd_residue F hf O hz hs]
    _ = _ := collect a (fun r => 2^O l r) m (2^l) (by positivity)
    _ ≤ ∑ r ∈ range (2^l), B*2^O l r := by
      apply sum_le_sum
      intro r hr
      exact Nat.mul_le_mul_right _ (cap r (mem_range.mp hr))
    _ = _ := by rw [← mul_sum,mass]

theorem odd_join (F : ℕ → ℕ) (O : ℕ → ℕ → ℕ) (hz : ∀ n, O 0 n = 0)
    (hs : ∀ k n, O (k+1) n = n%2 + O k (F n)) (l k n : ℕ) :
    O (l+k) n = O l n + O k (F^[l] n) := by
  induction l generalizing n with
  | zero => simp [hz]
  | succ l ih =>
    rw [Nat.succ_add,hs,hs,ih,iterate_succ_apply,add_assoc]

theorem split_blocks (F : ℕ → ℕ) (O : ℕ → ℕ → ℕ) (hz : ∀ n, O 0 n = 0)
    (hs : ∀ k n, O (k+1) n = n%2 + O k (F n)) (l m n : ℕ) :
    O (l*m) n = ∑ i ∈ range m, O l (F^[l*i] n) := by
  induction m with
  | zero => simp [hz]
  | succ m ih => rw [Nat.mul_succ,odd_join F O hz hs,ih,sum_range_succ]

theorem even_head (n m : ℕ) :
    ((range (m+1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card =
    ((range m).filter (fun i => collatzStep^[i] (collatzStep n) % 2 = 0)).card +
      (if n%2 = 0 then 1 else 0) := by
  simp only [card_filter,sum_range_succ',iterate_succ_apply,iterate_zero_apply]
  rfl

theorem clock (F : ℕ → ℕ)
    (hf : ∀ n, F n = if n % 2 = 0 then n / 2 else (3*n+1) / 2)
    (O : ℕ → ℕ → ℕ) (hz : ∀ n, O 0 n = 0)
    (hs : ∀ k n, O (k+1) n = n%2 + O k (F n)) (k n : ℕ) :
    ((range (k+O k n)).filter (fun i => collatzStep^[i] n % 2 = 0)).card = k := by
  induction k generalizing n with
  | zero => simp [hz]
  | succ k ih =>
    rw [hs]
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · have g : collatzStep n = F n := by simp [hf,collatzStep,Nat.even_iff,h]
      rw [h, show k+1+(0+O k (F n)) = k+O k (F n)+1 by omega,even_head,g,ih,if_pos h]
    · have g : collatzStep n = 3*n+1 := by simp [collatzStep,Nat.even_iff,h]
      have g' : collatzStep (3*n+1) = F n := by
        simp [hf,collatzStep,Nat.even_iff,h,show (3*n+1)%2 = 0 by omega]
      rw [h,show k+1+(1+O k (F n)) = k+O k (F n)+1+1 by omega,even_head,g,
        even_head,g',ih,if_pos (show (3*n+1)%2 = 0 by omega),if_neg (by omega : n%2 ≠ 0)]

theorem witness (F : ℕ → ℕ)
    (hf : ∀ n, F n = if n % 2 = 0 then n / 2 else (3*n+1) / 2)
    (O : ℕ → ℕ → ℕ) (hz : ∀ n, O 0 n = 0)
    (hs : ∀ k n, O (k+1) n = n%2 + O k (F n)) (k n : ℕ) (hk : 0 < k) (h : 27*O k n ≤ 17*k) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2*k ∧
      27 * m ≤ 44 * ((range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by
  exact ⟨k + O k n, by omega, by omega, by rw [clock F hf O hz hs]; omega⟩

theorem orbit_count (F : ℕ → ℕ) (k n : ℕ) :
    (∑ i ∈ range (k+1), F^[i] n % 2) = n%2 + ∑ i ∈ range k, F^[i] (F n) % 2 := by
  rw [sum_range_succ',add_comm]
  simp only [iterate_succ_apply,iterate_zero_apply]

theorem phase_total (F : ℕ → ℕ) (O : ℕ → ℕ → ℕ)
    (hO : ∀ k n, O k n = ∑ i ∈ range k, F^[i] n % 2)
    (n p : ℕ) (e : F^[p] n = n) (l : ℕ) :
    ∑ i ∈ range p, O l (F^[i] n) = l * O p n := by
  induction l with
  | zero => simp [hO]
  | succ l ih =>
    have shift : ∑ i ∈ range p, O l (F^[i+1] n) = ∑ i ∈ range p, O l (F^[i] n) := by
      have a := sum_range_succ' (fun i => O l (F^[i] n)) p
      rw [sum_range_succ] at a
      simp only [iterate_zero_apply,e] at a
      exact Nat.add_right_cancel a.symm
    have h (i : ℕ) : O (l+1) (F^[i] n) = F^[i] n % 2 + O l (F^[i+1] n) := by
      rw [hO,orbit_count,hO,iterate_succ_apply']
    simp_rw [h]
    rw [sum_add_distrib,shift,ih,← hO,Nat.succ_mul,add_comm]

theorem repeat_count (F : ℕ → ℕ) (O : ℕ → ℕ → ℕ) (hz : ∀ n, O 0 n = 0)
    (hs : ∀ k n, O (k+1) n = n%2 + O k (F n))
    (n p : ℕ) (e : F^[p] n = n) (m : ℕ) : O (p*m) n = m * O p n := by
  induction m with
  | zero => simp [hz]
  | succ m ih => rw [Nat.mul_succ,add_comm,odd_join F O hz hs,e,ih,Nat.succ_mul,add_comm]

theorem periodic_gain (F : ℕ → ℕ)
    (hf : ∀ n, F n = if n % 2 = 0 then n / 2 else (3*n+1) / 2)
    (O : ℕ → ℕ → ℕ) (hz : ∀ n, O 0 n = 0)
    (hs : ∀ k n, O (k+1) n = n%2 + O k (F n))
    (n j p : ℕ) (hp : 0 < p) (e : F^[p] (F^[j] n) = F^[j] n)
    (g : 27 * O p (F^[j] n) < 17*p) :
    ∃ m : ℕ, 1 ≤ m ∧ 27*m ≤ 44*((range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by
  let r := 27 * O j n + 1
  have pr : 0 < r := Nat.succ_pos _
  have w := Nat.mul_le_mul_left r (show 27 * O p (F^[j] n) + 1 ≤ 17*p from g)
  have bd : 27*O (j+p*r) n ≤ 17*(j+p*r) := by
    rw [odd_join F O hz hs,repeat_count F O hz hs _ _ e]
    have t : r = 27 * O j n + 1 := rfl
    nlinarith only [w,t,Nat.zero_le j]
  obtain ⟨m,hm,_,he⟩ := witness F hf O hz hs _ _ (show 0 < j+p*r by positivity) bd
  exact ⟨m,hm,he⟩

/-- A uniform bound for any progression of odd stride. Among 2^(27*k)
terms, count the ones with no witness through 44*k ordinary steps. -/
theorem exceptional_count (b d k : ℕ) (hd : Odd d) (hk : 0 < k)
    (s : Finset ℕ) (sub : s ⊆ range (2^(27*k)))
    (bad : ∀ i ∈ s, ∀ m : ℕ, 1 ≤ m → m ≤ 44*k →
      44 * ((range m).filter (fun j => collatzStep^[j] (b+d*i) % 2 = 0)).card < 27*m) :
    s.card * 2^(17*k+1) ≤ 3^(27*k) := by
  let F := (fun n : ℕ => if n % 2 = 0 then n / 2 else (3*n+1) / 2)
  have hf : ∀ n, F n = if n % 2 = 0 then n / 2 else (3*n+1) / 2 := fun _ => rfl
  let O (k n : ℕ) := ∑ i ∈ range k, F^[i] n % 2
  have hz : ∀ n, O 0 n = 0 := by simp [O]
  have hs : ∀ k n, O (k+1) n = n%2 + O k (F n) := orbit_count F
  have high (i : ℕ) (hi : i ∈ s) : 17*k+1 ≤ O (27*k) (b+d*i) := by
    by_contra! e
    have t := clock F hf O hz hs (27*k) (b+d*i)
    have h := bad i hi (27*k + O (27*k) (b+d*i)) (by omega) (by omega)
    rw [t] at h
    omega
  calc
    _ = ∑ _i ∈ s, 2^(17*k+1) := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, 2^O (27*k) (b+d*i) :=
      sum_le_sum fun i hi => Nat.pow_le_pow_right (by decide) (high i hi)
    _ ≤ ∑ i ∈ range (2^(27*k)), 2^O (27*k) (b+d*i) := sum_le_sum_of_subset sub
    _ = _ := parity_weight_sum F hf O hz hs _ _ _ hd

/-- The exceptional proportion is at most (10/23)^k / 2. -/
theorem exceptional_rate {k a : ℕ} (h : a * 2^(17*k+1) ≤ 3^(27*k)) :
    2 * a * 23^k ≤ 2^(27*k) * 10^k := by
  have base : (3^27 * 23 : ℕ) ≤ 2^27 * 10 * 2^17 := by decide
  apply le_of_mul_le_mul_right _ (show 0 < 2^(17*k) by positivity)
  calc
    _ = a * 2^(17*k+1) * 23^k := by rw [pow_succ]; ring
    _ ≤ 3^(27*k)*23^k := Nat.mul_le_mul_right _ h
    _ = (3^27*23)^k := by rw [mul_pow,pow_mul]
    _ ≤ (2^27*10*2^17)^k := Nat.pow_le_pow_left base k
    _ = _ := by rw [mul_pow,mul_pow,pow_mul,pow_mul]

theorem collision (a : ℕ → ℕ) (h : ¬ Injective a) :
    ∃ j p : ℕ, 0 < p ∧ a (p+j) = a j := by
  unfold Injective at h
  push Not at h
  obtain ⟨u,v,e,ne⟩ := h
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨u,v-u,by omega,by rw [Nat.sub_add_cancel l.le,e]⟩
  · exact ⟨v,u-v,by omega,by rw [Nat.sub_add_cancel l.le,e]⟩

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2.H2 := by
  intro h1 h2 n hn hr h3
  let F := (fun n : ℕ => if n % 2 = 0 then n / 2 else (3*n+1) / 2)
  have hf : ∀ n, F n = if n % 2 = 0 then n / 2 else (3*n+1) / 2 := fun _ => rfl
  let O (k n : ℕ) := ∑ i ∈ range k, F^[i] n % 2
  have hz : ∀ n, O 0 n = 0 := by simp [O]
  have hs : ∀ k n, O (k+1) n = n%2 + O k (F n) := orbit_count F
  by_cases hin : Injective (fun i : ℕ => F^[i] n)
  · obtain ⟨k,m,B,hk,hm,h,hc⟩ := h1 n hn hr h3 hin
    have v := visits F hf O hz hs (fun i => F^[27*k*i] n) _ _ _ _ h hc
    change ∑ i ∈ range m, O (27*k) (F^[27*k*i] n) < m*(17*k) at v
    rw [← split_blocks F O hz hs] at v
    have u : 27 * O (27*k*m) n ≤ 17*(27*k*m) := by nlinarith only [v]
    obtain ⟨l,hl,_,he⟩ := witness F hf O hz hs _ _ (by positivity) u
    exact ⟨l,hl,he⟩
  obtain ⟨j,p,hp,e⟩ := collision _ hin
  change F^[p+j] n = F^[j] n at e
  rw [iterate_add_apply] at e
  by_cases big : 2 < F^[j] n
  · obtain ⟨k,B,hk,h,hc⟩ := h2 _ _ big hp e
    have v := visits F hf O hz hs (fun i => F^[i] (F^[j] n)) _ _ _ _ h hc
    change ∑ i ∈ range p, O (27*k) (F^[i] (F^[j] n)) < p*(17*k) at v
    rw [phase_total F O (fun _ _ => rfl) _ _ e] at v
    apply periodic_gain F hf O hz hs _ _ _ hp e
    apply lt_of_mul_lt_mul_left _ hk.le
    nlinarith only [v]
  have small : ∀ u ≤ 2, F^[2] u = u ∧ 27*O 2 u < 17*2 := by
    intro u hu
    have eu : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases eu with rfl|rfl|rfl <;> rw [hs,hs,hz] <;> decide
  obtain ⟨e',g⟩ := small _ (by omega : F^[j] n ≤ 2)
  exact periodic_gain F hf O hz hs n j 2 (by decide) e' g

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R3
