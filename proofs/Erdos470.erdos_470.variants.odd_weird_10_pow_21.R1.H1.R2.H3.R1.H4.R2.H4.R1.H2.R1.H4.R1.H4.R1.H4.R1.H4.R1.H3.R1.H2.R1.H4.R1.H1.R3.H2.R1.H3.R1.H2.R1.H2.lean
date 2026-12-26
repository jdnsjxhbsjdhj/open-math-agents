import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1
-- Credit: @huurou
-- Wenjie Fang, Searching on the boundary of abundance for odd weird numbers: https://arxiv.org/abs/2207.12906
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,6,true),(7,1,true),(11,1,true),(19,1,true),(73,1,true)] 663 4 (10^21)

-- 差し替え前の証明の著者と出典
-- Credit: @seionwon
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)

/-
前回の証明 https://github.com/lefttosolve2/open-math-agents/pull/319060 を基に、
今回の分割の固定素因数冪・下限・積の上限・約数和を反映した。
前回の証明は上流コミット6a05a3a299bf8292a7f12b46d0f9d7664c216d55の証明も参照した。
-/

namespace E470_663

def locked (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a05a3a299bf8292a7f12b46d0f9d7664c216d55/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.lean
lemma fixed_prefix {slots : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (data : List.Forall₂ locked slots xs) (fixed : ∀ s ∈ slots, s.2.2 = true) :
    xs = slots.map (fun s => (s.1, s.2.1)) := by
  induction data with
  | nil => rfl
  | @cons s x slots xs h _ ih =>
    rw [List.map_cons, ih (fun t ht => fixed t (by simp [ht]))]
    exact congrArg (fun z => z :: slots.map (fun t => (t.1, t.2.1)))
      (show x = (s.1, s.2.1) from Prod.ext h.2.1.symm (h.2.2.2 (fixed s (by simp))).symm)

lemma four_pairs {ys : List (ℕ × ℕ)} (len : ys.length = 4) :
    ∃ a b c d, ys = [a, b, c, d] := by
  rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp at len
  · simp at len
  · simp at len
  · simp at len
  · simp only [List.length_cons] at len
    have hl : l.length = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨a, b, c, d, rfl⟩

lemma lowerPow {p e : ℕ} (hlo : 663 ≤ p) (he : 0 < e) : 663 ≤ p ^ e := by
  exact hlo.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right (by omega) he))

lemma lowerSquared {p e : ℕ} (hlo : 663 ≤ p) (he : 2 ≤ e) : 663 ^ 2 ≤ p ^ e := by
  exact (Nat.pow_le_pow_left hlo 2).trans (Nat.pow_le_pow_right (by omega) he)

lemma exponents_one (a b c d : ℕ × ℕ)
    (ha : 663 ≤ a.1) (hb : 663 ≤ b.1) (hc : 663 ≤ c.1) (hd : 663 ≤ d.1)
    (ea : 0 < a.2) (eb : 0 < b.2) (ec : 0 < c.2) (ed : 0 < d.2)
    (hbound : 77856471 * a.1 ^ a.2 * b.1 ^ b.2 * c.1 ^ c.2 * d.1 ^ d.2 < 10 ^ 21) :
    a.2 = 1 ∧ b.2 = 1 ∧ c.2 = 1 ∧ d.2 = 1 := by
  have la := lowerPow ha ea
  have lb := lowerPow hb eb
  have lc := lowerPow hc ec
  have ld := lowerPow hd ed
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    have la2 := lowerSquared ha (by omega : 2 ≤ a.2)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 77856471 la2) lb) lc) ld
    norm_num at hmul
    omega
  · by_contra h
    have lb2 := lowerSquared hb (by omega : 2 ≤ b.2)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 77856471 la) lb2) lc) ld
    norm_num at hmul
    omega
  · by_contra h
    have lc2 := lowerSquared hc (by omega : 2 ≤ c.2)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 77856471 la) lb) lc2) ld
    norm_num at hmul
    omega
  · by_contra h
    have ld2 := lowerSquared hd (by omega : 2 ≤ d.2)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 77856471 la) lb) lc) ld2
    norm_num at hmul
    omega

theorem extract (xs ys : List (ℕ × ℕ))
    (hx : List.Forall₂ locked [(3,6,true),(7,1,true),(11,1,true),(19,1,true),(73,1,true)] xs)
    (hy : (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 663))
    (len : ys.length = 4)
    (hbound : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) (xs ++ ys)).prod < 10 ^ 21) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      663 ≤ a ∧ a + 2 ≤ b ∧ b + 2 ≤ c ∧ c + 2 ≤ d ∧
      (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) (xs ++ ys)).prod =
        77856471 * a * b * c * d := by
  obtain ⟨a, b, c, d, rfl⟩ := four_pairs len
  dsimp only [List.foldr] at hy
  rcases hy with ⟨ha, _, pa, _, ea, hab, _, pb, _, eb,
    hbc, _, pc, _, ec, hcd, _, pd, _, ed, _⟩
  have hxs : xs = [(3,6),(7,1),(11,1),(19,1),(73,1)] :=
    fixed_prefix hx (by simp)
  subst xs
  have hn_eq : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
      ([(3,6),(7,1),(11,1),(19,1),(73,1)] ++ [a,b,c,d])).prod =
      77856471 * a.1 ^ a.2 * b.1 ^ b.2 * c.1 ^ c.2 * d.1 ^ d.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  rw [hn_eq] at hbound
  obtain ⟨ea1, eb1, ec1, ed1⟩ := exponents_one a b c d ha (by omega) (by omega) (by omega)
    ea eb ec ed hbound
  refine ⟨a.1,b.1,c.1,d.1,pa,pb,pc,pd,ha,hab,hbc,hcd,?_⟩
  rw [hn_eq, ea1, eb1, ec1, ed1, pow_one, pow_one, pow_one, pow_one]

end E470_663

/-
前回の証明 https://github.com/lefttosolve2/open-math-agents/pull/319060 を基に、
今回の分割の固定素因数冪・下限・積の上限・約数和を反映した。
前回の証明は上流コミット6a05a3a299bf8292a7f12b46d0f9d7664c216d55の証明も参照した。
-/

namespace E470_663
open ArithmeticFunction

lemma last_upper {a b c d : ℕ}
    (ha : 663 ≤ a) (hb : 663 ≤ b) (hc : 663 ≤ c)
    (hbound : 77856471 * a * b * c * d < 10 ^ 21) :
    d ≤ 45000 := by
  have hmul := Nat.mul_le_mul_right d (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left 77856471 ha) hb) hc)
  norm_num at hmul
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a05a3a299bf8292a7f12b46d0f9d7664c216d55/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.lean
lemma coprime_fixed {p : ℕ} (hp : p.Prime) (hlo : 663 ≤ p) :
    p.Coprime 77856471 := by
  have part (k : ℕ) (hk : 0 < k) (hle : k ≤ 73) : p.Coprime k := by
    apply hp.coprime_iff_not_dvd.mpr
    intro dv
    have := Nat.le_of_dvd hk dv
    omega
  rw [show (77856471 : ℕ) = 3 * (3 * (3 * (3 * (3 * (3 * (7 * (11 * (19 * 73)))))))) by norm_num]
  repeat' first | apply Nat.Coprime.mul_right | exact part _ (by decide) (by decide)

theorem coprime_chain {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ha0 : 663 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    a.Coprime 77856471 ∧ b.Coprime (77856471 * a) ∧
      c.Coprime (77856471 * a * b) ∧ d.Coprime (77856471 * a * b * c) := by
  have ca := coprime_fixed ha ha0
  have cb := coprime_fixed hb (by omega)
  have cc := coprime_fixed hc (by omega)
  have cd := coprime_fixed hd (by omega)
  have hba := (Nat.coprime_primes hb ha).mpr (by omega)
  have hca := (Nat.coprime_primes hc ha).mpr (by omega)
  have hcb := (Nat.coprime_primes hc hb).mpr (by omega)
  have hda := (Nat.coprime_primes hd ha).mpr (by omega)
  have hdb := (Nat.coprime_primes hd hb).mpr (by omega)
  have hdc := (Nat.coprime_primes hd hc).mpr (by omega)
  exact ⟨ca, cb.mul_right hba, (cc.mul_right hca).mul_right hcb,
    ((cd.mul_right hda).mul_right hdb).mul_right hdc⟩

lemma sigma_fixed : sigma 1 77856471 = 155293440 := by
  have hm : (77856471 : ℕ) = 3 ^ 6 * 7 * 11 * 19 * 73 := by norm_num
  rw [hm]
  have h1 : (3 ^ 6 : ℕ).Coprime 7 := by decide
  have h2 : (3 ^ 6 * 7 : ℕ).Coprime 11 := by decide
  have h3 : (3 ^ 6 * 7 * 11 : ℕ).Coprime 19 := by decide
  have h4 : (3 ^ 6 * 7 * 11 * 19 : ℕ).Coprime 73 := by decide
  rw [isMultiplicative_sigma.map_mul_of_coprime h4,
      isMultiplicative_sigma.map_mul_of_coprime h3,
      isMultiplicative_sigma.map_mul_of_coprime h2,
      isMultiplicative_sigma.map_mul_of_coprime h1]
  have s3 : sigma 1 (3 ^ 6) = 1093 := by
    have := sigma_one_apply_prime_pow (i := 6) (by decide : Nat.Prime 3)
    norm_num [Finset.sum_range_succ] at this
    exact this
  have s7 : sigma 1 7 = 8 := by
    have := sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 7)
    norm_num [Finset.sum_range_succ] at this
    simpa using this
  have s11 : sigma 1 11 = 12 := by
    have := sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 11)
    norm_num [Finset.sum_range_succ] at this
    simpa using this
  have s19 : sigma 1 19 = 20 := by
    have := sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 19)
    norm_num [Finset.sum_range_succ] at this
    simpa using this
  have s73 : sigma 1 73 = 74 := by
    have := sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 73)
    norm_num [Finset.sum_range_succ] at this
    simpa using this
  rw [s3, s7, s11, s19, s73]
  norm_num

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have := sigma_one_apply_prime_pow (i := 1) hp
  norm_num [Finset.sum_range_succ] at this
  simpa [add_comm] using this

theorem sigma_chain {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ca : a.Coprime 77856471) (cb : b.Coprime (77856471 * a))
    (cc : c.Coprime (77856471 * a * b)) (cd : d.Coprime (77856471 * a * b * c)) :
    sigma 1 (77856471 * a * b * c * d) =
      155293440 * (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime cd.symm,
      isMultiplicative_sigma.map_mul_of_coprime cc.symm,
      isMultiplicative_sigma.map_mul_of_coprime cb.symm,
      isMultiplicative_sigma.map_mul_of_coprime ca.symm, sigma_fixed,
      sigma_prime ha, sigma_prime hb, sigma_prime hc, sigma_prime hd]

lemma abundant_sigma {n : ℕ} (weird : n.Weird) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp weird.1

theorem weird_excess_not_sum {n : ℕ} (weird : n.Weird)
    (T : Finset ℕ) (hT : T ⊆ n.properDivisors)
    (hTe : ∑ i ∈ T, i = sigma 1 n - 2 * n) : False := by
  have hab := abundant_sigma weird
  have hsum_prop := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [← sigma_one_apply] at hsum_prop
  apply weird.2
  refine ⟨weird.1.pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun i : ℕ => i) hT
  omega

end E470_663

/-
区間被覆の補題は前回の提出 https://github.com/lefttosolve2/open-math-agents/pull/319060
およびそこで参照した次の証明を利用した。
proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.lean
(upstream commit 6a05a3a299bf8292a7f12b46d0f9d7664c216d55)
m = 77856471に合わせて約数の列と被覆区間を変更した。
-/

namespace E470_663

open Finset ArithmeticFunction

def SpanCovers (m L U : ℕ) : Prop :=
  ∀ x : ℕ, L ≤ x → x ≤ U → ∃ s ⊆ m.properDivisors, ∑ i ∈ s, i = x

private def first : List ℕ := [1, 3, 7, 9, 11, 19, 21, 27]

private def rest : List ℕ :=
  [25952157, 11122353, 8650719, 7077861, 4097709, 3707451, 2883573, 2359287,
   1365903, 1235817, 1066527, 1011123, 961191, 786429, 585387, 455301,
   411939, 372519, 355509, 337041, 320397, 262143, 195129, 152361,
   151767, 137313, 124173, 118503, 112347, 106799, 96957, 87381,
   65043, 56133, 53217, 50787, 50589, 45771, 41391, 39501,
   37449, 32319, 29127, 21681, 18711, 17739, 16929, 16863,
   15257, 13851, 13797, 13167, 12483, 10773, 9709, 8019,
   7227, 6237, 5913, 5643, 5621, 5103, 4617, 4599,
   4389, 4161, 3591, 2673, 2409, 2079, 1971, 1881,
   1701, 1539, 1533, 1463, 1387, 1197, 891, 803,
   729, 693, 657, 627, 567, 513, 511, 399,
   297, 243, 231, 219, 209, 189, 171, 133,
   99, 81, 77, 73, 63, 57, 33]

private def subsetSums : List ℕ → List ℕ
  | [] => [0]
  | d :: ds => subsetSums ds ++ (subsetSums ds).map (d + ·)

private lemma realize_subset (ds : List ℕ) (nd : ds.Nodup) (x : ℕ)
    (hx : x ∈ subsetSums ds) : ∃ s ⊆ ds.toFinset, ∑ i ∈ s, i = x := by
  induction ds generalizing x with
  | nil =>
    have h : x = 0 := by simpa [subsetSums] using hx
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨fresh, hn⟩ := List.nodup_cons.mp nd
    rw [subsetSums, List.mem_append] at hx
    rw [List.toFinset_cons]
    rcases hx with h | h
    · obtain ⟨s, hs, eq⟩ := ih hn x h
      exact ⟨s, hs.trans (subset_insert _ _), eq⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      obtain ⟨s, hs, eq⟩ := ih hn y hy
      have ns : d ∉ s := fun hmem => fresh (List.mem_toFinset.mp (hs hmem))
      exact ⟨insert d s, insert_subset_insert d hs, by rw [sum_insert ns, eq]⟩

set_option maxRecDepth 2048 in
private lemma seed : ∀ x ∈ Icc 7 91, x ∈ subsetSums first := by
  decide +kernel

-- 約数dの追加による二つの区間が連続することを確認する。
private def fits : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ 85 + ds.sum) && fits ds

private lemma extend_interval (ds : List ℕ) (nd : (ds ++ first).Nodup) (ok : fits ds = true)
    (x : ℕ) (lo : 7 ≤ x) (hi : x ≤ 91 + ds.sum) :
    ∃ s ⊆ (ds ++ first).toFinset, ∑ i ∈ s, i = x := by
  induction ds generalizing x with
  | nil =>
    exact realize_subset first nd x (seed x (mem_Icc.mpr ⟨lo, by simpa using hi⟩))
  | cons d ds ih =>
    rw [List.cons_append, List.nodup_cons] at nd
    rw [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [List.cons_append, List.toFinset_cons]
    by_cases bound : x ≤ 91 + ds.sum
    · obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 x lo bound
      exact ⟨s, hs.trans (subset_insert _ _), eq⟩
    · rw [List.sum_cons] at hi
      obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 (x - d) (by omega) (by omega)
      have ns : d ∉ s := fun hmem => nd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, insert_subset_insert d hs, ?_⟩
      rw [sum_insert ns, eq]
      omega

set_option maxRecDepth 4096 in
private lemma base_span : SpanCovers 77856471 7 77436962 := by
  have valid : ∀ d ∈ rest ++ first, d ∣ 77856471 ∧ d < 77856471 := by decide +kernel
  have nodup : (rest ++ first).Nodup := by decide +kernel
  have ok : fits rest = true := by decide +kernel
  have total : 91 + rest.sum = 77436962 := by decide +kernel
  intro x lo hi
  obtain ⟨s, hs, eq⟩ := extend_interval rest nodup ok x lo (by omega)
  exact ⟨s, fun d hd => Nat.mem_properDivisors.mpr (valid d (List.mem_toFinset.mp (hs hd))), eq⟩

private lemma extend_span {m L U p : ℕ} (h : SpanCovers m L U) (_hm : 0 < m)
    (cp : p.Coprime m) (hp : p.Prime) (hpU : L + p ≤ U) :
    SpanCovers (m * p) ((p + 1) * L) ((p + 1) * U) := by
  intro x hx hx'
  have hLU : L ≤ U := by omega
  -- x = y + p * zと分解し、yとzを元の区間[L, U]に入れる。
  let z := min U ((x - L) / p)
  have hpxL : (p + 1) * L = p * L + L := by ring
  have hLpx : L * p + L ≤ x := (show L * p + L = (p + 1) * L by ring) ▸ hx
  have hz_lo : L ≤ z := le_min hLU ((Nat.le_div_iff_mul_le hp.pos).mpr (by omega))
  have hz_hi : z ≤ U := min_le_left _ _
  have hpz_le : p * z ≤ x - L := by
    have hz_div : z ≤ (x - L) / p := min_le_right _ _
    have hzp := (Nat.le_div_iff_mul_le hp.pos).mp hz_div
    simpa [mul_comm z p] using hzp
  let y := x - p * z
  have hy_lo : L ≤ y := by unfold y; omega
  have hy_hi : y ≤ U := by
    unfold y z
    rcases le_total U ((x - L) / p) with hz | hz
    · rw [min_eq_left hz]
      have hpu : (p + 1) * U = p * U + U := by ring
      omega
    · rw [min_eq_right hz]
      have hd := Nat.div_add_mod (x - L) p
      have hmod := Nat.mod_lt (x - L) hp.pos
      have hLx : L ≤ x := le_trans (Nat.le_add_left L (p * L)) (hpxL ▸ hx)
      omega
  obtain ⟨A, hA, sumA⟩ := h y hy_lo hy_hi
  obtain ⟨B, hB, sumB⟩ := h z hz_lo hz_hi
  have dm : ∀ i ∈ A, i ∣ m := fun i hi => (Nat.mem_properDivisors.mp (hA hi)).1
  -- mとpは互いに素なので、元の約数とp倍した約数は重ならない。
  have dis : Disjoint A (B.image (fun i => p * i)) := by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi'
    exact hp.coprime_iff_not_dvd.mp cp (dvd_trans (dvd_mul_right p j) (dm _ hi))
  refine ⟨A ∪ B.image (fun i => p * i), ?_, ?_⟩
  · intro i hi
    apply Nat.mem_properDivisors.mpr
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨d, lt⟩ := Nat.mem_properDivisors.mp (hA hi)
      exact ⟨dvd_mul_of_dvd_left d p, lt_of_lt_of_le lt (Nat.le_mul_of_pos_right m hp.pos)⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      obtain ⟨d, lt⟩ := Nat.mem_properDivisors.mp (hB hj)
      rw [mul_comm m p]
      exact ⟨mul_dvd_mul_left p d, Nat.mul_lt_mul_of_pos_left lt hp.pos⟩
  · have inj : Function.Injective (fun i : ℕ => p * i) :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
    rw [sum_union dis, sumA, sum_image inj.injOn, ← Finset.mul_sum, sumB]
    unfold y
    omega

private lemma span_mono_dvd {m n L U : ℕ} (h : SpanCovers m L U) (hdvd : m ∣ n) (hlt : m < n) :
    SpanCovers n L U := by
  intro x lo hi
  obtain ⟨s, hs, eq⟩ := h x lo hi
  refine ⟨s, fun d hd => ?_, eq⟩
  obtain ⟨dm, lm⟩ := Nat.mem_properDivisors.mp (hs hd)
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans dm hdvd, lt_trans lm hlt⟩

private lemma extend_from7 {m U p : ℕ} (h : SpanCovers m 7 U) (hm : 0 < m)
    (cp : p.Coprime m) (hp : p.Prime) (hU : 7 * (p + 1) ≤ U) :
    SpanCovers (m * p) 7 (U * (p + 1)) := by
  intro x hlo hhi
  by_cases hx : x ≤ U
  · exact span_mono_dvd h ⟨p, rfl⟩ (lt_mul_of_one_lt_right hm hp.one_lt) x hlo hx
  · have hext := extend_span h hm cp hp (by omega : 7 + p ≤ U)
    exact hext x (by omega) (by simpa [mul_comm] using hhi)

theorem cover_four (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (ca : a.Coprime 77856471) (cb : b.Coprime (77856471 * a))
    (cc : c.Coprime (77856471 * a * b)) (cd : d.Coprime (77856471 * a * b * c))
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hdmax : d ≤ 45000) :
    SpanCovers (77856471 * a * b * c * d) 7
      (77436962 * (a + 1) * (b + 1) * (c + 1) * (d + 1)) := by
  have h1 : 77436962 ≤ 77436962 * (a + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h2 : 77436962 * (a + 1) ≤ 77436962 * (a + 1) * (b + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h3 : 77436962 * (a + 1) * (b + 1) ≤
      77436962 * (a + 1) * (b + 1) * (c + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hma : 0 < 77856471 * a := Nat.mul_pos (by decide) ha.pos
  have hmb : 0 < 77856471 * a * b := Nat.mul_pos hma hb.pos
  have hmc : 0 < 77856471 * a * b * c := Nat.mul_pos hmb hc.pos
  have sa := extend_from7 base_span (by decide) ca ha (by omega)
  have sb := extend_from7 sa hma cb hb (by omega)
  have sc := extend_from7 sb hmb cc hc (by omega)
  exact extend_from7 sc hmc cd hd (by omega)

end E470_663

namespace E470_663

/- 超過分の上限は前回のPR #319060の不等式を基に示す。
https://github.com/lefttosolve2/open-math-agents/pull/319060. -/
private theorem small_factor (x : ℕ) (hx : 8 ≤ x) : 8 * (x + 1) ≤ 9 * x := by
  omega

private theorem excess_upper_arithmetic (e s t p q : ℕ) (heq : e + t = s)
    (hs : s = 155293440 * p) (ht : t = 2 * (77856471 * q))
    (hscaled : 9 ^ 4 * (77856478 * p) ≤ 9 ^ 4 * (2 * (77856471 * q))) :
    e ≤ 77436962 * p := by omega

theorem excess_bounds (a b c d : ℕ) (hmin : 663 ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (habund : 2 * (77856471 * a * b * c * d) <
      155293440 * (a + 1) * (b + 1) * (c + 1) * (d + 1))
    (hne : 155293440 * (a + 1) * (b + 1) * (c + 1) * (d + 1) ≠
      2 * (77856471 * a * b * c * d) + 6) :
    let e := 155293440 * (a + 1) * (b + 1) * (c + 1) * (d + 1) -
      2 * (77856471 * a * b * c * d)
    7 ≤ e ∧ e ≤ 77436962 * (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
  let s := 155293440 * (a + 1) * (b + 1) * (c + 1) * (d + 1)
  let t := 2 * (77856471 * a * b * c * d)
  let e := s - t
  change t < s at habund
  change s ≠ t + 6 at hne
  change 7 ≤ e ∧ e ≤ _
  have heq : e + t = s := Nat.sub_add_cancel (Nat.le_of_lt habund)
  have hs6 : 6 ∣ s := by
    refine ⟨25882240 * (a + 1) * (b + 1) * (c + 1) * (d + 1), ?_⟩
    dsimp [s]
    ring
  have ht6 : 6 ∣ t := by
    refine ⟨25952157 * a * b * c * d, ?_⟩
    dsimp [t]
    ring
  have he6 : e % 6 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hs6 ht6)
  refine ⟨?_, ?_⟩
  · omega
  let p := (a + 1) * (b + 1) * (c + 1) * (d + 1)
  let q := a * b * c * d
  have hprod : 8 ^ 4 * p ≤ 9 ^ 4 * q := by
    dsimp [p, q]
    calc
      _ = (8 * (a + 1)) * (8 * (b + 1)) * (8 * (c + 1)) * (8 * (d + 1)) := by ring
      _ ≤ (9 * a) * (9 * b) * (9 * c) * (9 * d) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (small_factor a (by omega))
          (small_factor b (by omega))) (small_factor c (by omega))) (small_factor d (by omega))
      _ = _ := by ring
  have hscaled : 9 ^ 4 * (77856478 * p) ≤ 9 ^ 4 * (2 * (77856471 * q)) := by
    calc
      _ = (9 ^ 4 * 77856478) * p := by ring
      _ ≤ (2 * 77856471 * 8 ^ 4) * p := Nat.mul_le_mul_right _ (by norm_num)
      _ = (2 * 77856471) * (8 ^ 4 * p) := by ring
      _ ≤ (2 * 77856471) * (9 ^ 4 * q) := Nat.mul_le_mul_left _ hprod
      _ = _ := by ring
  have hsp : s = 155293440 * p := by dsimp [s, p]; ring
  have htq : t = 2 * (77856471 * q) := by dsimp [t, q]; ring
  have hgoal : 77436962 * (a + 1) * (b + 1) * (c + 1) * (d + 1) = 77436962 * p := by
    dsimp [p]
    ring
  rw [hgoal]
  exact excess_upper_arithmetic e s t p q heq hsp htq hscaled

end E470_663

namespace E470_663

-- a = 667+6*iに対応する、法207057920*(a+1)での負の逆元の表。
-- 係数が互いに素でない場合は0を置く。
private def excessInverse (i : ℕ) : ℕ :=
  ([
    59539476241, 4969930859, 90045420733, 0, 13373891337, 18019017251,
    0, 91162070223, 0, 0, 0, 100231218759,
    26988629113, 0, 86362109797, 126814567231, 3782879729, 0,
    0, 77230684087, 134141896681, 53922205699, 3753412693, 0,
    0, 22836120891, 90878993549, 127667506983, 0, 22988047347,
    16823702341, 0, 140877425873, 0, 47418345597, 167595975831,
    86479336649, 95170657763, 0, 0, 12222525761, 175610915099,
    169513465453, 0, 14994409017, 0, 10761688869, 0,
    0, 112416669707, 0, 7256551799, 0, 0,
    188864352277, 91768352111, 78766186529, 88473398523, 0, 0,
    92624801561, 0, 58686423813, 0, 50195835537, 160799526891,
    0, 211529084503, 0, 97030627747, 22983954421, 0,
    0, 0, 45873254957, 175469029831, 160382631929, 139178824083,
    0, 4465583807, 0, 204992325579, 77542879773, 0,
    66426825577, 0, 204508772309, 0, 0, 160108313787,
    72359410701, 144856177319, 103431080153, 0, 0, 21571143071,
    169817438289, 246129328043, 0, 41637156887, 250592012361, 0,
    167343556533, 0, 0, 0, 123162398189, 25282540423,
    0, 221489866067, 190252955301, 62447885439, 200294712113, 0,
    30038840797, 0, 0, 0, 0, 76142102767,
    263049808801, 255833476219, 0, 0, 153312633497, 3502268211,
    73520513669, 0, 0, 0, 23162405821, 294626142679,
    0, 0, 275883319157, 75633443791, 0, 3831580763,
    0, 280415155527, 306071417721, 308195211539, 0, 0,
    289910808817, 7976210251, 283353430429, 13338293943, 0, 0,
    0, 154923257519, 139283988833, 0, 0, 306641208871,
    179081948249, 0, 0, 88255693087, 0, 0,
    169482246013, 0, 0, 55364783331, 243226662709, 97634044303,
    0, 241305344027, 334254540141, 0, 50281774393, 0,
    327943411237, 104808179711, 32197177009, 229594031883, 0, 44704739447,
    0, 180441322179, 0, 0, 3148748577, 0,
    93190668109, 317779365863, 0, 276066928307, 367055110661, 0,
    0, 0, 238861355837, 71126678871, 311373290889, 114081607843,
    0, 0, 64419274241, 329195534299, 286143660333, 0,
    0
  ] : List ℕ).getD i 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem excess_certificate :
    ∀ i ∈ List.range 205,
      let a := 667 + 6 * i
      let y := excessInverse i
      let M := 207057920 * (a + 1)
      let K := 25952157 * a
      Nat.gcd M K ≠ 1 ∨
        (y < M ∧ M ∣ K * y + 1 ∧
          (y % 3 ≠ 1 ∨ y < a ^ 3 ∨ 10 ^ 21 ≤ 77856471 * a * y ∨
            a = 799 ∨ a = 1537)) := by
  decide +kernel

private theorem excess_prime_mod_three (p : ℕ) (hp : p.Prime) (hgt : 3 < p)
    (hnd : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  have hn0 : p % 3 ≠ 0 := by
    intro h
    have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have he := hp.eq_one_or_self_of_dvd 3 hdiv
    omega
  have hn1 : (p + 1) % 3 ≠ 0 := by
    intro h
    exact hnd (Nat.dvd_of_mod_eq_zero h)
  omega

theorem no_excess_six (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hd : d.Prime) (hmin : 663 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d)
    (hbound : 77856471*a*b*c*d < 10^21) :
    155293440*(a+1)*(b+1)*(c+1)*(d+1) ≠ 2*(77856471*a*b*c*d)+6 := by
  intro hex
  let X := b * c * d
  let M := 207057920 * (a + 1)
  let K := 25952157 * a
  have he : 25882240 * (a+1) * (b+1) * (c+1) * (d+1) = K * X + 1 := by
    dsimp [K, X]
    nlinarith only [hex]
  have hnd : ¬ 3 ∣ 25882240 * (a+1) * (b+1) * (c+1) * (d+1) := by
    rw [he]
    intro h
    obtain ⟨t, ht⟩ := h
    have hmul : K * X = 3 * (8650719 * a * X) := by
      dsimp [K]
      ring
    omega
  have ha3 : a % 3 = 1 := excess_prime_mod_three a ha (by omega) (by
    intro h
    exact hnd (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 25882240)
        (b+1)) (c+1)) (d+1)))
  have hb3 : b % 3 = 1 := excess_prime_mod_three b hb (by omega) (by
    intro h
    exact hnd (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h (25882240*(a+1))) (c+1)) (d+1)))
  have hc3 : c % 3 = 1 := excess_prime_mod_three c hc (by omega) (by
    intro h
    exact hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h (25882240*(a+1)*(b+1))) (d+1)))
  have hd3 : d % 3 = 1 := excess_prime_mod_three d hd (by omega) (by
    intro h
    exact hnd (dvd_mul_of_dvd_right h (25882240*(a+1)*(b+1)*(c+1))))
  have hX3 : X % 3 = 1 := by
    have hbmod : b ≡ 1 [MOD 3] := hb3
    have hcmod : c ≡ 1 [MOD 3] := hc3
    have hdmod : d ≡ 1 [MOD 3] := hd3
    exact (hbmod.mul hcmod).mul hdmod
  obtain ⟨ao, hao⟩ := ha.odd_of_ne_two (by omega)
  obtain ⟨bo, hbo⟩ := hb.odd_of_ne_two (by omega)
  obtain ⟨co, hco⟩ := hc.odd_of_ne_two (by omega)
  obtain ⟨do_, hdo⟩ := hd.odd_of_ne_two (by omega)
  have hD : M ∣ K * X + 1 := by
    refine ⟨(bo+1)*(co+1)*(do_+1), ?_⟩
    rw [← he, hbo, hco, hdo]
    dsimp [M]
    ring
  have hG : Nat.gcd M K = 1 := by
    have h1 : Nat.gcd M K ∣ K * X :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_right M K) X
    have h2 : Nat.gcd M K ∣ K * X + 1 :=
      (Nat.gcd_dvd_left M K).trans hD
    have h3 : Nat.gcd M K ∣ (K * X + 1) - K * X := Nat.dvd_sub h2 h1
    have h4 : Nat.gcd M K ∣ 1 := by simpa using h3
    exact Nat.dvd_one.mp h4
  have hboundX : 77856471 * a * X < 10 ^ 21 := by
    simpa [X, mul_assoc] using hbound
  have hXlower : a ^ 3 ≤ X := by
    calc
      a^3 = a*a*a := by ring
      _ ≤ X := by
        dsimp [X]
        gcongr <;> omega
  have hXupper : X < M := by
    have h1 : 77856471 * 663 * X ≤ 77856471 * a * X := by
      gcongr
    have h2 : X < 207057920 * 664 := by omega
    have h3 : 207057920 * 664 ≤ M := by
      dsimp [M]
      omega
    exact h2.trans_le h3
  have ha_upper : a ≤ 1894 := by
    by_contra! h
    have h1 : 77856471 * a * (a ^ 3) ≤ 77856471 * a * X := by
      gcongr
    have h2 : 77856471 * 1895 * (1895 ^ 3) ≤ 77856471 * a * (a ^ 3) := by
      gcongr <;> omega
    omega
  let i := (a - 667) / 6
  have hi_eq : a = 667 + 6 * i := by
    dsimp [i]
    omega
  have hi : i < 205 := by omega
  have hcert := excess_certificate i (List.mem_range.mpr hi)
  dsimp only at hcert
  rw [← hi_eq] at hcert
  rcases hcert with hg | ⟨hy, hydiv, hbad⟩
  · exact hg hG
  · have h1 : K * X + 1 ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr hD
    have h2 : K * excessInverse i + 1 ≡ 0 [MOD M] :=
      Nat.modEq_zero_iff_dvd.mpr hydiv
    have hm : X ≡ excessInverse i [MOD M] :=
      Nat.ModEq.cancel_left_of_coprime hG
        (Nat.ModEq.add_right_cancel' 1 (h1.trans h2.symm))
    have hxy := hm.eq_of_lt_of_lt hXupper hy
    rw [← hxy] at hbad
    rcases hbad with h | h | h | h | h
    · exact h hX3
    · exact (not_lt_of_ge hXlower) h
    · exact (not_le_of_gt hboundX) h
    · have hdiv : 17 ∣ a := by rw [h]; decide
      have hh := ha.eq_one_or_self_of_dvd 17 hdiv
      omega
    · have hdiv : 29 ∣ a := by rw [h]; decide
      have hh := ha.eq_one_or_self_of_dvd 29 hdiv
      omega

end E470_663

open ArithmeticFunction

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1.H2]
  intro xs ys data _ hbound weird _
  obtain ⟨hx, hy, len⟩ := data
  obtain ⟨a, b, c, d, pa, pb, pc, pd, ha, hab, hbc, hcd, hn⟩ :=
    E470_663.extract xs ys hx hy len hbound
  rw [hn] at hbound weird
  have hab' : a < b := by omega
  have hbc' : b < c := by omega
  have hcd' : c < d := by omega
  have hdmax := E470_663.last_upper ha (by omega : 663 ≤ b) (by omega : 663 ≤ c) hbound
  obtain ⟨ca, cb, cc, cd⟩ := E470_663.coprime_chain pa pb pc pd ha hab' hbc' hcd'
  have hsig := E470_663.sigma_chain pa pb pc pd ca cb cc cd
  have habund := E470_663.abundant_sigma weird
  rw [hsig] at habund
  have hne := E470_663.no_excess_six a b c d pa pb pc pd ha hab' hbc' hcd' hbound
  let e := 155293440 * (a + 1) * (b + 1) * (c + 1) * (d + 1) -
    2 * (77856471 * a * b * c * d)
  have he : 7 ≤ e ∧ e ≤ 77436962 * (a + 1) * (b + 1) * (c + 1) * (d + 1) :=
    E470_663.excess_bounds a b c d ha hab' hbc' hcd' habund hne
  have span := E470_663.cover_four a b c d pa pb pc pd ca cb cc cd hab' hbc' hcd' hdmax
  obtain ⟨T, hT, hTe⟩ := span e he.1 he.2
  apply E470_663.weird_excess_not_sum weird T hT
  rw [hsig]
  exact hTe
