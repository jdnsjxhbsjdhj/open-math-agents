import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1

/-
The interval [46,1715] at 2079 lifts through the fixed powers by
residue representatives, then through four further primes by the
size bound or a deficit of at least 12 from reduction modulo 18. A modular inverse check filters the small
excesses 2,5,6,26 before the remaining prime-power searches.

Adapted from S105 by @adammcarter, PR #242664, with a different initial
interval, exceptional excesses and divisibility filter.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace Eleven

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3
private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

/- ### Verified merged interval-list subset-sum certifier -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

/- ### Near-perfect search: semantics -/

/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2,5,6,26]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (27 * u) + D ∧ 27 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (27 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (27 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (27 * (u * T)) + D ∧ 27 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T ∧
      (∀ x ∈ ys.head?, x.1 ≤ T)
  | [], u, s, lo, h => by
    refine ⟨1, 1, by simpa using h.1, by simpa using h.2, by simp, ?_, by norm_num, by simp⟩
    intro b _ _; simp
  | (q, e) :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys _ _ _ hrest
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc s * (sigmaPE q e * W) = s * sigmaPE q e * W := by ring
        _ = 2 * (27 * (u * q ^ e * T)) + D := hW
        _ = 2 * (27 * (u * (q ^ e * T))) + D := by ring
    · calc 27 * (u * (q ^ e * T)) = 27 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ ys.length ≤ (q + 2) ^ ys.length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo hqe
      calc lo ^ ((q, e) :: ys).length = lo * lo ^ ys.length := by
            simp [List.length_cons, pow_succ, Nat.mul_comm]
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ ys.length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ ys.length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
    · exact Nat.mul_pos (pow_pos hq.pos e) hT
    · intro x hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact le_trans hqe (Nat.le_mul_of_pos_right _ hT)

private lemma sol_lo {D u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ((q, e) :: ys)) (hl : lo' ≤ q) : Sol D u s lo' ((q, e) :: ys) :=
  ⟨hl, h.2⟩

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  omega

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (27 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 27 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (27 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (27 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (27 * u) * (q - 1) ^ ys.length)
          = 2 * (27 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 27 * u * q ^ ys.length ≤ 27 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 27 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (27 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (27 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (27 * (u * T)) := by
    rw [show 2 * (27 * (u * T)) = 2 * (27 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (27 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0)

-- At a deficient prefix m, the remaining product T satisfies s | 2mT+D.
-- A negative inverse x of m modulo s pins down 2T·gcd(m,s) modulo s. We check
-- the inverse identity explicitly before discarding a branch.
private def negInv : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | _ + 1, 1, b => b - 1
  | f + 1, a + 2, b => b - (b * negInv f (b % (a + 2)) (a + 2) + 1) / (a + 2)

private def resB (m s D : ℕ) : Bool :=
  let d := Nat.gcd m s
  let x := negInv 64 ((m/d) % (s/d)) (s/d)
  if Nat.beq ((m*x+d) % s) 0 then Nat.blt (m * ((D*x) % s)) (2*d*NB) else true

private lemma resB_of {m s W T D : ℕ} (he : s * W = 2 * (m * T) + D)
    (hb : m * T < NB) (hm : 0 < m) : resB m s D = true := by
  unfold resB
  let d := Nat.gcd m s
  let x := negInv 64 ((m/d) % (s/d)) (s/d)
  change (if Nat.beq ((m*x+d) % s) 0 then Nat.blt (m * ((D*x) % s)) (2*d*NB) else true) = true
  split
  · rename_i h
    obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)
    have hl : D*x + s * (2*T*a) = 2*d*T + s * (x*W) := by
      calc D*x + s * (2*T*a) = D*x + 2*T*(s*a) := by ring
           _ = 2*d*T + x*(s*W) := by rw [he,← ha]; ring
           _ = _ := by ring
    have hh := congrArg (fun t => t % s) hl
    simp only [Nat.add_mul_mod_self_left] at hh
    rw [Nat.blt_eq,hh]
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
    exact lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.mod_le _ _))
      (by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hb (by positivity))
  · rfl

private def okB (u s : ℕ) : Bool :=
  Nat.blt s (2 * (27*u)) && Ds.any (fun D => Nat.beq (D % Nat.gcd s (2 * (27*u))) 0 && resB (27*u) s D)

private def lastE (m s D q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (m * pe) NB then
      !(Nat.beq (s * se) (2 * m * pe + D)) && lastE m s D q f (pe * q) (se + pe * q)
    else true

private def lastQ (m s D qhi : ℕ) : ℕ → ℕ → Bool
  | 0, q => Nat.blt qhi q
  | f + 1, q => if Nat.ble q qhi then lastE m s D q 80 q (1 + q) && lastQ m s D qhi f (q + 1) else true

private def lastD (u s lo D : ℕ) : Bool :=
  let m := 27 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (27 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (27 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (27 * u * pe * q ^ (k - 1)) NB then
      (if okB (u * pe) (s * se) then next (u * pe) (s * se) (q + 2) else true) &&
        eLoop k u s next q f (pe * q) (se + pe * q)
    else true

private def qLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if Nat.blt q hi && condB k u s q then
      (if wheelB q then eLoop k u s next q 80 q (1 + q) else true) && qLoop k u s hi next f (q + 2)
    else true

private def skipB (sk : List (ℕ × ℕ × ℕ × ℕ)) (k u s lo : ℕ) : Bool :=
  sk.any fun x => Nat.beq x.1 k && Nat.beq x.2.1 u && Nat.beq x.2.2.1 s && Nat.beq x.2.2.2 lo

private def chkN (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, u, s, lo, _ => leafB u s lo
  | k + 2, u, s, lo, hi => qLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || chkN sk (k + 1) u' s' lo' NB) 1000000000 lo

/- ### Near-perfect search: soundness -/

private lemma beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (27 * u)) ∣ D)
    (hlt : s < 2 * (27 * u)) {lo : ℕ} {ys : List (ℕ × ℕ)}
    (hsol : Sol D u s lo ys) : okB u s = true := by
  obtain ⟨W,T,hW,hb,_⟩ := sol_total D ys _ _ _ hsol
  rw [← mul_assoc 27] at hW
  rw [← mul_assoc] at hb
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  refine ⟨hlt,List.any_eq_true.mpr ⟨D,hD,?_⟩⟩
  simp only [Bool.and_eq_true,Nat.beq_eq]
  exact ⟨Nat.mod_eq_zero_of_dvd hd,resB_of hW hb (by omega)⟩

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 7 → q % p ≠ 0 := by
    intro p hp hp7 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7]; rfl

private lemma lastE_sound {m s D q e : ℕ} (hq : 1 ≤ q) (hsz : m * q ^ e < NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → j ≤ e → lastE m s D q f pe se = true →
      s * sigmaPE q e ≠ 2 * m * q ^ e + D
  | 0, _, _, _, _, _, _, h => by simp [lastE] at h
  | f + 1, j, pe, se, hpe, hse, hj, h => by
    simp only [lastE] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · intro heq
        have h1 := h.1
        rw [hpe, hse, heq] at h1
        simp at h1
      · refine lastE_sound hq hsz f (j + 1) (pe * q) (se + pe * q) ?_ ?_ hlt h.2
        · rw [hpe, pow_succ]
        · rw [hse, hpe]; simp only [sigmaPE]; rw [pow_succ]
    · exfalso
      have h1 : m * q ^ j ≤ m * q ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hj)
      rw [hpe] at hb
      simp only [Nat.blt_eq] at hb
      omega

private lemma lastQ_sound {m s D qhi : ℕ} : ∀ (f q0 : ℕ), lastQ m s D qhi f q0 = true →
    ∀ q, q0 ≤ q → q ≤ qhi → lastE m s D q 80 q (1 + q) = true
  | 0, q0, h, q, h1, h2 => by simp only [lastQ, Nat.blt_eq] at h; omega
  | f + 1, q0, h, q, h1, h2 => by
    simp only [lastQ] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact h.1
      · exact lastQ_sound f (q0 + 1) h.2 q hlt h2
    · simp only [Nat.ble_eq] at hb; omega

private lemma leaf_window {m s D q e : ℕ} (hD : 0 < D) (hs : s < 2 * m) (hq : 2 ≤ q) (he : 1 ≤ e)
    (heq : s * sigmaPE q e = 2 * m * q ^ e + D) :
    (s - D + (2 * m - s) - 1) / (2 * m - s) ≤ q ∧ q ≤ (s - 1) / (2 * m - s) + 1 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 2 * m = s + d := ⟨2 * m - s, by omega⟩
  have hdd : 2 * m - s = d := by omega
  rw [hdd]
  have hd0 : 0 < d := by omega
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hY := sigmaPE_mul_sub_lt (p := r + 1) (by omega) e'
  have hZ := sigmaPE_ge_pow (r + 1) e'
  set Y := sigmaPE (r + 1) e'
  set Z := (r + 1) ^ e'
  have hsig : sigmaPE (r + 1) (e' + 1) = Y + (r + 1) * Z := by
    simp only [sigmaPE, Y, Z]; rw [pow_succ]; ring
  have hX : (r + 1) ^ (e' + 1) = (r + 1) * Z := by rw [pow_succ]; ring
  rw [hsig, hX, hd] at heq
  simp only [Nat.add_sub_cancel] at hY
  have hkey : s * Y = d * ((r + 1) * Z) + D := by nlinarith [heq]
  have hZ0 : 0 < Z := pow_pos (by omega) e'
  constructor
  · have h1 : Z * s ≤ Z * (d * (r + 1) + D) := by
      have : s * Z ≤ s * Y := Nat.mul_le_mul_left s hZ
      nlinarith
    have h2 : s ≤ d * (r + 1) + D := Nat.le_of_mul_le_mul_left h1 hZ0
    have h3 : (s - D + d - 1) / d < r + 1 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd0]
      have : d * (r + 1) + d = (r + 1 + 1) * d := by ring
      omega
    omega
  · have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; omega
      · exact h0
    have h1 : s * Y * r < s * ((r + 1) * Z) := by
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hY hs0
    have h2 : ((r + 1) * Z) * (d * r) < ((r + 1) * Z) * s := by
      rw [hkey] at h1; nlinarith
    have h3 : d * r < s := Nat.lt_of_mul_lt_mul_left h2
    have h4 : r ≤ (s - 1) / d := by
      rw [Nat.le_div_iff_mul_le hd0]
      have : r * d = d * r := Nat.mul_comm r d
      omega
    omega

private lemma leaf_sound {u s lo hi : ℕ} (h : leafB u s lo = true) : Good 1 u s lo hi := by
  intro _ hdef D hD ys hlen _ hsol
  rcases ys with _ | ⟨⟨q, e⟩, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · obtain ⟨hlo, hq, he, _, heq, hsz⟩ := hsol
    have hD' : lastD u s lo D = true := List.all_eq_true.mp h D hD
    have hD0 := Ds_pos hD
    have heq' : s * sigmaPE q e = 2 * (27 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 27 * u * q ^ e < NB := by
      calc 27 * u * q ^ e = 27 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (27 * u) - s) - 1) / (2 * (27 * u) - s)) = true then
        (s - D + (2 * (27 * u) - s) - 1) / (2 * (27 * u) - s) else lo) ≤ q := by
      split_ifs <;> omega
    have hE := lastQ_sound _ _ hD' q hq0 hw2
    exact lastE_sound (by have := hq.two_le; omega) hsz' 80 1 q (1 + q) (pow_one q).symm
      (by simp [sigmaPE]) he hE heq'
  · simp at hlen

private lemma eLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hu : 0 < u)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (27 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (27 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef hsol
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 27 * (u * q ^ j * T) := by
          have hp : 0 < 27 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 27 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 27 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 27 * u * q ^ j * q ^ k' ≤ 27 * (u * q ^ e * T) := by
        calc 27 * u * q ^ j * q ^ k' ≤ 27 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 27 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : 0 < u)
    (hnext : ∀ q u' s', q % 2 = 1 → 11 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 11 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h11, h => by
    intro D hD ys hlen hhd hsol
    simp only [qLoop] at h
    rcases ys with _ | ⟨⟨q1, e1⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k' := by simpa using hlen
    have hhd' : q1 < hi := hhd (q1, e1) (by simp)
    by_cases hb : (Nat.blt q hi && condB (k' + 1) u s q) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      obtain ⟨hlo, hq, he, hdefq, hrest⟩ := hsol
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq h11)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq hu (hnext q · · hodd h11) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact qLoop_sound hk hu hnext f (q + 2) (by omega) (by omega) h.2 D hD _ hlen hhd
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      have hD0 := Ds_pos hD
      obtain ⟨c1, c2⟩ := sol_cond (lo := q) (q := q) hD0 (by omega) le_rfl hsol
      simp only [List.length_cons] at c1 c2
      rw [hlen'] at c1 c2
      have hqh : q < hi := lt_of_le_of_lt hsol.1 hhd'
      simp only [condB, Bool.and_eq_true, Nat.blt_eq]
      exact ⟨hqh, c1, c2⟩

private lemma chkN_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) :
    ∀ (k u s lo hi : ℕ), chkN sk k u s lo hi = true → lo % 2 = 1 → 11 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, h11 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd h11 h D hD ys hlen hhd hsol
    intro q u' s' hq hq11 hn
    rcases Bool.or_eq_true_iff.mp hn with hskp | hc
    · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
      simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
      have := hsk x hx
      rw [h1, h2, h3, h4] at this
      exact this
    · exact chkN_sound sk hsk (k + 1) u' s' (q + 2) NB hc (by omega) (by omega)

private lemma good_split {k u s lo h hi : ℕ} (h1 : Good k u s lo h) (h2 : Good k u s h hi) :
    Good k u s lo hi := by
  intro hu hdef D hD ys hlen hhd hsol
  rcases ys with _ | ⟨⟨q, e⟩, ys⟩
  · exact h1 hu hdef D hD [] hlen (by simp) hsol
  · by_cases hq : q < h
    · exact h1 hu hdef D hD _ hlen (by simpa using hq) hsol
    · exact h2 hu hdef D hD _ hlen hhd (sol_lo hsol (by omega))

private lemma sk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB := by simp

private lemma sk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) (t : ∀ y ∈ l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB) :
    ∀ y ∈ x :: l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB := List.forall_mem_cons.2 ⟨h, t⟩

private lemma good_of_okB {k u s lo hi : ℕ} (h : okB u s = false) : Good k u s lo hi := by
  intro _ hdef D hD ys _ _ hsol
  rw [okB_of hD (sol_filter hsol) hdef hsol] at h
  cases h

/- ### Coverage of proper divisors -/

private def Cov (N : ℕ) : Prop :=
  ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma prop_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) : d.properDivisors ⊆ N.properDivisors := by
  intro x hx
  rw [Nat.mem_properDivisors] at hx ⊢
  exact ⟨hx.1.trans h, lt_of_lt_of_le hx.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h)⟩

private lemma propsum_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) :
    ∑ x ∈ d.properDivisors, x ≤ ∑ x ∈ N.properDivisors, x :=
  Finset.sum_le_sum_of_subset (prop_mono h hN)

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (k : ℕ) :
    ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k := by
  have hcop : Nat.Coprime m (p ^ k) :=
    Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp]

private lemma lift_core {A X : Finset ℕ} {p W : ℕ} (hp : 0 < p)
    (hdis : ∀ d ∈ A, ¬ p ∣ d)
    (hX : ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 46 ≤ t → t < 46 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 92 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
  have hinj : ∀ x ∈ X, ∀ y ∈ X, p * x = p * y → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left hp h
  have himg : ∀ S ⊆ X, ∑ d ∈ S.image (p * ·), d = p * ∑ d ∈ S, d := by
    intro S hS
    rw [Finset.sum_image (fun x hx y hy h => hinj x (hS hx) y (hS hy) h), Finset.mul_sum]
  have hdisj : Disjoint A (X.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hdis _ hd (dvd_mul_right p y)
  have hsum : ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d := by
    rw [Finset.sum_union hdisj, himg X (Finset.Subset.refl X)]
  refine ⟨hsum, ?_⟩
  have half : ∀ t, 46 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 46 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 46 ≤ x := by
        have h0 : p * 46 = 46 * p := Nat.mul_comm p 46
        have : p * 46 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 46 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 92) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
        have := Nat.le_of_mul_le_mul_left h2 hp
        omega
      obtain ⟨T2, hT2, hs2⟩ := hX x hx1 hx2
      have hsub : T2.image (p * ·) ⊆ X.image (p * ·) := Finset.image_subset_image hT2
      have hdj : Disjoint R (T2.image (p * ·)) := Disjoint.mono hR hsub hdisj
      refine ⟨R ∪ T2.image (p * ·), Finset.union_subset_union hR hsub, ?_⟩
      rw [Finset.sum_union hdj, himg T2 hT2, hs2]
      omega
  intro t ht1 ht2
  by_cases hh : 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d
  · exact half t ht1 hh
  · obtain ⟨T, hT, hs⟩ := half (∑ d ∈ A, d + p * ∑ d ∈ X, d - t) (by omega) (by omega)
    refine ⟨(A ∪ X.image (p * ·)) \ T, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hT
    omega

private lemma prop_eq {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) :
    (m * p ^ (k + 1)).properDivisors = m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·) ∧
    ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
  have hp2 := hp.two_le
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hN : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN' : 0 < m * p ^ k := Nat.mul_pos hm hpk
  have hpow : m * p ^ (k + 1) = p * (m * p ^ k) := by rw [pow_succ]; ring
  set Y := m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·)
  have hsub : Y ⊆ (m * p ^ (k + 1)).properDivisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · rw [Nat.mem_divisors] at h
      rw [Nat.mem_properDivisors]
      refine ⟨h.1.trans ⟨p ^ (k + 1), rfl⟩, ?_⟩
      have := Nat.le_of_dvd hm h.1
      have : m < m * p ^ (k + 1) := by
        have h2 : 2 ≤ p ^ (k + 1) := le_trans hp2 (Nat.le_self_pow (by omega) p)
        nlinarith
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      rw [Nat.mem_properDivisors] at hy ⊢
      rw [hpow]
      exact ⟨Nat.mul_dvd_mul_left p hy.1, Nat.mul_lt_mul_of_pos_left hy.2 hp.pos⟩
  have hsig1 := sig_mul_pow hp hnd (k + 1)
  have hsig0 := sig_mul_pow hp hnd k
  have hps1 := propsum hN
  have hps0 := propsum hN'
  rw [sigmaPE_succ_eq] at hsig1
  have hdisj : Disjoint m.divisors (((m * p ^ k).properDivisors).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hnd ((dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors hd))
  have hYsum : ∑ d ∈ Y, d = ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      Finset.mul_sum]
  have hPsum : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    have e1 : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d + p * (m * p ^ k) =
        (∑ d ∈ m.divisors, d) + p * ((∑ d ∈ m.divisors, d) * sigmaPE p k) := by
      rw [← hpow, hps1, hsig1]; ring
    rw [← hsig0, ← hps0] at e1
    have e2 : p * (∑ d ∈ (m * p ^ k).properDivisors, d + m * p ^ k) =
        p * ∑ d ∈ (m * p ^ k).properDivisors, d + p * (m * p ^ k) := by ring
    omega
  refine ⟨?_, hPsum⟩
  apply Finset.Subset.antisymm _ hsub
  intro d hd
  by_contra hnot
  have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  have hpos : 0 < ∑ x ∈ (m * p ^ (k + 1)).properDivisors \ Y, x :=
    Finset.sum_pos' (fun x _ => Nat.zero_le x)
      ⟨d, Finset.mem_sdiff.mpr ⟨hd, hnot⟩, Nat.pos_of_mem_properDivisors hd⟩
  omega

private lemma cov_lift {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) (W : ℕ)
    (hcov : Cov (m * p ^ k))
    (hres : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 46 ≤ t → t < 46 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 92 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
    Cov (m * p ^ (k + 1)) := by
  obtain ⟨hY, hS⟩ := prop_eq (k := k) hp hnd hm
  have hdis : ∀ d ∈ m.divisors, ¬ p ∣ d := fun d hd h => hnd (h.trans (Nat.dvd_of_mem_divisors hd))
  rw [hY] at hlow
  have := (lift_core hp.pos hdis hcov hres hlow hcond).2
  intro t ht1 ht2
  rw [hS] at ht2
  rw [hY]
  exact this t ht1 ht2

private lemma three_le_prop {M : ℕ} (h3 : 3 ∣ M) (hM : 0 < M) : M ≤ 3 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨j, rfl⟩ := h3
  have hj : j ∈ (3 * j).properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨3, by ring⟩, by omega⟩
  have := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hj
  omega

private def baseL : List ℕ := [693, 297, 231, 189, 99, 77, 63, 33, 27, 21, 11, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (2079 % d) 0 && Nat.blt d 2079) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 46 && Nat.ble 1715 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 46 ≤ t → t ≤ 1715 → ∃ T ⊆ (2079 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (2079 : ℕ).properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have := List.all_eq_true.mp h2 d hd
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at this
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.dvd_of_mod_eq_zero this.1, this.2⟩
  intro t ht1 ht2
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T, hT, hs⟩ := hV iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, hs⟩

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 2079 % d = 0 ∧ d < 2079) {N : ℕ}
    (hN : 2079 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (2079 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 2079 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
    (ht0 : 0 < t) (hD : t ∉ Ds) : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp [Ds] at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 11, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 11, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 11, 33}, small_sub (by decide) hN hN0, by decide⟩

private lemma sig189 : ∑ d ∈ Nat.divisors 189, d = 320 := by
  rw [show (189 : ℕ) = 3 ^ 3 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma base_sum : ∑ d ∈ (2079 : ℕ).properDivisors, d = 1761 := by
  have h := propsum (N := 189 * 11 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig189,
    show sigmaPE 11 1 = 12 by rfl, show 189 * 11 ^ 1 = 2079 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 320 * 12 = 1761 + 2079))

private lemma cov_base : Cov 2079 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma sub189 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 189) : R ⊆ Nat.divisors 189 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private lemma res11 : ∀ c, c < 11 →
    ∃ R ⊆ Nat.divisors 189, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 11 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub189 (by decide), by decide⟩
  · exact ⟨{1}, sub189 (by decide), by decide⟩
  · exact ⟨{189}, sub189 (by decide), by decide⟩
  · exact ⟨{3}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub189 (by decide), by decide⟩
  · exact ⟨{27}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub189 (by decide), by decide⟩
  · exact ⟨{7}, sub189 (by decide), by decide⟩
  · exact ⟨{63}, sub189 (by decide), by decide⟩
  · exact ⟨{9}, sub189 (by decide), by decide⟩
  · exact ⟨{21}, sub189 (by decide), by decide⟩

private lemma cov11 : ∀ k, Cov (189 * 11 ^ (k + 1))
  | 0 => by
    rw [show 189 * 11 ^ (0 + 1) = 2079 by decide]
    exact cov_base
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov11 k) res11 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨11^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 2079) (N := 189 * 11 ^ (k+1)) ⟨11 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at h
      rw [sig189]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 27 * u)
    (hs : ∑ d ∈ (27 * u).divisors, d = s) :
    ∑ d ∈ (27 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 27 * (u * q ^ e) = 27 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 27 * u) : ¬ q ∣ 27 * (u * p ^ k) := by
  rw [show 27 * (u * p ^ k) = 27 * u * p ^ k by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · exact h h1
  · exact not_dvd_pow hq hp hne h1

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

private lemma approximate (j : ℕ) (h : j ≤ 80) :
    ∃ U ⊆ (2079 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 2 := by
  have cert : ∀ i : Fin 81, (subsetSumIvs baseL).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 2)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 2)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL, 2079 % d = 0 ∧ d < 2079 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 2079 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 3*q + 92 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 46 ≤ t) (ht' : t < 46*q + (46 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 46) / q
  have hj : j ≤ 80 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 46 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 46 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 46) q
    have hm := Nat.mod_lt (t - 46) hp.pos
    unfold j
    omega
  have hupper := Nat.mul_le_mul_left q hhi
  rw [Nat.mul_add] at hupper
  obtain ⟨T,hT,hs⟩ := hcov (t - q * ∑ d ∈ U, d) (by omega) (by rw [Nat.mul_succ] at hh; omega)
  have hdis : Disjoint T (U.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro d ht hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    exact hnd ((dvd_mul_right q x).trans (Nat.mem_properDivisors.mp (hT ht)).1)
  refine ⟨T ∪ U.image (q * ·), ?_, ?_⟩
  · rw [(prop_eq (k := k) hp hnd hM).1]
    exact Finset.union_subset_union (hT.trans Nat.properDivisors_subset_divisors)
      (Finset.image_mono _ (hsub.trans (prop_mono (N := M * q ^ k) ⟨q ^ k, rfl⟩ (Nat.mul_ne_zero hM.ne' (pow_pos hp.pos _).ne'))))
  · rw [Finset.sum_union hdis, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      ← Finset.mul_sum, hs]
    omega

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq13 : 17 ≤ q) (hnd : ¬ q ∣ M) (hd : 2079 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 3 * q + 92 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq13 hnd hd hM hcov hbig k
    refine cov_lift hq hnd hM (46 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 46 < q * (46 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 46 q
        have := Nat.mod_lt 46 hq.pos
        omega
      have hhi := Nat.mul_div_le 46 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (46 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 2079).trans hd) hM
      have aux : 3 * q * q + 92 * q + 4 * (∑ d ∈ M.properDivisors, d) ≤
          q * (∑ d ∈ M.properDivisors, d) + 4 * (3 * q + 92) := by
        obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 4 ≤ q by omega)
        nlinarith [Nat.mul_le_mul_left x hbig]
      nlinarith [Nat.mul_le_mul_left q h1]

private lemma twice_pow {p : ℕ} (h : 2 ≤ p) (e : ℕ) : sigmaPE p e ≤ 2 * p ^ e := by
  have := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 2) h e
  simpa [Nat.mul_comm] using this.le

private lemma sig_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (i j : ℕ) :
    ∑ d ∈ (p ^ i * q ^ j).divisors, d ≤ 4 * (p ^ i * q ^ j) := by
  rw [sig_mul_pow hq (not_dvd_pow hq hp hne.symm), sum_divisors_prime_pow_eq_sigmaPE hp]
  exact (Nat.mul_le_mul (twice_pow hp.two_le i) (twice_pow hq.two_le j)).trans_eq (by ring)

private lemma low_lift {m p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp7 : p ≤ 7)
    (hnd : ¬ p ∣ m) (hm : 0 < m) (hk : 7 ≤ p ^ k) (hb : 2079 ∣ m * p ^ k)
    (hs : ∑ d ∈ m.divisors, d ≤ 4 * m) (hc : Cov (m * p ^ k))
    (hr : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % p = c) :
    Cov (m * p ^ (k + 1)) := by
  refine cov_lift hp hnd hm 13 hc hr ?_ ?_
  · intro t ht hu
    obtain ⟨T,hT,hs⟩ := base_facts t ht (by omega)
    exact ⟨T, hT.trans (prop_mono (hb.trans ⟨p, by rw [pow_succ, mul_assoc]⟩) (by positivity)), hs⟩
  · have h3 := three_le_prop ((by decide : 3 ∣ 2079).trans hb) (by positivity)
    have hsize := Nat.le_of_dvd (by positivity) hb
    have hbound := Nat.mul_le_mul_left m hk
    rw [Nat.mul_comm m 7] at hbound
    refine le_trans ?_ (Nat.mul_le_mul_right _ hp3)
    omega

private lemma subset_of_dvd {n m : ℕ} (hm : 0 < m) (hn : n ∣ m) {R : Finset ℕ}
    (h : ∀ d ∈ R, d ∣ n) : R ⊆ m.divisors :=
  fun d hd => Nat.mem_divisors.mpr ⟨(h d hd).trans hn, hm.ne'⟩

private lemma residues7 {m : ℕ} (hm : 0 < m) (hd : 9 ∣ m) :
    ∀ c, c < 7 → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % 7 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, Finset.empty_subset _, by decide⟩
  · exact ⟨{1}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{9}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{3}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,3}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{3,9}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,3,9}, subset_of_dvd hm hd (by decide), by decide⟩

private lemma residues3 {m : ℕ} (hm : 0 < m) (hd : 7 ∣ m) :
    ∀ c, c < 3 → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % 3 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, Finset.empty_subset _, by decide⟩
  · exact ⟨{1}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,7}, subset_of_dvd hm hd (by decide), by decide⟩

private lemma covM0 {b : ℕ} (hb : 1 ≤ b) : Cov (27 * (7 * 11 ^ b)) := by
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
  rw [← mul_assoc]
  exact cov11 j

private lemma base_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 2079 ∣ 27 * (7 ^ a * 11 ^ b) := by
  exact Nat.mul_dvd_mul_left 27 (Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 ha) (Nat.pow_dvd_pow 11 hb))

private lemma cov7 {b : ℕ} (hb : 1 ≤ b) : ∀ k, Cov (27 * 11 ^ b * 7 ^ (k + 1))
  | 0 => by simpa [mul_assoc, mul_left_comm, mul_comm] using covM0 hb
  | k + 1 => by
    have hn : ¬ 7 ∣ 27 * 11 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 27) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (by decide) (by decide) (by decide) hn (by positivity)
      (pow_ge_self (by decide) (Nat.succ_pos k)) ?_ ?_ (cov7 hb k) ?_
    · rw [show 27 * 11 ^ b * 7 ^ (k + 1) = 27 * (7 ^ (k + 1) * 11 ^ b) by ring]
      exact base_dvd (Nat.succ_pos k) hb
    · exact sig_pair (by decide : Nat.Prime 3) (by decide : Nat.Prime 11) (by decide) 3 b
    · exact residues7 (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 27) _)

private lemma cov3 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ k, Cov (7 ^ a * 11 ^ b * 3 ^ (3 + k))
  | 0 => by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a-1, by omega⟩
    rw [show 7 ^ (j+1) * 11 ^ b * 3 ^ (3+0) = 27 * 11 ^ b * 7 ^ (j+1) by ring]
    exact cov7 hb j
  | k + 1 => by
    have hn : ¬ 3 ∣ 7 ^ a * 11 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h with h | h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (k := 3 + k) (by decide) (by decide) (by decide) hn (by positivity) ?_ ?_
      (sig_pair (by decide) (by decide) (by decide) _ _) (cov3 ha hb k) ?_
    · exact (by decide : 7 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [show 7 ^ a * 11 ^ b * 3 ^ (3 + k) = 27 * (7 ^ a * 11 ^ b) * 3 ^ k by ring]
      exact dvd_mul_of_dvd_left (base_dvd ha hb) _
    · exact residues3 (by positivity) (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 7 ha) _)



private theorem near0 : Good 4 2387 122880 53 NB :=
  (chkN_sound [] sk_nil 4 2387 122880 53 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 4 2293907 118210560 53 NB :=
  (chkN_sound [] sk_nil 4 2293907 118210560 53 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 4 288827 14991360 53 NB :=
  (chkN_sound [] sk_nil 4 288827 14991360 53 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 4 277562747 14421688320 53 NB :=
  (chkN_sound [] sk_nil 4 277562747 14421688320 53 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 4 3177097 164915200 53 NB :=
  (chkN_sound [] sk_nil 4 3177097 164915200 53 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 4 98490007 5117524800 53 NB :=
  (chkN_sound [] sk_nil 4 98490007 5117524800 53 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 4 3053190217 158648422400 53 NB :=
  (chkN_sound [] sk_nil 4 3053190217 158648422400 53 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 4 384428737 19954862080 53 NB :=
  (chkN_sound [] sk_nil 4 384428737 19954862080 53 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 3 1756934641 94001664000 81 NB :=
  (chkN_sound [] sk_nil 3 1756934641 94001664000 81 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 3 2290686937 122202163200 105 NB :=
  (chkN_sound [] sk_nil 3 2290686937 122202163200 105 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 4 22239679 1175020800 53 NB :=
  (good_split (chkN_sound [(3, 1756934641, 94001664000, 81), (3, 2290686937, 122202163200, 105)] (sk_cons near8 (sk_cons near9 sk_nil)) 4 22239679 1175020800 53 141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 22239679 1175020800 141 NB (by decide +kernel) rfl (by decide)))

private theorem near11 : Good 2 619085159 33423360000 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 619085159 33423360000 81 921 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 619085159 33423360000 921 1761 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 619085159 33423360000 1761 2601 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 619085159 33423360000 2601 3441 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 619085159 33423360000 3441 4281 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 619085159 33423360000 4281 5121 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 619085159 33423360000 5121 5961 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 619085159 33423360000 5961 6801 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 619085159 33423360000 6801 7641 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 619085159 33423360000 7641 8481 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 619085159 33423360000 8481 NB (by decide +kernel) rfl (by decide))))))))))))

private theorem near12 : Good 2 807161663 43450368000 105 NB :=
  (chkN_sound [] sk_nil 2 807161663 43450368000 105 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 1183314671 63504384000 153 NB :=
  (chkN_sound [] sk_nil 2 1183314671 63504384000 153 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 1277352923 68517888000 165 NB :=
  (chkN_sound [] sk_nil 2 1277352923 68517888000 165 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 3 7836521 417792000 69 NB :=
  (good_split (chkN_sound [(2, 619085159, 33423360000, 81), (2, 807161663, 43450368000, 105), (2, 1183314671, 63504384000, 153), (2, 1277352923, 68517888000, 165)] (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 sk_nil)))) 3 7836521 417792000 69 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7836521 417792000 165 NB (by decide +kernel) rfl (by decide)))

private theorem near16 : Good 2 674525621 36372480000 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 674525621 36372480000 81 921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 674525621 36372480000 921 NB (by decide +kernel) rfl (by decide)))

private theorem near17 : Good 3 8538299 454656000 75 NB :=
  (good_split (chkN_sound [(2, 674525621, 36372480000, 81)] (sk_cons near16 sk_nil) 3 8538299 454656000 75 135 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8538299 454656000 135 NB (by decide +kernel) rfl (by decide)))

private theorem near18 : Good 2 1561573013 83558400000 171 NB :=
  (chkN_sound [] sk_nil 2 1561573013 83558400000 171 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 3 9240077 491520000 81 NB :=
  (good_split (chkN_sound [(2, 1561573013, 83558400000, 171)] (sk_cons near18 sk_nil) 3 9240077 491520000 81 185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9240077 491520000 185 NB (by decide +kernel) rfl (by decide)))

private theorem near20 : Good 3 12047189 638976000 105 NB :=
  (chkN_sound [] sk_nil 3 12047189 638976000 105 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 3 14152523 749568000 123 NB :=
  (chkN_sound [] sk_nil 3 14152523 749568000 123 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 4 116963 6144000 53 NB :=
  (chkN_sound [(3, 7836521, 417792000, 69), (3, 8538299, 454656000, 75), (3, 9240077, 491520000, 81), (3, 12047189, 638976000, 105), (3, 14152523, 749568000, 123)] (sk_cons near15 (sk_cons near17 (sk_cons near19 (sk_cons near20 (sk_cons near21 sk_nil))))) 4 116963 6144000 53 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 4 112401443 5910528000 53 NB :=
  (chkN_sound [] sk_nil 4 112401443 5910528000 53 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 3 948219041 50970624000 69 NB :=
  (chkN_sound [] sk_nil 3 948219041 50970624000 69 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 3 1033134179 55468032000 75 NB :=
  (chkN_sound [] sk_nil 3 1033134179 55468032000 75 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 3 1797370421 95944704000 129 NB :=
  (chkN_sound [] sk_nil 3 1797370421 95944704000 129 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 3 2137030973 113934336000 153 NB :=
  (chkN_sound [] sk_nil 3 2137030973 113934336000 153 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 3 2221946111 118431744000 159 NB :=
  (chkN_sound [] sk_nil 3 2221946111 118431744000 159 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 3 2306861249 122929152000 165 NB :=
  (chkN_sound [] sk_nil 3 2306861249 122929152000 165 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 4 14152523 749568000 53 NB :=
  (good_split (chkN_sound [(3, 948219041, 50970624000, 69), (3, 1033134179, 55468032000, 75), (3, 1797370421, 95944704000, 129), (3, 2137030973, 113934336000, 153), (3, 2221946111, 118431744000, 159), (3, 2306861249, 122929152000, 165)] (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 sk_nil)))))) 4 14152523 749568000 53 177 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 14152523 749568000 177 NB (by decide +kernel) rfl (by decide)))

private theorem near31 : Good 4 155677753 8245760000 53 NB :=
  (chkN_sound [] sk_nil 4 155677753 8245760000 53 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 3 54855647 2925588480 69 NB :=
  (chkN_sound [] sk_nil 3 54855647 2925588480 69 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 3 84330323 4474429440 105 NB :=
  (chkN_sound [] sk_nil 3 84330323 4474429440 105 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 3 103980107 5506990080 129 NB :=
  (chkN_sound [] sk_nil 3 103980107 5506990080 129 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 4 818741 43023360 53 NB :=
  (good_split (chkN_sound [(3, 54855647, 2925588480, 69), (3, 84330323, 4474429440, 105), (3, 103980107, 5506990080, 129)] (sk_cons near32 (sk_cons near33 (sk_cons near34 sk_nil))) 4 818741 43023360 53 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 818741 43023360 133 NB (by decide +kernel) rfl (by decide)))

private theorem near36 : Good 4 786810101 41388472320 53 NB :=
  (chkN_sound [] sk_nil 4 786810101 41388472320 53 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 3 6637533287 356921794560 69 NB :=
  (chkN_sound [] sk_nil 3 6637533287 356921794560 69 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 4 99067661 5248849920 53 NB :=
  (chkN_sound [(3, 6637533287, 356921794560, 69)] (sk_cons near37 sk_nil) 4 99067661 5248849920 53 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 4 1089744271 57740934400 53 NB :=
  (chkN_sound [] sk_nil 4 1089744271 57740934400 53 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 4 40118309 2108267520 53 NB :=
  (chkN_sound [] sk_nil 4 40118309 2108267520 53 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 4 280828163 14757888000 53 NB :=
  (chkN_sound [] sk_nil 4 280828163 14757888000 53 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 3 4318083 228323328 69 NB :=
  (chkN_sound [] sk_nil 3 4318083 228323328 69 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 4 64449 3357696 53 NB :=
  (chkN_sound [(3, 4318083, 228323328, 69)] (sk_cons near42 sk_nil) 4 64449 3357696 53 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 4 61935489 3230103552 53 NB :=
  (chkN_sound [] sk_nil 4 61935489 3230103552 53 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 4 7798329 409638912 53 NB :=
  (chkN_sound [] sk_nil 4 7798329 409638912 53 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 4 85781619 4506307840 53 NB :=
  (chkN_sound [] sk_nil 4 85781619 4506307840 53 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 4 2659230189 139836365160 53 NB :=
  (chkN_sound [] sk_nil 4 2659230189 139836365160 53 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 4 600471333 32107443360 53 NB :=
  (chkN_sound [] sk_nil 4 600471333 32107443360 53 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 3 211586067 11416166400 69 NB :=
  (good_split (chkN_sound [] sk_nil 3 211586067 11416166400 69 909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 211586067 11416166400 909 1749 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 211586067 11416166400 1749 2589 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 211586067 11416166400 2589 3429 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 211586067 11416166400 3429 NB (by decide +kernel) rfl (by decide))))))

private theorem near50 : Good 3 230534073 12423475200 75 NB :=
  (good_split (chkN_sound [] sk_nil 3 230534073 12423475200 75 915 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 230534073 12423475200 915 NB (by decide +kernel) rfl (by decide)))

private theorem near51 : Good 3 249482079 13430784000 81 NB :=
  (good_split (chkN_sound [] sk_nil 3 249482079 13430784000 81 921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 249482079 13430784000 921 NB (by decide +kernel) rfl (by decide)))

private theorem near52 : Good 3 401066127 21489254400 129 NB :=
  (chkN_sound [] sk_nil 3 401066127 21489254400 129 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 3 476858151 25518489600 153 NB :=
  (chkN_sound [] sk_nil 3 476858151 25518489600 153 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 3 495806157 26525798400 159 NB :=
  (chkN_sound [] sk_nil 3 495806157 26525798400 159 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 3 514754163 27533107200 165 NB :=
  (chkN_sound [] sk_nil 3 514754163 27533107200 165 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 3 533702169 28540416000 171 NB :=
  (chkN_sound [] sk_nil 3 533702169 28540416000 171 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 3 590546187 31562342400 189 NB :=
  (chkN_sound [] sk_nil 3 590546187 31562342400 189 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 3 609494193 32569651200 195 NB :=
  (chkN_sound [] sk_nil 3 609494193 32569651200 195 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 4 3158001 167884800 53 NB :=
  (good_split (chkN_sound [(3, 211586067, 11416166400, 69), (3, 230534073, 12423475200, 75), (3, 249482079, 13430784000, 81), (3, 401066127, 21489254400, 129), (3, 476858151, 25518489600, 153), (3, 495806157, 26525798400, 159), (3, 514754163, 27533107200, 165), (3, 533702169, 28540416000, 171), (3, 590546187, 31562342400, 189), (3, 609494193, 32569651200, 195)] (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 sk_nil)))))))))) 4 3158001 167884800 53 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3158001 167884800 195 NB (by decide +kernel) rfl (by decide)))

private theorem near60 : Good 4 382118121 20481945600 53 NB :=
  (chkN_sound [] sk_nil 4 382118121 20481945600 53 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 3 1481102469 79941705216 69 NB :=
  (good_split (chkN_sound [] sk_nil 3 1481102469 79941705216 69 909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 1481102469 79941705216 909 1749 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 1481102469 79941705216 1749 2589 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1481102469 79941705216 2589 NB (by decide +kernel) rfl (by decide)))))

private theorem near62 : Good 3 1613738511 86995385088 75 NB :=
  (good_split (chkN_sound [] sk_nil 3 1613738511 86995385088 75 915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 1613738511 86995385088 915 1755 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1613738511 86995385088 1755 NB (by decide +kernel) rfl (by decide))))

private theorem near63 : Good 3 1746374553 94049064960 81 NB :=
  (good_split (chkN_sound [] sk_nil 3 1746374553 94049064960 81 921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1746374553 94049064960 921 NB (by decide +kernel) rfl (by decide)))

private theorem near64 : Good 3 2276918721 122263784448 105 NB :=
  (chkN_sound [] sk_nil 3 2276918721 122263784448 105 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 4 22106007 1175613312 53 NB :=
  (chkN_sound [(3, 1481102469, 79941705216, 69), (3, 1613738511, 86995385088, 75), (3, 1746374553, 94049064960, 81), (3, 2276918721, 122263784448, 105)] (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 sk_nil)))) 4 22106007 1175613312 53 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 4 1083194343 57608409984 53 NB :=
  (chkN_sound [] sk_nil 4 1083194343 57608409984 53 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 3 12954249 685178880 69 NB :=
  (chkN_sound [] sk_nil 3 12954249 685178880 69 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 4 193347 10076160 53 NB :=
  (chkN_sound [(3, 12954249, 685178880, 69)] (sk_cons near67 sk_nil) 4 193347 10076160 53 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 4 185806467 9693265920 53 NB :=
  (chkN_sound [] sk_nil 4 185806467 9693265920 53 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 4 23394987 1229291520 53 NB :=
  (chkN_sound [] sk_nil 4 23394987 1229291520 53 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 4 257344857 13523046400 53 NB :=
  (chkN_sound [] sk_nil 4 257344857 13523046400 53 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 4 1801413999 96351705600 53 NB :=
  (chkN_sound [] sk_nil 4 1801413999 96351705600 53 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 3 634758201 34258944000 69 NB :=
  (good_split (chkN_sound [] sk_nil 3 634758201 34258944000 69 909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 634758201 34258944000 909 1749 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 634758201 34258944000 1749 2589 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 634758201 34258944000 2589 3429 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 634758201 34258944000 3429 NB (by decide +kernel) rfl (by decide))))))

private theorem near74 : Good 3 691602219 37281792000 75 NB :=
  (good_split (chkN_sound [] sk_nil 3 691602219 37281792000 75 915 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 691602219 37281792000 915 NB (by decide +kernel) rfl (by decide)))

private theorem near75 : Good 3 748446237 40304640000 81 NB :=
  (good_split (chkN_sound [] sk_nil 3 748446237 40304640000 81 921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 748446237 40304640000 921 NB (by decide +kernel) rfl (by decide)))

private theorem near76 : Good 3 975822309 52396032000 105 NB :=
  (chkN_sound [] sk_nil 3 975822309 52396032000 105 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 3 1430574453 76578816000 153 NB :=
  (chkN_sound [] sk_nil 3 1430574453 76578816000 153 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 3 1487418471 79601664000 159 NB :=
  (chkN_sound [] sk_nil 3 1487418471 79601664000 159 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 3 1544262489 82624512000 165 NB :=
  (chkN_sound [] sk_nil 3 1544262489 82624512000 165 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 4 9474003 503808000 53 NB :=
  (good_split (chkN_sound [(3, 634758201, 34258944000, 69), (3, 691602219, 37281792000, 75), (3, 748446237, 40304640000, 81), (3, 975822309, 52396032000, 105), (3, 1430574453, 76578816000, 153), (3, 1487418471, 79601664000, 159), (3, 1544262489, 82624512000, 165)] (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 sk_nil))))))) 4 9474003 503808000 53 173 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 9474003 503808000 173 NB (by decide +kernel) rfl (by decide)))

private theorem near81 : Good 4 1146354363 61464576000 53 NB :=
  (chkN_sound [] sk_nil 4 1146354363 61464576000 53 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 3 4841215533 261065748480 75 NB :=
  (good_split (chkN_sound [] sk_nil 3 4841215533 261065748480 75 915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 4841215533 261065748480 915 1755 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4841215533 261065748480 1755 NB (by decide +kernel) rfl (by decide))))

private theorem near83 : Good 3 5239123659 282233241600 81 NB :=
  (good_split (chkN_sound [] sk_nil 3 5239123659 282233241600 81 921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5239123659 282233241600 921 NB (by decide +kernel) rfl (by decide)))

private theorem near84 : Good 4 66318021 3527915520 53 NB :=
  (chkN_sound [(3, 4841215533, 261065748480, 75), (3, 5239123659, 282233241600, 81)] (sk_cons near82 (sk_cons near83 sk_nil)) 4 66318021 3527915520 53 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 4 3249583029 172877936640 53 NB :=
  (chkN_sound [] sk_nil 4 3249583029 172877936640 53 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 3 38862747 2055745536 69 NB :=
  (chkN_sound [] sk_nil 3 38862747 2055745536 69 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 4 580041 30231552 53 NB :=
  (chkN_sound [(3, 38862747, 2055745536, 69)] (sk_cons near86 sk_nil) 4 580041 30231552 53 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 4 557419401 29082753024 53 NB :=
  (chkN_sound [] sk_nil 4 557419401 29082753024 53 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 4 70184961 3688249344 53 NB :=
  (chkN_sound [] sk_nil 4 70184961 3688249344 53 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 4 772034571 40573262080 53 NB :=
  (chkN_sound [] sk_nil 4 772034571 40573262080 53 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 3 1904274603 102787276800 69 NB :=
  (good_split (chkN_sound [] sk_nil 3 1904274603 102787276800 69 909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 1904274603 102787276800 909 1749 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 1904274603 102787276800 1749 2589 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1904274603 102787276800 2589 NB (by decide +kernel) rfl (by decide)))))

private theorem near92 : Good 3 2074806657 111856742400 75 NB :=
  (good_split (chkN_sound [] sk_nil 3 2074806657 111856742400 75 915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 2074806657 111856742400 915 1755 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2074806657 111856742400 1755 NB (by decide +kernel) rfl (by decide))))

private theorem near93 : Good 3 2245338711 120926208000 81 NB :=
  (good_split (chkN_sound [] sk_nil 3 2245338711 120926208000 81 921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2245338711 120926208000 921 NB (by decide +kernel) rfl (by decide)))

private theorem near94 : Good 4 28422009 1511577600 53 NB :=
  (chkN_sound [(3, 1904274603, 102787276800, 69), (3, 2074806657, 111856742400, 75), (3, 2245338711, 120926208000, 81)] (sk_cons near91 (sk_cons near92 (sk_cons near93 sk_nil))) 4 28422009 1511577600 53 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 4 3439063089 184412467200 53 NB :=
  (chkN_sound [] sk_nil 4 3439063089 184412467200 53 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 4 198954063 10584822144 53 NB :=
  (chkN_sound [] sk_nil 4 198954063 10584822144 53 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 4 5220369 272096256 53 NB :=
  (chkN_sound [] sk_nil 4 5220369 272096256 53 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 4 631664649 33195743232 53 NB :=
  (chkN_sound [] sk_nil 4 631664649 33195743232 53 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 4 255798081 13604812800 53 NB :=
  (chkN_sound [] sk_nil 4 255798081 13604812800 53 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 4 1790586567 95267701632 53 NB :=
  (chkN_sound [] sk_nil 4 1790586567 95267701632 53 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 4 46983321 2448878592 53 NB :=
  (chkN_sound [] sk_nil 4 46983321 2448878592 53 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 4 2302182729 122443929600 53 NB :=
  (chkN_sound [] sk_nil 4 2302182729 122443929600 53 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 4 140949963 7346638848 53 NB :=
  (chkN_sound [] sk_nil 4 140949963 7346638848 53 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 4 1268549667 66119761920 53 NB :=
  (chkN_sound [] sk_nil 4 1268549667 66119761920 53 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 4 3805649001 198359288832 53 NB :=
  (chkN_sound [] sk_nil 4 3805649001 198359288832 53 NB (by decide +kernel) rfl (by decide))

private def U (j a b c : ℕ) := 3^j * 7^a * 11^b * 31^c
private def S (j a b c : ℕ) := sigmaPE 3 (3+j) * sigmaPE 7 a * sigmaPE 11 b * sigmaPE 31 c

private def exceptions : List (ℕ × ℕ) :=
  [(2387, 122880),
   (2293907, 118210560),
   (288827, 14991360),
   (277562747, 14421688320),
   (3177097, 164915200),
   (98490007, 5117524800),
   (3053190217, 158648422400),
   (384428737, 19954862080),
   (22239679, 1175020800),
   (116963, 6144000),
   (112401443, 5910528000),
   (14152523, 749568000),
   (155677753, 8245760000),
   (818741, 43023360),
   (786810101, 41388472320),
   (99067661, 5248849920),
   (1089744271, 57740934400),
   (40118309, 2108267520),
   (280828163, 14757888000),
   (64449, 3357696),
   (61935489, 3230103552),
   (7798329, 409638912),
   (85781619, 4506307840),
   (2659230189, 139836365160),
   (600471333, 32107443360),
   (3158001, 167884800),
   (382118121, 20481945600),
   (22106007, 1175613312),
   (1083194343, 57608409984),
   (193347, 10076160),
   (185806467, 9693265920),
   (23394987, 1229291520),
   (257344857, 13523046400),
   (1801413999, 96351705600),
   (9474003, 503808000),
   (1146354363, 61464576000),
   (66318021, 3527915520),
   (3249583029, 172877936640),
   (580041, 30231552),
   (557419401, 29082753024),
   (70184961, 3688249344),
   (772034571, 40573262080),
   (28422009, 1511577600),
   (3439063089, 184412467200),
   (198954063, 10584822144),
   (5220369, 272096256),
   (631664649, 33195743232),
   (255798081, 13604812800),
   (1790586567, 95267701632),
   (46983321, 2448878592),
   (2302182729, 122443929600),
   (140949963, 7346638848),
   (1268549667, 66119761920),
   (3805649001, 198359288832)]

private lemma exceptional (x : ℕ × ℕ) (h : x ∈ exceptions) : Good 4 x.1 x.2 53 NB := by
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact near0
  · exact near1
  · exact near2
  · exact near3
  · exact near4
  · exact near5
  · exact near6
  · exact near7
  · exact near10
  · exact near22
  · exact near23
  · exact near30
  · exact near31
  · exact near35
  · exact near36
  · exact near38
  · exact near39
  · exact near40
  · exact near41
  · exact near43
  · exact near44
  · exact near45
  · exact near46
  · exact near47
  · exact near48
  · exact near59
  · exact near60
  · exact near65
  · exact near66
  · exact near68
  · exact near69
  · exact near70
  · exact near71
  · exact near72
  · exact near80
  · exact near81
  · exact near84
  · exact near85
  · exact near87
  · exact near88
  · exact near89
  · exact near90
  · exact near94
  · exact near95
  · exact near96
  · exact near97
  · exact near98
  · exact near99
  · exact near100
  · exact near101
  · exact near102
  · exact near103
  · exact near104
  · exact near105

private def test (j a b c : ℕ) : Bool :=
  let u := U j a b c
  let s := S j a b c
  !(Nat.blt (27*u*(53*55*57*59)) NB) || !okB u s || exceptions.contains (u,s)

private def box (j : ℕ) : Bool :=
  (List.range 11).all fun a => (List.range 9).all fun b =>
    (List.range 7).all fun c => test j (a+1) (b+1) (c+1)

private lemma boxes (j : ℕ) (h : j < 20) : box j = true := by
  interval_cases j <;> decide +kernel

private lemma verified {j a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hn : 27 * U j a b c * (53*55*57*59) < NB) : Good 4 (U j a b c) (S j a b c) 53 NB := by
  have mono : ∀ f g h i, f ≤ j → g ≤ a → h ≤ b → i ≤ c →
      27 * U f g h i * (53*55*57*59) < NB := by
    intro f g h i hf hg hh hi
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 27 ?_)) hn
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 3) hf)
      (Nat.pow_le_pow_right (by decide : 0 < 7) hg))
      (Nat.pow_le_pow_right (by decide : 0 < 11) hh)) (Nat.pow_le_pow_right (by decide : 0 < 31) hi)
  have hj' : j < 20 := by
    by_contra! h
    exact (by decide : ¬27*U 20 1 1 1*(53*55*57*59) < NB) (mono _ _ _ _ h ha hb hc)
  have ha' : a < 12 := by
    by_contra! h
    exact (by decide : ¬27*U 0 12 1 1*(53*55*57*59) < NB) (mono _ _ _ _ (Nat.zero_le _) h hb hc)
  have hb' : b < 10 := by
    by_contra! h
    exact (by decide : ¬27*U 0 1 10 1*(53*55*57*59) < NB) (mono _ _ _ _ (Nat.zero_le _) ha h hc)
  have hc' : c < 8 := by
    by_contra! h
    exact (by decide : ¬27*U 0 1 1 8*(53*55*57*59) < NB) (mono _ _ _ _ (Nat.zero_le _) ha hb h)
  have h0 := List.all_eq_true.mp (boxes j hj') (a-1) (List.mem_range.mpr (by omega))
  have h1 := List.all_eq_true.mp h0 (b-1) (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h1 (c-1) (List.mem_range.mpr (by omega))
  have hh : Nat.blt (27 * U j a b c * (53*55*57*59)) NB = true := Nat.blt_eq.mpr hn
  have neg : ∀ x : Bool, (!x) = true ↔ x = false := by decide
  simp only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.sub_add_cancel hc, test,
    Bool.or_eq_true, neg, List.contains_iff_mem, hh, Bool.true_eq_false, false_or] at h3
  rcases h3 with h | h
  · exact good_of_okB h
  · exact exceptional _ h

private lemma no_prod {p m n : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hn : ¬ p ∣ n) : ¬ p ∣ m * n :=
  fun h => (hp.dvd_mul.mp h).elim hm hn

private lemma first_dvd {j a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 2079 ∣ 3^(3+j)*7^a*11^b := by
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 (by omega : 3 ≤ 3+j))
    (dvd_pow_self 7 (by omega))) (dvd_pow_self 11 (by omega))

private lemma entry {j a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Cov (27 * U j a b c) := by
  have h0 : Cov (3^(3+j)*7^a*11^b) := by
    rw [show 3^(3+j)*7^a*11^b = 7^a*11^b*3^(3+j) by ring]
    exact cov3 ha hb j
  have hd0 := first_dvd (j:=j) ha hb
  have nd1 : ¬ 31 ∣ 3^(3+j)*7^a*11^b := no_prod (by decide)
    (no_prod (by decide) (not_dvd_pow (by decide) (by decide) (by decide)) (not_dvd_pow (by decide) (by decide) (by decide)))
    (not_dvd_pow (by decide) (by decide) (by decide))
  have hl0 := propsum_mono hd0 (by positivity)
  rw [base_sum] at hl0
  have h1 := cov_qlift (by decide) (by decide) nd1 hd0 (by positivity) h0 (by omega) c
  rw [show 27 * U j a b c = 3^(3+j)*7^a*11^b*31^c by unfold U; ring]
  exact h1

private lemma seed_sum {j a b c : ℕ} : ∑ x ∈ (27 * U j a b c).divisors, x = S j a b c := by
  rw [show 27 * U j a b c = 3^(3+j)*7^a*11^b*31^c by unfold U; ring]
  rw [sig_mul_pow (by decide) (no_prod (by decide)
      (no_prod (by decide) (not_dvd_pow (by decide) (by decide) (by decide)) (not_dvd_pow (by decide) (by decide) (by decide)))
      (not_dvd_pow (by decide) (by decide) (by decide))),
    sig_mul_pow (by decide) (no_prod (by decide)
      (not_dvd_pow (by decide) (by decide) (by decide)) (not_dvd_pow (by decide) (by decide) (by decide))),
    sig_mul_pow (by decide) (not_dvd_pow (by decide) (by decide) (by decide)),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma seed_nd {j a b c : ℕ} (q : ℕ) (hq : q.Prime) (hl : 53 ≤ q) : ¬q ∣ 27 * U j a b c := by
  rw [show 27 * U j a b c = 3^(3+j)*7^a*11^b*31^c by unfold U; ring]
  exact no_prod hq (no_prod hq
    (no_prod hq (not_dvd_pow hq (by decide) (by omega)) (not_dvd_pow hq (by decide) (by omega)))
    (not_dvd_pow hq (by decide) (by omega))) (not_dvd_pow hq (by decide) (by omega))

private lemma seed_bound {j a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    2387 ≤ U j a b c := by
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.zero_le j))
    (Nat.pow_le_pow_right (by decide : 0 < 7) ha))
    (Nat.pow_le_pow_right (by decide : 0 < 11) hb)) (Nat.pow_le_pow_right (by decide : 0 < 31) hc)

private lemma large_prop {M : ℕ} (hd : 2079 ∣ M) (hp : 0 < M) :
    4 * M ≤ 5 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨a,rfl⟩ := hd
  have ha : 0 < a := by omega
  have hsub : (2079 : ℕ).properDivisors.image (· * a) ⊆ (2079*a).properDivisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    have hh := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hh.1 (dvd_refl a), Nat.mul_lt_mul_of_pos_right hh.2 ha⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [Finset.sum_image (fun d _ e _ h => Nat.eq_of_mul_eq_mul_right ha h), ← Finset.sum_mul, base_sum] at hle
  omega

private lemma seed_size {j a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    U j a b c = 2387 ∨ U j a b c = 7161 ∨ 11935 ≤ U j a b c := by
  have hw : 2387 ∣ U j a b c := by
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (one_dvd (3^j)) (dvd_pow_self 7 (by omega))) (dvd_pow_self 11 (by omega))) (dvd_pow_self 31 (by omega))
  have h3 : Odd (3^j) := (by decide : Odd (3 : ℕ)).pow
  have h7 : Odd (7^a) := (by decide : Odd (7 : ℕ)).pow
  have h11 : Odd (11^b) := (by decide : Odd (11 : ℕ)).pow
  have h23 : Odd (31^c) := (by decide : Odd (31 : ℕ)).pow
  have hod : Odd (U j a b c) := (((h3.mul h7).mul h11).mul h23)
  obtain ⟨t,h⟩ := hw
  rw [h, Nat.odd_iff] at hod
  rw [h]
  by_cases ht : 5 ≤ t
  · exact Or.inr (Or.inr (Nat.mul_le_mul_left 2387 ht))
  interval_cases t <;> revert hod <;> decide


private lemma times_prime {s q b : ℕ} (hq : q.Prime) (hl : 53 ≤ q)
    (hb : b = 6 ∨ b = 12) (hs : s % 18 = 0 ∨ s % 18 = b) :
    s * sigmaPE q 1 % 18 = 0 ∨ s * sigmaPE q 1 % 18 = 18-b := by
  have h3 : ¬ 3 ∣ q := by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h | h <;> omega
  have hq1 : sigmaPE q 1 = 1 + q := by
    change 1 + q^1 = 1 + q
    rw [pow_one]
  rw [hq1, Nat.mul_mod s (1 + q) 18]
  rcases hs with h | h <;> rw [h]
  · simp
  rcases hb with rfl | rfl <;> omega

private lemma final_estimate {m s q e : ℕ} (hm : 1000000 ≤ m) (hq : q.Prime)
    (he : 1 ≤ e) (hs : s + 12 ≤ 2*m ∨ 61400000000 ≤ m) (hn : m*q^e < NB)
    (ha : 2 * (m * q^e) < s * sigmaPE q e) : 5 * (3*q+92) ≤ 4*m := by
  rcases hs with hs | hs
  · have hmul := sigmaPE_mul_sub_lt hq.pos e
    have hleft := Nat.mul_lt_mul_of_pos_right ha (show 0 < q - 1 by have := hq.two_le; omega)
    have hright := Nat.mul_le_mul_left s hmul.le
    have hc : q^e * (2*m * (q-1)) < q^e * (s*q) := by
      calc
        _ = 2 * (m * q^e) * (q-1) := by ring
        _ < s * sigmaPE q e * (q-1) := hleft
        _ = s * (sigmaPE q e * (q-1)) := by ring
        _ ≤ s * (q * q^e) := hright
        _ = _ := by ring
    have h := Nat.lt_of_mul_lt_mul_left hc
    rw [Nat.mul_sub, mul_one] at h
    have hu := Nat.mul_le_mul_right q hs
    rw [Nat.add_mul] at hu
    omega
  · by_contra! hf
    have hq' : 16300000000 ≤ q^e := le_trans (by omega : 16300000000 ≤ q) (pow_ge_self hq.pos he)
    have := Nat.mul_le_mul hs hq'
    unfold NB at hn
    omega

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hcase : u0 = 2387 ∨ u0 = 7161 ∨ 11935 ≤ u0) (hu0 : 2387 ≤ u0) (hS0 : ∑ d ∈ (27 * u0).divisors, d = S0)
    (hcov0 : Cov (27 * u0)) (h2079 : 2079 ∣ 27 * u0)
    (nd0 : ∀ q, q.Prime → 53 ≤ q → ¬ q ∣ 27 * u0)
    (hroot : Good 4 u0 S0 53 NB)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 53 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 27 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 27 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 2387 * 53 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans hlo g1)
  have hb2 : 2387 * 53 * 55 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 2387 * 53 * 55 * 57 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 2387 * 53 * 55 * 57 * 59 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 27 * u0 ∣ 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 27 * u0 ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 27 * (u0 * q1 ^ e1) ∈
      (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 27 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 27 * u0) (by omega)
  have hP1 := propsum (N := 27 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 27 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
    intro T hT hs
    exact hW.2 (pseudoperfect_of_complement (by omega) (by rw [hS4]; exact hAb) hT (by rw [hS4]; exact hs))
  have hq1N : q1 < NB := by
    have : q1 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
      calc q1 ≤ u0 * q1 ^ e1 := le_trans g1 (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := Nat.le_mul_of_pos_right _ (by omega)
    omega
  by_cases hDs : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2079 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have h1 : q1 < 12000 := by
    by_contra! h
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul hu0 (le_trans h g1)) (le_trans (by omega : 12000 ≤ q2) g2)
    have h3 := Nat.mul_le_mul h2 (le_trans (by omega : 12000 ≤ q3) g3)
    have := Nat.mul_le_mul h3 (le_trans (by omega : 12000 ≤ q4) g4)
    unfold NB at hn
    omega
  have h2 : q2 < 100000 := by
    by_contra! h
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul hb1 (le_trans h g2)) (le_trans (by omega : 100000 ≤ q3) g3)
    have := Nat.mul_le_mul h3 (le_trans (by omega : 100000 ≤ q4) g4)
    unfold NB at hn
    omega
  have h3 : q3 < 2400000 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul hb2 (le_trans h g3)) (le_trans (by omega : 2400000 ≤ q4) g4)
    unfold NB at hn
    omega
  have h4 : 5 * (3*q4 + 92) ≤ 4 * (27 * (u0*q1^e1*q2^e2*q3^e3)) := by
    refine final_estimate (by omega) hq4 he4 ?_ (by rwa [mul_assoc 27]) (by rw [mul_assoc 27]; exact hAb)
    by_cases hlarge : 61400000000 ≤ 27 * (u0*q1^e1*q2^e2*q3^e3)
    · exact Or.inr hlarge
    left
    have h59 : 59 ≤ q2 := by
      have : 55 ≤ q2 := by omega
      by_contra! h
      interval_cases q2 <;> norm_num at hq2
    have hs : S0 % 18 = 0 ∨ S0 % 18 = 12 := by
      rcases hcase with hu | hu | hu
      · have h : S0 = 122880 := by
          rw [← hS0, hu]
          exact seed_sum (j:=0) (a:=1) (b:=1) (c:=1)
        rw [h]; decide
      · have h : S0 = 371712 := by
          rw [← hS0, hu]
          exact seed_sum (j:=1) (a:=1) (b:=1) (c:=1)
        rw [h]; decide
      · have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu (le_trans hlo g1))
          (le_trans h59 g2)) (le_trans (by omega : 61 ≤ q3) g3)
        omega
    have ht : ∀ q e : ℕ, 53 ≤ q → 1 ≤ e → q^e < 2809 → e = 1 := by
      intro q e hq he hp
      by_contra! hh
      have := (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 2 ≤ e))
      omega
    have h1' : e1 = 1 := by
      refine ht q1 e1 hlo he1 ?_
      by_contra! h
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu0 h) (le_trans h59 g2))
        (le_trans (by omega : 61 ≤ q3) g3)
      omega
    have h2' : e2 = 1 := by
      refine ht q2 e2 (by omega) he2 ?_
      by_contra! h
      have := Nat.mul_le_mul (Nat.mul_le_mul hb1 h) (le_trans (by omega : 61 ≤ q3) g3)
      omega
    have h3' : e3 = 1 := by
      refine ht q3 e3 (by omega) he3 ?_
      by_contra! h
      have := Nat.mul_le_mul hb2 h
      omega
    rw [h1', h2', h3'] at hd3 ⊢
    have ht1 := times_prime hq1 hlo (Or.inr rfl) hs
    have ht2 := times_prime hq2 (by omega) (Or.inl rfl) ht1
    have ht3 := times_prime hq3 (by omega) (Or.inr rfl) ht2
    omega
  have hL1 : 2079 ∣ 27 * u0 := h2079
  have hL2 : 2079 ∣ 27 * (u0*q1^e1) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hL1 _
  have hL3 : 2079 ∣ 27 * (u0*q1^e1*q2^e2) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hL2 _
  have hL4 : 2079 ∣ 27 * (u0*q1^e1*q2^e2*q3^e3) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hL3 _
  have low {M q : ℕ} (hd : 2079 ∣ M) (hm : 0 < M) (hq : 5 * (3*q + 92) ≤ 4*M) :
      3*q + 92 ≤ ∑ d ∈ M.properDivisors, d := by
    have := large_prop hd hm
    omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) hL1 (by omega) hcov0
    (low hL1 (by omega) (by omega)) e1
  rw [mul_assoc] at cov1
  have cov2 := cov_qlift hq2 (by omega) nd2 hL2 (by omega) cov1
    (low hL2 (by omega) (by omega)) e2
  rw [mul_assoc] at cov2
  have cov3 := cov_qlift hq3 (by omega) nd3 hL3 (by omega) cov2
    (low hL3 (by omega) (by omega)) e3
  rw [mul_assoc] at cov3
  have cov4 := cov_qlift hq4 (by omega) nd4 hL4 (by omega) cov3
    (low hL4 (by omega) h4) e4
  rw [mul_assoc] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs


end Eleven

open Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro _ xs ys ⟨hxs,hys,hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', ex⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p', c⟩, xs4, hp, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨_, rfl, he, _⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  rcases h11 with ⟨_, rfl, hb, _⟩
  rcases hp with ⟨_, rfl, hc, _⟩
  change 3 ≤ ex at he
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  change 1 ≤ a at ha
  change 1 ≤ b at hb
  change 1 ≤ c at hc
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hlo, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 27 * (U j a b c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; unfold U; ring
  rw [hn_eq] at hn hW hdef
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have hlo' : 53 ≤ q1 := hlo
  have hsz : 27 * U j a b c * (53*55*57*59) < NB := by
    have hw := Nat.mul_le_mul_left (27 * U j a b c) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_trans hlo' g1) (le_trans (by omega : 55 ≤ q2) g2)) (le_trans (by omega : 57 ≤ q3) g3))
      (le_trans (by omega : 59 ≤ q4) g4))
    exact lt_of_le_of_lt hw (by simpa only [mul_assoc,NB] using hn)
  have hdv : 2079 ∣ 27 * U j a b c := by
    rw [show 27 * U j a b c = 3^(3+j)*7^a*11^b*31^c by unfold U; ring]
    exact dvd_mul_of_dvd_left (first_dvd (by omega) hb) _
  exact core_gen (seed_size (j:=j) ha hb hc) (seed_bound (j:=j) ha hb hc) seed_sum (entry (by omega) hb) hdv seed_nd
    (verified ha hb hc hsz) hq1 hq2 hq3 hq4 hlo' h12 h23 h34 he1 he2 he3 he4 hn hW hdef
