import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-
Invoke the assumption at a=4. For the remaining exponents of 7, use
7/6 and the bounds from 31,37,41,43,47 to force the first free prime p
below 31. Starting from 3^8·7^2·p, lift an interval with margin 46 first
through p, then through 7 using residues from 1,3,9. The size constraint
leaves 119 pairs (a,b) to check for the four further lifts and the ten
exceptional excesses below 46. All checks are reduced by the kernel.

Adapted from S105 by @adammcarter, PR #242664, with first-prime splitting,
common exceptional excesses and a gcd divisibility filter.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace FivePrimes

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

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2, 5, 6, 14, 15, 18, 23, 26, 42, 45]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (6561 * u) + D ∧ 6561 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (6561 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (6561 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (6561 * (u * T)) + D ∧ 6561 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (6561 * (u * q ^ e * T)) + D := hW
        _ = 2 * (6561 * (u * (q ^ e * T))) + D := by ring
    · calc 6561 * (u * (q ^ e * T)) = 6561 * (u * q ^ e * T) := by ring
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
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (6561 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 6561 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (6561 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (6561 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (6561 * u) * (q - 1) ^ ys.length)
          = 2 * (6561 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 6561 * u * q ^ ys.length ≤ 6561 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 6561 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (6561 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (6561 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (6561 * (u * T)) := by
    rw [show 2 * (6561 * (u * T)) = 2 * (6561 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (6561 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (6561 * u))) 0) && Nat.blt s (2 * (6561 * u))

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
  let m := 6561 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (6561 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (6561 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (6561 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (6561 * u)) ∣ D)
    (hlt : s < 2 * (6561 * u)) : okB u s = true := by
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  exact ⟨List.any_eq_true.mpr ⟨D,hD,by simp only [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd⟩, hlt⟩

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 13 → q % p ≠ 0 := by
    intro p hp hp13 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  have h11 := hne 11 (by norm_num) (by norm_num)
  have h13 := hne 13 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7, beqF h11, beqF h13]; rfl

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
    have heq' : s * sigmaPE q e = 2 * (6561 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 6561 * u * q ^ e < NB := by
      calc 6561 * u * q ^ e = 6561 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (6561 * u) - s) - 1) / (2 * (6561 * u) - s)) = true then
        (s - D + (2 * (6561 * u) - s) - 1) / (2 * (6561 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (6561 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (6561 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 6561 * (u * q ^ j * T) := by
          have hp : 0 < 6561 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 6561 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 6561 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 6561 * u * q ^ j * q ^ k' ≤ 6561 * (u * q ^ e * T) := by
        calc 6561 * u * q ^ j * q ^ k' ≤ 6561 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 6561 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : 0 < u)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h17, h => by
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
        rw [if_pos (wheelB_of hq h17)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq hu (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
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
    ∀ (k u s lo hi : ℕ), chkN sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd h17 h D hD ys hlen hhd hsol
    intro q u' s' hq hq17 hn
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
  rw [okB_of hD (sol_filter hsol) hdef] at h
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq17 : 17 ≤ q) (hnd : ¬ q ∣ M) (h3 : 3 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 50 * q + 46 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq17 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (4 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q * 3) (by omega) (by omega)
      refine ⟨T, hT.trans (Nat.properDivisors_subset_divisors), by omega, ?_⟩
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    · intro t ht1 ht2
      obtain ⟨T, hT, hs⟩ := hcov t ht1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨q ^ (k + 1), rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')), hs⟩
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3' := three_le_prop h3 hM
      nlinarith


private lemma sig321489 : ∑ d ∈ Nat.divisors 321489, d = 560937 := by
  rw [show (321489 : ℕ) = 3 ^ 8 * 7 ^ 2 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 321489 % d = 0 ∧ d < 321489) {N : ℕ}
    (hN : 321489 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (321489 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 321489 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
    (ht0 : 0 < t) (hD : t ∉ Ds) : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp [Ds] at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9, 27}, small_sub (by decide) hN hN0, by decide⟩

private lemma sub321489 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 321489) : R ⊆ Nat.divisors 321489 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [1821771, 780759, 607257, 321489, 260253, 202419, 111537, 107163, 86751, 67473, 45927, 37179, 35721, 28917, 22491, 15309, 12393, 11907, 9639, 7497, 6561, 5103, 4131, 3969, 3213, 2499, 2187, 1701, 1377, 1323, 1071, 833, 729, 567, 459, 441, 357, 243, 189, 153, 147, 119, 81, 63, 51, 49, 27, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (5465313 % d) 0 && Nat.blt d 5465313) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 46 && Nat.ble 4631507 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 46 ≤ t → t ≤ 4631507 → ∃ T ⊆ (5465313 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (5465313 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (5465313 : ℕ).properDivisors, d = 4631553 := by
  have h := propsum (N := 321489 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig321489,
    show sigmaPE 17 1 = 18 by rfl, show 321489 * 17 ^ 1 = 5465313 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 560937 * 18 = 4631553 + 5465313))

private lemma cov_base17 : Cov 5465313 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 321489, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub321489 (by decide), by decide⟩
  · exact ⟨{1}, sub321489 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub321489 (by decide), by decide⟩
  · exact ⟨{3}, sub321489 (by decide), by decide⟩
  · exact ⟨{21}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub321489 (by decide), by decide⟩
  · exact ⟨{27, 81}, sub321489 (by decide), by decide⟩
  · exact ⟨{7}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub321489 (by decide), by decide⟩
  · exact ⟨{9}, sub321489 (by decide), by decide⟩
  · exact ⟨{27}, sub321489 (by decide), by decide⟩
  · exact ⟨{147}, sub321489 (by decide), by decide⟩
  · exact ⟨{63}, sub321489 (by decide), by decide⟩
  · exact ⟨{81}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub321489 (by decide), by decide⟩
  · exact ⟨{49}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub321489 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (321489 * 17 ^ (k + 1))
  | 0 => by
    rw [show 321489 * 17 ^ (0 + 1) = 5465313 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 5465313) (N := 321489 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig321489]
      omega

private def baseL19 : List ℕ := [2036097, 872613, 678699, 321489, 290871, 226233, 124659, 107163, 96957, 75411, 45927, 41553, 35721, 32319, 25137, 15309, 13851, 11907, 10773, 8379, 6561, 5103, 4617, 3969, 3591, 2793, 2187, 1701, 1539, 1323, 1197, 931, 729, 567, 513, 441, 399, 243, 189, 171, 147, 133, 81, 63, 57, 49, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (6108291 % d) 0 && Nat.blt d 6108291) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 5110403 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 5110403 → ∃ T ⊆ (6108291 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (6108291 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (6108291 : ℕ).properDivisors, d = 5110449 := by
  have h := propsum (N := 321489 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig321489,
    show sigmaPE 19 1 = 20 by rfl, show 321489 * 19 ^ 1 = 6108291 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 560937 * 20 = 5110449 + 6108291))

private lemma cov_base19 : Cov 6108291 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 321489, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub321489 (by decide), by decide⟩
  · exact ⟨{1}, sub321489 (by decide), by decide⟩
  · exact ⟨{21}, sub321489 (by decide), by decide⟩
  · exact ⟨{3}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub321489 (by decide), by decide⟩
  · exact ⟨{81}, sub321489 (by decide), by decide⟩
  · exact ⟨{63}, sub321489 (by decide), by decide⟩
  · exact ⟨{7}, sub321489 (by decide), by decide⟩
  · exact ⟨{27}, sub321489 (by decide), by decide⟩
  · exact ⟨{9}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub321489 (by decide), by decide⟩
  · exact ⟨{49}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub321489 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub321489 (by decide), by decide⟩
  · exact ⟨{147}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 147}, sub321489 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub321489 (by decide), by decide⟩
  · exact ⟨{3, 147}, sub321489 (by decide), by decide⟩
  · exact ⟨{7, 49}, sub321489 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (321489 * 19 ^ (k + 1))
  | 0 => by
    rw [show 321489 * 19 ^ (0 + 1) = 6108291 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 6108291) (N := 321489 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig321489]
      omega

private def baseL23 : List ℕ := [2464749, 1056321, 821583, 352107, 321489, 273861, 150903, 117369, 107163, 91287, 50301, 45927, 39123, 35721, 30429, 16767, 15309, 13041, 11907, 10143, 6561, 5589, 5103, 4347, 3969, 3381, 2187, 1863, 1701, 1449, 1323, 1127, 729, 621, 567, 483, 441, 243, 207, 189, 161, 147, 81, 69, 63, 49, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (7394247 % d) 0 && Nat.blt d 7394247) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 6068195 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 6068195 → ∃ T ⊆ (7394247 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (7394247 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (7394247 : ℕ).properDivisors, d = 6068241 := by
  have h := propsum (N := 321489 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig321489,
    show sigmaPE 23 1 = 24 by rfl, show 321489 * 23 ^ 1 = 7394247 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 560937 * 24 = 6068241 + 7394247))

private lemma cov_base23 : Cov 7394247 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 321489, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub321489 (by decide), by decide⟩
  · exact ⟨{1}, sub321489 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub321489 (by decide), by decide⟩
  · exact ⟨{3}, sub321489 (by decide), by decide⟩
  · exact ⟨{27}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub321489 (by decide), by decide⟩
  · exact ⟨{3, 49}, sub321489 (by decide), by decide⟩
  · exact ⟨{7}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub321489 (by decide), by decide⟩
  · exact ⟨{9}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub321489 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub321489 (by decide), by decide⟩
  · exact ⟨{81}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub321489 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub321489 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub321489 (by decide), by decide⟩
  · exact ⟨{63}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub321489 (by decide), by decide⟩
  · exact ⟨{7, 81}, sub321489 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub321489 (by decide), by decide⟩
  · exact ⟨{21}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub321489 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (321489 * 23 ^ (k + 1))
  | 0 => by
    rw [show 321489 * 23 ^ (0 + 1) = 7394247 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 7394247) (N := 321489 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig321489]
      omega

private def baseL29 : List ℕ := [3107727, 1331883, 1035909, 443961, 345303, 321489, 190269, 147987, 115101, 107163, 63423, 49329, 45927, 38367, 35721, 21141, 16443, 15309, 12789, 11907, 7047, 6561, 5481, 5103, 4263, 3969, 2349, 2187, 1827, 1701, 1421, 1323, 783, 729, 609, 567, 441, 261, 243, 203, 189, 147, 87, 81, 63, 49, 29, 27, 21, 9, 7, 3, 1]

private def baseChk29 : Bool :=
  nodupBool baseL29 && baseL29.all (fun d => Nat.beq (9323181 % d) 0 && Nat.blt d 9323181) &&
    (subsetSumIvs baseL29).any (fun iv => Nat.ble iv.1 46 && Nat.ble 7504883 iv.2)

private theorem baseChk_ok29 : baseChk29 = true := by decide +kernel

private lemma base_facts29 :
    ∀ t, 46 ≤ t → t ≤ 7504883 → ∃ T ⊆ (9323181 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok29
  simp only [baseChk29, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL29 (nodup_of_nodupBool h1)
  have hsub : baseL29.toFinset ⊆ (9323181 : ℕ).properDivisors := by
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

private lemma base_sum29 : ∑ d ∈ (9323181 : ℕ).properDivisors, d = 7504929 := by
  have h := propsum (N := 321489 * 29 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig321489,
    show sigmaPE 29 1 = 30 by rfl, show 321489 * 29 ^ 1 = 9323181 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 560937 * 30 = 7504929 + 9323181))

private lemma cov_base29 : Cov 9323181 := by
  intro t h1 h2
  rw [base_sum29] at h2
  exact base_facts29 t h1 (by omega)

private lemma res29 : ∀ c, c < 29 →
    ∃ R ⊆ Nat.divisors 321489, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 29 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub321489 (by decide), by decide⟩
  · exact ⟨{1}, sub321489 (by decide), by decide⟩
  · exact ⟨{147}, sub321489 (by decide), by decide⟩
  · exact ⟨{3}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub321489 (by decide), by decide⟩
  · exact ⟨{63}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub321489 (by decide), by decide⟩
  · exact ⟨{7}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub321489 (by decide), by decide⟩
  · exact ⟨{9}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub321489 (by decide), by decide⟩
  · exact ⟨{9, 147}, sub321489 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 3, 9}, sub321489 (by decide), by decide⟩
  · exact ⟨{9, 63}, sub321489 (by decide), by decide⟩
  · exact ⟨{21, 81}, sub321489 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 7, 9}, sub321489 (by decide), by decide⟩
  · exact ⟨{27, 49}, sub321489 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub321489 (by decide), by decide⟩
  · exact ⟨{49}, sub321489 (by decide), by decide⟩
  · exact ⟨{21}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub321489 (by decide), by decide⟩
  · exact ⟨{81}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub321489 (by decide), by decide⟩
  · exact ⟨{49, 63}, sub321489 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub321489 (by decide), by decide⟩
  · exact ⟨{27}, sub321489 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub321489 (by decide), by decide⟩

private lemma cov29 : ∀ k, Cov (321489 * 29 ^ (k + 1))
  | 0 => by
    rw [show 321489 * 29 ^ (0 + 1) = 9323181 by decide]
    exact cov_base29
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov29 k) res29 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts29 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨29^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 9323181) (N := 321489 * 29 ^ (k+1)) ⟨29 ^ k, by ring⟩ (by positivity)
      rw [base_sum29] at h
      rw [sig321489]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (649539 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 649539 * x * x ≤ 649539 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (6561 * (u * q ^ e)) < s * sigmaPE q e ∧ 6561 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (6561 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 6561 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

private def LG (k u s lo : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), ys.length = k → CSol u s lo ys → NoFail u s ys

private lemma csol_head {u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys)) :
    lo ≤ q ∧ q.Prime ∧ 1 ≤ e := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩

private lemma csol_with {u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys))
    (hl : lo' ≤ q) : CSol u s lo' ((q, e) :: ys) := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩

private lemma csol_total : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), CSol u s lo ys →
    ∃ W T, 2 * (6561 * (u * T)) < s * W ∧ 6561 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T
  | [], _, _, _, h => h.elim
  | [(q, e)], u, s, lo, h => by
    obtain ⟨hlo, hq, he, hab, hsz⟩ := h
    refine ⟨sigmaPE q e, q ^ e, hab, hsz, ?_, ?_, pow_pos hq.pos e⟩
    · show lo ^ 1 ≤ q ^ e
      rw [pow_one]
      exact le_trans hlo (pow_ge_self hq.one_lt.le he)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      simpa using hA.le
  | (q, e) :: y :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total (y :: ys) _ _ _ hrest
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, Nat.mul_pos (pow_pos hq.pos e) hT⟩
    · calc 2 * (6561 * (u * (q ^ e * T))) = 2 * (6561 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 6561 * (u * (q ^ e * T)) = 6561 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ (y :: ys).length ≤ (q + 2) ^ (y :: ys).length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo (pow_ge_self hq.one_lt.le he)
      calc lo ^ ((q, e) :: y :: ys).length = lo * lo ^ (y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: y :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ (y :: ys).length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ (y :: ys).length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring

private lemma invBound {u s q e : ℕ} (h : 11523 * u ≤ s) : 11523 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 11523 * (u * q ^ e) = (11523 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 11523 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 649539 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 99 * u ≤ q := by omega
      have h1 : 649539 * u * u ≤ 6561 * (u * T) := by
        calc 649539 * u * u = 6561 * u * (99 * u) := by ring
          _ ≤ 6561 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 6561 * (u * T) := by ring
      exact absurd (lt_of_le_of_lt (hNB.trans h1) hsz) (lt_irrefl _)
    · rcases ys with _ | ⟨y, ys⟩
      · trivial
      · obtain ⟨-, -, -, -, hrest⟩ := hc
        have hu : u ≤ u * q ^ e := Nat.le_mul_of_pos_right _ (pow_pos hq.pos e)
        exact deep (y :: ys) _ _ _ (invBound hinv) (okL_false hu hok) hrest

private lemma condB_of_csol {u s lo t : ℕ} {ys : List (ℕ × ℕ)} (hc : CSol u s lo ys)
    (ht2 : 2 ≤ t) (htlo : t ≤ lo) : condB ys.length u s t = true := by
  obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total ys u s lo hc
  simp only [condB, Bool.and_eq_true, Nat.blt_eq]
  have htT : t ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left htlo _) hpow
  constructor
  · have hr := hrat t ht2 htlo
    have hpos : 0 < (t - 1) ^ ys.length := pow_pos (by omega) _
    have e1 : 2 * (6561 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (6561 * u) * (t - 1) ^ ys.length * T
          = 2 * (6561 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 6561 * u * t ^ ys.length ≤ 6561 * u * T := Nat.mul_le_mul_left _ htT
      _ = 6561 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 6561 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    6561 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 6561 * u - 46) / 50 < q := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      omega
    omega
  have h2 : 2 ≤ thr u s lo := le_trans hlo2 (le_max_left _ _)
  have hcb := condB_of_csol (csol_with hc le_rfl) h2 hthr
  rw [hlen] at hcb
  simp [nodeOK, hcb] at h

private def leLoop (u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if okL (u * pe) then
      (if Nat.blt (s * se) (2 * (6561 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 11523 * u ≤ s)
    (hnext : ∀ u' s', 11523 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (6561 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 11523 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
    subst hpe hse
    by_cases hb : okL (u * q ^ j) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have h1 := h.1
        rw [if_pos (Nat.blt_eq.mpr hdef)] at h1
        exact hnext _ _ hinv' h1 ys hlen hc
      · exact leLoop_sound hq hinv hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ]) h.2 e ys hlt hlen hdef hc
    · have hb' : okL (u * q ^ j) = false := by simpa using hb
      exact deep ys _ _ _ hinv'
        (okL_false (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 hj)) hb') hc

private def LGh (k u s lo hi : ℕ) : Prop :=
  11523 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 11523 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 11523 * u' ≤ s' → next u' s' (q + 2) = true →
      LG k' u' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → lqLoop (k' + 1) u s hi next f q = true →
      ∀ (q1 e1 : ℕ) (ys : List (ℕ × ℕ)), ys.length = k' → (hi = 0 ∨ q1 < hi) →
        CSol u s q ((q1, e1) :: ys) → NoFail (u * q1 ^ e1) (s * sigmaPE q1 e1) ys
  | 0, _, _, _, h => by simp [lqLoop] at h
  | f + 1, q, hodd, h17, h => by
    intro q1 e1 ys hlen hhi hc
    simp only [lqLoop] at h
    obtain ⟨hlo, hq1, he1⟩ := csol_head hc
    have hh : (Nat.beq hi 0 || Nat.blt q hi) = true := by
      rcases hhi with rfl | hlt
      · rfl
      · simp [Nat.blt_eq.mpr (lt_of_le_of_lt hlo hlt)]
    by_cases hb : ((Nat.beq hi 0 || Nat.blt q hi) && condB (k' + 1) u s q && okL (u * q)) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq1 h17)] at h1
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, hdef, hrest⟩ := hc
          exact leLoop_sound hq1 hinv (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
            (by simp [sigmaPE]) h1 e1 (y :: ys) he1 hlen hdef hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq1.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact lqLoop_sound hinv hnext f (q + 2) (by omega) (by omega) h.2 q1 e1 ys hlen hhi
          (csol_with hc (by omega))
    · by_cases hc1 : condB (k' + 1) u s q = true
      · have hok : okL (u * q) = false := by
          cases h2 : okL (u * q)
          · rfl
          · rw [hh, hc1, h2] at hb
            exact absurd rfl hb
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, -, hrest⟩ := hc
          have hle : u * q ≤ u * q1 ^ e1 :=
            Nat.mul_le_mul_left _ (le_trans hlo (pow_ge_self hq1.one_lt.le he1))
          exact deep _ _ _ _ (invBound hinv) (okL_false hle hok) hrest
      · exfalso
        apply hc1
        have := condB_of_csol hc (by omega) le_rfl
        have hl : ((q1, e1) :: ys).length = k' + 1 := by simp [hlen]
        rwa [hl] at this

private def lchk (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | 1, u, s, lo, _ => nodeOK 1 u s lo
  | k + 2, u, s, lo, hi => nodeOK (k + 2) u s lo &&
      lqLoop (k + 2) u s hi
        (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo

private lemma lchk_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) :
    ∀ (k u s lo hi : ℕ), lchk sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → LGh k u s lo hi
  | 0, _, _, _, _, _, _, _ => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨y, ys⟩
    · exact False.elim hc
    · simp at hlen
  | 1, u, s, lo, hi, h, _, h17 => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · have h' : nodeOK 1 u s lo = true := h
      refine ⟨nodeOK_sound h' (by omega) hlen hc, ?_⟩
      have : ys = [] := by simpa using hlen
      subst this
      trivial
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hinv ys hlen hhd hc
    change (nodeOK (k + 2) u s lo && lqLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo) = true at h
    rw [Bool.and_eq_true] at h
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · refine ⟨nodeOK_sound h.1 (by omega) hlen hc, ?_⟩
      have hl : ys.length = k + 1 := by simp at hlen; omega
      refine lqLoop_sound (k' := k + 1) hinv ?_ 1000000 lo hodd h17 h.2 q e ys hl
        (hhd (q, e) (by simp)) hc
      intro q' u' s' hqo hq17 hinv' hn ys' hlen' hc'
      rcases Bool.or_eq_true_iff.mp hn with hskp | hc2
      · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
        simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
        have := hsk x hx
        rw [h1, h2, h3, h4] at this
        exact this hinv' ys' hlen' (fun _ _ => Or.inl rfl) hc'
      · exact lchk_sound sk hsk (k + 1) u' s' (q' + 2) 0 hc2 (by omega) (by omega) hinv' ys' hlen'
          (fun _ _ => Or.inl rfl) hc'

private lemma lsk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0 := by
  simp

/- ### Assembly of the cases -/

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 6561 * u)
    (hs : ∑ d ∈ (6561 * u).divisors, d = s) :
    ∑ d ∈ (6561 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 6561 * (u * q ^ e) = 6561 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 6561 * u) : ¬ q ∣ 6561 * (u * p ^ k) := by
  rw [show 6561 * (u * p ^ k) = 6561 * u * p ^ k by ring]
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

private lemma core_gen {lo u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hlo19 : 19 ≤ lo) (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (6561 * u0).divisors, d = S0)
    (hcov0 : Cov (6561 * u0)) (h321489 : 321489 ∣ 6561 * u0)
    (nd0 : ∀ q, q.Prime → lo ≤ q → ¬ q ∣ 6561 * u0)
    (hroot : Good 4 u0 S0 lo NB) (hlift : LG 4 u0 S0 lo)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : lo ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 6561 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 6561 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 19 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans (hlo19.trans hlo) g1)
  have hb2 : 91 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 19 * 21 * 23 * 25 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 6561 * u0 ∣ 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 6561 * u0 ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 6561 * (u0 * q1 ^ e1) ∈
      (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 6561 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 6561 * u0) (by omega)
  have hP1 := propsum (N := 6561 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 6561 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h321489 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 lo [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 6561 * u := fun u => ⟨2187 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (6561 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 6561 * u0 * q1 ^ e1 = 6561 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (6561 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 6561 * (u0 * q1 ^ e1) * q2 ^ e2 = 6561 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 186236309 2441670192000 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 186236309 2441670192000 43 1463 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 186236309 2441670192000 1463 NB (by decide +kernel) rfl (by decide)))

private theorem near1 : Good 2 4763927 62352576000 45 NB :=
  (chkN_sound [] sk_nil 2 4763927 62352576000 45 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 8808501023 115352265600000 45 NB :=
  (chkN_sound [] sk_nil 2 8808501023 115352265600000 45 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 244732901 3198403728000 49 NB :=
  (chkN_sound [] sk_nil 2 244732901 3198403728000 49 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 540614978309 7065341856144000 49 NB :=
  (chkN_sound [] sk_nil 2 540614978309 7065341856144000 49 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 874178499509 11396663547984000 55 NB :=
  (chkN_sound [] sk_nil 2 874178499509 11396663547984000 55 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 385656509 5017965264000 61 NB :=
  (chkN_sound [] sk_nil 2 385656509 5017965264000 61 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 6758129 87860448000 63 NB :=
  (chkN_sound [] sk_nil 2 6758129 87860448000 63 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 25146998009 327016587456000 63 NB :=
  (chkN_sound [] sk_nil 2 25146998009 327016587456000 63 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 1533966878549 19948013251920000 63 NB :=
  (chkN_sound [] sk_nil 2 1533966878549 19948013251920000 63 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 54623297771 707645053440000 81 NB :=
  (chkN_sound [] sk_nil 2 54623297771 707645053440000 81 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 4315240523909 55903960638864000 81 NB :=
  (chkN_sound [] sk_nil 2 4315240523909 55903960638864000 81 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 5257859925269 68073539633424000 85 NB :=
  (chkN_sound [] sk_nil 2 5257859925269 68073539633424000 85 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 877559669 11352420144000 91 NB :=
  (chkN_sound [] sk_nil 2 877559669 11352420144000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near14 : Good 3 110789 1417104000 21 NB :=
  (good_split (chkN_sound [(2, 186236309, 2441670192000, 43), (2, 4763927, 62352576000, 45), (2, 8808501023, 115352265600000, 45), (2, 244732901, 3198403728000, 49), (2, 540614978309, 7065341856144000, 49), (2, 874178499509, 11396663547984000, 55), (2, 385656509, 5017965264000, 61), (2, 6758129, 87860448000, 63), (2, 25146998009, 327016587456000, 63), (2, 1533966878549, 19948013251920000, 63)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 110789 1417104000 21 63 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 54623297771, 707645053440000, 81), (2, 4315240523909, 55903960638864000, 81), (2, 5257859925269, 68073539633424000, 85), (2, 877559669, 11352420144000, 91)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 sk_nil)))) 3 110789 1417104000 63 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 110789 1417104000 95 NB (by decide +kernel) rfl (by decide))))

private theorem near15 : Good 2 88348577261 1157822149536000 49 NB :=
  (chkN_sound [] sk_nil 2 88348577261 1157822149536000 49 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 3159591491 41039331840000 81 NB :=
  (chkN_sound [] sk_nil 2 3159591491 41039331840000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near17 : Good 3 39994829 512991648000 21 NB :=
  (good_split (chkN_sound [(2, 88348577261, 1157822149536000, 49), (2, 3159591491, 41039331840000, 81)] (sk_cons near15 (sk_cons near16 sk_nil)) 3 39994829 512991648000 21 101 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 39994829 512991648000 101 NB (by decide +kernel) rfl (by decide)))

private theorem near18 : Good 2 7751757761951 100422436058661600 103 NB :=
  (chkN_sound [] sk_nil 2 7751757761951 100422436058661600 103 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 78269880353 1013678865388800 105 NB :=
  (chkN_sound [] sk_nil 2 78269880353 1013678865388800 105 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 82829290859 1072160338392000 111 NB :=
  (chkN_sound [] sk_nil 2 82829290859 1072160338392000 111 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 9703185458519 125569469450037600 115 NB :=
  (chkN_sound [] sk_nil 2 9703185458519 125569469450037600 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near22 : Good 3 759901751 9746912167200 21 NB :=
  (good_split (chkN_sound [(2, 7751757761951, 100422436058661600, 103), (2, 78269880353, 1013678865388800, 105), (2, 82829290859, 1072160338392000, 111), (2, 9703185458519, 125569469450037600, 115)] (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 sk_nil)))) 3 759901751 9746912167200 21 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 759901751 9746912167200 123 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near23 : Good 2 50584339001 663342981350400 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 50584339001 663342981350400 33 1669 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 50584339001 663342981350400 1669 NB (by decide +kernel) rfl (by decide)))

private theorem near24 : Good 2 128908476809 1658357453376000 81 NB :=
  (chkN_sound [] sk_nil 2 128908476809 1658357453376000 81 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 11241145528319 144546581529885600 85 NB :=
  (chkN_sound [] sk_nil 2 11241145528319 144546581529885600 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near26 : Good 3 1631752871 20729468167200 25 NB :=
  (good_split (chkN_sound [(2, 50584339001, 663342981350400, 33), (2, 128908476809, 1658357453376000, 81), (2, 11241145528319, 144546581529885600, 85)] (sk_cons near23 (sk_cons near24 (sk_cons near25 sk_nil))) 3 1631752871 20729468167200 25 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1631752871 20729468167200 89 NB (by decide +kernel) rfl (by decide)))

private theorem near27 : Good 2 13857167420831 178751284689276000 43 NB :=
  (chkN_sound [] sk_nil 2 13857167420831 178751284689276000 43 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 210866453 2715454684800 45 NB :=
  (chkN_sound [] sk_nil 2 210866453 2715454684800 45 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 389892071597 5023591166880000 45 NB :=
  (chkN_sound [] sk_nil 2 389892071597 5023591166880000 45 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 16765359078671 216014481890719200 45 NB :=
  (chkN_sound [] sk_nil 2 16765359078671 216014481890719200 45 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 10832651039 139290482354400 49 NB :=
  (chkN_sound [] sk_nil 2 10832651039 139290482354400 49 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 23929326145151 307695637835071200 49 NB :=
  (chkN_sound [] sk_nil 2 23929326145151 307695637835071200 49 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 17070374951 218532387247200 61 NB :=
  (chkN_sound [] sk_nil 2 17070374951 218532387247200 61 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 299136131 3826322510400 63 NB :=
  (chkN_sound [] sk_nil 2 299136131 3826322510400 63 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 1113085543451 14241572383708800 63 NB :=
  (chkN_sound [] sk_nil 2 1113085543451 14241572383708800 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 3 4903871 61714879200 31 NB :=
  (good_split (chkN_sound [(2, 13857167420831, 178751284689276000, 43), (2, 210866453, 2715454684800, 45), (2, 389892071597, 5023591166880000, 45), (2, 16765359078671, 216014481890719200, 45), (2, 10832651039, 139290482354400, 49), (2, 23929326145151, 307695637835071200, 49), (2, 17070374951, 218532387247200, 61), (2, 299136131, 3826322510400, 63), (2, 1113085543451, 14241572383708800, 63)] (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 sk_nil))))))))) 3 4903871 61714879200 31 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4903871 61714879200 67 NB (by decide +kernel) rfl (by decide)))

private theorem near37 : Good 3 4124155511 51904339063200 31 NB :=
  (chkN_sound [] sk_nil 3 4124155511 51904339063200 31 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 3 180761 2267366400 33 NB :=
  (chkN_sound [] sk_nil 3 180761 2267366400 33 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 3 215747 2692497600 39 NB :=
  (chkN_sound [] sk_nil 3 215747 2692497600 39 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 3 9801911 122083509600 43 NB :=
  (chkN_sound [] sk_nil 3 9801911 122083509600 43 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 3 463605317 5767613280000 45 NB :=
  (chkN_sound [] sk_nil 3 463605317 5767613280000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near42 : Good 4 5831 70855200 19 NB :=
  (good_split (chkN_sound [(3, 110789, 1417104000, 21), (3, 39994829, 512991648000, 21), (3, 759901751, 9746912167200, 21), (3, 1631752871, 20729468167200, 25), (3, 4903871, 61714879200, 31), (3, 4124155511, 51904339063200, 31), (3, 180761, 2267366400, 33), (3, 215747, 2692497600, 39), (3, 9801911, 122083509600, 43), (3, 463605317, 5767613280000, 45)] (sk_cons near14 (sk_cons near17 (sk_cons near22 (sk_cons near26 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 sk_nil)))))))))) 4 5831 70855200 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 5831 70855200 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near43 : Good 2 88520411 1160135808000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 88520411 1160135808000 49 1025 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 88520411 1160135808000 1025 1593 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 88520411 1160135808000 1593 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near44 : Good 2 4160459317 54550552472000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 4160459317 54550552472000 49 1449 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4160459317 54550552472000 1449 2071 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4160459317 54550552472000 2071 NB (by decide +kernel) rfl (by decide))))

private theorem near45 : Good 2 5290507117 69197267048000 55 NB :=
  (chkN_sound [] sk_nil 2 5290507117 69197267048000 55 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 6556160653 85584185336000 61 NB :=
  (chkN_sound [] sk_nil 2 6556160653 85584185336000 61 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 114888193 1498508752000 63 NB :=
  (chkN_sound [] sk_nil 2 114888193 1498508752000 63 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 7008179773 91433203368000 63 NB :=
  (chkN_sound [] sk_nil 2 7008179773 91433203368000 63 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 427498966153 5577449574944000 63 NB :=
  (chkN_sound [] sk_nil 2 427498966153 5577449574944000 63 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 133722323 1740203712000 73 NB :=
  (chkN_sound [] sk_nil 2 133722323 1740203712000 73 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 9494284933 123578633048000 73 NB :=
  (chkN_sound [] sk_nil 2 9494284933 123578633048000 73 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 674094230243 8774107115904000 73 NB :=
  (chkN_sound [] sk_nil 2 674094230243 8774107115904000 73 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 148789627 1933559680000 81 NB :=
  (chkN_sound [] sk_nil 2 148789627 1933559680000 81 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 928596062107 12069279522560000 81 NB :=
  (chkN_sound [] sk_nil 2 928596062107 12069279522560000 81 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 156323279 2030237664000 85 NB :=
  (chkN_sound [] sk_nil 2 156323279 2030237664000 85 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 1076911069031 13988337504960000 85 NB :=
  (chkN_sound [] sk_nil 2 1076911069031 13988337504960000 85 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 167623757 2175254640000 91 NB :=
  (chkN_sound [] sk_nil 2 167623757 2175254640000 91 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 14918514373 193621832456000 91 NB :=
  (chkN_sound [] sk_nil 2 14918514373 193621832456000 91 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 17721032917 229779398472000 99 NB :=
  (chkN_sound [] sk_nil 2 17721032917 229779398472000 99 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 19212696013 249018317288000 103 NB :=
  (chkN_sound [] sk_nil 2 19212696013 249018317288000 103 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 193991539 2513627584000 105 NB :=
  (chkN_sound [] sk_nil 2 193991539 2513627584000 105 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 19981128517 258927810648000 105 NB :=
  (chkN_sound [] sk_nil 2 19981128517 258927810648000 105 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 2058056237251 26669588666240000 105 NB :=
  (chkN_sound [] sk_nil 2 2058056237251 26669588666240000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near64 : Good 3 1883413 24169496000 21 NB :=
  (good_split (chkN_sound [(2, 88520411, 1160135808000, 49), (2, 4160459317, 54550552472000, 49), (2, 5290507117, 69197267048000, 55), (2, 6556160653, 85584185336000, 61), (2, 114888193, 1498508752000, 63), (2, 7008179773, 91433203368000, 63), (2, 427498966153, 5577449574944000, 63), (2, 133722323, 1740203712000, 73), (2, 9494284933, 123578633048000, 73), (2, 674094230243, 8774107115904000, 73)] (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 sk_nil)))))))))) 3 1883413 24169496000 21 73 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 148789627, 1933559680000, 81), (2, 928596062107, 12069279522560000, 81), (2, 156323279, 2030237664000, 85), (2, 1076911069031, 13988337504960000, 85), (2, 167623757, 2175254640000, 91), (2, 14918514373, 193621832456000, 91), (2, 17721032917, 229779398472000, 99), (2, 19212696013, 249018317288000, 103), (2, 193991539, 2513627584000, 105), (2, 19981128517, 258927810648000, 105), (2, 2058056237251, 26669588666240000, 105)] (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 sk_nil))))))))))) 3 1883413 24169496000 73 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1883413 24169496000 105 NB (by decide +kernel) rfl (by decide))))

private theorem near65 : Good 2 100519635223 1318207937264400 55 NB :=
  (chkN_sound [] sk_nil 2 100519635223 1318207937264400 55 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 2111305973 27625733928000 61 NB :=
  (chkN_sound [] sk_nil 2 2111305973 27625733928000 61 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 124567052407 1630378730650800 61 NB :=
  (chkN_sound [] sk_nil 2 124567052407 1630378730650800 61 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 2182875667 28546591725600 63 NB :=
  (chkN_sound [] sk_nil 2 2182875667 28546591725600 63 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 2612293831 34071738511200 75 NB :=
  (chkN_sound [] sk_nil 2 2612293831 34071738511200 75 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 190697449663 2487697340216400 75 NB :=
  (chkN_sound [] sk_nil 2 190697449663 2487697340216400 75 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 2827002913 36834311904000 81 NB :=
  (chkN_sound [] sk_nil 2 2827002913 36834311904000 81 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 283451773087 3688495908286800 91 NB :=
  (chkN_sound [] sk_nil 2 283451773087 3688495908286800 91 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 336699625423 4377297540891600 99 NB :=
  (chkN_sound [] sk_nil 2 336699625423 4377297540891600 99 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 365041224247 4743798944336400 103 NB :=
  (chkN_sound [] sk_nil 2 365041224247 4743798944336400 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near75 : Good 3 35784847 460428898800 21 NB :=
  (good_split (chkN_sound [(2, 100519635223, 1318207937264400, 55), (2, 2111305973, 27625733928000, 61), (2, 124567052407, 1630378730650800, 61), (2, 2182875667, 28546591725600, 63), (2, 2612293831, 34071738511200, 75), (2, 190697449663, 2487697340216400, 75), (2, 2827002913, 36834311904000, 81), (2, 283451773087, 3688495908286800, 91), (2, 336699625423, 4377297540891600, 99), (2, 365041224247, 4743798944336400, 103)] (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 sk_nil)))))))))) 3 35784847 460428898800 21 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 35784847 460428898800 103 NB (by decide +kernel) rfl (by decide)))

private theorem near76 : Good 2 40114813487 524961453120000 61 NB :=
  (chkN_sound [] sk_nil 2 40114813487 524961453120000 61 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 41474637673 542460168224000 63 NB :=
  (chkN_sound [] sk_nil 2 41474637673 542460168224000 63 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 49633582789 647452458848000 75 NB :=
  (chkN_sound [] sk_nil 2 49633582789 647452458848000 75 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 53713055347 699948604160000 81 NB :=
  (chkN_sound [] sk_nil 2 53713055347 699948604160000 81 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 60512176277 787442179680000 91 NB :=
  (chkN_sound [] sk_nil 2 60512176277 787442179680000 91 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 5385583688653 70091103349072000 91 NB :=
  (chkN_sound [] sk_nil 2 5385583688653 70091103349072000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near82 : Good 3 679912093 8749357552000 21 NB :=
  (good_split (chkN_sound [(2, 40114813487, 524961453120000, 61), (2, 41474637673, 542460168224000, 63), (2, 49633582789, 647452458848000, 75), (2, 53713055347, 699948604160000, 81), (2, 60512176277, 787442179680000, 91), (2, 5385583688653, 70091103349072000, 91)] (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 sk_nil)))))) 3 679912093 8749357552000 21 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 679912093 8749357552000 93 NB (by decide +kernel) rfl (by decide)))

private theorem near83 : Good 2 943038072991 12301686145247200 75 NB :=
  (chkN_sound [] sk_nil 2 943038072991 12301686145247200 75 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 1020548051593 13299120157024000 81 NB :=
  (chkN_sound [] sk_nil 2 1020548051593 13299120157024000 81 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 1072221370661 13964076164875200 85 NB :=
  (chkN_sound [] sk_nil 2 1072221370661 13964076164875200 85 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 1149731349263 14961510176652000 91 NB :=
  (chkN_sound [] sk_nil 2 1149731349263 14961510176652000 91 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 1330587966001 17288856204131200 105 NB :=
  (chkN_sound [] sk_nil 2 1330587966001 17288856204131200 105 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 1408097944603 18286290215908000 111 NB :=
  (chkN_sound [] sk_nil 2 1408097944603 18286290215908000 111 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 1640627880409 21278592251238400 129 NB :=
  (chkN_sound [] sk_nil 2 1640627880409 21278592251238400 129 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 1692301199477 21943548259089600 133 NB :=
  (chkN_sound [] sk_nil 2 1692301199477 21943548259089600 133 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 1769811178079 22940982270866400 139 NB :=
  (chkN_sound [] sk_nil 2 1769811178079 22940982270866400 139 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 1795647837613 23273460274792000 141 NB :=
  (chkN_sound [] sk_nil 2 1795647837613 23273460274792000 141 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near93 : Good 3 12918329767 166239001962800 21 NB :=
  (good_split (chkN_sound [(2, 943038072991, 12301686145247200, 75), (2, 1020548051593, 13299120157024000, 81), (2, 1072221370661, 13964076164875200, 85), (2, 1149731349263, 14961510176652000, 91), (2, 1330587966001, 17288856204131200, 105), (2, 1408097944603, 18286290215908000, 111), (2, 1640627880409, 21278592251238400, 129), (2, 1692301199477, 21943548259089600, 133), (2, 1769811178079, 22940982270866400, 139), (2, 1795647837613, 23273460274792000, 141)] (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 sk_nil)))))))))) 3 12918329767 166239001962800 21 141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12918329767 166239001962800 141 NB (by decide +kernel) rfl (by decide)))

private theorem near94 : Good 2 84357077 1102129017600 39 NB :=
  (chkN_sound [] sk_nil 2 84357077 1102129017600 39 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 115484838413 1509916754112000 39 NB :=
  (chkN_sound [] sk_nil 2 115484838413 1509916754112000 39 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 98036603 1276149388800 45 NB :=
  (chkN_sound [] sk_nil 2 98036603 1276149388800 45 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 181269678947 2360876369280000 45 NB :=
  (chkN_sound [] sk_nil 2 181269678947 2360876369280000 45 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 107156287 1392162969600 49 NB :=
  (chkN_sound [] sk_nil 2 107156287 1392162969600 49 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 5036345489 65460662966400 49 NB :=
  (chkN_sound [] sk_nil 2 5036345489 65460662966400 49 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 6404298089 83036720457600 55 NB :=
  (chkN_sound [] sk_nil 2 6404298089 83036720457600 55 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 134515339 1740203712000 61 NB :=
  (chkN_sound [] sk_nil 2 134515339 1740203712000 61 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 7936405001 102701022403200 61 NB :=
  (chkN_sound [] sk_nil 2 7936405001 102701022403200 61 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 468247895059 6059389325184000 61 NB :=
  (chkN_sound [] sk_nil 2 468247895059 6059389325184000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near104 : Good 3 2279921 29003395200 25 NB :=
  (good_split (chkN_sound [(2, 84357077, 1102129017600, 39), (2, 115484838413, 1509916754112000, 39), (2, 98036603, 1276149388800, 45), (2, 181269678947, 2360876369280000, 45), (2, 107156287, 1392162969600, 49), (2, 5036345489, 65460662966400, 49), (2, 6404298089, 83036720457600, 55), (2, 134515339, 1740203712000, 61), (2, 7936405001, 102701022403200, 61), (2, 468247895059, 6059389325184000, 61)] (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 sk_nil)))))))))) 3 2279921 29003395200 25 61 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 2279921 29003395200 61 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2279921 29003395200 93 NB (by decide +kernel) rfl (by decide))))

private theorem near105 : Good 2 1940212771 25394889447200 39 NB :=
  (chkN_sound [] sk_nil 2 1940212771 25394889447200 39 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 96958200367 1265066466409200 45 NB :=
  (chkN_sound [] sk_nil 2 96958200367 1265066466409200 45 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 4169202615781 54398526342160000 45 NB :=
  (chkN_sound [] sk_nil 2 4169202615781 54398526342160000 45 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 2464594601 32077755091200 49 NB :=
  (chkN_sound [] sk_nil 2 2464594601 32077755091200 49 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 115835946247 1508322775850800 49 NB :=
  (chkN_sound [] sk_nil 2 115835946247 1508322775850800 49 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 3093852797 40097193864000 61 NB :=
  (chkN_sound [] sk_nil 2 3093852797 40097193864000 61 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 182537315023 2366402724540400 61 NB :=
  (chkN_sound [] sk_nil 2 182537315023 2366402724540400 61 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 10769701586357 139618429034448000 61 NB :=
  (chkN_sound [] sk_nil 2 10769701586357 139618429034448000 61 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 3198729163 41433766992800 63 NB :=
  (chkN_sound [] sk_nil 2 3198729163 41433766992800 63 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 195122478943 2528128073125200 63 NB :=
  (chkN_sound [] sk_nil 2 195122478943 2528128073125200 63 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 11902471215523 154216480747201600 63 NB :=
  (chkN_sound [] sk_nil 2 11902471215523 154216480747201600 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 3 52438183 668286564400 25 NB :=
  (good_split (chkN_sound [(2, 1940212771, 25394889447200, 39), (2, 96958200367, 1265066466409200, 45), (2, 4169202615781, 54398526342160000, 45), (2, 2464594601, 32077755091200, 49), (2, 115835946247, 1508322775850800, 49), (2, 3093852797, 40097193864000, 61), (2, 182537315023, 2366402724540400, 61), (2, 10769701586357, 139618429034448000, 61), (2, 3198729163, 41433766992800, 63), (2, 195122478943, 2528128073125200, 63), (2, 11902471215523, 154216480747201600, 63)] (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 sk_nil))))))))))) 3 52438183 668286564400 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 52438183 668286564400 63 NB (by decide +kernel) rfl (by decide)))

private theorem near117 : Good 2 44624893733 584128379328000 39 NB :=
  (chkN_sound [] sk_nil 2 44624893733 584128379328000 39 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 2664226763681 34694151372192000 49 NB :=
  (chkN_sound [] sk_nil 2 2664226763681 34694151372192000 49 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 4198358245529 54431541873696000 61 NB :=
  (chkN_sound [] sk_nil 2 4198358245529 54431541873696000 61 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 73570770749 953051566272000 63 NB :=
  (chkN_sound [] sk_nil 2 73570770749 953051566272000 63 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 4487817015689 58151517342048000 63 NB :=
  (chkN_sound [] sk_nil 2 4487817015689 58151517342048000 63 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 6079840251569 78596010618528000 73 NB :=
  (chkN_sound [] sk_nil 2 6079840251569 78596010618528000 73 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 88043709257 1137513159744000 75 NB :=
  (chkN_sound [] sk_nil 2 88043709257 1137513159744000 75 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 6427190775761 83053832460768000 75 NB :=
  (chkN_sound [] sk_nil 2 6427190775761 83053832460768000 75 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 95280178511 1229743956480000 81 NB :=
  (chkN_sound [] sk_nil 2 95280178511 1229743956480000 81 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 8308672781801 107187557606688000 85 NB :=
  (chkN_sound [] sk_nil 2 8308672781801 107187557606688000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 3 1206078209 15371799456000 25 NB :=
  (good_split (chkN_sound [(2, 44624893733, 584128379328000, 39), (2, 2664226763681, 34694151372192000, 49), (2, 4198358245529, 54431541873696000, 61), (2, 73570770749, 953051566272000, 63), (2, 4487817015689, 58151517342048000, 63), (2, 6079840251569, 78596010618528000, 73), (2, 88043709257, 1137513159744000, 75), (2, 6427190775761, 83053832460768000, 75), (2, 95280178511, 1229743956480000, 81), (2, 8308672781801, 107187557606688000, 85)] (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 sk_nil)))))))))) 3 1206078209 15371799456000 25 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1206078209 15371799456000 85 NB (by decide +kernel) rfl (by decide)))

private theorem near128 : Good 2 1303770543929 16970524606214400 49 NB :=
  (chkN_sound [] sk_nil 2 1303770543929 16970524606214400 49 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 1692127727227 21920260949693600 63 NB :=
  (chkN_sound [] sk_nil 2 1692127727227 21920260949693600 63 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 1969525715297 25455786909321600 73 NB :=
  (chkN_sound [] sk_nil 2 1969525715297 25455786909321600 73 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 2025005312911 26162892101247200 75 NB :=
  (chkN_sound [] sk_nil 2 2025005312911 26162892101247200 75 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 2191444105753 28284207677024000 81 NB :=
  (chkN_sound [] sk_nil 2 2191444105753 28284207677024000 81 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 2302403300981 29698418060875200 85 NB :=
  (chkN_sound [] sk_nil 2 2302403300981 29698418060875200 85 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 2468842093823 31819733636652000 91 NB :=
  (chkN_sound [] sk_nil 2 2468842093823 31819733636652000 91 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 3 27739798807 353552595962800 25 NB :=
  (chkN_sound [(2, 1303770543929, 16970524606214400, 49), (2, 1692127727227, 21920260949693600, 63), (2, 1969525715297, 25455786909321600, 73), (2, 2025005312911, 26162892101247200, 75), (2, 2191444105753, 28284207677024000, 81), (2, 2302403300981, 29698418060875200, 85), (2, 2468842093823, 31819733636652000, 91)] (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 sk_nil))))))) 3 27739798807 353552595962800 25 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 85639681253 1116050647296000 33 NB :=
  (chkN_sound [] sk_nil 2 85639681253 1116050647296000 33 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 106363271 1377661272000 39 NB :=
  (chkN_sound [] sk_nil 2 106363271 1377661272000 39 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 145611317999 1887395942640000 39 NB :=
  (chkN_sound [] sk_nil 2 145611317999 1887395942640000 39 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 5387618765963 69833686131924000 39 NB :=
  (chkN_sound [] sk_nil 2 5387618765963 69833686131924000 39 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 4832342123 62466062412000 43 NB :=
  (chkN_sound [] sk_nil 2 4832342123 62466062412000 43 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 8123167108763 105006973592820000 43 NB :=
  (chkN_sound [] sk_nil 2 8123167108763 105006973592820000 43 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 123611369 1595186736000 45 NB :=
  (chkN_sound [] sk_nil 2 123611369 1595186736000 45 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 5315288867 68629283892000 45 NB :=
  (chkN_sound [] sk_nil 2 5315288867 68629283892000 45 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 228557421281 2951095461600000 45 NB :=
  (chkN_sound [] sk_nil 2 228557421281 2951095461600000 45 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 9827969115083 126897141103044000 45 NB :=
  (chkN_sound [] sk_nil 2 9827969115083 126897141103044000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near146 : Good 3 2874683 36254244000 31 NB :=
  (good_split (chkN_sound [(2, 85639681253, 1116050647296000, 33), (2, 106363271, 1377661272000, 39), (2, 145611317999, 1887395942640000, 39), (2, 5387618765963, 69833686131924000, 39), (2, 4832342123, 62466062412000, 43), (2, 8123167108763, 105006973592820000, 43), (2, 123611369, 1595186736000, 45), (2, 5315288867, 68629283892000, 45), (2, 228557421281, 2951095461600000, 45), (2, 9827969115083, 126897141103044000, 45)] (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 sk_nil)))))))))) 3 2874683 36254244000 31 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2874683 36254244000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near147 : Good 2 2483550756337 32402670459827200 33 NB :=
  (chkN_sound [] sk_nil 2 2483550756337 32402670459827200 33 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 3084534859 39998098930400 39 NB :=
  (chkN_sound [] sk_nil 2 3084534859 39998098930400 39 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 4222728221971 54797395534648000 39 NB :=
  (chkN_sound [] sk_nil 2 4222728221971 54797395534648000 39 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 3417998087 44208425133600 43 NB :=
  (chkN_sound [] sk_nil 2 3417998087 44208425133600 43 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 140137921567 1813598012028400 43 NB :=
  (chkN_sound [] sk_nil 2 140137921567 1813598012028400 43 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 3584729701 46313588235200 45 NB :=
  (chkN_sound [] sk_nil 2 3584729701 46313588235200 45 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 154143377143 1992536875664400 45 NB :=
  (chkN_sound [] sk_nil 2 154143377143 1992536875664400 45 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 6628165217149 85680138235120000 45 NB :=
  (chkN_sound [] sk_nil 2 6628165217149 85680138235120000 45 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 3918192929 50523914438400 49 NB :=
  (chkN_sound [] sk_nil 2 3918192929 50523914438400 49 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 184155067663 2375676560155600 49 NB :=
  (chkN_sound [] sk_nil 2 184155067663 2375676560155600 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near157 : Good 3 83365807 1052581550800 31 NB :=
  (good_split (chkN_sound [(2, 2483550756337, 32402670459827200, 33), (2, 3084534859, 39998098930400, 39), (2, 4222728221971, 54797395534648000, 39), (2, 3417998087, 44208425133600, 43), (2, 140137921567, 1813598012028400, 43), (2, 3584729701, 46313588235200, 45), (2, 154143377143, 1992536875664400, 45), (2, 6628165217149, 85680138235120000, 45), (2, 3918192929, 50523914438400, 49), (2, 184155067663, 2375676560155600, 49)] (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 sk_nil)))))))))) 3 83365807 1052581550800 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 83365807 1052581550800 49 NB (by decide +kernel) rfl (by decide)))

private theorem near158 : Good 2 4470157937147 57785857037064000 45 NB :=
  (chkN_sound [] sk_nil 2 4470157937147 57785857037064000 45 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 113627594941 1465251525504000 49 NB :=
  (chkN_sound [] sk_nil 2 113627594941 1465251525504000 49 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 5340496962227 68897347772136000 49 NB :=
  (chkN_sound [] sk_nil 2 5340496962227 68897347772136000 49 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 6791062004027 87396148281624000 55 NB :=
  (chkN_sound [] sk_nil 2 6791062004027 87396148281624000 55 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 142638895777 1831564406880000 61 NB :=
  (chkN_sound [] sk_nil 2 142638895777 1831564406880000 61 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 147474112583 1892616553776000 63 NB :=
  (chkN_sound [] sk_nil 2 147474112583 1892616553776000 63 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 8995920867563 115480135853784000 63 NB :=
  (chkN_sound [] sk_nil 2 8995920867563 115480135853784000 63 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 12187163959523 156079813539624000 73 NB :=
  (chkN_sound [] sk_nil 2 12187163959523 156079813539624000 73 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 176485413419 2258929435152000 75 NB :=
  (chkN_sound [] sk_nil 2 176485413419 2258929435152000 75 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 12883435179587 164932374839544000 75 NB :=
  (chkN_sound [] sk_nil 2 12883435179587 164932374839544000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near168 : Good 3 2417608403 30526073448000 31 NB :=
  (good_split (chkN_sound [(2, 4470157937147, 57785857037064000, 45), (2, 113627594941, 1465251525504000, 49), (2, 5340496962227, 68897347772136000, 49), (2, 6791062004027, 87396148281624000, 55), (2, 142638895777, 1831564406880000, 61), (2, 147474112583, 1892616553776000, 63), (2, 8995920867563, 115480135853784000, 63), (2, 12187163959523, 156079813539624000, 73), (2, 176485413419, 2258929435152000, 75), (2, 12883435179587, 164932374839544000, 75)] (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 sk_nil)))))))))) 3 2417608403 30526073448000 31 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2417608403 30526073448000 75 NB (by decide +kernel) rfl (by decide)))

private theorem near169 : Good 3 70110643687 885257338466800 31 NB :=
  (chkN_sound [] sk_nil 3 70110643687 885257338466800 31 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 5165607097 66630466572800 43 NB :=
  (chkN_sound [] sk_nil 2 5165607097 66630466572800 43 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 8683385530057 112007438499008000 43 NB :=
  (chkN_sound [] sk_nil 2 8683385530057 112007438499008000 43 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 132136291 1701532518400 45 NB :=
  (chkN_sound [] sk_nil 2 132136291 1701532518400 45 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 5681860513 73204569484800 45 NB :=
  (chkN_sound [] sk_nil 2 5681860513 73204569484800 45 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 244320002059 3147835159040000 45 NB :=
  (chkN_sound [] sk_nil 2 244320002059 3147835159040000 45 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 10505760088537 135356950509913600 45 NB :=
  (chkN_sound [] sk_nil 2 10505760088537 135356950509913600 45 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 144428039 1856217292800 49 NB :=
  (chkN_sound [] sk_nil 2 144428039 1856217292800 49 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 6788117833 87280883955200 49 NB :=
  (chkN_sound [] sk_nil 2 6788117833 87280883955200 49 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 8631880033 110715627276800 55 NB :=
  (chkN_sound [] sk_nil 2 8631880033 110715627276800 55 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 181303283 2320271616000 61 NB :=
  (chkN_sound [] sk_nil 2 181303283 2320271616000 61 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 10696893697 136934696537600 61 NB :=
  (chkN_sound [] sk_nil 2 10696893697 136934696537600 61 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 631116728123 8079185766912000 61 NB :=
  (chkN_sound [] sk_nil 2 631116728123 8079185766912000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near182 : Good 3 3072937 38671193600 33 NB :=
  (good_split (chkN_sound [(2, 5165607097, 66630466572800, 43), (2, 8683385530057, 112007438499008000, 43), (2, 132136291, 1701532518400, 45), (2, 5681860513, 73204569484800, 45), (2, 244320002059, 3147835159040000, 45), (2, 10505760088537, 135356950509913600, 45), (2, 144428039, 1856217292800, 49), (2, 6788117833, 87280883955200, 49), (2, 8631880033, 110715627276800, 55), (2, 181303283, 2320271616000, 61), (2, 10696893697, 136934696537600, 61), (2, 631116728123, 8079185766912000, 61)] (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 sk_nil)))))))))))) 3 3072937 38671193600 33 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3072937 38671193600 61 NB (by decide +kernel) rfl (by decide)))

private theorem near183 : Good 2 267588281023 3435644308933200 55 NB :=
  (chkN_sound [] sk_nil 2 267588281023 3435644308933200 55 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 5620401773 72000928584000 61 NB :=
  (chkN_sound [] sk_nil 2 5620401773 72000928584000 61 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 331603704607 4249254801932400 61 NB :=
  (chkN_sound [] sk_nil 2 331603704607 4249254801932400 61 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 19564618571813 250707233329488000 61 NB :=
  (chkN_sound [] sk_nil 2 19564618571813 250707233329488000 61 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 354466355887 4539658547221200 63 NB :=
  (chkN_sound [] sk_nil 2 354466355887 4539658547221200 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near188 : Good 3 95261047 1200015476400 33 NB :=
  (good_split (chkN_sound [(2, 267588281023, 3435644308933200, 55), (2, 5620401773, 72000928584000, 61), (2, 331603704607, 4249254801932400, 61), (2, 19564618571813, 250707233329488000, 61), (2, 354466355887, 4539658547221200, 63)] (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 sk_nil))))) 3 95261047 1200015476400 33 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 95261047 1200015476400 73 NB (by decide +kernel) rfl (by decide)))

private theorem near189 : Good 3 2953092457 37201688243200 33 NB :=
  (chkN_sound [] sk_nil 3 2953092457 37201688243200 33 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 12767260219 162609952138400 61 NB :=
  (chkN_sound [] sk_nil 2 12767260219 162609952138400 61 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 753268352921 9594033098208000 61 NB :=
  (chkN_sound [] sk_nil 2 753268352921 9594033098208000 61 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 13647507979 173723086399200 63 NB :=
  (chkN_sound [] sk_nil 2 13647507979 173723086399200 63 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 832497986719 10597154192393600 63 NB :=
  (chkN_sound [] sk_nil 2 832497986719 10597154192393600 63 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 3 3667699 45922042400 39 NB :=
  (chkN_sound [(2, 12767260219, 162609952138400, 61), (2, 753268352921, 9594033098208000, 61), (2, 13647507979, 173723086399200, 63), (2, 832497986719, 10597154192393600, 63)] (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 sk_nil)))) 3 3667699 45922042400 39 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 3 5021079931 62913198088000 39 NB :=
  (chkN_sound [] sk_nil 3 5021079931 62913198088000 39 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 3 166632487 2082202080400 43 NB :=
  (chkN_sound [] sk_nil 3 166632487 2082202080400 43 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 3 6831931967 85371493771200 43 NB :=
  (chkN_sound [] sk_nil 3 6831931967 85371493771200 43 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 3 280109210647 3500232453094000 43 NB :=
  (chkN_sound [] sk_nil 3 280109210647 3500232453094000 43 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 3 4262461 53172891200 45 NB :=
  (chkN_sound [] sk_nil 3 4262461 53172891200 45 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 3 183285823 2287642796400 45 NB :=
  (chkN_sound [] sk_nil 3 183285823 2287642796400 45 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 3 7881290389 98369848720000 45 NB :=
  (chkN_sound [] sk_nil 3 7881290389 98369848720000 45 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 3 338895486727 4229904703434800 45 NB :=
  (chkN_sound [] sk_nil 3 338895486727 4229904703434800 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near203 : Good 4 99127 1208474800 19 NB :=
  (good_split (chkN_sound [(3, 1883413, 24169496000, 21), (3, 35784847, 460428898800, 21), (3, 679912093, 8749357552000, 21), (3, 12918329767, 166239001962800, 21), (3, 2279921, 29003395200, 25), (3, 52438183, 668286564400, 25), (3, 1206078209, 15371799456000, 25), (3, 27739798807, 353552595962800, 25), (3, 2874683, 36254244000, 31), (3, 83365807, 1052581550800, 31), (3, 2417608403, 30526073448000, 31), (3, 70110643687, 885257338466800, 31)] (sk_cons near64 (sk_cons near75 (sk_cons near82 (sk_cons near93 (sk_cons near104 (sk_cons near116 (sk_cons near127 (sk_cons near135 (sk_cons near146 (sk_cons near157 (sk_cons near168 (sk_cons near169 sk_nil)))))))))))) 4 99127 1208474800 19 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 3072937, 38671193600, 33), (3, 95261047, 1200015476400, 33), (3, 2953092457, 37201688243200, 33), (3, 3667699, 45922042400, 39), (3, 5021079931, 62913198088000, 39), (3, 166632487, 2082202080400, 43), (3, 6831931967, 85371493771200, 43), (3, 280109210647, 3500232453094000, 43), (3, 4262461, 53172891200, 45), (3, 183285823, 2287642796400, 45), (3, 7881290389, 98369848720000, 45), (3, 338895486727, 4229904703434800, 45)] (sk_cons near182 (sk_cons near188 (sk_cons near189 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 sk_nil)))))))))))) 4 99127 1208474800 31 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 99127 1208474800 45 NB (by decide +kernel) rfl (by decide))))

private theorem near204 : Good 2 70727808389 927537081120000 49 NB :=
  (chkN_sound [] sk_nil 2 70727808389 927537081120000 49 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 2529423659 32876812800000 81 NB :=
  (chkN_sound [] sk_nil 2 2529423659 32876812800000 81 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 15786133055819 205217065497600000 81 NB :=
  (chkN_sound [] sk_nil 2 15786133055819 205217065497600000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near207 : Good 3 32018021 410960160000 21 NB :=
  (good_split (chkN_sound [(2, 70727808389, 927537081120000, 49), (2, 2529423659, 32876812800000, 81), (2, 15786133055819, 205217065497600000, 81)] (sk_cons near204 (sk_cons near205 (sk_cons near206 sk_nil))) 3 32018021 410960160000 21 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32018021 410960160000 81 NB (by decide +kernel) rfl (by decide)))

private theorem near208 : Good 2 1467930208787 19042249973760000 129 NB :=
  (chkN_sound [] sk_nil 2 1467930208787 19042249973760000 129 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 3 11558505581 148767577920000 21 NB :=
  (chkN_sound [(2, 1467930208787, 19042249973760000, 129)] (sk_cons near208 sk_nil) 3 11558505581 148767577920000 21 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 3 52239929 657536256000 33 NB :=
  (chkN_sound [] sk_nil 3 52239929 657536256000 33 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 4 1685159 20548008000 19 NB :=
  (chkN_sound [(3, 32018021, 410960160000, 21), (3, 11558505581, 148767577920000, 21), (3, 52239929, 657536256000, 33)] (sk_cons near207 (sk_cons near209 (sk_cons near210 sk_nil))) 4 1685159 20548008000 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near212 : Good 2 25582398779 335347269504000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 25582398779 335347269504000 49 1289 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25582398779 335347269504000 1289 NB (by decide +kernel) rfl (by decide)))

private theorem near213 : Good 2 33202687777 433156889776000 63 NB :=
  (chkN_sound [] sk_nil 2 33202687777 433156889776000 63 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 2025363954397 26429556677784000 63 NB :=
  (chkN_sound [] sk_nil 2 2025363954397 26429556677784000 63 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 38645751347 503020904256000 73 NB :=
  (chkN_sound [] sk_nil 2 38645751347 503020904256000 73 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 2743848345637 35721470603624000 73 NB :=
  (chkN_sound [] sk_nil 2 2743848345637 35721470603624000 73 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 39734364061 516993707152000 75 NB :=
  (chkN_sound [] sk_nil 2 39734364061 516993707152000 75 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 2900608576453 37747527023544000 75 NB :=
  (chkN_sound [] sk_nil 2 2900608576453 37747527023544000 75 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 43000202203 558912115840000 81 NB :=
  (chkN_sound [] sk_nil 2 43000202203 558912115840000 81 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 45177427631 586857721632000 85 NB :=
  (chkN_sound [] sk_nil 2 45177427631 586857721632000 85 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 48443265773 628776130320000 91 NB :=
  (chkN_sound [] sk_nil 2 48443265773 628776130320000 91 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 4311450653797 55968061999928000 91 NB :=
  (chkN_sound [] sk_nil 2 4311450653797 55968061999928000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near223 : Good 3 544306357 6986401448000 21 NB :=
  (good_split (chkN_sound [(2, 25582398779, 335347269504000, 49), (2, 33202687777, 433156889776000, 63), (2, 2025363954397, 26429556677784000, 63), (2, 38645751347, 503020904256000, 73), (2, 2743848345637, 35721470603624000, 73), (2, 39734364061, 516993707152000, 75), (2, 2900608576453, 37747527023544000, 75), (2, 43000202203, 558912115840000, 81), (2, 45177427631, 586857721632000, 85), (2, 48443265773, 628776130320000, 91), (2, 4311450653797, 55968061999928000, 91)] (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 sk_nil))))))))))) 3 544306357 6986401448000 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 544306357 6986401448000 91 NB (by decide +kernel) rfl (by decide)))

private theorem near224 : Good 2 754952917159 9848730121245600 75 NB :=
  (chkN_sound [] sk_nil 2 754952917159 9848730121245600 75 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 817003841857 10647275806752000 81 NB :=
  (chkN_sound [] sk_nil 2 817003841857 10647275806752000 81 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 1127258465347 14640004234284000 111 NB :=
  (chkN_sound [] sk_nil 2 1127258465347 14640004234284000 111 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 1416829447271 18366550766647200 139 NB :=
  (chkN_sound [] sk_nil 2 1416829447271 18366550766647200 139 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 1437513088837 18632732661816000 141 NB :=
  (chkN_sound [] sk_nil 2 1437513088837 18632732661816000 141 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 1540931296667 19963642137660000 151 NB :=
  (chkN_sound [] sk_nil 2 1540931296667 19963642137660000 151 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 3 10341820783 133090947584400 21 NB :=
  (chkN_sound [(2, 754952917159, 9848730121245600, 75), (2, 817003841857, 10647275806752000, 81), (2, 1127258465347, 14640004234284000, 111), (2, 1416829447271, 18366550766647200, 139), (2, 1437513088837, 18632732661816000, 141), (2, 1540931296667, 19963642137660000, 151)] (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 sk_nil)))))) 3 10341820783 133090947584400 21 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 28332578267 368881996454400 45 NB :=
  (chkN_sound [] sk_nil 2 28332578267 368881996454400 45 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 30968166943 402416723404800 49 NB :=
  (chkN_sound [] sk_nil 2 30968166943 402416723404800 49 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 1455503846321 18921969681763200 49 NB :=
  (chkN_sound [] sk_nil 2 1455503846321 18921969681763200 49 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 1850842147721 24002480814748800 55 NB :=
  (chkN_sound [] sk_nil 2 1850842147721 24002480814748800 55 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 38874932971 503020904256000 61 NB :=
  (chkN_sound [] sk_nil 2 38874932971 503020904256000 61 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 2293621045289 29686617032841600 61 NB :=
  (chkN_sound [] sk_nil 2 2293621045289 29686617032841600 61 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 40192727309 519788267731200 63 NB :=
  (chkN_sound [] sk_nil 2 40192727309 519788267731200 63 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 2451756365849 31715468013340800 63 NB :=
  (chkN_sound [] sk_nil 2 2451756365849 31715468013340800 63 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 3321500628929 42865764724348800 73 NB :=
  (chkN_sound [] sk_nil 2 3321500628929 42865764724348800 73 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 48099493337 620392448582400 75 NB :=
  (chkN_sound [] sk_nil 2 48099493337 620392448582400 75 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 3511263013601 45297032428252800 75 NB :=
  (chkN_sound [] sk_nil 2 3511263013601 45297032428252800 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 3 658897169 8383681737600 25 NB :=
  (good_split (chkN_sound [(2, 28332578267, 368881996454400, 45), (2, 30968166943, 402416723404800, 49), (2, 1455503846321, 18921969681763200, 49), (2, 1850842147721, 24002480814748800, 55), (2, 38874932971, 503020904256000, 61), (2, 2293621045289, 29686617032841600, 61), (2, 40192727309, 519788267731200, 63), (2, 2451756365849, 31715468013340800, 63), (2, 3321500628929, 42865764724348800, 73), (2, 48099493337, 620392448582400, 75), (2, 3511263013601, 45297032428252800, 75)] (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 sk_nil))))))))))) 3 658897169 8383681737600 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 658897169 8383681737600 75 NB (by decide +kernel) rfl (by decide)))

private theorem near243 : Good 2 924432728107 11976788002306400 63 NB :=
  (chkN_sound [] sk_nil 2 924432728107 11976788002306400 63 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 1106288346751 14294876002752800 75 NB :=
  (chkN_sound [] sk_nil 2 1106288346751 14294876002752800 75 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 3 15154634887 193174000037200 25 NB :=
  (chkN_sound [(2, 924432728107, 11976788002306400, 63), (2, 1106288346751, 14294876002752800, 75)] (sk_cons near243 (sk_cons near244 sk_nil)) 3 15154634887 193174000037200 25 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 35723685641 461102495568000 45 NB :=
  (chkN_sound [] sk_nil 2 35723685641 461102495568000 45 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 39046819189 503020904256000 49 NB :=
  (chkN_sound [] sk_nil 2 39046819189 503020904256000 49 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 1835200501883 23652462102204000 49 NB :=
  (chkN_sound [] sk_nil 2 1835200501883 23652462102204000 49 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 2333670534083 30003101018436000 55 NB :=
  (chkN_sound [] sk_nil 2 2333670534083 30003101018436000 55 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 49016219833 628776130320000 61 NB :=
  (chkN_sound [] sk_nil 2 49016219833 628776130320000 61 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 2891956970147 37108271291052000 61 NB :=
  (chkN_sound [] sk_nil 2 2891956970147 37108271291052000 61 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 50677786607 649735334664000 63 NB :=
  (chkN_sound [] sk_nil 2 50677786607 649735334664000 63 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 3091344983027 39644335016676000 63 NB :=
  (chkN_sound [] sk_nil 2 3091344983027 39644335016676000 63 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 4187979053867 53582205905436000 73 NB :=
  (chkN_sound [] sk_nil 2 4187979053867 53582205905436000 73 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 3 830783387 10479602172000 31 NB :=
  (chkN_sound [(2, 35723685641, 461102495568000, 45), (2, 39046819189, 503020904256000, 49), (2, 1835200501883, 23652462102204000, 49), (2, 2333670534083, 30003101018436000, 55), (2, 49016219833, 628776130320000, 61), (2, 2891956970147, 37108271291052000, 61), (2, 50677786607, 649735334664000, 63), (2, 3091344983027, 39644335016676000, 63), (2, 4187979053867, 53582205905436000, 73)] (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 sk_nil))))))))) 3 830783387 10479602172000 31 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 3 24092718223 304257783060400 31 NB :=
  (chkN_sound [] sk_nil 3 24092718223 304257783060400 31 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 52396648787 670694539008000 61 NB :=
  (chkN_sound [] sk_nil 2 52396648787 670694539008000 61 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 3091402278433 39582156043788800 61 NB :=
  (chkN_sound [] sk_nil 2 3091402278433 39582156043788800 61 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 3304541188753 42287290684454400 63 NB :=
  (chkN_sound [] sk_nil 2 3304541188753 42287290684454400 63 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 4476805195513 57154352965798400 73 NB :=
  (chkN_sound [] sk_nil 2 4476805195513 57154352965798400 73 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 3 888078793 11178242316800 33 NB :=
  (chkN_sound [(2, 52396648787, 670694539008000, 61), (2, 3091402278433, 39582156043788800, 61), (2, 3304541188753, 42287290684454400, 63), (2, 4476805195513, 57154352965798400, 73)] (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 sk_nil)))) 3 888078793 11178242316800 33 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 3 1059965011 13274162751200 39 NB :=
  (chkN_sound [] sk_nil 3 1059965011 13274162751200 39 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 3 1174555823 14671443040800 43 NB :=
  (chkN_sound [] sk_nil 3 1174555823 14671443040800 43 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 3 48156788743 601878484745200 43 NB :=
  (chkN_sound [] sk_nil 3 48156788743 601878484745200 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near265 : Good 4 28647703 349320072400 19 NB :=
  (good_split (chkN_sound [(3, 544306357, 6986401448000, 21), (3, 10341820783, 133090947584400, 21), (3, 658897169, 8383681737600, 25), (3, 15154634887, 193174000037200, 25), (3, 830783387, 10479602172000, 31), (3, 24092718223, 304257783060400, 31), (3, 888078793, 11178242316800, 33), (3, 1059965011, 13274162751200, 39), (3, 1174555823, 14671443040800, 43), (3, 48156788743, 601878484745200, 43)] (sk_cons near223 (sk_cons near230 (sk_cons near242 (sk_cons near245 (sk_cons near255 (sk_cons near256 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 sk_nil)))))))))) 4 28647703 349320072400 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 28647703 349320072400 43 NB (by decide +kernel) rfl (by decide)))

private theorem near266 : Good 3 240096398843 3028607153364000 31 NB :=
  (chkN_sound [] sk_nil 3 240096398843 3028607153364000 31 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 3 256654771177 3230514296921600 33 NB :=
  (chkN_sound [] sk_nil 3 256654771177 3230514296921600 33 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 4 8279186167 100953571778800 19 NB :=
  (chkN_sound [(3, 240096398843, 3028607153364000, 31), (3, 256654771177, 3230514296921600, 33)] (sk_cons near266 (sk_cons near267 sk_nil)) 4 8279186167 100953571778800 19 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 4 140746164839 1716210724176000 19 NB :=
  (chkN_sound [] sk_nil 4 140746164839 1716210724176000 19 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 6814683869 88148278827648 63 NB :=
  (chkN_sound [] sk_nil 2 6814683869 88148278827648 63 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 563161006289 7269389510415552 73 NB :=
  (chkN_sound [] sk_nil 2 563161006289 7269389510415552 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near272 : Good 3 111716129 1421746432704 25 NB :=
  (good_split (chkN_sound [(2, 6814683869, 88148278827648, 63), (2, 563161006289, 7269389510415552, 73)] (sk_cons near270 (sk_cons near271 sk_nil)) 3 111716129 1421746432704 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 111716129 1421746432704 73 NB (by decide +kernel) rfl (by decide)))

private theorem near273 : Good 2 95070425779 1244857480701744 39 NB :=
  (chkN_sound [] sk_nil 2 95070425779 1244857480701744 39 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 3 2569470967 32759407386888 25 NB :=
  (chkN_sound [(2, 95070425779, 1244857480701744, 39)] (sk_cons near273 sk_nil) 3 2569470967 32759407386888 25 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 3 140859467 1777183040880 31 NB :=
  (chkN_sound [] sk_nil 3 140859467 1777183040880 31 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 14219622334183 182706916123184856 61 NB :=
  (chkN_sound [] sk_nil 2 14219622334183 182706916123184856 61 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 249180397123 3199047952453392 63 NB :=
  (chkN_sound [] sk_nil 2 249180397123 3199047952453392 63 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 15200004224503 195193522647277128 63 NB :=
  (chkN_sound [] sk_nil 2 15200004224503 195193522647277128 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near279 : Good 3 4084924543 51597547620216 31 NB :=
  (good_split (chkN_sound [(2, 14219622334183, 182706916123184856, 61), (2, 249180397123, 3199047952453392, 63), (2, 15200004224503, 195193522647277128, 63)] (sk_cons near276 (sk_cons near277 (sk_cons near278 sk_nil))) 3 4084924543 51597547620216 31 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4084924543 51597547620216 71 NB (by decide +kernel) rfl (by decide)))

private theorem near280 : Good 3 150573913 1895661910272 33 NB :=
  (chkN_sound [] sk_nil 3 150573913 1895661910272 33 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 3 4667791303 58824758653128 33 NB :=
  (chkN_sound [] sk_nil 3 4667791303 58824758653128 33 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 3 179717251 2251098518448 39 NB :=
  (chkN_sound [] sk_nil 3 179717251 2251098518448 39 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 3 8164991863 102069545981208 43 NB :=
  (chkN_sound [] sk_nil 3 8164991863 102069545981208 43 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 4 4857223 59239434696 19 NB :=
  (chkN_sound [(3, 111716129, 1421746432704, 25), (3, 2569470967, 32759407386888, 25), (3, 140859467, 1777183040880, 31), (3, 4084924543, 51597547620216, 31), (3, 150573913, 1895661910272, 33), (3, 4667791303, 58824758653128, 33), (3, 179717251, 2251098518448, 39), (3, 8164991863, 102069545981208, 43)] (sk_cons near272 (sk_cons near274 (sk_cons near275 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 sk_nil)))))))) 4 4857223 59239434696 19 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 3 43515860857 547957438369536 33 NB :=
  (chkN_sound [] sk_nil 3 43515860857 547957438369536 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near286 : Good 4 1403737447 17123669949048 19 NB :=
  (good_split (chkN_sound [(3, 43515860857, 547957438369536, 33)] (sk_cons near285 sk_nil) 4 1403737447 17123669949048 19 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1403737447 17123669949048 47 NB (by decide +kernel) rfl (by decide)))

private theorem near287 : Good 4 405680122183 4948744088596776 19 NB :=
  (chkN_sound [] sk_nil 4 405680122183 4948744088596776 19 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 63879053987 837840813858360 43 NB :=
  (chkN_sound [] sk_nil 2 63879053987 837840813858360 43 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 1634026961 21395818810080 45 NB :=
  (chkN_sound [] sk_nil 2 1634026961 21395818810080 45 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 191561160707 2486291399453160 73 NB :=
  (chkN_sound [] sk_nil 2 191561160707 2486291399453160 73 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 2774045771 35983877089680 75 NB :=
  (chkN_sound [] sk_nil 2 2774045771 35983877089680 75 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 3002049533 38901488745600 81 NB :=
  (chkN_sound [] sk_nil 2 3002049533 38901488745600 81 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 301002966467 3895497829262520 91 NB :=
  (chkN_sound [] sk_nil 2 301002966467 3895497829262520 91 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 387644396027 5010025481823960 103 NB :=
  (chkN_sound [] sk_nil 2 387644396027 5010025481823960 103 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 3914064581 50571935369280 105 NB :=
  (chkN_sound [] sk_nil 2 3914064581 50571935369280 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near296 : Good 3 38000627 486268609320 21 NB :=
  (good_split (chkN_sound [(2, 63879053987, 837840813858360, 43), (2, 1634026961, 21395818810080, 45), (2, 191561160707, 2486291399453160, 73), (2, 2774045771, 35983877089680, 75), (2, 3002049533, 38901488745600, 81), (2, 301002966467, 3895497829262520, 91), (2, 387644396027, 5010025481823960, 103), (2, 3914064581, 50571935369280, 105)] (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 sk_nil)))))))) 3 38000627 486268609320 21 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38000627 486268609320 113 NB (by decide +kernel) rfl (by decide)))

private theorem near297 : Good 3 13718226347 176029236573840 21 NB :=
  (chkN_sound [] sk_nil 3 13718226347 176029236573840 21 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 3 159016623731 1979113239932400 45 NB :=
  (chkN_sound [] sk_nil 3 159016623731 1979113239932400 45 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 3 4418072897 54875412561762 49 NB :=
  (chkN_sound [] sk_nil 3 4418072897 54875412561762 49 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 4 2000033 24313430466 19 NB :=
  (chkN_sound [(3, 38000627, 486268609320, 21), (3, 13718226347, 176029236573840, 21), (3, 159016623731, 1979113239932400, 45), (3, 4418072897, 54875412561762, 49)] (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 sk_nil)))) 4 2000033 24313430466 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near301 : Good 2 30362500973 398091901496640 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 30362500973 398091901496640 49 1449 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30362500973 398091901496640 1449 2137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30362500973 398091901496640 2137 NB (by decide +kernel) rfl (by decide))))

private theorem near302 : Good 2 39406650199 514202039433160 63 NB :=
  (chkN_sound [] sk_nil 2 39406650199 514202039433160 63 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 2403805662139 31374617986703940 63 NB :=
  (chkN_sound [] sk_nil 2 2403805662139 31374617986703940 63 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 45866756789 597137852244960 73 NB :=
  (chkN_sound [] sk_nil 2 45866756789 597137852244960 73 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 3256539732019 42405081090673340 73 NB :=
  (chkN_sound [] sk_nil 2 3256539732019 42405081090673340 73 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 47158778107 613725014807320 75 NB :=
  (chkN_sound [] sk_nil 2 47158778107 613725014807320 75 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 3442590801811 44810219662215540 75 NB :=
  (chkN_sound [] sk_nil 2 3442590801811 44810219662215540 75 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 51034842061 663486502494400 81 NB :=
  (chkN_sound [] sk_nil 2 51034842061 663486502494400 81 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 57494948651 746422315306200 91 NB :=
  (chkN_sound [] sk_nil 2 57494948651 746422315306200 91 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 5117050429939 66439879643532980 91 NB :=
  (chkN_sound [] sk_nil 2 5117050429939 66439879643532980 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near311 : Good 3 646010659 8293581281180 21 NB :=
  (good_split (chkN_sound [(2, 30362500973, 398091901496640, 49), (2, 39406650199, 514202039433160, 63), (2, 2403805662139, 31374617986703940, 63), (2, 45866756789, 597137852244960, 73), (2, 3256539732019, 42405081090673340, 73), (2, 47158778107, 613725014807320, 75), (2, 3442590801811, 44810219662215540, 75), (2, 51034842061, 663486502494400, 81), (2, 57494948651, 746422315306200, 91), (2, 5117050429939, 66439879643532980, 91)] (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 sk_nil)))))))))) 3 646010659 8293581281180 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 646010659 8293581281180 91 NB (by decide +kernel) rfl (by decide)))

private theorem near312 : Good 2 969661999159 12639417872518320 81 NB :=
  (chkN_sound [] sk_nil 2 969661999159 12639417872518320 81 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 1264242859663 16431243234273816 105 NB :=
  (chkN_sound [] sk_nil 2 1264242859663 16431243234273816 105 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 1337888074789 17379199574712690 111 NB :=
  (chkN_sound [] sk_nil 2 1337888074789 17379199574712690 111 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 1607920530251 20855039489655228 133 NB :=
  (chkN_sound [] sk_nil 2 1607920530251 20855039489655228 133 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 1681565745377 21802995830094102 139 NB :=
  (chkN_sound [] sk_nil 2 1681565745377 21802995830094102 139 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 1706114150419 22118981276907060 141 NB :=
  (chkN_sound [] sk_nil 2 1706114150419 22118981276907060 141 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 1828856175629 23698908510971850 151 NB :=
  (chkN_sound [] sk_nil 2 1828856175629 23698908510971850 151 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near319 : Good 3 12274202521 157992723406479 21 NB :=
  (good_split (chkN_sound [(2, 969661999159, 12639417872518320, 81), (2, 1264242859663, 16431243234273816, 105), (2, 1337888074789, 17379199574712690, 111), (2, 1607920530251, 20855039489655228, 133), (2, 1681565745377, 21802995830094102, 139), (2, 1706114150419, 22118981276907060, 141), (2, 1828856175629, 23698908510971850, 151)] (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 sk_nil))))))) 3 12274202521 157992723406479 21 155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12274202521 157992723406479 155 NB (by decide +kernel) rfl (by decide)))

private theorem near320 : Good 2 33626554829 437901091646304 45 NB :=
  (chkN_sound [] sk_nil 2 33626554829 437901091646304 45 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 1445941857647 18839699238328488 45 NB :=
  (chkN_sound [] sk_nil 2 1445941857647 18839699238328488 45 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 1727466502727 22462335541947912 49 NB :=
  (chkN_sound [] sk_nil 2 1727466502727 22462335541947912 49 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 2196674244527 28493427849622008 55 NB :=
  (chkN_sound [] sk_nil 2 2196674244527 28493427849622008 55 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 46138761277 597137852244960 61 NB :=
  (chkN_sound [] sk_nil 2 46138761277 597137852244960 61 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 2722186915343 35241085579990056 61 NB :=
  (chkN_sound [] sk_nil 2 2722186915343 35241085579990056 61 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 47702787083 617042447319792 63 NB :=
  (chkN_sound [] sk_nil 2 47702787083 617042447319792 63 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 2909870012063 37649541584044728 63 NB :=
  (chkN_sound [] sk_nil 2 2909870012063 37649541584044728 63 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 3942127044023 50886097308808008 73 NB :=
  (chkN_sound [] sk_nil 2 3942127044023 50886097308808008 73 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 57086941919 736470017768784 75 NB :=
  (chkN_sound [] sk_nil 2 57086941919 736470017768784 75 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 4167346760087 53772263594658648 75 NB :=
  (chkN_sound [] sk_nil 2 4167346760087 53772263594658648 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near331 : Good 3 782012903 9952297537416 25 NB :=
  (good_split (chkN_sound [(2, 33626554829, 437901091646304, 45), (2, 1445941857647, 18839699238328488, 45), (2, 1727466502727, 22462335541947912, 49), (2, 2196674244527, 28493427849622008, 55), (2, 46138761277, 597137852244960, 61), (2, 2722186915343, 35241085579990056, 61), (2, 47702787083, 617042447319792, 63), (2, 2909870012063, 37649541584044728, 63), (2, 3942127044023, 50886097308808008, 73), (2, 57086941919, 736470017768784, 75), (2, 4167346760087, 53772263594658648, 75)] (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 sk_nil))))))))))) 3 782012903 9952297537416 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 782012903 9952297537416 75 NB (by decide +kernel) rfl (by decide)))

private theorem near332 : Good 2 1097164102909 14217686390326874 63 NB :=
  (chkN_sound [] sk_nil 2 1097164102909 14217686390326874 63 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 3 17986296769 229317522424627 25 NB :=
  (chkN_sound [(2, 1097164102909, 14217686390326874, 63)] (sk_cons near332 sk_nil) 3 17986296769 229317522424627 25 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 62187026069 796183802993280 61 NB :=
  (chkN_sound [] sk_nil 2 62187026069 796183802993280 61 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 3669034538071 46988114106653408 61 NB :=
  (chkN_sound [] sk_nil 2 3669034538071 46988114106653408 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near336 : Good 3 1054017391 13269730049888 33 NB :=
  (good_split (chkN_sound [(2, 62187026069, 796183802993280, 61), (2, 3669034538071, 46988114106653408, 61)] (sk_cons near334 (sk_cons near335 sk_nil)) 3 1054017391 13269730049888 33 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1054017391 13269730049888 61 NB (by decide +kernel) rfl (by decide)))

private theorem near337 : Good 3 1258020757 15757804434242 39 NB :=
  (chkN_sound [] sk_nil 3 1258020757 15757804434242 39 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 3 1462024123 18245878818596 45 NB :=
  (chkN_sound [] sk_nil 3 1462024123 18245878818596 45 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 4 34000561 414679064059 19 NB :=
  (chkN_sound [(3, 646010659, 8293581281180, 21), (3, 12274202521, 157992723406479, 21), (3, 782012903, 9952297537416, 25), (3, 17986296769, 229317522424627, 25), (3, 1054017391, 13269730049888, 33), (3, 1258020757, 15757804434242, 39), (3, 1462024123, 18245878818596, 45)] (sk_cons near311 (sk_cons near319 (sk_cons near331 (sk_cons near333 (sk_cons near336 (sk_cons near337 (sk_cons near338 sk_nil))))))) 4 34000561 414679064059 19 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 3 10982181203 141017896702800 21 NB :=
  (chkN_sound [] sk_nil 3 10982181203 141017896702800 21 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 4 578009537 7050894835140 19 NB :=
  (chkN_sound [(3, 10982181203, 141017896702800, 21)] (sk_cons near340 sk_nil) 4 578009537 7050894835140 19 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 3 363567998773 4554929391853646 39 NB :=
  (chkN_sound [] sk_nil 3 363567998773 4554929391853646 39 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 3 461829620063 5753595021288816 49 NB :=
  (chkN_sound [] sk_nil 3 461829620063 5753595021288816 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near344 : Good 4 9826162129 119866562943517 19 NB :=
  (good_split (chkN_sound [(3, 363567998773, 4554929391853646, 39), (3, 461829620063, 5753595021288816, 49)] (sk_cons near342 (sk_cons near343 sk_nil)) 4 9826162129 119866562943517 19 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 9826162129 119866562943517 55 NB (by decide +kernel) rfl (by decide)))

private theorem near345 : Good 2 11438188727 149770887552000 45 NB :=
  (chkN_sound [] sk_nil 2 11438188727 149770887552000 45 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 16226267729 211040796096000 63 NB :=
  (chkN_sound [] sk_nil 2 16226267729 211040796096000 63 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 1340928124949 17404057910304000 73 NB :=
  (chkN_sound [] sk_nil 2 1340928124949 17404057910304000 73 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 19418320397 251887401792000 75 NB :=
  (chkN_sound [] sk_nil 2 19418320397 251887401792000 75 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 21014346731 272310704640000 81 NB :=
  (chkN_sound [] sk_nil 2 21014346731 272310704640000 81 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 2713510772189 35070214873824000 103 NB :=
  (chkN_sound [] sk_nil 2 2713510772189 35070214873824000 103 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 27398452067 354003916032000 105 NB :=
  (chkN_sound [] sk_nil 2 27398452067 354003916032000 105 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 28994478401 374427218880000 111 NB :=
  (chkN_sound [] sk_nil 2 28994478401 374427218880000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near353 : Good 3 266004389 3403883808000 21 NB :=
  (good_split (chkN_sound [(2, 11438188727, 149770887552000, 45), (2, 16226267729, 211040796096000, 63), (2, 1340928124949, 17404057910304000, 73), (2, 19418320397, 251887401792000, 75), (2, 21014346731, 272310704640000, 81), (2, 2713510772189, 35070214873824000, 103), (2, 27398452067, 354003916032000, 105), (2, 28994478401, 374427218880000, 111)] (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 sk_nil)))))))) 3 266004389 3403883808000 21 117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 266004389 3403883808000 117 NB (by decide +kernel) rfl (by decide)))

private theorem near354 : Good 3 434007161 5446214092800 33 NB :=
  (chkN_sound [] sk_nil 3 434007161 5446214092800 33 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 4 14000231 170194190400 19 NB :=
  (chkN_sound [(3, 266004389, 3403883808000, 21), (3, 434007161, 5446214092800, 33)] (sk_cons near353 (sk_cons near354 sk_nil)) 4 14000231 170194190400 19 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 275846551393 3599418022304000 63 NB :=
  (chkN_sound [] sk_nil 2 275846551393 3599418022304000 63 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 321067297523 4179969316224000 73 NB :=
  (chkN_sound [] sk_nil 2 321067297523 4179969316224000 73 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 330111446749 4296079575008000 75 NB :=
  (chkN_sound [] sk_nil 2 330111446749 4296079575008000 75 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 357243894427 4644410351360000 81 NB :=
  (chkN_sound [] sk_nil 2 357243894427 4644410351360000 81 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 375332192879 4876630868928000 85 NB :=
  (chkN_sound [] sk_nil 2 375332192879 4876630868928000 85 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 402464640557 5224961645280000 91 NB :=
  (chkN_sound [] sk_nil 2 402464640557 5224961645280000 91 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 465773685139 6037733456768000 105 NB :=
  (chkN_sound [] sk_nil 2 465773685139 6037733456768000 105 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 492906132817 6386064233120000 111 NB :=
  (chkN_sound [] sk_nil 2 492906132817 6386064233120000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near364 : Good 3 4522074613 58055129392000 21 NB :=
  (good_split (chkN_sound [(2, 275846551393, 3599418022304000, 63), (2, 321067297523, 4179969316224000, 73), (2, 330111446749, 4296079575008000, 75), (2, 357243894427, 4644410351360000, 81), (2, 375332192879, 4876630868928000, 85), (2, 402464640557, 5224961645280000, 91), (2, 465773685139, 6037733456768000, 105), (2, 492906132817, 6386064233120000, 111)] (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 sk_nil)))))))) 3 4522074613 58055129392000 21 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4522074613 58055129392000 111 NB (by decide +kernel) rfl (by decide)))

private theorem near365 : Good 2 12092265519089 157236512445292800 49 NB :=
  (chkN_sound [] sk_nil 2 12092265519089 157236512445292800 49 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 15376719711689 199454202539155200 55 NB :=
  (chkN_sound [] sk_nil 2 15376719711689 199454202539155200 55 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 322971328939 4179969316224000 61 NB :=
  (chkN_sound [] sk_nil 2 322971328939 4179969316224000 61 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 19055308407401 246687855812486400 61 NB :=
  (chkN_sound [] sk_nil 2 19055308407401 246687855812486400 61 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 333919509581 4319301626764800 63 NB :=
  (chkN_sound [] sk_nil 2 333919509581 4319301626764800 63 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 20369090084441 263547065387923200 63 NB :=
  (chkN_sound [] sk_nil 2 20369090084441 263547065387923200 63 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 27594889308161 356203051897555200 73 NB :=
  (chkN_sound [] sk_nil 2 27594889308161 356203051897555200 73 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 399608593433 5155295490009600 75 NB :=
  (chkN_sound [] sk_nil 2 399608593433 5155295490009600 75 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 432453135359 5573292421632000 81 NB :=
  (chkN_sound [] sk_nil 2 432453135359 5573292421632000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near374 : Good 3 5474090321 69666155270400 25 NB :=
  (good_split (chkN_sound [(2, 12092265519089, 157236512445292800, 49), (2, 15376719711689, 199454202539155200, 55), (2, 322971328939, 4179969316224000, 61), (2, 19055308407401, 246687855812486400, 61), (2, 333919509581, 4319301626764800, 63), (2, 20369090084441, 263547065387923200, 63), (2, 27594889308161, 356203051897555200, 73), (2, 399608593433, 5155295490009600, 75), (2, 432453135359, 5573292421632000, 81)] (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 sk_nil))))))))) 3 5474090321 69666155270400 25 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5474090321 69666155270400 81 NB (by decide +kernel) rfl (by decide)))

private theorem near375 : Good 2 24026258426723 308359819765608000 61 NB :=
  (chkN_sound [] sk_nil 2 24026258426723 308359819765608000 61 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 421028946863 5399127033456000 63 NB :=
  (chkN_sound [] sk_nil 2 421028946863 5399127033456000 63 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 3 6902113883 87082694088000 31 NB :=
  (chkN_sound [(2, 24026258426723, 308359819765608000, 61), (2, 421028946863, 5399127033456000, 63)] (sk_cons near375 (sk_cons near376 sk_nil)) 3 6902113883 87082694088000 31 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 3 200161302607 2528300885021600 31 NB :=
  (chkN_sound [] sk_nil 3 200161302607 2528300885021600 31 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 3 7378121737 92888207027200 33 NB :=
  (chkN_sound [] sk_nil 3 7378121737 92888207027200 33 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 3 228721773847 2882437174312800 33 NB :=
  (chkN_sound [] sk_nil 3 228721773847 2882437174312800 33 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 3 8806145299 110304745844800 39 NB :=
  (chkN_sound [] sk_nil 3 8806145299 110304745844800 39 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 3 9758161007 121915771723200 43 NB :=
  (chkN_sound [] sk_nil 3 9758161007 121915771723200 43 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 3 400084601287 5001449397120800 43 NB :=
  (chkN_sound [] sk_nil 3 400084601287 5001449397120800 43 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 3 10234168861 127721284662400 45 NB :=
  (chkN_sound [] sk_nil 3 10234168861 127721284662400 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near385 : Good 4 238003927 2902756469600 19 NB :=
  (good_split (chkN_sound [(3, 4522074613, 58055129392000, 21), (3, 5474090321, 69666155270400, 25), (3, 6902113883, 87082694088000, 31), (3, 200161302607, 2528300885021600, 31), (3, 7378121737, 92888207027200, 33), (3, 228721773847, 2882437174312800, 33), (3, 8806145299, 110304745844800, 39), (3, 9758161007, 121915771723200, 43), (3, 400084601287, 5001449397120800, 43), (3, 10234168861, 127721284662400, 45)] (sk_cons near364 (sk_cons near374 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 sk_nil)))))))))) 4 238003927 2902756469600 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 238003927 2902756469600 45 NB (by decide +kernel) rfl (by decide)))

private theorem near386 : Good 4 4046066759 49356315216000 19 NB :=
  (chkN_sound [] sk_nil 4 4046066759 49356315216000 19 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 4 68783134903 839066813904800 19 NB :=
  (chkN_sound [] sk_nil 4 68783134903 839066813904800 19 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 4 1666027489 20319298308387 19 NB :=
  (chkN_sound [] sk_nil 4 1666027489 20319298308387 19 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 4 481481944321 5873468570633781 19 NB :=
  (chkN_sound [] sk_nil 4 481481944321 5873468570633781 19 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 3 13034215061 166790334934080 21 NB :=
  (chkN_sound [] sk_nil 3 13034215061 166790334934080 21 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 4 686011319 8339516746704 19 NB :=
  (chkN_sound [(3, 13034215061, 166790334934080, 21)] (sk_cons near390 sk_nil) 4 686011319 8339516746704 19 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 3 361527965113 4551522917756672 33 NB :=
  (chkN_sound [] sk_nil 3 361527965113 4551522917756672 33 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 3 501474274189 6258344011915424 45 NB :=
  (chkN_sound [] sk_nil 3 501474274189 6258344011915424 45 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 3 548123043881 6827284376635008 49 NB :=
  (chkN_sound [] sk_nil 3 548123043881 6827284376635008 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near395 : Good 4 11662192423 142235091179896 19 NB :=
  (good_split (chkN_sound [(3, 361527965113, 4551522917756672, 33), (3, 501474274189, 6258344011915424, 45), (3, 548123043881, 6827284376635008, 49)] (sk_cons near392 (sk_cons near393 (sk_cons near394 sk_nil))) 4 11662192423 142235091179896 19 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 11662192423 142235091179896 55 NB (by decide +kernel) rfl (by decide)))

private theorem near396 : Good 4 198257271191 2418459856544160 19 NB :=
  (chkN_sound [] sk_nil 4 198257271191 2418459856544160 19 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 4 4802079233 58376617404066 19 NB :=
  (chkN_sound [] sk_nil 4 4802079233 58376617404066 19 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 4 81635346961 995645641280459 19 NB :=
  (chkN_sound [] sk_nil 4 81635346961 995645641280459 19 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 4 571447428727 6969519491984400 19 NB :=
  (chkN_sound [] sk_nil 4 571447428727 6969519491984400 19 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 4 235301882417 2860454254216338 19 NB :=
  (chkN_sound [] sk_nil 4 235301882417 2860454254216338 19 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 126058331 1645730112000 31 NB :=
  (chkN_sound [] sk_nil 2 126058331 1645730112000 31 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 106015056371 1384115708352000 31 NB :=
  (chkN_sound [] sk_nil 2 106015056371 1384115708352000 31 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 4646621 60463104000 33 NB :=
  (chkN_sound [] sk_nil 2 4646621 60463104000 33 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 4465402781 58165506048000 33 NB :=
  (chkN_sound [] sk_nil 2 4465402781 58165506048000 33 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 138427486211 1803132576960000 33 NB :=
  (chkN_sound [] sk_nil 2 138427486211 1803132576960000 33 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 280919866451 3639540645312000 39 NB :=
  (chkN_sound [] sk_nil 2 280919866451 3639540645312000 39 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 251966771 3255560256000 43 NB :=
  (chkN_sound [] sk_nil 2 251966771 3255560256000 43 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 423556142051 5472676148160000 43 NB :=
  (chkN_sound [] sk_nil 2 423556142051 5472676148160000 43 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 6445313 83136768000 45 NB :=
  (chkN_sound [] sk_nil 2 6445313 83136768000 45 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 277148459 3576770496000 45 NB :=
  (chkN_sound [] sk_nil 2 277148459 3576770496000 45 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 11917383737 153803020800000 45 NB :=
  (chkN_sound [] sk_nil 2 11917383737 153803020800000 45 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 512447500691 6613531783872000 45 NB :=
  (chkN_sound [] sk_nil 2 512447500691 6613531783872000 45 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 22035242529713 284381868595968000 45 NB :=
  (chkN_sound [] sk_nil 2 22035242529713 284381868595968000 45 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 30784463689 394748490240000 61 NB :=
  (chkN_sound [] sk_nil 2 30784463689 394748490240000 61 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 1816283357651 23290162813632000 61 NB :=
  (chkN_sound [] sk_nil 2 1816283357651 23290162813632000 61 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 9143351 117147264000 63 NB :=
  (chkN_sound [] sk_nil 2 9143351 117147264000 63 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 557744411 7147872576000 63 NB :=
  (chkN_sound [] sk_nil 2 557744411 7147872576000 63 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 34022409071 436022116608000 63 NB :=
  (chkN_sound [] sk_nil 2 34022409071 436022116608000 63 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 10042697 128484096000 69 NB :=
  (chkN_sound [] sk_nil 2 10042697 128484096000 69 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 45081666833 576893591040000 69 NB :=
  (chkN_sound [] sk_nil 2 45081666833 576893591040000 69 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 3020471677811 38651872489152000 69 NB :=
  (chkN_sound [] sk_nil 2 3020471677811 38651872489152000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near422 : Good 3 149891 1889472000 25 NB :=
  (good_split (chkN_sound [(2, 126058331, 1645730112000, 31), (2, 106015056371, 1384115708352000, 31), (2, 4646621, 60463104000, 33), (2, 4465402781, 58165506048000, 33), (2, 138427486211, 1803132576960000, 33), (2, 280919866451, 3639540645312000, 39), (2, 251966771, 3255560256000, 43), (2, 423556142051, 5472676148160000, 43), (2, 6445313, 83136768000, 45), (2, 277148459, 3576770496000, 45), (2, 11917383737, 153803020800000, 45), (2, 512447500691, 6613531783872000, 45), (2, 22035242529713, 284381868595968000, 45)] (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 sk_nil))))))))))))) 3 149891 1889472000 25 45 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 30784463689, 394748490240000, 61), (2, 1816283357651, 23290162813632000, 61), (2, 9143351, 117147264000, 63), (2, 557744411, 7147872576000, 63), (2, 34022409071, 436022116608000, 63), (2, 10042697, 128484096000, 69), (2, 45081666833, 576893591040000, 69), (2, 3020471677811, 38651872489152000, 69)] (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 sk_nil)))))))) 3 149891 1889472000 45 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 149891 1889472000 69 NB (by decide +kernel) rfl (by decide))))

private theorem near423 : Good 2 2899341613 37920364664000 31 NB :=
  (chkN_sound [] sk_nil 2 2899341613 37920364664000 31 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 2438346296533 31892332779944000 31 NB :=
  (chkN_sound [] sk_nil 2 2438346296533 31892332779944000 31 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 106872283 1393170688000 33 NB :=
  (chkN_sound [] sk_nil 2 106872283 1393170688000 33 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 3313040773 43231827912000 33 NB :=
  (chkN_sound [] sk_nil 2 3313040773 43231827912000 33 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 102704263963 1340230201856000 33 NB :=
  (chkN_sound [] sk_nil 2 102704263963 1340230201856000 33 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 3183832182853 41547179794120000 33 NB :=
  (chkN_sound [] sk_nil 2 3183832182853 41547179794120000 33 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 6461156928373 83861082369064000 39 NB :=
  (chkN_sound [] sk_nil 2 6461156928373 83861082369064000 39 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 5795235733 75013534232000 43 NB :=
  (chkN_sound [] sk_nil 2 5795235733 75013534232000 43 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 148242199 1915609696000 45 NB :=
  (chkN_sound [] sk_nil 2 148242199 1915609696000 45 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 6374414557 82414753512000 45 NB :=
  (chkN_sound [] sk_nil 2 6374414557 82414753512000 45 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 274099825951 3543877937600000 45 NB :=
  (chkN_sound [] sk_nil 2 274099825951 3543877937600000 45 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 11786292515893 152386794853384000 45 NB :=
  (chkN_sound [] sk_nil 2 11786292515893 152386794853384000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near435 : Good 3 3447493 43536584000 25 NB :=
  (good_split (chkN_sound [(2, 2899341613, 37920364664000, 31), (2, 2438346296533, 31892332779944000, 31), (2, 106872283, 1393170688000, 33), (2, 3313040773, 43231827912000, 33), (2, 102704263963, 1340230201856000, 33), (2, 3183832182853, 41547179794120000, 33), (2, 6461156928373, 83861082369064000, 39), (2, 5795235733, 75013534232000, 43), (2, 148242199, 1915609696000, 45), (2, 6374414557, 82414753512000, 45), (2, 274099825951, 3543877937600000, 45), (2, 11786292515893, 152386794853384000, 45)] (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 sk_nil)))))))))))) 3 3447493 43536584000 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3447493 43536584000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near436 : Good 2 66684857099 872236959360000 31 NB :=
  (chkN_sound [] sk_nil 2 66684857099 872236959360000 31 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 76199937779 994410218880000 33 NB :=
  (chkN_sound [] sk_nil 2 76199937779 994410218880000 33 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 2362198071149 30827718205440000 33 NB :=
  (chkN_sound [] sk_nil 2 2362198071149 30827718205440000 33 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 133290421859 1725446935680000 43 NB :=
  (chkN_sound [] sk_nil 2 133290421859 1725446935680000 43 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 3409570577 44062487040000 45 NB :=
  (chkN_sound [] sk_nil 2 3409570577 44062487040000 45 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 146611534811 1895688362880000 45 NB :=
  (chkN_sound [] sk_nil 2 146611534811 1895688362880000 45 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 6304295996873 81515601024000000 45 NB :=
  (chkN_sound [] sk_nil 2 6304295996873 81515601024000000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near443 : Good 3 79292339 1001420160000 25 NB :=
  (good_split (chkN_sound [(2, 66684857099, 872236959360000, 31), (2, 76199937779, 994410218880000, 33), (2, 2362198071149, 30827718205440000, 33), (2, 133290421859, 1725446935680000, 43), (2, 3409570577, 44062487040000, 45), (2, 146611534811, 1895688362880000, 45), (2, 6304295996873, 81515601024000000, 45)] (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 sk_nil))))))) 3 79292339 1001420160000 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 79292339 1001420160000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near444 : Good 2 1752598568917 22871513211144000 33 NB :=
  (chkN_sound [] sk_nil 2 1752598568917 22871513211144000 33 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 2496677878093 32407068568056000 39 NB :=
  (chkN_sound [] sk_nil 2 2496677878093 32407068568056000 39 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 74772675677 967375181136000 43 NB :=
  (chkN_sound [] sk_nil 2 74772675677 967375181136000 43 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 3065679702757 39685415168984000 43 NB :=
  (chkN_sound [] sk_nil 2 3065679702757 39685415168984000 43 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 78420123271 1013440665952000 45 NB :=
  (chkN_sound [] sk_nil 2 78420123271 1013440665952000 45 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 3372065300653 43600981378344000 45 NB :=
  (chkN_sound [] sk_nil 2 3372065300653 43600981378344000 45 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 85715018459 1105571635584000 49 NB :=
  (chkN_sound [] sk_nil 2 85715018459 1105571635584000 49 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 4028605867573 51984899614856000 49 NB :=
  (chkN_sound [] sk_nil 2 4028605867573 51984899614856000 49 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 5122840145773 65942741514104000 55 NB :=
  (chkN_sound [] sk_nil 2 5122840145773 65942741514104000 55 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 107599704023 1381964544480000 61 NB :=
  (chkN_sound [] sk_nil 2 107599704023 1381964544480000 61 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 6348382537357 81558940866728000 61 NB :=
  (chkN_sound [] sk_nil 2 6348382537357 81558940866728000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near455 : Good 3 1823723797 23032742408000 25 NB :=
  (good_split (chkN_sound [(2, 1752598568917, 22871513211144000, 33), (2, 2496677878093, 32407068568056000, 39), (2, 74772675677, 967375181136000, 43), (2, 3065679702757, 39685415168984000, 43), (2, 78420123271, 1013440665952000, 45), (2, 3372065300653, 43600981378344000, 45), (2, 85715018459, 1105571635584000, 49), (2, 4028605867573, 51984899614856000, 49), (2, 5122840145773, 65942741514104000, 55), (2, 107599704023, 1381964544480000, 61), (2, 6348382537357, 81558940866728000, 61)] (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 sk_nil))))))))))) 3 1823723797 23032742408000 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1823723797 23032742408000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near456 : Good 2 534049048673 6840845185200000 43 NB :=
  (chkN_sound [] sk_nil 2 534049048673 6840845185200000 43 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 8126699 103920960000 45 NB :=
  (chkN_sound [] sk_nil 2 8126699 103920960000 45 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 349448057 4470963120000 45 NB :=
  (chkN_sound [] sk_nil 2 349448057 4470963120000 45 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 15026266451 192253776000000 45 NB :=
  (chkN_sound [] sk_nil 2 15026266451 192253776000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 646129457393 8266914729840000 45 NB :=
  (chkN_sound [] sk_nil 2 646129457393 8266914729840000 45 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 2 27783566667899 355477335744960000 45 NB :=
  (chkN_sound [] sk_nil 2 27783566667899 355477335744960000 45 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 8882671 113368320000 49 NB :=
  (chkN_sound [] sk_nil 2 8882671 113368320000 49 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 417485537 5330672880000 49 NB :=
  (chkN_sound [] sk_nil 2 417485537 5330672880000 49 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 19621820239 250543987200000 49 NB :=
  (chkN_sound [] sk_nil 2 19621820239 250543987200000 49 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 922225551233 11775569760240000 49 NB :=
  (chkN_sound [] sk_nil 2 922225551233 11775569760240000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near466 : Good 3 188993 2361840000 31 NB :=
  (good_split (chkN_sound [(2, 534049048673, 6840845185200000, 43), (2, 8126699, 103920960000, 45), (2, 349448057, 4470963120000, 45), (2, 15026266451, 192253776000000, 45), (2, 646129457393, 8266914729840000, 45), (2, 27783566667899, 355477335744960000, 45), (2, 8882671, 113368320000, 49), (2, 417485537, 5330672880000, 49), (2, 19621820239, 250543987200000, 49), (2, 922225551233, 11775569760240000, 49)] (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 sk_nil)))))))))) 3 188993 2361840000 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 188993 2361840000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near467 : Good 2 9213219757 118149707624000 43 NB :=
  (chkN_sound [] sk_nil 2 9213219757 118149707624000 43 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 15487422411517 198612538543640000 43 NB :=
  (chkN_sound [] sk_nil 2 15487422411517 198612538543640000 43 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 2 235674271 3017171872000 45 NB :=
  (chkN_sound [] sk_nil 2 235674271 3017171872000 45 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 10133993653 129806962584000 45 NB :=
  (chkN_sound [] sk_nil 2 10133993653 129806962584000 45 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 2 435761727079 5581767963200000 45 NB :=
  (chkN_sound [] sk_nil 2 435761727079 5581767963200000 45 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 2 18737754264397 240016090989688000 45 NB :=
  (chkN_sound [] sk_nil 2 18737754264397 240016090989688000 45 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 257597459 3291460224000 49 NB :=
  (chkN_sound [] sk_nil 2 257597459 3291460224000 49 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 12107080573 154767202616000 49 NB :=
  (chkN_sound [] sk_nil 2 12107080573 154767202616000 49 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 569032786931 7274127095040000 49 NB :=
  (chkN_sound [] sk_nil 2 569032786931 7274127095040000 49 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 26744540985757 341884042038968000 49 NB :=
  (chkN_sound [] sk_nil 2 26744540985757 341884042038968000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near477 : Good 3 5480797 68572088000 31 NB :=
  (good_split (chkN_sound [(2, 9213219757, 118149707624000, 43), (2, 15487422411517, 198612538543640000, 43), (2, 235674271, 3017171872000, 45), (2, 10133993653, 129806962584000, 45), (2, 435761727079, 5581767963200000, 45), (2, 18737754264397, 240016090989688000, 45), (2, 257597459, 3291460224000, 49), (2, 12107080573, 154767202616000, 49), (2, 569032786931, 7274127095040000, 49), (2, 26744540985757, 341884042038968000, 49)] (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 (sk_cons near471 (sk_cons near472 (sk_cons near473 (sk_cons near474 (sk_cons near475 (sk_cons near476 sk_nil)))))))))) 3 5480797 68572088000 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5480797 68572088000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near478 : Good 2 9377643667 119320156800000 61 NB :=
  (chkN_sound [] sk_nil 2 9377643667 119320156800000 61 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 553280976353 7041877920480000 61 NB :=
  (chkN_sound [] sk_nil 2 553280976353 7041877920480000 61 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 32643577604827 415472785977600000 61 NB :=
  (chkN_sound [] sk_nil 2 32643577604827 415472785977600000 61 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 591427323473 7523135886240000 63 NB :=
  (chkN_sound [] sk_nil 2 591427323473 7523135886240000 63 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 36077066731853 458913277729920000 63 NB :=
  (chkN_sound [] sk_nil 2 36077066731853 458913277729920000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near483 : Good 3 158943113 1988669280000 31 NB :=
  (good_split (chkN_sound [(2, 9377643667, 119320156800000, 61), (2, 553280976353, 7041877920480000, 61), (2, 32643577604827, 415472785977600000, 61), (2, 591427323473, 7523135886240000, 63), (2, 36077066731853, 458913277729920000, 63)] (sk_cons near478 (sk_cons near479 (sk_cons near480 (sk_cons near481 (sk_cons near482 sk_nil))))) 3 158943113 1988669280000 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 158943113 1988669280000 63 NB (by decide +kernel) rfl (by decide)))

private theorem near484 : Good 3 4609350277 57671487848000 31 NB :=
  (chkN_sound [] sk_nil 3 4609350277 57671487848000 31 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 16062560689 205070694400000 45 NB :=
  (chkN_sound [] sk_nil 2 16062560689 205070694400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 29699674713961 379175824794624000 45 NB :=
  (chkN_sound [] sk_nil 2 29699674713961 379175824794624000 45 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 9495269 120926208000 49 NB :=
  (chkN_sound [] sk_nil 2 9495269 120926208000 49 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 446277643 5686051072000 49 NB :=
  (chkN_sound [] sk_nil 2 446277643 5686051072000 49 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 20975049221 267246919680000 49 NB :=
  (chkN_sound [] sk_nil 2 20975049221 267246919680000 49 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 567493843 7212744448000 55 NB :=
  (chkN_sound [] sk_nil 2 567493843 7212744448000 55 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 3 202027 2519296000 33 NB :=
  (chkN_sound [(2, 16062560689, 205070694400000, 45), (2, 29699674713961, 379175824794624000, 45), (2, 9495269, 120926208000, 49), (2, 446277643, 5686051072000, 49), (2, 20975049221, 267246919680000, 49), (2, 567493843, 7212744448000, 55)] (sk_cons near485 (sk_cons near486 (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 sk_nil)))))) 3 202027 2519296000 33 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 3 6262837 78176904000 33 NB :=
  (chkN_sound [] sk_nil 3 6262837 78176904000 33 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 3 194147947 2423562752000 33 NB :=
  (chkN_sound [] sk_nil 3 194147947 2423562752000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near494 : Good 4 6517 78728000 21 NB :=
  (good_split (chkN_sound [(3, 149891, 1889472000, 25), (3, 3447493, 43536584000, 25), (3, 79292339, 1001420160000, 25), (3, 1823723797, 23032742408000, 25), (3, 188993, 2361840000, 31), (3, 5480797, 68572088000, 31), (3, 158943113, 1988669280000, 31), (3, 4609350277, 57671487848000, 31), (3, 202027, 2519296000, 33), (3, 6262837, 78176904000, 33), (3, 194147947, 2423562752000, 33)] (sk_cons near422 (sk_cons near435 (sk_cons near443 (sk_cons near455 (sk_cons near466 (sk_cons near477 (sk_cons near483 (sk_cons near484 (sk_cons near491 (sk_cons near492 (sk_cons near493 sk_nil))))))))))) 4 6517 78728000 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 6517 78728000 33 NB (by decide +kernel) rfl (by decide)))

private theorem near495 : Good 2 2395108289 31351158633600 31 NB :=
  (chkN_sound [] sk_nil 2 2395108289 31351158633600 31 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 5337477462569 69333249293193600 39 NB :=
  (chkN_sound [] sk_nil 2 5337477462569 69333249293193600 39 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 4787368649 62018422876800 43 NB :=
  (chkN_sound [] sk_nil 2 4787368649 62018422876800 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near498 : Good 3 2847929 35994441600 25 NB :=
  (good_split (chkN_sound [(2, 2395108289, 31351158633600, 31), (2, 5337477462569, 69333249293193600, 39), (2, 4787368649, 62018422876800, 43)] (sk_cons near495 (sk_cons near496 (sk_cons near497 sk_nil))) 3 2847929 35994441600 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2847929 35994441600 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near499 : Good 2 55087490647 722382946849200 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 55087490647 722382946849200 31 1643 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 55087490647 722382946849200 1643 NB (by decide +kernel) rfl (by decide)))

private theorem near500 : Good 2 144694728703 1871892435176400 49 NB :=
  (chkN_sound [] sk_nil 2 144694728703 1871892435176400 49 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 228013739527 2936805987133200 61 NB :=
  (chkN_sound [] sk_nil 2 228013739527 2936805987133200 61 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 2 3995644387 51421059362400 63 NB :=
  (chkN_sound [] sk_nil 2 3995644387 51421059362400 63 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 2 4388658589 56397290913600 69 NB :=
  (chkN_sound [] sk_nil 2 4388658589 56397290913600 69 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 19700688406021 253223836202064000 69 NB :=
  (chkN_sound [] sk_nil 2 19700688406021 253223836202064000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near505 : Good 3 65502367 829371925200 25 NB :=
  (good_split (chkN_sound [(2, 55087490647, 722382946849200, 31), (2, 144694728703, 1871892435176400, 49), (2, 228013739527, 2936805987133200, 61), (2, 3995644387, 51421059362400, 63), (2, 4388658589, 56397290913600, 69), (2, 19700688406021, 253223836202064000, 69)] (sk_cons near499 (sk_cons near500 (sk_cons near501 (sk_cons near502 (sk_cons near503 (sk_cons near504 sk_nil)))))) 3 65502367 829371925200 25 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 65502367 829371925200 71 NB (by decide +kernel) rfl (by decide)))

private theorem near506 : Good 2 91899820901 1182777350976000 63 NB :=
  (chkN_sound [] sk_nil 2 91899820901 1182777350976000 63 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 100939147547 1297239675264000 69 NB :=
  (chkN_sound [] sk_nil 2 100939147547 1297239675264000 69 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 2 7594540937081 97540977347424000 73 NB :=
  (chkN_sound [] sk_nil 2 7594540937081 97540977347424000 73 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 2 109978474193 1411701999552000 75 NB :=
  (chkN_sound [] sk_nil 2 109978474193 1411701999552000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near510 : Good 3 1506554441 19077054048000 25 NB :=
  (good_split (chkN_sound [(2, 91899820901, 1182777350976000, 63), (2, 100939147547, 1297239675264000, 69), (2, 7594540937081, 97540977347424000, 73), (2, 109978474193, 1411701999552000, 75)] (sk_cons near506 (sk_cons near507 (sk_cons near508 (sk_cons near509 sk_nil)))) 3 1506554441 19077054048000 25 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1506554441 19077054048000 77 NB (by decide +kernel) rfl (by decide)))

private theorem near511 : Good 3 34650752143 438773742872400 25 NB :=
  (chkN_sound [] sk_nil 3 34650752143 438773742872400 25 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 2 12499808027 159320397132000 61 NB :=
  (chkN_sound [] sk_nil 2 12499808027 159320397132000 61 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 2 219042887 2789569224000 63 NB :=
  (chkN_sound [] sk_nil 2 219042887 2789569224000 63 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 3 3590867 44993052000 31 NB :=
  (chkN_sound [(2, 12499808027, 159320397132000, 61), (2, 219042887, 2789569224000, 63)] (sk_cons near512 (sk_cons near513 sk_nil)) 3 3590867 44993052000 31 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 2 10811622951689 138572121160512000 49 NB :=
  (chkN_sound [] sk_nil 2 10811622951689 138572121160512000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near516 : Good 3 104135143 1306298276400 31 NB :=
  (good_split (chkN_sound [(2, 10811622951689, 138572121160512000, 49)] (sk_cons near515 sk_nil) 3 104135143 1306298276400 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 104135143 1306298276400 49 NB (by decide +kernel) rfl (by decide)))

private theorem near517 : Good 3 3838513 47992588800 33 NB :=
  (chkN_sound [] sk_nil 3 3838513 47992588800 33 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 3 3688810993 46168870425600 33 NB :=
  (chkN_sound [] sk_nil 3 3688810993 46168870425600 33 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 3 114353140783 1431236482962000 33 NB :=
  (chkN_sound [] sk_nil 3 114353140783 1431236482962000 33 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 3 232064237503 2888885387216400 39 NB :=
  (chkN_sound [] sk_nil 3 232064237503 2888885387216400 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near521 : Good 4 123823 1499768400 21 NB :=
  (good_split (chkN_sound [(3, 2847929, 35994441600, 25), (3, 65502367, 829371925200, 25), (3, 1506554441, 19077054048000, 25), (3, 34650752143, 438773742872400, 25), (3, 3590867, 44993052000, 31), (3, 104135143, 1306298276400, 31), (3, 3838513, 47992588800, 33), (3, 3688810993, 46168870425600, 33), (3, 114353140783, 1431236482962000, 33), (3, 232064237503, 2888885387216400, 39)] (sk_cons near498 (sk_cons near505 (sk_cons near510 (sk_cons near511 (sk_cons near514 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 sk_nil)))))))))) 4 123823 1499768400 21 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 123823 1499768400 39 NB (by decide +kernel) rfl (by decide)))

private theorem near522 : Good 2 45507057491 595754300544000 31 NB :=
  (chkN_sound [] sk_nil 2 45507057491 595754300544000 31 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 2 1677430181 21887643648000 33 NB :=
  (chkN_sound [] sk_nil 2 1677430181 21887643648000 33 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 1612010403941 21055913189376000 33 NB :=
  (chkN_sound [] sk_nil 2 1612010403941 21055913189376000 33 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 49972322522171 652733992859520000 33 NB :=
  (chkN_sound [] sk_nil 2 49972322522171 652733992859520000 33 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 151996818659 1958260117632000 55 NB :=
  (chkN_sound [] sk_nil 2 151996818659 1958260117632000 55 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 2 3192528409 41039331840000 61 NB :=
  (chkN_sound [] sk_nil 2 3192528409 41039331840000 61 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 2 188359176131 2422004567424000 61 NB :=
  (chkN_sound [] sk_nil 2 188359176131 2422004567424000 61 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 2 11113191391729 142898953466880000 61 NB :=
  (chkN_sound [] sk_nil 2 11113191391729 142898953466880000 61 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 3300749711 42407309568000 63 NB :=
  (chkN_sound [] sk_nil 2 3300749711 42407309568000 63 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 2 201345732371 2587529872512000 63 NB :=
  (chkN_sound [] sk_nil 2 201345732371 2587529872512000 63 NB (by decide +kernel) rfl (by decide))

private theorem near532 : Good 2 12282089674631 157840006212096000 63 NB :=
  (chkN_sound [] sk_nil 2 12282089674631 157840006212096000 63 NB (by decide +kernel) rfl (by decide))

private theorem near533 : Good 2 3625413617 46511242752000 69 NB :=
  (chkN_sound [] sk_nil 2 3625413617 46511242752000 69 NB (by decide +kernel) rfl (by decide))

private theorem near534 : Good 2 16274481726713 208835479956480000 69 NB :=
  (chkN_sound [] sk_nil 2 16274481726713 208835479956480000 69 NB (by decide +kernel) rfl (by decide))

private theorem near535 : Good 2 272771791691 3497235061632000 73 NB :=
  (chkN_sound [] sk_nil 2 272771791691 3497235061632000 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near536 : Good 3 54110651 683988864000 25 NB :=
  (good_split (chkN_sound [(2, 45507057491, 595754300544000, 31), (2, 1677430181, 21887643648000, 33), (2, 1612010403941, 21055913189376000, 33), (2, 49972322522171, 652733992859520000, 33)] (sk_cons near522 (sk_cons near523 (sk_cons near524 (sk_cons near525 sk_nil)))) 3 54110651 683988864000 25 33 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 151996818659, 1958260117632000, 55), (2, 3192528409, 41039331840000, 61), (2, 188359176131, 2422004567424000, 61), (2, 11113191391729, 142898953466880000, 61), (2, 3300749711, 42407309568000, 63), (2, 201345732371, 2587529872512000, 63), (2, 12282089674631, 157840006212096000, 63), (2, 3625413617, 46511242752000, 69), (2, 16274481726713, 208835479956480000, 69), (2, 272771791691, 3497235061632000, 73)] (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 (sk_cons near531 (sk_cons near532 (sk_cons near533 (sk_cons near534 (sk_cons near535 sk_nil)))))))))) 3 54110651 683988864000 33 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 54110651 683988864000 73 NB (by decide +kernel) rfl (by decide))))

private theorem near537 : Good 2 36091804217 472807302240000 31 NB :=
  (chkN_sound [] sk_nil 2 36091804217 472807302240000 31 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 38580894163 504327789056000 33 NB :=
  (chkN_sound [] sk_nil 2 38580894163 504327789056000 33 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 2 2749199845357 35570869371856000 49 NB :=
  (chkN_sound [] sk_nil 2 2749199845357 35570869371856000 49 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 2 73428153407 945614604480000 61 NB :=
  (chkN_sound [] sk_nil 2 73428153407 945614604480000 61 NB (by decide +kernel) rfl (by decide))

private theorem near541 : Good 2 4332261051013 55807021907728000 61 NB :=
  (chkN_sound [] sk_nil 2 4332261051013 55807021907728000 61 NB (by decide +kernel) rfl (by decide))

private theorem near542 : Good 2 75917243353 977135091296000 63 NB :=
  (chkN_sound [] sk_nil 2 75917243353 977135091296000 63 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 4630951844533 59621000812464000 63 NB :=
  (chkN_sound [] sk_nil 2 4630951844533 59621000812464000 63 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 83384513191 1071696551744000 69 NB :=
  (chkN_sound [] sk_nil 2 83384513191 1071696551744000 69 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 2 6273751208893 80582124545104000 73 NB :=
  (chkN_sound [] sk_nil 2 6273751208893 80582124545104000 73 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 2 90851783029 1166258012192000 75 NB :=
  (chkN_sound [] sk_nil 2 90851783029 1166258012192000 75 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 2 6632180161117 85152595133424000 75 NB :=
  (chkN_sound [] sk_nil 2 6632180161117 85152595133424000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near548 : Good 3 1244544973 15760243408000 25 NB :=
  (good_split (chkN_sound [(2, 36091804217, 472807302240000, 31), (2, 38580894163, 504327789056000, 33), (2, 2749199845357, 35570869371856000, 49), (2, 73428153407, 945614604480000, 61), (2, 4332261051013, 55807021907728000, 61), (2, 75917243353, 977135091296000, 63), (2, 4630951844533, 59621000812464000, 63), (2, 83384513191, 1071696551744000, 69), (2, 6273751208893, 80582124545104000, 73), (2, 90851783029, 1166258012192000, 75), (2, 6632180161117, 85152595133424000, 75)] (sk_cons near537 (sk_cons near538 (sk_cons near539 (sk_cons near540 (sk_cons near541 (sk_cons near542 (sk_cons near543 (sk_cons near544 (sk_cons near545 (sk_cons near546 (sk_cons near547 sk_nil))))))))))) 3 1244544973 15760243408000 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1244544973 15760243408000 75 NB (by decide +kernel) rfl (by decide)))

private theorem near549 : Good 2 1746096597119 22475874071040000 63 NB :=
  (chkN_sound [] sk_nil 2 1746096597119 22475874071040000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near550 : Good 3 28624534379 362514097920000 25 NB :=
  (good_split (chkN_sound [(2, 1746096597119, 22475874071040000, 63)] (sk_cons near549 sk_nil) 3 28624534379 362514097920000 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 28624534379 362514097920000 69 NB (by decide +kernel) rfl (by decide)))

private theorem near551 : Good 2 3206644231 41039331840000 49 NB :=
  (chkN_sound [] sk_nil 2 3206644231 41039331840000 49 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 7083477106279 90696923366400000 49 NB :=
  (chkN_sound [] sk_nil 2 7083477106279 90696923366400000 49 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 2 191648162657 2447825147040000 55 NB :=
  (chkN_sound [] sk_nil 2 191648162657 2447825147040000 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near554 : Good 3 68226473 854986080000 31 NB :=
  (good_split (chkN_sound [(2, 3206644231, 41039331840000, 49), (2, 7083477106279, 90696923366400000, 49), (2, 191648162657, 2447825147040000, 55)] (sk_cons near551 (sk_cons near552 (sk_cons near553 sk_nil))) 3 68226473 854986080000 31 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 68226473 854986080000 59 NB (by decide +kernel) rfl (by decide)))

private theorem near555 : Good 2 116735495303 1489385751360000 61 NB :=
  (chkN_sound [] sk_nil 2 116735495303 1489385751360000 61 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 2 6887394222877 87898582426096000 61 NB :=
  (chkN_sound [] sk_nil 2 6887394222877 87898582426096000 61 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 3 1978567717 24823095856000 31 NB :=
  (chkN_sound [(2, 116735495303, 1489385751360000, 61), (2, 6887394222877, 87898582426096000, 61)] (sk_cons near555 (sk_cons near556 sk_nil)) 3 1978567717 24823095856000 31 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 3 72931747 911985152000 33 NB :=
  (chkN_sound [] sk_nil 3 72931747 911985152000 33 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 3 70087408867 877329716224000 33 NB :=
  (chkN_sound [] sk_nil 3 70087408867 877329716224000 33 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 3 3954782797 49104700528000 43 NB :=
  (chkN_sound [] sk_nil 3 3954782797 49104700528000 43 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 3 162146094677 2013321221184000 43 NB :=
  (chkN_sound [] sk_nil 3 162146094677 2013321221184000 43 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 3 101163391 1253979584000 45 NB :=
  (chkN_sound [] sk_nil 3 101163391 1253979584000 45 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 3 4350025813 53949621648000 45 NB :=
  (chkN_sound [] sk_nil 3 4350025813 53949621648000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near564 : Good 4 2352637 28499536000 21 NB :=
  (good_split (chkN_sound [(3, 54110651, 683988864000, 25), (3, 1244544973, 15760243408000, 25), (3, 28624534379, 362514097920000, 25), (3, 68226473, 854986080000, 31), (3, 1978567717, 24823095856000, 31), (3, 72931747, 911985152000, 33), (3, 70087408867, 877329716224000, 33), (3, 3954782797, 49104700528000, 43), (3, 162146094677, 2013321221184000, 43), (3, 101163391, 1253979584000, 45), (3, 4350025813, 53949621648000, 45)] (sk_cons near536 (sk_cons near548 (sk_cons near550 (sk_cons near554 (sk_cons near557 (sk_cons near558 (sk_cons near559 (sk_cons near560 (sk_cons near561 (sk_cons near562 (sk_cons near563 sk_nil))))))))))) 4 2352637 28499536000 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2352637 28499536000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near565 : Good 2 31871173439 415868252467200 33 NB :=
  (chkN_sound [] sk_nil 2 31871173439 415868252467200 33 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 2 1728240082289 22391906218780800 43 NB :=
  (chkN_sound [] sk_nil 2 1728240082289 22391906218780800 43 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 2 44208401867 571818847142400 45 NB :=
  (chkN_sound [] sk_nil 2 44208401867 571818847142400 45 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 2 1900961280281 24601206310012800 45 NB :=
  (chkN_sound [] sk_nil 2 1900961280281 24601206310012800 45 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 48320811343 623802378700800 49 NB :=
  (chkN_sound [] sk_nil 2 48320811343 623802378700800 49 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 2271078133121 29331707681827200 49 NB :=
  (chkN_sound [] sk_nil 2 2271078133121 29331707681827200 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near571 : Good 3 1028102369 12995882889600 25 NB :=
  (good_split (chkN_sound [(2, 31871173439, 415868252467200, 33), (2, 1728240082289, 22391906218780800, 43), (2, 44208401867, 571818847142400, 45), (2, 1900961280281, 24601206310012800, 45), (2, 48320811343, 623802378700800, 49), (2, 2271078133121, 29331707681827200, 49)] (sk_cons near565 (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 (sk_cons near570 sk_nil)))))) 3 1028102369 12995882889600 25 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1028102369 12995882889600 51 NB (by decide +kernel) rfl (by decide)))

private theorem near572 : Good 2 1395134914733 17966808094872000 61 NB :=
  (chkN_sound [] sk_nil 2 1395134914733 17966808094872000 61 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 2 1442427623707 18565701698034400 63 NB :=
  (chkN_sound [] sk_nil 2 1442427623707 18565701698034400 63 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 2 1584305750629 20362382507521600 69 NB :=
  (chkN_sound [] sk_nil 2 1584305750629 20362382507521600 69 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 3 23646354487 299446801581200 25 NB :=
  (chkN_sound [(2, 1395134914733, 17966808094872000, 61), (2, 1442427623707, 18565701698034400, 63), (2, 1584305750629, 20362382507521600, 69)] (sk_cons near572 (sk_cons near573 (sk_cons near574 sk_nil))) 3 23646354487 299446801581200 25 NB (by decide +kernel) rfl (by decide))

private theorem near576 : Good 3 1296302987 16244853612000 31 NB :=
  (chkN_sound [] sk_nil 3 1296302987 16244853612000 31 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 3 1385703193 17327843852800 33 NB :=
  (chkN_sound [] sk_nil 3 1385703193 17327843852800 33 NB (by decide +kernel) rfl (by decide))

private theorem near578 : Good 4 44700103 541495120400 21 NB :=
  (chkN_sound [(3, 1028102369, 12995882889600, 25), (3, 23646354487, 299446801581200, 25), (3, 1296302987, 16244853612000, 31), (3, 1385703193, 17327843852800, 33)] (sk_cons near571 (sk_cons near575 (sk_cons near576 (sk_cons near577 sk_nil)))) 4 44700103 541495120400 21 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 4 16136737183 195479817192400 21 NB :=
  (chkN_sound [] sk_nil 4 16136737183 195479817192400 21 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 4 306598006477 3714116530592000 21 NB :=
  (chkN_sound [] sk_nil 4 306598006477 3714116530592000 21 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 2 86424602453 1117121085144480 43 NB :=
  (chkN_sound [] sk_nil 2 86424602453 1117121085144480 43 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 2 2210742359 28527758413440 45 NB :=
  (chkN_sound [] sk_nil 2 2210742359 28527758413440 45 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 2 4087662621791 52776353064864000 45 NB :=
  (chkN_sound [] sk_nil 2 4087662621791 52776353064864000 45 NB (by decide +kernel) rfl (by decide))

private theorem near584 : Good 2 2416392811 31121190996480 49 NB :=
  (chkN_sound [] sk_nil 2 2416392811 31121190996480 49 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 2 113570462117 1463344334980320 49 NB :=
  (chkN_sound [] sk_nil 2 113570462117 1463344334980320 49 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 2 5337811719499 68777832102220800 49 NB :=
  (chkN_sound [] sk_nil 2 5337811719499 68777832102220800 49 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 144418029917 1856249371310880 55 NB :=
  (chkN_sound [] sk_nil 2 144418029917 1856249371310880 55 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 3033344167 38901488745600 61 NB :=
  (chkN_sound [] sk_nil 2 3033344167 38901488745600 61 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 2 178967305853 2295836194136160 61 NB :=
  (chkN_sound [] sk_nil 2 178967305853 2295836194136160 61 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 10559071045327 135454983812179200 61 NB :=
  (chkN_sound [] sk_nil 2 10559071045327 135454983812179200 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near591 : Good 3 51412613 648358145760 25 NB :=
  (good_split (chkN_sound [(2, 86424602453, 1117121085144480, 43), (2, 2210742359, 28527758413440, 45), (2, 4087662621791, 52776353064864000, 45), (2, 2416392811, 31121190996480, 49), (2, 113570462117, 1463344334980320, 49), (2, 5337811719499, 68777832102220800, 49), (2, 144418029917, 1856249371310880, 55), (2, 3033344167, 38901488745600, 61), (2, 178967305853, 2295836194136160, 61), (2, 10559071045327, 135454983812179200, 61)] (sk_cons near581 (sk_cons near582 (sk_cons near583 (sk_cons near584 (sk_cons near585 (sk_cons near586 (sk_cons near587 (sk_cons near588 (sk_cons near589 (sk_cons near590 sk_nil)))))))))) 3 51412613 648358145760 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 51412613 648358145760 61 NB (by decide +kernel) rfl (by decide)))

private theorem near592 : Good 2 55577034653 717084109210560 49 NB :=
  (chkN_sound [] sk_nil 2 55577034653 717084109210560 49 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 2 2612120628691 33717892385171540 49 NB :=
  (chkN_sound [] sk_nil 2 2612120628691 33717892385171540 49 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 2 69766915841 896355136513200 61 NB :=
  (chkN_sound [] sk_nil 2 69766915841 896355136513200 61 NB (by decide +kernel) rfl (by decide))

private theorem near595 : Good 2 72131896039 926233641063640 63 NB :=
  (chkN_sound [] sk_nil 2 72131896039 926233641063640 63 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 2 4400045658379 56515191357157260 63 NB :=
  (chkN_sound [] sk_nil 2 4400045658379 56515191357157260 63 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 79226836633 1015869154714960 69 NB :=
  (chkN_sound [] sk_nil 2 79226836633 1015869154714960 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near598 : Good 3 1182490099 14939252275220 25 NB :=
  (good_split (chkN_sound [(2, 55577034653, 717084109210560, 49), (2, 2612120628691, 33717892385171540, 49), (2, 69766915841, 896355136513200, 61), (2, 72131896039, 926233641063640, 63), (2, 4400045658379, 56515191357157260, 63), (2, 79226836633, 1015869154714960, 69)] (sk_cons near592 (sk_cons near593 (sk_cons near594 (sk_cons near595 (sk_cons near596 (sk_cons near597 sk_nil)))))) 3 1182490099 14939252275220 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1182490099 14939252275220 69 NB (by decide +kernel) rfl (by decide)))

private theorem near599 : Good 3 27197272277 343629817252800 25 NB :=
  (chkN_sound [] sk_nil 3 27197272277 343629817252800 25 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 3 69295261 864477527680 33 NB :=
  (chkN_sound [] sk_nil 3 69295261 864477527680 33 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 4 2235331 27014922740 21 NB :=
  (chkN_sound [(3, 51412613, 648358145760, 25), (3, 1182490099, 14939252275220, 25), (3, 27197272277, 343629817252800, 25), (3, 69295261, 864477527680, 33)] (sk_cons near591 (sk_cons near598 (sk_cons near599 (sk_cons near600 sk_nil)))) 4 2235331 27014922740 21 NB (by decide +kernel) rfl (by decide))

private theorem near602 : Good 3 976839647 12351222676728 25 NB :=
  (chkN_sound [] sk_nil 3 976839647 12351222676728 25 NB (by decide +kernel) rfl (by decide))

private theorem near603 : Good 3 22467311881 284592755842941 25 NB :=
  (chkN_sound [] sk_nil 3 22467311881 284592755842941 25 NB (by decide +kernel) rfl (by decide))

private theorem near604 : Good 4 42471289 514634278197 21 NB :=
  (chkN_sound [(3, 976839647, 12351222676728, 25), (3, 22467311881, 284592755842941, 25)] (sk_cons near602 (sk_cons near603 sk_nil)) 4 42471289 514634278197 21 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 3 18559953293 234705648765120 25 NB :=
  (chkN_sound [] sk_nil 3 18559953293 234705648765120 25 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 4 806954491 9779402031880 21 NB :=
  (chkN_sound [(3, 18559953293, 234705648765120, 25)] (sk_cons near605 sk_nil) 4 806954491 9779402031880 21 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 4 15332135329 185809989351857 21 NB :=
  (chkN_sound [] sk_nil 4 15332135329 185809989351857 21 NB (by decide +kernel) rfl (by decide))

private theorem near608 : Good 2 11156537021 145232375808000 33 NB :=
  (chkN_sound [] sk_nil 2 11156537021 145232375808000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near609 : Good 3 359888291 4538511744000 25 NB :=
  (good_split (chkN_sound [(2, 11156537021, 145232375808000, 33)] (sk_cons near608 sk_nil) 3 359888291 4538511744000 25 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 359888291 4538511744000 35 NB (by decide +kernel) rfl (by decide)))

private theorem near610 : Good 2 15304969351357 197960237935824000 45 NB :=
  (chkN_sound [] sk_nil 2 15304969351357 197960237935824000 45 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 2 389039242571 5019593988864000 49 NB :=
  (chkN_sound [] sk_nil 2 389039242571 5019593988864000 49 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 2 18284844400837 236025492351376000 49 NB :=
  (chkN_sound [] sk_nil 2 18284844400837 236025492351376000 49 NB (by decide +kernel) rfl (by decide))

private theorem near613 : Good 2 488368410887 6274492486080000 61 NB :=
  (chkN_sound [] sk_nil 2 488368410887 6274492486080000 61 NB (by decide +kernel) rfl (by decide))

private theorem near614 : Good 2 28813736242333 370299631553488000 61 NB :=
  (chkN_sound [] sk_nil 2 28813736242333 370299631553488000 61 NB (by decide +kernel) rfl (by decide))

private theorem near615 : Good 2 504923272273 6483642235616000 63 NB :=
  (chkN_sound [] sk_nil 2 504923272273 6483642235616000 63 NB (by decide +kernel) rfl (by decide))

private theorem near616 : Good 2 554587856431 7111091484224000 69 NB :=
  (chkN_sound [] sk_nil 2 554587856431 7111091484224000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near617 : Good 3 8277430693 104574874768000 25 NB :=
  (good_split (chkN_sound [(2, 15304969351357, 197960237935824000, 45), (2, 389039242571, 5019593988864000, 49), (2, 18284844400837, 236025492351376000, 49), (2, 488368410887, 6274492486080000, 61), (2, 28813736242333, 370299631553488000, 61), (2, 504923272273, 6483642235616000, 63), (2, 554587856431, 7111091484224000, 69)] (sk_cons near610 (sk_cons near611 (sk_cons near612 (sk_cons near613 (sk_cons near614 (sk_cons near615 (sk_cons near616 sk_nil))))))) 3 8277430693 104574874768000 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8277430693 104574874768000 73 NB (by decide +kernel) rfl (by decide)))

private theorem near618 : Good 3 190380905939 2405411224320000 25 NB :=
  (chkN_sound [] sk_nil 3 190380905939 2405411224320000 25 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 3 453772193 5673139680000 31 NB :=
  (chkN_sound [] sk_nil 3 453772193 5673139680000 31 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 3 13159393597 164710155376000 31 NB :=
  (chkN_sound [] sk_nil 3 13159393597 164710155376000 31 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 3 485066827 6051348992000 33 NB :=
  (chkN_sound [] sk_nil 3 485066827 6051348992000 33 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 4 15647317 189104656000 21 NB :=
  (chkN_sound [(3, 359888291, 4538511744000, 25), (3, 8277430693, 104574874768000, 25), (3, 190380905939, 2405411224320000, 25), (3, 453772193, 5673139680000, 31), (3, 13159393597, 164710155376000, 31), (3, 485066827, 6051348992000, 33)] (sk_cons near609 (sk_cons near617 (sk_cons near618 (sk_cons near619 (sk_cons near620 (sk_cons near621 sk_nil)))))) 4 15647317 189104656000 21 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 3 6837877529 86458648723200 25 NB :=
  (chkN_sound [] sk_nil 3 6837877529 86458648723200 25 NB (by decide +kernel) rfl (by decide))

private theorem near624 : Good 3 9216269713 115278198297600 33 NB :=
  (chkN_sound [] sk_nil 3 9216269713 115278198297600 33 NB (by decide +kernel) rfl (by decide))

private theorem near625 : Good 3 12783857989 158507522659200 45 NB :=
  (chkN_sound [] sk_nil 3 12783857989 158507522659200 45 NB (by decide +kernel) rfl (by decide))

private theorem near626 : Good 3 13973054081 172917297446400 49 NB :=
  (chkN_sound [] sk_nil 3 13973054081 172917297446400 49 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 3 656733541807 8130715423677600 49 NB :=
  (chkN_sound [] sk_nil 3 656733541807 8130715423677600 49 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 4 297299023 3602443696800 21 NB :=
  (chkN_sound [(3, 6837877529, 86458648723200, 25), (3, 9216269713, 115278198297600, 33), (3, 12783857989, 158507522659200, 45), (3, 13973054081, 172917297446400, 49), (3, 656733541807, 8130715423677600, 49)] (sk_cons near623 (sk_cons near624 (sk_cons near625 (sk_cons near626 (sk_cons near627 sk_nil))))) 4 297299023 3602443696800 21 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 3 129919673051 1642941251328000 25 NB :=
  (chkN_sound [] sk_nil 3 129919673051 1642941251328000 25 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 4 5648681437 68455885472000 21 NB :=
  (chkN_sound [(3, 129919673051, 1642941251328000, 25)] (sk_cons near629 sk_nil) 4 5648681437 68455885472000 21 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 4 107324947303 1300671279200800 21 NB :=
  (chkN_sound [] sk_nil 4 107324947303 1300671279200800 21 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 3 17634526259 222387113245440 25 NB :=
  (chkN_sound [] sk_nil 3 17634526259 222387113245440 25 NB (by decide +kernel) rfl (by decide))

private theorem near633 : Good 3 23768274523 296516150993920 33 NB :=
  (chkN_sound [] sk_nil 3 23768274523 296516150993920 33 NB (by decide +kernel) rfl (by decide))

private theorem near634 : Good 4 766718533 9266129718560 21 NB :=
  (chkN_sound [(3, 17634526259, 222387113245440, 25), (3, 23768274523, 296516150993920, 33)] (sk_cons near632 (sk_cons near633 sk_nil)) 4 766718533 9266129718560 21 NB (by decide +kernel) rfl (by decide))

private theorem near635 : Good 4 14567652127 176519771138568 21 NB :=
  (chkN_sound [] sk_nil 4 14567652127 176519771138568 21 NB (by decide +kernel) rfl (by decide))

private theorem near636 : Good 4 276785390413 3354338958118720 21 NB :=
  (chkN_sound [] sk_nil 4 276785390413 3354338958118720 21 NB (by decide +kernel) rfl (by decide))

private theorem near637 : Good 3 123441683813 1556709797441760 25 NB :=
  (chkN_sound [] sk_nil 3 123441683813 1556709797441760 25 NB (by decide +kernel) rfl (by decide))

private theorem near638 : Good 4 5367029731 64862908226740 21 NB :=
  (chkN_sound [(3, 123441683813, 1556709797441760, 25)] (sk_cons near637 sk_nil) 4 5367029731 64862908226740 21 NB (by decide +kernel) rfl (by decide))

private theorem near639 : Good 4 101973564889 1235638401719397 21 NB :=
  (chkN_sound [] sk_nil 4 101973564889 1235638401719397 21 NB (by decide +kernel) rfl (by decide))

private theorem near640 : Good 4 262984456819 3178282504684820 21 NB :=
  (chkN_sound [] sk_nil 4 262984456819 3178282504684820 21 NB (by decide +kernel) rfl (by decide))

private theorem near641 : Good 3 228781 2834208000 31 NB :=
  (chkN_sound [] sk_nil 3 228781 2834208000 31 NB (by decide +kernel) rfl (by decide))

private theorem near642 : Good 2 527501038043 6698121555840000 45 NB :=
  (chkN_sound [] sk_nil 2 527501038043 6698121555840000 45 NB (by decide +kernel) rfl (by decide))

private theorem near643 : Good 2 14655939641 185720643139200 49 NB :=
  (chkN_sound [] sk_nil 2 14655939641 185720643139200 49 NB (by decide +kernel) rfl (by decide))

private theorem near644 : Good 2 688829163127 8728952514048000 49 NB :=
  (chkN_sound [] sk_nil 2 688829163127 8728952514048000 49 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 2 32374970666969 410260850446761600 49 NB :=
  (chkN_sound [] sk_nil 2 32374970666969 410260850446761600 49 NB (by decide +kernel) rfl (by decide))

private theorem near646 : Good 3 6634649 82286505600 31 NB :=
  (chkN_sound [(2, 527501038043, 6698121555840000, 45), (2, 14655939641, 185720643139200, 49), (2, 688829163127, 8728952514048000, 49), (2, 32374970666969, 410260850446761600, 49)] (sk_cons near642 (sk_cons near643 (sk_cons near644 (sk_cons near645 sk_nil)))) 3 6634649 82286505600 31 NB (by decide +kernel) rfl (by decide))

private theorem near647 : Good 3 244559 3023155200 33 NB :=
  (chkN_sound [] sk_nil 3 244559 3023155200 33 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 3 235021199 2908275302400 33 NB :=
  (chkN_sound [] sk_nil 3 235021199 2908275302400 33 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 3 7285657169 90156628848000 33 NB :=
  (chkN_sound [] sk_nil 3 7285657169 90156628848000 33 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 3 291893 3589996800 39 NB :=
  (chkN_sound [] sk_nil 3 291893 3589996800 39 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 3 399601517 4918295616000 39 NB :=
  (chkN_sound [] sk_nil 3 399601517 4918295616000 39 NB (by decide +kernel) rfl (by decide))

private theorem near652 : Good 3 14785256129 181977032265600 39 NB :=
  (chkN_sound [] sk_nil 3 14785256129 181977032265600 39 NB (by decide +kernel) rfl (by decide))

private theorem near653 : Good 3 22292428529 273633807408000 43 NB :=
  (chkN_sound [] sk_nil 3 22292428529 273633807408000 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near654 : Good 4 7889 94473600 25 NB :=
  (good_split (chkN_sound [(3, 228781, 2834208000, 31), (3, 6634649, 82286505600, 31), (3, 244559, 3023155200, 33), (3, 235021199, 2908275302400, 33), (3, 7285657169, 90156628848000, 33), (3, 291893, 3589996800, 39), (3, 399601517, 4918295616000, 39), (3, 14785256129, 181977032265600, 39), (3, 22292428529, 273633807408000, 43)] (sk_cons near641 (sk_cons near646 (sk_cons near647 (sk_cons near648 (sk_cons near649 (sk_cons near650 (sk_cons near651 (sk_cons near652 (sk_cons near653 sk_nil))))))))) 4 7889 94473600 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 7889 94473600 43 NB (by decide +kernel) rfl (by decide)))

private theorem near655 : Good 3 5261963 65304876000 31 NB :=
  (chkN_sound [] sk_nil 3 5261963 65304876000 31 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 3 152596927 1896018233200 31 NB :=
  (chkN_sound [] sk_nil 3 152596927 1896018233200 31 NB (by decide +kernel) rfl (by decide))

private theorem near657 : Good 3 5405487577 67011510092800 33 NB :=
  (chkN_sound [] sk_nil 3 5405487577 67011510092800 33 NB (by decide +kernel) rfl (by decide))

private theorem near658 : Good 3 167570114887 2077358989706000 33 NB :=
  (chkN_sound [] sk_nil 3 167570114887 2077358989706000 33 NB (by decide +kernel) rfl (by decide))

private theorem near659 : Good 3 6713539 82719509600 39 NB :=
  (chkN_sound [] sk_nil 3 6713539 82719509600 39 NB (by decide +kernel) rfl (by decide))

private theorem near660 : Good 3 9190834891 113325728152000 39 NB :=
  (chkN_sound [] sk_nil 3 9190834891 113325728152000 39 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 3 340060890967 4193054118453200 39 NB :=
  (chkN_sound [] sk_nil 3 340060890967 4193054118453200 39 NB (by decide +kernel) rfl (by decide))

private theorem near662 : Good 3 305012407 3750676711600 43 NB :=
  (chkN_sound [] sk_nil 3 305012407 3750676711600 43 NB (by decide +kernel) rfl (by decide))

private theorem near663 : Good 3 512725856167 6304978979026000 43 NB :=
  (chkN_sound [] sk_nil 3 512725856167 6304978979026000 43 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 3 14426306629 177193896880000 45 NB :=
  (chkN_sound [] sk_nil 3 14426306629 177193896880000 45 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 3 620331185047 7619339742669200 45 NB :=
  (chkN_sound [] sk_nil 3 620331185047 7619339742669200 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near666 : Good 4 181447 2176829200 25 NB :=
  (good_split (chkN_sound [(3, 5261963, 65304876000, 31), (3, 152596927, 1896018233200, 31), (3, 5405487577, 67011510092800, 33), (3, 167570114887, 2077358989706000, 33), (3, 6713539, 82719509600, 39), (3, 9190834891, 113325728152000, 39), (3, 340060890967, 4193054118453200, 39), (3, 305012407, 3750676711600, 43), (3, 512725856167, 6304978979026000, 43), (3, 14426306629, 177193896880000, 45), (3, 620331185047, 7619339742669200, 45)] (sk_cons near655 (sk_cons near656 (sk_cons near657 (sk_cons near658 (sk_cons near659 (sk_cons near660 (sk_cons near661 (sk_cons near662 (sk_cons near663 (sk_cons near664 (sk_cons near665 sk_nil))))))))))) 4 181447 2176829200 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 181447 2176829200 45 NB (by decide +kernel) rfl (by decide)))

private theorem near667 : Good 3 129371711 1602272256000 33 NB :=
  (chkN_sound [] sk_nil 3 129371711 1602272256000 33 NB (by decide +kernel) rfl (by decide))

private theorem near668 : Good 3 4010523041 49720510944000 33 NB :=
  (chkN_sound [] sk_nil 3 4010523041 49720510944000 33 NB (by decide +kernel) rfl (by decide))

private theorem near669 : Good 3 154411397 1902698304000 39 NB :=
  (chkN_sound [] sk_nil 3 154411397 1902698304000 39 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 3 211389202493 2606696676480000 39 NB :=
  (chkN_sound [] sk_nil 3 211389202493 2606696676480000 39 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 3 7015285361 86272346784000 43 NB :=
  (chkN_sound [] sk_nil 3 7015285361 86272346784000 43 NB (by decide +kernel) rfl (by decide))

private theorem near672 : Good 4 4173281 50071008000 25 NB :=
  (chkN_sound [(3, 129371711, 1602272256000, 33), (3, 4010523041, 49720510944000, 33), (3, 154411397, 1902698304000, 39), (3, 211389202493, 2606696676480000, 39), (3, 7015285361, 86272346784000, 43)] (sk_cons near667 (sk_cons near668 (sk_cons near669 (sk_cons near670 (sk_cons near671 sk_nil))))) 4 4173281 50071008000 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near673 : Good 4 95985463 1151637120400 25 NB :=
  (good_split (chkN_sound [] sk_nil 4 95985463 1151637120400 25 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 95985463 1151637120400 35 NB (by decide +kernel) rfl (by decide)))

private theorem near674 : Good 4 50776309927 609216131165200 25 NB :=
  (chkN_sound [] sk_nil 4 50776309927 609216131165200 25 NB (by decide +kernel) rfl (by decide))

private theorem near675 : Good 4 386561 4631095872 25 NB :=
  (chkN_sound [] sk_nil 4 386561 4631095872 25 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 4 8890903 106708167384 25 NB :=
  (chkN_sound [] sk_nil 4 8890903 106708167384 25 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 4 204490769 2454480812160 25 NB :=
  (chkN_sound [] sk_nil 4 204490769 2454480812160 25 NB (by decide +kernel) rfl (by decide))

private theorem near678 : Good 4 4703287687 56453251642008 25 NB :=
  (chkN_sound [] sk_nil 4 4703287687 56453251642008 25 NB (by decide +kernel) rfl (by decide))

private theorem near679 : Good 4 2705927 32417907288 25 NB :=
  (chkN_sound [] sk_nil 4 2705927 32417907288 25 NB (by decide +kernel) rfl (by decide))

private theorem near680 : Good 4 62236321 746962613761 25 NB :=
  (chkN_sound [] sk_nil 4 62236321 746962613761 25 NB (by decide +kernel) rfl (by decide))

private theorem near681 : Good 4 1431435383 17181490862640 25 NB :=
  (chkN_sound [] sk_nil 4 1431435383 17181490862640 25 NB (by decide +kernel) rfl (by decide))

private theorem near682 : Good 4 32923013809 395175640586857 25 NB :=
  (chkN_sound [] sk_nil 4 32923013809 395175640586857 25 NB (by decide +kernel) rfl (by decide))

private theorem near683 : Good 3 587186159 7261618790400 33 NB :=
  (chkN_sound [] sk_nil 3 587186159 7261618790400 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near684 : Good 4 18941489 226925587200 25 NB :=
  (good_split (chkN_sound [(3, 587186159, 7261618790400, 33)] (sk_cons near683 sk_nil) 4 18941489 226925587200 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 18941489 226925587200 39 NB (by decide +kernel) rfl (by decide)))

private theorem near685 : Good 4 435654247 5228743738400 25 NB :=
  (chkN_sound [] sk_nil 4 435654247 5228743738400 25 NB (by decide +kernel) rfl (by decide))

private theorem near686 : Good 4 10020047681 120270561216000 25 NB :=
  (chkN_sound [] sk_nil 4 10020047681 120270561216000 25 NB (by decide +kernel) rfl (by decide))

private theorem near687 : Good 4 230461096663 2766232363200800 25 NB :=
  (chkN_sound [] sk_nil 4 230461096663 2766232363200800 25 NB (by decide +kernel) rfl (by decide))

private theorem near688 : Good 4 928132961 11119355662272 25 NB :=
  (chkN_sound [] sk_nil 4 928132961 11119355662272 25 NB (by decide +kernel) rfl (by decide))

private theorem near689 : Good 4 21347058103 256208486718184 25 NB :=
  (chkN_sound [] sk_nil 4 21347058103 256208486718184 25 NB (by decide +kernel) rfl (by decide))

private theorem near690 : Good 4 6496930727 77835489872088 25 NB :=
  (chkN_sound [] sk_nil 4 6496930727 77835489872088 25 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 4 149429406721 1793459412469361 25 NB :=
  (chkN_sound [] sk_nil 4 149429406721 1793459412469361 25 NB (by decide +kernel) rfl (by decide))

private theorem near692 : Good 4 45478515089 544848429340800 25 NB :=
  (chkN_sound [] sk_nil 4 45478515089 544848429340800 25 NB (by decide +kernel) rfl (by decide))

private theorem near693 : Good 4 318349605623 3813939005621784 25 NB :=
  (chkN_sound [] sk_nil 4 318349605623 3813939005621784 25 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 4 9947 118092000 31 NB :=
  (chkN_sound [] sk_nil 4 9947 118092000 31 NB (by decide +kernel) rfl (by decide))

private theorem near695 : Good 4 288463 3428604400 31 NB :=
  (chkN_sound [] sk_nil 4 288463 3428604400 31 NB (by decide +kernel) rfl (by decide))

private theorem near696 : Good 4 8365427 99433464000 31 NB :=
  (chkN_sound [] sk_nil 4 8365427 99433464000 31 NB (by decide +kernel) rfl (by decide))

private theorem near697 : Good 4 242597383 2883574392400 31 NB :=
  (chkN_sound [] sk_nil 4 242597383 2883574392400 31 NB (by decide +kernel) rfl (by decide))

private theorem near698 : Good 4 7035324107 83623661316000 31 NB :=
  (chkN_sound [] sk_nil 4 7035324107 83623661316000 31 NB (by decide +kernel) rfl (by decide))

private theorem near699 : Good 4 487403 5788869840 31 NB :=
  (chkN_sound [] sk_nil 4 487403 5788869840 31 NB (by decide +kernel) rfl (by decide))

private theorem near700 : Good 4 14134687 168070187688 31 NB :=
  (chkN_sound [] sk_nil 4 14134687 168070187688 31 NB (by decide +kernel) rfl (by decide))

private theorem near701 : Good 4 409905923 4874228405280 31 NB :=
  (chkN_sound [] sk_nil 4 409905923 4874228405280 31 NB (by decide +kernel) rfl (by decide))

private theorem near702 : Good 4 11887271767 141352816715448 31 NB :=
  (chkN_sound [] sk_nil 4 11887271767 141352816715448 31 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 4 23882747 283656984000 31 NB :=
  (chkN_sound [] sk_nil 4 23882747 283656984000 31 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 4 692599663 8235507768800 31 NB :=
  (chkN_sound [] sk_nil 4 692599663 8235507768800 31 NB (by decide +kernel) rfl (by decide))

private theorem near705 : Good 4 20085390227 238839180528000 31 NB :=
  (chkN_sound [] sk_nil 4 20085390227 238839180528000 31 NB (by decide +kernel) rfl (by decide))

private theorem near706 : Good 4 4848197641 57648562953111 31 NB :=
  (chkN_sound [] sk_nil 4 4848197641 57648562953111 31 NB (by decide +kernel) rfl (by decide))

private theorem near707 : Good 4 1170254603 13899194577840 31 NB :=
  (chkN_sound [] sk_nil 4 1170254603 13899194577840 31 NB (by decide +kernel) rfl (by decide))

private theorem near708 : Good 4 33937383487 403539949243288 31 NB :=
  (chkN_sound [] sk_nil 4 33937383487 403539949243288 31 NB (by decide +kernel) rfl (by decide))

private theorem near709 : Good 4 8191782221 97294362340110 31 NB :=
  (chkN_sound [] sk_nil 4 8191782221 97294362340110 31 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 4 57342475547 681060536676000 31 NB :=
  (chkN_sound [] sk_nil 4 57342475547 681060536676000 31 NB (by decide +kernel) rfl (by decide))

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

private lemma covSeven {m : ℕ} (hm : 0 < m) (h9 : 9 ∣ m) (h45 : 45 ≤ m) (hnd : ¬ 7 ∣ m)
    (hcov : Cov (m * 7 ^ 2)) : ∀ j, Cov (m * 7 ^ (2 + j))
  | 0 => hcov
  | j + 1 => by
    have ih := covSeven hm h9 h45 hnd hcov j
    have hd : m ∣ m * 7 ^ (2 + j) := dvd_mul_right _ _
    have h3 : 3 ∣ m * 7 ^ (2 + j) := (dvd_trans (by decide : 3 ∣ 9) h9).trans hd
    have hund : 7 ^ 2 ≤ 7 ^ (2 + j) := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega)
    have hlow : 45 * 49 ≤ m * 7 ^ (2 + j) := Nat.mul_le_mul h45 hund
    have hbig := three_le_prop h3 (by positivity)
    refine cov_lift (k := 2+j) (by decide) hnd hm 13 ih (residues7 hm h9) ?_ ?_
    · intro t ht ht'
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_succ _)))
        (by positivity)), hs⟩
    · have hu := propsum_mono hd (by positivity)
      have hs := propsum hm
      have hv := Nat.le_of_dvd (by positivity) hd
      omega

private def Seed (p a b : ℕ) : Prop :=
  let u := 7 ^ a * p ^ b
  let s := 9841 * sigmaPE 7 a * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p a b u s : ℕ} (hu : 7 ^ a * p ^ b = u)
    (hs : 9841 * sigmaPE 7 a * sigmaPE p b = s) (hinv : 11523 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j p : ℕ} (hp : 0 < p) (ha : i ≤ a) (hb : j ≤ b) :
    6561 * (7 ^ i * p ^ j) * (p+2) ^ 4 ≤ 6561 * (7 ^ a * p ^ b) * (p+2) ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right hp hb)))

private lemma seeds17 {a b : ℕ} (ha : 3 ≤ a) (hne : a ≠ 4) (hb : 1 ≤ b)
    (h : 6561 * (7 ^ a * 17 ^ b) * (17+2) ^ 4 < NB) : Seed 17 a b := by
  have hmax : a ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 13 * 17 ^ 1) * (17+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 17) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 3 * 17 ^ 8) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 5831) (s := 70855200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near42 (by decide +kernel)
    · exact seed_of_checks (u := 99127) (s := 1208474800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near203 (by decide +kernel)
    · exact seed_of_checks (u := 1685159) (s := 20548008000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near211 (by decide +kernel)
    · exact seed_of_checks (u := 28647703) (s := 349320072400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near265 (by decide +kernel)
    · exact seed_of_checks (u := 487010951) (s := 5938445167200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 8279186167) (s := 100953571778800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near268 (by decide +kernel)
    · exact seed_of_checks (u := 140746164839) (s := 1716210724176000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near269 (by decide +kernel)
  · exact (hne rfl).elim
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 5 * 17 ^ 7) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 285719) (s := 3473321904) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4857223) (s := 59239434696) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near284 (by decide +kernel)
    · exact seed_of_checks (u := 82572791) (s := 1007263352160) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1403737447) (s := 17123669949048) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near286 (by decide +kernel)
    · exact seed_of_checks (u := 23863536599) (s := 291102582096144) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 405680122183) (s := 4948744088596776) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near287 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 6 * 17 ^ 6) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2000033) (s := 24313430466) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near300 (by decide +kernel)
    · exact seed_of_checks (u := 34000561) (s := 414679064059) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near339 (by decide +kernel)
    · exact seed_of_checks (u := 578009537) (s := 7050894835140) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near341 (by decide +kernel)
    · exact seed_of_checks (u := 9826162129) (s := 119866562943517) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near344 (by decide +kernel)
    · exact seed_of_checks (u := 167044756193) (s := 2037732920785926) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 7 * 17 ^ 6) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 14000231) (s := 170194190400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near355 (by decide +kernel)
    · exact seed_of_checks (u := 238003927) (s := 2902756469600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near385 (by decide +kernel)
    · exact seed_of_checks (u := 4046066759) (s := 49356315216000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near386 (by decide +kernel)
    · exact seed_of_checks (u := 68783134903) (s := 839066813904800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near387 (by decide +kernel)
    · exact seed_of_checks (u := 1169313293351) (s := 14264145291614400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 8 * 17 ^ 5) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 98001617) (s := 1191359509938) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1666027489) (s := 20319298308387) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near388 (by decide +kernel)
    · exact seed_of_checks (u := 28322467313) (s := 345494257882020) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 481481944321) (s := 5873468570633781) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near389 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 9 * 17 ^ 4) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 686011319) (s := 8339516746704) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near391 (by decide +kernel)
    · exact seed_of_checks (u := 11662192423) (s := 142235091179896) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near395 (by decide +kernel)
    · exact seed_of_checks (u := 198257271191) (s := 2418459856544160) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near396 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 10 * 17 ^ 3) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 4802079233) (s := 58376617404066) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near397 (by decide +kernel)
    · exact seed_of_checks (u := 81635346961) (s := 995645641280459) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near398 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 11 * 17 ^ 3) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 33614554631) (s := 408636322005600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 571447428727) (s := 6969519491984400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near399 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 12 * 17 ^ 2) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 235301882417) (s := 2860454254216338) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near400 (by decide +kernel)

private lemma seeds19 {a b : ℕ} (ha : 3 ≤ a) (hne : a ≠ 4) (hb : 1 ≤ b)
    (h : 6561 * (7 ^ a * 19 ^ b) * (19+2) ^ 4 < NB) : Seed 19 a b := by
  have hmax : a ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 13 * 19 ^ 1) * (19+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 19) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 3 * 19 ^ 8) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 6517) (s := 78728000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near494 (by decide +kernel)
    · exact seed_of_checks (u := 123823) (s := 1499768400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near521 (by decide +kernel)
    · exact seed_of_checks (u := 2352637) (s := 28499536000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near564 (by decide +kernel)
    · exact seed_of_checks (u := 44700103) (s := 541495120400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near578 (by decide +kernel)
    · exact seed_of_checks (u := 849301957) (s := 10288411224000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 16136737183) (s := 195479817192400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near579 (by decide +kernel)
    · exact seed_of_checks (u := 306598006477) (s := 3714116530592000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near580 (by decide +kernel)
  · exact (hne rfl).elim
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 5 * 19 ^ 6) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 319333) (s := 3859246560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6067327) (s := 73518646968) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 115279213) (s := 1397047254720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2190305047) (s := 26544090802008) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 41615795893) (s := 504337918200480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 6 * 19 ^ 6) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2235331) (s := 27014922740) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near601 (by decide +kernel)
    · exact seed_of_checks (u := 42471289) (s := 514634278197) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near604 (by decide +kernel)
    · exact seed_of_checks (u := 806954491) (s := 9779402031880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near606 (by decide +kernel)
    · exact seed_of_checks (u := 15332135329) (s := 185809989351857) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near607 (by decide +kernel)
    · exact seed_of_checks (u := 291310571251) (s := 3530391148431420) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 7 * 19 ^ 5) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 15647317) (s := 189104656000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near622 (by decide +kernel)
    · exact seed_of_checks (u := 297299023) (s := 3602443696800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near628 (by decide +kernel)
    · exact seed_of_checks (u := 5648681437) (s := 68455885472000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near630 (by decide +kernel)
    · exact seed_of_checks (u := 107324947303) (s := 1300671279200800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near631 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 8 * 19 ^ 5) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 109531219) (s := 1323732788820) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2081093161) (s := 25217109627021) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 39540770059) (s := 479191269552840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 751274631121) (s := 9104700308143401) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 9 * 19 ^ 4) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 766718533) (s := 9266129718560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near634 (by decide +kernel)
    · exact seed_of_checks (u := 14567652127) (s := 176519771138568) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near635 (by decide +kernel)
    · exact seed_of_checks (u := 276785390413) (s := 3354338958118720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near636 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 10 * 19 ^ 3) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 5367029731) (s := 64862908226740) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near638 (by decide +kernel)
    · exact seed_of_checks (u := 101973564889) (s := 1235638401719397) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near639 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 11 * 19 ^ 3) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 37569208117) (s := 454040357784000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 713814954223) (s := 8649468815785200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 12 * 19 ^ 2) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 262984456819) (s := 3178282504684820) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near640 (by decide +kernel)

private lemma seeds23 {a b : ℕ} (ha : 3 ≤ a) (hne : a ≠ 4) (hb : 1 ≤ b)
    (h : 6561 * (7 ^ a * 23 ^ b) * (23+2) ^ 4 < NB) : Seed 23 a b := by
  have hmax : a ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 13 * 23 ^ 1) * (23+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 23) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 3 * 23 ^ 7) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 7889) (s := 94473600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near654 (by decide +kernel)
    · exact seed_of_checks (u := 181447) (s := 2176829200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near666 (by decide +kernel)
    · exact seed_of_checks (u := 4173281) (s := 50071008000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near672 (by decide +kernel)
    · exact seed_of_checks (u := 95985463) (s := 1151637120400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near673 (by decide +kernel)
    · exact seed_of_checks (u := 2207665649) (s := 26487657705600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 50776309927) (s := 609216131165200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near674 (by decide +kernel)
  · exact (hne rfl).elim
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 5 * 23 ^ 6) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 386561) (s := 4631095872) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near675 (by decide +kernel)
    · exact seed_of_checks (u := 8890903) (s := 106708167384) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near676 (by decide +kernel)
    · exact seed_of_checks (u := 204490769) (s := 2454480812160) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near677 (by decide +kernel)
    · exact seed_of_checks (u := 4703287687) (s := 56453251642008) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near678 (by decide +kernel)
    · exact seed_of_checks (u := 108175616801) (s := 1298424980728512) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 6 * 23 ^ 5) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2705927) (s := 32417907288) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near679 (by decide +kernel)
    · exact seed_of_checks (u := 62236321) (s := 746962613761) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near680 (by decide +kernel)
    · exact seed_of_checks (u := 1431435383) (s := 17181490862640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near681 (by decide +kernel)
    · exact seed_of_checks (u := 32923013809) (s := 395175640586857) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near682 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 7 * 23 ^ 5) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 18941489) (s := 226925587200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near684 (by decide +kernel)
    · exact seed_of_checks (u := 435654247) (s := 5228743738400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near685 (by decide +kernel)
    · exact seed_of_checks (u := 10020047681) (s := 120270561216000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near686 (by decide +kernel)
    · exact seed_of_checks (u := 230461096663) (s := 2766232363200800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near687 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 8 * 23 ^ 4) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 132590423) (s := 1588479346584) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 3049579729) (s := 36601211610873) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 70140333767) (s := 841894053689520) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 9 * 23 ^ 3) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 928132961) (s := 11119355662272) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near688 (by decide +kernel)
    · exact seed_of_checks (u := 21347058103) (s := 256208486718184) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near689 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 10 * 23 ^ 3) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 6496930727) (s := 77835489872088) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near690 (by decide +kernel)
    · exact seed_of_checks (u := 149429406721) (s := 1793459412469361) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near691 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 11 * 23 ^ 2) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 45478515089) (s := 544848429340800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near692 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 12 * 23 ^ 2) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 318349605623) (s := 3813939005621784) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near693 (by decide +kernel)

private lemma seeds29 {a b : ℕ} (ha : 3 ≤ a) (hne : a ≠ 4) (hb : 1 ≤ b)
    (h : 6561 * (7 ^ a * 29 ^ b) * (29+2) ^ 4 < NB) : Seed 29 a b := by
  have hmax : a ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 12 * 29 ^ 1) * (29+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 29) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 3 * 29 ^ 6) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 9947) (s := 118092000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near694 (by decide +kernel)
    · exact seed_of_checks (u := 288463) (s := 3428604400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near695 (by decide +kernel)
    · exact seed_of_checks (u := 8365427) (s := 99433464000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near696 (by decide +kernel)
    · exact seed_of_checks (u := 242597383) (s := 2883574392400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near697 (by decide +kernel)
    · exact seed_of_checks (u := 7035324107) (s := 83623661316000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near698 (by decide +kernel)
  · exact (hne rfl).elim
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 5 * 29 ^ 5) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 487403) (s := 5788869840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near699 (by decide +kernel)
    · exact seed_of_checks (u := 14134687) (s := 168070187688) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near700 (by decide +kernel)
    · exact seed_of_checks (u := 409905923) (s := 4874228405280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near701 (by decide +kernel)
    · exact seed_of_checks (u := 11887271767) (s := 141352816715448) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near702 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 6 * 29 ^ 5) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 3411821) (s := 40522384110) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 98942809) (s := 1176499885327) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2869341461) (s := 34119847420620) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 83210902369) (s := 989476925944117) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 7 * 29 ^ 4) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 23882747) (s := 283656984000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near703 (by decide +kernel)
    · exact seed_of_checks (u := 692599663) (s := 8235507768800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near704 (by decide +kernel)
    · exact seed_of_checks (u := 20085390227) (s := 238839180528000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near705 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 8 * 29 ^ 4) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 167179229) (s := 1985599183230) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4848197641) (s := 57648562953111) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near706 (by decide +kernel)
    · exact seed_of_checks (u := 140597731589) (s := 1671874512279660) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 9 * 29 ^ 3) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1170254603) (s := 13899194577840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near707 (by decide +kernel)
    · exact seed_of_checks (u := 33937383487) (s := 403539949243288) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near708 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 10 * 29 ^ 2) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 8191782221) (s := 97294362340110) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near709 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 11 * 29 ^ 2) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 57342475547) (s := 681060536676000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near710 (by decide +kernel)

private lemma sig37 (a : ℕ) : ∑ d ∈ (6561 * 7 ^ a).divisors, d = 9841 * sigmaPE 7 a := by
  rw [sig_mul_pow (by decide) (by decide), show (6561 : ℕ) = 3 ^ 8 by decide,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma nd250 {a : ℕ} (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 6561 * 7 ^ a := by
  rw [show 6561 * 7 ^ a = 3 ^ 8 * 7 ^ a by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (321489 * p ^ (k+1)))
    (seeds : ∀ {a b}, 3 ≤ a → a ≠ 4 → 1 ≤ b → 6561 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB → Seed p a b)
    (ha : 3 ≤ a) (hne : a ≠ 4)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 6561 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (6561 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (6561 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have ha2 : 2 ≤ a := by omega
  have hu0 : 91 ≤ 7 ^ a * p ^ b := by
    have h49 : 7 ^ 2 ≤ 7 ^ a := Nat.pow_le_pow_right (by decide) ha2
    exact le_trans (by decide : 91 ≤ 7 ^ 2 * 17) (Nat.mul_le_mul h49 (hp17.trans (pow_ge_self hp.pos hb)))
  have hbase : 321489 ∣ 6561 * (7 ^ a * p ^ b) :=
    Nat.mul_dvd_mul_left 6561 (dvd_mul_of_dvd_left (pow_dvd_pow 7 ha2) _)
  have hcov : Cov (6561 * (7 ^ a * p ^ b)) := by
    have hstart : Cov (6561 * p ^ b * 7 ^ 2) := by
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
      rw [show 6561 * p ^ (j + 1) * 7 ^ 2 = 321489 * p ^ (j + 1) by ring]
      exact hcov_p j
    have hnd : ¬ 7 ∣ 6561 * p ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 6561) h
      · exact not_dvd_pow (by decide) hp (by omega) h
    have hp0 := hp.pos
    have h45 : 45 ≤ 6561 * p ^ b := by
      have : 0 < p ^ b := by positivity
      omega
    obtain ⟨j, rfl⟩ : ∃ j, a = 2 + j := ⟨a-2, by omega⟩
    rw [show 6561 * (7 ^ (2+j) * p ^ b) = 6561 * p ^ b * 7 ^ (2+j) by ring]
    exact covSeven (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 6561) _) h45 hnd hstart j
  have hsig : ∑ d ∈ (6561 * (7 ^ a * p ^ b)).divisors, d = 9841 * sigmaPE 7 a * sigmaPE p b :=
    sig_step hp (nd250 p hp hp17) (sig37 a)
  have small : 6561 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 6561 * (7 ^ a * p ^ b) * (p+2) ^ 4 =
      6561 * (7 ^ a * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds ha hne hb small
  exact core_gen (lo := p + 2) (by omega) hu0 hsig hcov hbase
    (fun q hq h => nd_step hq hp (by omega) (nd250 q hq (by omega))) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

private lemma bound31 {a q0 e0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp0 : q0.Prime) (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (h31 : 31 ≤ q0) (g1 : q0 + 2 ≤ q1) (g2 : q1 + 2 ≤ q2) (g3 : q2 + 2 ≤ q3) (g4 : q3 + 2 ≤ q4)
    (hW : (6561 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
  have h37 : 37 ≤ q1 := prime_gap hp1 (a := 33) (by omega) (by decide)
  have h41 : 41 ≤ q2 := prime_gap hp2 (a := 39) (by omega) (by decide)
  have h43 : 43 ≤ q3 := by omega
  have h47 : 47 ≤ q4 := prime_gap hp4 (a := 45) (by omega) (by decide)
  have s0 := sig37 a
  have s1 := sig_step (e := e0) hp0 (nd250 q0 hp0 (by omega)) s0
  have b0 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 31) h31 e0).le
  have s2 := sig_step (e := e1) hp1 (nd_step hp1 hp0 (by omega) (nd250 q1 hp1 (by omega))) s1
  have b1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 37) h37 e1).le
  have s3 := sig_step (e := e2) hp2 (nd_step hp2 hp1 (by omega) (nd_step hp2 hp0 (by omega) (nd250 q2 hp2 (by omega)))) s2
  have b2 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 41) h41 e2).le
  have s4 := sig_step (e := e3) hp3 (nd_step hp3 hp2 (by omega) (nd_step hp3 hp1 (by omega) (nd_step hp3 hp0 (by omega) (nd250 q3 hp3 (by omega))))) s3
  have b3 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 43) h43 e3).le
  have s5 := sig_step (e := e4) hp4 (nd_step hp4 hp3 (by omega) (nd_step hp4 hp2 (by omega) (nd_step hp4 hp1 (by omega) (nd_step hp4 hp0 (by omega) (nd250 q4 hp4 (by omega)))))) s4
  have b4 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 47) h47 e4).le
  have b7 := (sigmaPE_mul_sub_lt (by decide : 1 ≤ 7) a).le
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 9841 b7) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (9841 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 ≤ (2 * (6561 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by
    calc (9841 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 =
          (9841 * (sigmaPE 7 a * (7 - 1))) * ((sigmaPE q0 e0 * (31 - 1)) * (sigmaPE q1 e1 * (37 - 1)) * (sigmaPE q2 e2 * (41 - 1)) * (sigmaPE q3 e3 * (43 - 1)) * (sigmaPE q4 e4 * (47 - 1))) := by norm_num; ring
      _ ≤ (9841 * (7 * 7 ^ a)) * ((q0 ^ e0 * 31) * (q1 ^ e1 * 37) * (q2 ^ e2 * 41) * (q3 ^ e3 * 43) * (q4 ^ e4 * 47)) := hprod
      _ = (9841 * 7 * 95041567) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (13122 * 500774400) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (6561 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 6561 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro atFour xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  have he3 : e3 = 8 := (he3_eq rfl).symm
  subst e3
  change 3 ≤ a at ha
  by_cases h4 : a = 4
  · subst a
    exact atFour [(3,8),(7,4)] ys
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩ .nil), hys, hlen⟩ hpair
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 6561 * (7 ^ a * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  by_cases hp31 : 31 ≤ p
  · exact FivePrimes.bound31 hp hq1 hq2 hq3 hq4 hp31 h01 h12 h23 h34 hW
  have hcases : p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases hcases with rfl | rfl | rfl | rfl
  · exact FivePrimes.core hp hp17 FivePrimes.cov17 FivePrimes.seeds17 ha h4 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov19 FivePrimes.seeds19 ha h4 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov23 FivePrimes.seeds23 ha h4 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov29 FivePrimes.seeds29 ha h4 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
