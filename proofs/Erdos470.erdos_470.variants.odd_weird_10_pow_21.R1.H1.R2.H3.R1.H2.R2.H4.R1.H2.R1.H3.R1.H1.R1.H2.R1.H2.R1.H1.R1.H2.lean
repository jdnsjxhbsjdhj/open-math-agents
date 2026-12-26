import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-
Use the supplied closure when a ≥ 3. At a=1,2 the uniform 7/6 estimate
and 31,37,41,43,47 force the first free prime p below 31. Starting at
3^8·7·p, lift coverage with margin 46 first through p, then through 7
using residues from 1,3,9. There are 59 pairs (a,b) to check for the
four remaining lifts and the ten small exceptional excesses.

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


private lemma sig45927 : ∑ d ∈ Nat.divisors 45927, d = 78728 := by
  rw [show (45927 : ℕ) = 3 ^ 8 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 45927 % d = 0 ∧ d < 45927) {N : ℕ}
    (hN : 45927 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (45927 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 45927 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sub45927 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 45927) : R ⊆ Nat.divisors 45927 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [260253, 111537, 86751, 45927, 37179, 28917, 15309, 12393, 9639, 6561, 5103, 4131, 3213, 2187, 1701, 1377, 1071, 729, 567, 459, 357, 243, 189, 153, 119, 81, 63, 51, 27, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (780759 % d) 0 && Nat.blt d 780759) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 46 && Nat.ble 636299 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 46 ≤ t → t ≤ 636299 → ∃ T ⊆ (780759 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (780759 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (780759 : ℕ).properDivisors, d = 636345 := by
  have h := propsum (N := 45927 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig45927,
    show sigmaPE 17 1 = 18 by rfl, show 45927 * 17 ^ 1 = 780759 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 78728 * 18 = 636345 + 780759))

private lemma cov_base17 : Cov 780759 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 45927, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub45927 (by decide), by decide⟩
  · exact ⟨{1}, sub45927 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub45927 (by decide), by decide⟩
  · exact ⟨{3}, sub45927 (by decide), by decide⟩
  · exact ⟨{21}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub45927 (by decide), by decide⟩
  · exact ⟨{27, 81}, sub45927 (by decide), by decide⟩
  · exact ⟨{7}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub45927 (by decide), by decide⟩
  · exact ⟨{9}, sub45927 (by decide), by decide⟩
  · exact ⟨{27}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub45927 (by decide), by decide⟩
  · exact ⟨{63}, sub45927 (by decide), by decide⟩
  · exact ⟨{81}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub45927 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub45927 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub45927 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (45927 * 17 ^ (k + 1))
  | 0 => by
    rw [show 45927 * 17 ^ (0 + 1) = 780759 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 780759) (N := 45927 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig45927]
      omega

private def baseL19 : List ℕ := [290871, 124659, 96957, 45927, 41553, 32319, 15309, 13851, 10773, 6561, 5103, 4617, 3591, 2187, 1701, 1539, 1197, 729, 567, 513, 399, 243, 189, 171, 133, 81, 63, 57, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (872613 % d) 0 && Nat.blt d 872613) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 701901 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 701901 → ∃ T ⊆ (872613 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (872613 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (872613 : ℕ).properDivisors, d = 701947 := by
  have h := propsum (N := 45927 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig45927,
    show sigmaPE 19 1 = 20 by rfl, show 45927 * 19 ^ 1 = 872613 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 78728 * 20 = 701947 + 872613))

private lemma cov_base19 : Cov 872613 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 45927, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub45927 (by decide), by decide⟩
  · exact ⟨{1}, sub45927 (by decide), by decide⟩
  · exact ⟨{21}, sub45927 (by decide), by decide⟩
  · exact ⟨{3}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub45927 (by decide), by decide⟩
  · exact ⟨{81}, sub45927 (by decide), by decide⟩
  · exact ⟨{63}, sub45927 (by decide), by decide⟩
  · exact ⟨{7}, sub45927 (by decide), by decide⟩
  · exact ⟨{27}, sub45927 (by decide), by decide⟩
  · exact ⟨{9}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub45927 (by decide), by decide⟩
  · exact ⟨{3, 27}, sub45927 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub45927 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub45927 (by decide), by decide⟩
  · exact ⟨{9, 81}, sub45927 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub45927 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub45927 (by decide), by decide⟩
  · exact ⟨{9, 27}, sub45927 (by decide), by decide⟩
  · exact ⟨{189}, sub45927 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (45927 * 19 ^ (k + 1))
  | 0 => by
    rw [show 45927 * 19 ^ (0 + 1) = 872613 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 872613) (N := 45927 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig45927]
      omega

private def baseL23 : List ℕ := [352107, 150903, 117369, 50301, 45927, 39123, 16767, 15309, 13041, 6561, 5589, 5103, 4347, 2187, 1863, 1701, 1449, 729, 621, 567, 483, 243, 207, 189, 161, 81, 69, 63, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (1056321 % d) 0 && Nat.blt d 1056321) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 833105 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 833105 → ∃ T ⊆ (1056321 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (1056321 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (1056321 : ℕ).properDivisors, d = 833151 := by
  have h := propsum (N := 45927 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig45927,
    show sigmaPE 23 1 = 24 by rfl, show 45927 * 23 ^ 1 = 1056321 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 78728 * 24 = 833151 + 1056321))

private lemma cov_base23 : Cov 1056321 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 45927, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub45927 (by decide), by decide⟩
  · exact ⟨{1}, sub45927 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub45927 (by decide), by decide⟩
  · exact ⟨{3}, sub45927 (by decide), by decide⟩
  · exact ⟨{27}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 189}, sub45927 (by decide), by decide⟩
  · exact ⟨{7}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub45927 (by decide), by decide⟩
  · exact ⟨{9}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub45927 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub45927 (by decide), by decide⟩
  · exact ⟨{81}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub45927 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub45927 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub45927 (by decide), by decide⟩
  · exact ⟨{63}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub45927 (by decide), by decide⟩
  · exact ⟨{7, 81}, sub45927 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub45927 (by decide), by decide⟩
  · exact ⟨{21}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub45927 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (45927 * 23 ^ (k + 1))
  | 0 => by
    rw [show 45927 * 23 ^ (0 + 1) = 1056321 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 1056321) (N := 45927 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig45927]
      omega

private def baseL29 : List ℕ := [443961, 190269, 147987, 63423, 49329, 45927, 21141, 16443, 15309, 7047, 6561, 5481, 5103, 2349, 2187, 1827, 1701, 783, 729, 609, 567, 261, 243, 203, 189, 87, 81, 63, 29, 27, 21, 9, 7, 3, 1]

private def baseChk29 : Bool :=
  nodupBool baseL29 && baseL29.all (fun d => Nat.beq (1331883 % d) 0 && Nat.blt d 1331883) &&
    (subsetSumIvs baseL29).any (fun iv => Nat.ble iv.1 46 && Nat.ble 1029911 iv.2)

private theorem baseChk_ok29 : baseChk29 = true := by decide +kernel

private lemma base_facts29 :
    ∀ t, 46 ≤ t → t ≤ 1029911 → ∃ T ⊆ (1331883 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok29
  simp only [baseChk29, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL29 (nodup_of_nodupBool h1)
  have hsub : baseL29.toFinset ⊆ (1331883 : ℕ).properDivisors := by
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

private lemma base_sum29 : ∑ d ∈ (1331883 : ℕ).properDivisors, d = 1029957 := by
  have h := propsum (N := 45927 * 29 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig45927,
    show sigmaPE 29 1 = 30 by rfl, show 45927 * 29 ^ 1 = 1331883 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 78728 * 30 = 1029957 + 1331883))

private lemma cov_base29 : Cov 1331883 := by
  intro t h1 h2
  rw [base_sum29] at h2
  exact base_facts29 t h1 (by omega)

private lemma res29 : ∀ c, c < 29 →
    ∃ R ⊆ Nat.divisors 45927, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 29 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub45927 (by decide), by decide⟩
  · exact ⟨{1}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 3, 27}, sub45927 (by decide), by decide⟩
  · exact ⟨{3}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub45927 (by decide), by decide⟩
  · exact ⟨{63}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub45927 (by decide), by decide⟩
  · exact ⟨{7}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub45927 (by decide), by decide⟩
  · exact ⟨{9}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 3, 7}, sub45927 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 3, 9}, sub45927 (by decide), by decide⟩
  · exact ⟨{9, 63}, sub45927 (by decide), by decide⟩
  · exact ⟨{21, 81}, sub45927 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 7, 9}, sub45927 (by decide), by decide⟩
  · exact ⟨{3, 189}, sub45927 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 21, 27}, sub45927 (by decide), by decide⟩
  · exact ⟨{21}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub45927 (by decide), by decide⟩
  · exact ⟨{81}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 3, 21}, sub45927 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub45927 (by decide), by decide⟩
  · exact ⟨{27}, sub45927 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub45927 (by decide), by decide⟩

private lemma cov29 : ∀ k, Cov (45927 * 29 ^ (k + 1))
  | 0 => by
    rw [show 45927 * 29 ^ (0 + 1) = 1331883 by decide]
    exact cov_base29
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov29 k) res29 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts29 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨29^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 1331883) (N := 45927 * 29 ^ (k+1)) ⟨29 ^ k, by ring⟩ (by positivity)
      rw [base_sum29] at h
      rw [sig45927]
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
    (hcov0 : Cov (6561 * u0)) (h45927 : 45927 ∣ 6561 * u0)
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
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h45927 hdvd1) (by omega) _ hsm (by omega) hDs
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
private theorem near0 : Good 2 632720501 8291787266880 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 632720501 8291787266880 25 1301 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 632720501 8291787266880 1301 NB (by decide +kernel) rfl (by decide)))

private theorem near1 : Good 2 70091 906946560 33 NB :=
  (chkN_sound [] sk_nil 2 70091 906946560 33 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 2088080981 27046988654400 33 NB :=
  (chkN_sound [] sk_nil 2 2088080981 27046988654400 33 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 2006645822741 25992157003824960 33 NB :=
  (chkN_sound [] sk_nil 2 2006645822741 25992157003824960 33 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 4237478021 54593109679680 39 NB :=
  (chkN_sound [] sk_nil 2 4237478021 54593109679680 39 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 5801107410749 74737968228480960 39 NB :=
  (chkN_sound [] sk_nil 2 5801107410749 74737968228480960 39 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 3800741 48833403840 43 NB :=
  (chkN_sound [] sk_nil 2 3800741 48833403840 43 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 6389045621 82090142222400 43 NB :=
  (chkN_sound [] sk_nil 2 6389045621 82090142222400 43 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 10739985688901 137993530266221760 43 NB :=
  (chkN_sound [] sk_nil 2 10739985688901 137993530266221760 43 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 97223 1247051520 45 NB :=
  (chkN_sound [] sk_nil 2 97223 1247051520 45 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 179765327 2307045312000 45 NB :=
  (chkN_sound [] sk_nil 2 179765327 2307045312000 45 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 7729909061 99202976758080 45 NB :=
  (chkN_sound [] sk_nil 2 7729909061 99202976758080 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near12 : Good 3 2261 28342080 21 NB :=
  (good_split (chkN_sound [(2, 632720501, 8291787266880, 25), (2, 70091, 906946560, 33), (2, 2088080981, 27046988654400, 33), (2, 2006645822741, 25992157003824960, 33), (2, 4237478021, 54593109679680, 39), (2, 5801107410749, 74737968228480960, 39), (2, 3800741, 48833403840, 43), (2, 6389045621, 82090142222400, 43), (2, 10739985688901, 137993530266221760, 43), (2, 97223, 1247051520, 45), (2, 179765327, 2307045312000, 45), (2, 7729909061, 99202976758080, 45)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 (sk_cons near11 sk_nil)))))))))))) 3 2261 28342080 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2261 28342080 45 NB (by decide +kernel) rfl (by decide)))

private theorem near13 : Good 2 1372067501 17677692190080 43 NB :=
  (chkN_sound [] sk_nil 2 1372067501 17677692190080 43 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 2306445469181 29716631484508800 43 NB :=
  (chkN_sound [] sk_nil 2 2306445469181 29716631484508800 43 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 35097503 451432650240 45 NB :=
  (chkN_sound [] sk_nil 2 35097503 451432650240 45 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 64895283047 835150402944000 45 NB :=
  (chkN_sound [] sk_nil 2 64895283047 835150402944000 45 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 2790497171021 35911477586424960 45 NB :=
  (chkN_sound [] sk_nil 2 2790497171021 35911477586424960 45 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 1803032189 23156442990720 49 NB :=
  (chkN_sound [] sk_nil 2 1803032189 23156442990720 49 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 3982898105501 51153075038482560 49 NB :=
  (chkN_sound [] sk_nil 2 3982898105501 51153075038482560 49 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 6440376292301 82511844087404160 55 NB :=
  (chkN_sound [] sk_nil 2 6440376292301 82511844087404160 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near21 : Good 3 816221 10259832960 21 NB :=
  (good_split (chkN_sound [(2, 1372067501, 17677692190080, 43), (2, 2306445469181, 29716631484508800, 43), (2, 35097503, 451432650240, 45), (2, 64895283047, 835150402944000, 45), (2, 2790497171021, 35911477586424960, 45), (2, 1803032189, 23156442990720, 49), (2, 3982898105501, 51153075038482560, 49), (2, 6440376292301, 82511844087404160, 55)] (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 sk_nil)))))))) 3 816221 10259832960 21 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 816221 10259832960 59 NB (by decide +kernel) rfl (by decide)))

private theorem near22 : Good 2 53984040719 690276319681104 61 NB :=
  (chkN_sound [] sk_nil 2 53984040719 690276319681104 61 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 946000139 12086171087328 63 NB :=
  (chkN_sound [] sk_nil 2 946000139 12086171087328 63 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 3520066517219 44984728787034816 63 NB :=
  (chkN_sound [] sk_nil 2 3520066517219 44984728787034816 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near25 : Good 3 15508199 194938243344 21 NB :=
  (good_split (chkN_sound [(2, 53984040719, 690276319681104, 61), (2, 946000139, 12086171087328, 63), (2, 3520066517219, 44984728787034816, 63)] (sk_cons near22 (sk_cons near23 (sk_cons near24 sk_nil))) 3 15508199 194938243344 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15508199 194938243344 63 NB (by decide +kernel) rfl (by decide)))

private theorem near26 : Good 3 33301079 414589363344 25 NB :=
  (chkN_sound [] sk_nil 3 33301079 414589363344 25 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 3 100079 1234297584 31 NB :=
  (chkN_sound [] sk_nil 3 100079 1234297584 31 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 3 3689 45347328 33 NB :=
  (chkN_sound [] sk_nil 3 3689 45347328 33 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 3 109898999 1352349432720 33 NB :=
  (chkN_sound [] sk_nil 3 109898999 1352349432720 33 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 3 105612938039 1299607850191248 33 NB :=
  (chkN_sound [] sk_nil 3 105612938039 1299607850191248 33 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 3 4403 53849952 39 NB :=
  (chkN_sound [] sk_nil 3 4403 53849952 39 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 3 223025159 2729655483984 39 NB :=
  (chkN_sound [] sk_nil 3 223025159 2729655483984 39 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 3 305321442671 3736898411424048 39 NB :=
  (chkN_sound [] sk_nil 3 305321442671 3736898411424048 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near34 : Good 4 119 1417104 19 NB :=
  (good_split (chkN_sound [(3, 2261, 28342080, 21), (3, 816221, 10259832960, 21), (3, 15508199, 194938243344, 21), (3, 33301079, 414589363344, 25), (3, 100079, 1234297584, 31), (3, 3689, 45347328, 33), (3, 109898999, 1352349432720, 33), (3, 105612938039, 1299607850191248, 33), (3, 4403, 53849952, 39), (3, 223025159, 2729655483984, 39), (3, 305321442671, 3736898411424048, 39)] (sk_cons near12 (sk_cons near21 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 sk_nil))))))))))) 4 119 1417104 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 119 1417104 39 NB (by decide +kernel) rfl (by decide)))

private theorem near35 : Good 2 32325517 421032620320 31 NB :=
  (chkN_sound [] sk_nil 2 32325517 421032620320 31 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 27185759797 354102935386720 31 NB :=
  (chkN_sound [] sk_nil 2 27185759797 354102935386720 31 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 788387034113 10268985609604800 31 NB :=
  (chkN_sound [] sk_nil 2 788387034113 10268985609604800 31 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 1191547 15468477440 33 NB :=
  (chkN_sound [] sk_nil 2 1191547 15468477440 33 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 36937957 480006190560 33 NB :=
  (chkN_sound [] sk_nil 2 36937957 480006190560 33 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 1145076667 14880675297280 33 NB :=
  (chkN_sound [] sk_nil 2 1145076667 14880675297280 33 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 35497376677 461301417605600 33 NB :=
  (chkN_sound [] sk_nil 2 35497376677 461301417605600 33 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 52620253 680129617440 39 NB :=
  (chkN_sound [] sk_nil 2 52620253 680129617440 39 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 72037126357 931115815092320 39 NB :=
  (chkN_sound [] sk_nil 2 72037126357 931115815092320 39 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 1575917 20302376640 43 NB :=
  (chkN_sound [] sk_nil 2 1575917 20302376640 43 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 64612597 832880832160 43 NB :=
  (chkN_sound [] sk_nil 2 64612597 832880832160 43 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 2649116477 34148597508480 43 NB :=
  (chkN_sound [] sk_nil 2 2649116477 34148597508480 43 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 108613775557 1400092981237600 43 NB :=
  (chkN_sound [] sk_nil 2 108613775557 1400092981237600 43 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 1806539 23202716160 49 NB :=
  (chkN_sound [] sk_nil 2 1806539 23202716160 49 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 84907333 1091011049440 49 NB :=
  (chkN_sound [] sk_nil 2 84907333 1091011049440 49 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 187560298597 2410066610929120 49 NB :=
  (chkN_sound [] sk_nil 2 187560298597 2410066610929120 49 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 107969533 1383945340960 55 NB :=
  (chkN_sound [] sk_nil 2 107969533 1383945340960 55 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 303286418197 3887528565812320 55 NB :=
  (chkN_sound [] sk_nil 2 303286418197 3887528565812320 55 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 2267783 29003395200 61 NB :=
  (chkN_sound [] sk_nil 2 2267783 29003395200 61 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 133799197 1711683706720 61 NB :=
  (chkN_sound [] sk_nil 2 133799197 1711683706720 61 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 7894152623 100989822086400 61 NB :=
  (chkN_sound [] sk_nil 2 7894152623 100989822086400 61 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 465755004757 5958399986487520 61 NB :=
  (chkN_sound [] sk_nil 2 465755004757 5958399986487520 61 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 2344657 29970175040 63 NB :=
  (chkN_sound [] sk_nil 2 2344657 29970175040 63 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 143024077 1828664067360 63 NB :=
  (chkN_sound [] sk_nil 2 143024077 1828664067360 63 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 8724468697 111548991498880 63 NB :=
  (chkN_sound [] sk_nil 2 8724468697 111548991498880 63 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 532192590517 6804488964821600 63 NB :=
  (chkN_sound [] sk_nil 2 532192590517 6804488964821600 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near61 : Good 3 38437 483389920 21 NB :=
  (good_split (chkN_sound [(2, 32325517, 421032620320, 31), (2, 27185759797, 354102935386720, 31), (2, 788387034113, 10268985609604800, 31), (2, 1191547, 15468477440, 33), (2, 36937957, 480006190560, 33), (2, 1145076667, 14880675297280, 33), (2, 35497376677, 461301417605600, 33), (2, 52620253, 680129617440, 39), (2, 72037126357, 931115815092320, 39), (2, 1575917, 20302376640, 43), (2, 64612597, 832880832160, 43), (2, 2649116477, 34148597508480, 43), (2, 108613775557, 1400092981237600, 43)] (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 sk_nil))))))))))))) 3 38437 483389920 21 43 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1806539, 23202716160, 49), (2, 84907333, 1091011049440, 49), (2, 187560298597, 2410066610929120, 49), (2, 107969533, 1383945340960, 55), (2, 303286418197, 3887528565812320, 55), (2, 2267783, 29003395200, 61), (2, 133799197, 1711683706720, 61), (2, 7894152623, 100989822086400, 61), (2, 465755004757, 5958399986487520, 61), (2, 2344657, 29970175040, 63), (2, 143024077, 1828664067360, 63), (2, 8724468697, 111548991498880, 63), (2, 532192590517, 6804488964821600, 63)] (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 sk_nil))))))))))))) 3 38437 483389920 43 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38437 483389920 63 NB (by decide +kernel) rfl (by decide))))

private theorem near62 : Good 2 614184823 8020671417096 31 NB :=
  (chkN_sound [] sk_nil 2 614184823 8020671417096 31 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 516529436143 6745660919117016 31 NB :=
  (chkN_sound [] sk_nil 2 516529436143 6745660919117016 31 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 22639393 294674495232 33 NB :=
  (chkN_sound [] sk_nil 2 22639393 294674495232 33 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 21756456673 283476864413184 33 NB :=
  (chkN_sound [] sk_nil 2 21756456673 283476864413184 33 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 674450156863 8787792005386680 33 NB :=
  (chkN_sound [] sk_nil 2 674450156863 8787792005386680 33 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 1368705400783 17737756277508696 39 NB :=
  (chkN_sound [] sk_nil 2 1368705400783 17737756277508696 39 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 1227639343 15866379852648 43 NB :=
  (chkN_sound [] sk_nil 2 1227639343 15866379852648 43 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 2063661735583 26671771292576280 43 NB :=
  (chkN_sound [] sk_nil 2 2063661735583 26671771292576280 43 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 31403029 405177430944 45 NB :=
  (chkN_sound [] sk_nil 2 31403029 405177430944 45 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 1350330247 17431838108568 45 NB :=
  (chkN_sound [] sk_nil 2 1350330247 17431838108568 45 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 58064200621 749578247246400 45 NB :=
  (chkN_sound [] sk_nil 2 58064200621 749578247246400 45 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 2496760626703 32231873840173176 45 NB :=
  (chkN_sound [] sk_nil 2 2496760626703 32231873840173176 45 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 10111659219823 129625514779851480 63 NB :=
  (chkN_sound [] sk_nil 2 10111659219823 129625514779851480 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near75 : Good 3 730303 9208577976 21 NB :=
  (good_split (chkN_sound [(2, 614184823, 8020671417096, 31), (2, 516529436143, 6745660919117016, 31), (2, 22639393, 294674495232, 33), (2, 21756456673, 283476864413184, 33), (2, 674450156863, 8787792005386680, 33), (2, 1368705400783, 17737756277508696, 39), (2, 1227639343, 15866379852648, 43), (2, 2063661735583, 26671771292576280, 43), (2, 31403029, 405177430944, 45), (2, 1350330247, 17431838108568, 45), (2, 58064200621, 749578247246400, 45), (2, 2496760626703, 32231873840173176, 45)] (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 sk_nil)))))))))))) 3 730303 9208577976 21 45 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 10111659219823, 129625514779851480, 63)] (sk_cons near74 sk_nil) 3 730303 9208577976 45 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 730303 9208577976 67 NB (by decide +kernel) rfl (by decide))))

private theorem near76 : Good 2 338415837473 4420175435270400 31 NB :=
  (chkN_sound [] sk_nil 2 338415837473 4420175435270400 31 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 430148467 5599588833280 33 NB :=
  (chkN_sound [] sk_nil 2 430148467 5599588833280 33 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 13334602477 173762240982720 33 NB :=
  (chkN_sound [] sk_nil 2 13334602477 173762240982720 33 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 413372676787 5386804457615360 33 NB :=
  (chkN_sound [] sk_nil 2 413372676787 5386804457615360 33 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 12814552980397 166991113173227200 33 NB :=
  (chkN_sound [] sk_nil 2 12814552980397 166991113173227200 33 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 18995911333 246206921513280 39 NB :=
  (chkN_sound [] sk_nil 2 18995911333 246206921513280 39 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 26005402614877 337063925063419840 39 NB :=
  (chkN_sound [] sk_nil 2 26005402614877 337063925063419840 39 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 568906037 7349460343680 43 NB :=
  (chkN_sound [] sk_nil 2 568906037 7349460343680 43 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 23325147517 301502861241920 43 NB :=
  (chkN_sound [] sk_nil 2 23325147517 301502861241920 43 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 956331048197 12361792298069760 43 NB :=
  (chkN_sound [] sk_nil 2 956331048197 12361792298069760 43 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 39209572976077 506833659208011200 43 NB :=
  (chkN_sound [] sk_nil 2 39209572976077 506833659208011200 43 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 818669663 10499229062400 61 NB :=
  (chkN_sound [] sk_nil 2 818669663 10499229062400 61 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 48301510117 619629501832640 61 NB :=
  (chkN_sound [] sk_nil 2 48301510117 619629501832640 61 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 2849789096903 36558315595276800 61 NB :=
  (chkN_sound [] sk_nil 2 2849789096903 36558315595276800 61 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 846421177 10849203364480 63 NB :=
  (chkN_sound [] sk_nil 2 846421177 10849203364480 63 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 51631691797 661976392384320 63 NB :=
  (chkN_sound [] sk_nil 2 51631691797 661976392384320 63 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 3149533199617 40380734922594560 63 NB :=
  (chkN_sound [] sk_nil 2 3149533199617 40380734922594560 63 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 62288273173 797416447289280 69 NB :=
  (chkN_sound [] sk_nil 2 62288273173 797416447289280 69 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 985178747 12599074874880 73 NB :=
  (chkN_sound [] sk_nil 2 985178747 12599074874880 73 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 69947691037 894709303267520 73 NB :=
  (chkN_sound [] sk_nil 2 69947691037 894709303267520 73 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 5397905360869 69018432113196800 75 NB :=
  (chkN_sound [] sk_nil 2 5397905360869 69018432113196800 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near97 : Good 3 13875757 174987151040 21 NB :=
  (good_split (chkN_sound [(2, 338415837473, 4420175435270400, 31), (2, 430148467, 5599588833280, 33), (2, 13334602477, 173762240982720, 33), (2, 413372676787, 5386804457615360, 33), (2, 12814552980397, 166991113173227200, 33), (2, 18995911333, 246206921513280, 39), (2, 26005402614877, 337063925063419840, 39), (2, 568906037, 7349460343680, 43), (2, 23325147517, 301502861241920, 43), (2, 956331048197, 12361792298069760, 43), (2, 39209572976077, 506833659208011200, 43)] (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 sk_nil))))))))))) 3 13875757 174987151040 21 43 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 818669663, 10499229062400, 61), (2, 48301510117, 619629501832640, 61), (2, 2849789096903, 36558315595276800, 61), (2, 846421177, 10849203364480, 63), (2, 51631691797, 661976392384320, 63), (2, 3149533199617, 40380734922594560, 63), (2, 62288273173, 797416447289280, 69), (2, 985178747, 12599074874880, 73), (2, 69947691037, 894709303267520, 73), (2, 5397905360869, 69018432113196800, 75)] (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 sk_nil)))))))))) 3 13875757 174987151040 43 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13875757 174987151040 75 NB (by decide +kernel) rfl (by decide))))

private theorem near98 : Good 2 8172820873 106392961256192 33 NB :=
  (chkN_sound [] sk_nil 2 8172820873 106392961256192 33 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 253357447063 3301506578981208 33 NB :=
  (chkN_sound [] sk_nil 2 253357447063 3301506578981208 33 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 7854080858953 102350028728456704 33 NB :=
  (chkN_sound [] sk_nil 2 7854080858953 102350028728456704 33 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 360922315327 4677965515233192 39 NB :=
  (chkN_sound [] sk_nil 2 360922315327 4677965515233192 39 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 10809214703 139640761648752 43 NB :=
  (chkN_sound [] sk_nil 2 10809214703 139640761648752 43 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 443177802823 5728596007638088 43 NB :=
  (chkN_sound [] sk_nil 2 443177802823 5728596007638088 43 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 11336493469 146290321727264 45 NB :=
  (chkN_sound [] sk_nil 2 11336493469 146290321727264 45 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 487469219167 6293808614311608 45 NB :=
  (chkN_sound [] sk_nil 2 487469219167 6293808614311608 45 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 20961176424181 270637095195438400 45 NB :=
  (chkN_sound [] sk_nil 2 20961176424181 270637095195438400 45 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 12391051001 159589441884288 49 NB :=
  (chkN_sound [] sk_nil 2 12391051001 159589441884288 49 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 582379397047 7504028548600792 49 NB :=
  (chkN_sound [] sk_nil 2 582379397047 7504028548600792 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near109 : Good 3 263639383 3324780039256 21 NB :=
  (good_split (chkN_sound [(2, 8172820873, 106392961256192, 33), (2, 253357447063, 3301506578981208, 33), (2, 7854080858953, 102350028728456704, 33), (2, 360922315327, 4677965515233192, 39), (2, 10809214703, 139640761648752, 43), (2, 443177802823, 5728596007638088, 43), (2, 11336493469, 146290321727264, 45), (2, 487469219167, 6293808614311608, 45), (2, 20961176424181, 270637095195438400, 45), (2, 12391051001, 159589441884288, 49), (2, 582379397047, 7504028548600792, 49)] (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 sk_nil))))))))))) 3 263639383 3324780039256 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 263639383 3324780039256 49 NB (by decide +kernel) rfl (by decide)))

private theorem near110 : Good 3 5009148277 63170844915360 21 NB :=
  (chkN_sound [] sk_nil 3 5009148277 63170844915360 21 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 3 95173817263 1200246077561336 21 NB :=
  (chkN_sound [] sk_nil 3 95173817263 1200246077561336 21 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 1442399 18562172928 33 NB :=
  (chkN_sound [] sk_nil 2 1442399 18562172928 33 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 1386145439 17856810356736 33 NB :=
  (chkN_sound [] sk_nil 2 1386145439 17856810356736 33 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 42970508609 553561701126720 33 NB :=
  (chkN_sound [] sk_nil 2 42970508609 553561701126720 33 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 41294658773249 531972813344950848 33 NB :=
  (chkN_sound [] sk_nil 2 41294658773249 531972813344950848 33 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 1721573 22042580352 39 NB :=
  (chkN_sound [] sk_nil 2 1721573 22042580352 39 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 2356833437 30198335082240 39 NB :=
  (chkN_sound [] sk_nil 2 2356833437 30198335082240 39 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 87202837169 1117338978110784 39 NB :=
  (chkN_sound [] sk_nil 2 87202837169 1117338978110784 39 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 78215249 999456998592 43 NB :=
  (chkN_sound [] sk_nil 2 78215249 999456998592 43 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 131479833569 1680111577485120 43 NB :=
  (chkN_sound [] sk_nil 2 131479833569 1680111577485120 43 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 2000747 25522987776 45 NB :=
  (chkN_sound [] sk_nil 2 2000747 25522987776 45 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 86032121 1098068542272 45 NB :=
  (chkN_sound [] sk_nil 2 86032121 1098068542272 45 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 3699381203 47217527385600 45 NB :=
  (chkN_sound [] sk_nil 2 3699381203 47217527385600 45 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 159073391729 2030354257648704 45 NB :=
  (chkN_sound [] sk_nil 2 159073391729 2030354257648704 45 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 6840155844347 87305233658962176 45 NB :=
  (chkN_sound [] sk_nil 2 6840155844347 87305233658962176 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near126 : Good 3 46529 580067904 25 NB :=
  (good_split (chkN_sound [(2, 1442399, 18562172928, 33), (2, 1386145439, 17856810356736, 33), (2, 42970508609, 553561701126720, 33), (2, 41294658773249, 531972813344950848, 33), (2, 1721573, 22042580352, 39), (2, 2356833437, 30198335082240, 39), (2, 87202837169, 1117338978110784, 39), (2, 78215249, 999456998592, 43), (2, 131479833569, 1680111577485120, 43), (2, 2000747, 25522987776, 45), (2, 86032121, 1098068542272, 45), (2, 3699381203, 47217527385600, 45), (2, 159073391729, 2030354257648704, 45), (2, 6840155844347, 87305233658962176, 45)] (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 sk_nil)))))))))))))) 3 46529 580067904 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 46529 580067904 45 NB (by decide +kernel) rfl (by decide)))

private theorem near127 : Good 2 33175177 427703401216 33 NB :=
  (chkN_sound [] sk_nil 2 33175177 427703401216 33 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 31881345097 411450671969792 33 NB :=
  (chkN_sound [] sk_nil 2 31881345097 411450671969792 33 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 30637972638217 395404523466371328 33 NB :=
  (chkN_sound [] sk_nil 2 30637972638217 395404523466371328 33 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 46017181 588092176672 45 NB :=
  (chkN_sound [] sk_nil 2 46017181 588092176672 45 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 85085767669 1087970526843200 45 NB :=
  (chkN_sound [] sk_nil 2 85085767669 1087970526843200 45 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 50297849 641555101824 49 NB :=
  (chkN_sound [] sk_nil 2 50297849 641555101824 49 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 2363998903 30166455517016 49 NB :=
  (chkN_sound [] sk_nil 2 2363998903 30166455517016 49 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 3006099103 38266088677544 55 NB :=
  (chkN_sound [] sk_nil 2 3006099103 38266088677544 55 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 8444132380327 107490164844710648 55 NB :=
  (chkN_sound [] sk_nil 2 8444132380327 107490164844710648 55 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 63139853 801943877280 61 NB :=
  (chkN_sound [] sk_nil 2 63139853 801943877280 61 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 3725251327 47328054490808 61 NB :=
  (chkN_sound [] sk_nil 2 3725251327 47328054490808 61 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 219789828293 2792368580688960 61 NB :=
  (chkN_sound [] sk_nil 2 219789828293 2792368580688960 61 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 12967599869287 164749759626379928 61 NB :=
  (chkN_sound [] sk_nil 2 12967599869287 164749759626379928 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near140 : Good 3 1070167 13365731288 25 NB :=
  (good_split (chkN_sound [(2, 33175177, 427703401216, 33), (2, 31881345097, 411450671969792, 33), (2, 30637972638217, 395404523466371328, 33)] (sk_cons near127 (sk_cons near128 (sk_cons near129 sk_nil))) 3 1070167 13365731288 25 35 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 46017181, 588092176672, 45), (2, 85085767669, 1087970526843200, 45), (2, 50297849, 641555101824, 49), (2, 2363998903, 30166455517016, 49), (2, 3006099103, 38266088677544, 55), (2, 8444132380327, 107490164844710648, 55), (2, 63139853, 801943877280, 61), (2, 3725251327, 47328054490808, 61), (2, 219789828293, 2792368580688960, 61), (2, 12967599869287, 164749759626379928, 61)] (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 sk_nil)))))))))) 3 1070167 13365731288 35 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1070167 13365731288 61 NB (by decide +kernel) rfl (by decide))))

private theorem near141 : Good 2 22731399054161 293387701597161600 33 NB :=
  (chkN_sound [] sk_nil 2 22731399054161 293387701597161600 33 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 910712117 11682567586560 39 NB :=
  (chkN_sound [] sk_nil 2 910712117 11682567586560 39 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 1246764888173 16005117593587200 39 NB :=
  (chkN_sound [] sk_nil 2 1246764888173 16005117593587200 39 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 41375866721 529712209253760 43 NB :=
  (chkN_sound [] sk_nil 2 41375866721 529712209253760 43 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 1058395163 13527183521280 45 NB :=
  (chkN_sound [] sk_nil 2 1058395163 13527183521280 45 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 45510992009 581976327404160 45 NB :=
  (chkN_sound [] sk_nil 2 45510992009 581976327404160 45 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 1956972656387 25025289514368000 45 NB :=
  (chkN_sound [] sk_nil 2 1956972656387 25025289514368000 45 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 1156850527 14756927477760 49 NB :=
  (chkN_sound [] sk_nil 2 1156850527 14756927477760 49 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 54371974769 693883027443840 49 NB :=
  (chkN_sound [] sk_nil 2 54371974769 693883027443840 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near150 : Good 3 24613841 307435989120 25 NB :=
  (good_split (chkN_sound [(2, 22731399054161, 293387701597161600, 33), (2, 910712117, 11682567586560, 39), (2, 1246764888173, 16005117593587200, 39), (2, 41375866721, 529712209253760, 43), (2, 1058395163, 13527183521280, 45), (2, 45510992009, 581976327404160, 45), (2, 1956972656387, 25025289514368000, 45), (2, 1156850527, 14756927477760, 49), (2, 54371974769, 693883027443840, 49)] (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 sk_nil))))))))) 3 24613841 307435989120 25 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24613841 307435989120 55 NB (by decide +kernel) rfl (by decide)))

private theorem near151 : Good 2 28675592427979 368118962916467360 39 NB :=
  (chkN_sound [] sk_nil 2 28675592427979 368118962916467360 39 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 23210852063 296984180608752 43 NB :=
  (chkN_sound [] sk_nil 2 23210852063 296984180608752 43 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 951644934583 12183422456878088 43 NB :=
  (chkN_sound [] sk_nil 2 951644934583 12183422456878088 43 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 24343088749 311126284447264 45 NB :=
  (chkN_sound [] sk_nil 2 24343088749 311126284447264 45 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 1046752816207 13385501283151608 45 NB :=
  (chkN_sound [] sk_nil 2 1046752816207 13385501283151608 45 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 45010371096901 575583626227438400 45 NB :=
  (chkN_sound [] sk_nil 2 45010371096901 575583626227438400 45 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 26607562121 339410492124288 49 NB :=
  (chkN_sound [] sk_nil 2 26607562121 339410492124288 49 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 1250555419687 15959364181760792 49 NB :=
  (chkN_sound [] sk_nil 2 1250555419687 15959364181760792 49 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 1590226425487 20244421644829928 55 NB :=
  (chkN_sound [] sk_nil 2 1590226425487 20244421644829928 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near160 : Good 3 566118343 7071051919256 25 NB :=
  (good_split (chkN_sound [(2, 28675592427979, 368118962916467360, 39), (2, 23210852063, 296984180608752, 43), (2, 951644934583, 12183422456878088, 43), (2, 24343088749, 311126284447264, 45), (2, 1046752816207, 13385501283151608, 45), (2, 45010371096901, 575583626227438400, 45), (2, 26607562121, 339410492124288, 49), (2, 1250555419687, 15959364181760792, 49), (2, 1590226425487, 20244421644829928, 55)] (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 sk_nil))))))))) 3 566118343 7071051919256 25 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 566118343 7071051919256 55 NB (by decide +kernel) rfl (by decide)))

private theorem near161 : Good 2 2522681 31903734720 45 NB :=
  (chkN_sound [] sk_nil 2 2522681 31903734720 45 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 108475283 1372585677840 45 NB :=
  (chkN_sound [] sk_nil 2 108475283 1372585677840 45 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 4664437169 59021909232000 45 NB :=
  (chkN_sound [] sk_nil 2 4664437169 59021909232000 45 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 200570798267 2537942822060880 45 NB :=
  (chkN_sound [] sk_nil 2 200570798267 2537942822060880 45 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 8624544325481 109131542073702720 45 NB :=
  (chkN_sound [] sk_nil 2 8624544325481 109131542073702720 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near166 : Good 3 58667 725084880 31 NB :=
  (good_split (chkN_sound [(2, 2522681, 31903734720, 45), (2, 108475283, 1372585677840, 45), (2, 4664437169, 59021909232000, 45), (2, 200570798267, 2537942822060880, 45), (2, 8624544325481, 109131542073702720, 45)] (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 sk_nil))))) 3 58667 725084880 31 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 58667 725084880 45 NB (by decide +kernel) rfl (by decide)))

private theorem near167 : Good 2 2859957583 36271960240568 43 NB :=
  (chkN_sound [] sk_nil 2 2859957583 36271960240568 43 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 73157749 926271764704 45 NB :=
  (chkN_sound [] sk_nil 2 73157749 926271764704 45 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 3145783207 39850737513288 45 NB :=
  (chkN_sound [] sk_nil 2 3145783207 39850737513288 45 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 135268677901 1713602764702400 45 NB :=
  (chkN_sound [] sk_nil 2 135268677901 1713602764702400 45 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 5816553149743 73684939933834216 45 NB :=
  (chkN_sound [] sk_nil 2 5816553149743 73684939933834216 45 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 79963121 1010478288768 49 NB :=
  (chkN_sound [] sk_nil 2 79963121 1010478288768 49 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 8302011111583 104958400905963176 49 NB :=
  (chkN_sound [] sk_nil 2 8302011111583 104958400905963176 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near174 : Good 3 1701343 21051631016 31 NB :=
  (good_split (chkN_sound [(2, 2859957583, 36271960240568, 43), (2, 73157749, 926271764704, 45), (2, 3145783207, 39850737513288, 45), (2, 135268677901, 1713602764702400, 45), (2, 5816553149743, 73684939933834216, 45), (2, 79963121, 1010478288768, 49), (2, 8302011111583, 104958400905963176, 49)] (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 sk_nil))))))) 3 1701343 21051631016 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1701343 21051631016 49 NB (by decide +kernel) rfl (by decide)))

private theorem near175 : Good 3 49338947 610521468960 31 NB :=
  (chkN_sound [] sk_nil 3 49338947 610521468960 31 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 3 1430829463 17705146769336 31 NB :=
  (chkN_sound [] sk_nil 3 1430829463 17705146769336 31 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 3 62713 773423872 33 NB :=
  (chkN_sound [] sk_nil 3 62713 773423872 33 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 3 1795419946663 22165533889372952 33 NB :=
  (chkN_sound [] sk_nil 3 1795419946663 22165533889372952 33 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 3 74851 918440848 39 NB :=
  (chkN_sound [] sk_nil 3 74851 918440848 39 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 3 2769487 34006480872 39 NB :=
  (chkN_sound [] sk_nil 3 2769487 34006480872 39 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 3 102471019 1258263961760 39 NB :=
  (chkN_sound [] sk_nil 3 102471019 1258263961760 39 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 3 3791427703 46555790754616 39 NB :=
  (chkN_sound [] sk_nil 3 3791427703 46555790754616 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near183 : Good 4 2023 24169496 19 NB :=
  (good_split (chkN_sound [(3, 38437, 483389920, 21), (3, 730303, 9208577976, 21), (3, 13875757, 174987151040, 21), (3, 263639383, 3324780039256, 21), (3, 5009148277, 63170844915360, 21), (3, 95173817263, 1200246077561336, 21), (3, 46529, 580067904, 25), (3, 1070167, 13365731288, 25), (3, 24613841, 307435989120, 25), (3, 566118343, 7071051919256, 25)] (sk_cons near61 (sk_cons near75 (sk_cons near97 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near126 (sk_cons near140 (sk_cons near150 (sk_cons near160 sk_nil)))))))))) 4 2023 24169496 19 25 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 58667, 725084880, 31), (3, 1701343, 21051631016, 31), (3, 49338947, 610521468960, 31), (3, 1430829463, 17705146769336, 31), (3, 62713, 773423872, 33), (3, 1795419946663, 22165533889372952, 33), (3, 74851, 918440848, 39), (3, 2769487, 34006480872, 39), (3, 102471019, 1258263961760, 39), (3, 3791427703, 46555790754616, 39)] (sk_cons near166 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 sk_nil)))))))))) 4 2023 24169496 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2023 24169496 39 NB (by decide +kernel) rfl (by decide))))

private theorem near184 : Good 2 51952179503 669043140480000 45 NB :=
  (chkN_sound [] sk_nil 2 51952179503 669043140480000 45 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 2233943718629 28768863259843200 45 NB :=
  (chkN_sound [] sk_nil 2 2233943718629 28768863259843200 45 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 1443424661 18550741622400 49 NB :=
  (chkN_sound [] sk_nil 2 1443424661 18550741622400 49 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 3188525076149 40978982765635200 49 NB :=
  (chkN_sound [] sk_nil 2 3188525076149 40978982765635200 49 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 5155869109349 66100648578307200 55 NB :=
  (chkN_sound [] sk_nil 2 5155869109349 66100648578307200 55 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 2274586349 29104198531200 61 NB :=
  (chkN_sound [] sk_nil 2 2274586349 29104198531200 61 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 7917835080869 101312208239299200 61 NB :=
  (chkN_sound [] sk_nil 2 7917835080869 101312208239299200 61 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 39859169 509590598400 63 NB :=
  (chkN_sound [] sk_nil 2 39859169 509590598400 63 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 148315967849 1896696207244800 63 NB :=
  (chkN_sound [] sk_nil 2 148315967849 1896696207244800 63 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 9047274038789 115698476861136000 63 NB :=
  (chkN_sound [] sk_nil 2 9047274038789 115698476861136000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near194 : Good 3 653429 8219203200 21 NB :=
  (good_split (chkN_sound [(2, 51952179503, 669043140480000, 45), (2, 2233943718629, 28768863259843200, 45), (2, 1443424661, 18550741622400, 49), (2, 3188525076149, 40978982765635200, 49), (2, 5155869109349, 66100648578307200, 55), (2, 2274586349, 29104198531200, 61), (2, 7917835080869, 101312208239299200, 61), (2, 39859169, 509590598400, 63), (2, 148315967849, 1896696207244800, 63), (2, 9047274038789, 115698476861136000, 63)] (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 sk_nil)))))))))) 3 653429 8219203200 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 653429 8219203200 63 NB (by decide +kernel) rfl (by decide)))

private theorem near195 : Good 3 235887869 2975351558400 21 NB :=
  (chkN_sound [] sk_nil 3 235887869 2975351558400 21 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 3 4481869511 56532090569760 21 NB :=
  (chkN_sound [] sk_nil 3 4481869511 56532090569760 21 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 4 34391 410960160 19 NB :=
  (chkN_sound [(3, 653429, 8219203200, 21), (3, 235887869, 2975351558400, 21), (3, 4481869511, 56532090569760, 21)] (sk_cons near194 (sk_cons near195 (sk_cons near196 sk_nil))) 4 34391 410960160 19 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 270920157977 3529530011529600 31 NB :=
  (chkN_sound [] sk_nil 2 270920157977 3529530011529600 31 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 344357083 4471296926720 33 NB :=
  (chkN_sound [] sk_nil 2 344357083 4471296926720 33 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 10675069573 138749932757280 33 NB :=
  (chkN_sound [] sk_nil 2 10675069573 138749932757280 33 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 330927156763 4301387643504640 33 NB :=
  (chkN_sound [] sk_nil 2 330927156763 4301387643504640 33 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 15207253117 196597336746720 39 NB :=
  (chkN_sound [] sk_nil 2 15207253117 196597336746720 39 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 455440013 5868577216320 43 NB :=
  (chkN_sound [] sk_nil 2 455440013 5868577216320 43 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 18673040533 240751393898080 43 NB :=
  (chkN_sound [] sk_nil 2 18673040533 240751393898080 43 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 765594661853 9870946877850240 43 NB :=
  (chkN_sound [] sk_nil 2 765594661853 9870946877850240 43 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 477656599 6148033274240 45 NB :=
  (chkN_sound [] sk_nil 2 477656599 6148033274240 45 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 20539233757 264505158821280 45 NB :=
  (chkN_sound [] sk_nil 2 20539233757 264505158821280 45 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 883187051551 11373861557344000 45 NB :=
  (chkN_sound [] sk_nil 2 883187051551 11373861557344000 45 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 37977043216693 489076186693820960 45 NB :=
  (chkN_sound [] sk_nil 2 37977043216693 489076186693820960 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near210 : Good 3 11108293 139728028960 21 NB :=
  (good_split (chkN_sound [(2, 270920157977, 3529530011529600, 31), (2, 344357083, 4471296926720, 33), (2, 10675069573, 138749932757280, 33), (2, 330927156763, 4301387643504640, 33), (2, 15207253117, 196597336746720, 39), (2, 455440013, 5868577216320, 43), (2, 18673040533, 240751393898080, 43), (2, 765594661853, 9870946877850240, 43), (2, 477656599, 6148033274240, 45), (2, 20539233757, 264505158821280, 45), (2, 883187051551, 11373861557344000, 45), (2, 37977043216693, 489076186693820960, 45)] (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 sk_nil)))))))))))) 3 11108293 139728028960 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11108293 139728028960 45 NB (by decide +kernel) rfl (by decide)))

private theorem near211 : Good 2 6542784577 85178206454016 33 NB :=
  (chkN_sound [] sk_nil 2 6542784577 85178206454016 33 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 202826321887 2643186219026184 33 NB :=
  (chkN_sound [] sk_nil 2 202826321887 2643186219026184 33 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 9075475381 117120033874272 45 NB :=
  (chkN_sound [] sk_nil 2 9075475381 117120033874272 45 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 390245441383 5038823275545384 45 NB :=
  (chkN_sound [] sk_nil 2 390245441383 5038823275545384 45 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 16780553979469 216672062667403200 45 NB :=
  (chkN_sound [] sk_nil 2 16780553979469 216672062667403200 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near216 : Good 3 211057567 2661818951688 21 NB :=
  (good_split (chkN_sound [(2, 6542784577, 85178206454016, 33), (2, 202826321887, 2643186219026184, 33), (2, 9075475381, 117120033874272, 45), (2, 390245441383, 5038823275545384, 45), (2, 16780553979469, 216672062667403200, 45)] (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 sk_nil))))) 3 211057567 2661818951688 21 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 211057567 2661818951688 47 NB (by decide +kernel) rfl (by decide)))

private theorem near217 : Good 2 164413844693 2124424952307840 43 NB :=
  (chkN_sound [] sk_nil 2 164413844693 2124424952307840 43 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 6740967632413 87152004591104960 43 NB :=
  (chkN_sound [] sk_nil 2 6740967632413 87152004591104960 43 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 172434032239 2225588045274880 45 NB :=
  (chkN_sound [] sk_nil 2 172434032239 2225588045274880 45 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 7414663386277 95750867493303360 45 NB :=
  (chkN_sound [] sk_nil 2 7414663386277 95750867493303360 45 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 188474407331 2427914231208960 49 NB :=
  (chkN_sound [] sk_nil 2 188474407331 2427914231208960 49 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 8858297144557 114162550413304640 49 NB :=
  (chkN_sound [] sk_nil 2 8858297144557 114162550413304640 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near223 : Good 3 4010093773 50581546483520 21 NB :=
  (good_split (chkN_sound [(2, 164413844693, 2124424952307840, 43), (2, 6740967632413, 87152004591104960, 43), (2, 172434032239, 2225588045274880, 45), (2, 7414663386277, 95750867493303360, 45), (2, 188474407331, 2427914231208960, 49), (2, 8858297144557, 114162550413304640, 49)] (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 sk_nil)))))) 3 4010093773 50581546483520 21 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4010093773 50581546483520 51 NB (by decide +kernel) rfl (by decide)))

private theorem near224 : Good 3 76191781687 961056369588328 21 NB :=
  (chkN_sound [] sk_nil 3 76191781687 961056369588328 21 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 12418476988001 160011788012007360 33 NB :=
  (chkN_sound [] sk_nil 2 12418476988001 160011788012007360 33 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 497534597 6371598120576 39 NB :=
  (chkN_sound [] sk_nil 2 497534597 6371598120576 39 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 681124863293 8729089425189120 39 NB :=
  (chkN_sound [] sk_nil 2 681124863293 8729089425189120 39 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 22604206961 288901672677696 43 NB :=
  (chkN_sound [] sk_nil 2 22604206961 288901672677696 43 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 37997671901441 485650754063866560 43 NB :=
  (chkN_sound [] sk_nil 2 37997671901441 485650754063866560 43 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 578215883 7377639929088 45 NB :=
  (chkN_sound [] sk_nil 2 578215883 7377639929088 45 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 24863282969 317406190585536 45 NB :=
  (chkN_sound [] sk_nil 2 24863282969 317406190585536 45 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 1069121167667 13648633868812800 45 NB :=
  (chkN_sound [] sk_nil 2 1069121167667 13648633868812800 45 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 632003407 8048334468096 49 NB :=
  (chkN_sound [] sk_nil 2 632003407 8048334468096 49 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 29704160129 378439393635264 49 NB :=
  (chkN_sound [] sk_nil 2 29704160129 378439393635264 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near235 : Good 3 13446881 167673634752 25 NB :=
  (good_split (chkN_sound [(2, 12418476988001, 160011788012007360, 33), (2, 497534597, 6371598120576, 39), (2, 681124863293, 8729089425189120, 39), (2, 22604206961, 288901672677696, 43), (2, 37997671901441, 485650754063866560, 43), (2, 578215883, 7377639929088, 45), (2, 24863282969, 317406190585536, 45), (2, 1069121167667, 13648633868812800, 45), (2, 632003407, 8048334468096, 49), (2, 29704160129, 378439393635264, 49)] (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 sk_nil)))))))))) 3 13446881 167673634752 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13446881 167673634752 49 NB (by decide +kernel) rfl (by decide)))

private theorem near236 : Good 2 15665871855739 201132768838732640 39 NB :=
  (chkN_sound [] sk_nil 2 15665871855739 201132768838732640 39 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 12680408783 162266160031248 43 NB :=
  (chkN_sound [] sk_nil 2 12680408783 162266160031248 43 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 519896760103 6656776041281912 43 NB :=
  (chkN_sound [] sk_nil 2 519896760103 6656776041281912 43 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 13298965309 169993120032736 45 NB :=
  (chkN_sound [] sk_nil 2 13298965309 169993120032736 45 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 571855508287 7313567641408392 45 NB :=
  (chkN_sound [] sk_nil 2 571855508287 7313567641408392 45 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 24589786856341 314487272060561600 45 NB :=
  (chkN_sound [] sk_nil 2 24589786856341 314487272060561600 45 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 14536078361 185447040035712 49 NB :=
  (chkN_sound [] sk_nil 2 14536078361 185447040035712 49 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 683195682967 8719874361679208 49 NB :=
  (chkN_sound [] sk_nil 2 683195682967 8719874361679208 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near244 : Good 3 309278263 3863480000744 25 NB :=
  (good_split (chkN_sound [(2, 15665871855739, 201132768838732640, 39), (2, 12680408783, 162266160031248, 43), (2, 519896760103, 6656776041281912, 43), (2, 13298965309, 169993120032736, 45), (2, 571855508287, 7313567641408392, 45), (2, 24589786856341, 314487272060561600, 45), (2, 14536078361, 185447040035712, 49), (2, 683195682967, 8719874361679208, 49)] (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 sk_nil)))))))) 3 309278263 3863480000744 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 309278263 3863480000744 49 NB (by decide +kernel) rfl (by decide)))

private theorem near245 : Good 3 7113400049 88867026418560 25 NB :=
  (chkN_sound [] sk_nil 3 7113400049 88867026418560 25 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 3 16954763 209592043440 31 NB :=
  (chkN_sound [] sk_nil 3 16954763 209592043440 31 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 3 491688127 6085155661208 31 NB :=
  (chkN_sound [] sk_nil 3 491688127 6085155661208 31 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 3 18124057 223564846336 33 NB :=
  (chkN_sound [] sk_nil 3 18124057 223564846336 33 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 3 561845767 6937496637864 33 NB :=
  (chkN_sound [] sk_nil 3 561845767 6937496637864 33 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 3 17417218777 215069382175232 33 NB :=
  (chkN_sound [] sk_nil 3 17417218777 215069382175232 33 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 3 539933782087 6667157833833640 33 NB :=
  (chkN_sound [] sk_nil 3 539933782087 6667157833833640 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near252 : Good 4 584647 6986401448 19 NB :=
  (good_split (chkN_sound [(3, 11108293, 139728028960, 21), (3, 211057567, 2661818951688, 21), (3, 4010093773, 50581546483520, 21), (3, 76191781687, 961056369588328, 21), (3, 13446881, 167673634752, 25), (3, 309278263, 3863480000744, 25), (3, 7113400049, 88867026418560, 25), (3, 16954763, 209592043440, 31), (3, 491688127, 6085155661208, 31), (3, 18124057, 223564846336, 33), (3, 561845767, 6937496637864, 33), (3, 17417218777, 215069382175232, 33), (3, 539933782087, 6667157833833640, 33)] (sk_cons near210 (sk_cons near216 (sk_cons near223 (sk_cons near224 (sk_cons near235 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 sk_nil))))))))))))) 4 584647 6986401448 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 584647 6986401448 33 NB (by decide +kernel) rfl (by decide)))

private theorem near253 : Good 2 131622163757 1696020005883840 43 NB :=
  (chkN_sound [] sk_nil 2 131622163757 1696020005883840 43 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 5396508714037 69577201669948960 43 NB :=
  (chkN_sound [] sk_nil 2 5396508714037 69577201669948960 43 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 138042757111 1776782863306880 45 NB :=
  (chkN_sound [] sk_nil 2 138042757111 1776782863306880 45 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 5935838555773 76442044550907360 45 NB :=
  (chkN_sound [] sk_nil 2 5935838555773 76442044550907360 45 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 150883943819 1938308578152960 49 NB :=
  (chkN_sound [] sk_nil 2 150883943819 1938308578152960 49 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 7091545359493 91140884601900640 49 NB :=
  (chkN_sound [] sk_nil 2 7091545359493 91140884601900640 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near259 : Good 3 3210296677 40381428711520 21 NB :=
  (good_split (chkN_sound [(2, 131622163757, 1696020005883840, 43), (2, 5396508714037, 69577201669948960, 43), (2, 138042757111, 1776782863306880, 45), (2, 5935838555773, 76442044550907360, 45), (2, 150883943819, 1938308578152960, 49), (2, 7091545359493, 91140884601900640, 49)] (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 sk_nil)))))) 3 3210296677 40381428711520 21 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3210296677 40381428711520 53 NB (by decide +kernel) rfl (by decide)))

private theorem near260 : Good 3 60995636863 769266216954456 21 NB :=
  (chkN_sound [] sk_nil 3 60995636863 769266216954456 21 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 3 3886148609 48457714453824 25 NB :=
  (chkN_sound [] sk_nil 3 3886148609 48457714453824 25 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 3 5237852473 64610285938432 33 NB :=
  (chkN_sound [] sk_nil 3 5237852473 64610285938432 33 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 3 162373426663 2004937935526968 33 NB :=
  (chkN_sound [] sk_nil 3 162373426663 2004937935526968 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near264 : Good 4 168962983 2019071435576 19 NB :=
  (good_split (chkN_sound [(3, 3210296677, 40381428711520, 21), (3, 60995636863, 769266216954456, 21), (3, 3886148609, 48457714453824, 25), (3, 5237852473, 64610285938432, 33), (3, 162373426663, 2004937935526968, 33)] (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 sk_nil))))) 4 168962983 2019071435576 19 37 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 168962983 2019071435576 37 NB (by decide +kernel) rfl (by decide)))

private theorem near265 : Good 4 2872370711 34324214483520 19 NB :=
  (chkN_sound [] sk_nil 4 2872370711 34324214483520 19 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 4 48830302087 583511646298568 19 NB :=
  (chkN_sound [] sk_nil 4 48830302087 583511646298568 19 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 4 830115135479 9919697987154384 19 NB :=
  (chkN_sound [] sk_nil 4 830115135479 9919697987154384 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near268 : Good 2 10096793 132255482112 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 10096793 132255482112 33 1045 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10096793 132255482112 1045 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near269 : Good 2 9703018073 127229773791744 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 9703018073 127229773791744 33 1597 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9703018073 127229773791744 1597 2561 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9703018073 127229773791744 2561 NB (by decide +kernel) rfl (by decide))))

private theorem near270 : Good 2 610419860183 7961040219039336 39 NB :=
  (chkN_sound [] sk_nil 2 610419860183 7961040219039336 39 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 547506743 7121131114968 43 NB :=
  (chkN_sound [] sk_nil 2 547506743 7121131114968 43 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 920358834983 11970794989581480 43 NB :=
  (chkN_sound [] sk_nil 2 920358834983 11970794989581480 43 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 14005229 181851287904 45 NB :=
  (chkN_sound [] sk_nil 2 14005229 181851287904 45 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 25895668421 336424882622400 45 NB :=
  (chkN_sound [] sk_nil 2 25895668421 336424882622400 45 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 1113513742103 14466274085747016 45 NB :=
  (chkN_sound [] sk_nil 2 1113513742103 14466274085747016 45 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 719477927 9328144472712 49 NB :=
  (chkN_sound [] sk_nil 2 719477927 9328144472712 49 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 1589326740743 20606069523443976 49 NB :=
  (chkN_sound [] sk_nil 2 1589326740743 20606069523443976 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near278 : Good 3 325703 4132983816 25 NB :=
  (good_split (chkN_sound [(2, 10096793, 132255482112, 33), (2, 9703018073, 127229773791744, 33), (2, 610419860183, 7961040219039336, 39), (2, 547506743, 7121131114968, 43), (2, 920358834983, 11970794989581480, 43), (2, 14005229, 181851287904, 45), (2, 25895668421, 336424882622400, 45), (2, 1113513742103, 14466274085747016, 45), (2, 719477927, 9328144472712, 49), (2, 1589326740743, 20606069523443976, 49)] (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 sk_nil)))))))))) 3 325703 4132983816 25 49 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 325703 4132983816 49 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 325703 4132983816 85 NB (by decide +kernel) rfl (by decide))))

private theorem near279 : Good 2 322120267 4190156758788 45 NB :=
  (chkN_sound [] sk_nil 2 322120267 4190156758788 45 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 595600373683 7751790003757800 45 NB :=
  (chkN_sound [] sk_nil 2 595600373683 7751790003757800 45 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 25610816068369 333327065392420827 45 NB :=
  (chkN_sound [] sk_nil 2 25610816068369 333327065392420827 45 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 16547992321 214935995558739 49 NB :=
  (chkN_sound [] sk_nil 2 16547992321 214935995558739 49 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 36554515037089 474798185269354947 49 NB :=
  (chkN_sound [] sk_nil 2 36554515037089 474798185269354947 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near284 : Good 3 7491169 95230835427 25 NB :=
  (good_split (chkN_sound [(2, 322120267, 4190156758788, 45), (2, 595600373683, 7751790003757800, 45), (2, 25610816068369, 333327065392420827, 45), (2, 16547992321, 214935995558739, 49), (2, 36554515037089, 474798185269354947, 49)] (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 sk_nil))))) 3 7491169 95230835427 25 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7491169 95230835427 57 NB (by decide +kernel) rfl (by decide)))

private theorem near285 : Good 2 599765463647 7756494717001680 61 NB :=
  (chkN_sound [] sk_nil 2 599765463647 7756494717001680 61 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 10510110107 135809848193760 63 NB :=
  (chkN_sound [] sk_nil 2 10510110107 135809848193760 63 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 868548607367 11199931513140240 73 NB :=
  (chkN_sound [] sk_nil 2 868548607367 11199931513140240 73 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 12577672751 162095625263520 75 NB :=
  (chkN_sound [] sk_nil 2 12577672751 162095625263520 75 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 13611454073 175238513798400 81 NB :=
  (chkN_sound [] sk_nil 2 13611454073 175238513798400 81 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 3 172296887 2190481422480 25 NB :=
  (chkN_sound [(2, 599765463647, 7756494717001680, 61), (2, 10510110107, 135809848193760, 63), (2, 868548607367, 11199931513140240, 73), (2, 12577672751, 162095625263520, 75), (2, 13611454073, 175238513798400, 81)] (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 sk_nil))))) 3 172296887 2190481422480 25 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 11131584978409 144241504219413237 55 NB :=
  (chkN_sound [] sk_nil 2 11131584978409 144241504219413237 55 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 233806875659 3022874695481940 61 NB :=
  (chkN_sound [] sk_nil 2 233806875659 3022874695481940 61 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 13794605663881 178399988278359159 61 NB :=
  (chkN_sound [] sk_nil 2 13794605663881 178399988278359159 61 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 241732532461 3123637185331338 63 NB :=
  (chkN_sound [] sk_nil 2 241732532461 3123637185331338 63 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 14745684480121 190592249550136317 63 NB :=
  (chkN_sound [] sk_nil 2 14745684480121 190592249550136317 63 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 289286473273 3728212124427726 75 NB :=
  (chkN_sound [] sk_nil 2 289286473273 3728212124427726 75 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 21117912548929 272209866328148697 75 NB :=
  (chkN_sound [] sk_nil 2 21117912548929 272209866328148697 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near298 : Good 3 3962828401 50381244924699 25 NB :=
  (good_split (chkN_sound [(2, 11131584978409, 144241504219413237, 55), (2, 233806875659, 3022874695481940, 61), (2, 13794605663881, 178399988278359159, 61), (2, 241732532461, 3123637185331338, 63), (2, 14745684480121, 190592249550136317, 63), (2, 289286473273, 3728212124427726, 75), (2, 21117912548929, 272209866328148697, 75)] (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 sk_nil))))))) 3 3962828401 50381244924699 25 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3962828401 50381244924699 79 NB (by decide +kernel) rfl (by decide)))

private theorem near299 : Good 2 690334589 8901413893710 43 NB :=
  (chkN_sound [] sk_nil 2 690334589 8901413893710 43 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 1160452444109 14963493736976850 43 NB :=
  (chkN_sound [] sk_nil 2 1160452444109 14963493736976850 43 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 17658767 227314109880 45 NB :=
  (chkN_sound [] sk_nil 2 17658767 227314109880 45 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 32651060183 420531103278000 45 NB :=
  (chkN_sound [] sk_nil 2 32651060183 420531103278000 45 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 1403995587869 18082842607183770 45 NB :=
  (chkN_sound [] sk_nil 2 1403995587869 18082842607183770 45 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 907167821 11660180590890 49 NB :=
  (chkN_sound [] sk_nil 2 907167821 11660180590890 49 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 2003933716589 25757586904304970 49 NB :=
  (chkN_sound [] sk_nil 2 2003933716589 25757586904304970 49 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 3240375941789 41547961547119170 55 NB :=
  (chkN_sound [] sk_nil 2 3240375941789 41547961547119170 55 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 1429538789 18293619615570 61 NB :=
  (chkN_sound [] sk_nil 2 1429538789 18293619615570 61 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 4976224524509 63680399855585370 61 NB :=
  (chkN_sound [] sk_nil 2 4976224524509 63680399855585370 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near309 : Good 3 410669 5166229770 31 NB :=
  (good_split (chkN_sound [(2, 690334589, 8901413893710, 43), (2, 1160452444109, 14963493736976850, 43), (2, 17658767, 227314109880, 45), (2, 32651060183, 420531103278000, 45), (2, 1403995587869, 18082842607183770, 45), (2, 907167821, 11660180590890, 49), (2, 2003933716589, 25757586904304970, 49), (2, 3240375941789, 41547961547119170, 55), (2, 1429538789, 18293619615570, 61), (2, 4976224524509, 63680399855585370, 61)] (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 sk_nil)))))))))) 3 410669 5166229770 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 410669 5166229770 61 NB (by decide +kernel) rfl (by decide)))

private theorem near310 : Good 2 440647837 5699729097582 39 NB :=
  (chkN_sound [] sk_nil 2 440647837 5699729097582 39 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 22320134887561 288919417949302569 39 NB :=
  (chkN_sound [] sk_nil 2 22320134887561 288919417949302569 39 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 20019703081 258437716714047 43 NB :=
  (chkN_sound [] sk_nil 2 20019703081 258437716714047 43 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 512104243 6599686323516 45 NB :=
  (chkN_sound [] sk_nil 2 512104243 6599686323516 45 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 22020482449 283936504782177 45 NB :=
  (chkN_sound [] sk_nil 2 22020482449 283936504782177 45 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 946880745307 12209419698504600 45 NB :=
  (chkN_sound [] sk_nil 2 946880745307 12209419698504600 45 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 40715872048201 525005197028568789 45 NB :=
  (chkN_sound [] sk_nil 2 40715872048201 525005197028568789 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near317 : Good 3 11909401 149992870989 31 NB :=
  (good_split (chkN_sound [(2, 440647837, 5699729097582, 39), (2, 22320134887561, 288919417949302569, 39), (2, 20019703081, 258437716714047, 43), (2, 512104243, 6599686323516, 45), (2, 22020482449, 283936504782177, 45), (2, 946880745307, 12209419698504600, 45), (2, 40715872048201, 525005197028568789, 45)] (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 sk_nil))))))) 3 11909401 149992870989 31 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11909401 149992870989 47 NB (by decide +kernel) rfl (by decide)))

private theorem near318 : Good 3 345372629 4349965466340 31 NB :=
  (chkN_sound [] sk_nil 3 345372629 4349965466340 31 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 3 10015806241 126149170731519 31 NB :=
  (chkN_sound [] sk_nil 3 10015806241 126149170731519 31 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 34902857437 448566510163200 45 NB :=
  (chkN_sound [] sk_nil 2 34902857437 448566510163200 45 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 1500822869791 19288365447662688 45 NB :=
  (chkN_sound [] sk_nil 2 1500822869791 19288365447662688 45 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 20632577 264510964224 49 NB :=
  (chkN_sound [] sk_nil 2 20632577 264510964224 49 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 969731119 12437525963616 49 NB :=
  (chkN_sound [] sk_nil 2 969731119 12437525963616 49 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 1233125719 15776976886944 55 NB :=
  (chkN_sound [] sk_nil 2 1233125719 15776976886944 55 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 25900469 330638705280 61 NB :=
  (chkN_sound [] sk_nil 2 25900469 330638705280 61 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 1528127671 19513194256608 61 NB :=
  (chkN_sound [] sk_nil 2 1528127671 19513194256608 61 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 90159532589 1151283971784960 61 NB :=
  (chkN_sound [] sk_nil 2 90159532589 1151283971784960 61 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 5319412422751 67925759845957728 61 NB :=
  (chkN_sound [] sk_nil 2 5319412422751 67925759845957728 61 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 1633485511 20846770367904 63 NB :=
  (chkN_sound [] sk_nil 2 1633485511 20846770367904 63 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 6078199586431 77571174198966240 63 NB :=
  (chkN_sound [] sk_nil 2 6078199586431 77571174198966240 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near331 : Good 3 438991 5510645088 33 NB :=
  (good_split (chkN_sound [(2, 34902857437, 448566510163200, 45), (2, 1500822869791, 19288365447662688, 45), (2, 20632577, 264510964224, 49), (2, 969731119, 12437525963616, 49), (2, 1233125719, 15776976886944, 55), (2, 25900469, 330638705280, 61), (2, 1528127671, 19513194256608, 61), (2, 90159532589, 1151283971784960, 61), (2, 5319412422751, 67925759845957728, 61), (2, 1633485511, 20846770367904, 63), (2, 6078199586431, 77571174198966240, 63)] (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 sk_nil))))))))))) 3 438991 5510645088 33 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 438991 5510645088 63 NB (by decide +kernel) rfl (by decide)))

private theorem near332 : Good 3 13608721 171002205387 33 NB :=
  (chkN_sound [] sk_nil 3 13608721 171002205387 33 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 3 523957 6543891042 39 NB :=
  (chkN_sound [] sk_nil 3 523957 6543891042 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near334 : Good 4 14161 172207659 19 NB :=
  (good_split (chkN_sound [(3, 325703, 4132983816, 25), (3, 7491169, 95230835427, 25), (3, 172296887, 2190481422480, 25), (3, 3962828401, 50381244924699, 25), (3, 410669, 5166229770, 31), (3, 11909401, 149992870989, 31), (3, 345372629, 4349965466340, 31), (3, 10015806241, 126149170731519, 31), (3, 438991, 5510645088, 33), (3, 13608721, 171002205387, 33)] (sk_cons near278 (sk_cons near284 (sk_cons near290 (sk_cons near298 (sk_cons near309 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near331 (sk_cons near332 sk_nil)))))))))) 4 14161 172207659 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 523957, 6543891042, 39)] (sk_cons near333 sk_nil) 4 14161 172207659 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near335 : Good 2 2917973177 38229588723456 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 2917973177 38229588723456 33 1261 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2917973177 38229588723456 1261 NB (by decide +kernel) rfl (by decide)))

private theorem near336 : Good 2 207929120903 2696380679651256 49 NB :=
  (chkN_sound [] sk_nil 2 207929120903 2696380679651256 49 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 5741818187 74069828151696 63 NB :=
  (chkN_sound [] sk_nil 2 5741818187 74069828151696 63 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 21365305473827 275687900380612512 63 NB :=
  (chkN_sound [] sk_nil 2 21365305473827 275687900380612512 63 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 474500089847 6108371473219704 73 NB :=
  (chkN_sound [] sk_nil 2 474500089847 6108371473219704 73 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 6871356191 88405923922992 75 NB :=
  (chkN_sound [] sk_nil 2 6871356191 88405923922992 75 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 7436125193 95573971808640 81 NB :=
  (chkN_sound [] sk_nil 2 7436125193 95573971808640 81 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 648448942463 8330466317770584 85 NB :=
  (chkN_sound [] sk_nil 2 648448942463 8330466317770584 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near343 : Good 3 94128167 1194674647608 25 NB :=
  (good_split (chkN_sound [(2, 2917973177, 38229588723456, 33), (2, 207929120903, 2696380679651256, 49), (2, 5741818187, 74069828151696, 63), (2, 21365305473827, 275687900380612512, 63), (2, 474500089847, 6108371473219704, 73), (2, 6871356191, 88405923922992, 75), (2, 7436125193, 95573971808640, 81), (2, 648448942463, 8330466317770584, 85)] (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 sk_nil)))))))) 3 94128167 1194674647608 25 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 94128167 1194674647608 87 NB (by decide +kernel) rfl (by decide)))

private theorem near344 : Good 2 14914325676649 191947828071963873 85 NB :=
  (chkN_sound [] sk_nil 2 14914325676649 191947828071963873 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near345 : Good 3 2164947841 27527295005301 25 NB :=
  (good_split (chkN_sound [(2, 14914325676649, 191947828071963873, 85)] (sk_cons near344 sk_nil) 3 2164947841 27527295005301 25 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2164947841 27527295005301 89 NB (by decide +kernel) rfl (by decide)))

private theorem near346 : Good 3 49793800343 633177563232240 25 NB :=
  (chkN_sound [] sk_nil 3 49793800343 633177563232240 25 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 3 118683341 1493343309510 31 NB :=
  (chkN_sound [] sk_nil 3 118683341 1493343309510 31 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 9668063641201 124130329688524341 55 NB :=
  (chkN_sound [] sk_nil 2 9668063641201 124130329688524341 55 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 203067196451 2601404045166420 61 NB :=
  (chkN_sound [] sk_nil 2 203067196451 2601404045166420 61 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 11980964590609 153526195398904887 61 NB :=
  (chkN_sound [] sk_nil 2 11980964590609 153526195398904887 61 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 209950830229 2688117513338634 63 NB :=
  (chkN_sound [] sk_nil 2 209950830229 2688117513338634 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near352 : Good 3 3441816889 43356734086107 31 NB :=
  (good_split (chkN_sound [(2, 9668063641201, 124130329688524341, 55), (2, 203067196451, 2601404045166420, 61), (2, 11980964590609, 153526195398904887, 61), (2, 209950830229, 2688117513338634, 63)] (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 sk_nil)))) 3 3441816889 43356734086107 31 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3441816889 43356734086107 67 NB (by decide +kernel) rfl (by decide)))

private theorem near353 : Good 3 126868399 1592899530144 33 NB :=
  (chkN_sound [] sk_nil 3 126868399 1592899530144 33 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 3 151423573 1891568192046 39 NB :=
  (chkN_sound [] sk_nil 3 151423573 1891568192046 39 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 3 6879541249 85767684076191 43 NB :=
  (chkN_sound [] sk_nil 3 6879541249 85767684076191 43 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 3 175978747 2190236853948 45 NB :=
  (chkN_sound [] sk_nil 3 175978747 2190236853948 45 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 3 325384703203 4051938179803800 45 NB :=
  (chkN_sound [] sk_nil 3 325384703203 4051938179803800 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near358 : Good 4 4092529 49778110317 19 NB :=
  (good_split (chkN_sound [(3, 94128167, 1194674647608, 25), (3, 2164947841, 27527295005301, 25), (3, 49793800343, 633177563232240, 25), (3, 118683341, 1493343309510, 31), (3, 3441816889, 43356734086107, 31), (3, 126868399, 1592899530144, 33), (3, 151423573, 1891568192046, 39), (3, 6879541249, 85767684076191, 43), (3, 175978747, 2190236853948, 45), (3, 325384703203, 4051938179803800, 45)] (sk_cons near343 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 sk_nil)))))))))) 4 4092529 49778110317 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4092529 49778110317 45 NB (by decide +kernel) rfl (by decide)))

private theorem near359 : Good 3 27203040263 345261215483496 25 NB :=
  (chkN_sound [] sk_nil 3 27203040263 345261215483496 25 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 4 1182740881 14385883978479 19 NB :=
  (chkN_sound [(3, 27203040263, 345261215483496, 25)] (sk_cons near359 sk_nil) 4 1182740881 14385883978479 19 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 4 341812114609 4157520479877297 19 NB :=
  (chkN_sound [] sk_nil 4 341812114609 4157520479877297 19 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 94829 1209262080 33 NB :=
  (chkN_sound [] sk_nil 2 94829 1209262080 33 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 2939699 37524913920 33 NB :=
  (chkN_sound [] sk_nil 2 2939699 37524913920 33 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 91130669 1163310120960 33 NB :=
  (chkN_sound [] sk_nil 2 91130669 1163310120960 33 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 2825050739 36062651539200 33 NB :=
  (chkN_sound [] sk_nil 2 2825050739 36062651539200 33 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 5733058499 72790812906240 39 NB :=
  (chkN_sound [] sk_nil 2 5733058499 72790812906240 39 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 5142179 65111205120 43 NB :=
  (chkN_sound [] sk_nil 2 5142179 65111205120 43 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 8644002899 109453522963200 43 NB :=
  (chkN_sound [] sk_nil 2 8644002899 109453522963200 43 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 14530568873219 183991373688295680 43 NB :=
  (chkN_sound [] sk_nil 2 14530568873219 183991373688295680 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near370 : Good 3 3059 37789440 25 NB :=
  (good_split (chkN_sound [(2, 94829, 1209262080, 33), (2, 2939699, 37524913920, 33), (2, 91130669, 1163310120960, 33), (2, 2825050739, 36062651539200, 33), (2, 5733058499, 72790812906240, 39), (2, 5142179, 65111205120, 43), (2, 8644002899, 109453522963200, 43), (2, 14530568873219, 183991373688295680, 43)] (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 sk_nil)))))))) 3 3059 37789440 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3059 37789440 43 NB (by decide +kernel) rfl (by decide)))

private theorem near371 : Good 2 67613077 864636558240 33 NB :=
  (chkN_sound [] sk_nil 2 67613077 864636558240 33 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 2096005387 26804604037120 33 NB :=
  (chkN_sound [] sk_nil 2 2096005387 26804604037120 33 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 62442096484117 798536823506400160 33 NB :=
  (chkN_sound [] sk_nil 2 62442096484117 798536823506400160 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near374 : Good 3 70357 870731680 25 NB :=
  (good_split (chkN_sound [(2, 67613077, 864636558240, 33), (2, 2096005387, 26804604037120, 33), (2, 62442096484117, 798536823506400160, 33)] (sk_cons near371 (sk_cons near372 (sk_cons near373 sk_nil))) 3 70357 870731680 25 37 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 70357 870731680 37 NB (by decide +kernel) rfl (by decide)))

private theorem near375 : Good 2 3032787945971 38579130840307200 39 NB :=
  (chkN_sound [] sk_nil 2 3032787945971 38579130840307200 39 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 2720212691 34508938713600 43 NB :=
  (chkN_sound [] sk_nil 2 2720212691 34508938713600 43 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 4572677533571 58010367170496000 43 NB :=
  (chkN_sound [] sk_nil 2 4572677533571 58010367170496000 43 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 69583073 881249740800 45 NB :=
  (chkN_sound [] sk_nil 2 69583073 881249740800 45 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 128659101977 1630312020480000 45 NB :=
  (chkN_sound [] sk_nil 2 128659101977 1630312020480000 45 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 5532341385011 70103436909043200 45 NB :=
  (chkN_sound [] sk_nil 2 5532341385011 70103436909043200 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near381 : Good 3 1618211 20028403200 25 NB :=
  (good_split (chkN_sound [(2, 3032787945971, 38579130840307200, 39), (2, 2720212691, 34508938713600, 43), (2, 4572677533571, 58010367170496000, 43), (2, 69583073, 881249740800, 45), (2, 128659101977, 1630312020480000, 45), (2, 5532341385011, 70103436909043200, 45)] (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 sk_nil)))))) 3 1618211 20028403200 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1618211 20028403200 45 NB (by decide +kernel) rfl (by decide)))

private theorem near382 : Good 2 69754122757333 887323042277603360 39 NB :=
  (chkN_sound [] sk_nil 2 69754122757333 887323042277603360 39 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 1525972973 19347503622720 43 NB :=
  (chkN_sound [] sk_nil 2 1525972973 19347503622720 43 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 62564891893 793708303379680 43 NB :=
  (chkN_sound [] sk_nil 2 62564891893 793708303379680 43 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 2565160567613 32542501093415040 43 NB :=
  (chkN_sound [] sk_nil 2 2565160567613 32542501093415040 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near386 : Good 3 37218853 460654848160 25 NB :=
  (good_split (chkN_sound [(2, 69754122757333, 887323042277603360, 39), (2, 1525972973, 19347503622720, 43), (2, 62564891893, 793708303379680, 43), (2, 2565160567613, 32542501093415040, 43)] (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 sk_nil)))) 3 37218853 460654848160 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 37218853 460654848160 43 NB (by decide +kernel) rfl (by decide)))

private theorem near387 : Good 3 3857 47236800 31 NB :=
  (chkN_sound [] sk_nil 3 3857 47236800 31 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 3 111853 1371441760 31 NB :=
  (chkN_sound [] sk_nil 3 111853 1371441760 31 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 3 94068373 1153429756960 31 NB :=
  (chkN_sound [] sk_nil 3 94068373 1153429756960 31 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 3 4123 50385920 33 NB :=
  (chkN_sound [] sk_nil 3 4123 50385920 33 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 3 127813 1563538080 33 NB :=
  (chkN_sound [] sk_nil 3 127813 1563538080 33 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 3 3962203 48471255040 33 NB :=
  (chkN_sound [] sk_nil 3 3962203 48471255040 33 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 3 122828293 1502610480800 33 NB :=
  (chkN_sound [] sk_nil 3 122828293 1502610480800 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near394 : Good 4 133 1574560 21 NB :=
  (good_split (chkN_sound [(3, 3059, 37789440, 25), (3, 70357, 870731680, 25), (3, 1618211, 20028403200, 25), (3, 37218853, 460654848160, 25), (3, 3857, 47236800, 31), (3, 111853, 1371441760, 31), (3, 94068373, 1153429756960, 31), (3, 4123, 50385920, 33), (3, 127813, 1563538080, 33), (3, 3962203, 48471255040, 33), (3, 122828293, 1502610480800, 33)] (sk_cons near370 (sk_cons near374 (sk_cons near381 (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 sk_nil))))))))))) 4 133 1574560 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 133 1574560 33 NB (by decide +kernel) rfl (by decide)))

private theorem near395 : Good 3 58121 719888832 25 NB :=
  (chkN_sound [] sk_nil 3 58121 719888832 25 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 3 1336783 16587438504 25 NB :=
  (chkN_sound [] sk_nil 3 1336783 16587438504 25 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 3 30746009 381541080960 25 NB :=
  (chkN_sound [] sk_nil 3 30746009 381541080960 25 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 3 707158207 8775474857448 25 NB :=
  (chkN_sound [] sk_nil 3 707158207 8775474857448 25 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 3 61631003 757682995680 31 NB :=
  (chkN_sound [] sk_nil 3 61631003 757682995680 31 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 3 1787299087 21972836870088 31 NB :=
  (chkN_sound [] sk_nil 3 1787299087 21972836870088 31 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 3 78337 959851776 33 NB :=
  (chkN_sound [] sk_nil 3 78337 959851776 33 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 3 75281857 923377408512 33 NB :=
  (chkN_sound [] sk_nil 3 75281857 923377408512 33 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 3 2333737567 28624729659240 33 NB :=
  (chkN_sound [] sk_nil 3 2333737567 28624729659240 33 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 4 2527 29995368 21 NB :=
  (chkN_sound [(3, 58121, 719888832, 25), (3, 1336783, 16587438504, 25), (3, 30746009, 381541080960, 25), (3, 707158207, 8775474857448, 25), (3, 61631003, 757682995680, 31), (3, 1787299087, 21972836870088, 31), (3, 78337, 959851776, 33), (3, 75281857, 923377408512, 33), (3, 2333737567, 28624729659240, 33)] (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 sk_nil))))))))) 4 2527 29995368 21 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 1019843316779 13054679857190400 33 NB :=
  (chkN_sound [] sk_nil 2 1019843316779 13054679857190400 33 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 2069634118139 26350274272058880 39 NB :=
  (chkN_sound [] sk_nil 2 2069634118139 26350274272058880 39 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 1856326619 23570256253440 43 NB :=
  (chkN_sound [] sk_nil 2 1856326619 23570256253440 43 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 3120485046539 39622175312678400 43 NB :=
  (chkN_sound [] sk_nil 2 3120485046539 39622175312678400 43 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 47484857 601910200320 45 NB :=
  (chkN_sound [] sk_nil 2 47484857 601910200320 45 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 2041848851 25895818391040 45 NB :=
  (chkN_sound [] sk_nil 2 2041848851 25895818391040 45 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 87799500593 1113533870592000 45 NB :=
  (chkN_sound [] sk_nil 2 87799500593 1113533870592000 45 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 3775378525499 47881970115233280 45 NB :=
  (chkN_sound [] sk_nil 2 3775378525499 47881970115233280 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near413 : Good 3 1104299 13679777280 25 NB :=
  (good_split (chkN_sound [(2, 1019843316779, 13054679857190400, 33), (2, 2069634118139, 26350274272058880, 39), (2, 1856326619, 23570256253440, 43), (2, 3120485046539, 39622175312678400, 43), (2, 47484857, 601910200320, 45), (2, 2041848851, 25895818391040, 45), (2, 87799500593, 1113533870592000, 45), (2, 3775378525499, 47881970115233280, 45)] (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 sk_nil)))))))) 3 1104299 13679777280 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1104299 13679777280 45 NB (by decide +kernel) rfl (by decide)))

private theorem near414 : Good 2 42695512237 543097987839680 43 NB :=
  (chkN_sound [] sk_nil 2 42695512237 543097987839680 43 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 1092151711 13869014199040 45 NB :=
  (chkN_sound [] sk_nil 2 1092151711 13869014199040 45 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 46962523573 596682815426880 45 NB :=
  (chkN_sound [] sk_nil 2 46962523573 596682815426880 45 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 1193747219 15129833671680 49 NB :=
  (chkN_sound [] sk_nil 2 1193747219 15129833671680 49 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 56106119293 711417387437120 49 NB :=
  (chkN_sound [] sk_nil 2 56106119293 711417387437120 49 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 2636987606771 33436932414412800 49 NB :=
  (chkN_sound [] sk_nil 2 2636987606771 33436932414412800 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near420 : Good 3 25398877 315204868160 25 NB :=
  (good_split (chkN_sound [(2, 42695512237, 543097987839680, 43), (2, 1092151711, 13869014199040, 45), (2, 46962523573, 596682815426880, 45), (2, 1193747219, 15129833671680, 49), (2, 56106119293, 711417387437120, 49), (2, 2636987606771, 33436932414412800, 49)] (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 sk_nil)))))) 3 25398877 315204868160 25 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 25398877 315204868160 53 NB (by decide +kernel) rfl (by decide)))

private theorem near421 : Good 3 584174171 7250281958400 25 NB :=
  (chkN_sound [] sk_nil 3 584174171 7250281958400 25 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 3 13436005933 166757055033920 25 NB :=
  (chkN_sound [] sk_nil 3 13436005933 166757055033920 25 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 3 1170989057 14397965587200 31 NB :=
  (chkN_sound [] sk_nil 3 1170989057 14397965587200 31 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 3 33958682653 417541572019520 31 NB :=
  (chkN_sound [] sk_nil 3 33958682653 417541572019520 31 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 3 1488403 18239703040 33 NB :=
  (chkN_sound [] sk_nil 3 1488403 18239703040 33 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 3 1430355283 17546594324480 33 NB :=
  (chkN_sound [] sk_nil 3 1430355283 17546594324480 33 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 3 44341013773 543944994049600 33 NB :=
  (chkN_sound [] sk_nil 3 44341013773 543944994049600 33 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 4 48013 569990720 21 NB :=
  (chkN_sound [(3, 1104299, 13679777280, 25), (3, 25398877, 315204868160, 25), (3, 584174171, 7250281958400, 25), (3, 13436005933, 166757055033920, 25), (3, 1170989057, 14397965587200, 31), (3, 33958682653, 417541572019520, 31), (3, 1488403, 18239703040, 33), (3, 1430355283, 17546594324480, 33), (3, 44341013773, 543944994049600, 33)] (sk_cons near413 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 sk_nil))))))))) 4 48013 569990720 21 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 59289215884241 752826803617037760 43 NB :=
  (chkN_sound [] sk_nil 2 59289215884241 752826803617037760 43 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 902212283 11436376942848 45 NB :=
  (chkN_sound [] sk_nil 2 902212283 11436376942848 45 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 38795128169 492024126200256 45 NB :=
  (chkN_sound [] sk_nil 2 38795128169 492024126200256 45 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 1668190511267 21157297344268800 45 NB :=
  (chkN_sound [] sk_nil 2 1668190511267 21157297344268800 45 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 46348533329 586634153636544 49 NB :=
  (chkN_sound [] sk_nil 2 46348533329 586634153636544 49 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 2178381066463 27572065138575360 49 NB :=
  (chkN_sound [] sk_nil 2 2178381066463 27572065138575360 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near435 : Good 3 20981681 259917657792 25 NB :=
  (good_split (chkN_sound [(2, 59289215884241, 752826803617037760, 43), (2, 902212283, 11436376942848, 45), (2, 38795128169, 492024126200256, 45), (2, 1668190511267, 21157297344268800, 45), (2, 46348533329, 586634153636544, 49), (2, 2178381066463, 27572065138575360, 49)] (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 sk_nil)))))) 3 20981681 259917657792 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20981681 259917657792 49 NB (by decide +kernel) rfl (by decide)))

private theorem near436 : Good 3 482578663 5988936031624 25 NB :=
  (chkN_sound [] sk_nil 3 482578663 5988936031624 25 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 3 26455163 324897072240 31 NB :=
  (chkN_sound [] sk_nil 3 26455163 324897072240 31 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 3 767199727 9432844997368 31 NB :=
  (chkN_sound [] sk_nil 3 767199727 9432844997368 31 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 3 28279657 346556877056 33 NB :=
  (chkN_sound [] sk_nil 3 28279657 346556877056 33 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 3 27176750377 333387715727872 33 NB :=
  (chkN_sound [] sk_nil 3 27176750377 333387715727872 33 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 4 912247 10829902408 21 NB :=
  (chkN_sound [(3, 20981681, 259917657792, 25), (3, 482578663, 5988936031624, 25), (3, 26455163, 324897072240, 31), (3, 767199727, 9432844997368, 31), (3, 28279657, 346556877056, 33), (3, 27176750377, 333387715727872, 33)] (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 sk_nil)))))) 4 912247 10829902408 21 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 4 17332693 205768224480 21 NB :=
  (chkN_sound [] sk_nil 4 17332693 205768224480 21 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 4 329321167 3909596343848 21 NB :=
  (chkN_sound [] sk_nil 4 329321167 3909596343848 21 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 4 6257102173 74282330611840 21 NB :=
  (chkN_sound [] sk_nil 4 6257102173 74282330611840 21 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 4 118884941287 1411364281703688 21 NB :=
  (chkN_sound [] sk_nil 4 118884941287 1411364281703688 21 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 4 161 1889472 25 NB :=
  (chkN_sound [] sk_nil 4 161 1889472 25 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 4 3703 43536584 25 NB :=
  (chkN_sound [] sk_nil 4 3703 43536584 25 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 4 85169 1001420160 25 NB :=
  (chkN_sound [] sk_nil 4 85169 1001420160 25 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 4 1958887 23032742408 25 NB :=
  (chkN_sound [] sk_nil 4 1958887 23032742408 25 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 4 1036251223 12184322623304 25 NB :=
  (chkN_sound [] sk_nil 4 1036251223 12184322623304 25 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 4 23833778129 280239420414720 25 NB :=
  (chkN_sound [] sk_nil 4 23833778129 280239420414720 25 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 3 947807 11725827048 31 NB :=
  (chkN_sound [] sk_nil 3 947807 11725827048 31 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 4 1127 13462488 25 NB :=
  (chkN_sound [(3, 947807, 11725827048, 31)] (sk_cons near452 sk_nil) 4 1127 13462488 25 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 3 959077 11787530118 39 NB :=
  (chkN_sound [] sk_nil 3 959077 11787530118 39 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 4 25921 310198161 25 NB :=
  (chkN_sound [(3, 959077, 11787530118, 39)] (sk_cons near454 sk_nil) 4 25921 310198161 25 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 4 596183 7135118640 25 NB :=
  (chkN_sound [] sk_nil 4 596183 7135118640 25 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 3 13177432849 162959531629401 33 NB :=
  (chkN_sound [] sk_nil 3 13177432849 162959531629401 33 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 3 408500418319 5051909588801088 33 NB :=
  (chkN_sound [] sk_nil 3 408500418319 5051909588801088 33 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 3 507351733 6236115006966 39 NB :=
  (chkN_sound [] sk_nil 3 507351733 6236115006966 39 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 3 694564522477 8543477559543420 39 NB :=
  (chkN_sound [] sk_nil 3 694564522477 8543477559543420 39 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 4 13712209 164108289657 25 NB :=
  (chkN_sound [(3, 13177432849, 162959531629401, 33), (3, 408500418319, 5051909588801088, 33), (3, 507351733, 6236115006966, 39), (3, 694564522477, 8543477559543420, 39)] (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 sk_nil)))) 4 13712209 164108289657 25 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 4 7253758561 86813298691041 25 NB :=
  (chkN_sound [] sk_nil 4 7253758561 86813298691041 25 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 4 166836446903 1996705870454880 25 NB :=
  (chkN_sound [] sk_nil 4 166836446903 1996705870454880 25 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 4 203 2361840 31 NB :=
  (chkN_sound [] sk_nil 4 203 2361840 31 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 4 5887 68572088 31 NB :=
  (chkN_sound [] sk_nil 4 5887 68572088 31 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 4 170723 1988669280 31 NB :=
  (chkN_sound [] sk_nil 4 170723 1988669280 31 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 4 4950967 57671487848 31 NB :=
  (chkN_sound [] sk_nil 4 4950967 57671487848 31 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 4 143578043 1672473226320 31 NB :=
  (chkN_sound [] sk_nil 4 143578043 1672473226320 31 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 4 4163763247 48501723642008 31 NB :=
  (chkN_sound [] sk_nil 4 4163763247 48501723642008 31 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 4 120749134163 1406549985696960 31 NB :=
  (chkN_sound [] sk_nil 4 120749134163 1406549985696960 31 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 4 1421 16828110 31 NB :=
  (chkN_sound [] sk_nil 4 1421 16828110 31 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 4 41209 488576127 31 NB :=
  (chkN_sound [] sk_nil 4 41209 488576127 31 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 4 1195061 14169268620 31 NB :=
  (chkN_sound [] sk_nil 4 1195061 14169268620 31 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 4 34656769 410909350917 31 NB :=
  (chkN_sound [] sk_nil 4 34656769 410909350917 31 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 4 29146342729 345574780949307 31 NB :=
  (chkN_sound [] sk_nil 4 29146342729 345574780949307 31 NB (by decide +kernel) rfl (by decide))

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

private lemma covSeven {m : ℕ} (hm : 0 < m) (h9 : 9 ∣ m) (h200 : 200 ≤ m) (hnd : ¬ 7 ∣ m)
    (hcov : Cov (m * 7 ^ 1)) : ∀ j, Cov (m * 7 ^ (1 + j))
  | 0 => hcov
  | j + 1 => by
    have ih := covSeven hm h9 h200 hnd hcov j
    have hd : m ∣ m * 7 ^ (1 + j) := dvd_mul_right _ _
    have h3 : 3 ∣ m * 7 ^ (1 + j) := (dvd_trans (by decide : 3 ∣ 9) h9).trans hd
    have hund : 7 ^ 1 ≤ 7 ^ (1 + j) := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega)
    have hlow : 200 * 7 ≤ m * 7 ^ (1 + j) := Nat.mul_le_mul h200 hund
    have hbig := three_le_prop h3 (by positivity)
    refine cov_lift (k := 1+j) (by decide) hnd hm 13 ih (residues7 hm h9) ?_ ?_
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

private lemma seeds17 {a b : ℕ} (ha : 1 ≤ a) (hmax : a ≤ 2) (hb : 1 ≤ b)
    (h : 6561 * (7 ^ a * 17 ^ b) * (17+2) ^ 4 < NB) : Seed 17 a b := by
  interval_cases a
  · have hmaxb : b ≤ 9 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 1 * 17 ^ 10) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 119) (s := 1417104) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near34 (by decide +kernel)
    · exact seed_of_checks (u := 2023) (s := 24169496) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near183 (by decide +kernel)
    · exact seed_of_checks (u := 34391) (s := 410960160) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near197 (by decide +kernel)
    · exact seed_of_checks (u := 584647) (s := 6986401448) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near252 (by decide +kernel)
    · exact seed_of_checks (u := 9938999) (s := 118768903344) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 168962983) (s := 2019071435576) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near264 (by decide +kernel)
    · exact seed_of_checks (u := 2872370711) (s := 34324214483520) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near265 (by decide +kernel)
    · exact seed_of_checks (u := 48830302087) (s := 583511646298568) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near266 (by decide +kernel)
    · exact seed_of_checks (u := 830115135479) (s := 9919697987154384) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near267 (by decide +kernel)
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 2 * 17 ^ 9) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 833) (s := 10096866) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 14161) (s := 172207659) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near334 (by decide +kernel)
    · exact seed_of_checks (u := 240737) (s := 2928091140) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4092529) (s := 49778110317) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near358 (by decide +kernel)
    · exact seed_of_checks (u := 69572993) (s := 846228436326) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1182740881) (s := 14385883978479) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near360 (by decide +kernel)
    · exact seed_of_checks (u := 20106594977) (s := 244560028195080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 341812114609) (s := 4157520479877297) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near361 (by decide +kernel)

private lemma seeds19 {a b : ℕ} (ha : 1 ≤ a) (hmax : a ≤ 2) (hb : 1 ≤ b)
    (h : 6561 * (7 ^ a * 19 ^ b) * (19+2) ^ 4 < NB) : Seed 19 a b := by
  interval_cases a
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 1 * 19 ^ 9) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 133) (s := 1574560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near394 (by decide +kernel)
    · exact seed_of_checks (u := 2527) (s := 29995368) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near404 (by decide +kernel)
    · exact seed_of_checks (u := 48013) (s := 569990720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near428 (by decide +kernel)
    · exact seed_of_checks (u := 912247) (s := 10829902408) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near441 (by decide +kernel)
    · exact seed_of_checks (u := 17332693) (s := 205768224480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near442 (by decide +kernel)
    · exact seed_of_checks (u := 329321167) (s := 3909596343848) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near443 (by decide +kernel)
    · exact seed_of_checks (u := 6257102173) (s := 74282330611840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near444 (by decide +kernel)
    · exact seed_of_checks (u := 118884941287) (s := 1411364281703688) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near445 (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 2 * 19 ^ 8) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 931) (s := 11218740) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 17689) (s := 213716997) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 336091) (s := 4061183880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6385729) (s := 77163054657) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 121328851) (s := 1466098599420) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2305248169) (s := 27855873949917) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 43799715211) (s := 529261605609360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma seeds23 {a b : ℕ} (ha : 1 ≤ a) (hmax : a ≤ 2) (hb : 1 ≤ b)
    (h : 6561 * (7 ^ a * 23 ^ b) * (23+2) ^ 4 < NB) : Seed 23 a b := by
  interval_cases a
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 1 * 23 ^ 8) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 161) (s := 1889472) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near446 (by decide +kernel)
    · exact seed_of_checks (u := 3703) (s := 43536584) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near447 (by decide +kernel)
    · exact seed_of_checks (u := 85169) (s := 1001420160) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near448 (by decide +kernel)
    · exact seed_of_checks (u := 1958887) (s := 23032742408) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near449 (by decide +kernel)
    · exact seed_of_checks (u := 45054401) (s := 529753154112) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1036251223) (s := 12184322623304) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near450 (by decide +kernel)
    · exact seed_of_checks (u := 23833778129) (s := 280239420414720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near451 (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 2 * 23 ^ 8) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1127) (s := 13462488) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near453 (by decide +kernel)
    · exact seed_of_checks (u := 25921) (s := 310198161) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near455 (by decide +kernel)
    · exact seed_of_checks (u := 596183) (s := 7135118640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near456 (by decide +kernel)
    · exact seed_of_checks (u := 13712209) (s := 164108289657) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near461 (by decide +kernel)
    · exact seed_of_checks (u := 315380807) (s := 3774491223048) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 7253758561) (s := 86813298691041) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near462 (by decide +kernel)
    · exact seed_of_checks (u := 166836446903) (s := 1996705870454880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near463 (by decide +kernel)

private lemma seeds29 {a b : ℕ} (ha : 1 ≤ a) (hmax : a ≤ 2) (hb : 1 ≤ b)
    (h : 6561 * (7 ^ a * 29 ^ b) * (29+2) ^ 4 < NB) : Seed 29 a b := by
  interval_cases a
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 1 * 29 ^ 8) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 203) (s := 2361840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near464 (by decide +kernel)
    · exact seed_of_checks (u := 5887) (s := 68572088) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near465 (by decide +kernel)
    · exact seed_of_checks (u := 170723) (s := 1988669280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near466 (by decide +kernel)
    · exact seed_of_checks (u := 4950967) (s := 57671487848) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near467 (by decide +kernel)
    · exact seed_of_checks (u := 143578043) (s := 1672473226320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near468 (by decide +kernel)
    · exact seed_of_checks (u := 4163763247) (s := 48501723642008) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near469 (by decide +kernel)
    · exact seed_of_checks (u := 120749134163) (s := 1406549985696960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near470 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 6561 * (7 ^ 2 * 29 ^ 7) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1421) (s := 16828110) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near471 (by decide +kernel)
    · exact seed_of_checks (u := 41209) (s := 488576127) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near472 (by decide +kernel)
    · exact seed_of_checks (u := 1195061) (s := 14169268620) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near473 (by decide +kernel)
    · exact seed_of_checks (u := 34656769) (s := 410909350917) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near474 (by decide +kernel)
    · exact seed_of_checks (u := 1005046301) (s := 11916371737530) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 29146342729) (s := 345574780949307) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near475 (by decide +kernel)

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
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (45927 * p ^ (k+1)))
    (seeds : ∀ {a b}, 1 ≤ a → a ≤ 2 → 1 ≤ b → 6561 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB → Seed p a b)
    (ha : 1 ≤ a) (hmax : a ≤ 2)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 6561 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (6561 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (6561 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * p ^ b := by
    have h7 : 7 ^ 1 ≤ 7 ^ a := Nat.pow_le_pow_right (by decide) ha
    exact le_trans (by decide : 91 ≤ 7 ^ 1 * 17) (Nat.mul_le_mul h7 (hp17.trans (pow_ge_self hp.pos hb)))
  have hbase : 45927 ∣ 6561 * (7 ^ a * p ^ b) :=
    Nat.mul_dvd_mul_left 6561 (dvd_mul_of_dvd_left (pow_dvd_pow 7 ha) _)
  have hcov : Cov (6561 * (7 ^ a * p ^ b)) := by
    have hstart : Cov (6561 * p ^ b * 7 ^ 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
      rw [show 6561 * p ^ (j + 1) * 7 ^ 1 = 45927 * p ^ (j + 1) by ring]
      exact hcov_p j
    have hnd : ¬ 7 ∣ 6561 * p ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 6561) h
      · exact not_dvd_pow (by decide) hp (by omega) h
    have hp0 := hp.pos
    have h200 : 200 ≤ 6561 * p ^ b := by
      have : 0 < p ^ b := by positivity
      omega
    obtain ⟨j, rfl⟩ : ∃ j, a = 1 + j := ⟨a-1, by omega⟩
    rw [show 6561 * (7 ^ (1+j) * p ^ b) = 6561 * p ^ b * 7 ^ (1+j) by ring]
    exact covSeven (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 6561) _) h200 hnd hstart j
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
  obtain ⟨hg,hl⟩ := seeds ha hmax hb small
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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro large xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨hp7, rfl, ha, _⟩
  have he3 : e3 = 8 := (he3_eq rfl).symm
  subst e3
  change 1 ≤ a at ha
  by_cases hlarge : 3 ≤ a
  · exact large [(3,8),(7,a)] ys
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨hp7, rfl, hlarge, by simp⟩ .nil), hys, hlen⟩ hpair
  have hmax : a ≤ 2 := by omega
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
  · exact FivePrimes.core hp hp17 FivePrimes.cov17 FivePrimes.seeds17 ha hmax hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov19 FivePrimes.seeds19 ha hmax hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov23 FivePrimes.seeds23 ha hmax hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov29 FivePrimes.seeds29 ha hmax hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
