import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-
Use the supplied closure when a ≥ 3. At a=1,2 the uniform 7/6 estimate
and 31,37,41,43,47 force the first free prime p below 31. Starting at
3^5·7·p, lift coverage with margin 46 first through p, then through 7
using residues from 1,3,9. There are 68 pairs (a,b) to check for the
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
  | u, s, _, [] => s = 2 * (243 * u) + D ∧ 243 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (243 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (243 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (243 * (u * T)) + D ∧ 243 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (243 * (u * q ^ e * T)) + D := hW
        _ = 2 * (243 * (u * (q ^ e * T))) + D := by ring
    · calc 243 * (u * (q ^ e * T)) = 243 * (u * q ^ e * T) := by ring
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
    2 * (243 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 243 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (243 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (243 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (243 * u) * (q - 1) ^ ys.length)
          = 2 * (243 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 243 * u * q ^ ys.length ≤ 243 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 243 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (243 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (243 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (243 * (u * T)) := by
    rw [show 2 * (243 * (u * T)) = 2 * (243 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (243 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (243 * u))) 0) && Nat.blt s (2 * (243 * u))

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
  let m := 243 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (243 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (243 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (243 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (243 * u)) ∣ D)
    (hlt : s < 2 * (243 * u)) : okB u s = true := by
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
    have heq' : s * sigmaPE q e = 2 * (243 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 243 * u * q ^ e < NB := by
      calc 243 * u * q ^ e = 243 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (243 * u) - s) - 1) / (2 * (243 * u) - s)) = true then
        (s - D + (2 * (243 * u) - s) - 1) / (2 * (243 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (243 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (243 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 243 * (u * q ^ j * T) := by
          have hp : 0 < 243 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 243 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 243 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 243 * u * q ^ j * q ^ k' ≤ 243 * (u * q ^ e * T) := by
        calc 243 * u * q ^ j * q ^ k' ≤ 243 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 243 * (u * q ^ e * T) := by ring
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


private lemma sig1701 : ∑ d ∈ Nat.divisors 1701, d = 2912 := by
  rw [show (1701 : ℕ) = 3 ^ 5 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 1701 % d = 0 ∧ d < 1701) {N : ℕ}
    (hN : 1701 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (1701 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 1701 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sub1701 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 1701) : R ⊆ Nat.divisors 1701 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [9639, 4131, 3213, 1701, 1377, 1071, 567, 459, 357, 243, 189, 153, 119, 81, 63, 51, 27, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (28917 % d) 0 && Nat.blt d 28917) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 46 && Nat.ble 23453 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 46 ≤ t → t ≤ 23453 → ∃ T ⊆ (28917 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (28917 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (28917 : ℕ).properDivisors, d = 23499 := by
  have h := propsum (N := 1701 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig1701,
    show sigmaPE 17 1 = 18 by rfl, show 1701 * 17 ^ 1 = 28917 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 2912 * 18 = 23499 + 28917))

private lemma cov_base17 : Cov 28917 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 1701, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub1701 (by decide), by decide⟩
  · exact ⟨{1}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{3}, sub1701 (by decide), by decide⟩
  · exact ⟨{21}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub1701 (by decide), by decide⟩
  · exact ⟨{27, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{7}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub1701 (by decide), by decide⟩
  · exact ⟨{9}, sub1701 (by decide), by decide⟩
  · exact ⟨{27}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{63}, sub1701 (by decide), by decide⟩
  · exact ⟨{81}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub1701 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (1701 * 17 ^ (k + 1))
  | 0 => by
    rw [show 1701 * 17 ^ (0 + 1) = 28917 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 28917) (N := 1701 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig1701]
      omega

private def baseL19 : List ℕ := [10773, 4617, 3591, 1701, 1539, 1197, 567, 513, 399, 243, 189, 171, 133, 81, 63, 57, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (32319 % d) 0 && Nat.blt d 32319) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 25875 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 25875 → ∃ T ⊆ (32319 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (32319 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (32319 : ℕ).properDivisors, d = 25921 := by
  have h := propsum (N := 1701 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig1701,
    show sigmaPE 19 1 = 20 by rfl, show 1701 * 19 ^ 1 = 32319 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 2912 * 20 = 25921 + 32319))

private lemma cov_base19 : Cov 32319 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 1701, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub1701 (by decide), by decide⟩
  · exact ⟨{1}, sub1701 (by decide), by decide⟩
  · exact ⟨{21}, sub1701 (by decide), by decide⟩
  · exact ⟨{3}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub1701 (by decide), by decide⟩
  · exact ⟨{81}, sub1701 (by decide), by decide⟩
  · exact ⟨{63}, sub1701 (by decide), by decide⟩
  · exact ⟨{7}, sub1701 (by decide), by decide⟩
  · exact ⟨{27}, sub1701 (by decide), by decide⟩
  · exact ⟨{9}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{9, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{9, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{189}, sub1701 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (1701 * 19 ^ (k + 1))
  | 0 => by
    rw [show 1701 * 19 ^ (0 + 1) = 32319 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 32319) (N := 1701 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig1701]
      omega

private def baseL23 : List ℕ := [13041, 5589, 4347, 1863, 1701, 1449, 621, 567, 483, 243, 207, 189, 161, 81, 69, 63, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (39123 % d) 0 && Nat.blt d 39123) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 30719 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 30719 → ∃ T ⊆ (39123 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (39123 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (39123 : ℕ).properDivisors, d = 30765 := by
  have h := propsum (N := 1701 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig1701,
    show sigmaPE 23 1 = 24 by rfl, show 1701 * 23 ^ 1 = 39123 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 2912 * 24 = 30765 + 39123))

private lemma cov_base23 : Cov 39123 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 1701, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub1701 (by decide), by decide⟩
  · exact ⟨{1}, sub1701 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{3}, sub1701 (by decide), by decide⟩
  · exact ⟨{27}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 189}, sub1701 (by decide), by decide⟩
  · exact ⟨{7}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub1701 (by decide), by decide⟩
  · exact ⟨{9}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{81}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{63}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{21}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub1701 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (1701 * 23 ^ (k + 1))
  | 0 => by
    rw [show 1701 * 23 ^ (0 + 1) = 39123 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 39123) (N := 1701 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig1701]
      omega

private def baseL29 : List ℕ := [16443, 7047, 5481, 2349, 1827, 1701, 783, 609, 567, 261, 243, 203, 189, 87, 81, 63, 29, 27, 21, 9, 7, 3, 1]

private def baseChk29 : Bool :=
  nodupBool baseL29 && baseL29.all (fun d => Nat.beq (49329 % d) 0 && Nat.blt d 49329) &&
    (subsetSumIvs baseL29).any (fun iv => Nat.ble iv.1 46 && Nat.ble 37985 iv.2)

private theorem baseChk_ok29 : baseChk29 = true := by decide +kernel

private lemma base_facts29 :
    ∀ t, 46 ≤ t → t ≤ 37985 → ∃ T ⊆ (49329 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok29
  simp only [baseChk29, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL29 (nodup_of_nodupBool h1)
  have hsub : baseL29.toFinset ⊆ (49329 : ℕ).properDivisors := by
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

private lemma base_sum29 : ∑ d ∈ (49329 : ℕ).properDivisors, d = 38031 := by
  have h := propsum (N := 1701 * 29 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig1701,
    show sigmaPE 29 1 = 30 by rfl, show 1701 * 29 ^ 1 = 49329 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 2912 * 30 = 38031 + 49329))

private lemma cov_base29 : Cov 49329 := by
  intro t h1 h2
  rw [base_sum29] at h2
  exact base_facts29 t h1 (by omega)

private lemma res29 : ∀ c, c < 29 →
    ∃ R ⊆ Nat.divisors 1701, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 29 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub1701 (by decide), by decide⟩
  · exact ⟨{1}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 3, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{3}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub1701 (by decide), by decide⟩
  · exact ⟨{63}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{7}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub1701 (by decide), by decide⟩
  · exact ⟨{9}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 3, 7}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 3, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{9, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{21, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 7, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 189}, sub1701 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 21, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{21}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub1701 (by decide), by decide⟩
  · exact ⟨{81}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 3, 21}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{27}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub1701 (by decide), by decide⟩

private lemma cov29 : ∀ k, Cov (1701 * 29 ^ (k + 1))
  | 0 => by
    rw [show 1701 * 29 ^ (0 + 1) = 49329 by decide]
    exact cov_base29
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov29 k) res29 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts29 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨29^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 49329) (N := 1701 * 29 ^ (k+1)) ⟨29 ^ k, by ring⟩ (by positivity)
      rw [base_sum29] at h
      rw [sig1701]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (729 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 729 * x * x ≤ 729 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (243 * (u * q ^ e)) < s * sigmaPE q e ∧ 243 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (243 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 243 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (243 * (u * T)) < s * W ∧ 243 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (243 * (u * (q ^ e * T))) = 2 * (243 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 243 * (u * (q ^ e * T)) = 243 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 405 * u ≤ s) : 405 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 405 * (u * q ^ e) = (405 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 405 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 729 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 3 * u ≤ q := by omega
      have h1 : 729 * u * u ≤ 243 * (u * T) := by
        calc 729 * u * u = 243 * u * (3 * u) := by ring
          _ ≤ 243 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 243 * (u * T) := by ring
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
    have e1 : 2 * (243 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (243 * u) * (t - 1) ^ ys.length * T
          = 2 * (243 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 243 * u * t ^ ys.length ≤ 243 * u * T := Nat.mul_le_mul_left _ htT
      _ = 243 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 243 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    243 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 243 * u - 46) / 50 < q := by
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
      (if Nat.blt (s * se) (2 * (243 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 405 * u ≤ s)
    (hnext : ∀ u' s', 405 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (243 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 405 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  405 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 405 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 405 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 243 * u)
    (hs : ∑ d ∈ (243 * u).divisors, d = s) :
    ∑ d ∈ (243 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 243 * (u * q ^ e) = 243 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 243 * u) : ¬ q ∣ 243 * (u * p ^ k) := by
  rw [show 243 * (u * p ^ k) = 243 * u * p ^ k by ring]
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
    (hlo19 : 19 ≤ lo) (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (243 * u0).divisors, d = S0)
    (hcov0 : Cov (243 * u0)) (h1701 : 1701 ∣ 243 * u0)
    (nd0 : ∀ q, q.Prime → lo ≤ q → ¬ q ∣ 243 * u0)
    (hroot : Good 4 u0 S0 lo NB) (hlift : LG 4 u0 S0 lo)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : lo ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 243 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 243 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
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
  have hdvd1 : 243 * u0 ∣ 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 243 * u0 ∈ (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      243 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 243 * (u0 * q1 ^ e1) ∈
      (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      243 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 243 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      243 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 243 * u0) (by omega)
  have hP1 := propsum (N := 243 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 243 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h1701 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 lo [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 243 * u := fun u => ⟨81 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (243 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 243 * u0 * q1 ^ e1 = 243 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (243 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 243 * (u0 * q1 ^ e1) * q2 ^ e2 = 243 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (243 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 243 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 884051 429112320 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 884051 429112320 25 1035 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 884051 429112320 1035 1483 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 884051 429112320 1483 NB (by decide +kernel) rfl (by decide))))

private theorem near1 : Good 2 937439993 451640716800 31 NB :=
  (chkN_sound [] sk_nil 2 937439993 451640716800 31 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 27185759797 13097598666880 31 NB :=
  (chkN_sound [] sk_nil 2 27185759797 13097598666880 31 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 22863223989277 11015081015236480 31 NB :=
  (chkN_sound [] sk_nil 2 22863223989277 11015081015236480 31 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 1191547 572149760 33 NB :=
  (chkN_sound [] sk_nil 2 1191547 572149760 33 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 36937957 17754522240 33 NB :=
  (chkN_sound [] sk_nil 2 36937957 17754522240 33 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 1145076667 550408069120 33 NB :=
  (chkN_sound [] sk_nil 2 1145076667 550408069120 33 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 35497376677 17062668022400 33 NB :=
  (chkN_sound [] sk_nil 2 35497376677 17062668022400 33 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 34112978986597 16397224541676160 33 NB :=
  (chkN_sound [] sk_nil 2 34112978986597 16397224541676160 33 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 52620253 25156709760 39 NB :=
  (chkN_sound [] sk_nil 2 52620253 25156709760 39 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 72037126357 34440215089280 39 NB :=
  (chkN_sound [] sk_nil 2 72037126357 34440215089280 39 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 98618825982733 47148655136652160 39 NB :=
  (chkN_sound [] sk_nil 2 98618825982733 47148655136652160 39 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 1652791 786705920 45 NB :=
  (chkN_sound [] sk_nil 2 1652791 786705920 45 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 71070013 33846234240 45 NB :=
  (chkN_sound [] sk_nil 2 71070013 33846234240 45 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 3056010559 1455405952000 45 NB :=
  (chkN_sound [] sk_nil 2 3056010559 1455405952000 45 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 131408454037 62582473815680 45 NB :=
  (chkN_sound [] sk_nil 2 131408454037 62582473815680 45 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 5650563523591 2691046391953920 45 NB :=
  (chkN_sound [] sk_nil 2 5650563523591 2691046391953920 45 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 1806539 858224640 49 NB :=
  (chkN_sound [] sk_nil 2 1806539 858224640 49 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 84907333 40354437760 49 NB :=
  (chkN_sound [] sk_nil 2 84907333 40354437760 49 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 187560298597 89143811236480 49 NB :=
  (chkN_sound [] sk_nil 2 187560298597 89143811236480 49 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 414320699600773 196918679879608960 49 NB :=
  (chkN_sound [] sk_nil 2 414320699600773 196918679879608960 49 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 107969533 51189523840 55 NB :=
  (chkN_sound [] sk_nil 2 107969533 51189523840 55 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 303286418197 143792337969280 55 NB :=
  (chkN_sound [] sk_nil 2 303286418197 143792337969280 55 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 851931548715373 403912678321210240 55 NB :=
  (chkN_sound [] sk_nil 2 851931548715373 403912678321210240 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near24 : Good 3 38437 17879680 21 NB :=
  (good_split (chkN_sound [(2, 884051, 429112320, 25), (2, 937439993, 451640716800, 31), (2, 27185759797, 13097598666880, 31), (2, 22863223989277, 11015081015236480, 31), (2, 1191547, 572149760, 33), (2, 36937957, 17754522240, 33), (2, 1145076667, 550408069120, 33), (2, 35497376677, 17062668022400, 33), (2, 34112978986597, 16397224541676160, 33), (2, 52620253, 25156709760, 39), (2, 72037126357, 34440215089280, 39), (2, 98618825982733, 47148655136652160, 39)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 (sk_cons near11 sk_nil)))))))))))) 3 38437 17879680 21 39 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1652791, 786705920, 45), (2, 71070013, 33846234240, 45), (2, 3056010559, 1455405952000, 45), (2, 131408454037, 62582473815680, 45), (2, 5650563523591, 2691046391953920, 45), (2, 1806539, 858224640, 49), (2, 84907333, 40354437760, 49), (2, 187560298597, 89143811236480, 49), (2, 414320699600773, 196918679879608960, 49), (2, 107969533, 51189523840, 55), (2, 303286418197, 143792337969280, 55), (2, 851931548715373, 403912678321210240, 55)] (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 sk_nil)))))))))))) 3 38437 17879680 39 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38437 17879680 55 NB (by decide +kernel) rfl (by decide))))

private theorem near25 : Good 2 22639393 10899452928 33 NB :=
  (chkN_sound [] sk_nil 2 22639393 10899452928 33 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 674450156863 325043825826720 33 NB :=
  (chkN_sound [] sk_nil 2 674450156863 325043825826720 33 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 1368705400783 656086097450784 39 NB :=
  (chkN_sound [] sk_nil 2 1368705400783 656086097450784 39 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 1227639343 586867418592 43 NB :=
  (chkN_sound [] sk_nil 2 1227639343 586867418592 43 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 2063661735583 986538436185120 43 NB :=
  (chkN_sound [] sk_nil 2 2063661735583 986538436185120 43 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 31403029 14986747776 45 NB :=
  (chkN_sound [] sk_nil 2 31403029 14986747776 45 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 58064200621 27725483385600 45 NB :=
  (chkN_sound [] sk_nil 2 58064200621 27725483385600 45 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 2496760626703 1192196126188704 45 NB :=
  (chkN_sound [] sk_nil 2 2496760626703 1192196126188704 45 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 1613239327 768752039328 49 NB :=
  (chkN_sound [] sk_nil 2 1613239327 768752039328 49 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 3563645673343 1698189604054944 49 NB :=
  (chkN_sound [] sk_nil 2 3563645673343 1698189604054944 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near35 : Good 3 730303 340607904 21 NB :=
  (good_split (chkN_sound [(2, 22639393, 10899452928, 33), (2, 674450156863, 325043825826720, 33), (2, 1368705400783, 656086097450784, 39), (2, 1227639343, 586867418592, 43), (2, 2063661735583, 986538436185120, 43), (2, 31403029, 14986747776, 45), (2, 58064200621, 27725483385600, 45), (2, 2496760626703, 1192196126188704, 45), (2, 1613239327, 768752039328, 49), (2, 3563645673343, 1698189604054944, 49)] (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 sk_nil)))))))))) 3 730303 340607904 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 730303 340607904 49 NB (by decide +kernel) rfl (by decide)))

private theorem near36 : Good 2 338415837473 163493939481600 31 NB :=
  (chkN_sound [] sk_nil 2 338415837473 163493939481600 31 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 9814059286717 4741330717410560 31 NB :=
  (chkN_sound [] sk_nil 2 9814059286717 4741330717410560 31 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 430148467 207118213120 33 NB :=
  (chkN_sound [] sk_nil 2 430148467 207118213120 33 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 13334602477 6427137050880 33 NB :=
  (chkN_sound [] sk_nil 2 13334602477 6427137050880 33 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 413372676787 199247721021440 33 NB :=
  (chkN_sound [] sk_nil 2 413372676787 199247721021440 33 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 12814552980397 6176685824108800 33 NB :=
  (chkN_sound [] sk_nil 2 12814552980397 6176685824108800 33 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 26005402614877 12467357862319360 39 NB :=
  (chkN_sound [] sk_nil 2 26005402614877 12467357862319360 39 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 568906037 271842654720 43 NB :=
  (chkN_sound [] sk_nil 2 568906037 271842654720 43 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 23325147517 11152021287680 43 NB :=
  (chkN_sound [] sk_nil 2 23325147517 11152021287680 43 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 956331048197 457239345239040 43 NB :=
  (chkN_sound [] sk_nil 2 956331048197 457239345239040 43 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 39209572976077 18746819627244800 43 NB :=
  (chkN_sound [] sk_nil 2 39209572976077 18746819627244800 43 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 30651547213 14608306469120 49 NB :=
  (chkN_sound [] sk_nil 2 30651547213 14608306469120 49 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 38977001413 18530607630080 55 NB :=
  (chkN_sound [] sk_nil 2 38977001413 18530607630080 55 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 109486396969117 52052826344879360 55 NB :=
  (chkN_sound [] sk_nil 2 109486396969117 52052826344879360 55 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 818669663 388346649600 61 NB :=
  (chkN_sound [] sk_nil 2 818669663 388346649600 61 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 48301510117 22918924770560 61 NB :=
  (chkN_sound [] sk_nil 2 48301510117 22918924770560 61 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 2849789096903 1352223033907200 61 NB :=
  (chkN_sound [] sk_nil 2 2849789096903 1352223033907200 61 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 168137556717277 79781165472968960 61 NB :=
  (chkN_sound [] sk_nil 2 168137556717277 79781165472968960 61 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 846421177 401291537920 63 NB :=
  (chkN_sound [] sk_nil 2 846421177 401291537920 63 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 51631691797 24485256257280 63 NB :=
  (chkN_sound [] sk_nil 2 51631691797 24485256257280 63 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 3149533199617 1493607104138240 63 NB :=
  (chkN_sound [] sk_nil 2 3149533199617 1493607104138240 63 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 192121525176637 91110039824876800 63 NB :=
  (chkN_sound [] sk_nil 2 192121525176637 91110039824876800 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near58 : Good 3 13875757 6472444160 21 NB :=
  (good_split (chkN_sound [(2, 338415837473, 163493939481600, 31), (2, 9814059286717, 4741330717410560, 31), (2, 430148467, 207118213120, 33), (2, 13334602477, 6427137050880, 33), (2, 413372676787, 199247721021440, 33), (2, 12814552980397, 6176685824108800, 33), (2, 26005402614877, 12467357862319360, 39), (2, 568906037, 271842654720, 43), (2, 23325147517, 11152021287680, 43), (2, 956331048197, 457239345239040, 43), (2, 39209572976077, 18746819627244800, 43)] (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 sk_nil))))))))))) 3 13875757 6472444160 21 43 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 30651547213, 14608306469120, 49), (2, 38977001413, 18530607630080, 55), (2, 109486396969117, 52052826344879360, 55), (2, 818669663, 388346649600, 61), (2, 48301510117, 22918924770560, 61), (2, 2849789096903, 1352223033907200, 61), (2, 168137556717277, 79781165472968960, 61), (2, 846421177, 401291537920, 63), (2, 51631691797, 24485256257280, 63), (2, 3149533199617, 1493607104138240, 63), (2, 192121525176637, 91110039824876800, 63)] (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 sk_nil))))))))))) 3 13875757 6472444160 43 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13875757 6472444160 63 NB (by decide +kernel) rfl (by decide))))

private theorem near59 : Good 2 186467126447623 90085938510733984 31 NB :=
  (chkN_sound [] sk_nil 2 186467126447623 90085938510733984 31 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 8172820873 3935274656768 33 NB :=
  (chkN_sound [] sk_nil 2 8172820873 3935274656768 33 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 253357447063 122116491692832 33 NB :=
  (chkN_sound [] sk_nil 2 253357447063 122116491692832 33 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 7854080858953 3785734219810816 33 NB :=
  (chkN_sound [] sk_nil 2 7854080858953 3785734219810816 33 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 243476506627543 117357883791468320 33 NB :=
  (chkN_sound [] sk_nil 2 243476506627543 117357883791468320 33 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 360922315327 173029107564768 39 NB :=
  (chkN_sound [] sk_nil 2 360922315327 173029107564768 39 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 494102649682663 236881521394822304 39 NB :=
  (chkN_sound [] sk_nil 2 494102649682663 236881521394822304 39 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 10809214703 5165047987008 43 NB :=
  (chkN_sound [] sk_nil 2 10809214703 5165047987008 43 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 443177802823 211889944800352 43 NB :=
  (chkN_sound [] sk_nil 2 443177802823 211889944800352 43 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 18170289915743 8687610714147456 43 NB :=
  (chkN_sound [] sk_nil 2 18170289915743 8687610714147456 43 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 744981886545463 356192162257378720 43 NB :=
  (chkN_sound [] sk_nil 2 744981886545463 356192162257378720 43 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 54145992841157 25692424415374080 61 NB :=
  (chkN_sound [] sk_nil 2 54145992841157 25692424415374080 61 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 16082002363 7624594647488 63 NB :=
  (chkN_sound [] sk_nil 2 16082002363 7624594647488 63 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 981002144143 465223250829792 63 NB :=
  (chkN_sound [] sk_nil 2 981002144143 465223250829792 63 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 59841130792723 28378741277950336 63 NB :=
  (chkN_sound [] sk_nil 2 59841130792723 28378741277950336 63 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 1183477190287 560407706590368 69 NB :=
  (chkN_sound [] sk_nil 2 1183477190287 560407706590368 69 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 1329006129703 628783103751712 73 NB :=
  (chkN_sound [] sk_nil 2 1329006129703 628783103751712 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near76 : Good 3 263639383 122977333024 21 NB :=
  (good_split (chkN_sound [(2, 186467126447623, 90085938510733984, 31), (2, 8172820873, 3935274656768, 33), (2, 253357447063, 122116491692832, 33), (2, 7854080858953, 3785734219810816, 33), (2, 243476506627543, 117357883791468320, 33), (2, 360922315327, 173029107564768, 39), (2, 494102649682663, 236881521394822304, 39), (2, 10809214703, 5165047987008, 43), (2, 443177802823, 211889944800352, 43), (2, 18170289915743, 8687610714147456, 43), (2, 744981886545463, 356192162257378720, 43)] (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 sk_nil))))))))))) 3 263639383 122977333024 21 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 54145992841157, 25692424415374080, 61), (2, 16082002363, 7624594647488, 63), (2, 981002144143, 465223250829792, 63), (2, 59841130792723, 28378741277950336, 63), (2, 1183477190287, 560407706590368, 69), (2, 1329006129703, 628783103751712, 73)] (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 sk_nil)))))) 3 263639383 122977333024 43 NB (by decide +kernel) rfl (by decide)))

private theorem near77 : Good 2 17436845152237 8273795154119040 61 NB :=
  (chkN_sound [] sk_nil 2 17436845152237 8273795154119040 61 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 305558044897 144867353729280 63 NB :=
  (chkN_sound [] sk_nil 2 305558044897 144867353729280 63 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 25251116464357 11946883542222720 73 NB :=
  (chkN_sound [] sk_nil 2 25251116464357 11946883542222720 73 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 3 5009148277 2336570221440 21 NB :=
  (chkN_sound [(2, 17436845152237, 8273795154119040, 61), (2, 305558044897, 144867353729280, 63), (2, 25251116464357, 11946883542222720, 73)] (sk_cons near77 (sk_cons near78 (sk_cons near79 sk_nil))) 3 5009148277 2336570221440 21 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 159987186819103 76492300879615712 43 NB :=
  (chkN_sound [] sk_nil 2 159987186819103 76492300879615712 43 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 4092474142309 1953372744459136 45 NB :=
  (chkN_sound [] sk_nil 2 4092474142309 1953372744459136 45 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 175976388119287 84039422846844192 45 NB :=
  (chkN_sound [] sk_nil 2 175976388119287 84039422846844192 45 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 4473169411361 2130952084864512 49 NB :=
  (chkN_sound [] sk_nil 2 4473169411361 2130952084864512 49 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 210238962333967 100199142823733408 49 NB :=
  (chkN_sound [] sk_nil 2 210238962333967 100199142823733408 49 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 267343252691767 127102412895147872 55 NB :=
  (chkN_sound [] sk_nil 2 267343252691767 127102412895147872 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near87 : Good 3 95173817263 44394835101344 21 NB :=
  (good_split (chkN_sound [(2, 159987186819103, 76492300879615712, 43), (2, 4092474142309, 1953372744459136, 45), (2, 175976388119287, 84039422846844192, 45), (2, 4473169411361, 2130952084864512, 49), (2, 210238962333967, 100199142823733408, 49), (2, 267343252691767, 127102412895147872, 55)] (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 sk_nil)))))) 3 95173817263 44394835101344 21 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 95173817263 44394835101344 57 NB (by decide +kernel) rfl (by decide)))

private theorem near88 : Good 2 42970508609 20475201626880 33 NB :=
  (chkN_sound [] sk_nil 2 42970508609 20475201626880 33 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 1721573 815313408 39 NB :=
  (chkN_sound [] sk_nil 2 1721573 815313408 39 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 2356833437 1116979368960 39 NB :=
  (chkN_sound [] sk_nil 2 2356833437 1116979368960 39 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 87202837169 41328258107136 39 NB :=
  (chkN_sound [] sk_nil 2 87202837169 41328258107136 39 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 119380684084361 56578386163982592 39 NB :=
  (chkN_sound [] sk_nil 2 119380684084361 56578386163982592 39 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 78215249 36968026368 43 NB :=
  (chkN_sound [] sk_nil 2 78215249 36968026368 43 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 131479833569 62144153460480 43 NB :=
  (chkN_sound [] sk_nil 2 131479833569 62144153460480 43 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 2000747 944047104 45 NB :=
  (chkN_sound [] sk_nil 2 2000747 944047104 45 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 3699381203 1746487142400 45 NB :=
  (chkN_sound [] sk_nil 2 3699381203 1746487142400 45 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 159073391729 75098968578816 45 NB :=
  (chkN_sound [] sk_nil 2 159073391729 75098968578816 45 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 294126701306921 138857993846277888 45 NB :=
  (chkN_sound [] sk_nil 2 294126701306921 138857993846277888 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near99 : Good 3 46529 21455616 25 NB :=
  (good_split (chkN_sound [(2, 42970508609, 20475201626880, 33), (2, 1721573, 815313408, 39), (2, 2356833437, 1116979368960, 39), (2, 87202837169, 41328258107136, 39), (2, 119380684084361, 56578386163982592, 39), (2, 78215249, 36968026368, 43), (2, 131479833569, 62144153460480, 43), (2, 2000747, 944047104, 45), (2, 3699381203, 1746487142400, 45), (2, 159073391729, 75098968578816, 45), (2, 294126701306921, 138857993846277888, 45)] (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 sk_nil))))))))))) 3 46529 21455616 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 46529 21455616 45 NB (by decide +kernel) rfl (by decide)))

private theorem near100 : Good 2 33175177 15819940864 33 NB :=
  (chkN_sound [] sk_nil 2 33175177 15819940864 33 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 1028430487 490912539936 33 NB :=
  (chkN_sound [] sk_nil 2 1028430487 490912539936 33 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 31881345097 15218783111168 33 NB :=
  (chkN_sound [] sk_nil 2 31881345097 15218783111168 33 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 988321698007 471782770819360 33 NB :=
  (chkN_sound [] sk_nil 2 988321698007 471782770819360 33 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 39596179 18786179776 39 NB :=
  (chkN_sound [] sk_nil 2 39596179 18786179776 39 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 1465058623 695583024864 39 NB :=
  (chkN_sound [] sk_nil 2 1465058623 695583024864 39 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 54207169051 25737066293120 39 NB :=
  (chkN_sound [] sk_nil 2 54207169051 25737066293120 39 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 2005665254887 952271947218592 39 NB :=
  (chkN_sound [] sk_nil 2 2005665254887 952271947218592 39 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 74209614430819 35234062541461056 39 NB :=
  (chkN_sound [] sk_nil 2 74209614430819 35234062541461056 39 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 43876847 20763672384 43 NB :=
  (chkN_sound [] sk_nil 2 43876847 20763672384 43 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 1798950727 851804940896 43 NB :=
  (chkN_sound [] sk_nil 2 1798950727 851804940896 43 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 73756979807 34924496949888 43 NB :=
  (chkN_sound [] sk_nil 2 73756979807 34924496949888 43 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 3024036172087 1431904869318560 43 NB :=
  (chkN_sound [] sk_nil 2 3024036172087 1431904869318560 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near113 : Good 3 1070167 494373152 25 NB :=
  (good_split (chkN_sound [(2, 33175177, 15819940864, 33), (2, 1028430487, 490912539936, 33), (2, 31881345097, 15218783111168, 33), (2, 988321698007, 471782770819360, 33), (2, 39596179, 18786179776, 39), (2, 1465058623, 695583024864, 39), (2, 54207169051, 25737066293120, 39), (2, 2005665254887, 952271947218592, 39), (2, 74209614430819, 35234062541461056, 39), (2, 43876847, 20763672384, 43), (2, 1798950727, 851804940896, 43), (2, 73756979807, 34924496949888, 43), (2, 3024036172087, 1431904869318560, 43)] (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 sk_nil))))))))))))) 3 1070167 494373152 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1070167 494373152 43 NB (by decide +kernel) rfl (by decide)))

private theorem near114 : Good 2 41375866721 19593053975040 43 NB :=
  (chkN_sound [] sk_nil 2 41375866721 19593053975040 43 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 1058395163 500344965120 45 NB :=
  (chkN_sound [] sk_nil 2 1058395163 500344965120 45 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 1956972656387 925638185472000 45 NB :=
  (chkN_sound [] sk_nil 2 1956972656387 925638185472000 45 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 84149824224641 39802453346772480 45 NB :=
  (chkN_sound [] sk_nil 2 84149824224641 39802453346772480 45 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 54371974769 25665422415360 49 NB :=
  (chkN_sound [] sk_nil 2 54371974769 25665422415360 49 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 120107692264721 56695463946401280 49 NB :=
  (chkN_sound [] sk_nil 2 120107692264721 56695463946401280 49 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 3 24613841 11371476480 25 NB :=
  (chkN_sound [(2, 41375866721, 19593053975040, 43), (2, 1058395163, 500344965120, 45), (2, 1956972656387, 925638185472000, 45), (2, 84149824224641, 39802453346772480, 45), (2, 54371974769, 25665422415360, 49), (2, 120107692264721, 56695463946401280, 49)] (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 sk_nil)))))) 3 24613841 11371476480 25 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 522822178245703 249593560965068320 33 NB :=
  (chkN_sound [] sk_nil 2 522822178245703 249593560965068320 33 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 20946378691 9938704414912 39 NB :=
  (chkN_sound [] sk_nil 2 20946378691 9938704414912 39 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 775016011567 367993608204768 39 NB :=
  (chkN_sound [] sk_nil 2 775016011567 367993608204768 39 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 28675592427979 13616025048429440 39 NB :=
  (chkN_sound [] sk_nil 2 28675592427979 13616025048429440 39 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 1060996919835223 503793188336742304 39 NB :=
  (chkN_sound [] sk_nil 2 1060996919835223 503793188336742304 39 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 23210852063 10984883827008 43 NB :=
  (chkN_sound [] sk_nil 2 23210852063 10984883827008 43 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 951644934583 450641781760352 43 NB :=
  (chkN_sound [] sk_nil 2 951644934583 450641781760352 43 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 39017442317903 18476574597027456 43 NB :=
  (chkN_sound [] sk_nil 2 39017442317903 18476574597027456 43 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 1599715135034023 757539820022978720 43 NB :=
  (chkN_sound [] sk_nil 2 1599715135034023 757539820022978720 43 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 24343088749 11507973533056 45 NB :=
  (chkN_sound [] sk_nil 2 24343088749 11507973533056 45 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 1046752816207 495104406774432 45 NB :=
  (chkN_sound [] sk_nil 2 1046752816207 495104406774432 45 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 45010371096901 21289751036153600 45 NB :=
  (chkN_sound [] sk_nil 2 45010371096901 21289751036153600 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near133 : Good 3 566118343 261544853024 25 NB :=
  (good_split (chkN_sound [(2, 522822178245703, 249593560965068320, 33), (2, 20946378691, 9938704414912, 39), (2, 775016011567, 367993608204768, 39), (2, 28675592427979, 13616025048429440, 39), (2, 1060996919835223, 503793188336742304, 39), (2, 23210852063, 10984883827008, 43), (2, 951644934583, 450641781760352, 43), (2, 39017442317903, 18476574597027456, 43), (2, 1599715135034023, 757539820022978720, 43), (2, 24343088749, 11507973533056, 45), (2, 1046752816207, 495104406774432, 45), (2, 45010371096901, 21289751036153600, 45)] (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 sk_nil)))))))))))) 3 566118343 261544853024 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 566118343 261544853024 45 NB (by decide +kernel) rfl (by decide)))

private theorem near134 : Good 3 299476603447 138357248705312 25 NB :=
  (chkN_sound [] sk_nil 3 299476603447 138357248705312 25 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 3 58667 26819520 31 NB :=
  (chkN_sound [] sk_nil 3 58667 26819520 31 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 86178126979 40537042931840 39 NB :=
  (chkN_sound [] sk_nil 2 86178126979 40537042931840 39 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 69755063 32703722688 43 NB :=
  (chkN_sound [] sk_nil 2 69755063 32703722688 43 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 2859957583 1341631290272 43 NB :=
  (chkN_sound [] sk_nil 2 2859957583 1341631290272 43 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 4807588697023 2255314902669920 43 NB :=
  (chkN_sound [] sk_nil 2 4807588697023 2255314902669920 43 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 73157749 34261042816 45 NB :=
  (chkN_sound [] sk_nil 2 73157749 34261042816 45 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 3145783207 1474003501152 45 NB :=
  (chkN_sound [] sk_nil 2 3145783207 1474003501152 45 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 135268677901 63382929209600 45 NB :=
  (chkN_sound [] sk_nil 2 135268677901 63382929209600 45 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 5816553149743 2725466734672864 45 NB :=
  (chkN_sound [] sk_nil 2 5816553149743 2725466734672864 45 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 250111785438949 117195070369593216 45 NB :=
  (chkN_sound [] sk_nil 2 250111785438949 117195070369593216 45 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 79963121 37375683072 49 NB :=
  (chkN_sound [] sk_nil 2 79963121 37375683072 49 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 3758266687 1757435764448 49 NB :=
  (chkN_sound [] sk_nil 2 3758266687 1757435764448 49 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 8302011111583 3882212979348704 49 NB :=
  (chkN_sound [] sk_nil 2 8302011111583 3882212979348704 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near148 : Good 3 1701343 778660064 31 NB :=
  (good_split (chkN_sound [(2, 86178126979, 40537042931840, 39), (2, 69755063, 32703722688, 43), (2, 2859957583, 1341631290272, 43), (2, 4807588697023, 2255314902669920, 43), (2, 73157749, 34261042816, 45), (2, 3145783207, 1474003501152, 45), (2, 135268677901, 63382929209600, 45), (2, 5816553149743, 2725466734672864, 45), (2, 250111785438949, 117195070369593216, 45), (2, 79963121, 37375683072, 49), (2, 3758266687, 1757435764448, 49), (2, 8302011111583, 3882212979348704, 49)] (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 sk_nil)))))))))))) 3 1701343 778660064 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1701343 778660064 49 NB (by decide +kernel) rfl (by decide)))

private theorem near149 : Good 3 49338947 22582035840 31 NB :=
  (chkN_sound [] sk_nil 3 49338947 22582035840 31 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 3 1430829463 654879933344 31 NB :=
  (chkN_sound [] sk_nil 3 1430829463 654879933344 31 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 3 62713 28607488 33 NB :=
  (chkN_sound [] sk_nil 3 62713 28607488 33 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 3 57916772473 26447136328704 33 NB :=
  (chkN_sound [] sk_nil 3 57916772473 26447136328704 33 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 3 1795419946663 819861227083808 33 NB :=
  (chkN_sound [] sk_nil 3 1795419946663 819861227083808 33 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 3 55658018346553 25415698040492032 33 NB :=
  (chkN_sound [] sk_nil 3 55658018346553 25415698040492032 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near155 : Good 4 2023 893984 19 NB :=
  (good_split (chkN_sound [(3, 38437, 17879680, 21), (3, 730303, 340607904, 21), (3, 13875757, 6472444160, 21), (3, 263639383, 122977333024, 21), (3, 5009148277, 2336570221440, 21), (3, 95173817263, 44394835101344, 21), (3, 46529, 21455616, 25), (3, 1070167, 494373152, 25), (3, 24613841, 11371476480, 25), (3, 566118343, 261544853024, 25), (3, 299476603447, 138357248705312, 25)] (sk_cons near24 (sk_cons near35 (sk_cons near58 (sk_cons near76 (sk_cons near80 (sk_cons near87 (sk_cons near99 (sk_cons near113 (sk_cons near120 (sk_cons near133 (sk_cons near134 sk_nil))))))))))) 4 2023 893984 19 25 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 58667, 26819520, 31), (3, 1701343, 778660064, 31), (3, 49338947, 22582035840, 31), (3, 1430829463, 654879933344, 31), (3, 62713, 28607488, 33), (3, 57916772473, 26447136328704, 33), (3, 1795419946663, 819861227083808, 33), (3, 55658018346553, 25415698040492032, 33)] (sk_cons near135 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 sk_nil)))))))) 4 2023 893984 25 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2023 893984 33 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near156 : Good 2 255490739 124038620160 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 255490739 124038620160 25 1219 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 255490739 124038620160 1219 1785 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 255490739 124038620160 1785 NB (by decide +kernel) rfl (by decide))))

private theorem near157 : Good 2 7856684581333 3785973952109440 31 NB :=
  (chkN_sound [] sk_nil 2 7856684581333 3785973952109440 31 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 344357083 165384826880 33 NB :=
  (chkN_sound [] sk_nil 2 344357083 165384826880 33 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 10675069573 5132097909120 33 NB :=
  (chkN_sound [] sk_nil 2 10675069573 5132097909120 33 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 330927156763 159100203458560 33 NB :=
  (chkN_sound [] sk_nil 2 330927156763 159100203458560 33 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 10258741859653 4932111475491200 33 NB :=
  (chkN_sound [] sk_nil 2 10258741859653 4932111475491200 33 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 15207253117 7271764106880 39 NB :=
  (chkN_sound [] sk_nil 2 15207253117 7271764106880 39 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 20818729517173 9955241456800640 39 NB :=
  (chkN_sound [] sk_nil 2 20818729517173 9955241456800640 39 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 455440013 217067585280 43 NB :=
  (chkN_sound [] sk_nil 2 455440013 217067585280 43 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 18673040533 8904939272320 43 NB :=
  (chkN_sound [] sk_nil 2 18673040533 8904939272320 43 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 765594661853 365107678440960 43 NB :=
  (chkN_sound [] sk_nil 2 765594661853 365107678440960 43 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 31389381135973 14969419984355200 43 NB :=
  (chkN_sound [] sk_nil 2 31389381135973 14969419984355200 43 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 31203195037 14796773729920 55 NB :=
  (chkN_sound [] sk_nil 2 31203195037 14796773729920 55 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 655389287 310096550400 61 NB :=
  (chkN_sound [] sk_nil 2 655389287 310096550400 61 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 38667967933 18300864749440 61 NB :=
  (chkN_sound [] sk_nil 2 38667967933 18300864749440 61 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 134603196374773 63705620289351040 61 NB :=
  (chkN_sound [] sk_nil 2 134603196374773 63705620289351040 61 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 677605873 320433102080 63 NB :=
  (chkN_sound [] sk_nil 2 677605873 320433102080 63 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 41333958253 19551587502720 63 NB :=
  (chkN_sound [] sk_nil 2 41333958253 19551587502720 63 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 2521371453433 1192652005941760 63 NB :=
  (chkN_sound [] sk_nil 2 2521371453433 1192652005941760 63 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 153803658659413 72751777530723200 63 NB :=
  (chkN_sound [] sk_nil 2 153803658659413 72751777530723200 63 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 49865127277 23551833002880 69 NB :=
  (chkN_sound [] sk_nil 2 49865127277 23551833002880 69 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 223844556346453 105724529792685440 69 NB :=
  (chkN_sound [] sk_nil 2 223844556346453 105724529792685440 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near178 : Good 3 11108293 5168275840 21 NB :=
  (good_split (chkN_sound [(2, 255490739, 124038620160, 25), (2, 7856684581333, 3785973952109440, 31), (2, 344357083, 165384826880, 33), (2, 10675069573, 5132097909120, 33), (2, 330927156763, 159100203458560, 33), (2, 10258741859653, 4932111475491200, 33), (2, 15207253117, 7271764106880, 39), (2, 20818729517173, 9955241456800640, 39), (2, 455440013, 217067585280, 43), (2, 18673040533, 8904939272320, 43), (2, 765594661853, 365107678440960, 43), (2, 31389381135973, 14969419984355200, 43)] (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 sk_nil)))))))))))) 3 11108293 5168275840 21 43 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 31203195037, 14796773729920, 55), (2, 655389287, 310096550400, 61), (2, 38667967933, 18300864749440, 61), (2, 134603196374773, 63705620289351040, 61), (2, 677605873, 320433102080, 63), (2, 41333958253, 19551587502720, 63), (2, 2521371453433, 1192652005941760, 63), (2, 153803658659413, 72751777530723200, 63), (2, 49865127277, 23551833002880, 69), (2, 223844556346453, 105724529792685440, 69)] (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 sk_nil)))))))))) 3 11108293 5168275840 43 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11108293 5168275840 69 NB (by decide +kernel) rfl (by decide))))

private theorem near179 : Good 2 354787770127 169639093137696 43 NB :=
  (chkN_sound [] sk_nil 2 354787770127 169639093137696 43 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 596398241583487 285167450701966560 43 NB :=
  (chkN_sound [] sk_nil 2 596398241583487 285167450701966560 43 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 9075475381 4332048809088 45 NB :=
  (chkN_sound [] sk_nil 2 9075475381 4332048809088 45 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 16780553979469 8014290296812800 45 NB :=
  (chkN_sound [] sk_nil 2 16780553979469 8014290296812800 45 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 721563821117167 344614581218605152 45 NB :=
  (chkN_sound [] sk_nil 2 721563821117167 344614581218605152 45 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 466226165503 222214412775264 49 NB :=
  (chkN_sound [] sk_nil 2 466226165503 222214412775264 49 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 592860705703 281878539554976 55 NB :=
  (chkN_sound [] sk_nil 2 592860705703 281878539554976 55 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 734691390727 348631473476832 61 NB :=
  (chkN_sound [] sk_nil 2 734691390727 348631473476832 61 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 12874511587 6104250594624 63 NB :=
  (chkN_sound [] sk_nil 2 12874511587 6104250594624 63 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 47906057615227 22720020713190528 63 NB :=
  (chkN_sound [] sk_nil 2 47906057615227 22720020713190528 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near189 : Good 3 211057567 98455654752 21 NB :=
  (good_split (chkN_sound [(2, 354787770127, 169639093137696, 43), (2, 596398241583487, 285167450701966560, 43), (2, 9075475381, 4332048809088, 45), (2, 16780553979469, 8014290296812800, 45), (2, 721563821117167, 344614581218605152, 45), (2, 466226165503, 222214412775264, 49), (2, 592860705703, 281878539554976, 55), (2, 734691390727, 348631473476832, 61), (2, 12874511587, 6104250594624, 63), (2, 47906057615227, 22720020713190528, 63)] (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 sk_nil)))))))))) 3 211057567 98455654752 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 211057567 98455654752 63 NB (by decide +kernel) rfl (by decide)))

private theorem near190 : Good 2 124312906963 59869307330560 33 NB :=
  (chkN_sound [] sk_nil 2 124312906963 59869307330560 33 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 119464703591443 57594273651998720 33 NB :=
  (chkN_sound [] sk_nil 2 119464703591443 57594273651998720 33 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 5489818375237 2632378606690560 39 NB :=
  (chkN_sound [] sk_nil 2 5489818375237 2632378606690560 39 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 164413844693 78578465871360 43 NB :=
  (chkN_sound [] sk_nil 2 164413844693 78578465871360 43 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 6740967632413 3223588016579840 43 NB :=
  (chkN_sound [] sk_nil 2 6740967632413 3223588016579840 43 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 276379672928933 132168979595627520 43 NB :=
  (chkN_sound [] sk_nil 2 276379672928933 132168979595627520 43 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 172434032239 82320297579520 45 NB :=
  (chkN_sound [] sk_nil 2 172434032239 82320297579520 45 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 7414663386277 3541643711773440 45 NB :=
  (chkN_sound [] sk_nil 2 7414663386277 3541643711773440 45 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 318830525609911 152292550522112000 45 NB :=
  (chkN_sound [] sk_nil 2 318830525609911 152292550522112000 45 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 188474407331 89803960995840 49 NB :=
  (chkN_sound [] sk_nil 2 188474407331 89803960995840 49 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 8858297144557 4222657082658560 49 NB :=
  (chkN_sound [] sk_nil 2 8858297144557 4222657082658560 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near201 : Good 3 4010093773 1870915854080 21 NB :=
  (good_split (chkN_sound [(2, 124312906963, 59869307330560, 33), (2, 119464703591443, 57594273651998720, 33), (2, 5489818375237, 2632378606690560, 39), (2, 164413844693, 78578465871360, 43), (2, 6740967632413, 3223588016579840, 43), (2, 276379672928933, 132168979595627520, 43), (2, 172434032239, 82320297579520, 45), (2, 7414663386277, 3541643711773440, 45), (2, 318830525609911, 152292550522112000, 45), (2, 188474407331, 89803960995840, 49), (2, 8858297144557, 4222657082658560, 49)] (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 sk_nil))))))))))) 3 4010093773 1870915854080 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4010093773 1870915854080 49 NB (by decide +kernel) rfl (by decide)))

private theorem near202 : Good 2 3123863049167 1493001704935104 43 NB :=
  (chkN_sound [] sk_nil 2 3123863049167 1493001704935104 43 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 128078385015847 61248617561980576 43 NB :=
  (chkN_sound [] sk_nil 2 128078385015847 61248617561980576 43 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 3276246612541 1564097024217728 45 NB :=
  (chkN_sound [] sk_nil 2 3276246612541 1564097024217728 45 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 140878604339263 67291719701003616 45 NB :=
  (chkN_sound [] sk_nil 2 140878604339263 67291719701003616 45 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 3581013739289 1706287662782976 49 NB :=
  (chkN_sound [] sk_nil 2 3581013739289 1706287662782976 49 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 168307645746583 80231067810441184 49 NB :=
  (chkN_sound [] sk_nil 2 168307645746583 80231067810441184 49 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 214022714758783 101772949553076256 55 NB :=
  (chkN_sound [] sk_nil 2 214022714758783 101772949553076256 55 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 4495315119533 2132859578478720 61 NB :=
  (chkN_sound [] sk_nil 2 4495315119533 2132859578478720 61 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 265223592052447 125874262789885792 61 NB :=
  (chkN_sound [] sk_nil 2 265223592052447 125874262789885792 61 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 4647698682907 2203954897761344 63 NB :=
  (chkN_sound [] sk_nil 2 4647698682907 2203954897761344 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near212 : Good 3 76191781687 35547659641312 21 NB :=
  (good_split (chkN_sound [(2, 3123863049167, 1493001704935104, 43), (2, 128078385015847, 61248617561980576, 43), (2, 3276246612541, 1564097024217728, 45), (2, 140878604339263, 67291719701003616, 45), (2, 3581013739289, 1706287662782976, 49), (2, 168307645746583, 80231067810441184, 49), (2, 214022714758783, 101772949553076256, 55), (2, 4495315119533, 2132859578478720, 61), (2, 265223592052447, 125874262789885792, 61), (2, 4647698682907, 2203954897761344, 63)] (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 sk_nil)))))))))) 3 76191781687 35547659641312 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 76191781687 35547659641312 63 NB (by decide +kernel) rfl (by decide)))

private theorem near213 : Good 2 37997671901441 17963303981226240 43 NB :=
  (chkN_sound [] sk_nil 2 37997671901441 17963303981226240 43 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 578215883 272884964352 45 NB :=
  (chkN_sound [] sk_nil 2 578215883 272884964352 45 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 1069121167667 504837184051200 45 NB :=
  (chkN_sound [] sk_nil 2 1069121167667 504837184051200 45 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 45972210209681 21708005116132608 45 NB :=
  (chkN_sound [] sk_nil 2 45972210209681 21708005116132608 45 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 29704160129 13997758285056 49 NB :=
  (chkN_sound [] sk_nil 2 29704160129 13997758285056 49 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 65616489724961 30921345744377088 49 NB :=
  (chkN_sound [] sk_nil 2 65616489724961 30921345744377088 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near219 : Good 3 13446881 6201931008 25 NB :=
  (good_split (chkN_sound [(2, 37997671901441, 17963303981226240, 43), (2, 578215883, 272884964352, 45), (2, 1069121167667, 504837184051200, 45), (2, 45972210209681, 21708005116132608, 45), (2, 29704160129, 13997758285056, 49), (2, 65616489724961, 30921345744377088, 49)] (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 sk_nil)))))) 3 13446881 6201931008 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13446881 6201931008 49 NB (by decide +kernel) rfl (by decide)))

private theorem near220 : Good 2 285624970724023 136372882297331680 33 NB :=
  (chkN_sound [] sk_nil 2 285624970724023 136372882297331680 33 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 11443295731 5430307425088 39 NB :=
  (chkN_sound [] sk_nil 2 11443295731 5430307425088 39 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 423401942047 201064277555232 39 NB :=
  (chkN_sound [] sk_nil 2 423401942047 201064277555232 39 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 15665871855739 7439521172370560 39 NB :=
  (chkN_sound [] sk_nil 2 15665871855739 7439521172370560 39 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 579637258662343 275262426280537696 39 NB :=
  (chkN_sound [] sk_nil 2 579637258662343 275262426280537696 39 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 12680408783 6001918732992 43 NB :=
  (chkN_sound [] sk_nil 2 12680408783 6001918732992 43 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 519896760103 246221570879648 43 NB :=
  (chkN_sound [] sk_nil 2 519896760103 246221570879648 43 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 21315767164223 10095227308892544 43 NB :=
  (chkN_sound [] sk_nil 2 21315767164223 10095227308892544 43 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 873946453733143 413904462567421280 43 NB :=
  (chkN_sound [] sk_nil 2 873946453733143 413904462567421280 43 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 13298965309 6287724386944 45 NB :=
  (chkN_sound [] sk_nil 2 13298965309 6287724386944 45 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 571855508287 270515051465568 45 NB :=
  (chkN_sound [] sk_nil 2 571855508287 270515051465568 45 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 24589786856341 11632290115846400 45 NB :=
  (chkN_sound [] sk_nil 2 24589786856341 11632290115846400 45 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 1057360834822663 500188617884222176 45 NB :=
  (chkN_sound [] sk_nil 2 1057360834822663 500188617884222176 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near233 : Good 3 309278263 142902826976 25 NB :=
  (good_split (chkN_sound [(2, 285624970724023, 136372882297331680, 33), (2, 11443295731, 5430307425088, 39), (2, 423401942047, 201064277555232, 39), (2, 15665871855739, 7439521172370560, 39), (2, 579637258662343, 275262426280537696, 39), (2, 12680408783, 6001918732992, 43), (2, 519896760103, 246221570879648, 43), (2, 21315767164223, 10095227308892544, 43), (2, 873946453733143, 413904462567421280, 43), (2, 13298965309, 6287724386944, 45), (2, 571855508287, 270515051465568, 45), (2, 24589786856341, 11632290115846400, 45), (2, 1057360834822663, 500188617884222176, 45)] (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 sk_nil))))))))))))) 3 309278263 142902826976 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 309278263 142902826976 45 NB (by decide +kernel) rfl (by decide)))

private theorem near234 : Good 3 7113400049 3287023434240 25 NB :=
  (chkN_sound [] sk_nil 3 7113400049 3287023434240 25 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 3 163608201127 75601797401312 25 NB :=
  (chkN_sound [] sk_nil 3 163608201127 75601797401312 25 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 3 16954763 7752413760 31 NB :=
  (chkN_sound [] sk_nil 3 16954763 7752413760 31 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 3 491688127 225078412832 31 NB :=
  (chkN_sound [] sk_nil 3 491688127 225078412832 31 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 3 413509714807 189298697605472 31 NB :=
  (chkN_sound [] sk_nil 3 413509714807 189298697605472 31 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 3 29614124491 13453022011520 39 NB :=
  (chkN_sound [] sk_nil 3 29614124491 13453022011520 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near240 : Good 4 584647 258413792 19 NB :=
  (good_split (chkN_sound [(3, 11108293, 5168275840, 21), (3, 211057567, 98455654752, 21), (3, 4010093773, 1870915854080, 21), (3, 76191781687, 35547659641312, 21), (3, 13446881, 6201931008, 25), (3, 309278263, 142902826976, 25), (3, 7113400049, 3287023434240, 25), (3, 163608201127, 75601797401312, 25), (3, 16954763, 7752413760, 31), (3, 491688127, 225078412832, 31), (3, 413509714807, 189298697605472, 31)] (sk_cons near178 (sk_cons near189 (sk_cons near201 (sk_cons near212 (sk_cons near219 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 sk_nil))))))))))) 4 584647 258413792 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 29614124491, 13453022011520, 39)] (sk_cons near239 sk_nil) 4 584647 258413792 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near241 : Good 2 73836823571 35847186385920 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 73836823571 35847186385920 25 1349 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 73836823571 35847186385920 1349 NB (by decide +kernel) rfl (by decide)))

private theorem near242 : Good 2 3085095106597 1483177336717440 33 NB :=
  (chkN_sound [] sk_nil 2 3085095106597 1483177336717440 33 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 95637948304507 45979991071006720 33 NB :=
  (chkN_sound [] sk_nil 2 95637948304507 45979991071006720 33 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 4394896150813 2101541301874560 39 NB :=
  (chkN_sound [] sk_nil 2 4394896150813 2101541301874560 39 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 131622163757 62732576175360 43 NB :=
  (chkN_sound [] sk_nil 2 131622163757 62732576175360 43 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 5396508714037 2573529255955840 43 NB :=
  (chkN_sound [] sk_nil 2 5396508714037 2573529255955840 43 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 138042757111 65719841707520 45 NB :=
  (chkN_sound [] sk_nil 2 138042757111 65719841707520 45 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 5935838555773 2827446826189440 45 NB :=
  (chkN_sound [] sk_nil 2 5935838555773 2827446826189440 45 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 255241057898239 121581707158912000 45 NB :=
  (chkN_sound [] sk_nil 2 255241057898239 121581707158912000 45 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 150883943819 71694372771840 49 NB :=
  (chkN_sound [] sk_nil 2 150883943819 71694372771840 49 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 7091545359493 3371129153042560 49 NB :=
  (chkN_sound [] sk_nil 2 7091545359493 3371129153042560 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near252 : Good 3 3210296677 1493632766080 21 NB :=
  (good_split (chkN_sound [(2, 73836823571, 35847186385920, 25), (2, 3085095106597, 1483177336717440, 33), (2, 95637948304507, 45979991071006720, 33), (2, 4394896150813, 2101541301874560, 39), (2, 131622163757, 62732576175360, 43), (2, 5396508714037, 2573529255955840, 43), (2, 138042757111, 65719841707520, 45), (2, 5935838555773, 2827446826189440, 45), (2, 255241057898239, 121581707158912000, 45), (2, 150883943819, 71694372771840, 49), (2, 7091545359493, 3371129153042560, 49)] (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 sk_nil))))))))))) 3 3210296677 1493632766080 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3210296677 1493632766080 49 NB (by decide +kernel) rfl (by decide)))

private theorem near253 : Good 3 60995636863 28453704193824 21 NB :=
  (chkN_sound [] sk_nil 3 60995636863 28453704193824 21 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 3 1158917100397 540695061320960 21 NB :=
  (chkN_sound [] sk_nil 3 1158917100397 540695061320960 21 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 3 3886148609 1792359319296 25 NB :=
  (chkN_sound [] sk_nil 3 3886148609 1792359319296 25 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 3 89381418007 41298945982112 25 NB :=
  (chkN_sound [] sk_nil 3 89381418007 41298945982112 25 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 3 4120838192387 1886458183559040 31 NB :=
  (chkN_sound [] sk_nil 3 4120838192387 1886458183559040 31 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 3 5237852473 2389812425728 33 NB :=
  (chkN_sound [] sk_nil 3 5237852473 2389812425728 33 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 3 162373426663 74158866835872 33 NB :=
  (chkN_sound [] sk_nil 3 162373426663 74158866835872 33 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 3 5033576226553 2298999553550336 33 NB :=
  (chkN_sound [] sk_nil 3 5033576226553 2298999553550336 33 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 3 6251630371 2837902255552 39 NB :=
  (chkN_sound [] sk_nil 3 6251630371 2837902255552 39 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 3 231310323727 105077065093728 39 NB :=
  (chkN_sound [] sk_nil 3 231310323727 105077065093728 39 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 3 8558481977899 3887926090106240 39 NB :=
  (chkN_sound [] sk_nil 3 8558481977899 3887926090106240 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near264 : Good 4 168962983 74681638304 19 NB :=
  (good_split (chkN_sound [(3, 3210296677, 1493632766080, 21), (3, 60995636863, 28453704193824, 21), (3, 1158917100397, 540695061320960, 21), (3, 3886148609, 1792359319296, 25), (3, 89381418007, 41298945982112, 25), (3, 4120838192387, 1886458183559040, 31), (3, 5237852473, 2389812425728, 33), (3, 162373426663, 74158866835872, 33), (3, 5033576226553, 2298999553550336, 33), (3, 6251630371, 2837902255552, 39), (3, 231310323727, 105077065093728, 39), (3, 8558481977899, 3887926090106240, 39)] (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 sk_nil)))))))))))) 4 168962983 74681638304 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 168962983 74681638304 39 NB (by decide +kernel) rfl (by decide)))

private theorem near265 : Good 4 48830302087 21582993522272 19 NB :=
  (chkN_sound [] sk_nil 4 48830302087 21582993522272 19 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 4 14111957303143 6237485127989024 19 NB :=
  (chkN_sound [] sk_nil 4 14111957303143 6237485127989024 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near267 : Good 2 122847680431 59632226489472 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 122847680431 59632226489472 33 1357 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 122847680431 59632226489472 1357 NB (by decide +kernel) rfl (by decide)))

private theorem near268 : Good 2 13794605663881 6598678562475636 61 NB :=
  (chkN_sound [] sk_nil 2 13794605663881 6598678562475636 61 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 241732532461 115537438823352 63 NB :=
  (chkN_sound [] sk_nil 2 241732532461 115537438823352 63 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 19976617969441 9528111688770948 73 NB :=
  (chkN_sound [] sk_nil 2 19976617969441 9528111688770948 73 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 289286473273 137899523756904 75 NB :=
  (chkN_sound [] sk_nil 2 289286473273 137899523756904 75 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 313063443679 149080566223680 81 NB :=
  (chkN_sound [] sk_nil 2 313063443679 149080566223680 81 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 27299924854489 12994234853471508 85 NB :=
  (chkN_sound [] sk_nil 2 27299924854489 12994234853471508 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near274 : Good 3 3962828401 1863507077796 25 NB :=
  (good_split (chkN_sound [(2, 122847680431, 59632226489472, 33), (2, 13794605663881, 6598678562475636, 61), (2, 241732532461, 115537438823352, 63), (2, 19976617969441, 9528111688770948, 73), (2, 289286473273, 137899523756904, 75), (2, 313063443679, 149080566223680, 81), (2, 27299924854489, 12994234853471508, 85)] (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 sk_nil))))))) 3 3962828401 1863507077796 25 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3962828401 1863507077796 89 NB (by decide +kernel) rfl (by decide)))

private theorem near275 : Good 3 2096336224129 985795397025348 25 NB :=
  (chkN_sound [] sk_nil 3 2096336224129 985795397025348 25 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 20019703081 9559122943188 43 NB :=
  (chkN_sound [] sk_nil 2 20019703081 9559122943188 43 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 33653120879161 16069118681523180 43 NB :=
  (chkN_sound [] sk_nil 2 33653120879161 16069118681523180 43 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 512104243 244109930064 45 NB :=
  (chkN_sound [] sk_nil 2 512104243 244109930064 45 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 946880745307 451603370618400 45 NB :=
  (chkN_sound [] sk_nil 2 946880745307 451603370618400 45 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 40715872048201 19418950484544156 45 NB :=
  (chkN_sound [] sk_nil 2 40715872048201 19418950484544156 45 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 26307866809 12521729821692 49 NB :=
  (chkN_sound [] sk_nil 2 26307866809 12521729821692 49 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 93970902311881 44617863769755276 55 NB :=
  (chkN_sound [] sk_nil 2 93970902311881 44617863769755276 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near283 : Good 3 11909401 5547952956 31 NB :=
  (good_split (chkN_sound [(2, 20019703081, 9559122943188, 43), (2, 33653120879161, 16069118681523180, 43), (2, 512104243, 244109930064, 45), (2, 946880745307, 451603370618400, 45), (2, 40715872048201, 19418950484544156, 45), (2, 26307866809, 12521729821692, 49), (2, 93970902311881, 44617863769755276, 55)] (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 sk_nil))))))) 3 11909401 5547952956 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11909401 5547952956 55 NB (by decide +kernel) rfl (by decide)))

private theorem near284 : Good 3 10015806241 4666019525076 31 NB :=
  (chkN_sound [] sk_nil 3 10015806241 4666019525076 31 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 969731119 460040590464 49 NB :=
  (chkN_sound [] sk_nil 2 969731119 460040590464 49 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 3 438991 203828352 33 NB :=
  (chkN_sound [(2, 969731119, 460040590464, 49)] (sk_cons near285 sk_nil) 3 438991 203828352 33 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 3 523957 242046168 39 NB :=
  (chkN_sound [] sk_nil 3 523957 242046168 39 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 3 23804641 10974882828 43 NB :=
  (chkN_sound [] sk_nil 3 23804641 10974882828 43 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 3 40015601521 18449045558580 43 NB :=
  (chkN_sound [] sk_nil 3 40015601521 18449045558580 43 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 3 608923 280263984 45 NB :=
  (chkN_sound [] sk_nil 3 608923 280263984 45 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 3 48413640961 22295006296836 45 NB :=
  (chkN_sound [] sk_nil 3 48413640961 22295006296836 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near292 : Good 4 14161 6369636 19 NB :=
  (good_split (chkN_sound [(3, 3962828401, 1863507077796, 25), (3, 2096336224129, 985795397025348, 25), (3, 11909401, 5547952956, 31), (3, 10015806241, 4666019525076, 31), (3, 438991, 203828352, 33), (3, 523957, 242046168, 39), (3, 23804641, 10974882828, 43), (3, 40015601521, 18449045558580, 43), (3, 608923, 280263984, 45), (3, 48413640961, 22295006296836, 45)] (sk_cons near274 (sk_cons near275 (sk_cons near283 (sk_cons near284 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 sk_nil)))))))))) 4 14161 6369636 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 14161 6369636 45 NB (by decide +kernel) rfl (by decide)))

private theorem near293 : Good 3 1145257407889 538662806484348 25 NB :=
  (chkN_sound [] sk_nil 3 1145257407889 538662806484348 25 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 3 3441816889 1603683691428 31 NB :=
  (chkN_sound [] sk_nil 3 3441816889 1603683691428 31 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 3 126868399 58918344576 33 NB :=
  (chkN_sound [] sk_nil 3 126868399 58918344576 33 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 3 7670058243169 3546554768985228 39 NB :=
  (chkN_sound [] sk_nil 3 7670058243169 3546554768985228 39 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 3 6879541249 3172384615764 43 NB :=
  (chkN_sound [] sk_nil 3 6879541249 3172384615764 43 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 3 11564508839569 5332855869426540 43 NB :=
  (chkN_sound [] sk_nil 3 11564508839569 5332855869426540 43 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 3 175978747 81012723792 45 NB :=
  (chkN_sound [] sk_nil 3 175978747 81012723792 45 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 3 13991542237729 6444564018851868 45 NB :=
  (chkN_sound [] sk_nil 3 13991542237729 6444564018851868 45 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 3 19970236003249 9179774517861948 49 NB :=
  (chkN_sound [] sk_nil 3 19970236003249 9179774517861948 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near302 : Good 4 4092529 1841198268 19 NB :=
  (good_split (chkN_sound [(3, 1145257407889, 538662806484348, 25), (3, 3441816889, 1603683691428, 31), (3, 126868399, 58918344576, 33), (3, 7670058243169, 3546554768985228, 39), (3, 6879541249, 3172384615764, 43), (3, 11564508839569, 5332855869426540, 43), (3, 175978747, 81012723792, 45), (3, 13991542237729, 6444564018851868, 45), (3, 19970236003249, 9179774517861948, 49)] (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 sk_nil))))))))) 4 4092529 1841198268 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4092529 1841198268 49 NB (by decide +kernel) rfl (by decide)))

private theorem near303 : Good 4 1182740881 532106672916 19 NB :=
  (chkN_sound [] sk_nil 4 1182740881 532106672916 19 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 4 341812114609 153778828846188 19 NB :=
  (chkN_sound [] sk_nil 4 341812114609 153778828846188 19 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 84161086565549 39737899216404480 33 NB :=
  (chkN_sound [] sk_nil 2 84161086565549 39737899216404480 33 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 5733058499 2692394664960 39 NB :=
  (chkN_sound [] sk_nil 2 5733058499 2692394664960 39 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 7848557085131 3685888349445120 39 NB :=
  (chkN_sound [] sk_nil 2 7848557085131 3685888349445120 39 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 5142179 2408340480 43 NB :=
  (chkN_sound [] sk_nil 2 5142179 2408340480 43 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 8644002899 4048479052800 43 NB :=
  (chkN_sound [] sk_nil 2 8644002899 4048479052800 43 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 131537 61501440 45 NB :=
  (chkN_sound [] sk_nil 2 131537 61501440 45 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 243211913 113777664000 45 NB :=
  (chkN_sound [] sk_nil 2 243211913 113777664000 45 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 10458112259 4892440949760 45 NB :=
  (chkN_sound [] sk_nil 2 10458112259 4892440949760 45 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 19337049566891 9046123377607680 45 NB :=
  (chkN_sound [] sk_nil 2 19337049566891 9046123377607680 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near314 : Good 3 3059 1397760 25 NB :=
  (good_split (chkN_sound [(2, 84161086565549, 39737899216404480, 33), (2, 5733058499, 2692394664960, 39), (2, 7848557085131, 3685888349445120, 39), (2, 5142179, 2408340480, 43), (2, 8644002899, 4048479052800, 43), (2, 131537, 61501440, 45), (2, 243211913, 113777664000, 45), (2, 10458112259, 4892440949760, 45), (2, 19337049566891, 9046123377607680, 45)] (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 sk_nil))))))))) 3 3059 1397760 25 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3059 1397760 47 NB (by decide +kernel) rfl (by decide)))

private theorem near315 : Good 2 2181067 1030615040 33 NB :=
  (chkN_sound [] sk_nil 2 2181067 1030615040 33 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 67613077 31981272960 33 NB :=
  (chkN_sound [] sk_nil 2 67613077 31981272960 33 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 2096005387 991451668480 33 NB :=
  (chkN_sound [] sk_nil 2 2096005387 991451668480 33 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 64976166997 30735033929600 33 NB :=
  (chkN_sound [] sk_nil 2 64976166997 30735033929600 33 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 1935704991007627 915627427777986560 33 NB :=
  (chkN_sound [] sk_nil 2 1935704991007627 915627427777986560 33 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 96318733 45314855040 39 NB :=
  (chkN_sound [] sk_nil 2 96318733 45314855040 39 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 131860345477 62037260405120 39 NB :=
  (chkN_sound [] sk_nil 2 131860345477 62037260405120 39 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 180516812958013 84929010718464640 39 NB :=
  (chkN_sound [] sk_nil 2 180516812958013 84929010718464640 39 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 2884637 1352682240 43 NB :=
  (chkN_sound [] sk_nil 2 2884637 1352682240 43 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 118270117 55492178560 43 NB :=
  (chkN_sound [] sk_nil 2 118270117 55492178560 43 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 4849074797 2275211527680 43 NB :=
  (chkN_sound [] sk_nil 2 4849074797 2275211527680 43 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 198812066677 93283704841600 43 NB :=
  (chkN_sound [] sk_nil 2 198812066677 93283704841600 43 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 334203084084037 156809909191411840 43 NB :=
  (chkN_sound [] sk_nil 2 334203084084037 156809909191411840 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near328 : Good 3 70357 32206720 25 NB :=
  (good_split (chkN_sound [(2, 2181067, 1030615040, 33), (2, 67613077, 31981272960, 33), (2, 2096005387, 991451668480, 33), (2, 64976166997, 30735033929600, 33), (2, 1935704991007627, 915627427777986560, 33), (2, 96318733, 45314855040, 39), (2, 131860345477, 62037260405120, 39), (2, 180516812958013, 84929010718464640, 39), (2, 2884637, 1352682240, 43), (2, 118270117, 55492178560, 43), (2, 4849074797, 2275211527680, 43), (2, 198812066677, 93283704841600, 43), (2, 334203084084037, 156809909191411840, 43)] (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 sk_nil))))))))))))) 3 70357 32206720 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 70357 32206720 43 NB (by decide +kernel) rfl (by decide)))

private theorem near329 : Good 3 1618211 740812800 25 NB :=
  (chkN_sound [] sk_nil 3 1618211 740812800 25 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 1108786849723 524520961269760 33 NB :=
  (chkN_sound [] sk_nil 2 1108786849723 524520961269760 33 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 50952609757 23973524964480 39 NB :=
  (chkN_sound [] sk_nil 2 50952609757 23973524964480 39 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 69754122757333 32820403148973440 39 NB :=
  (chkN_sound [] sk_nil 2 69754122757333 32820403148973440 39 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 1525972973 715627610880 43 NB :=
  (chkN_sound [] sk_nil 2 1525972973 715627610880 43 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 62564891893 29357770798720 43 NB :=
  (chkN_sound [] sk_nil 2 62564891893 29357770798720 43 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 2565160567613 1203685641500160 43 NB :=
  (chkN_sound [] sk_nil 2 2565160567613 1203685641500160 43 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 105171583272133 49351128340259200 43 NB :=
  (chkN_sound [] sk_nil 2 105171583272133 49351128340259200 43 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 1600410679 749705116160 45 NB :=
  (chkN_sound [] sk_nil 2 1600410679 749705116160 45 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 68817659197 32254358747520 45 NB :=
  (chkN_sound [] sk_nil 2 68817659197 32254358747520 45 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 2959159345471 1386954464896000 45 NB :=
  (chkN_sound [] sk_nil 2 2959159345471 1386954464896000 45 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 127243851855253 59639059029280640 45 NB :=
  (chkN_sound [] sk_nil 2 127243851855253 59639059029280640 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near341 : Good 3 37218853 17038752640 25 NB :=
  (good_split (chkN_sound [(2, 1108786849723, 524520961269760, 33), (2, 50952609757, 23973524964480, 39), (2, 69754122757333, 32820403148973440, 39), (2, 1525972973, 715627610880, 43), (2, 62564891893, 29357770798720, 43), (2, 2565160567613, 1203685641500160, 43), (2, 105171583272133, 49351128340259200, 43), (2, 1600410679, 749705116160, 45), (2, 68817659197, 32254358747520, 45), (2, 2959159345471, 1386954464896000, 45), (2, 127243851855253, 59639059029280640, 45)] (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 sk_nil))))))))))) 3 37218853 17038752640 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 37218853 17038752640 45 NB (by decide +kernel) rfl (by decide)))

private theorem near342 : Good 3 3857 1747200 31 NB :=
  (chkN_sound [] sk_nil 3 3857 1747200 31 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 3 111853 50727040 31 NB :=
  (chkN_sound [] sk_nil 3 111853 50727040 31 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 3 94068373 42663187840 31 NB :=
  (chkN_sound [] sk_nil 3 94068373 42663187840 31 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 3 79111501693 35879742720640 31 NB :=
  (chkN_sound [] sk_nil 3 79111501693 35879742720640 31 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 3 4123 1863680 33 NB :=
  (chkN_sound [] sk_nil 3 4123 1863680 33 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 3 3962203 1792860160 33 NB :=
  (chkN_sound [] sk_nil 3 3962203 1792860160 33 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 3 122828293 55578723200 33 NB :=
  (chkN_sound [] sk_nil 3 122828293 55578723200 33 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 3 118037989573 53411154858880 33 NB :=
  (chkN_sound [] sk_nil 3 118037989573 53411154858880 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near350 : Good 4 133 58240 21 NB :=
  (good_split (chkN_sound [(3, 3059, 1397760, 25), (3, 70357, 32206720, 25), (3, 1618211, 740812800, 25), (3, 37218853, 17038752640, 25), (3, 3857, 1747200, 31), (3, 111853, 50727040, 31), (3, 94068373, 42663187840, 31), (3, 79111501693, 35879742720640, 31), (3, 4123, 1863680, 33), (3, 3962203, 1792860160, 33), (3, 122828293, 55578723200, 33), (3, 118037989573, 53411154858880, 33)] (sk_cons near314 (sk_cons near328 (sk_cons near329 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 sk_nil)))))))))))) 4 133 58240 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 133 58240 33 NB (by decide +kernel) rfl (by decide)))

private theorem near351 : Good 3 1336783 613538016 25 NB :=
  (chkN_sound [] sk_nil 3 1336783 613538016 25 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 3 707158207 324588237792 25 NB :=
  (chkN_sound [] sk_nil 3 707158207 324588237792 25 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 4 2527 1109472 21 NB :=
  (chkN_sound [(3, 1336783, 613538016, 25), (3, 707158207, 324588237792, 25)] (sk_cons near351 (sk_cons near352 sk_nil)) 4 2527 1109472 21 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 3 1104299 505989120 25 NB :=
  (chkN_sound [] sk_nil 3 1104299 505989120 25 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 23456396285917 11126082282515200 33 NB :=
  (chkN_sound [] sk_nil 2 23456396285917 11126082282515200 33 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 34771062613 16403977524480 39 NB :=
  (chkN_sound [] sk_nil 2 34771062613 16403977524480 39 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 47601584717197 22457488266653440 39 NB :=
  (chkN_sound [] sk_nil 2 47601584717197 22457488266653440 39 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 1041353957 489670970880 43 NB :=
  (chkN_sound [] sk_nil 2 1041353957 489670970880 43 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 42695512237 20088168638720 43 NB :=
  (chkN_sound [] sk_nil 2 42695512237 20088168638720 43 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 1750516001717 823626573020160 43 NB :=
  (chkN_sound [] sk_nil 2 1750516001717 823626573020160 43 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 71771156070397 33768701152659200 43 NB :=
  (chkN_sound [] sk_nil 2 71771156070397 33768701152659200 43 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 1092151711 512988636160 45 NB :=
  (chkN_sound [] sk_nil 2 1092151711 512988636160 45 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 46962523573 22070170187520 45 NB :=
  (chkN_sound [] sk_nil 2 46962523573 22070170187520 45 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 2019388513639 949028976896000 45 NB :=
  (chkN_sound [] sk_nil 2 2019388513639 949028976896000 45 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 86833706086477 40808257665360640 45 NB :=
  (chkN_sound [] sk_nil 2 86833706086477 40808257665360640 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near366 : Good 3 25398877 11658832640 25 NB :=
  (good_split (chkN_sound [(2, 23456396285917, 11126082282515200, 33), (2, 34771062613, 16403977524480, 39), (2, 47601584717197, 22457488266653440, 39), (2, 1041353957, 489670970880, 43), (2, 42695512237, 20088168638720, 43), (2, 1750516001717, 823626573020160, 43), (2, 71771156070397, 33768701152659200, 43), (2, 1092151711, 512988636160, 45), (2, 46962523573, 22070170187520, 45), (2, 2019388513639, 949028976896000, 45), (2, 86833706086477, 40808257665360640, 45)] (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 sk_nil))))))))))) 3 25398877 11658832640 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 25398877 11658832640 45 NB (by decide +kernel) rfl (by decide)))

private theorem near367 : Good 3 584174171 268174233600 25 NB :=
  (chkN_sound [] sk_nil 3 584174171 268174233600 25 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 3 13436005933 6168028455680 25 NB :=
  (chkN_sound [] sk_nil 3 13436005933 6168028455680 25 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 3 40378933 18363188480 31 NB :=
  (chkN_sound [] sk_nil 3 40378933 18363188480 31 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 3 1488403 674652160 33 NB :=
  (chkN_sound [] sk_nil 3 1488403 674652160 33 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 3 44341013773 20119497798400 33 NB :=
  (chkN_sound [] sk_nil 3 44341013773 20119497798400 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near372 : Good 4 48013 21082880 21 NB :=
  (good_split (chkN_sound [(3, 1104299, 505989120, 25), (3, 25398877, 11658832640, 25), (3, 584174171, 268174233600, 25), (3, 13436005933, 6168028455680, 25), (3, 40378933, 18363188480, 31), (3, 1488403, 674652160, 33), (3, 44341013773, 20119497798400, 33)] (sk_cons near354 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 sk_nil))))))) 4 48013 21082880 21 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 48013 21082880 39 NB (by decide +kernel) rfl (by decide)))

private theorem near373 : Good 3 20981681 9613863168 25 NB :=
  (chkN_sound [] sk_nil 3 20981681 9613863168 25 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 19785725183 9303816080832 43 NB :=
  (chkN_sound [] sk_nil 2 19785725183 9303816080832 43 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 811214732503 381677978744608 43 NB :=
  (chkN_sound [] sk_nil 2 811214732503 381677978744608 43 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 1363651965337543 641609986085766880 43 NB :=
  (chkN_sound [] sk_nil 2 1363651965337543 641609986085766880 43 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 20750882509 9746854941824 45 NB :=
  (chkN_sound [] sk_nil 2 20750882509 9746854941824 45 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 892287947887 419336281928928 45 NB :=
  (chkN_sound [] sk_nil 2 892287947887 419336281928928 45 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 38368381759141 18031681642374400 45 NB :=
  (chkN_sound [] sk_nil 2 38368381759141 18031681642374400 45 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 1649840415643063 775362532141529696 45 NB :=
  (chkN_sound [] sk_nil 2 1649840415643063 775362532141529696 45 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 22681197161 10632932663808 49 NB :=
  (chkN_sound [] sk_nil 2 22681197161 10632932663808 49 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 1066016266567 499969354629472 49 NB :=
  (chkN_sound [] sk_nil 2 1066016266567 499969354629472 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near383 : Good 3 482578663 221519430496 25 NB :=
  (good_split (chkN_sound [(2, 19785725183, 9303816080832, 43), (2, 811214732503, 381677978744608, 43), (2, 1363651965337543, 641609986085766880, 43), (2, 20750882509, 9746854941824, 45), (2, 892287947887, 419336281928928, 45), (2, 38368381759141, 18031681642374400, 45), (2, 1649840415643063, 775362532141529696, 45), (2, 22681197161, 10632932663808, 49), (2, 1066016266567, 499969354629472, 49)] (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 sk_nil))))))))) 3 482578663 221519430496 25 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 482578663 221519430496 53 NB (by decide +kernel) rfl (by decide)))

private theorem near384 : Good 3 255284112727 117193392595552 25 NB :=
  (chkN_sound [] sk_nil 3 255284112727 117193392595552 25 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 3 22248792083 10118590984320 31 NB :=
  (chkN_sound [] sk_nil 3 22248792083 10118590984320 31 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 3 645214970407 293439539122912 31 NB :=
  (chkN_sound [] sk_nil 3 645214970407 293439539122912 31 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 3 28279657 12818484224 33 NB :=
  (chkN_sound [] sk_nil 3 28279657 12818484224 33 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 3 876669367 397773588576 33 NB :=
  (chkN_sound [] sk_nil 3 876669367 397773588576 33 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 3 27176750377 12331381823488 33 NB :=
  (chkN_sound [] sk_nil 3 27176750377 12331381823488 33 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 3 842479261687 382273237105760 33 NB :=
  (chkN_sound [] sk_nil 3 842479261687 382273237105760 33 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 4 912247 400577632 21 NB :=
  (chkN_sound [(3, 20981681, 9613863168, 25), (3, 482578663, 221519430496, 25), (3, 255284112727, 117193392595552, 25), (3, 22248792083, 10118590984320, 31), (3, 645214970407, 293439539122912, 31), (3, 28279657, 12818484224, 33), (3, 876669367, 397773588576, 33), (3, 27176750377, 12331381823488, 33), (3, 842479261687, 382273237105760, 33)] (sk_cons near373 (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 sk_nil))))))))) 4 912247 400577632 21 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 4 17332693 7610977920 21 NB :=
  (chkN_sound [] sk_nil 4 17332693 7610977920 21 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 3 174210897343 79968546615776 25 NB :=
  (chkN_sound [] sk_nil 3 174210897343 79968546615776 25 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 4 329321167 144608583392 21 NB :=
  (chkN_sound [(3, 174210897343, 79968546615776, 25)] (sk_cons near393 sk_nil) 4 329321167 144608583392 21 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 4 6257102173 2747563087360 21 NB :=
  (chkN_sound [] sk_nil 4 6257102173 2747563087360 21 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 4 2258813884453 991870274595200 21 NB :=
  (chkN_sound [] sk_nil 4 2258813884453 991870274595200 21 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 4 161 69888 25 NB :=
  (chkN_sound [] sk_nil 4 161 69888 25 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 4 3703 1610336 25 NB :=
  (chkN_sound [] sk_nil 4 3703 1610336 25 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 4 85169 37040640 25 NB :=
  (chkN_sound [] sk_nil 4 85169 37040640 25 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 4 1958887 851937632 25 NB :=
  (chkN_sound [] sk_nil 4 1958887 851937632 25 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 4 1036251223 450675077216 25 NB :=
  (chkN_sound [] sk_nil 4 1036251223 450675077216 25 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 4 23833778129 10365526778880 25 NB :=
  (chkN_sound [] sk_nil 4 23833778129 10365526778880 25 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 4 548176896967 238407115917152 25 NB :=
  (chkN_sound [] sk_nil 4 548176896967 238407115917152 25 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 4 13712209 6070055628 25 NB :=
  (chkN_sound [] sk_nil 4 13712209 6070055628 25 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 4 7253758561 3211059925164 25 NB :=
  (chkN_sound [] sk_nil 4 7253758561 3211059925164 25 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 4 203 87360 31 NB :=
  (chkN_sound [] sk_nil 4 203 87360 31 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 4 5887 2536352 31 NB :=
  (chkN_sound [] sk_nil 4 5887 2536352 31 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 4 170723 73557120 31 NB :=
  (chkN_sound [] sk_nil 4 170723 73557120 31 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 4 4950967 2133159392 31 NB :=
  (chkN_sound [] sk_nil 4 4950967 2133159392 31 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 4 4163763247 1793987136032 31 NB :=
  (chkN_sound [] sk_nil 4 4163763247 1793987136032 31 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 4 120749134163 52025626947840 31 NB :=
  (chkN_sound [] sk_nil 4 120749134163 52025626947840 31 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 4 3501724890727 1508743181490272 31 NB :=
  (chkN_sound [] sk_nil 4 3501724890727 1508743181490272 31 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 4 41209 18071508 31 NB :=
  (chkN_sound [] sk_nil 4 41209 18071508 31 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 4 34656769 15198760668 31 NB :=
  (chkN_sound [] sk_nil 4 34656769 15198760668 31 NB (by decide +kernel) rfl (by decide))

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
  let s := 364 * sigmaPE 7 a * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p a b u s : ℕ} (hu : 7 ^ a * p ^ b = u)
    (hs : 364 * sigmaPE 7 a * sigmaPE p b = s) (hinv : 405 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j p : ℕ} (hp : 0 < p) (ha : i ≤ a) (hb : j ≤ b) :
    243 * (7 ^ i * p ^ j) * (p+2) ^ 4 ≤ 243 * (7 ^ a * p ^ b) * (p+2) ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right hp hb)))

private lemma seeds17 {a b : ℕ} (ha : 1 ≤ a) (hmax : a ≤ 2) (hb : 1 ≤ b)
    (h : 243 * (7 ^ a * 17 ^ b) * (17+2) ^ 4 < NB) : Seed 17 a b := by
  interval_cases a
  · have hmaxb : b ≤ 10 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 1 * 17 ^ 11) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 119) (s := 52416) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2023) (s := 893984) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near155 (by decide +kernel)
    · exact seed_of_checks (u := 34391) (s := 15200640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 584647) (s := 258413792) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near240 (by decide +kernel)
    · exact seed_of_checks (u := 9938999) (s := 4393037376) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 168962983) (s := 74681638304) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near264 (by decide +kernel)
    · exact seed_of_checks (u := 2872370711) (s := 1269587854080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 48830302087) (s := 21582993522272) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near265 (by decide +kernel)
    · exact seed_of_checks (u := 830115135479) (s := 366910889881536) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 14111957303143) (s := 6237485127989024) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near266 (by decide +kernel)
  · have hmaxb : b ≤ 9 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 2 * 17 ^ 10) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 833) (s := 373464) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 14161) (s := 6369636) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near292 (by decide +kernel)
    · exact seed_of_checks (u := 240737) (s := 108304560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4092529) (s := 1841198268) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near302 (by decide +kernel)
    · exact seed_of_checks (u := 69572993) (s := 31300391304) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1182740881) (s := 532106672916) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near303 (by decide +kernel)
    · exact seed_of_checks (u := 20106594977) (s := 9045813460320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 341812114609) (s := 153778828846188) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near304 (by decide +kernel)
    · exact seed_of_checks (u := 5810805948353) (s := 2614240090405944) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma seeds19 {a b : ℕ} (ha : 1 ≤ a) (hmax : a ≤ 2) (hb : 1 ≤ b)
    (h : 243 * (7 ^ a * 19 ^ b) * (19+2) ^ 4 < NB) : Seed 19 a b := by
  interval_cases a
  · have hmaxb : b ≤ 9 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 1 * 19 ^ 10) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 133) (s := 58240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near350 (by decide +kernel)
    · exact seed_of_checks (u := 2527) (s := 1109472) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near353 (by decide +kernel)
    · exact seed_of_checks (u := 48013) (s := 21082880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near372 (by decide +kernel)
    · exact seed_of_checks (u := 912247) (s := 400577632) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near391 (by decide +kernel)
    · exact seed_of_checks (u := 17332693) (s := 7610977920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near392 (by decide +kernel)
    · exact seed_of_checks (u := 329321167) (s := 144608583392) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near394 (by decide +kernel)
    · exact seed_of_checks (u := 6257102173) (s := 2747563087360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near395 (by decide +kernel)
    · exact seed_of_checks (u := 118884941287) (s := 52203698662752) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2258813884453) (s := 991870274595200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near396 (by decide +kernel)
  · have hmaxb : b ≤ 9 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 2 * 19 ^ 10) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 931) (s := 414960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 17689) (s := 7904988) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 336091) (s := 150215520) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6385729) (s := 2854115628) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 121328851) (s := 54228217680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2305248169) (s := 1030336156668) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 43799715211) (s := 19576386997440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 832194589009) (s := 371951352972108) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 15811697191171) (s := 7067075706490800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma seeds23 {a b : ℕ} (ha : 1 ≤ a) (hmax : a ≤ 2) (hb : 1 ≤ b)
    (h : 243 * (7 ^ a * 23 ^ b) * (23+2) ^ 4 < NB) : Seed 23 a b := by
  interval_cases a
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 1 * 23 ^ 9) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 161) (s := 69888) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near397 (by decide +kernel)
    · exact seed_of_checks (u := 3703) (s := 1610336) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near398 (by decide +kernel)
    · exact seed_of_checks (u := 85169) (s := 37040640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near399 (by decide +kernel)
    · exact seed_of_checks (u := 1958887) (s := 851937632) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near400 (by decide +kernel)
    · exact seed_of_checks (u := 45054401) (s := 19594568448) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1036251223) (s := 450675077216) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near401 (by decide +kernel)
    · exact seed_of_checks (u := 23833778129) (s := 10365526778880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near402 (by decide +kernel)
    · exact seed_of_checks (u := 548176896967) (s := 238407115917152) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near403 (by decide +kernel)
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 2 * 23 ^ 9) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1127) (s := 497952) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 25921) (s := 11473644) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 596183) (s := 263914560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 13712209) (s := 6070055628) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near404 (by decide +kernel)
    · exact seed_of_checks (u := 315380807) (s := 139611300192) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 7253758561) (s := 3211059925164) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near405 (by decide +kernel)
    · exact seed_of_checks (u := 166836446903) (s := 73854378299520) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 3837238278769) (s := 1698650700909708) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma seeds29 {a b : ℕ} (ha : 1 ≤ a) (hmax : a ≤ 2) (hb : 1 ≤ b)
    (h : 243 * (7 ^ a * 29 ^ b) * (29+2) ^ 4 < NB) : Seed 29 a b := by
  interval_cases a
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 1 * 29 ^ 9) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 203) (s := 87360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near406 (by decide +kernel)
    · exact seed_of_checks (u := 5887) (s := 2536352) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near407 (by decide +kernel)
    · exact seed_of_checks (u := 170723) (s := 73557120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near408 (by decide +kernel)
    · exact seed_of_checks (u := 4950967) (s := 2133159392) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near409 (by decide +kernel)
    · exact seed_of_checks (u := 143578043) (s := 61861625280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4163763247) (s := 1793987136032) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near410 (by decide +kernel)
    · exact seed_of_checks (u := 120749134163) (s := 52025626947840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near411 (by decide +kernel)
    · exact seed_of_checks (u := 3501724890727) (s := 1508743181490272) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near412 (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 2 * 29 ^ 8) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1421) (s := 622440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 41209) (s := 18071508) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near413 (by decide +kernel)
    · exact seed_of_checks (u := 1195061) (s := 524094480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 34656769) (s := 15198760668) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near414 (by decide +kernel)
    · exact seed_of_checks (u := 1005046301) (s := 440764080120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 29146342729) (s := 12782158344228) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 845243939141) (s := 370682592003360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma sig37 (a : ℕ) : ∑ d ∈ (243 * 7 ^ a).divisors, d = 364 * sigmaPE 7 a := by
  rw [sig_mul_pow (by decide) (by decide), show (243 : ℕ) = 3 ^ 5 by decide,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma nd250 {a : ℕ} (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 243 * 7 ^ a := by
  rw [show 243 * 7 ^ a = 3 ^ 5 * 7 ^ a by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (1701 * p ^ (k+1)))
    (seeds : ∀ {a b}, 1 ≤ a → a ≤ 2 → 1 ≤ b → 243 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB → Seed p a b)
    (ha : 1 ≤ a) (hmax : a ≤ 2)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 243 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (243 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (243 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * p ^ b := by
    have h7 : 7 ^ 1 ≤ 7 ^ a := Nat.pow_le_pow_right (by decide) ha
    exact le_trans (by decide : 91 ≤ 7 ^ 1 * 17) (Nat.mul_le_mul h7 (hp17.trans (pow_ge_self hp.pos hb)))
  have hbase : 1701 ∣ 243 * (7 ^ a * p ^ b) :=
    Nat.mul_dvd_mul_left 243 (dvd_mul_of_dvd_left (pow_dvd_pow 7 ha) _)
  have hcov : Cov (243 * (7 ^ a * p ^ b)) := by
    have hstart : Cov (243 * p ^ b * 7 ^ 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
      rw [show 243 * p ^ (j + 1) * 7 ^ 1 = 1701 * p ^ (j + 1) by ring]
      exact hcov_p j
    have hnd : ¬ 7 ∣ 243 * p ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 243) h
      · exact not_dvd_pow (by decide) hp (by omega) h
    have hp0 := hp.pos
    have h200 : 200 ≤ 243 * p ^ b := by
      have : 0 < p ^ b := by positivity
      omega
    obtain ⟨j, rfl⟩ : ∃ j, a = 1 + j := ⟨a-1, by omega⟩
    rw [show 243 * (7 ^ (1+j) * p ^ b) = 243 * p ^ b * 7 ^ (1+j) by ring]
    exact covSeven (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 243) _) h200 hnd hstart j
  have hsig : ∑ d ∈ (243 * (7 ^ a * p ^ b)).divisors, d = 364 * sigmaPE 7 a * sigmaPE p b :=
    sig_step hp (nd250 p hp hp17) (sig37 a)
  have small : 243 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 243 * (7 ^ a * p ^ b) * (p+2) ^ 4 =
      243 * (7 ^ a * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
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
    (hW : (243 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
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
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 364 b7) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (364 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 ≤ (2 * (243 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by
    calc (364 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 =
          (364 * (sigmaPE 7 a * (7 - 1))) * ((sigmaPE q0 e0 * (31 - 1)) * (sigmaPE q1 e1 * (37 - 1)) * (sigmaPE q2 e2 * (41 - 1)) * (sigmaPE q3 e3 * (43 - 1)) * (sigmaPE q4 e4 * (47 - 1))) := by norm_num; ring
      _ ≤ (364 * (7 * 7 ^ a)) * ((q0 ^ e0 * 31) * (q1 ^ e1 * 37) * (q2 ^ e2 * 41) * (q3 ^ e3 * 43) * (q4 ^ e4 * 47)) := hprod
      _ = (364 * 7 * 95041567) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (486 * 500774400) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (243 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 243 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro large xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨hp7, rfl, ha, _⟩
  have he3 : e3 = 5 := (he3_eq rfl).symm
  subst e3
  change 1 ≤ a at ha
  by_cases hlarge : 3 ≤ a
  · exact large [(3,5),(7,a)] ys
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨hp7, rfl, hlarge, by simp⟩ .nil), hys, hlen⟩ hpair
  have hmax : a ≤ 2 := by omega
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 243 * (7 ^ a * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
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
