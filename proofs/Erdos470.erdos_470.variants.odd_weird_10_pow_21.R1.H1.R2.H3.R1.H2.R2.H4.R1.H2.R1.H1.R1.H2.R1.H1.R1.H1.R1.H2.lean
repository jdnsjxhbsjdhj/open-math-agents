import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-
The bound 27·7^a·11^b·17^4 < 10^21 leaves 71 exponent pairs. For (4,1)
and first prime ≥ 19, use the given closure. Otherwise check first-prime
windows for the near-perfect cases, pruning whenever gcd(σ(m),2m) fails
to divide the excess (2,5,6 or 26). Lift [46,631337] at 713097 using
residue representatives modulo 11 and 7, then through four more prime
powers with σ(m) ≥ 48·(m/27). Complement the excess sum to get n.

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

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2, 5, 6, 26]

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
  rcases hD with rfl | rfl | rfl | rfl <;> decide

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
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (27 * u))) 0) && Nat.blt s (2 * (27 * u))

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
    (hlt : s < 2 * (27 * u)) : okB u s = true := by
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
        have hok := okB_of hD (sol_filter hsol) hdef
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

private def baseL : List ℕ := [237699, 101871, 79233, 64827, 33957, 26411, 21609, 14553, 11319, 9261, 7203, 4851, 3773, 3087, 2401, 2079, 1617, 1323, 1029, 693, 539, 441, 343, 297, 231, 189, 147, 99, 77, 63, 49, 33, 27, 21, 11, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (713097 % d) 0 && Nat.blt d 713097) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 46 && Nat.ble 631337 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 46 ≤ t → t ≤ 631337 → ∃ T ⊆ (713097 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (713097 : ℕ).properDivisors := by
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

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 713097 % d = 0 ∧ d < 713097) {N : ℕ}
    (hN : 713097 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (713097 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 713097 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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
  · exact ⟨{27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 11, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 11, 33}, small_sub (by decide) hN hN0, by decide⟩

private lemma sig64827 : ∑ d ∈ Nat.divisors 64827, d = 112040 := by
  rw [show (64827 : ℕ) = 3 ^ 3 * 7 ^ 4 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma base_sum : ∑ d ∈ (713097 : ℕ).properDivisors, d = 631383 := by
  have h := propsum (N := 64827 * 11 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig64827,
    show sigmaPE 11 1 = 12 by rfl, show 64827 * 11 ^ 1 = 713097 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 112040 * 12 = 631383 + 713097))

private lemma cov_base : Cov 713097 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma sub64827 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 64827) : R ⊆ Nat.divisors 64827 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private lemma res11 : ∀ c, c < 11 →
    ∃ R ⊆ Nat.divisors 64827, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 11 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub64827 (by decide), by decide⟩
  · exact ⟨{1}, sub64827 (by decide), by decide⟩
  · exact ⟨{189}, sub64827 (by decide), by decide⟩
  · exact ⟨{3}, sub64827 (by decide), by decide⟩
  · exact ⟨{147}, sub64827 (by decide), by decide⟩
  · exact ⟨{27}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub64827 (by decide), by decide⟩
  · exact ⟨{7}, sub64827 (by decide), by decide⟩
  · exact ⟨{63}, sub64827 (by decide), by decide⟩
  · exact ⟨{9}, sub64827 (by decide), by decide⟩
  · exact ⟨{21}, sub64827 (by decide), by decide⟩

private lemma cov11 : ∀ k, Cov (64827 * 11 ^ (k + 1))
  | 0 => by
    rw [show 64827 * 11 ^ (0 + 1) = 713097 by decide]
    exact cov_base
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov11 k) res11 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨11^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 713097) (N := 64827 * 11 ^ (k+1)) ⟨11 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at h
      rw [sig64827]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (9 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 9 * x * x ≤ 9 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (27 * (u * q ^ e)) < s * sigmaPE q e ∧ 27 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (27 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 27 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (27 * (u * T)) < s * W ∧ 27 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (27 * (u * (q ^ e * T))) = 2 * (27 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 27 * (u * (q ^ e * T)) = 27 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 48 * u ≤ s) : 48 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 48 * (u * q ^ e) = (48 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 48 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 9 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have hu12 : 12 ≤ u := by
        by_contra! hu
        have : 9 * u * u ≤ 9 * 11 * 11 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
        exact (by decide : ¬ NB ≤ 9 * 11 * 11) (hNB.trans this)
      have huq : u ≤ 3 * q := by omega
      have h1 : 9 * u * u ≤ 27 * (u * T) := by
        calc 9 * u * u ≤ 9 * u * (3 * T) :=
                Nat.mul_le_mul_left _ (huq.trans (Nat.mul_le_mul_left 3 hqT))
          _ = 27 * (u * T) := by ring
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
    have e1 : 2 * (27 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (27 * u) * (t - 1) ^ ys.length * T
          = 2 * (27 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 27 * u * t ^ ys.length ≤ 27 * u * T := Nat.mul_le_mul_left _ htT
      _ = 27 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 27 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    27 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 27 * u - 46) / 50 < q := by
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
      (if Nat.blt (s * se) (2 * (27 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 48 * u ≤ s)
    (hnext : ∀ u' s', 48 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (27 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 48 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  48 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 48 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 48 * u' ≤ s' → next u' s' (q + 2) = true →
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
    (hcov : Cov (m * 7 ^ 4)) : ∀ j, Cov (m * 7 ^ (4 + j))
  | 0 => hcov
  | j + 1 => by
    have ih := covSeven hm h9 h45 hnd hcov j
    have hd : m ∣ m * 7 ^ (4 + j) := dvd_mul_right _ _
    have h3 : 3 ∣ m * 7 ^ (4 + j) := (dvd_trans (by decide : 3 ∣ 9) h9).trans hd
    have hund : 7 ^ 2 ≤ 7 ^ (4 + j) := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega)
    have hlow : 2187 ≤ m * 7 ^ (4 + j) :=
      le_trans (by decide : 2187 ≤ 45 * 49) (Nat.mul_le_mul h45 hund)
    have hbig := three_le_prop h3 (by positivity)
    refine cov_lift (k := 4+j) (by decide) hnd hm 13 ih (residues7 hm h9) ?_ ?_
    · intro t ht ht'
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_succ _)))
        (by positivity)), hs⟩
    · have hu := propsum_mono hd (by positivity)
      have hs := propsum hm
      have hv := Nat.le_of_dvd (by positivity) hd
      omega


private lemma cov7 {a b : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b) : Cov (27 * (7 ^ a * 11 ^ b)) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = 4 + j := ⟨a - 4, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  have hp := pow_ge_self (q := 11) (by decide) (by omega : 1 ≤ k + 1)
  rw [show 27 * (7 ^ (4 + j) * 11 ^ (k + 1)) = 27 * 11 ^ (k + 1) * 7 ^ (4 + j) by ring]
  refine covSeven (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 27) _) (by omega) ?_ ?_ j
  · intro hd
    rcases (by decide : Nat.Prime 7).dvd_mul.mp hd with h|h
    · exact (by decide : ¬7 ∣ 27) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  · rw [show 27 * 11 ^ (k + 1) * 7 ^ 4 = 64827 * 11 ^ (k + 1) by ring]
    exact cov11 k

private def limit (a b : ℕ) : ℕ := if a = 4 ∧ b = 1 then 19 else NB

private lemma core_gen {a b u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (27 * u0).divisors, d = S0)
    (hcov0 : Cov (27 * u0)) (h713097 : 713097 ∣ 27 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 27 * u0)
    (hlo19 : a = 4 → b = 1 → q1 < 19) (hroot : Good 4 u0 S0 17 (limit a b)) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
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
  have hb1 : 91 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans hlo g1)
  have hb2 : 91 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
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
    unfold limit
    split
    · rename_i hh
      exact hlo19 hh.1 hh.2
    · exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h713097 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 27 * u := fun u => ⟨9 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (27 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 27 * u0 * q1 ^ e1 = 27 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 27 * (u0 * q1 ^ e1) * q2 ^ e2 = 27 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs




/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
private theorem nearLo : Good 4 26411 1344480 17 19 :=
  chkN_sound [] sk_nil
    4 26411 1344480 17 19 (by decide +kernel) rfl (by decide)

private theorem near1 : Good 2 253085926132193 13628527935325440 285 NB :=
  (chkN_sound [] sk_nil 2 253085926132193 13628527935325440 285 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 3 894296558771 47987774420160 25 NB :=
  (good_split (chkN_sound [(2, 253085926132193, 13628527935325440, 285)] (sk_cons near1 sk_nil) 3 894296558771 47987774420160 25 297 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 894296558771 47987774420160 297 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 13548240855611 730479654914880 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 13548240855611 730479654914880 73 1277 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 13548240855611 730479654914880 1277 NB (by decide +kernel) rfl (by decide)))

private theorem near4 : Good 2 196195513283 10572167898240 75 NB :=
  (chkN_sound [] sk_nil 2 196195513283 10572167898240 75 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 212321171909 11429370700800 81 NB :=
  (chkN_sound [] sk_nil 2 212321171909 11429370700800 81 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 27416307273971 1471960079129280 103 NB :=
  (chkN_sound [] sk_nil 2 27416307273971 1471960079129280 103 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 276823806413 14858181911040 105 NB :=
  (chkN_sound [] sk_nil 2 276823806413 14858181911040 105 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 34318089165899 1840557284230080 115 NB :=
  (chkN_sound [] sk_nil 2 34318089165899 1840557284230080 115 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 341326440917 18286993121280 129 NB :=
  (chkN_sound [] sk_nil 2 341326440917 18286993121280 129 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 405829075421 21715804331520 153 NB :=
  (chkN_sound [] sk_nil 2 405829075421 21715804331520 153 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 421954734047 22573007134080 159 NB :=
  (chkN_sound [] sk_nil 2 421954734047 22573007134080 159 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 438080392673 23430209936640 165 NB :=
  (chkN_sound [] sk_nil 2 438080392673 23430209936640 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near13 : Good 3 2687609771 142867133760 31 NB :=
  (good_split (chkN_sound [(2, 13548240855611, 730479654914880, 73), (2, 196195513283, 10572167898240, 75), (2, 212321171909, 11429370700800, 81), (2, 27416307273971, 1471960079129280, 103), (2, 276823806413, 14858181911040, 105), (2, 34318089165899, 1840557284230080, 115), (2, 341326440917, 18286993121280, 129), (2, 405829075421, 21715804331520, 153), (2, 421954734047, 22573007134080, 159), (2, 438080392673, 23430209936640, 165)] (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 (sk_cons near11 (sk_cons near12 sk_nil)))))))))) 3 2687609771 142867133760 31 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2687609771 142867133760 165 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near14 : Good 3 2260279817411 120156180288960 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 2260279817411 120156180288960 31 117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2260279817411 120156180288960 117 NB (by decide +kernel) rfl (by decide)))

private theorem near15 : Good 2 344854527941 18586177566720 61 NB :=
  (chkN_sound [] sk_nil 2 344854527941 18586177566720 61 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 499400079101 26837369640960 73 NB :=
  (chkN_sound [] sk_nil 2 499400079101 26837369640960 73 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 7231939253 388414894080 75 NB :=
  (chkN_sound [] sk_nil 2 7231939253 388414894080 75 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 38539004279237 2070251385446400 75 NB :=
  (chkN_sound [] sk_nil 2 38539004279237 2070251385446400 75 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 7826345219 419907993600 81 NB :=
  (chkN_sound [] sk_nil 2 7826345219 419907993600 81 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 48844220511779 2621065696051200 81 NB :=
  (chkN_sound [] sk_nil 2 48844220511779 2621065696051200 81 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 682477116629 36600230492160 85 NB :=
  (chkN_sound [] sk_nil 2 682477116629 36600230492160 85 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 784714942781 42048536709120 91 NB :=
  (chkN_sound [] sk_nil 2 784714942781 42048536709120 91 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 1010589209861 54078900725760 103 NB :=
  (chkN_sound [] sk_nil 2 1010589209861 54078900725760 103 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 10203969083 545880391680 105 NB :=
  (chkN_sound [] sk_nil 2 10203969083 545880391680 105 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 108253908001547 5791790955724800 105 NB :=
  (chkN_sound [] sk_nil 2 108253908001547 5791790955724800 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near26 : Good 3 99067661 5248849920 33 NB :=
  (good_split (chkN_sound [(2, 344854527941, 18586177566720, 61), (2, 499400079101, 26837369640960, 73), (2, 7231939253, 388414894080, 75), (2, 38539004279237, 2070251385446400, 75), (2, 7826345219, 419907993600, 81), (2, 48844220511779, 2621065696051200, 81), (2, 682477116629, 36600230492160, 85), (2, 784714942781, 42048536709120, 91), (2, 1010589209861, 54078900725760, 103), (2, 10203969083, 545880391680, 105), (2, 108253908001547, 5791790955724800, 105)] (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 sk_nil))))))))))) 3 99067661 5248849920 33 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 99067661 5248849920 105 NB (by decide +kernel) rfl (by decide)))

private theorem near27 : Good 2 6949893622133 373655128104960 75 NB :=
  (chkN_sound [] sk_nil 2 6949893622133 373655128104960 75 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 7521117755459 403951489843200 81 NB :=
  (chkN_sound [] sk_nil 2 7521117755459 403951489843200 81 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 754111060012541 40450692314173440 91 NB :=
  (chkN_sound [] sk_nil 2 754111060012541 40450692314173440 91 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 971176230676421 52023902498181120 103 NB :=
  (chkN_sound [] sk_nil 2 971176230676421 52023902498181120 103 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 9806014288763 525136936796160 105 NB :=
  (chkN_sound [] sk_nil 2 9806014288763 525136936796160 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near32 : Good 3 95204022221 5049393623040 33 NB :=
  (good_split (chkN_sound [(2, 6949893622133, 373655128104960, 75), (2, 7521117755459, 403951489843200, 81), (2, 754111060012541, 40450692314173440, 91), (2, 971176230676421, 52023902498181120, 103), (2, 9806014288763, 525136936796160, 105)] (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 sk_nil))))) 3 95204022221 5049393623040 33 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 95204022221 5049393623040 123 NB (by decide +kernel) rfl (by decide)))

private theorem near33 : Good 2 3357866147039327 179464923208894080 75 NB :=
  (chkN_sound [] sk_nil 2 3357866147039327 179464923208894080 75 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 9341121713 498640742400 81 NB :=
  (chkN_sound [] sk_nil 2 9341121713 498640742400 81 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 58297940610833 3112515514060800 81 NB :=
  (chkN_sound [] sk_nil 2 58297940610833 3112515514060800 81 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 814569461783 43462773709440 85 NB :=
  (chkN_sound [] sk_nil 2 814569461783 43462773709440 85 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 936595254287 49932637342080 91 NB :=
  (chkN_sound [] sk_nil 2 936595254287 49932637342080 91 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 1206187121447 64218694611840 103 NB :=
  (chkN_sound [] sk_nil 2 1206187121447 64218694611840 103 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 12178930841 648232965120 105 NB :=
  (chkN_sound [] sk_nil 2 12178930841 648232965120 105 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 129206277292169 6877751759923200 105 NB :=
  (chkN_sound [] sk_nil 2 129206277292169 6877751759923200 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near41 : Good 3 118242047 6233009280 39 NB :=
  (good_split (chkN_sound [(2, 3357866147039327, 179464923208894080, 75), (2, 9341121713, 498640742400, 81), (2, 58297940610833, 3112515514060800, 81), (2, 814569461783, 43462773709440, 85), (2, 936595254287, 49932637342080, 91), (2, 1206187121447, 64218694611840, 103), (2, 12178930841, 648232965120, 105), (2, 129206277292169, 6877751759923200, 105)] (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 sk_nil)))))))) 3 118242047 6233009280 39 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 118242047 6233009280 105 NB (by decide +kernel) rfl (by decide)))

private theorem near42 : Good 3 161873362343 8539222713600 39 NB :=
  (chkN_sound [] sk_nil 3 161873362343 8539222713600 39 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 2648617247751629 141128006071756800 81 NB :=
  (chkN_sound [] sk_nil 2 2648617247751629 141128006071756800 81 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 37007872033979 1970693660562240 85 NB :=
  (chkN_sound [] sk_nil 2 37007872033979 1970693660562240 85 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 42551800606931 2264050898431680 91 NB :=
  (chkN_sound [] sk_nil 2 42551800606931 2264050898431680 91 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 54800014896011 2911810810952640 103 NB :=
  (chkN_sound [] sk_nil 2 54800014896011 2911810810952640 103 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 553318452533 29392247339520 105 NB :=
  (chkN_sound [] sk_nil 2 553318452533 29392247339520 105 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 3 5372023811 282617762880 43 NB :=
  (chkN_sound [(2, 2648617247751629, 141128006071756800, 81), (2, 37007872033979, 1970693660562240, 85), (2, 42551800606931, 2264050898431680, 91), (2, 54800014896011, 2911810810952640, 103), (2, 553318452533, 29392247339520, 105)] (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 sk_nil))))) 3 5372023811 282617762880 43 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 3 7059369779 370207945920 49 NB :=
  (chkN_sound [] sk_nil 3 7059369779 370207945920 49 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 3 961157642753 50080589299200 69 NB :=
  (chkN_sound [] sk_nil 3 961157642753 50080589299200 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near51 : Good 4 3195731 164026560 17 NB :=
  (good_split (chkN_sound [(3, 894296558771, 47987774420160, 25), (3, 2687609771, 142867133760, 31), (3, 2260279817411, 120156180288960, 31), (3, 99067661, 5248849920, 33), (3, 95204022221, 5049393623040, 33), (3, 118242047, 6233009280, 39), (3, 161873362343, 8539222713600, 39), (3, 5372023811, 282617762880, 43), (3, 7059369779, 370207945920, 49), (3, 961157642753, 50080589299200, 69)] (sk_cons near2 (sk_cons near13 (sk_cons near14 (sk_cons near26 (sk_cons near32 (sk_cons near41 (sk_cons near42 (sk_cons near48 (sk_cons near49 (sk_cons near50 sk_nil)))))))))) 4 3195731 164026560 17 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3195731 164026560 69 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near52 : Good 2 102682032761 5543129702400 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 102682032761 5543129702400 129 1849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102682032761 5543129702400 1849 3435 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102682032761 5543129702400 3435 4375 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102682032761 5543129702400 4375 5351 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102682032761 5543129702400 5351 6279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 102682032761 5543129702400 6279 NB (by decide +kernel) rfl (by decide)))))))

private theorem near53 : Good 2 13875010741823 748885483934400 133 NB :=
  (chkN_sound [] sk_nil 2 13875010741823 748885483934400 133 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 122086511393 6582466521600 153 NB :=
  (chkN_sound [] sk_nil 2 122086511393 6582466521600 153 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 126937631051 6842300726400 159 NB :=
  (chkN_sound [] sk_nil 2 126937631051 6842300726400 159 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 131788750709 7102134931200 165 NB :=
  (chkN_sound [] sk_nil 2 131788750709 7102134931200 165 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 22548812690327 1215028047345600 169 NB :=
  (chkN_sound [] sk_nil 2 22548812690327 1215028047345600 169 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 24198193374047 1303631511182400 175 NB :=
  (chkN_sound [] sk_nil 2 24198193374047 1303631511182400 175 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 156044348999 8401305955200 195 NB :=
  (chkN_sound [] sk_nil 2 156044348999 8401305955200 195 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 160895468657 8661140160000 201 NB :=
  (chkN_sound [] sk_nil 2 160895468657 8661140160000 201 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 41662224142847 2241373156305600 229 NB :=
  (chkN_sound [] sk_nil 2 41662224142847 2241373156305600 229 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 219108904553 11779150617600 273 NB :=
  (chkN_sound [] sk_nil 2 219108904553 11779150617600 273 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 223960024211 12038984822400 279 NB :=
  (chkN_sound [] sk_nil 2 223960024211 12038984822400 279 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 63841543219223 3431673648494400 283 NB :=
  (chkN_sound [] sk_nil 2 63841543219223 3431673648494400 283 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 228811143869 12298819027200 285 NB :=
  (chkN_sound [] sk_nil 2 228811143869 12298819027200 285 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 233662263527 12558653232000 291 NB :=
  (chkN_sound [] sk_nil 2 233662263527 12558653232000 291 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 69410628586607 3730482984014400 295 NB :=
  (chkN_sound [] sk_nil 2 69410628586607 3730482984014400 295 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 78200857406903 4202082065726400 313 NB :=
  (chkN_sound [] sk_nil 2 78200857406903 4202082065726400 313 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 253066742159 13597990051200 315 NB :=
  (chkN_sound [] sk_nil 2 253066742159 13597990051200 315 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 84352077133247 4532071505822400 325 NB :=
  (chkN_sound [] sk_nil 2 84352077133247 4532071505822400 325 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 267620101133 14377492665600 333 NB :=
  (chkN_sound [] sk_nil 2 267620101133 14377492665600 333 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near72 : Good 3 808519943 43305700800 25 NB :=
  (good_split (chkN_sound [(2, 102682032761, 5543129702400, 129), (2, 13875010741823, 748885483934400, 133), (2, 122086511393, 6582466521600, 153), (2, 126937631051, 6842300726400, 159), (2, 131788750709, 7102134931200, 165), (2, 22548812690327, 1215028047345600, 169), (2, 24198193374047, 1303631511182400, 175), (2, 156044348999, 8401305955200, 195), (2, 160895468657, 8661140160000, 201), (2, 41662224142847, 2241373156305600, 229)] (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 sk_nil)))))))))) 3 808519943 43305700800 25 229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 219108904553, 11779150617600, 273), (2, 223960024211, 12038984822400, 279), (2, 63841543219223, 3431673648494400, 283), (2, 228811143869, 12298819027200, 285), (2, 233662263527, 12558653232000, 291), (2, 69410628586607, 3730482984014400, 295), (2, 78200857406903, 4202082065726400, 313), (2, 253066742159, 13597990051200, 315), (2, 84352077133247, 4532071505822400, 325), (2, 267620101133, 14377492665600, 333)] (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 sk_nil)))))))))) 3 808519943 43305700800 229 333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 808519943 43305700800 333 NB (by decide +kernel) rfl (by decide))))

private theorem near73 : Good 2 90246187517717 4865828541888000 213 NB :=
  (chkN_sound [] sk_nil 2 90246187517717 4865828541888000 213 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 123607337405783 6656086212960000 291 NB :=
  (chkN_sound [] sk_nil 2 123607337405783 6656086212960000 291 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near75 : Good 3 427707049847 22952021424000 25 NB :=
  (good_split (chkN_sound [(2, 90246187517717, 4865828541888000, 213)] (sk_cons near73 sk_nil) 3 427707049847 22952021424000 25 245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 123607337405783, 6656086212960000, 291)] (sk_cons near74 sk_nil) 3 427707049847 22952021424000 245 319 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 427707049847 22952021424000 319 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near76 : Good 2 62185729529 3356191812000 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 62185729529 3356191812000 63 1783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 62185729529 3356191812000 1783 2771 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 62185729529 3356191812000 2771 NB (by decide +kernel) rfl (by decide))))

private theorem near77 : Good 2 68302358663 3680984568000 69 NB :=
  (chkN_sound [] sk_nil 2 68302358663 3680984568000 69 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 5138987910749 276777560238000 73 NB :=
  (chkN_sound [] sk_nil 2 5138987910749 276777560238000 73 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 74418987797 4005777324000 75 NB :=
  (chkN_sound [] sk_nil 2 74418987797 4005777324000 75 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 502622785266371 27031418439360000 81 NB :=
  (chkN_sound [] sk_nil 2 502622785266371 27031418439360000 81 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 7022909684021 377463314598000 85 NB :=
  (chkN_sound [] sk_nil 2 7022909684021 377463314598000 85 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 8074969895069 433652461386000 91 NB :=
  (chkN_sound [] sk_nil 2 8074969895069 433652461386000 91 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 10399288965989 557723294178000 103 NB :=
  (chkN_sound [] sk_nil 2 10399288965989 557723294178000 103 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 105002133467 5629741104000 105 NB :=
  (chkN_sound [] sk_nil 2 105002133467 5629741104000 105 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 1113967633951403 59731553113440000 105 NB :=
  (chkN_sound [] sk_nil 2 1113967633951403 59731553113440000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near86 : Good 3 1019438189 54132126000 31 NB :=
  (good_split (chkN_sound [(2, 62185729529, 3356191812000, 63), (2, 68302358663, 3680984568000, 69), (2, 5138987910749, 276777560238000, 73), (2, 74418987797, 4005777324000, 75), (2, 502622785266371, 27031418439360000, 81), (2, 7022909684021, 377463314598000, 85), (2, 8074969895069, 433652461386000, 91), (2, 10399288965989, 557723294178000, 103), (2, 105002133467, 5629741104000, 105), (2, 1113967633951403, 59731553113440000, 105)] (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 sk_nil)))))))))) 3 1019438189 54132126000 31 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1019438189 54132126000 105 NB (by decide +kernel) rfl (by decide)))

private theorem near87 : Good 2 2158150646113 116301068306800 75 NB :=
  (chkN_sound [] sk_nil 2 2158150646113 116301068306800 75 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 2335532890999 125730884656000 81 NB :=
  (chkN_sound [] sk_nil 2 2335532890999 125730884656000 81 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 234174126957001 12590376462240200 91 NB :=
  (chkN_sound [] sk_nil 2 234174126957001 12590376462240200 91 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 278164923688729 14941544005307400 99 NB :=
  (chkN_sound [] sk_nil 2 278164923688729 14941544005307400 99 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 2985934455581 160306877936400 103 NB :=
  (chkN_sound [] sk_nil 2 2985934455581 160306877936400 103 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 301579380013681 16192566307634600 103 NB :=
  (chkN_sound [] sk_nil 2 301579380013681 16192566307634600 103 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 3045061870543 163450150052800 105 NB :=
  (chkN_sound [] sk_nil 2 3045061870543 163450150052800 105 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 313641372665929 16836937091496600 105 NB :=
  (chkN_sound [] sk_nil 2 313641372665929 16836937091496600 105 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 3340698945353 179166510634800 115 NB :=
  (chkN_sound [] sk_nil 2 3340698945353 179166510634800 115 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 377498980824889 20247387337790600 115 NB :=
  (chkN_sound [] sk_nil 2 377498980824889 20247387337790600 115 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 4641502074517 248318497195600 159 NB :=
  (chkN_sound [] sk_nil 2 4641502074517 248318497195600 159 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 728715825699169 38987575695767400 159 NB :=
  (chkN_sound [] sk_nil 2 728715825699169 38987575695767400 159 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 4818884319403 257748313544800 165 NB :=
  (chkN_sound [] sk_nil 2 4818884319403 257748313544800 165 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 824502237937609 44095392884917400 169 NB :=
  (chkN_sound [] sk_nil 2 824502237937609 44095392884917400 169 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 884812201198849 47310960259994600 175 NB :=
  (chkN_sound [] sk_nil 2 884812201198849 47310960259994600 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near102 : Good 3 29563707481 1571636058200 31 NB :=
  (good_split (chkN_sound [(2, 2158150646113, 116301068306800, 75), (2, 2335532890999, 125730884656000, 81), (2, 234174126957001, 12590376462240200, 91), (2, 278164923688729, 14941544005307400, 99), (2, 2985934455581, 160306877936400, 103), (2, 301579380013681, 16192566307634600, 103), (2, 3045061870543, 163450150052800, 105), (2, 313641372665929, 16836937091496600, 105), (2, 3340698945353, 179166510634800, 115), (2, 377498980824889, 20247387337790600, 115)] (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 sk_nil)))))))))) 3 29563707481 1571636058200 31 115 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4641502074517, 248318497195600, 159), (2, 728715825699169, 38987575695767400, 159), (2, 4818884319403, 257748313544800, 165), (2, 824502237937609, 44095392884917400, 169), (2, 884812201198849, 47310960259994600, 175)] (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 sk_nil))))) 3 29563707481 1571636058200 115 181 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 29563707481 1571636058200 181 NB (by decide +kernel) rfl (by decide))))

private theorem near103 : Good 2 62586368737277 3372864506808000 75 NB :=
  (chkN_sound [] sk_nil 2 62586368737277 3372864506808000 75 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 88306794245747 4740242009568000 105 NB :=
  (chkN_sound [] sk_nil 2 88306794245747 4740242009568000 105 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 108883134652523 5834144011776000 129 NB :=
  (chkN_sound [] sk_nil 2 108883134652523 5834144011776000 129 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 129459475059299 6928046013984000 153 NB :=
  (chkN_sound [] sk_nil 2 129459475059299 6928046013984000 153 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 134603560160993 7201521514536000 159 NB :=
  (chkN_sound [] sk_nil 2 134603560160993 7201521514536000 159 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 139747645262687 7474997015088000 165 NB :=
  (chkN_sound [] sk_nil 2 139747645262687 7474997015088000 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near109 : Good 3 857347516949 45579250092000 31 NB :=
  (good_split (chkN_sound [(2, 62586368737277, 3372864506808000, 75), (2, 88306794245747, 4740242009568000, 105), (2, 108883134652523, 5834144011776000, 129), (2, 129459475059299, 6928046013984000, 153), (2, 134603560160993, 7201521514536000, 159), (2, 139747645262687, 7474997015088000, 165)] (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 sk_nil)))))) 3 857347516949 45579250092000 31 179 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 857347516949 45579250092000 179 NB (by decide +kernel) rfl (by decide)))

private theorem near110 : Good 2 64294911989 3464456064000 61 NB :=
  (chkN_sound [] sk_nil 2 64294911989 3464456064000 61 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 3793399807351 204460648710400 61 NB :=
  (chkN_sound [] sk_nil 2 3793399807351 204460648710400 61 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 4054938432391 218433954835200 63 NB :=
  (chkN_sound [] sk_nil 2 4054938432391 218433954835200 63 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 73012866157 3926383539200 69 NB :=
  (chkN_sound [] sk_nil 2 73012866157 3926383539200 69 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 79551331783 4272829145600 75 NB :=
  (chkN_sound [] sk_nil 2 79551331783 4272829145600 75 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 5807247220159 311974268563200 75 NB :=
  (chkN_sound [] sk_nil 2 5807247220159 311974268563200 75 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 423929047071607 22774179346048000 75 NB :=
  (chkN_sound [] sk_nil 2 423929047071607 22774179346048000 75 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 86089797409 4619274752000 81 NB :=
  (chkN_sound [] sk_nil 2 86089797409 4619274752000 81 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 7507248282919 402627535571200 85 NB :=
  (chkN_sound [] sk_nil 2 7507248282919 402627535571200 85 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 8631864370591 462562625478400 91 NB :=
  (chkN_sound [] sk_nil 2 8631864370591 462562625478400 91 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 1190792988017017 63713656654336000 105 NB :=
  (chkN_sound [] sk_nil 2 1190792988017017 63713656654336000 105 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 123141102623 6582466521600 115 NB :=
  (chkN_sound [] sk_nil 2 123141102623 6582466521600 115 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 13914944596399 743876457875200 115 NB :=
  (chkN_sound [] sk_nil 2 13914944596399 743876457875200 115 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 138397522417 7390839603200 129 NB :=
  (chkN_sound [] sk_nil 2 138397522417 7390839603200 129 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 17576485346959 938694370540800 129 NB :=
  (chkN_sound [] sk_nil 2 17576485346959 938694370540800 129 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 18701101434631 998513978579200 133 NB :=
  (chkN_sound [] sk_nil 2 18701101434631 998513978579200 133 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 149294965127 7968248947200 139 NB :=
  (chkN_sound [] sk_nil 2 149294965127 7968248947200 139 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 21054949059991 1123696324358400 141 NB :=
  (chkN_sound [] sk_nil 2 21054949059991 1123696324358400 141 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 162371896379 8661140160000 151 NB :=
  (chkN_sound [] sk_nil 2 162371896379 8661140160000 151 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 164551384921 8776622028800 153 NB :=
  (chkN_sound [] sk_nil 2 164551384921 8776622028800 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near130 : Good 3 1089744271 57740934400 33 NB :=
  (good_split (chkN_sound [(2, 64294911989, 3464456064000, 61), (2, 3793399807351, 204460648710400, 61), (2, 4054938432391, 218433954835200, 63), (2, 73012866157, 3926383539200, 69), (2, 79551331783, 4272829145600, 75), (2, 5807247220159, 311974268563200, 75), (2, 423929047071607, 22774179346048000, 75), (2, 86089797409, 4619274752000, 81), (2, 7507248282919, 402627535571200, 85), (2, 8631864370591, 462562625478400, 91)] (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 sk_nil)))))))))) 3 1089744271 57740934400 33 91 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1190792988017017, 63713656654336000, 105), (2, 123141102623, 6582466521600, 115), (2, 13914944596399, 743876457875200, 115), (2, 138397522417, 7390839603200, 129), (2, 17576485346959, 938694370540800, 129), (2, 18701101434631, 998513978579200, 133), (2, 149294965127, 7968248947200, 139), (2, 21054949059991, 1123696324358400, 141), (2, 162371896379, 8661140160000, 151), (2, 164551384921, 8776622028800, 153)] (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 sk_nil)))))))))) 3 1089744271 57740934400 91 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1089744271 57740934400 153 NB (by decide +kernel) rfl (by decide))))

private theorem near131 : Good 2 170295426973441 9161337243877800 73 NB :=
  (chkN_sound [] sk_nil 2 170295426973441 9161337243877800 73 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 2466091285273 132591229424400 75 NB :=
  (chkN_sound [] sk_nil 2 2466091285273 132591229424400 75 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 2668783719679 143341869648000 81 NB :=
  (chkN_sound [] sk_nil 2 2668783719679 143341869648000 81 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 232724696770489 12494035713193800 85 NB :=
  (chkN_sound [] sk_nil 2 232724696770489 12494035713193800 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 3 33782072401 1791773370600 33 NB :=
  (good_split (chkN_sound [(2, 170295426973441, 9161337243877800, 73), (2, 2466091285273, 132591229424400, 75), (2, 2668783719679, 143341869648000, 81), (2, 232724696770489, 12494035713193800, 85)] (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 sk_nil)))) 3 33782072401 1791773370600 33 97 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 33782072401 1791773370600 97 NB (by decide +kernel) rfl (by decide)))

private theorem near136 : Good 2 70165364376877 3777180964710400 69 NB :=
  (chkN_sound [] sk_nil 2 70165364376877 3777180964710400 69 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 82732295310049 4443742311424000 81 NB :=
  (chkN_sound [] sk_nil 2 82732295310049 4443742311424000 81 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 105771668687531 5665771447065600 103 NB :=
  (chkN_sound [] sk_nil 2 105771668687531 5665771447065600 103 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 107866157176393 5776865004851200 105 NB :=
  (chkN_sound [] sk_nil 2 107866157176393 5776865004851200 105 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 118338599620703 6332332793779200 115 NB :=
  (chkN_sound [] sk_nil 2 118338599620703 6332332793779200 115 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 133000019042737 7109987698278400 129 NB :=
  (chkN_sound [] sk_nil 2 133000019042737 7109987698278400 129 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 156039392420219 8332016833920000 151 NB :=
  (chkN_sound [] sk_nil 2 156039392420219 8332016833920000 151 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 158133880909081 8443110391705600 153 NB :=
  (chkN_sound [] sk_nil 2 158133880909081 8443110391705600 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near144 : Good 3 1047244244431 55546778892800 33 NB :=
  (good_split (chkN_sound [(2, 70165364376877, 3777180964710400, 69), (2, 82732295310049, 4443742311424000, 81), (2, 105771668687531, 5665771447065600, 103), (2, 107866157176393, 5776865004851200, 105), (2, 118338599620703, 6332332793779200, 115), (2, 133000019042737, 7109987698278400, 129), (2, 156039392420219, 8332016833920000, 151), (2, 158133880909081, 8443110391705600, 153)] (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 sk_nil)))))))) 3 1047244244431 55546778892800 33 155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1047244244431 55546778892800 155 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 2 2404924993933 129798011722800 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 2404924993933 129798011722800 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2404924993933 129798011722800 1765 2793 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2404924993933 129798011722800 2793 3757 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2404924993933 129798011722800 3757 NB (by decide +kernel) rfl (by decide)))))

private theorem near146 : Good 2 61131138299 3291233260800 49 NB :=
  (chkN_sound [] sk_nil 2 61131138299 3291233260800 49 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 267128767078943 14325092767632000 61 NB :=
  (chkN_sound [] sk_nil 2 267128767078943 14325092767632000 61 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 79340413537 4251176295200 63 NB :=
  (chkN_sound [] sk_nil 2 79340413537 4251176295200 63 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 4839765225757 259390321366800 63 NB :=
  (chkN_sound [] sk_nil 2 4839765225757 259390321366800 63 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 295225678771177 15822878170734400 63 NB :=
  (chkN_sound [] sk_nil 2 295225678771177 15822878170734400 63 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 87144388639 4662580452800 69 NB :=
  (chkN_sound [] sk_nil 2 87144388639 4662580452800 69 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 391191160600471 20934986233072000 69 NB :=
  (chkN_sound [] sk_nil 2 391191160600471 20934986233072000 69 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 6556639748197 350584909634800 73 NB :=
  (chkN_sound [] sk_nil 2 6556639748197 350584909634800 73 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 6931230553093 370469443918800 75 NB :=
  (chkN_sound [] sk_nil 2 6931230553093 370469443918800 75 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 133968239251 7131005398400 105 NB :=
  (chkN_sound [] sk_nil 2 133968239251 7131005398400 105 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 1421269050213859 75659967277024000 105 NB :=
  (chkN_sound [] sk_nil 2 1421269050213859 75659967277024000 105 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 146974864421 7816678994400 115 NB :=
  (chkN_sound [] sk_nil 2 146974864421 7816678994400 115 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 16608159679573 883353293726800 115 NB :=
  (chkN_sound [] sk_nil 2 16608159679573 883353293726800 115 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 1876722043791749 99818990758488000 115 NB :=
  (chkN_sound [] sk_nil 2 1876722043791749 99818990758488000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near160 : Good 3 1300662517 68567359600 39 NB :=
  (good_split (chkN_sound [(2, 2404924993933, 129798011722800, 45), (2, 61131138299, 3291233260800, 49), (2, 267128767078943, 14325092767632000, 61), (2, 79340413537, 4251176295200, 63), (2, 4839765225757, 259390321366800, 63), (2, 295225678771177, 15822878170734400, 63), (2, 87144388639, 4662580452800, 69), (2, 391191160600471, 20934986233072000, 69), (2, 6556639748197, 350584909634800, 73), (2, 6931230553093, 370469443918800, 75)] (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 sk_nil)))))))))) 3 1300662517 68567359600 39 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 133968239251, 7131005398400, 105), (2, 1421269050213859, 75659967277024000, 105), (2, 146974864421, 7816678994400, 115), (2, 16608159679573, 883353293726800, 115), (2, 1876722043791749, 99818990758488000, 115)] (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 sk_nil))))) 3 1300662517 68567359600 75 NB (by decide +kernel) rfl (by decide)))

private theorem near161 : Good 2 119300668046791 6387735220336000 69 NB :=
  (chkN_sound [] sk_nil 2 119300668046791 6387735220336000 69 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 140667951876067 7514982612160000 81 NB :=
  (chkN_sound [] sk_nil 2 140667951876067 7514982612160000 81 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 179841305563073 9581602830504000 103 NB :=
  (chkN_sound [] sk_nil 2 179841305563073 9581602830504000 103 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 183402519534619 9769477395808000 105 NB :=
  (chkN_sound [] sk_nil 2 183402519534619 9769477395808000 105 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 201208589392349 10708850222328000 115 NB :=
  (chkN_sound [] sk_nil 2 201208589392349 10708850222328000 115 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 3 1780606985773 93937282652000 39 NB :=
  (chkN_sound [(2, 119300668046791, 6387735220336000, 69), (2, 140667951876067, 7514982612160000, 81), (2, 179841305563073, 9581602830504000, 103), (2, 183402519534619, 9769477395808000, 105), (2, 201208589392349, 10708850222328000, 115)] (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 sk_nil))))) 3 1780606985773 93937282652000 39 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 130534806583489 7016986901406200 49 NB :=
  (chkN_sound [] sk_nil 2 130534806583489 7016986901406200 49 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 205700163747001 11008928054000600 61 NB :=
  (chkN_sound [] sk_nil 2 205700163747001 11008928054000600 61 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 3604627977181 192757283069200 63 NB :=
  (chkN_sound [] sk_nil 2 3604627977181 192757283069200 63 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 219882306608041 11761303255657800 63 NB :=
  (chkN_sound [] sk_nil 2 219882306608041 11761303255657800 63 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 3959181548707 211411213688800 69 NB :=
  (chkN_sound [] sk_nil 2 3959181548707 211411213688800 69 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 297884092343761 15896257876335800 73 NB :=
  (chkN_sound [] sk_nil 2 297884092343761 15896257876335800 73 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 4313735120233 230065144308400 75 NB :=
  (chkN_sound [] sk_nil 2 4313735120233 230065144308400 75 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 4668288691759 248719074928000 81 NB :=
  (chkN_sound [] sk_nil 2 4668288691759 248719074928000 81 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 407086592373769 21678976368411800 85 NB :=
  (chkN_sound [] sk_nil 2 407086592373769 21678976368411800 85 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 468069806676241 24906106365602600 91 NB :=
  (chkN_sound [] sk_nil 2 468069806676241 24906106365602600 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near177 : Good 3 59092261921 3108988436600 43 NB :=
  (good_split (chkN_sound [(2, 130534806583489, 7016986901406200, 49), (2, 205700163747001, 11008928054000600, 61), (2, 3604627977181, 192757283069200, 63), (2, 219882306608041, 11761303255657800, 63), (2, 3959181548707, 211411213688800, 69), (2, 297884092343761, 15896257876335800, 73), (2, 4313735120233, 230065144308400, 75), (2, 4668288691759, 248719074928000, 81), (2, 407086592373769, 21678976368411800, 85), (2, 468069806676241, 24906106365602600, 91)] (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 sk_nil)))))))))) 3 59092261921 3108988436600 43 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 59092261921 3108988436600 91 NB (by decide +kernel) rfl (by decide)))

private theorem near178 : Good 2 663044320624609 35192339862631800 103 NB :=
  (chkN_sound [] sk_nil 2 663044320624609 35192339862631800 103 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 6694791199327 355236663662400 105 NB :=
  (chkN_sound [] sk_nil 2 6694791199327 355236663662400 105 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 3 64997972809 3415737150600 45 NB :=
  (chkN_sound [(2, 663044320624609, 35192339862631800, 103), (2, 6694791199327, 355236663662400, 105)] (sk_cons near178 (sk_cons near179 sk_nil)) 3 64997972809 3415737150600 45 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 3 1652192927 86611401600 49 NB :=
  (chkN_sound [] sk_nil 3 1652192927 86611401600 49 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 3 77653067569 4072540279400 49 NB :=
  (chkN_sound [] sk_nil 3 77653067569 4072540279400 49 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 3 122367735721 6389395272200 61 NB :=
  (chkN_sound [] sk_nil 3 122367735721 6389395272200 61 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 3 7219696407539 376976125464000 61 NB :=
  (chkN_sound [] sk_nil 3 7219696407539 376976125464000 61 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 3 2144335501 111873060400 63 NB :=
  (chkN_sound [] sk_nil 3 2144335501 111873060400 63 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 3 130804465561 6826061088600 63 NB :=
  (chkN_sound [] sk_nil 3 130804465561 6826061088600 63 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 3 2355253747 122699485600 69 NB :=
  (chkN_sound [] sk_nil 3 2355253747 122699485600 69 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 3 10572734070283 550920690344000 69 NB :=
  (chkN_sound [] sk_nil 3 10572734070283 550920690344000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near189 : Good 4 35153041 1804404200 17 NB :=
  (good_split (chkN_sound [(3, 808519943, 43305700800, 25), (3, 427707049847, 22952021424000, 25), (3, 1019438189, 54132126000, 31), (3, 29563707481, 1571636058200, 31), (3, 857347516949, 45579250092000, 31), (3, 1089744271, 57740934400, 33), (3, 33782072401, 1791773370600, 33), (3, 1047244244431, 55546778892800, 33), (3, 1300662517, 68567359600, 39), (3, 1780606985773, 93937282652000, 39)] (sk_cons near72 (sk_cons near75 (sk_cons near86 (sk_cons near102 (sk_cons near109 (sk_cons near130 (sk_cons near135 (sk_cons near144 (sk_cons near160 (sk_cons near166 sk_nil)))))))))) 4 35153041 1804404200 17 39 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 59092261921, 3108988436600, 43), (3, 64997972809, 3415737150600, 45), (3, 1652192927, 86611401600, 49), (3, 77653067569, 4072540279400, 49), (3, 122367735721, 6389395272200, 61), (3, 7219696407539, 376976125464000, 61), (3, 2144335501, 111873060400, 63), (3, 130804465561, 6826061088600, 63), (3, 2355253747, 122699485600, 69), (3, 10572734070283, 550920690344000, 69)] (sk_cons near177 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 sk_nil)))))))))) 4 35153041 1804404200 39 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 35153041 1804404200 69 NB (by decide +kernel) rfl (by decide))))

private theorem near190 : Good 2 12424525964081 670722824232960 129 NB :=
  (chkN_sound [] sk_nil 2 12424525964081 670722824232960 129 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 14772467878553 796483353776640 153 NB :=
  (chkN_sound [] sk_nil 2 14772467878553 796483353776640 153 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 15359453357171 827923486162560 159 NB :=
  (chkN_sound [] sk_nil 2 15359453357171 827923486162560 159 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 15946438835789 859363618548480 165 NB :=
  (chkN_sound [] sk_nil 2 15946438835789 859363618548480 165 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 20642322664733 1110884677635840 213 NB :=
  (chkN_sound [] sk_nil 2 20642322664733 1110884677635840 213 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 26512177450913 1425286001495040 273 NB :=
  (chkN_sound [] sk_nil 2 26512177450913 1425286001495040 273 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 27099162929531 1456726133880960 279 NB :=
  (chkN_sound [] sk_nil 2 27099162929531 1456726133880960 279 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near197 : Good 3 97830913103 5240022064320 25 NB :=
  (good_split (chkN_sound [(2, 12424525964081, 670722824232960, 129), (2, 14772467878553, 796483353776640, 153), (2, 15359453357171, 827923486162560, 159), (2, 15946438835789, 859363618548480, 165), (2, 20642322664733, 1110884677635840, 213), (2, 26512177450913, 1425286001495040, 273), (2, 27099162929531, 1456726133880960, 279)] (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 sk_nil))))))) 3 97830913103 5240022064320 25 283 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 97830913103 5240022064320 283 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near198 : Good 2 7524473273009 406101709984800 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 7524473273009 406101709984800 63 1783 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7524473273009 406101709984800 1783 NB (by decide +kernel) rfl (by decide)))

private theorem near199 : Good 2 8264585398223 445401875467200 69 NB :=
  (chkN_sound [] sk_nil 2 8264585398223 445401875467200 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near200 : Good 3 123352020869 6550027580400 31 NB :=
  (good_split (chkN_sound [(2, 7524473273009, 406101709984800, 63), (2, 8264585398223, 445401875467200, 69)] (sk_cons near198 (sk_cons near199 sk_nil)) 3 123352020869 6550027580400 31 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 123352020869 6550027580400 89 NB (by decide +kernel) rfl (by decide)))

private theorem near201 : Good 2 404224572387713 21679281285607920 115 NB :=
  (chkN_sound [] sk_nil 2 404224572387713 21679281285607920 115 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 490077578912537 26243340503630640 139 NB :=
  (chkN_sound [] sk_nil 2 490077578912537 26243340503630640 139 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near203 : Good 3 3577208605201 190169134084280 31 NB :=
  (good_split (chkN_sound [(2, 404224572387713, 21679281285607920, 115), (2, 490077578912537, 26243340503630640, 139)] (sk_cons near201 (sk_cons near202 sk_nil)) 3 3577208605201 190169134084280 31 139 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3577208605201 190169134084280 139 NB (by decide +kernel) rfl (by decide)))

private theorem near204 : Good 2 7779684350669 419201765145600 61 NB :=
  (chkN_sound [] sk_nil 2 7779684350669 419201765145600 61 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 9625711145743 517015510346240 75 NB :=
  (chkN_sound [] sk_nil 2 9625711145743 517015510346240 75 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 10416865486489 558935686860800 81 NB :=
  (chkN_sound [] sk_nil 2 10416865486489 558935686860800 81 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 908377042233199 48718231806004480 85 NB :=
  (chkN_sound [] sk_nil 2 908377042233199 48718231806004480 85 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 1044455588841511 55970422343023360 91 NB :=
  (chkN_sound [] sk_nil 2 1044455588841511 55970422343023360 91 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 1240661865346519 66422519687320320 99 NB :=
  (chkN_sound [] sk_nil 2 1240661865346519 66422519687320320 99 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 13317764735891 712643000747520 103 NB :=
  (chkN_sound [] sk_nil 2 13317764735891 712643000747520 103 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 1345094238324991 71983929771585280 103 NB :=
  (chkN_sound [] sk_nil 2 1345094238324991 71983929771585280 103 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 13581482849473 726616392919040 105 NB :=
  (chkN_sound [] sk_nil 2 13581482849473 726616392919040 105 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 14900073417383 796483353776640 115 NB :=
  (chkN_sound [] sk_nil 2 14900073417383 796483353776640 115 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 1683708296164279 90009605672846080 115 NB :=
  (chkN_sound [] sk_nil 2 1683708296164279 90009605672846080 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near215 : Good 3 131859056791 6986696085760 33 NB :=
  (good_split (chkN_sound [(2, 7779684350669, 419201765145600, 61), (2, 9625711145743, 517015510346240, 75), (2, 10416865486489, 558935686860800, 81), (2, 908377042233199, 48718231806004480, 85), (2, 1044455588841511, 55970422343023360, 91), (2, 1240661865346519, 66422519687320320, 99), (2, 13317764735891, 712643000747520, 103), (2, 1345094238324991, 71983929771585280, 103), (2, 13581482849473, 726616392919040, 105), (2, 14900073417383, 796483353776640, 115), (2, 1683708296164279, 90009605672846080, 115)] (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 sk_nil))))))))))) 3 131859056791 6986696085760 33 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 131859056791 6986696085760 115 NB (by decide +kernel) rfl (by decide)))

private theorem near216 : Good 3 4087630760521 216805912911240 33 NB :=
  (chkN_sound [] sk_nil 3 4087630760521 216805912911240 33 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 7396867734179 398241676888320 49 NB :=
  (chkN_sound [] sk_nil 2 7396867734179 398241676888320 49 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 793353409531837 42421035290207920 73 NB :=
  (chkN_sound [] sk_nil 2 793353409531837 42421035290207920 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near219 : Good 3 157380164557 8296701601840 39 NB :=
  (good_split (chkN_sound [(2, 7396867734179, 398241676888320, 49), (2, 793353409531837, 42421035290207920, 73)] (sk_cons near217 (sk_cons near218 sk_nil)) 3 157380164557 8296701601840 39 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 157380164557 8296701601840 73 NB (by decide +kernel) rfl (by decide)))

private theorem near220 : Good 3 7150163692441 376189917367640 43 NB :=
  (chkN_sound [] sk_nil 3 7150163692441 376189917367640 43 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 3 199915344167 10480044128640 49 NB :=
  (chkN_sound [] sk_nil 3 199915344167 10480044128640 49 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 3 259464595621 13536723666160 63 NB :=
  (chkN_sound [] sk_nil 3 259464595621 13536723666160 63 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 3 15827340332881 825958477888440 63 NB :=
  (chkN_sound [] sk_nil 3 15827340332881 825958477888440 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near224 : Good 4 4253517961 218334252680 17 NB :=
  (good_split (chkN_sound [(3, 97830913103, 5240022064320, 25), (3, 123352020869, 6550027580400, 31), (3, 3577208605201, 190169134084280, 31), (3, 131859056791, 6986696085760, 33), (3, 4087630760521, 216805912911240, 33), (3, 157380164557, 8296701601840, 39), (3, 7150163692441, 376189917367640, 43), (3, 199915344167, 10480044128640, 49), (3, 259464595621, 13536723666160, 63), (3, 15827340332881, 825958477888440, 63)] (sk_cons near197 (sk_cons near200 (sk_cons near203 (sk_cons near215 (sk_cons near216 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 sk_nil)))))))))) 4 4253517961 218334252680 17 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4253517961 218334252680 63 NB (by decide +kernel) rfl (by decide)))

private theorem near225 : Good 2 184207102337027 9837268547665920 129 NB :=
  (chkN_sound [] sk_nil 2 184207102337027 9837268547665920 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near226 : Good 3 1450449624701 76853660528640 33 NB :=
  (good_split (chkN_sound [(2, 184207102337027, 9837268547665920, 129)] (sk_cons near225 sk_nil) 3 1450449624701 76853660528640 33 137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1450449624701 76853660528640 137 NB (by decide +kernel) rfl (by decide)))

private theorem near227 : Good 4 46788697571 2401676891520 17 NB :=
  (chkN_sound [(3, 1450449624701, 76853660528640, 33)] (sk_cons near226 sk_nil) 4 46788697571 2401676891520 17 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 4 5661432406091 290602905218400 17 NB :=
  (chkN_sound [] sk_nil 4 5661432406091 290602905218400 17 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 4 62275756467001 3196631957514440 17 NB :=
  (chkN_sound [] sk_nil 4 62275756467001 3196631957514440 17 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 15107054522791 814148999414400 75 NB :=
  (chkN_sound [] sk_nil 2 15107054522791 814148999414400 75 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 26282135950609 1408257728716800 129 NB :=
  (chkN_sound [] sk_nil 2 26282135950609 1408257728716800 129 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 32490514521619 1738318133884800 159 NB :=
  (chkN_sound [] sk_nil 2 32490514521619 1738318133884800 159 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 33732190235821 1804330214918400 165 NB :=
  (chkN_sound [] sk_nil 2 33732190235821 1804330214918400 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near234 : Good 3 206945952367 11002013505600 31 NB :=
  (good_split (chkN_sound [(2, 15107054522791, 814148999414400, 75), (2, 26282135950609, 1408257728716800, 129), (2, 32490514521619, 1738318133884800, 159), (2, 33732190235821, 1804330214918400, 165)] (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 sk_nil)))) 3 206945952367 11002013505600 31 185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 206945952367 11002013505600 185 NB (by decide +kernel) rfl (by decide)))

private theorem near235 : Good 2 26553798651457 1431297536563200 61 NB :=
  (chkN_sound [] sk_nil 2 26553798651457 1431297536563200 61 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 556859322481 29911329484800 75 NB :=
  (chkN_sound [] sk_nil 2 556859322481 29911329484800 75 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 602628581863 32336572416000 81 NB :=
  (chkN_sound [] sk_nil 2 602628581863 32336572416000 81 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 60423050594137 3238103520307200 91 NB :=
  (chkN_sound [] sk_nil 2 60423050594137 3238103520307200 91 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 77815369159297 4164546320025600 103 NB :=
  (chkN_sound [] sk_nil 2 77815369159297 4164546320025600 103 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 785705619391 42037544140800 105 NB :=
  (chkN_sound [] sk_nil 2 785705619391 42037544140800 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near241 : Good 3 7628209897 404207155200 33 NB :=
  (good_split (chkN_sound [(2, 26553798651457, 1431297536563200, 61), (2, 556859322481, 29911329484800, 75), (2, 602628581863, 32336572416000, 81), (2, 60423050594137, 3238103520307200, 91), (2, 77815369159297, 4164546320025600, 103), (2, 785705619391, 42037544140800, 105)] (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 sk_nil)))))) 3 7628209897 404207155200 33 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7628209897 404207155200 111 NB (by decide +kernel) rfl (by decide)))

private theorem near242 : Good 3 7330709711017 388847283302400 33 NB :=
  (chkN_sound [] sk_nil 3 7330709711017 388847283302400 33 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 62721848557291 3347012085686400 85 NB :=
  (chkN_sound [] sk_nil 2 62721848557291 3347012085686400 85 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 72117834580099 3845247930364800 91 NB :=
  (chkN_sound [] sk_nil 2 72117834580099 3845247930364800 91 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 937777674757 49919583667200 105 NB :=
  (chkN_sound [] sk_nil 2 937777674757 49919583667200 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near246 : Good 3 9104637619 479995996800 39 NB :=
  (good_split (chkN_sound [(2, 62721848557291, 3347012085686400, 85), (2, 72117834580099, 3845247930364800, 91), (2, 937777674757, 49919583667200, 105)] (sk_cons near243 (sk_cons near244 (sk_cons near245 sk_nil))) 3 9104637619 479995996800 39 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9104637619 479995996800 111 NB (by decide +kernel) rfl (by decide)))

private theorem near247 : Good 3 413645833447 21764029012800 43 NB :=
  (chkN_sound [] sk_nil 3 413645833447 21764029012800 43 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 3 856574150047 44728048017600 61 NB :=
  (chkN_sound [] sk_nil 3 856574150047 44728048017600 61 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 3 15010348507 783151363200 63 NB :=
  (chkN_sound [] sk_nil 3 15010348507 783151363200 63 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 3 16486776229 858940204800 69 NB :=
  (chkN_sound [] sk_nil 3 16486776229 858940204800 69 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 4 246071287 12631473600 17 NB :=
  (chkN_sound [(3, 206945952367, 11002013505600, 31), (3, 7628209897, 404207155200, 33), (3, 7330709711017, 388847283302400, 33), (3, 9104637619, 479995996800, 39), (3, 413645833447, 21764029012800, 43), (3, 856574150047, 44728048017600, 61), (3, 15010348507, 783151363200, 63), (3, 16486776229, 858940204800, 69)] (sk_cons near234 (sk_cons near241 (sk_cons near242 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 sk_nil)))))))) 4 246071287 12631473600 17 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 95070379946311 5086574163640320 105 NB :=
  (chkN_sound [] sk_nil 2 95070379946311 5086574163640320 105 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 3 923013397537 48909366958080 33 NB :=
  (chkN_sound [(2, 95070379946311, 5086574163640320, 105)] (sk_cons near252 sk_nil) 3 923013397537 48909366958080 33 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 4 29774625727 1528417717440 17 NB :=
  (chkN_sound [(3, 923013397537, 48909366958080, 33)] (sk_cons near253 sk_nil) 4 29774625727 1528417717440 17 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 4 435930295269007 22377564949283520 17 NB :=
  (chkN_sound [] sk_nil 4 435930295269007 22377564949283520 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near256 : Good 2 3860416637 208191417600 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 3860416637 208191417600 159 1239 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3860416637 208191417600 1239 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near257 : Good 2 4007948483 216097420800 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 4007948483 216097420800 165 1161 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4007948483 216097420800 1161 NB (by decide +kernel) rfl (by decide)))

private theorem near258 : Good 2 685752608849 36969788630400 169 NB :=
  (chkN_sound [] sk_nil 2 685752608849 36969788630400 169 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 735913436489 39665735721600 175 NB :=
  (chkN_sound [] sk_nil 2 735913436489 39665735721600 175 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 4745607713 255627436800 195 NB :=
  (chkN_sound [] sk_nil 2 4745607713 255627436800 195 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 4893139559 263533440000 201 NB :=
  (chkN_sound [] sk_nil 2 4893139559 263533440000 201 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 5188203251 279345446400 213 NB :=
  (chkN_sound [] sk_nil 2 5188203251 279345446400 213 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 230983996937771 12437017964620800 213 NB :=
  (chkN_sound [] sk_nil 2 230983996937771 12437017964620800 213 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 1267028082089 68198501270400 229 NB :=
  (chkN_sound [] sk_nil 2 1267028082089 68198501270400 229 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 5630798789 303063456000 231 NB :=
  (chkN_sound [] sk_nil 2 5630798789 303063456000 231 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 295284719293949 15893253759552000 231 NB :=
  (chkN_sound [] sk_nil 2 295284719293949 15893253759552000 231 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 6663521711 358405478400 273 NB :=
  (chkN_sound [] sk_nil 2 6663521711 358405478400 273 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 6811053557 366311481600 279 NB :=
  (chkN_sound [] sk_nil 2 6811053557 366311481600 279 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 1941543682001 104415901929600 283 NB :=
  (chkN_sound [] sk_nil 2 1941543682001 104415901929600 283 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 6958585403 374217484800 285 NB :=
  (chkN_sound [] sk_nil 2 6958585403 374217484800 285 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 7106117249 382123488000 291 NB :=
  (chkN_sound [] sk_nil 2 7106117249 382123488000 291 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 2110910241209 113507805609600 295 NB :=
  (chkN_sound [] sk_nil 2 2110910241209 113507805609600 295 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 7696244633 413747500800 315 NB :=
  (chkN_sound [] sk_nil 2 7696244633 413747500800 315 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 2565308326889 137897825481600 325 NB :=
  (chkN_sound [] sk_nil 2 2565308326889 137897825481600 325 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 8138840171 437465510400 333 NB :=
  (chkN_sound [] sk_nil 2 8138840171 437465510400 333 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 8286372017 445371513600 339 NB :=
  (chkN_sound [] sk_nil 2 8286372017 445371513600 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near277 : Good 3 24588641 1317667200 21 NB :=
  (good_split (chkN_sound [(2, 3860416637, 208191417600, 159), (2, 4007948483, 216097420800, 165), (2, 685752608849, 36969788630400, 169), (2, 735913436489, 39665735721600, 175), (2, 4745607713, 255627436800, 195), (2, 4893139559, 263533440000, 201), (2, 5188203251, 279345446400, 213), (2, 230983996937771, 12437017964620800, 213), (2, 1267028082089, 68198501270400, 229), (2, 5630798789, 303063456000, 231), (2, 295284719293949, 15893253759552000, 231)] (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 sk_nil))))))))))) 3 24588641 1317667200 21 231 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6663521711, 358405478400, 273), (2, 6811053557, 366311481600, 279), (2, 1941543682001, 104415901929600, 283), (2, 6958585403, 374217484800, 285), (2, 7106117249, 382123488000, 291), (2, 2110910241209, 113507805609600, 295), (2, 7696244633, 413747500800, 315), (2, 2565308326889, 137897825481600, 325), (2, 8138840171, 437465510400, 333), (2, 8286372017, 445371513600, 339)] (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 sk_nil)))))))))) 3 24588641 1317667200 231 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24588641 1317667200 339 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near278 : Good 2 1872941373611 101123051596800 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 1872941373611 101123051596800 213 1933 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1872941373611 101123051596800 1933 3653 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1872941373611 101123051596800 3653 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near279 : Good 2 2032718362829 109708971072000 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 2032718362829 109708971072000 231 1929 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2032718362829 109708971072000 1929 2925 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2032718362829 109708971072000 2925 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near280 : Good 2 2405531337671 129742783180800 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 2405531337671 129742783180800 273 1501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2405531337671 129742783180800 1501 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near281 : Good 2 2458790334077 132604756339200 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 2458790334077 132604756339200 279 1455 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2458790334077 132604756339200 1455 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near282 : Good 2 2512049330483 135466729497600 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 2512049330483 135466729497600 285 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2512049330483 135466729497600 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near283 : Good 2 2565308326889 138328702656000 291 NB :=
  (chkN_sound [] sk_nil 2 2565308326889 138328702656000 291 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 2778344312513 149776595289600 315 NB :=
  (chkN_sound [] sk_nil 2 2778344312513 149776595289600 315 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 2938121301731 158362514764800 333 NB :=
  (chkN_sound [] sk_nil 2 2938121301731 158362514764800 333 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 2991380298137 161224487923200 339 NB :=
  (chkN_sound [] sk_nil 2 2991380298137 161224487923200 339 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 3204416283761 172672380556800 363 NB :=
  (chkN_sound [] sk_nil 2 3204416283761 172672380556800 363 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 3257675280167 175534353715200 369 NB :=
  (chkN_sound [] sk_nil 2 3257675280167 175534353715200 369 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 3737006247821 201292112140800 423 NB :=
  (chkN_sound [] sk_nil 2 3737006247821 201292112140800 423 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 4056560226257 218463951091200 459 NB :=
  (chkN_sound [] sk_nil 2 4056560226257 218463951091200 459 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 4109819222663 221325924249600 465 NB :=
  (chkN_sound [] sk_nil 2 4109819222663 221325924249600 465 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 4322855208287 232773816883200 489 NB :=
  (chkN_sound [] sk_nil 2 4322855208287 232773816883200 489 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 4429373201099 238497763200000 501 NB :=
  (chkN_sound [] sk_nil 2 4429373201099 238497763200000 501 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 4642409186723 249945655833600 525 NB :=
  (chkN_sound [] sk_nil 2 4642409186723 249945655833600 525 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 4695668183129 252807628992000 531 NB :=
  (chkN_sound [] sk_nil 2 4695668183129 252807628992000 531 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 4802186175941 258531575308800 543 NB :=
  (chkN_sound [] sk_nil 2 4802186175941 258531575308800 543 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 4855445172347 261393548467200 549 NB :=
  (chkN_sound [] sk_nil 2 4855445172347 261393548467200 549 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near298 : Good 3 8876499401 476995526400 21 NB :=
  (good_split (chkN_sound [(2, 1872941373611, 101123051596800, 213), (2, 2032718362829, 109708971072000, 231), (2, 2405531337671, 129742783180800, 273), (2, 2458790334077, 132604756339200, 279), (2, 2512049330483, 135466729497600, 285), (2, 2565308326889, 138328702656000, 291), (2, 2778344312513, 149776595289600, 315), (2, 2938121301731, 158362514764800, 333), (2, 2991380298137, 161224487923200, 339), (2, 3204416283761, 172672380556800, 363)] (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 sk_nil)))))))))) 3 8876499401 476995526400 21 363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 3257675280167, 175534353715200, 369), (2, 3737006247821, 201292112140800, 423), (2, 4056560226257, 218463951091200, 459), (2, 4109819222663, 221325924249600, 465), (2, 4322855208287, 232773816883200, 489), (2, 4429373201099, 238497763200000, 501), (2, 4642409186723, 249945655833600, 525), (2, 4695668183129, 252807628992000, 531), (2, 4802186175941, 258531575308800, 543), (2, 4855445172347, 261393548467200, 549)] (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 sk_nil)))))))))) 3 8876499401 476995526400 363 549 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8876499401 476995526400 549 NB (by decide +kernel) rfl (by decide))))

private theorem near299 : Good 2 38621648893751 2084485603540800 231 NB :=
  (chkN_sound [] sk_nil 2 38621648893751 2084485603540800 231 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 45705095415749 2465130800709120 273 NB :=
  (chkN_sound [] sk_nil 2 45705095415749 2465130800709120 273 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 46717016347463 2519508686018880 279 NB :=
  (chkN_sound [] sk_nil 2 46717016347463 2519508686018880 279 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 47728937279177 2573886571328640 285 NB :=
  (chkN_sound [] sk_nil 2 47728937279177 2573886571328640 285 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 48740858210891 2628264456638400 291 NB :=
  (chkN_sound [] sk_nil 2 48740858210891 2628264456638400 291 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 52788541937747 2845775997877440 315 NB :=
  (chkN_sound [] sk_nil 2 52788541937747 2845775997877440 315 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 55824304732889 3008909653806720 333 NB :=
  (chkN_sound [] sk_nil 2 55824304732889 3008909653806720 333 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 56836225664603 3063287539116480 339 NB :=
  (chkN_sound [] sk_nil 2 56836225664603 3063287539116480 339 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 60883909391459 3280799080355520 363 NB :=
  (chkN_sound [] sk_nil 2 60883909391459 3280799080355520 363 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 61895830323173 3335176965665280 369 NB :=
  (chkN_sound [] sk_nil 2 61895830323173 3335176965665280 369 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 89217695479451 4803379869028800 531 NB :=
  (chkN_sound [] sk_nil 2 89217695479451 4803379869028800 531 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 91241537342879 4912135639648320 543 NB :=
  (chkN_sound [] sk_nil 2 91241537342879 4912135639648320 543 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 92253458274593 4966513524958080 549 NB :=
  (chkN_sound [] sk_nil 2 92253458274593 4966513524958080 549 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near312 : Good 3 168653488619 9062980884960 21 NB :=
  (good_split (chkN_sound [(2, 38621648893751, 2084485603540800, 231), (2, 45705095415749, 2465130800709120, 273), (2, 46717016347463, 2519508686018880, 279), (2, 47728937279177, 2573886571328640, 285), (2, 48740858210891, 2628264456638400, 291), (2, 52788541937747, 2845775997877440, 315), (2, 55824304732889, 3008909653806720, 333), (2, 56836225664603, 3063287539116480, 339), (2, 60883909391459, 3280799080355520, 363), (2, 61895830323173, 3335176965665280, 369)] (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 sk_nil)))))))))) 3 168653488619 9062980884960 21 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 168653488619 9062980884960 369 449 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 89217695479451, 4803379869028800, 531), (2, 91241537342879, 4912135639648320, 543), (2, 92253458274593, 4966513524958080, 549)] (sk_cons near309 (sk_cons near310 (sk_cons near311 sk_nil))) 3 168653488619 9062980884960 449 553 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 168653488619 9062980884960 553 NB (by decide +kernel) rfl (by decide)))))

private theorem near313 : Good 2 26437180088627 1426342724687040 75 NB :=
  (chkN_sound [] sk_nil 2 26437180088627 1426342724687040 75 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 28610099000021 1541992134796800 81 NB :=
  (chkN_sound [] sk_nil 2 28610099000021 1541992134796800 81 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 3 362153151899 19274901684960 25 NB :=
  (chkN_sound [(2, 26437180088627, 1426342724687040, 75), (2, 28610099000021, 1541992134796800, 81)] (sk_cons near313 (sk_cons near314 sk_nil)) 3 362153151899 19274901684960 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near316 : Good 2 1484377433 80114165760 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 1484377433 80114165760 39 1759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1484377433 80114165760 1759 2591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1484377433 80114165760 2591 3435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1484377433 80114165760 3435 NB (by decide +kernel) rfl (by decide)))))

private theorem near317 : Good 2 67438877429 3632544936960 43 NB :=
  (chkN_sound [] sk_nil 2 67438877429 3632544936960 43 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 88621344581 4758359792640 49 NB :=
  (chkN_sound [] sk_nil 2 88621344581 4758359792640 49 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 555471727602869 29677249113369600 63 NB :=
  (chkN_sound [] sk_nil 2 555471727602869 29677249113369600 63 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 2687926703 143362191360 69 NB :=
  (chkN_sound [] sk_nil 2 2687926703 143362191360 69 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 12066102969767 643696239206400 69 NB :=
  (chkN_sound [] sk_nil 2 12066102969767 643696239206400 69 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 808428898974389 43127650135096320 69 NB :=
  (chkN_sound [] sk_nil 2 808428898974389 43127650135096320 69 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 202236395669 10779571829760 73 NB :=
  (chkN_sound [] sk_nil 2 202236395669 10779571829760 73 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 2928636557 156011796480 75 NB :=
  (chkN_sound [] sk_nil 2 2928636557 156011796480 75 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 15606704212253 831542875238400 75 NB :=
  (chkN_sound [] sk_nil 2 15606704212253 831542875238400 75 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 1139289407494469 60702632000670720 75 NB :=
  (chkN_sound [] sk_nil 2 1139289407494469 60702632000670720 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near327 : Good 3 40118309 2108267520 33 NB :=
  (good_split (chkN_sound [(2, 1484377433, 80114165760, 39), (2, 67438877429, 3632544936960, 43), (2, 88621344581, 4758359792640, 49), (2, 555471727602869, 29677249113369600, 63), (2, 2687926703, 143362191360, 69), (2, 12066102969767, 643696239206400, 69), (2, 808428898974389, 43127650135096320, 69), (2, 202236395669, 10779571829760, 73), (2, 2928636557, 156011796480, 75), (2, 15606704212253, 831542875238400, 75), (2, 1139289407494469, 60702632000670720, 75)] (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 sk_nil))))))))))) 3 40118309 2108267520 33 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40118309 2108267520 75 NB (by decide +kernel) rfl (by decide)))

private theorem near328 : Good 2 2583097561583 137914428088320 69 NB :=
  (chkN_sound [] sk_nil 2 2583097561583 137914428088320 69 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 194349176237909 10369948100229120 73 NB :=
  (chkN_sound [] sk_nil 2 194349176237909 10369948100229120 73 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 2814419731277 150083348213760 75 NB :=
  (chkN_sound [] sk_nil 2 2814419731277 150083348213760 75 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 3045741900971 162252268339200 81 NB :=
  (chkN_sound [] sk_nil 2 3045741900971 162252268339200 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near332 : Good 3 38553694949 2028153354240 33 NB :=
  (good_split (chkN_sound [(2, 2583097561583, 137914428088320, 69), (2, 194349176237909, 10369948100229120, 73), (2, 2814419731277, 150083348213760, 75), (2, 3045741900971, 162252268339200, 81)] (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 sk_nil)))) 3 38553694949 2028153354240 33 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38553694949 2028153354240 89 NB (by decide +kernel) rfl (by decide)))

private theorem near333 : Good 2 662982384558263 35241733322126400 63 NB :=
  (chkN_sound [] sk_nil 2 662982384558263 35241733322126400 63 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 3208170581 170242602240 69 NB :=
  (chkN_sound [] sk_nil 2 3208170581 170242602240 69 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 14401477738109 764389284057600 69 NB :=
  (chkN_sound [] sk_nil 2 14401477738109 764389284057600 69 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 964899008453303 51214084535426880 69 NB :=
  (chkN_sound [] sk_nil 2 964899008453303 51214084535426880 69 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 241378923863 12800741547840 73 NB :=
  (chkN_sound [] sk_nil 2 241378923863 12800741547840 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near338 : Good 3 47883143 2503567680 39 NB :=
  (good_split (chkN_sound [(2, 662982384558263, 35241733322126400, 63), (2, 3208170581, 170242602240, 69), (2, 14401477738109, 764389284057600, 69), (2, 964899008453303, 51214084535426880, 69), (2, 241378923863, 12800741547840, 73)] (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 sk_nil))))) 3 47883143 2503567680 39 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 47883143 2503567680 77 NB (by decide +kernel) rfl (by decide)))

private theorem near339 : Good 3 65552022767 3429887721600 39 NB :=
  (chkN_sound [] sk_nil 3 65552022767 3429887721600 39 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 3 2175447659 113517029280 43 NB :=
  (chkN_sound [] sk_nil 3 2175447659 113517029280 43 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 4 1294139 65883360 17 NB :=
  (chkN_sound [(3, 24588641, 1317667200, 21), (3, 8876499401, 476995526400, 21), (3, 168653488619, 9062980884960, 21), (3, 362153151899, 19274901684960, 25), (3, 40118309, 2108267520, 33), (3, 38553694949, 2028153354240, 33), (3, 47883143, 2503567680, 39), (3, 65552022767, 3429887721600, 39), (3, 2175447659, 113517029280, 43)] (sk_cons near277 (sk_cons near298 (sk_cons near312 (sk_cons near315 (sk_cons near327 (sk_cons near332 (sk_cons near338 (sk_cons near339 (sk_cons near340 sk_nil))))))))) 4 1294139 65883360 17 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 16897871869109 910775785175040 61 NB :=
  (chkN_sound [] sk_nil 2 16897871869109 910775785175040 61 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 354365023397 19033439170560 75 NB :=
  (chkN_sound [] sk_nil 2 354365023397 19033439170560 75 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 383490915731 20576690995200 81 NB :=
  (chkN_sound [] sk_nil 2 383490915731 20576690995200 81 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 33441378714821 1793515828869120 85 NB :=
  (chkN_sound [] sk_nil 2 33441378714821 1793515828869120 85 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 38451032196269 2060498394531840 91 NB :=
  (chkN_sound [] sk_nil 2 38451032196269 2060498394531840 91 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 49518871283189 2650020591544320 103 NB :=
  (chkN_sound [] sk_nil 2 49518871283189 2650020591544320 103 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 499994485067 26749698293760 105 NB :=
  (chkN_sound [] sk_nil 2 499994485067 26749698293760 105 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 616498054403 32922705592320 129 NB :=
  (chkN_sound [] sk_nil 2 616498054403 32922705592320 129 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 83304906390629 4447908967249920 133 NB :=
  (chkN_sound [] sk_nil 2 83304906390629 4447908967249920 133 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 733001623739 39095712890880 153 NB :=
  (chkN_sound [] sk_nil 2 733001623739 39095712890880 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near352 : Good 3 4854315389 257208637440 33 NB :=
  (good_split (chkN_sound [(2, 16897871869109, 910775785175040, 61), (2, 354365023397, 19033439170560, 75), (2, 383490915731, 20576690995200, 81), (2, 33441378714821, 1793515828869120, 85), (2, 38451032196269, 2060498394531840, 91), (2, 49518871283189, 2650020591544320, 103), (2, 499994485067, 26749698293760, 105), (2, 616498054403, 32922705592320, 129), (2, 83304906390629, 4447908967249920, 133), (2, 733001623739, 39095712890880, 153)] (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 sk_nil)))))))))) 3 4854315389 257208637440 33 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4854315389 257208637440 153 NB (by decide +kernel) rfl (by decide)))

private theorem near353 : Good 3 4664997088829 247434709217280 33 NB :=
  (chkN_sound [] sk_nil 3 4664997088829 247434709217280 33 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 73981802209007 3934922415415680 115 NB :=
  (chkN_sound [] sk_nil 2 73981802209007 3934922415415680 115 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 3 5793860303 305435256960 39 NB :=
  (chkN_sound [(2, 73981802209007, 3934922415415680, 115)] (sk_cons near354 sk_nil) 3 5793860303 305435256960 39 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 3 263229166739 13849077572160 43 NB :=
  (chkN_sound [] sk_nil 3 263229166739 13849077572160 43 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 3 545092640939 28461743286720 61 NB :=
  (chkN_sound [] sk_nil 3 545092640939 28461743286720 61 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 3 47096724494897 2454091911974400 69 NB :=
  (chkN_sound [] sk_nil 3 47096724494897 2454091911974400 69 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 3 789374318579 41097117600960 73 NB :=
  (chkN_sound [] sk_nil 3 789374318579 41097117600960 73 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 3 60916490634923 3170257211846400 75 NB :=
  (chkN_sound [] sk_nil 3 60916490634923 3170257211846400 75 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 4 156590819 8037769920 17 NB :=
  (chkN_sound [(3, 4854315389, 257208637440, 33), (3, 4664997088829, 247434709217280, 33), (3, 5793860303, 305435256960, 39), (3, 263229166739, 13849077572160, 43), (3, 545092640939, 28461743286720, 61), (3, 47096724494897, 2454091911974400, 69), (3, 789374318579, 41097117600960, 73), (3, 60916490634923, 3170257211846400, 75)] (sk_cons near352 (sk_cons near353 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 sk_nil)))))))) 4 156590819 8037769920 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near362 : Good 2 5031419605289 271629187276800 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 5031419605289 271629187276800 129 1849 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5031419605289 271629187276800 1849 NB (by decide +kernel) rfl (by decide)))

private theorem near363 : Good 2 5982239058257 322559659891200 153 NB :=
  (chkN_sound [] sk_nil 2 5982239058257 322559659891200 153 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 6219943921499 335292278044800 159 NB :=
  (chkN_sound [] sk_nil 2 6219943921499 335292278044800 159 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 6457648784741 348024896198400 165 NB :=
  (chkN_sound [] sk_nil 2 6457648784741 348024896198400 165 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 7883877964193 424420605120000 201 NB :=
  (chkN_sound [] sk_nil 2 7883877964193 424420605120000 201 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 10736336323097 577212022963200 273 NB :=
  (chkN_sound [] sk_nil 2 10736336323097 577212022963200 273 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 10974041186339 589944641116800 279 NB :=
  (chkN_sound [] sk_nil 2 10974041186339 589944641116800 279 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 11211746049581 602677259270400 285 NB :=
  (chkN_sound [] sk_nil 2 11211746049581 602677259270400 285 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 11449450912823 615409877424000 291 NB :=
  (chkN_sound [] sk_nil 2 11449450912823 615409877424000 291 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near371 : Good 3 39617477207 2122103025600 25 NB :=
  (good_split (chkN_sound [(2, 5031419605289, 271629187276800, 129), (2, 5982239058257, 322559659891200, 153), (2, 6219943921499, 335292278044800, 159), (2, 6457648784741, 348024896198400, 165), (2, 7883877964193, 424420605120000, 201), (2, 10736336323097, 577212022963200, 273), (2, 10974041186339, 589944641116800, 279), (2, 11211746049581, 602677259270400, 285), (2, 11449450912823, 615409877424000, 291)] (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 sk_nil))))))))) 3 39617477207 2122103025600 25 295 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 39617477207 2122103025600 295 NB (by decide +kernel) rfl (by decide)))

private theorem near372 : Good 2 3150450687461 169768242048000 61 NB :=
  (chkN_sound [] sk_nil 2 3150450687461 169768242048000 61 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 269176642635439 14467083693190400 73 NB :=
  (chkN_sound [] sk_nil 2 269176642635439 14467083693190400 73 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 3898015257367 209380831859200 75 NB :=
  (chkN_sound [] sk_nil 2 3898015257367 209380831859200 75 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 284555113787791 15287630196422400 75 NB :=
  (chkN_sound [] sk_nil 2 284555113787791 15287630196422400 75 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 4218400073041 226357656064000 81 NB :=
  (chkN_sound [] sk_nil 2 4218400073041 226357656064000 81 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 367855165863031 19729899196678400 85 NB :=
  (chkN_sound [] sk_nil 2 367855165863031 19729899196678400 85 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 422961354158959 22666889784108800 91 NB :=
  (chkN_sound [] sk_nil 2 422961354158959 22666889784108800 91 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 502416788446111 26899777952505600 99 NB :=
  (chkN_sound [] sk_nil 2 502416788446111 26899777952505600 99 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 5393144397179 288606011481600 103 NB :=
  (chkN_sound [] sk_nil 2 5393144397179 288606011481600 103 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 544707584115079 29152036630342400 103 NB :=
  (chkN_sound [] sk_nil 2 544707584115079 29152036630342400 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near382 : Good 3 53397469279 2829470700800 33 NB :=
  (good_split (chkN_sound [(2, 3150450687461, 169768242048000, 61), (2, 269176642635439, 14467083693190400, 73), (2, 3898015257367, 209380831859200, 75), (2, 284555113787791, 15287630196422400, 75), (2, 4218400073041, 226357656064000, 81), (2, 367855165863031, 19729899196678400, 85), (2, 422961354158959, 22666889784108800, 91), (2, 502416788446111, 26899777952505600, 99), (2, 5393144397179, 288606011481600, 103), (2, 544707584115079, 29152036630342400, 103)] (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 sk_nil)))))))))) 3 53397469279 2829470700800 33 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 53397469279 2829470700800 103 NB (by decide +kernel) rfl (by decide)))

private theorem near383 : Good 2 130770402264271 7024161014736000 81 NB :=
  (chkN_sound [] sk_nil 2 130770402264271 7024161014736000 81 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 210225836551423 11238657623577600 129 NB :=
  (chkN_sound [] sk_nil 2 210225836551423 11238657623577600 129 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 259885482980893 13872718004103600 159 NB :=
  (chkN_sound [] sk_nil 2 259885482980893 13872718004103600 159 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 3 1655321547649 87802012684200 33 NB :=
  (chkN_sound [(2, 130770402264271, 7024161014736000, 81), (2, 210225836551423, 11238657623577600, 129), (2, 259885482980893, 13872718004103600, 159)] (sk_cons near383 (sk_cons near384 (sk_cons near385 sk_nil))) 3 1655321547649 87802012684200 33 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 2995425776651 161279829945600 49 NB :=
  (chkN_sound [] sk_nil 2 2995425776651 161279829945600 49 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 3887680263313 208319780346400 63 NB :=
  (chkN_sound [] sk_nil 2 3887680263313 208319780346400 63 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 4270075043311 228479759089600 69 NB :=
  (chkN_sound [] sk_nil 2 4270075043311 228479759089600 69 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 321275347661653 17179661885663600 73 NB :=
  (chkN_sound [] sk_nil 2 321275347661653 17179661885663600 73 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 339630297101557 18154060858251600 75 NB :=
  (chkN_sound [] sk_nil 2 339630297101557 18154060858251600 75 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 5034864603307 268799716576000 81 NB :=
  (chkN_sound [] sk_nil 2 5034864603307 268799716576000 81 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 439052939901037 23429255296055600 85 NB :=
  (chkN_sound [] sk_nil 2 439052939901037 23429255296055600 85 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 504824842060693 26916931618629200 91 NB :=
  (chkN_sound [] sk_nil 2 504824842060693 26916931618629200 91 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 599658747500197 31943486318600400 99 NB :=
  (chkN_sound [] sk_nil 2 599658747500197 31943486318600400 99 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 6436978796633 342719638634400 103 NB :=
  (chkN_sound [] sk_nil 2 6436978796633 342719638634400 103 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 650134858459933 34618043498531600 103 NB :=
  (chkN_sound [] sk_nil 2 650134858459933 34618043498531600 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near398 : Good 3 63732463333 3359996457200 39 NB :=
  (good_split (chkN_sound [(2, 2995425776651, 161279829945600, 49), (2, 3887680263313, 208319780346400, 63), (2, 4270075043311, 228479759089600, 69), (2, 321275347661653, 17179661885663600, 73), (2, 339630297101557, 18154060858251600, 75), (2, 5034864603307, 268799716576000, 81), (2, 439052939901037, 23429255296055600, 85), (2, 504824842060693, 26916931618629200, 91), (2, 599658747500197, 31943486318600400, 99), (2, 6436978796633, 342719638634400, 103), (2, 650134858459933, 34618043498531600, 103)] (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 sk_nil))))))))))) 3 63732463333 3359996457200 39 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 63732463333 3359996457200 103 NB (by decide +kernel) rfl (by decide)))

private theorem near399 : Good 2 292447604247029 15539629930712400 103 NB :=
  (chkN_sound [] sk_nil 2 292447604247029 15539629930712400 103 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 298238645915287 15844328556804800 105 NB :=
  (chkN_sound [] sk_nil 2 298238645915287 15844328556804800 105 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 3 2895520834129 152349313046200 43 NB :=
  (chkN_sound [(2, 292447604247029, 15539629930712400, 103), (2, 298238645915287, 15844328556804800, 105)] (sk_cons near399 (sk_cons near400 sk_nil)) 3 2895520834129 152349313046200 43 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 3 80957453423 4244206051200 49 NB :=
  (chkN_sound [] sk_nil 3 80957453423 4244206051200 49 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 3 101627441531 5305257564000 61 NB :=
  (chkN_sound [] sk_nil 3 101627441531 5305257564000 61 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 3 5996019050329 313098617235400 61 NB :=
  (chkN_sound [] sk_nil 3 5996019050329 313098617235400 61 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 3 105072439549 5482099482800 63 NB :=
  (chkN_sound [] sk_nil 3 105072439549 5482099482800 63 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 3 6409418812489 334496489410200 63 NB :=
  (chkN_sound [] sk_nil 3 6409418812489 334496489410200 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near407 : Good 4 1722499009 88420959400 17 NB :=
  (good_split (chkN_sound [(3, 39617477207, 2122103025600, 25), (3, 53397469279, 2829470700800, 33), (3, 1655321547649, 87802012684200, 33), (3, 63732463333, 3359996457200, 39), (3, 2895520834129, 152349313046200, 43), (3, 80957453423, 4244206051200, 49), (3, 101627441531, 5305257564000, 61), (3, 5996019050329, 313098617235400, 61), (3, 105072439549, 5482099482800, 63), (3, 6409418812489, 334496489410200, 63)] (sk_cons near371 (sk_cons near382 (sk_cons near386 (sk_cons near398 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 sk_nil)))))))))) 4 1722499009 88420959400 17 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1722499009 88420959400 63 NB (by decide +kernel) rfl (by decide)))

private theorem near408 : Good 2 730103597451767 39029959189332480 115 NB :=
  (chkN_sound [] sk_nil 2 730103597451767 39029959189332480 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near409 : Good 3 6461093782759 342368063064320 33 NB :=
  (good_split (chkN_sound [(2, 730103597451767, 39029959189332480, 115)] (sk_cons near408 sk_nil) 3 6461093782759 342368063064320 33 119 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6461093782759 342368063064320 119 NB (by decide +kernel) rfl (by decide)))

private theorem near410 : Good 3 7711628063293 406562074888880 39 NB :=
  (chkN_sound [] sk_nil 3 7711628063293 406562074888880 39 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 4 208422380089 10699001970760 17 NB :=
  (chkN_sound [(3, 6461093782759, 342368063064320, 33), (3, 7711628063293, 406562074888880, 39)] (sk_cons near409 (sk_cons near410 sk_nil)) 4 208422380089 10699001970760 17 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 4 2292646180979 117689027168640 17 NB :=
  (chkN_sound [] sk_nil 4 2292646180979 117689027168640 17 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 4 277410187898459 14240372353288800 17 NB :=
  (chkN_sound [] sk_nil 4 277410187898459 14240372353288800 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near414 : Good 2 27022916459 1457341440000 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 27022916459 1457341440000 159 1279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27022916459 1457341440000 1279 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near415 : Good 2 28055639381 1512683520000 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 28055639381 1512683520000 165 1161 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 28055639381 1512683520000 1161 NB (by decide +kernel) rfl (by decide)))

private theorem near416 : Good 2 4800268261943 258788789760000 169 NB :=
  (chkN_sound [] sk_nil 2 4800268261943 258788789760000 169 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 5151394055423 277660439040000 175 NB :=
  (chkN_sound [] sk_nil 2 5151394055423 277660439040000 175 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 33219253991 1789393920000 195 NB :=
  (chkN_sound [] sk_nil 2 33219253991 1789393920000 195 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 34251976913 1844736000000 201 NB :=
  (chkN_sound [] sk_nil 2 34251976913 1844736000000 201 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 36317422757 1955420160000 213 NB :=
  (chkN_sound [] sk_nil 2 36317422757 1955420160000 213 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 10843762801487 583425431040000 253 NB :=
  (chkN_sound [] sk_nil 2 10843762801487 583425431040000 253 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 11368386045863 611594549760000 259 NB :=
  (chkN_sound [] sk_nil 2 11368386045863 611594549760000 259 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 13590805774007 730912074240000 283 NB :=
  (chkN_sound [] sk_nil 2 13590805774007 730912074240000 283 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 48710097821 2619525120000 285 NB :=
  (chkN_sound [] sk_nil 2 48710097821 2619525120000 285 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 49742820743 2674867200000 291 NB :=
  (chkN_sound [] sk_nil 2 49742820743 2674867200000 291 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 14776371688463 794555466240000 295 NB :=
  (chkN_sound [] sk_nil 2 14776371688463 794555466240000 295 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 53873712431 2896235520000 315 NB :=
  (chkN_sound [] sk_nil 2 53873712431 2896235520000 315 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 56971881197 3062261760000 333 NB :=
  (chkN_sound [] sk_nil 2 56971881197 3062261760000 333 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 58004604119 3117603840000 339 NB :=
  (chkN_sound [] sk_nil 2 58004604119 3117603840000 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near430 : Good 3 172120487 9223680000 21 NB :=
  (good_split (chkN_sound [(2, 27022916459, 1457341440000, 159), (2, 28055639381, 1512683520000, 165), (2, 4800268261943, 258788789760000, 169), (2, 5151394055423, 277660439040000, 175), (2, 33219253991, 1789393920000, 195), (2, 34251976913, 1844736000000, 201), (2, 36317422757, 1955420160000, 213), (2, 10843762801487, 583425431040000, 253), (2, 11368386045863, 611594549760000, 259)] (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 sk_nil))))))))) 3 172120487 9223680000 21 261 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 13590805774007, 730912074240000, 283), (2, 48710097821, 2619525120000, 285), (2, 49742820743, 2674867200000, 291), (2, 14776371688463, 794555466240000, 295), (2, 53873712431, 2896235520000, 315), (2, 56971881197, 3062261760000, 333), (2, 58004604119, 3117603840000, 339)] (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 sk_nil))))))) 3 172120487 9223680000 261 349 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 172120487 9223680000 349 NB (by decide +kernel) rfl (by decide))))

private theorem near431 : Good 2 13110589615277 707862097920000 213 NB :=
  (chkN_sound [] sk_nil 2 13110589615277 707862097920000 213 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 14229028539803 767963596800000 231 NB :=
  (chkN_sound [] sk_nil 2 14229028539803 767963596800000 231 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 16838719363697 908200427520000 273 NB :=
  (chkN_sound [] sk_nil 2 16838719363697 908200427520000 273 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near434 : Good 2 17211532338539 928234260480000 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 17211532338539 928234260480000 279 1455 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 17211532338539 928234260480000 1455 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near435 : Good 2 17584345313381 948268093440000 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 17584345313381 948268093440000 285 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 17584345313381 948268093440000 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near436 : Good 2 17957158288223 968301926400000 291 NB :=
  (chkN_sound [] sk_nil 2 17957158288223 968301926400000 291 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 19448410187591 1048437258240000 315 NB :=
  (chkN_sound [] sk_nil 2 19448410187591 1048437258240000 315 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 20566849112117 1108538757120000 333 NB :=
  (chkN_sound [] sk_nil 2 20566849112117 1108538757120000 333 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 20939662086959 1128572590080000 339 NB :=
  (chkN_sound [] sk_nil 2 20939662086959 1128572590080000 339 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 22430913986327 1208707921920000 363 NB :=
  (chkN_sound [] sk_nil 2 22430913986327 1208707921920000 363 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 22803726961169 1228741754880000 369 NB :=
  (chkN_sound [] sk_nil 2 22803726961169 1228741754880000 369 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 26159043734747 1409046251520000 423 NB :=
  (chkN_sound [] sk_nil 2 26159043734747 1409046251520000 423 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 28395921583799 1529249249280000 459 NB :=
  (chkN_sound [] sk_nil 2 28395921583799 1529249249280000 459 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 28768734558641 1549283082240000 465 NB :=
  (chkN_sound [] sk_nil 2 28768734558641 1549283082240000 465 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 30259986458009 1629418414080000 489 NB :=
  (chkN_sound [] sk_nil 2 30259986458009 1629418414080000 489 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 31005612407693 1669486080000000 501 NB :=
  (chkN_sound [] sk_nil 2 31005612407693 1669486080000000 501 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 32496864307061 1749621411840000 525 NB :=
  (chkN_sound [] sk_nil 2 32496864307061 1749621411840000 525 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 32869677281903 1769655244800000 531 NB :=
  (chkN_sound [] sk_nil 2 32869677281903 1769655244800000 531 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 33615303231587 1809722910720000 543 NB :=
  (chkN_sound [] sk_nil 2 33615303231587 1809722910720000 543 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 33988116206429 1829756743680000 549 NB :=
  (chkN_sound [] sk_nil 2 33988116206429 1829756743680000 549 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near451 : Good 3 62135495807 3338972160000 21 NB :=
  (good_split (chkN_sound [(2, 13110589615277, 707862097920000, 213), (2, 14229028539803, 767963596800000, 231), (2, 16838719363697, 908200427520000, 273), (2, 17211532338539, 928234260480000, 279), (2, 17584345313381, 948268093440000, 285), (2, 17957158288223, 968301926400000, 291), (2, 19448410187591, 1048437258240000, 315), (2, 20566849112117, 1108538757120000, 333), (2, 20939662086959, 1128572590080000, 339), (2, 22430913986327, 1208707921920000, 363)] (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 sk_nil)))))))))) 3 62135495807 3338972160000 21 363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 22803726961169, 1228741754880000, 369), (2, 26159043734747, 1409046251520000, 423), (2, 28395921583799, 1529249249280000, 459), (2, 28768734558641, 1549283082240000, 465), (2, 30259986458009, 1629418414080000, 489), (2, 31005612407693, 1669486080000000, 501), (2, 32496864307061, 1749621411840000, 525), (2, 32869677281903, 1769655244800000, 531), (2, 33615303231587, 1809722910720000, 543), (2, 33988116206429, 1829756743680000, 549)] (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 (sk_cons near450 sk_nil)))))))))) 3 62135495807 3338972160000 363 549 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 62135495807 3338972160000 549 NB (by decide +kernel) rfl (by decide))))

private theorem near452 : Good 2 398006313937001 21318063451392000 159 NB :=
  (chkN_sound [] sk_nil 2 398006313937001 21318063451392000 159 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 413216746316759 22127610164736000 165 NB :=
  (chkN_sound [] sk_nil 2 413216746316759 22127610164736000 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near454 : Good 3 2535072063293 134924452224000 25 NB :=
  (good_split (chkN_sound [(2, 398006313937001, 21318063451392000, 159), (2, 413216746316759, 22127610164736000, 165)] (sk_cons near452 (sk_cons near453 sk_nil)) 3 2535072063293 134924452224000 25 185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2535072063293 134924452224000 185 NB (by decide +kernel) rfl (by decide)))

private theorem near455 : Good 2 16829479211237 906617182848000 49 NB :=
  (chkN_sound [] sk_nil 2 16829479211237 906617182848000 49 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 52484509862477 2800993183872000 85 NB :=
  (chkN_sound [] sk_nil 2 52484509862477 2800993183872000 85 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 60346901236853 3217948715904000 91 NB :=
  (chkN_sound [] sk_nil 2 60346901236853 3217948715904000 91 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 784715418179 41775891456000 105 NB :=
  (chkN_sound [] sk_nil 2 784715418179 41775891456000 105 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 97281856065317 5174988554112000 115 NB :=
  (chkN_sound [] sk_nil 2 97281856065317 5174988554112000 115 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 3 7618596293 401691264000 31 NB :=
  (chkN_sound [(2, 16829479211237, 906617182848000, 49), (2, 52484509862477, 2800993183872000, 85), (2, 60346901236853, 3217948715904000, 91), (2, 784715418179, 41775891456000, 105), (2, 97281856065317, 5174988554112000, 115)] (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 sk_nil))))) 3 7618596293 401691264000 31 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 3 6407239482413 337836188544000 31 NB :=
  (chkN_sound [] sk_nil 3 6407239482413 337836188544000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near462 : Good 2 10390642031 560799744000 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 10390642031 560799744000 39 1759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10390642031 560799744000 1759 2795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10390642031 560799744000 2795 3747 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10390642031 560799744000 3747 NB (by decide +kernel) rfl (by decide)))))

private theorem near463 : Good 2 472072142003 25427841024000 43 NB :=
  (chkN_sound [] sk_nil 2 472072142003 25427841024000 43 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 1415654769683 75457081344000 73 NB :=
  (chkN_sound [] sk_nil 2 1415654769683 75457081344000 73 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 20500455899 1092083712000 75 NB :=
  (chkN_sound [] sk_nil 2 20500455899 1092083712000 75 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 109246929485771 5820806184960000 75 NB :=
  (chkN_sound [] sk_nil 2 109246929485771 5820806184960000 75 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 22185424877 1180631040000 81 NB :=
  (chkN_sound [] sk_nil 2 22185424877 1180631040000 81 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 138459236657357 7369498951680000 81 NB :=
  (chkN_sound [] sk_nil 2 138459236657357 7369498951680000 81 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 2 1934625214907 102906753024000 85 NB :=
  (chkN_sound [] sk_nil 2 1934625214907 102906753024000 85 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 2224439879123 118225440768000 91 NB :=
  (chkN_sound [] sk_nil 2 2224439879123 118225440768000 91 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 2 2864728090763 152050520064000 103 NB :=
  (chkN_sound [] sk_nil 2 2864728090763 152050520064000 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near472 : Good 3 280828163 14757888000 33 NB :=
  (good_split (chkN_sound [(2, 10390642031, 560799744000, 39), (2, 472072142003, 25427841024000, 43), (2, 1415654769683, 75457081344000, 73), (2, 20500455899, 1092083712000, 75), (2, 109246929485771, 5820806184960000, 75), (2, 22185424877, 1180631040000, 81), (2, 138459236657357, 7369498951680000, 81), (2, 1934625214907, 102906753024000, 85), (2, 2224439879123, 118225440768000, 91), (2, 2864728090763, 152050520064000, 103)] (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 (sk_cons near471 sk_nil)))))))))) 3 280828163 14757888000 33 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 280828163 14757888000 103 NB (by decide +kernel) rfl (by decide)))

private theorem near473 : Good 3 269875864643 14197088256000 33 NB :=
  (chkN_sound [] sk_nil 3 269875864643 14197088256000 33 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 1689652467041 89605284096000 73 NB :=
  (chkN_sound [] sk_nil 2 1689652467041 89605284096000 73 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 2309068804889 122201769216000 85 NB :=
  (chkN_sound [] sk_nil 2 2309068804889 122201769216000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near476 : Good 3 335182001 17524992000 39 NB :=
  (good_split (chkN_sound [(2, 1689652467041, 89605284096000, 73), (2, 2309068804889, 122201769216000, 85)] (sk_cons near474 (sk_cons near475 sk_nil)) 3 335182001 17524992000 39 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 335182001 17524992000 89 NB (by decide +kernel) rfl (by decide)))

private theorem near477 : Good 3 458864159369 24009239040000 39 NB :=
  (chkN_sound [] sk_nil 3 458864159369 24009239040000 39 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 3 15228133613 794620032000 43 NB :=
  (chkN_sound [] sk_nil 3 15228133613 794620032000 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near479 : Good 4 9058973 461184000 17 NB :=
  (good_split (chkN_sound [(3, 172120487, 9223680000, 21), (3, 62135495807, 3338972160000, 21), (3, 2535072063293, 134924452224000, 25), (3, 7618596293, 401691264000, 31), (3, 6407239482413, 337836188544000, 31), (3, 280828163, 14757888000, 33), (3, 269875864643, 14197088256000, 33), (3, 335182001, 17524992000, 39), (3, 458864159369, 24009239040000, 39), (3, 15228133613, 794620032000, 43)] (sk_cons near430 (sk_cons near451 (sk_cons near454 (sk_cons near460 (sk_cons near461 (sk_cons near472 (sk_cons near473 (sk_cons near476 (sk_cons near477 (sk_cons near478 sk_nil)))))))))) 4 9058973 461184000 17 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 9058973 461184000 43 NB (by decide +kernel) rfl (by decide)))

private theorem near480 : Good 2 67295061056069 3626468731392000 75 NB :=
  (chkN_sound [] sk_nil 2 67295061056069 3626468731392000 75 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 144730473778121 7743000804864000 159 NB :=
  (chkN_sound [] sk_nil 2 144730473778121 7743000804864000 159 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 150261574686839 8037038810112000 165 NB :=
  (chkN_sound [] sk_nil 2 150261574686839 8037038810112000 165 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 3 921850151453 49006334208000 31 NB :=
  (chkN_sound [(2, 67295061056069, 3626468731392000, 75), (2, 144730473778121, 7743000804864000, 159), (2, 150261574686839, 8037038810112000, 165)] (sk_cons near480 (sk_cons near481 (sk_cons near482 sk_nil))) 3 921850151453 49006334208000 31 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 2480555163779 133234212864000 75 NB :=
  (chkN_sound [] sk_nil 2 2480555163779 133234212864000 75 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 2684436410117 144036986880000 81 NB :=
  (chkN_sound [] sk_nil 2 2684436410117 144036986880000 81 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 234089651003747 12554623868928000 85 NB :=
  (chkN_sound [] sk_nil 2 234089651003747 12554623868928000 85 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 269157225373883 14423503773696000 91 NB :=
  (chkN_sound [] sk_nil 2 269157225373883 14423503773696000 91 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 346632098982323 18550163447808000 103 NB :=
  (chkN_sound [] sk_nil 2 346632098982323 18550163447808000 103 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 3499961395469 187248082944000 105 NB :=
  (chkN_sound [] sk_nil 2 3499961395469 187248082944000 105 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 433893272414987 23195356274688000 115 NB :=
  (chkN_sound [] sk_nil 2 433893272414987 23195356274688000 115 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 4315486380821 230459179008000 129 NB :=
  (chkN_sound [] sk_nil 2 4315486380821 230459179008000 129 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 583134344734403 31135395176448000 133 NB :=
  (chkN_sound [] sk_nil 2 583134344734403 31135395176448000 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near493 : Good 3 33980207723 1800462336000 33 NB :=
  (good_split (chkN_sound [(2, 2480555163779, 133234212864000, 75), (2, 2684436410117, 144036986880000, 81), (2, 234089651003747, 12554623868928000, 85), (2, 269157225373883, 14423503773696000, 91), (2, 346632098982323, 18550163447808000, 103), (2, 3499961395469, 187248082944000, 105), (2, 433893272414987, 23195356274688000, 115), (2, 4315486380821, 230459179008000, 129), (2, 583134344734403, 31135395176448000, 133)] (sk_cons near484 (sk_cons near485 (sk_cons near486 (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 (sk_cons near492 sk_nil))))))))) 3 33980207723 1800462336000 33 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 33980207723 1800462336000 133 NB (by decide +kernel) rfl (by decide)))

private theorem near494 : Good 3 40557022121 2138049024000 39 NB :=
  (chkN_sound [] sk_nil 3 40557022121 2138049024000 39 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 4 1096135733 56264448000 17 NB :=
  (chkN_sound [(3, 921850151453, 49006334208000, 31), (3, 33980207723, 1800462336000, 33), (3, 40557022121, 2138049024000, 39)] (sk_cons near483 (sk_cons near493 (sk_cons near494 sk_nil))) 4 1096135733 56264448000 17 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 35219937237023 1901406289920000 129 NB :=
  (chkN_sound [] sk_nil 2 35219937237023 1901406289920000 129 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 41875673407799 2257919969280000 153 NB :=
  (chkN_sound [] sk_nil 2 41875673407799 2257919969280000 153 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 43539607450493 2347048389120000 159 NB :=
  (chkN_sound [] sk_nil 2 43539607450493 2347048389120000 159 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 45203541493187 2436176808960000 165 NB :=
  (chkN_sound [] sk_nil 2 45203541493187 2436176808960000 165 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 58515013834739 3149204167680000 213 NB :=
  (chkN_sound [] sk_nil 2 58515013834739 3149204167680000 213 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 75154354261679 4040488366080000 273 NB :=
  (chkN_sound [] sk_nil 2 75154354261679 4040488366080000 273 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near502 : Good 3 277322340449 14854736640000 25 NB :=
  (good_split (chkN_sound [(2, 35219937237023, 1901406289920000, 129), (2, 41875673407799, 2257919969280000, 153), (2, 43539607450493, 2347048389120000, 159), (2, 45203541493187, 2436176808960000, 165), (2, 58515013834739, 3149204167680000, 213), (2, 75154354261679, 4040488366080000, 273)] (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 sk_nil)))))) 3 277322340449 14854736640000 25 277 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 277322340449 14854736640000 277 NB (by decide +kernel) rfl (by decide)))

private theorem near503 : Good 2 21329705228447 1151242089600000 63 NB :=
  (chkN_sound [] sk_nil 2 21329705228447 1151242089600000 63 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 23427709021409 1262652614400000 69 NB :=
  (chkN_sound [] sk_nil 2 23427709021409 1262652614400000 69 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 36015731779181 1931115763200000 105 NB :=
  (chkN_sound [] sk_nil 2 36015731779181 1931115763200000 105 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 44407746951029 2376757862400000 129 NB :=
  (chkN_sound [] sk_nil 2 44407746951029 2376757862400000 129 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 52799762122877 2822399961600000 153 NB :=
  (chkN_sound [] sk_nil 2 52799762122877 2822399961600000 153 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 2 56995769708801 3045221011200000 165 NB :=
  (chkN_sound [] sk_nil 2 56995769708801 3045221011200000 165 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 3 349667298827 18568420800000 31 NB :=
  (chkN_sound [(2, 21329705228447, 1151242089600000, 63), (2, 23427709021409, 1262652614400000, 69), (2, 36015731779181, 1931115763200000, 105), (2, 44407746951029, 2376757862400000, 129), (2, 52799762122877, 2822399961600000, 153), (2, 56995769708801, 3045221011200000, 165)] (sk_cons near503 (sk_cons near504 (sk_cons near505 (sk_cons near506 (sk_cons near507 (sk_cons near508 sk_nil)))))) 3 349667298827 18568420800000 31 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 3 10140351665983 539103150560000 31 NB :=
  (chkN_sound [] sk_nil 3 10140351665983 539103150560000 31 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 2 22053154812227 1188378931200000 61 NB :=
  (chkN_sound [] sk_nil 2 22053154812227 1188378931200000 61 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 2 29528800511287 1584505241600000 81 NB :=
  (chkN_sound [] sk_nil 2 29528800511287 1584505241600000 81 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 2 2574986161041217 138109438120960000 85 NB :=
  (chkN_sound [] sk_nil 2 2574986161041217 138109438120960000 85 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 2 2960729479112713 158668393630720000 91 NB :=
  (chkN_sound [] sk_nil 2 2960729479112713 158668393630720000 91 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 2 37752010780253 2020244183040000 103 NB :=
  (chkN_sound [] sk_nil 2 37752010780253 2020244183040000 103 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 2 38499575350159 2059856814080000 105 NB :=
  (chkN_sound [] sk_nil 2 38499575350159 2059856814080000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near517 : Good 3 373782284953 19806315520000 33 NB :=
  (good_split (chkN_sound [(2, 22053154812227, 1188378931200000, 61), (2, 29528800511287, 1584505241600000, 81), (2, 2574986161041217, 138109438120960000, 85), (2, 2960729479112713, 158668393630720000, 91), (2, 37752010780253, 2020244183040000, 103), (2, 38499575350159, 2059856814080000, 105)] (sk_cons near511 (sk_cons near512 (sk_cons near513 (sk_cons near514 (sk_cons near515 (sk_cons near516 sk_nil)))))) 3 373782284953 19806315520000 33 107 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 373782284953 19806315520000 107 NB (by decide +kernel) rfl (by decide)))

private theorem near518 : Good 2 20967980436557 1128959984640000 49 NB :=
  (chkN_sound [] sk_nil 2 20967980436557 1128959984640000 49 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 2 35244052223149 1881599974400000 81 NB :=
  (chkN_sound [] sk_nil 2 35244052223149 1881599974400000 81 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 45951106063093 2446079966720000 105 NB :=
  (chkN_sound [] sk_nil 2 45951106063093 2446079966720000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near521 : Good 3 446127243331 23519999680000 39 NB :=
  (good_split (chkN_sound [(2, 20967980436557, 1128959984640000, 49), (2, 35244052223149, 1881599974400000, 81), (2, 45951106063093, 2446079966720000, 105)] (sk_cons near518 (sk_cons near519 (sk_cons near520 sk_nil))) 3 446127243331 23519999680000 39 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 446127243331 23519999680000 105 NB (by decide +kernel) rfl (by decide)))

private theorem near522 : Good 3 20268645838903 1066446301280000 43 NB :=
  (chkN_sound [] sk_nil 3 20268645838903 1066446301280000 43 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 3 566702173961 29709473280000 49 NB :=
  (chkN_sound [] sk_nil 3 566702173961 29709473280000 49 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 3 26635002176167 1396964191520000 49 NB :=
  (chkN_sound [] sk_nil 3 26635002176167 1396964191520000 49 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 3 711392090717 37136841600000 61 NB :=
  (chkN_sound [] sk_nil 3 711392090717 37136841600000 61 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 3 735507076843 38374736320000 63 NB :=
  (chkN_sound [] sk_nil 3 735507076843 38374736320000 63 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 3 44865931687423 2341477862880000 63 NB :=
  (chkN_sound [] sk_nil 3 44865931687423 2341477862880000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near528 : Good 4 12057493063 618947360000 17 NB :=
  (good_split (chkN_sound [(3, 277322340449, 14854736640000, 25), (3, 349667298827, 18568420800000, 31), (3, 10140351665983, 539103150560000, 31), (3, 373782284953, 19806315520000, 33), (3, 446127243331, 23519999680000, 39), (3, 20268645838903, 1066446301280000, 43), (3, 566702173961, 29709473280000, 49), (3, 26635002176167, 1396964191520000, 49), (3, 711392090717, 37136841600000, 61), (3, 735507076843, 38374736320000, 63), (3, 44865931687423, 2341477862880000, 63)] (sk_cons near502 (sk_cons near509 (sk_cons near510 (sk_cons near517 (sk_cons near521 (sk_cons near522 (sk_cons near523 (sk_cons near524 (sk_cons near525 (sk_cons near526 (sk_cons near527 sk_nil))))))))))) 4 12057493063 618947360000 17 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 12057493063 618947360000 63 NB (by decide +kernel) rfl (by decide)))

private theorem near529 : Good 4 1458956660623 74893091744000 17 NB :=
  (chkN_sound [] sk_nil 4 1458956660623 74893091744000 17 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 4 16048523266853 823824047616000 17 NB :=
  (chkN_sound [] sk_nil 4 16048523266853 823824047616000 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near531 : Good 2 9268860345437 499868200377600 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 9268860345437 499868200377600 159 1387 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9268860345437 499868200377600 1387 NB (by decide +kernel) rfl (by decide)))

private theorem near532 : Good 2 9623084307683 518850537100800 165 NB :=
  (chkN_sound [] sk_nil 2 9623084307683 518850537100800 165 NB (by decide +kernel) rfl (by decide))

private theorem near533 : Good 2 11394204118913 613762220716800 195 NB :=
  (chkN_sound [] sk_nil 2 11394204118913 613762220716800 195 NB (by decide +kernel) rfl (by decide))

private theorem near534 : Good 2 12456876005651 670709230886400 213 NB :=
  (chkN_sound [] sk_nil 2 12456876005651 670709230886400 213 NB (by decide +kernel) rfl (by decide))

private theorem near535 : Good 2 15999115628111 860532598118400 273 NB :=
  (chkN_sound [] sk_nil 2 15999115628111 860532598118400 273 NB (by decide +kernel) rfl (by decide))

private theorem near536 : Good 2 16353339590357 879514934841600 279 NB :=
  (chkN_sound [] sk_nil 2 16353339590357 879514934841600 279 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 16707563552603 898497271564800 285 NB :=
  (chkN_sound [] sk_nil 2 16707563552603 898497271564800 285 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 17061787514849 917479608288000 291 NB :=
  (chkN_sound [] sk_nil 2 17061787514849 917479608288000 291 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near539 : Good 3 59037327041 3163722787200 21 NB :=
  (good_split (chkN_sound [(2, 9268860345437, 499868200377600, 159), (2, 9623084307683, 518850537100800, 165), (2, 11394204118913, 613762220716800, 195), (2, 12456876005651, 670709230886400, 213), (2, 15999115628111, 860532598118400, 273), (2, 16353339590357, 879514934841600, 279), (2, 16707563552603, 898497271564800, 285), (2, 17061787514849, 917479608288000, 291)] (sk_cons near531 (sk_cons near532 (sk_cons near533 (sk_cons near534 (sk_cons near535 (sk_cons near536 (sk_cons near537 (sk_cons near538 sk_nil)))))))) 3 59037327041 3163722787200 21 311 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 59037327041 3163722787200 311 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near540 : Good 2 3563990216633 192354345461760 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 3563990216633 192354345461760 39 1759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3563990216633 192354345461760 1759 2795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3563990216633 192354345461760 2795 NB (by decide +kernel) rfl (by decide))))

private theorem near541 : Good 2 7609600732811 404956516761600 81 NB :=
  (chkN_sound [] sk_nil 2 7609600732811 404956516761600 81 NB (by decide +kernel) rfl (by decide))

private theorem near542 : Good 2 663576448713101 35297022392232960 85 NB :=
  (chkN_sound [] sk_nil 2 663576448713101 35297022392232960 85 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 762982878539189 40551333197214720 91 NB :=
  (chkN_sound [] sk_nil 2 762982878539189 40551333197214720 91 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 982601735131709 52153337402434560 103 NB :=
  (chkN_sound [] sk_nil 2 982601735131709 52153337402434560 103 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 2 9921378170627 526443471790080 105 NB :=
  (chkN_sound [] sk_nil 2 9921378170627 526443471790080 105 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 3 96324059909 5061956459520 33 NB :=
  (chkN_sound [(2, 3563990216633, 192354345461760, 39), (2, 7609600732811, 404956516761600, 81), (2, 663576448713101, 35297022392232960, 85), (2, 762982878539189, 40551333197214720, 91), (2, 982601735131709, 52153337402434560, 103), (2, 9921378170627, 526443471790080, 105)] (sk_cons near540 (sk_cons near541 (sk_cons near542 (sk_cons near543 (sk_cons near544 (sk_cons near545 sk_nil)))))) 3 96324059909 5061956459520 33 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 3 114967426343 6011073295680 39 NB :=
  (chkN_sound [] sk_nil 3 114967426343 6011073295680 39 NB (by decide +kernel) rfl (by decide))

private theorem near548 : Good 4 3107227739 158186139360 17 NB :=
  (chkN_sound [(3, 59037327041, 3163722787200, 21), (3, 96324059909, 5061956459520, 33), (3, 114967426343, 6011073295680, 39)] (sk_cons near539 (sk_cons near546 (sk_cons near547 sk_nil))) 4 3107227739 158186139360 17 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 4 375974556419 19298709001920 17 NB :=
  (chkN_sound [] sk_nil 4 375974556419 19298709001920 17 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 4 4135720120609 212298981199400 17 NB :=
  (chkN_sound [] sk_nil 4 4135720120609 212298981199400 17 NB (by decide +kernel) rfl (by decide))

private theorem near551 : Good 4 28950040844263 1486092869040000 17 NB :=
  (chkN_sound [] sk_nil 4 28950040844263 1486092869040000 17 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 3 4719878935541 248035866639360 33 NB :=
  (chkN_sound [] sk_nil 3 4719878935541 248035866639360 33 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 4 152254159211 7751120832480 17 NB :=
  (chkN_sound [(3, 4719878935541, 248035866639360, 33)] (sk_cons near552 sk_nil) 4 152254159211 7751120832480 17 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 4 18422753264531 945636741562560 17 NB :=
  (chkN_sound [] sk_nil 4 18422753264531 945636741562560 17 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 4 202650285909841 10402650083924200 17 NB :=
  (chkN_sound [] sk_nil 4 202650285909841 10402650083924200 17 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 4 1065779114477 54257845827840 17 NB :=
  (chkN_sound [] sk_nil 4 1065779114477 54257845827840 17 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 4 128959272851717 6619457190996480 17 NB :=
  (chkN_sound [] sk_nil 4 128959272851717 6619457190996480 17 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 4 52223176609373 2658634445568000 17 NB :=
  (chkN_sound [] sk_nil 4 52223176609373 2658634445568000 17 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 4 365562236265611 18610441118976480 17 NB :=
  (chkN_sound [] sk_nil 4 365562236265611 18610441118976480 17 NB (by decide +kernel) rfl (by decide))


/- A seed records the two checks for a given 7-exponent and 11-exponent. -/
private def Seed (a b : ℕ) : Prop :=
  let u := 7 ^ a * 11 ^ b
  let s := 40 * sigmaPE 7 a * sigmaPE 11 b
  Good 4 u s 17 (limit a b) ∧ LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 11 ^ b = u)
    (hs : 40 * sigmaPE 7 a * sigmaPE 11 b = s) (hinv : 48 * u ≤ s)
    (hg : Good 4 u s 17 (limit a b)) (hl : lchk [] 4 u s 17 0 = true) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl (by decide) hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    27 * (7 ^ i * 11 ^ j) * 17 ^ 4 ≤ 27 * (7 ^ a * 11 ^ b) * 17 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))

private theorem seed4 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 4 * 11 ^ b) * 17 ^ 4 < NB) : Seed 4 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 4 * 11 ^ 11) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 26411) (s := 1344480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) nearLo (by decide +kernel)
  · exact seed_of_checks (u := 290521) (s := 14901320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3195731) (s := 164026560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near51 (by decide +kernel)
  · exact seed_of_checks (u := 35153041) (s := 1804404200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near189 (by decide +kernel)
  · exact seed_of_checks (u := 386683451) (s := 19848558240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4253517961) (s := 218334252680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near224 (by decide +kernel)
  · exact seed_of_checks (u := 46788697571) (s := 2401676891520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near227 (by decide +kernel)
  · exact seed_of_checks (u := 514675673281) (s := 26418445918760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5661432406091) (s := 290602905218400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near228 (by decide +kernel)
  · exact seed_of_checks (u := 62275756467001) (s := 3196631957514440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near229 (by decide +kernel)

private theorem seed5 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 5 * 11 ^ b) * 17 ^ 4 < NB) : Seed 5 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 5 * 11 ^ 11) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 184877) (s := 9411840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2033647) (s := 104314560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 22370117) (s := 1148244480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 246071287) (s := 12631473600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near251 (by decide +kernel)
  · exact seed_of_checks (u := 2706784157) (s := 138946993920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 29774625727) (s := 1528417717440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near254 (by decide +kernel)
  · exact seed_of_checks (u := 327520882997) (s := 16812595676160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3602729712967) (s := 184938553222080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 39630026842637) (s := 2034324086227200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 435930295269007) (s := 22377564949283520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near255 (by decide +kernel)

private theorem seed6 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 6 * 11 ^ b) * 17 ^ 4 < NB) : Seed 6 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 6 * 11 ^ 10) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1294139) (s := 65883360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near341 (by decide +kernel)
  · exact seed_of_checks (u := 14235529) (s := 730207240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 156590819) (s := 8037769920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near361 (by decide +kernel)
  · exact seed_of_checks (u := 1722499009) (s := 88420959400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near407 (by decide +kernel)
  · exact seed_of_checks (u := 18947489099) (s := 972636043680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 208422380089) (s := 10699001970760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near411 (by decide +kernel)
  · exact seed_of_checks (u := 2292646180979) (s := 117689027168640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near412 (by decide +kernel)
  · exact seed_of_checks (u := 25219107990769) (s := 1294579304345320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 277410187898459) (s := 14240372353288800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near413 (by decide +kernel)

private theorem seed7 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 7 * 11 ^ b) * 17 ^ 4 < NB) : Seed 7 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 7 * 11 ^ 9) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 9058973) (s := 461184000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near479 (by decide +kernel)
  · exact seed_of_checks (u := 99648703) (s := 5111456000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1096135733) (s := 56264448000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near495 (by decide +kernel)
  · exact seed_of_checks (u := 12057493063) (s := 618947360000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near528 (by decide +kernel)
  · exact seed_of_checks (u := 132632423693) (s := 6808459392000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1458956660623) (s := 74893091744000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near529 (by decide +kernel)
  · exact seed_of_checks (u := 16048523266853) (s := 823824047616000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near530 (by decide +kernel)
  · exact seed_of_checks (u := 176533755935383) (s := 9062064562208000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed8 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 8 * 11 ^ b) * 17 ^ 4 < NB) : Seed 8 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 8 * 11 ^ 8) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 63412811) (s := 3228288480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 697540921) (s := 35780197320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 7672950131) (s := 393851194560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 84402451441) (s := 4332632164200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 928426965851) (s := 47659222830240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 10212696624361) (s := 524251720156680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 112339662867971) (s := 5766769190747520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed9 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 9 * 11 ^ b) * 17 ^ 4 < NB) : Seed 9 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 9 * 11 ^ 7) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 443889677) (s := 22598019840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4882786447) (s := 250461386560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 53710650917) (s := 2756958420480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 590817160087) (s := 30328425793600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6498988760957) (s := 333614566897920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 71488876370527) (s := 3669762119045440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed10 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 10 * 11 ^ b) * 17 ^ 4 < NB) : Seed 10 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 10 * 11 ^ 6) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3107227739) (s := 158186139360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near548 (by decide +kernel)
  · exact seed_of_checks (u := 34179505129) (s := 1753229711240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 375974556419) (s := 19298709001920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near549 (by decide +kernel)
  · exact seed_of_checks (u := 4135720120609) (s := 212298981199400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near550 (by decide +kernel)
  · exact seed_of_checks (u := 45492921326699) (s := 2335301975371680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed11 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 11 * 11 ^ b) * 17 ^ 4 < NB) : Seed 11 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 11 * 11 ^ 6) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 21750594173) (s := 1107302976000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 239256535903) (s := 12272607984000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2631821894933) (s := 135090963072000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 28950040844263) (s := 1486092869040000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near551 (by decide +kernel)
  · exact seed_of_checks (u := 318450449286893) (s := 16347113834688000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed12 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 12 * 11 ^ b) * 17 ^ 4 < NB) : Seed 12 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 12 * 11 ^ 5) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 152254159211) (s := 7751120832480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near553 (by decide +kernel)
  · exact seed_of_checks (u := 1674795751321) (s := 85908255893320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 18422753264531) (s := 945636741562560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near554 (by decide +kernel)
  · exact seed_of_checks (u := 202650285909841) (s := 10402650083924200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near555 (by decide +kernel)

private theorem seed13 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 13 * 11 ^ b) * 17 ^ 4 < NB) : Seed 13 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 13 * 11 ^ 4) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1065779114477) (s := 54257845827840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near556 (by decide +kernel)
  · exact seed_of_checks (u := 11723570259247) (s := 601357791258560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 128959272851717) (s := 6619457190996480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near557 (by decide +kernel)

private theorem seed14 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 14 * 11 ^ b) * 17 ^ 4 < NB) : Seed 14 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 14 * 11 ^ 3) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 7460453801339) (s := 379804920795360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 82064991814729) (s := 4209504538815240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed15 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 15 * 11 ^ b) * 17 ^ 4 < NB) : Seed 15 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 15 * 11 ^ 2) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 52223176609373) (s := 2658634445568000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near558 (by decide +kernel)

private theorem seed16 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 16 * 11 ^ b) * 17 ^ 4 < NB) : Seed 16 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 16 * 11 ^ 2) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 365562236265611) (s := 18610441118976480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near559 (by decide +kernel)

private theorem seed_all {a b : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b)
    (h : 27 * (7 ^ a * 11 ^ b) * 17 ^ 4 < NB) : Seed a b := by
  have hmax : a ≤ 16 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 17 * 11 ^ 1) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono hbig hb) h)
  interval_cases a
  · exact seed4 hb h
  · exact seed5 hb h
  · exact seed6 hb h
  · exact seed7 hb h
  · exact seed8 hb h
  · exact seed9 hb h
  · exact seed10 hb h
  · exact seed11 hb h
  · exact seed12 hb h
  · exact seed13 hb h
  · exact seed14 hb h
  · exact seed15 hb h
  · exact seed16 hb h
private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 27 * (7 ^ a * 11 ^ b) := by
  rw [show 27 * (7 ^ a * 11 ^ b) = 3 ^ 3 * 7 ^ a * 11 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1


private lemma sigma3 (a b : ℕ) :
    ∑ d ∈ (27 * (7 ^ a * 11 ^ b)).divisors, d = 40 * sigmaPE 7 a * sigmaPE 11 b := by
  have hn : ¬ 11 ∣ 27 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 11).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 11 ∣ 27) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  rw [← mul_assoc, sig_mul_pow (by decide) hn, sig_mul_pow (by decide) (by decide),
    show (27 : ℕ) = 3 ^ 3 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b)
    (hlo19 : a = 4 → b = 1 → q1 < 19)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 27 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (27 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (27 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * 11 ^ b :=
    le_trans (by decide : 91 ≤ 7 ^ 4 * 11) (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (pow_ge_self (q := 11) (by decide) hb))
  have hbase : 713097 ∣ 27 * (7 ^ a * 11 ^ b) :=
    Nat.mul_dvd_mul_left 27 (Nat.mul_dvd_mul (pow_dvd_pow 7 ha) (pow_dvd_pow 11 hb))
  have small : 27 * (7 ^ a * 11 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 27 * (7 ^ a * 11 ^ b) * 17 ^ 4 =
      27 * (7 ^ a * 11 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg, hl⟩ := seed_all ha hb small
  exact core_gen hu0 (sigma3 a b) (cov7 ha hb) hbase (fun q hq h => nd_zero hq h) hlo19 hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro high xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨hp3, rfl, _, he3_eq⟩
  rcases h7 with ⟨hp7, rfl, ha, _⟩
  rcases h11 with ⟨hp11, rfl, hb, _⟩
  have he3 : e3 = 3 := (he3_eq rfl).symm
  subst e3
  by_cases hi : a = 4 ∧ b = 1 ∧ ∀ x ∈ ys.head?, 19 ≤ x.1
  · rcases hi with ⟨rfl, rfl, hi⟩
    apply high _ ys _ hpair
    refine ⟨.cons ⟨hp3, rfl, le_rfl, fun _ => rfl⟩
      (.cons ⟨hp7, rfl, le_rfl, fun _ => rfl⟩
      (.cons ⟨hp11, rfl, le_rfl, fun _ => rfl⟩ .nil)), ?_, hlen⟩
    cases ys with
    | nil => trivial
    | cons x tail => exact ⟨hi x (by simp), hys.2⟩
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 27 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  have hlo19 : a = 4 → b = 1 → q1 < 19 := by
    intro ha' hb'
    by_contra! hge
    exact hi ⟨ha',hb',by simpa using hge⟩
  exact Eleven.core ha hb hlo19 hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

