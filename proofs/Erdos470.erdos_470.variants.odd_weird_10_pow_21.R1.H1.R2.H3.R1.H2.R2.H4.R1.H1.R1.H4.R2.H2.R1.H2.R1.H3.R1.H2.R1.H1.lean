import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1

/-
At exponent 14, abundancy bounds the first free prime by 79.
Certify an interval at 405 times this prime and lift it through all powers
using the size bound. Search the remaining small excesses after the prefix
3^e·5^a, using divisibility filters and deficiency of the proper divisors.

Uses the checked interval and near-perfect search of S105 by @adammcarter, PR #242664.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace FiveValuations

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

private def Ds : List ℕ := [2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 103, 107]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (4782969 * u) + D ∧ 4782969 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (4782969 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (4782969 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (4782969 * (u * T)) + D ∧ 4782969 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (4782969 * (u * q ^ e * T)) + D := hW
        _ = 2 * (4782969 * (u * (q ^ e * T))) + D := by ring
    · calc 4782969 * (u * (q ^ e * T)) = 4782969 * (u * q ^ e * T) := by ring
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
    2 * (4782969 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 4782969 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (4782969 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (4782969 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (4782969 * u) * (q - 1) ^ ys.length)
          = 2 * (4782969 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 4782969 * u * q ^ ys.length ≤ 4782969 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 4782969 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (4782969 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (4782969 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (4782969 * (u * T)) := by
    rw [show 2 * (4782969 * (u * T)) = 2 * (4782969 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (4782969 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (4782969 * u))) 0) && Nat.blt s (2 * (4782969 * u))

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
  let m := 4782969 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (4782969 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (4782969 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (4782969 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (4782969 * u)) ∣ D)
    (hlt : s < 2 * (4782969 * u)) : okB u s = true := by
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  exact ⟨List.any_eq_true.mpr ⟨D,hD,by simp only [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd⟩, hlt⟩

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
    have heq' : s * sigmaPE q e = 2 * (4782969 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 4782969 * u * q ^ e < NB := by
      calc 4782969 * u * q ^ e = 4782969 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (4782969 * u) - s) - 1) / (2 * (4782969 * u) - s)) = true then
        (s - D + (2 * (4782969 * u) - s) - 1) / (2 * (4782969 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (4782969 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (4782969 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 4782969 * (u * q ^ j * T) := by
          have hp : 0 < 4782969 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 4782969 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 4782969 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 4782969 * u * q ^ j * q ^ k' ≤ 4782969 * (u * q ^ e * T) := by
        calc 4782969 * u * q ^ j * q ^ k' ≤ 4782969 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 4782969 * (u * q ^ e * T) := by ring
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
  rw [okB_of hD (sol_filter hsol) hdef] at h
  cases h

/- ### Coverage of proper divisors -/

private theorem near0 : Good 3 700825 6691368381698 99 NB :=
  (chkN_sound [] sk_nil 3 700825 6691368381698 99 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 340087975 3252278150582032 459 NB :=
  (chkN_sound [] sk_nil 2 340087975 3252278150582032 459 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 344553025 3294884414563456 465 NB :=
  (chkN_sound [] sk_nil 2 344553025 3294884414563456 465 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 357948175 3422703206507728 483 NB :=
  (chkN_sound [] sk_nil 2 357948175 3422703206507728 483 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 362413225 3465309470489152 489 NB :=
  (chkN_sound [] sk_nil 2 362413225 3465309470489152 489 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 366878275 3507915734470576 495 NB :=
  (chkN_sound [] sk_nil 2 366878275 3507915734470576 495 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 384738475 3678340790396272 519 NB :=
  (chkN_sound [] sk_nil 2 384738475 3678340790396272 519 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 389203525 3720947054377696 525 NB :=
  (chkN_sound [] sk_nil 2 389203525 3720947054377696 525 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 3 744175 7101043996904 105 NB :=
  (good_split (chkN_sound [(2, 340087975, 3252278150582032, 459), (2, 344553025, 3294884414563456, 465), (2, 357948175, 3422703206507728, 483), (2, 362413225, 3465309470489152, 489), (2, 366878275, 3507915734470576, 495), (2, 384738475, 3678340790396272, 519), (2, 389203525, 3720947054377696, 525)] (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 sk_nil))))))) 3 744175 7101043996904 105 543 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 744175 7101043996904 543 NB (by decide +kernel) rfl (by decide)))

private theorem near9 : Good 2 248662825 2377211036502016 273 NB :=
  (chkN_sound [] sk_nil 2 248662825 2377211036502016 273 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 254168275 2429649515248384 279 NB :=
  (chkN_sound [] sk_nil 2 254168275 2429649515248384 279 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 259673725 2482087993994752 285 NB :=
  (chkN_sound [] sk_nil 2 259673725 2482087993994752 285 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 287200975 2744280387726592 315 NB :=
  (chkN_sound [] sk_nil 2 287200975 2744280387726592 315 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 303717325 2901595823965696 333 NB :=
  (chkN_sound [] sk_nil 2 303717325 2901595823965696 333 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 309222775 2954034302712064 339 NB :=
  (chkN_sound [] sk_nil 2 309222775 2954034302712064 339 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 331244575 3163788217697536 363 NB :=
  (chkN_sound [] sk_nil 2 331244575 3163788217697536 363 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 336750025 3216226696443904 369 NB :=
  (chkN_sound [] sk_nil 2 336750025 3216226696443904 369 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 342255475 3268665175190272 375 NB :=
  (chkN_sound [] sk_nil 2 342255475 3268665175190272 375 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 358771825 3425980611429376 393 NB :=
  (chkN_sound [] sk_nil 2 358771825 3425980611429376 393 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 413826325 3950365398893056 453 NB :=
  (chkN_sound [] sk_nil 2 413826325 3950365398893056 453 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 419331775 4002803877639424 459 NB :=
  (chkN_sound [] sk_nil 2 419331775 4002803877639424 459 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 424837225 4055242356385792 465 NB :=
  (chkN_sound [] sk_nil 2 424837225 4055242356385792 465 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 441353575 4212557792624896 483 NB :=
  (chkN_sound [] sk_nil 2 441353575 4212557792624896 483 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 446859025 4264996271371264 489 NB :=
  (chkN_sound [] sk_nil 2 446859025 4264996271371264 489 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 452364475 4317434750117632 495 NB :=
  (chkN_sound [] sk_nil 2 452364475 4317434750117632 495 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 3 917575 8739746457728 129 NB :=
  (good_split (chkN_sound [(2, 248662825, 2377211036502016, 273), (2, 254168275, 2429649515248384, 279), (2, 259673725, 2482087993994752, 285), (2, 287200975, 2744280387726592, 315), (2, 303717325, 2901595823965696, 333), (2, 309222775, 2954034302712064, 339), (2, 331244575, 3163788217697536, 363), (2, 336750025, 3216226696443904, 369), (2, 342255475, 3268665175190272, 375), (2, 358771825, 3425980611429376, 393)] (sk_cons near9 (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 sk_nil)))))))))) 3 917575 8739746457728 129 393 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 413826325, 3950365398893056, 453), (2, 419331775, 4002803877639424, 459), (2, 424837225, 4055242356385792, 465), (2, 441353575, 4212557792624896, 483), (2, 446859025, 4264996271371264, 489), (2, 452364475, 4317434750117632, 495)] (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 sk_nil)))))) 3 917575 8739746457728 393 511 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 917575 8739746457728 511 NB (by decide +kernel) rfl (by decide))))

private theorem near26 : Good 2 210558175 2013419090199088 195 NB :=
  (chkN_sound [] sk_nil 2 210558175 2013419090199088 195 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 262924975 2511584638289584 243 NB :=
  (chkN_sound [] sk_nil 2 262924975 2511584638289584 243 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 276016675 2636126025312208 255 NB :=
  (chkN_sound [] sk_nil 2 276016675 2636126025312208 255 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 295654225 2822938105846144 273 NB :=
  (chkN_sound [] sk_nil 2 295654225 2822938105846144 273 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 302200075 2885208799357456 279 NB :=
  (chkN_sound [] sk_nil 2 302200075 2885208799357456 279 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 308745925 2947479492868768 285 NB :=
  (chkN_sound [] sk_nil 2 308745925 2947479492868768 285 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 341475175 3258832960425328 315 NB :=
  (chkN_sound [] sk_nil 2 341475175 3258832960425328 315 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 361112725 3445645040959264 333 NB :=
  (chkN_sound [] sk_nil 2 361112725 3445645040959264 333 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 367658575 3507915734470576 339 NB :=
  (chkN_sound [] sk_nil 2 367658575 3507915734470576 339 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 393841975 3756998508515824 363 NB :=
  (chkN_sound [] sk_nil 2 393841975 3756998508515824 363 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 400387825 3819269202027136 369 NB :=
  (chkN_sound [] sk_nil 2 400387825 3819269202027136 369 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 459300475 4379705443628944 423 NB :=
  (chkN_sound [] sk_nil 2 459300475 4379705443628944 423 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 472392175 4504246830651568 435 NB :=
  (chkN_sound [] sk_nil 2 472392175 4504246830651568 435 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 492029725 4691058911185504 453 NB :=
  (chkN_sound [] sk_nil 2 492029725 4691058911185504 453 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 498575575 4753329604696816 459 NB :=
  (chkN_sound [] sk_nil 2 498575575 4753329604696816 459 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 505121425 4815600298208128 465 NB :=
  (chkN_sound [] sk_nil 2 505121425 4815600298208128 465 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 524758975 5002412378742064 483 NB :=
  (chkN_sound [] sk_nil 2 524758975 5002412378742064 483 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 531304825 5064683072253376 489 NB :=
  (chkN_sound [] sk_nil 2 531304825 5064683072253376 489 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 537850675 5126953765764688 495 NB :=
  (chkN_sound [] sk_nil 2 537850675 5126953765764688 495 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 3 1090975 10378448918552 153 NB :=
  (good_split (chkN_sound [(2, 210558175, 2013419090199088, 195)] (sk_cons near26 sk_nil) 3 1090975 10378448918552 153 203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 262924975, 2511584638289584, 243), (2, 276016675, 2636126025312208, 255), (2, 295654225, 2822938105846144, 273), (2, 302200075, 2885208799357456, 279), (2, 308745925, 2947479492868768, 285), (2, 341475175, 3258832960425328, 315), (2, 361112725, 3445645040959264, 333), (2, 367658575, 3507915734470576, 339), (2, 393841975, 3756998508515824, 363), (2, 400387825, 3819269202027136, 369)] (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 sk_nil)))))))))) 3 1090975 10378448918552 203 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 459300475, 4379705443628944, 423), (2, 472392175, 4504246830651568, 435), (2, 492029725, 4691058911185504, 453), (2, 498575575, 4753329604696816, 459), (2, 505121425, 4815600298208128, 465), (2, 524758975, 5002412378742064, 483), (2, 531304825, 5064683072253376, 489), (2, 537850675, 5126953765764688, 495)] (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 sk_nil)))))))) 3 1090975 10378448918552 369 497 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1090975 10378448918552 497 NB (by decide +kernel) rfl (by decide)))))

private theorem near46 : Good 2 218924725 2092896159549052 195 NB :=
  (chkN_sound [] sk_nil 2 218924725 2092896159549052 195 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 239342575 2287082401156696 213 NB :=
  (chkN_sound [] sk_nil 2 239342575 2287082401156696 213 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 252954475 2416539895561792 225 NB :=
  (chkN_sound [] sk_nil 2 252954475 2416539895561792 225 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 273372325 2610726137169436 243 NB :=
  (chkN_sound [] sk_nil 2 273372325 2610726137169436 243 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 280178275 2675454884371984 249 NB :=
  (chkN_sound [] sk_nil 2 280178275 2675454884371984 249 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 286984225 2740183631574532 255 NB :=
  (chkN_sound [] sk_nil 2 286984225 2740183631574532 255 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 314208025 2999098620384724 279 NB :=
  (chkN_sound [] sk_nil 2 314208025 2999098620384724 279 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 321013975 3063827367587272 285 NB :=
  (chkN_sound [] sk_nil 2 321013975 3063827367587272 285 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 382267525 3646386092410204 339 NB :=
  (chkN_sound [] sk_nil 2 382267525 3646386092410204 339 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 409491325 3905301081220396 363 NB :=
  (chkN_sound [] sk_nil 2 409491325 3905301081220396 363 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 416297275 3970029828422944 369 NB :=
  (chkN_sound [] sk_nil 2 416297275 3970029828422944 369 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 423103225 4034758575625492 375 NB :=
  (chkN_sound [] sk_nil 2 423103225 4034758575625492 375 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 443521075 4228944817233136 393 NB :=
  (chkN_sound [] sk_nil 2 443521075 4228944817233136 393 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 552416275 5264604772473904 489 NB :=
  (chkN_sound [] sk_nil 2 552416275 5264604772473904 489 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 3 1134325 10788124533758 159 NB :=
  (good_split (chkN_sound [(2, 218924725, 2092896159549052, 195), (2, 239342575, 2287082401156696, 213), (2, 252954475, 2416539895561792, 225), (2, 273372325, 2610726137169436, 243)] (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 sk_nil)))) 3 1134325 10788124533758 159 247 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 280178275, 2675454884371984, 249), (2, 286984225, 2740183631574532, 255), (2, 314208025, 2999098620384724, 279), (2, 321013975, 3063827367587272, 285), (2, 382267525, 3646386092410204, 339), (2, 409491325, 3905301081220396, 363), (2, 416297275, 3970029828422944, 369), (2, 423103225, 4034758575625492, 375), (2, 443521075, 4228944817233136, 393)] (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 sk_nil))))))))) 3 1134325 10788124533758 247 393 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 552416275, 5264604772473904, 489)] (sk_cons near59 sk_nil) 3 1134325 10788124533758 393 489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1134325 10788124533758 489 NB (by decide +kernel) rfl (by decide)))))

private theorem near61 : Good 2 227291275 2172373228899016 195 NB :=
  (chkN_sound [] sk_nil 2 227291275 2172373228899016 195 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 248489425 2373933631580368 213 NB :=
  (chkN_sound [] sk_nil 2 248489425 2373933631580368 213 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 262621525 2508307233367936 225 NB :=
  (chkN_sound [] sk_nil 2 262621525 2508307233367936 225 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 283819675 2709867636049288 243 NB :=
  (chkN_sound [] sk_nil 2 283819675 2709867636049288 243 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 290885725 2777054436943072 249 NB :=
  (chkN_sound [] sk_nil 2 290885725 2777054436943072 249 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 297951775 2844241237836856 255 NB :=
  (chkN_sound [] sk_nil 2 297951775 2844241237836856 255 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 319149925 3045801640518208 273 NB :=
  (chkN_sound [] sk_nil 2 319149925 3045801640518208 273 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 326215975 3112988441411992 279 NB :=
  (chkN_sound [] sk_nil 2 326215975 3112988441411992 279 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 333282025 3180175242305776 285 NB :=
  (chkN_sound [] sk_nil 2 333282025 3180175242305776 285 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 396876475 3784856450349832 339 NB :=
  (chkN_sound [] sk_nil 2 396876475 3784856450349832 339 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 425140675 4053603653924968 363 NB :=
  (chkN_sound [] sk_nil 2 425140675 4053603653924968 363 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 432206725 4120790454818752 369 NB :=
  (chkN_sound [] sk_nil 2 432206725 4120790454818752 369 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 439272775 4187977255712536 375 NB :=
  (chkN_sound [] sk_nil 2 439272775 4187977255712536 375 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 460470925 4389537658393888 393 NB :=
  (chkN_sound [] sk_nil 2 460470925 4389537658393888 393 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 467536975 4456724459287672 399 NB :=
  (chkN_sound [] sk_nil 2 467536975 4456724459287672 399 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 3 1177675 11197800148964 165 NB :=
  (good_split (chkN_sound [(2, 227291275, 2172373228899016, 195), (2, 248489425, 2373933631580368, 213), (2, 262621525, 2508307233367936, 225), (2, 283819675, 2709867636049288, 243), (2, 290885725, 2777054436943072, 249), (2, 297951775, 2844241237836856, 255), (2, 319149925, 3045801640518208, 273), (2, 326215975, 3112988441411992, 279), (2, 333282025, 3180175242305776, 285)] (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 sk_nil))))))))) 3 1177675 11197800148964 165 291 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 396876475, 3784856450349832, 339), (2, 425140675, 4053603653924968, 363), (2, 432206725, 4120790454818752, 369), (2, 439272775, 4187977255712536, 375), (2, 460470925, 4389537658393888, 393), (2, 467536975, 4456724459287672, 399)] (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 sk_nil)))))) 3 1177675 11197800148964 291 433 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1177675 11197800148964 433 NB (by decide +kernel) rfl (by decide))))

private theorem near77 : Good 2 252390925 2410804436948908 195 NB :=
  (chkN_sound [] sk_nil 2 252390925 2410804436948908 195 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 275929975 2634487322851384 213 NB :=
  (chkN_sound [] sk_nil 2 275929975 2634487322851384 213 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 291622675 2783609246786368 225 NB :=
  (chkN_sound [] sk_nil 2 291622675 2783609246786368 225 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 315161725 3007292132688844 243 NB :=
  (chkN_sound [] sk_nil 2 315161725 3007292132688844 243 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 323008075 3081853094656336 249 NB :=
  (chkN_sound [] sk_nil 2 323008075 3081853094656336 249 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 354393475 3380096942526304 273 NB :=
  (chkN_sound [] sk_nil 2 354393475 3380096942526304 273 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 362239825 3454657904493796 279 NB :=
  (chkN_sound [] sk_nil 2 362239825 3454657904493796 279 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 440703325 4200267524168716 339 NB :=
  (chkN_sound [] sk_nil 2 440703325 4200267524168716 339 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 479935075 4573072334006176 369 NB :=
  (chkN_sound [] sk_nil 2 479935075 4573072334006176 369 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 487781425 4647633295973668 375 NB :=
  (chkN_sound [] sk_nil 2 487781425 4647633295973668 375 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 511320475 4871316181876144 393 NB :=
  (chkN_sound [] sk_nil 2 511320475 4871316181876144 393 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 519166825 4945877143843636 399 NB :=
  (chkN_sound [] sk_nil 2 519166825 4945877143843636 399 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 550552225 5244120991713604 423 NB :=
  (chkN_sound [] sk_nil 2 550552225 5244120991713604 423 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 3 1307725 12426826994582 183 NB :=
  (good_split (chkN_sound [(2, 252390925, 2410804436948908, 195), (2, 275929975, 2634487322851384, 213), (2, 291622675, 2783609246786368, 225), (2, 315161725, 3007292132688844, 243), (2, 323008075, 3081853094656336, 249), (2, 354393475, 3380096942526304, 273), (2, 362239825, 3454657904493796, 279)] (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 sk_nil))))))) 3 1307725 12426826994582 183 283 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 440703325, 4200267524168716, 339), (2, 479935075, 4573072334006176, 369), (2, 487781425, 4647633295973668, 375), (2, 511320475, 4871316181876144, 393), (2, 519166825, 4945877143843636, 399), (2, 550552225, 5244120991713604, 423)] (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 sk_nil)))))) 3 1307725 12426826994582 283 425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1307725 12426826994582 425 NB (by decide +kernel) rfl (by decide))))

private theorem near91 : Good 2 260757475 2490281506298872 195 NB :=
  (chkN_sound [] sk_nil 2 260757475 2490281506298872 195 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 285076825 2721338553275056 213 NB :=
  (chkN_sound [] sk_nil 2 285076825 2721338553275056 213 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 301289725 2875376584592512 225 NB :=
  (chkN_sound [] sk_nil 2 301289725 2875376584592512 225 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 382354225 3645566741179792 285 NB :=
  (chkN_sound [] sk_nil 2 382354225 3645566741179792 285 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 422886475 4030661819473432 315 NB :=
  (chkN_sound [] sk_nil 2 422886475 4030661819473432 315 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 447205825 4261718866449616 333 NB :=
  (chkN_sound [] sk_nil 2 447205825 4261718866449616 333 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 455312275 4338737882108344 339 NB :=
  (chkN_sound [] sk_nil 2 455312275 4338737882108344 339 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 487738075 4646813944743256 363 NB :=
  (chkN_sound [] sk_nil 2 487738075 4646813944743256 363 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 495844525 4723832960401984 369 NB :=
  (chkN_sound [] sk_nil 2 495844525 4723832960401984 369 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 528270325 5031909023036896 393 NB :=
  (chkN_sound [] sk_nil 2 528270325 5031909023036896 393 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 3 1351075 12836502609788 189 NB :=
  (good_split (chkN_sound [(2, 260757475, 2490281506298872, 195), (2, 285076825, 2721338553275056, 213), (2, 301289725, 2875376584592512, 225), (2, 382354225, 3645566741179792, 285), (2, 422886475, 4030661819473432, 315), (2, 447205825, 4261718866449616, 333), (2, 455312275, 4338737882108344, 339), (2, 487738075, 4646813944743256, 363), (2, 495844525, 4723832960401984, 369), (2, 528270325, 5031909023036896, 393)] (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 sk_nil)))))))))) 3 1351075 12836502609788 189 393 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1351075 12836502609788 393 NB (by decide +kernel) rfl (by decide)))

private theorem near102 : Good 2 294223675 2808189783698728 213 NB :=
  (chkN_sound [] sk_nil 2 294223675 2808189783698728 213 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 310956775 2967143922398656 225 NB :=
  (chkN_sound [] sk_nil 2 310956775 2967143922398656 225 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 352789525 3364529269148476 255 NB :=
  (chkN_sound [] sk_nil 2 352789525 3364529269148476 255 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 377889175 3602960477198368 273 NB :=
  (chkN_sound [] sk_nil 2 377889175 3602960477198368 273 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 386255725 3682437546548332 279 NB :=
  (chkN_sound [] sk_nil 2 386255725 3682437546548332 279 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 394622275 3761914615898296 285 NB :=
  (chkN_sound [] sk_nil 2 394622275 3761914615898296 285 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 436455025 4159299962648116 315 NB :=
  (chkN_sound [] sk_nil 2 436455025 4159299962648116 315 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 461554675 4397731170698008 333 NB :=
  (chkN_sound [] sk_nil 2 461554675 4397731170698008 333 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 469921225 4477208240047972 339 NB :=
  (chkN_sound [] sk_nil 2 469921225 4477208240047972 339 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 503387425 4795116517447828 363 NB :=
  (chkN_sound [] sk_nil 2 503387425 4795116517447828 363 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 3 1394425 13246178224994 195 NB :=
  (good_split (chkN_sound [(2, 294223675, 2808189783698728, 213), (2, 310956775, 2967143922398656, 225), (2, 352789525, 3364529269148476, 255), (2, 377889175, 3602960477198368, 273), (2, 386255725, 3682437546548332, 279), (2, 394622275, 3761914615898296, 285), (2, 436455025, 4159299962648116, 315), (2, 461554675, 4397731170698008, 333), (2, 469921225, 4477208240047972, 339), (2, 503387425, 4795116517447828, 363)] (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 sk_nil)))))))))) 3 1394425 13246178224994 195 363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1394425 13246178224994 363 NB (by decide +kernel) rfl (by decide)))

private theorem near113 : Good 2 376545325 3589850857511776 249 NB :=
  (chkN_sound [] sk_nil 2 376545325 3589850857511776 249 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 385692175 3676702087935448 255 NB :=
  (chkN_sound [] sk_nil 2 385692175 3676702087935448 255 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 413132725 3937255779206464 273 NB :=
  (chkN_sound [] sk_nil 2 413132725 3937255779206464 273 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 422279575 4024107009630136 279 NB :=
  (chkN_sound [] sk_nil 2 422279575 4024107009630136 279 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 431426425 4110958240053808 285 NB :=
  (chkN_sound [] sk_nil 2 431426425 4110958240053808 285 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 477160675 4545214392172168 315 NB :=
  (chkN_sound [] sk_nil 2 477160675 4545214392172168 315 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 513748075 4892619313866856 339 NB :=
  (chkN_sound [] sk_nil 2 513748075 4892619313866856 339 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 3 1524475 14475205070612 213 NB :=
  (good_split (chkN_sound [(2, 376545325, 3589850857511776, 249), (2, 385692175, 3676702087935448, 255), (2, 413132725, 3937255779206464, 273), (2, 422279575, 4024107009630136, 279), (2, 431426425, 4110958240053808, 285), (2, 477160675, 4545214392172168, 315), (2, 513748075, 4892619313866856, 339)] (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 sk_nil))))))) 3 1524475 14475205070612 213 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1524475 14475205070612 339 NB (by decide +kernel) rfl (by decide)))

private theorem near121 : Good 2 436628425 4160119313878528 273 NB :=
  (chkN_sound [] sk_nil 2 436628425 4160119313878528 273 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 446295475 4251886651684672 279 NB :=
  (chkN_sound [] sk_nil 2 446295475 4251886651684672 279 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 455962525 4343653989490816 285 NB :=
  (chkN_sound [] sk_nil 2 455962525 4343653989490816 285 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 504297775 4802490678521536 315 NB :=
  (chkN_sound [] sk_nil 2 504297775 4802490678521536 315 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 533298925 5077792691939968 333 NB :=
  (chkN_sound [] sk_nil 2 533298925 5077792691939968 333 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 542965975 5169560029746112 339 NB :=
  (chkN_sound [] sk_nil 2 542965975 5169560029746112 339 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 581634175 5536629380970688 363 NB :=
  (chkN_sound [] sk_nil 2 581634175 5536629380970688 363 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 591301225 5628396718776832 369 NB :=
  (chkN_sound [] sk_nil 2 591301225 5628396718776832 369 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 600968275 5720164056582976 375 NB :=
  (chkN_sound [] sk_nil 2 600968275 5720164056582976 375 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 3 1611175 15294556301024 225 NB :=
  (chkN_sound [(2, 436628425, 4160119313878528, 273), (2, 446295475, 4251886651684672, 279), (2, 455962525, 4343653989490816, 285), (2, 504297775, 4802490678521536, 315), (2, 533298925, 5077792691939968, 333), (2, 542965975, 5169560029746112, 339), (2, 581634175, 5536629380970688, 363), (2, 591301225, 5628396718776832, 369), (2, 600968275, 5720164056582976, 375)] (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 sk_nil))))))))) 3 1611175 15294556301024 225 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 492766675 4692697613646328 285 NB :=
  (chkN_sound [] sk_nil 2 492766675 4692697613646328 285 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 545003425 5188405108045588 315 NB :=
  (chkN_sound [] sk_nil 2 545003425 5188405108045588 315 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 586792825 5584971103564996 339 NB :=
  (chkN_sound [] sk_nil 2 586792825 5584971103564996 339 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 3 1741225 16523583146642 243 NB :=
  (good_split (chkN_sound [(2, 492766675, 4692697613646328, 285), (2, 545003425, 5188405108045588, 315), (2, 586792825, 5584971103564996, 339)] (sk_cons near131 (sk_cons near132 (sk_cons near133 sk_nil))) 3 1741225 16523583146642 243 349 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1741225 16523583146642 349 NB (by decide +kernel) rfl (by decide)))

private theorem near135 : Good 3 1784575 16933258761848 249 NB :=
  (chkN_sound [] sk_nil 3 1784575 16933258761848 249 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 3 1827925 17342934377054 255 NB :=
  (chkN_sound [] sk_nil 3 1827925 17342934377054 255 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 4 7225 68279269201 19 NB :=
  (good_split (chkN_sound [(3, 700825, 6691368381698, 99), (3, 744175, 7101043996904, 105), (3, 917575, 8739746457728, 129), (3, 1090975, 10378448918552, 153), (3, 1134325, 10788124533758, 159), (3, 1177675, 11197800148964, 165), (3, 1307725, 12426826994582, 183), (3, 1351075, 12836502609788, 189), (3, 1394425, 13246178224994, 195), (3, 1524475, 14475205070612, 213)] (sk_cons near0 (sk_cons near8 (sk_cons near25 (sk_cons near45 (sk_cons near60 (sk_cons near76 (sk_cons near90 (sk_cons near101 (sk_cons near112 (sk_cons near120 sk_nil)))))))))) 4 7225 68279269201 19 213 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 1611175, 15294556301024, 225), (3, 1741225, 16523583146642, 243), (3, 1784575, 16933258761848, 249), (3, 1827925, 17342934377054, 255)] (sk_cons near130 (sk_cons near134 (sk_cons near135 (sk_cons near136 sk_nil)))) 4 7225 68279269201 213 NB (by decide +kernel) rfl (by decide)))

private theorem near138 : Good 3 489325 4673682615602 39 NB :=
  (chkN_sound [] sk_nil 3 489325 4673682615602 39 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 109754275 1049856705441544 195 NB :=
  (chkN_sound [] sk_nil 2 109754275 1049856705441544 195 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 119990425 1147266090482512 213 NB :=
  (chkN_sound [] sk_nil 2 119990425 1147266090482512 213 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 126814525 1212205680509824 225 NB :=
  (chkN_sound [] sk_nil 2 126814525 1212205680509824 225 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 137050675 1309615065550792 243 NB :=
  (chkN_sound [] sk_nil 2 137050675 1309615065550792 243 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 140462725 1342084860564448 249 NB :=
  (chkN_sound [] sk_nil 2 140462725 1342084860564448 249 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 143874775 1374554655578104 255 NB :=
  (chkN_sound [] sk_nil 2 143874775 1374554655578104 255 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 154110925 1471964040619072 273 NB :=
  (chkN_sound [] sk_nil 2 154110925 1471964040619072 273 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 157522975 1504433835632728 279 NB :=
  (chkN_sound [] sk_nil 2 157522975 1504433835632728 279 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 160935025 1536903630646384 285 NB :=
  (chkN_sound [] sk_nil 2 160935025 1536903630646384 285 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 174583225 1666782810701008 309 NB :=
  (chkN_sound [] sk_nil 2 174583225 1666782810701008 309 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 177995275 1699252605714664 315 NB :=
  (chkN_sound [] sk_nil 2 177995275 1699252605714664 315 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 188231425 1796661990755632 333 NB :=
  (chkN_sound [] sk_nil 2 188231425 1796661990755632 333 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 191643475 1829131785769288 339 NB :=
  (chkN_sound [] sk_nil 2 191643475 1829131785769288 339 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 222351925 2121359940892192 393 NB :=
  (chkN_sound [] sk_nil 2 222351925 2121359940892192 393 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 225763975 2153829735905848 399 NB :=
  (chkN_sound [] sk_nil 2 225763975 2153829735905848 399 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 259884475 2478527686042408 459 NB :=
  (chkN_sound [] sk_nil 2 259884475 2478527686042408 459 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 263296525 2510997481056064 465 NB :=
  (chkN_sound [] sk_nil 2 263296525 2510997481056064 465 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 273532675 2608406866097032 483 NB :=
  (chkN_sound [] sk_nil 2 273532675 2608406866097032 483 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 276944725 2640876661110688 489 NB :=
  (chkN_sound [] sk_nil 2 276944725 2640876661110688 489 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 280356775 2673346456124344 495 NB :=
  (chkN_sound [] sk_nil 2 280356775 2673346456124344 495 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 297417025 2835695431192624 525 NB :=
  (chkN_sound [] sk_nil 2 297417025 2835695431192624 525 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 307653175 2933104816233592 543 NB :=
  (chkN_sound [] sk_nil 2 307653175 2933104816233592 543 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 3 568675 5411632502276 45 NB :=
  (good_split (chkN_sound [(2, 109754275, 1049856705441544, 195), (2, 119990425, 1147266090482512, 213), (2, 126814525, 1212205680509824, 225), (2, 137050675, 1309615065550792, 243), (2, 140462725, 1342084860564448, 249), (2, 143874775, 1374554655578104, 255), (2, 154110925, 1471964040619072, 273), (2, 157522975, 1504433835632728, 279), (2, 160935025, 1536903630646384, 285), (2, 174583225, 1666782810701008, 309)] (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 sk_nil)))))))))) 3 568675 5411632502276 45 309 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 177995275, 1699252605714664, 315), (2, 188231425, 1796661990755632, 333), (2, 191643475, 1829131785769288, 339), (2, 222351925, 2121359940892192, 393), (2, 225763975, 2153829735905848, 399)] (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 sk_nil))))) 3 568675 5411632502276 309 413 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 259884475, 2478527686042408, 459), (2, 263296525, 2510997481056064, 465), (2, 273532675, 2608406866097032, 483), (2, 276944725, 2640876661110688, 489), (2, 280356775, 2673346456124344, 495), (2, 297417025, 2835695431192624, 525), (2, 307653175, 2933104816233592, 543)] (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 sk_nil))))))) 3 568675 5411632502276 413 545 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 568675 5411632502276 545 NB (by decide +kernel) rfl (by decide)))))

private theorem near162 : Good 2 78252325 747297251905204 99 NB :=
  (chkN_sound [] sk_nil 2 78252325 747297251905204 99 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 83092675 793050144878992 105 NB :=
  (chkN_sound [] sk_nil 2 83092675 793050144878992 105 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 131496175 1250579074616872 165 NB :=
  (chkN_sound [] sk_nil 2 131496175 1250579074616872 165 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 146017225 1387837753538236 183 NB :=
  (chkN_sound [] sk_nil 2 146017225 1387837753538236 183 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 150857575 1433590646512024 189 NB :=
  (chkN_sound [] sk_nil 2 150857575 1433590646512024 189 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 155697925 1479343539485812 195 NB :=
  (chkN_sound [] sk_nil 2 155697925 1479343539485812 195 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 170218975 1616602218407176 213 NB :=
  (chkN_sound [] sk_nil 2 170218975 1616602218407176 213 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 3 806725 7625482162298 63 NB :=
  (good_split (chkN_sound [(2, 78252325, 747297251905204, 99), (2, 83092675, 793050144878992, 105), (2, 131496175, 1250579074616872, 165), (2, 146017225, 1387837753538236, 183), (2, 150857575, 1433590646512024, 189), (2, 155697925, 1479343539485812, 195), (2, 170218975, 1616602218407176, 213)] (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 sk_nil))))))) 3 806725 7625482162298 63 217 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 806725 7625482162298 217 NB (by decide +kernel) rfl (by decide)))

private theorem near170 : Good 2 91265725 869796933093088 105 NB :=
  (chkN_sound [] sk_nil 2 91265725 869796933093088 105 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 133797325 1271241671443744 153 NB :=
  (chkN_sound [] sk_nil 2 133797325 1271241671443744 153 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 139113775 1321422263737576 159 NB :=
  (chkN_sound [] sk_nil 2 139113775 1321422263737576 159 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 144430225 1371602856031408 165 NB :=
  (chkN_sound [] sk_nil 2 144430225 1371602856031408 165 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 160379575 1522144632912904 183 NB :=
  (chkN_sound [] sk_nil 2 160379575 1522144632912904 183 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 171012475 1622505817500568 195 NB :=
  (chkN_sound [] sk_nil 2 171012475 1622505817500568 195 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 3 886075 8363432048972 69 NB :=
  (good_split (chkN_sound [(2, 91265725, 869796933093088, 105), (2, 133797325, 1271241671443744, 153), (2, 139113775, 1321422263737576, 159), (2, 144430225, 1371602856031408, 165), (2, 160379575, 1522144632912904, 183), (2, 171012475, 1622505817500568, 195)] (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 sk_nil)))))) 3 886075 8363432048972 69 221 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 886075 8363432048972 221 NB (by decide +kernel) rfl (by decide)))

private theorem near177 : Good 3 965425 9101381935646 75 NB :=
  (good_split (chkN_sound [] sk_nil 3 965425 9101381935646 75 137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 965425 9101381935646 137 NB (by decide +kernel) rfl (by decide)))

private theorem near178 : Good 3 91107025 857620759962967 85 NB :=
  (chkN_sound [] sk_nil 3 91107025 857620759962967 85 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 3 104755225 985286090357569 91 NB :=
  (chkN_sound [] sk_nil 3 104755225 985286090357569 91 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 3 1282825 12053181482342 99 NB :=
  (chkN_sound [] sk_nil 3 1282825 12053181482342 99 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 3 134908225 1267182947067037 103 NB :=
  (chkN_sound [] sk_nil 3 134908225 1267182947067037 103 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 3 1362175 12791131369016 105 NB :=
  (chkN_sound [] sk_nil 3 1362175 12791131369016 105 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 4 13225 122991647779 25 NB :=
  (good_split (chkN_sound [(3, 489325, 4673682615602, 39), (3, 568675, 5411632502276, 45), (3, 806725, 7625482162298, 63), (3, 886075, 8363432048972, 69), (3, 965425, 9101381935646, 75), (3, 91107025, 857620759962967, 85), (3, 104755225, 985286090357569, 91), (3, 1282825, 12053181482342, 99), (3, 134908225, 1267182947067037, 103), (3, 1362175, 12791131369016, 105)] (sk_cons near138 (sk_cons near161 (sk_cons near169 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 sk_nil)))))))))) 4 13225 122991647779 25 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 13225 122991647779 105 NB (by decide +kernel) rfl (by decide)))

private theorem near184 : Good 2 75458725 721403617906972 99 NB :=
  (chkN_sound [] sk_nil 2 75458725 721403617906972 99 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 80126275 765571186350256 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 80126275 765571186350256 105 1357 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 80126275 765571186350256 1357 NB (by decide +kernel) rfl (by decide)))

private theorem near186 : Good 2 122134225 1163079302339812 159 NB :=
  (chkN_sound [] sk_nil 2 122134225 1163079302339812 159 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 126801775 1207246870783096 165 NB :=
  (chkN_sound [] sk_nil 2 126801775 1207246870783096 165 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 140804425 1339749576112948 183 NB :=
  (chkN_sound [] sk_nil 2 140804425 1339749576112948 183 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 145471975 1383917144556232 189 NB :=
  (chkN_sound [] sk_nil 2 145471975 1383917144556232 189 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 150139525 1428084712999516 195 NB :=
  (chkN_sound [] sk_nil 2 150139525 1428084712999516 195 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 164142175 1560587418329368 213 NB :=
  (chkN_sound [] sk_nil 2 164142175 1560587418329368 213 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 173477275 1648922555215936 225 NB :=
  (chkN_sound [] sk_nil 2 173477275 1648922555215936 225 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 187479925 1781425260545788 243 NB :=
  (chkN_sound [] sk_nil 2 187479925 1781425260545788 243 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 3 777925 7361261407214 39 NB :=
  (good_split (chkN_sound [(2, 75458725, 721403617906972, 99), (2, 80126275, 765571186350256, 105), (2, 122134225, 1163079302339812, 159), (2, 126801775, 1207246870783096, 165), (2, 140804425, 1339749576112948, 183), (2, 145471975, 1383917144556232, 189), (2, 150139525, 1428084712999516, 195), (2, 164142175, 1560587418329368, 213), (2, 173477275, 1648922555215936, 225), (2, 187479925, 1781425260545788, 243)] (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 sk_nil)))))))))) 3 777925 7361261407214 39 243 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 777925 7361261407214 243 NB (by decide +kernel) rfl (by decide)))

private theorem near195 : Good 2 65997475 630743872154968 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 65997475 630743872154968 75 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 65997475 630743872154968 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near196 : Good 2 114817525 1091016427511296 129 NB :=
  (chkN_sound [] sk_nil 2 114817525 1091016427511296 129 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 136515325 1295582007669664 153 NB :=
  (chkN_sound [] sk_nil 2 136515325 1295582007669664 153 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 141939775 1346723402709256 159 NB :=
  (chkN_sound [] sk_nil 2 141939775 1346723402709256 159 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 147364225 1397864797748848 165 NB :=
  (chkN_sound [] sk_nil 2 147364225 1397864797748848 165 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 163637575 1551288982867624 183 NB :=
  (chkN_sound [] sk_nil 2 163637575 1551288982867624 183 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 169062025 1602430377907216 189 NB :=
  (chkN_sound [] sk_nil 2 169062025 1602430377907216 189 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 3 904075 8523565839932 45 NB :=
  (good_split (chkN_sound [(2, 65997475, 630743872154968, 75), (2, 114817525, 1091016427511296, 129), (2, 136515325, 1295582007669664, 153), (2, 141939775, 1346723402709256, 159), (2, 147364225, 1397864797748848, 165), (2, 163637575, 1551288982867624, 183), (2, 169062025, 1602430377907216, 189)] (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 sk_nil))))))) 3 904075 8523565839932 45 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 904075 8523565839932 199 NB (by decide +kernel) rfl (by decide)))

private theorem near203 : Good 3 59059225 554612931811939 55 NB :=
  (chkN_sound [] sk_nil 3 59059225 554612931811939 55 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 3 73188025 685953332709073 61 NB :=
  (chkN_sound [] sk_nil 3 73188025 685953332709073 61 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 3 1282525 12010479138086 63 NB :=
  (chkN_sound [] sk_nil 3 1282525 12010479138086 63 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 3 105987025 990477094081189 73 NB :=
  (chkN_sound [] sk_nil 3 105987025 990477094081189 73 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 3 1534825 14335088003522 75 NB :=
  (chkN_sound [] sk_nil 3 1534825 14335088003522 75 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 4 21025 193717405453 31 NB :=
  (chkN_sound [(3, 777925, 7361261407214, 39), (3, 904075, 8523565839932, 45), (3, 59059225, 554612931811939, 55), (3, 73188025, 685953332709073, 61), (3, 1282525, 12010479138086, 63), (3, 105987025, 990477094081189, 73), (3, 1534825, 14335088003522, 75)] (sk_cons near194 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 sk_nil))))))) 4 21025 193717405453 31 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 160157275 1514442197567728 105 NB :=
  (chkN_sound [] sk_nil 2 160157275 1514442197567728 105 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 3 1554925 14561944207382 43 NB :=
  (good_split (chkN_sound [(2, 160157275, 1514442197567728, 105)] (sk_cons near209 sk_nil) 3 1554925 14561944207382 43 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1554925 14561944207382 113 NB (by decide +kernel) rfl (by decide)))

private theorem near211 : Good 2 9028169275 85813342829472544 63 NB :=
  (chkN_sound [] sk_nil 2 9028169275 85813342829472544 63 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 2664925 25286904856928 69 NB :=
  (chkN_sound [] sk_nil 2 2664925 25286904856928 69 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 3 39775 371866247896 45 NB :=
  (good_split (chkN_sound [(2, 9028169275, 85813342829472544, 63), (2, 2664925, 25286904856928, 69)] (sk_cons near211 (sk_cons near212 sk_nil)) 3 39775 371866247896 45 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 39775 371866247896 69 NB (by decide +kernel) rfl (by decide)))

private theorem near214 : Good 3 56425 523993349308 63 NB :=
  (chkN_sound [] sk_nil 3 56425 523993349308 63 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 4 925 8451505634 39 NB :=
  (chkN_sound [(3, 1554925, 14561944207382, 43), (3, 39775, 371866247896, 45), (3, 56425, 523993349308, 63)] (sk_cons near210 (sk_cons near213 (sk_cons near214 sk_nil))) 4 925 8451505634 39 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 3 1807075 16861198555916 45 NB :=
  (chkN_sound [] sk_nil 3 1807075 16861198555916 45 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 3 2815675 26058215950052 69 NB :=
  (chkN_sound [] sk_nil 3 2815675 26058215950052 69 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 4 42025 383209058089 43 NB :=
  (chkN_sound [(3, 1807075, 16861198555916, 45), (3, 2815675, 26058215950052, 69)] (sk_cons near216 (sk_cons near217 sk_nil)) 4 42025 383209058089 43 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 3 2374675 22086897934244 49 NB :=
  (chkN_sound [] sk_nil 3 2374675 22086897934244 49 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 3 72025 665444864656 69 NB :=
  (chkN_sound [] sk_nil 3 72025 665444864656 69 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 4 1075 9785953892 45 NB :=
  (good_split (chkN_sound [(3, 2374675, 22086897934244, 49), (3, 72025, 665444864656, 69)] (sk_cons near219 (sk_cons near220 sk_nil)) 4 1075 9785953892 45 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1075 9785953892 75 NB (by decide +kernel) rfl (by decide)))

private theorem near222 : Good 5 25 222408043 11 NB :=
  (chkN_sound [(4, 7225, 68279269201, 19), (4, 13225, 122991647779, 25), (4, 21025, 193717405453, 31), (4, 925, 8451505634, 39), (4, 42025, 383209058089, 43), (4, 1075, 9785953892, 45)] (sk_cons near137 (sk_cons near183 (sk_cons near208 (sk_cons near215 (sk_cons near218 (sk_cons near221 sk_nil)))))) 5 25 222408043 11 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 3 41989375 396620291779712 129 NB :=
  (chkN_sound [] sk_nil 3 41989375 396620291779712 129 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 4 330625 3098596029529 25 NB :=
  (good_split (chkN_sound [(3, 41989375, 396620291779712, 129)] (sk_cons near223 sk_nil) 4 330625 3098596029529 25 147 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 330625 3098596029529 147 NB (by decide +kernel) rfl (by decide)))

private theorem near225 : Good 3 32063125 302586587317586 63 NB :=
  (chkN_sound [] sk_nil 3 32063125 302586587317586 63 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 3 50985625 478282025114894 99 NB :=
  (chkN_sound [] sk_nil 3 50985625 478282025114894 99 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 3 54139375 507564598081112 105 NB :=
  (chkN_sound [] sk_nil 3 54139375 507564598081112 105 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 4 525625 4880428827703 31 NB :=
  (chkN_sound [(3, 32063125, 302586587317586, 63), (3, 50985625, 478282025114894, 99), (3, 54139375, 507564598081112, 105)] (sk_cons near225 (sk_cons near226 (sk_cons near227 sk_nil))) 4 525625 4880428827703 31 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 112549375 1076540791973504 159 NB :=
  (chkN_sound [] sk_nil 2 112549375 1076540791973504 159 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 116850625 1117422087871232 165 NB :=
  (chkN_sound [] sk_nil 2 116850625 1117422087871232 165 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 129754375 1240065975564416 183 NB :=
  (chkN_sound [] sk_nil 2 129754375 1240065975564416 183 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 134055625 1280947271462144 189 NB :=
  (chkN_sound [] sk_nil 2 134055625 1280947271462144 189 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 138356875 1321828567359872 195 NB :=
  (chkN_sound [] sk_nil 2 138356875 1321828567359872 195 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 151260625 1444472455053056 213 NB :=
  (chkN_sound [] sk_nil 2 151260625 1444472455053056 213 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 159863125 1526235046848512 225 NB :=
  (chkN_sound [] sk_nil 2 159863125 1526235046848512 225 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 172766875 1648878934541696 243 NB :=
  (chkN_sound [] sk_nil 2 172766875 1648878934541696 243 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 194273125 1853285414030336 273 NB :=
  (chkN_sound [] sk_nil 2 194273125 1853285414030336 273 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 198574375 1894166709928064 279 NB :=
  (chkN_sound [] sk_nil 2 198574375 1894166709928064 279 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 224381875 2139454485314432 315 NB :=
  (chkN_sound [] sk_nil 2 224381875 2139454485314432 315 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 237285625 2262098373007616 333 NB :=
  (chkN_sound [] sk_nil 2 237285625 2262098373007616 333 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 241586875 2302979668905344 339 NB :=
  (chkN_sound [] sk_nil 2 241586875 2302979668905344 339 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 263093125 2507386148393984 369 NB :=
  (chkN_sound [] sk_nil 2 263093125 2507386148393984 369 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 267394375 2548267444291712 375 NB :=
  (chkN_sound [] sk_nil 2 267394375 2548267444291712 375 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 3 716875 6813549316288 39 NB :=
  (good_split (chkN_sound [(2, 112549375, 1076540791973504, 159), (2, 116850625, 1117422087871232, 165), (2, 129754375, 1240065975564416, 183), (2, 134055625, 1280947271462144, 189), (2, 138356875, 1321828567359872, 195), (2, 151260625, 1444472455053056, 213), (2, 159863125, 1526235046848512, 225), (2, 172766875, 1648878934541696, 243), (2, 194273125, 1853285414030336, 273), (2, 198574375, 1894166709928064, 279)] (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 sk_nil)))))))))) 3 716875 6813549316288 39 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 224381875, 2139454485314432, 315), (2, 237285625, 2262098373007616, 333), (2, 241586875, 2302979668905344, 339), (2, 263093125, 2507386148393984, 369), (2, 267394375, 2548267444291712, 375)] (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 sk_nil))))) 3 716875 6813549316288 279 375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 716875 6813549316288 375 NB (by decide +kernel) rfl (by decide))))

private theorem near245 : Good 2 85811875 820494780824576 105 NB :=
  (chkN_sound [] sk_nil 2 85811875 820494780824576 105 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 105806875 1009839730245632 129 NB :=
  (chkN_sound [] sk_nil 2 105806875 1009839730245632 129 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 135799375 1293857154377216 165 NB :=
  (chkN_sound [] sk_nil 2 135799375 1293857154377216 165 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 150795625 1435865866443008 183 NB :=
  (chkN_sound [] sk_nil 2 150795625 1435865866443008 183 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 155794375 1483202103798272 189 NB :=
  (chkN_sound [] sk_nil 2 155794375 1483202103798272 189 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 160793125 1530538341153536 195 NB :=
  (chkN_sound [] sk_nil 2 160793125 1530538341153536 195 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 175789375 1672547053219328 213 NB :=
  (chkN_sound [] sk_nil 2 175789375 1672547053219328 213 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 185786875 1767219527929856 225 NB :=
  (chkN_sound [] sk_nil 2 185786875 1767219527929856 225 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 200783125 1909228239995648 243 NB :=
  (chkN_sound [] sk_nil 2 200783125 1909228239995648 243 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 210780625 2003900714706176 255 NB :=
  (chkN_sound [] sk_nil 2 210780625 2003900714706176 255 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 3 833125 7889372892544 45 NB :=
  (good_split (chkN_sound [(2, 85811875, 820494780824576, 105), (2, 105806875, 1009839730245632, 129), (2, 135799375, 1293857154377216, 165), (2, 150795625, 1435865866443008, 183), (2, 155794375, 1483202103798272, 189), (2, 160793125, 1530538341153536, 195), (2, 175789375, 1672547053219328, 213), (2, 185786875, 1767219527929856, 225), (2, 200783125, 1909228239995648, 243), (2, 210780625, 2003900714706176, 255)] (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 sk_nil)))))))))) 3 833125 7889372892544 45 255 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 833125 7889372892544 255 NB (by decide +kernel) rfl (by decide)))

private theorem near256 : Good 3 67444375 634915213920416 61 NB :=
  (chkN_sound [] sk_nil 3 67444375 634915213920416 61 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 3 1298125 12192667197568 69 NB :=
  (chkN_sound [] sk_nil 3 1298125 12192667197568 69 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 3 1414375 13268490773824 75 NB :=
  (chkN_sound [] sk_nil 3 1414375 13268490773824 75 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 4 19375 179303929376 33 NB :=
  (good_split (chkN_sound [(3, 716875, 6813549316288, 39), (3, 833125, 7889372892544, 45), (3, 67444375, 634915213920416, 61), (3, 1298125, 12192667197568, 69), (3, 1414375, 13268490773824, 75)] (sk_cons near244 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 sk_nil))))) 4 19375 179303929376 33 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 19375 179303929376 99 NB (by decide +kernel) rfl (by decide)))

private theorem near260 : Good 2 66623125 637066861072928 69 NB :=
  (chkN_sound [] sk_nil 2 66623125 637066861072928 69 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 150150625 1424031807104192 153 NB :=
  (chkN_sound [] sk_nil 2 150150625 1424031807104192 153 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 162083125 1536455370822944 165 NB :=
  (chkN_sound [] sk_nil 2 162083125 1536455370822944 165 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 3 994375 9368630309896 45 NB :=
  (good_split (chkN_sound [(2, 66623125, 637066861072928, 69), (2, 150150625, 1424031807104192, 153), (2, 162083125, 1536455370822944, 165)] (sk_cons near260 (sk_cons near261 (sk_cons near262 sk_nil))) 3 994375 9368630309896 45 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 994375 9368630309896 165 NB (by decide +kernel) rfl (by decide)))

private theorem near264 : Good 3 80498125 753961816530494 61 NB :=
  (chkN_sound [] sk_nil 3 80498125 753961816530494 61 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 3 1410625 13201251800308 63 NB :=
  (chkN_sound [] sk_nil 3 1410625 13201251800308 63 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 3 1549375 14478792297112 69 NB :=
  (chkN_sound [] sk_nil 3 1549375 14478792297112 69 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 4 23125 212923416134 39 NB :=
  (chkN_sound [(3, 994375, 9368630309896, 45), (3, 80498125, 753961816530494, 61), (3, 1410625, 13201251800308, 63), (3, 1549375, 14478792297112, 69)] (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 sk_nil)))) 4 23125 212923416134 39 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 3 45176875 424793421682916 45 NB :=
  (chkN_sound [] sk_nil 3 45176875 424793421682916 45 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 4 1050625 9654395947339 43 NB :=
  (chkN_sound [(3, 45176875, 424793421682916, 45)] (sk_cons near268 sk_nil) 4 1050625 9654395947339 43 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 3 59366875 556447331827244 49 NB :=
  (chkN_sound [] sk_nil 3 59366875 556447331827244 49 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 3 75491875 705852330979796 55 NB :=
  (chkN_sound [] sk_nil 3 75491875 705852330979796 55 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 3 1800625 16764917396656 69 NB :=
  (chkN_sound [] sk_nil 3 1800625 16764917396656 69 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 3 1961875 18244174814008 75 NB :=
  (chkN_sound [] sk_nil 3 1961875 18244174814008 75 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 4 26875 246542902892 45 NB :=
  (chkN_sound [(3, 59366875, 556447331827244, 49), (3, 75491875, 705852330979796, 55), (3, 1800625, 16764917396656, 69), (3, 1961875, 18244174814008, 75)] (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 sk_nil)))) 4 26875 246542902892 45 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 5 625 5603247793 11 NB :=
  (chkN_sound [(4, 330625, 3098596029529, 25), (4, 525625, 4880428827703, 31), (4, 19375, 179303929376, 33), (4, 23125, 212923416134, 39), (4, 1050625, 9654395947339, 43), (4, 26875, 246542902892, 45)] (sk_cons near224 (sk_cons near228 (sk_cons near259 (sk_cons near267 (sk_cons near269 (sk_cons near274 sk_nil)))))) 5 625 5603247793 11 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 3 20828125 197294932092544 45 NB :=
  (chkN_sound [] sk_nil 3 20828125 197294932092544 45 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 3 32453125 304910349597568 69 NB :=
  (chkN_sound [] sk_nil 3 32453125 304910349597568 69 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 4 484375 4483975729376 33 NB :=
  (chkN_sound [(3, 20828125, 197294932092544, 45), (3, 32453125, 304910349597568, 69)] (sk_cons near276 (sk_cons near277 sk_nil)) 4 484375 4483975729376 33 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 4648703125 44046093589660448 189 NB :=
  (chkN_sound [] sk_nil 2 4648703125 44046093589660448 189 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 3 24859375 234287731859896 45 NB :=
  (good_split (chkN_sound [(2, 4648703125, 44046093589660448, 189)] (sk_cons near279 sk_nil) 3 24859375 234287731859896 45 189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24859375 234287731859896 189 NB (by decide +kernel) rfl (by decide)))

private theorem near281 : Good 4 578125 5324721178634 39 NB :=
  (chkN_sound [(3, 24859375, 234287731859896, 45)] (sk_cons near280 sk_nil) 4 578125 5324721178634 39 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 4 671875 6165466627892 45 NB :=
  (chkN_sound [] sk_nil 4 671875 6165466627892 45 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 5 15625 140124241543 11 NB :=
  (chkN_sound [(4, 484375, 4483975729376, 33), (4, 578125, 5324721178634, 39), (4, 671875, 6165466627892, 45)] (sk_cons near278 (sk_cons near281 (sk_cons near282 sk_nil))) 5 15625 140124241543 11 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 5 390625 3503149085293 11 NB :=
  (chkN_sound [] sk_nil 5 390625 3503149085293 11 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 5 9765625 87578770179043 11 NB :=
  (chkN_sound [] sk_nil 5 9765625 87578770179043 11 NB (by decide +kernel) rfl (by decide))
private lemma checked {a : ℕ} (ha : 1 ≤ a)
    (h : 3^14*5^a*(11*13*17*19*21) < 10^21) :
    Good 5 (5^a) (sigmaPE 3 14 * sigmaPE 5 a) 11 NB := by
  have ha' : a ≤ 11 := by
    by_contra! hn
    have h0 : 3^14*5^12*(11*13*17*19*21) ≤ 3^14*5^a*(11*13*17*19*21) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 5) hn))
    omega
  interval_cases a
  · exact good_of_okB (by decide +kernel)
  · exact near222
  · exact good_of_okB (by decide +kernel)
  · exact near275
  · exact good_of_okB (by decide +kernel)
  · exact near283
  · exact good_of_okB (by decide +kernel)
  · exact near284
  · exact good_of_okB (by decide +kernel)
  · exact near285
  · exact good_of_okB (by decide +kernel)

private def Cov (N : ℕ) : Prop :=
  ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 108 ≤ t → t < 108 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 216 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 108 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 108 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 108 ≤ x := by
        have h0 : p * 108 = 108 * p := Nat.mul_comm p 108
        have : p * 108 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 108 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 216) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 108 ≤ t → t < 108 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 216 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma no_prod {p m n : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hn : ¬ p ∣ n) : ¬ p ∣ m * n :=
  fun h => (hp.dvd_mul.mp h).elim hm hn

private def rootChk (m s : ℕ) (l : List ℕ) : Bool :=
  nodupBool l && l.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 108 && Nat.ble (s - m - 108) iv.2)

private lemma root_ok {m s : ℕ} (hm : 0 < m) (hs : ∑ d ∈ m.divisors, d = s)
    (l : List ℕ) (h : rootChk m s l = true) : Cov m := by
  simp only [rootChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  have hv := validIvs_subsetSumIvs l (nodup_of_nodupBool h1)
  have hsub : l.toFinset ⊆ m.properDivisors := by
    intro d hd
    have h := List.all_eq_true.mp h2 d (List.mem_toFinset.mp hd)
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1,h.2⟩
  intro t ht hu
  have := propsum hm
  obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T,hT,he⟩ := hv iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, he⟩

private lemma repeat_three {m : ℕ} (h5 : 5 ∣ m) (h35 : 35 ≤ m) (hnd : ¬ 3 ∣ m)
    (h0 : Cov (m * 3 ^ 4)) :
    ∀ e, 4 ≤ e → Cov (m * 3 ^ e)
  | 0, he => by omega
  | k+1, he => by
    by_cases hk : k+1 = 4
    · rw [hk]; exact h0
    have ih := repeat_three h5 h35 hnd h0 k (by omega)
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hnd (dvd_zero _))
    have hmp : 0 < m * 3 ^ k := by positivity
    have hmp' : 0 < m * 3 ^ (k+1) := by positivity
    have hdiv : m * 3 ^ k ∣ m * 3 ^ (k+1) := ⟨3, by rw [pow_succ, mul_assoc]⟩
    have hbig : m * 81 ≤ m * 3 ^ k :=
      Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4 ≤ k))
    have h3 : 3 ∣ m * 3 ^ k := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hprop := three_le_prop h3 hmp
    refine cov_lift (by decide) hnd hm 5 ih ?_ ?_ ?_
    · intro c hc
      interval_cases c
      · exact ⟨∅, Finset.empty_subset _, by decide⟩
      · exact ⟨{1}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩), by decide⟩
      · exact ⟨{5}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨h5,hm.ne'⟩), by decide⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono hdiv hmp'.ne'), hs⟩
    · have hh := propsum_mono (dvd_mul_right m (3 ^ k)) hmp.ne'
      have := propsum hm
      omega

private def Res (p n : ℕ) : Prop := ∀ c, c < p → ∃ R : Finset ℕ,
    (∀ d ∈ R, d ∣ n) ∧ ∑ d ∈ R, d ≤ 240 ∧ (∑ d ∈ R, d) % p = c

private lemma repeat_prime {m p n : ℕ} (hp : p.Prime) (hlo : 5 ≤ p) (hhi : p ≤ 79)
    (hm : 0 < m) (hnd : ¬ p ∣ m) (hd : n ∣ m) (hres : Res p n)
    (h3 : 3 ∣ m) (h6 : 100000 ≤ m * p) (hc : Cov (m * p)) :
    ∀ k, 1 ≤ k → Cov (m * p ^ k)
  | 0, hk => by omega
  | 1, _ => by simpa using hc
  | k + 2, _ => by
    have ih := repeat_prime hp hlo hhi hm hnd hd hres h3 h6 hc (k+1) (by omega)
    have hM : 0 < m * p ^ (k + 1) := by positivity
    have hprop := three_le_prop (dvd_mul_of_dvd_left h3 (p ^ (k + 1))) hM
    have hbig := h6.trans (Nat.mul_le_mul_left m (Nat.le_self_pow (by omega : k + 1 ≠ 0) p))
    refine cov_lift hp hnd hm 240 ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨R,hR,hs⟩ := hres c hc
      exact ⟨R, fun d hd' => Nat.mem_divisors.mpr ⟨(hR d hd').trans hd,hm.ne'⟩,hs⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨p, by rw [pow_succ _ (k+1), mul_assoc]⟩ (by positivity)), hs⟩
    · have hm3 := three_le_prop h3 hm
      have hb := propsum_mono (dvd_mul_right m (p ^ (k+1))) hM.ne'
      have := propsum hm
      exact le_trans (by omega) (Nat.mul_le_mul_right _ hlo)

private def hit (ivs : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  ivs.any (fun iv => Nat.ble iv.1 t && Nat.ble t iv.2)

private lemma hit_ok {l : List ℕ} (hl : nodupBool l = true) {t : ℕ}
    (h : hit (subsetSumIvs l) t = true) : ∃ R ⊆ l.toFinset, ∑ d ∈ R, d = t := by
  obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  exact validIvs_subsetSumIvs l (nodup_of_nodupBool hl) iv hiv t hc.1 hc.2

private def resChk (p : ℕ) (l : List ℕ) : Bool :=
  let ivs := subsetSumIvs l
  (List.range p).all (fun c => (List.range 3).any (fun j => hit ivs (c + p * j)))

private lemma res_ok {p m : ℕ} (hp : p ≤ 79) (l : List ℕ) (hn : nodupBool l = true)
    (hd : ∀ d ∈ l, d ∣ m) (h : resChk p l = true) : Res p m := by
  intro c hc
  have h0 := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  obtain ⟨j,hj,ht⟩ := List.any_eq_true.mp h0
  obtain ⟨R,hR,hs⟩ := hit_ok hn ht
  refine ⟨R, fun d h => hd d (List.mem_toFinset.mp (hR h)),?_,?_⟩
  · have hj2 : j ≤ 2 := Nat.le_of_lt_succ (List.mem_range.mp hj)
    have hb := Nat.mul_le_mul hp hj2
    omega
  · rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

private def baseL : List ℕ := [405,135,81,45,27,15,9,5,3,1]

private lemma small_five {n t : ℕ} (hd : 405 ∣ n) (hb : 405 < n) (ht : t < 108) (hD : t ∉ Ds) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  have chk : ∀ j : Fin 108, j.val ∉ Ds → hit (subsetSumIvs baseL) j.val = true := by decide +kernel
  obtain ⟨T,hT,h⟩ := hit_ok (l := baseL) (by decide) (t := t) (chk ⟨t,ht⟩ hD)
  refine ⟨T, ?_, h⟩
  intro d h'
  have hdiv : ∀ d ∈ baseL, d ∣ 405 := by decide
  have hd' := hdiv d (List.mem_toFinset.mp (hT h'))
  exact Nat.mem_properDivisors.mpr ⟨hd'.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by decide) hd') hb⟩

private lemma approximate (j : ℕ) (h : j ≤ 110) :
    ∃ U ⊆ (405 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 8 := by
  have cert : ∀ i : Fin 111, (subsetSumIvs baseL.tail).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 8)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 8)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL.tail (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL.tail, 405 % d = 0 ∧ d < 405 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 405 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 24*q + 216 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 108 ≤ t) (ht' : t < 108*q + (108 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 108) / q
  have hj : j ≤ 110 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 108 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 108 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 108) q
    have hm := Nat.mod_lt (t - 108) hp.pos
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hd : 405 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 24 * q + 216 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq9 hnd hd hM hcov hbig k
    refine cov_lift hq hnd hM (108 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 108 < q * (108 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 108 q
        have := Nat.mod_lt 108 hq.pos
        omega
      have hhi := Nat.mul_div_le 108 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (108 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 405).trans hd) hM
      have aux : 24 * q * q + 216 * q + 4 * (∑ d ∈ M.properDivisors, d) ≤
          q * (∑ d ∈ M.properDivisors, d) + 4 * (24 * q + 216) := by
        obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 4 ≤ q by omega)
        nlinarith [Nat.mul_le_mul_left x hbig]
      nlinarith [Nat.mul_le_mul_left q h1]

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma root_test {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h79 : p ≤ 79)
    (l : List ℕ) (hr : rootChk (405*p) (726*(1+p)) l = true) (hs : resChk p baseL = true) :
    Cov (5 * p * 3 ^ 4) ∧ Res p 405 := by
  have hh : ∑ d ∈ (405*p).divisors, d = 726*(1+p) := by
    rw [show 405*p = 3 ^ 4 * 5 ^ 1 * p ^ 1 by ring,
      sig_mul_pow hp (no_prod hp (not_dvd_pow hp (by decide) (by omega)) (not_dvd_pow hp (by decide) (by omega))),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rw [sigmaPE_succ_eq p 0]
    change 726 * (1 + p * 1) = _
    rw [mul_one]
  rw [show 5 * p * 3 ^ 4 = 405*p by ring]
  exact ⟨root_ok (by omega) hh l hr, res_ok h79 baseL (by decide) (by decide) hs⟩

private lemma root_cases {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h79 : p ≤ 79) :
    Cov (5 * p * 3 ^ 4) ∧ Res p 405 := by
  have wh : ∀ p ∈ Finset.Icc 7 79, Nat.Prime p → p ∈ ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79] : List ℕ) := by decide +kernel
  have h := wh p (Finset.mem_Icc.mpr ⟨h7,h79⟩) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact root_test hp h7 h79 [945, 567, 405, 315, 189, 135, 105, 81, 63, 45, 35, 27, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [1485, 891, 495, 405, 297, 165, 135, 99, 81, 55, 45, 33, 27, 15, 11, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [1755, 1053, 585, 405, 351, 195, 135, 117, 81, 65, 45, 39, 27, 15, 13, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [2295, 1377, 765, 459, 405, 255, 153, 135, 85, 81, 51, 45, 27, 17, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [2565, 1539, 855, 513, 405, 285, 171, 135, 95, 81, 57, 45, 27, 19, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [3105, 1863, 1035, 621, 405, 345, 207, 135, 115, 81, 69, 45, 27, 23, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [3915, 2349, 1305, 783, 435, 405, 261, 145, 135, 87, 81, 45, 29, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [4185, 2511, 1395, 837, 465, 405, 279, 155, 135, 93, 81, 45, 31, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [4995, 2997, 1665, 999, 555, 405, 333, 185, 135, 111, 81, 45, 37, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [5535, 3321, 1845, 1107, 615, 405, 369, 205, 135, 123, 81, 45, 41, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [5805, 3483, 1935, 1161, 645, 405, 387, 215, 135, 129, 81, 45, 43, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [6345, 3807, 2115, 1269, 705, 423, 405, 235, 141, 135, 81, 47, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [7155, 4293, 2385, 1431, 795, 477, 405, 265, 159, 135, 81, 53, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [7965, 4779, 2655, 1593, 885, 531, 405, 295, 177, 135, 81, 59, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [8235, 4941, 2745, 1647, 915, 549, 405, 305, 183, 135, 81, 61, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [9045, 5427, 3015, 1809, 1005, 603, 405, 335, 201, 135, 81, 67, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [9585, 5751, 3195, 1917, 1065, 639, 405, 355, 213, 135, 81, 71, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [9855, 5913, 3285, 1971, 1095, 657, 405, 365, 219, 135, 81, 73, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [10665, 6399, 3555, 2133, 1185, 711, 405, 395, 237, 135, 81, 79, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)

private lemma initial {e a p b : ℕ} (hp : p.Prime) (h7 : 11 ≤ p) (h79 : p ≤ 79)
    (he : 14 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Cov (3 ^ e * 5 ^ a * p ^ b) ∧ 263063295 ≤ 3 ^ e * 5 ^ a * p ^ b ∧ 405 ∣ 3 ^ e * 5 ^ a * p ^ b := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have n3p : ¬ 3 ∣ p := fun h => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq h3 hp).mp h)
  have n5p : ¬ 5 ∣ p := fun h => (by omega : 5 ≠ p) ((Nat.prime_dvd_prime_iff_eq h5 hp).mp h)
  have hp0 := hp.pos
  have he0 : 4782969 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide : 0 < 3) he
  have ha0 := pow_ge_self (q := 5) (by decide) ha
  have hb0 := pow_ge_self hp.pos hb
  have h81 : 81 ∣ 3 ^ e := pow_dvd_pow 3 (by omega : 4 ≤ e)
  have h405 : 405 ∣ 3 ^ e * 5 ^ a := Nat.mul_dvd_mul h81 (dvd_pow_self 5 (by omega : a ≠ 0))
  obtain ⟨hraw,hres⟩ := root_cases hp (by omega) h79
  have c3 := repeat_three (dvd_mul_right 5 p) (by omega) (no_prod h3 (by decide) n3p) hraw e (by omega)
  rw [show 5 * p * 3 ^ e = 3 ^ e * p * 5 by ring] at c3
  have rp : Res 5 81 := res_ok (by decide) [81,27,9,3,1] (by decide) (by decide) (by decide +kernel)
  have c5 := repeat_prime h5 le_rfl (by decide) (by positivity) (no_prod h5 (not_dvd_pow h5 h3 (by decide)) n5p)
    (dvd_mul_of_dvd_left h81 p) rp (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : e ≠ 0)) p)
    (by have := Nat.mul_le_mul he0 h7; omega) c3 a ha
  rw [show 3 ^ e * p * 5 ^ a = 3 ^ e * 5 ^ a * p by ring] at c5
  have hm := Nat.mul_le_mul he0 ha0
  have hm' := Nat.mul_le_mul hm h7
  exact ⟨repeat_prime hp (by omega) h79 (by positivity) (no_prod hp (not_dvd_pow hp h3 (by omega))
    (not_dvd_pow hp h5 (by omega))) h405 hres ((by decide : 3 ∣ 405).trans h405) (by omega) c5 b hb,
    le_trans (by omega) (Nat.mul_le_mul_left _ hb0), dvd_mul_of_dvd_left h405 _⟩

private lemma advance {M q a : ℕ} (hM : Cov M) (hm : 263063295 ≤ M) (hd : 405 ∣ M)
    (hq : q.Prime) (h9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hq1 : M * q < 10^21)
    (hbound : M * q * q < 10^21 ∨ 500000000000 ≤ M) : Cov (M * q ^ a) := by
  have pos : 0 < M := by omega
  have hs := three_le_prop ((by decide : 3 ∣ 405).trans hd) pos
  apply cov_qlift hq h9 hnd hd pos hM _ a
  rcases hbound with hi|hi
  · have hq2 : q < 2000000 := by
      by_contra! hq2
      have := Nat.mul_le_mul (Nat.mul_le_mul hm hq2) hq2
      omega
    omega
  · have := Nat.mul_le_mul_right q hi
    omega

private lemma sig_all { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 7 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z) :
    ∑ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d =
      sigmaPE 3 e * sigmaPE 5 a * sigmaPE p b * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k := by
  have h5 : Nat.Prime 5 := by decide
  have h3 : Nat.Prime 3 := by decide
  have s0 := sum_divisors_prime_pow_eq_sigmaPE h3 e
  have s1 := congrArg (· * sigmaPE 5 a) s0
  rw [← sig_mul_pow h5 (not_dvd_pow h5 h3 (by omega))] at s1
  have s2 := congrArg (· * sigmaPE p b) s1
  rw [← sig_mul_pow hp (no_prod hp (not_dvd_pow hp h3 (by omega)) (not_dvd_pow hp h5 (by omega)))] at s2
  have s3 := congrArg (· * sigmaPE r c) s2
  rw [← sig_mul_pow hr (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))] at s3
  have s4 := congrArg (· * sigmaPE x i) s3
  rw [← sig_mul_pow hx (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))] at s4
  have s5 := congrArg (· * sigmaPE y j) s4
  rw [← sig_mul_pow hy (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))] at s5
  have s6 := congrArg (· * sigmaPE z k) s5
  rw [← sig_mul_pow hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))] at s6
  exact s6

private lemma ratio { e a p b r c x i y j z k P R X Y Z : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 7 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (hp2 : 2 ≤ P) (hr2 : 2 ≤ R) (hx2 : 2 ≤ X) (hy2 : 2 ≤ Y) (hz2 : 2 ≤ Z)
    (hp3 : P ≤ p) (hr3 : R ≤ r) (hx3 : X ≤ x) (hy3 : Y ≤ y) (hz3 : Z ≤ z)
    (hW : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird)
    (hcoef : 3 * (5 * P * R * X * Y * Z) ≤
      4 * (4 * (P-1) * (R-1) * (X-1) * (Y-1) * (Z-1))) : False := by
  have s6 := sig_all (e := e) (a := a) (b := b) (c := c) (i := i) (j := j) (k := k) hp hr hx hy hz hp1 hpr hrx hxy hyz
  have b0 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 5) le_rfl a).le
  have b1 := (sigmaPE_mul_sub_lt_of_le hp2 hp3 b).le
  have b2 := (sigmaPE_mul_sub_lt_of_le hr2 hr3 c).le
  have b3 := (sigmaPE_mul_sub_lt_of_le hx2 hx3 i).le
  have b4 := (sigmaPE_mul_sub_lt_of_le hy2 hy3 j).le
  have b5 := (sigmaPE_mul_sub_lt_of_le hz2 hz3 k).le
  have hv := Nat.mul_le_mul_left (sigmaPE 3 e)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4) b5)
  let d := 4 * (P-1) * (R-1) * (X-1) * (Y-1) * (Z-1)
  have h3e : sigmaPE 3 e * 2 ≤ 3 ^ e * 3 :=
    (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 3) le_rfl e).le
  have hm : sigmaPE 3 e * (5 * P * R * X * Y * Z) ≤ 2 * 3 ^ e * d := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc _ = sigmaPE 3 e * 2 * (5 * P * R * X * Y * Z) := by ring
      _ ≤ 3 ^ e * 3 * (5 * P * R * X * Y * Z) := Nat.mul_le_mul_right _ h3e
      _ = 3 ^ e * (3 * (5 * P * R * X * Y * Z)) := by ring
      _ ≤ 3 ^ e * (4 * d) := Nat.mul_le_mul_left _ hcoef
      _ = _ := by ring
  have hle : (sigmaPE 3 e * sigmaPE 5 a * sigmaPE p b * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k) * d ≤ 2 * (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) * d := by
    calc _ = sigmaPE 3 e * ((sigmaPE 5 a * (5-1)) * (sigmaPE p b * (P-1)) * (sigmaPE r c * (R-1)) *
          (sigmaPE x i * (X-1)) * (sigmaPE y j * (Y-1)) * (sigmaPE z k * (Z-1))) := by unfold d; norm_num; ring
      _ ≤ _ := hv
      _ = sigmaPE 3 e * (5 * P * R * X * Y * Z) * (5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) := by ring
      _ ≤ 2 * 3 ^ e * d * (5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) := Nat.mul_le_mul_right _ hm
      _ = _ := by ring
  have hd : 0 < d := by
    have bp : 0 < P-1 := by omega
    have br : 0 < R-1 := by omega
    have bx : 0 < X-1 := by omega
    have by' : 0 < Y-1 := by omega
    have bz : 0 < Z-1 := by omega
    unfold d
    positivity
  have hh := Nat.le_of_mul_le_mul_right hle hd
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) (by
    have := hp.pos; have := hr.pos; have := hx.pos; have := hy.pos; have := hz.pos; positivity)
  rw [s6] at hs
  omega

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

set_option maxHeartbeats 1500000 in
private lemma exclude { e a p b r c x i y j z k t : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp11 : 11 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 14) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k < 10^21) (hp79 : p ≤ 79)
    (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hgap : (∑ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d) = 2 * (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) + t)
    (hD : t ∈ Ds) : False := by
  have h5 : Nat.Prime 5 := by decide
  have h3 : Nat.Prime 3 := by decide
  have s0 := sum_divisors_prime_pow_eq_sigmaPE h3 e
  have s1 := congrArg (· * sigmaPE 5 a) s0
  rw [← sig_mul_pow h5 (not_dvd_pow h5 h3 (by omega))] at s1
  have s2 := congrArg (· * sigmaPE p b) s1
  rw [← sig_mul_pow hp (no_prod hp (not_dvd_pow hp h3 (by omega)) (not_dvd_pow hp h5 (by omega)))] at s2
  have s3 := congrArg (· * sigmaPE r c) s2
  rw [← sig_mul_pow hr (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))] at s3
  have s4 := congrArg (· * sigmaPE x i) s3
  rw [← sig_mul_pow hx (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))] at s4
  have s5 := congrArg (· * sigmaPE y j) s4
  rw [← sig_mul_pow hy (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))] at s5
  have s6 := congrArg (· * sigmaPE z k) s5
  rw [← sig_mul_pow hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))] at s6
  have hx17 : 17 ≤ x := by
    by_contra! h
    have hh : x = 15 ∨ x = 16 := by omega
    rcases hh with rfl|rfl
    · exact (by decide : ¬ Nat.Prime 15) hx
    · exact (by decide : ¬ Nat.Prime 16) hx
  have p0 := hp.pos; have r0 := hr.pos; have x0 := hx.pos; have y0 := hy.pos; have z0 := hz.pos
  have lb0 : 11 ≤ p ^ b := le_trans (hp11) (pow_ge_self hp.pos hb)
  have lb1 : 13 ≤ r ^ c := le_trans (by omega) (pow_ge_self hr.pos hc)
  have lb2 : 17 ≤ x ^ i := le_trans (hx17) (pow_ge_self hx.pos hi)
  have lb3 : 19 ≤ y ^ j := le_trans (by omega) (pow_ge_self hy.pos hj)
  have lb4 : 21 ≤ z ^ k := le_trans (by omega) (pow_ge_self hz.pos hk)
  have hlow : 3^e*5^a*(11*13*17*19*21) < 10^21 := by
    have hh := Nat.mul_le_mul_left (3^e*5^a) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul lb0 lb1) lb2) lb3) lb4)
    exact lt_of_le_of_lt hh (by simpa only [mul_assoc] using hn)
  have hg := checked ha (by rw [he] at hlow; exact hlow)
  have heq : 4782969 * 5^a = 3^e * 5^a := by rw [he]; rfl
  rw [← he] at hg
  have m0 : 3 ^ e * 5 ^ a ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * (p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ p ^ b) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < r ^ c)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < x ^ i)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl))))
  have hd0 := def_sig (by positivity) (hdef _ m0)
  rw [s1] at hd0
  have m1 : 3 ^ e * 5 ^ a * p ^ b ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * (r ^ c * x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ r ^ c) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < x ^ i)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl)))
  have hd1 := def_sig (by positivity) (hdef _ m1)
  rw [s2] at hd1
  have m2 : 3 ^ e * 5 ^ a * p ^ b * r ^ c ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * (x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ x ^ i) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl))
  have hd2 := def_sig (by positivity) (hdef _ m2)
  rw [s3] at hd2
  have m3 : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * (y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ y ^ j) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl)
  have hd3 := def_sig (by positivity) (hdef _ m3)
  rw [s4] at hd3
  have m4 : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * (z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    omega
  have hd4 := def_sig (by positivity) (hdef _ m4)
  rw [s5] at hd4
  rw [s6] at hgap
  refine hg (by positivity) (by rw [heq]; exact hd0) t hD [(p,b),(r,c),(x,i),(y,j),(z,k)] rfl ?_
    ⟨hp11,hp,hb,fun _ => ?_,hpr,hr,hc,fun _ => ?_,hrx,hx,hi,fun _ => ?_,hxy,hy,hj,
      fun _ => ?_,hyz,hz,hk,fun h => absurd rfl h,?_,?_⟩
  · intro w hw
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
    subst hw
    exact lt_of_le_of_lt hp79 (by decide)
  · rw [← heq] at hd1
    simpa only [mul_assoc] using hd1
  · rw [← heq] at hd2
    simpa only [mul_assoc] using hd2
  · rw [← heq] at hd3
    simpa only [mul_assoc] using hd3
  · rw [← heq] at hd4
    simpa only [mul_assoc] using hd4
  · rw [← heq] at hgap
    simpa only [mul_assoc] using hgap
  · rw [← heq] at hn
    simpa only [NB, mul_assoc] using hn

private lemma close { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 7 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 14) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) < 10^21)
    (hp11 : 11 ≤ p) (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hw : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : False := by
  have h79 : p ≤ 79 := by
    by_contra! hl
    exact ratio hp hr hx hy hz hp1 hpr hrx hxy hyz (by decide : 2 ≤ 80) (by decide : 2 ≤ 80)
      (by decide : 2 ≤ 80) (by decide : 2 ≤ 80) (by decide : 2 ≤ 80)
      hl (by omega) (by omega) (by omega) (by omega) hw (by decide)
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  let A := 3 ^ e * 5 ^ a * p ^ b
  let B := A * r ^ c
  let C := B * x ^ i
  let D := C * y ^ j
  let N := D * z ^ k
  change N.Weird at hw
  change D * z ^ k < 10^21 at hn
  obtain ⟨cA,mA,dA⟩ := initial hp hp11 h79 (by omega : 14 ≤ e) ha hb
  change 263063295 ≤ A at mA
  have lr := pow_ge_self hr.pos hc
  have lx := pow_ge_self hx.pos hi
  have ly := pow_ge_self hy.pos hj
  have lz := pow_ge_self hz.pos hk
  have lb : A * r ≤ B := Nat.mul_le_mul_left _ lr
  have lc : B * x ≤ C := Nat.mul_le_mul_left _ lx
  have ld : C * y ≤ D := Nat.mul_le_mul_left _ ly
  have ln : D * z ≤ N := Nat.mul_le_mul_left _ lz
  have nb : B < 10^21 := by
    exact lt_of_le_of_lt ((Nat.le_mul_of_pos_right B (pow_pos hx.pos i)).trans
      ((Nat.le_mul_of_pos_right C (pow_pos hy.pos j)).trans (Nat.le_mul_of_pos_right D (pow_pos hz.pos k)))) hn
  have nd' : D < 10^21 := lt_of_le_of_lt (Nat.le_mul_of_pos_right D (pow_pos hz.pos k)) hn
  have nc : C < 10^21 := lt_of_le_of_lt (Nat.le_mul_of_pos_right C (pow_pos hy.pos j)) nd'
  have mB : 3419822835 ≤ B := le_trans (Nat.mul_le_mul mA (by omega : 13 ≤ r)) lb
  have mC : 51297342525 ≤ C := le_trans (Nat.mul_le_mul mB (by omega : 15 ≤ x)) lc
  have mD : 872054822925 ≤ D := le_trans (Nat.mul_le_mul mC (by omega : 17 ≤ y)) ld
  have dB : 405 ∣ B := dvd_mul_of_dvd_left dA _
  have dC : 405 ∣ C := dvd_mul_of_dvd_left dB _
  have dD : 405 ∣ D := dvd_mul_of_dvd_left dC _
  have dN : 405 ∣ N := dvd_mul_of_dvd_left dD _
  have nr : ¬ r ∣ A := (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))
  have nx : ¬ x ∣ B := (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))
  have ny : ¬ y ∣ C := (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))
  have nz : ¬ z ∣ D := (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))
  have cB : Cov B := advance cA mA dA hr (by omega) nr (lt_of_le_of_lt lb nb)
    (Or.inl (lt_of_le_of_lt ((Nat.mul_le_mul lb (by omega : r ≤ x)).trans lc) nc))
  have cC : Cov C := advance cB (by omega) dB hx (by omega) nx (lt_of_le_of_lt lc nc)
    (Or.inl (lt_of_le_of_lt ((Nat.mul_le_mul lc (by omega : x ≤ y)).trans ld) nd'))
  have cD : Cov D := advance cC (by omega) dC hy (by omega) ny (lt_of_le_of_lt ld nd')
    (Or.inl (lt_of_le_of_lt ((Nat.mul_le_mul ld (by omega : y ≤ z)).trans ln) hn))
  have cN : Cov N := advance cD (by omega) dD hz (by omega) nz (lt_of_le_of_lt ln hn) (Or.inr (by omega))
  have hN : 405 < N := lt_of_lt_of_le (by omega : 405 < D) (Nat.le_mul_of_pos_right D (pow_pos hz.pos k))
  have hs := propsum (by omega : 0 < N)
  have ha' := hw.1
  unfold Nat.Abundant at ha'
  have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
  let t := (∑ d ∈ N.divisors, d) - 2 * N
  have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hi' : 108 ≤ t
    · exact cN t hi' (by unfold t; omega)
    · apply small_five dN hN (by omega)
      intro hD
      exact exclude hp hr hx hy hz hp11 hpr hrx hxy hyz he ha hb hc hi hj hk hn h79 hdef
        (t := t) (by change (∑ d ∈ N.divisors, d) = 2*N+t; unfold t; omega) hD
  obtain ⟨T,hT,heq⟩ := ht
  exact hw.2 (pseudoperfect_of_complement (by omega) hab hT heq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H1.lean
-- Use the sorted support argument of OddWeirdCover.sorted_support for the first two primes.
private lemma support {n : ℕ} (hn : n ≠ 0) (ho : Odd n) (hcard : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) :
    ∃ u q r s t, n.primeFactors.sort = [3,5,u,q,r,s,t] := by
  have info (p : ℕ) (hp : p ∈ n.primeFactors.sort) :
      p.Prime ∧ Odd p := by
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hd := Nat.dvd_of_mem_primeFactors hm
    exact ⟨Nat.prime_of_mem_primeFactors hm, ho.of_dvd_nat hd⟩
  have hlen : n.primeFactors.sort.length = 7 := by simpa using hcard
  have hmem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩ : p ∈ n.primeFactors)
  have m3 := hmem (by decide) h3
  have m5 := hmem (by decide) h5
  have ord : n.primeFactors.sort.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  generalize n.primeFactors.sort = L at info hlen m3 m5 ord ⊢
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨q, _ | ⟨r, _ | ⟨s, _ | ⟨t, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  obtain ⟨ha,ord⟩ := List.pairwise_cons.mp ord
  obtain ⟨hb,_⟩ := List.pairwise_cons.mp ord
  have hab := ha b (by simp)
  have a3 : a = 3 := by
    obtain ⟨hp, k,hk⟩ := info a (by simp)
    have := hp.two_le
    rcases List.mem_cons.mp m3 with h | h
    · exact h.symm
    · have := ha 3 h
      omega
  subst a
  have b5 : b = 5 := by
    obtain ⟨hp, k,hk⟩ := info b (by simp)
    rcases List.mem_cons.mp ((List.mem_cons.mp m5).resolve_left (by decide)) with h | h
    · exact h.symm
    · have := hb 5 h
      omega
  exact ⟨c,q,r,s,t, by rw [b5]⟩

private lemma finish {n : ℕ} (hn : n < 10^21) (ho : Odd n) (ha : n.Abundant)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 7) (h5 : 5 ∣ n)
    (h7 : ¬ 7 ∣ n) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) (he : n.factorization 3 = 14) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by obtain ⟨j,hj⟩ := ho; omega
  obtain ⟨u,q,r,s,t,hsort⟩ := support hn0 ho hc h3 h5
  have hi (p : ℕ) (hp : p ∈ [3,5,u,q,r,s,t]) : p.Prime ∧ Odd p ∧ 0 < n.factorization p := by
    rw [← hsort] at hp
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hp' := Nat.prime_of_mem_primeFactors hm
    have hd' := Nat.dvd_of_mem_primeFactors hm
    exact ⟨hp', ho.of_dvd_nat hd', hp'.factorization_pos_of_dvd hn0 hd'⟩
  have horder := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at horder
  have tail : [5,u,q,r,s,t].Pairwise (· < ·) := (List.pairwise_cons.mp horder).2
  obtain ⟨hlu,htu⟩ := List.pairwise_cons.mp tail
  obtain ⟨hl0,ht0⟩ := List.pairwise_cons.mp htu
  have h5u := hlu u (by simp)
  obtain ⟨pu,ou,eu⟩ := hi u (by simp)
  have ⟨_,hu⟩ := ou
  obtain ⟨hl1,ht1⟩ := List.pairwise_cons.mp ht0
  obtain ⟨hl2,ht2⟩ := List.pairwise_cons.mp ht1
  obtain ⟨hl3,_⟩ := List.pairwise_cons.mp ht2
  have huq := hl0 q (by simp)
  have hqr := hl1 r (by simp)
  have hrs := hl2 s (by simp)
  have hst := hl3 t (by simp)
  obtain ⟨pq,oq,eq⟩ := hi q (by simp)
  obtain ⟨pr,orr,er⟩ := hi r (by simp)
  obtain ⟨ps,os,es⟩ := hi s (by simp)
  obtain ⟨pt,ot,et⟩ := hi t (by simp)
  have ⟨_,hq⟩ := oq
  have ⟨_,hr⟩ := orr
  have ⟨_,hs⟩ := os
  have ⟨_,ht⟩ := ot
  have hprod : 3 ^ n.factorization 3 * 5 ^ n.factorization 5 * u ^ n.factorization u *
      q ^ n.factorization q * r ^ n.factorization r * s ^ n.factorization s * t ^ n.factorization t = n := by
    have h := (Nat.prod_primeFactors_pow_factorization hn0).symm
    have h' : (n.primeFactors.sort.map (fun p => p ^ n.factorization p)).prod = n := by
      rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
      exact h
    rw [hsort] at h'
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at h'
    simpa only [mul_one, mul_assoc] using h'
  have hu11 : 11 ≤ u := by
    have hne : u ≠ 7 := by
      intro hu7
      have hm : 7 ∈ n.primeFactors.sort := by rw [hsort,hu7]; simp
      exact h7 (Nat.dvd_of_mem_primeFactors (by simpa using hm : 7 ∈ n.primeFactors))
    by_contra! h
    have h9 : u = 9 := by omega
    rw [h9] at pu
    exact (by decide : ¬ Nat.Prime 9) pu
  by_contra hw
  exact close pu pq pr ps pt (by omega) (by omega) (by omega) (by omega) (by omega)
    he (hi 5 (by simp)).2.2 eu eq er es et (by rw [hprod]; exact hn) hu11
    (by rw [hprod]; exact hdef) (by rw [hprod]; exact ⟨ha, hw⟩)

end FiveValuations

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hn ho ha hd h3 hc h5 h7 he
  exact FiveValuations.finish hn ho ha h3 hc h5 h7 hd he
