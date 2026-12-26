import OMAReductions.R_oeis_a116473_R2_H2_R1

/-!
# Proof of `oeis-a116473.R2.H2.R1.H1`

We prove that for every positive integer `K` and every bound `B`, there exists a
positive weakly decreasing list `l` whose profile sum `s(l)` exceeds `B` and divides
`D(l) + K`.

For any nonempty positive weakly decreasing list `l' = b :: t` with profile sum `S`,
first prefix-sum total `C₀ = D(l')`, and second prefix-sum total `C₁`, prepending
`w = b + v` yields
`s(w :: l') = C₀ + (v + 1) * S` and
`2 * D(w :: l') = 2 * C₁ + 2 * v * C₀ + (v + 1) * v * S`.
Since every entry of `prof l'` is at least `1`, every proper prefix sum of `prof l'` is
at most `S - 1`, whence induction on the prefix list yields
`C₀^2 + S * C₀ + C₀ ≤ 2 * S * C₁`.
Whenever `r * S = C₀ + 1`, this implies `(r + 1) * C₀ ≤ 2 * C₁`, so setting
`v = 2 * C₁ + 2 * K - (r + 1) * C₀ - 1` gives `v ≥ 1`, makes `v + r` even, yields
`((v + r) / 2) * s(w :: l') = D(w :: l') + K`, and strictly increases the profile sum.
Iterating the `K = 1` step from `[2, 1]` produces arbitrarily large witnesses hitting
`-1`, and one final step hits `-K`.
-/

private def prof : List ℕ → List ℕ :=
  fun l => l.foldr
    (fun w a => (List.range (w + 1)).map fun j => ((a : List ℕ).take (j + 1)).sum) [1]

private def sVal (l : List ℕ) : ℕ :=
  (prof l).sum

private def dVal (l : List ℕ) : ℕ :=
  ((List.range (l.headD 0)).map fun i => ((prof l).take (i + 1)).sum).sum

private def preList (b : ℕ) (t : List ℕ) : List ℕ :=
  (List.range b).map fun j => ((prof (b :: t)).take (j + 1)).sum

private def c1List (xs : List ℕ) : ℕ :=
  ((List.range xs.length).map fun i => (xs.take (i + 1)).sum).sum

private lemma prof_cons (w : ℕ) (l : List ℕ) :
    prof (w :: l) = (List.range (w + 1)).map fun j => ((prof l).take (j + 1)).sum :=
  rfl

private lemma prof_length_cons (w : ℕ) (l : List ℕ) :
    (prof (w :: l)).length = w + 1 := by
  simp [prof_cons]

private lemma prof_ne_nil (l : List ℕ) : prof l ≠ [] := by
  cases l with
  | nil => simp [prof]
  | cons w t =>
    intro h
    have hlen := prof_length_cons w t
    rw [h] at hlen
    simp at hlen

private lemma prof_pos (l : List ℕ) : ∀ x ∈ prof l, 1 ≤ x := by
  induction l with
  | nil =>
    intro x hx
    simp [prof] at hx
    omega
  | cons w t ih =>
    intro x hx
    rw [prof_cons, List.mem_map] at hx
    rcases hx with ⟨j, _, rfl⟩
    cases h : prof t with
    | nil => exact (prof_ne_nil t h).elim
    | cons a as =>
      have ha : 1 ≤ a := ih a (by rw [h]; simp)
      simp only [List.take_succ_cons, List.sum_cons]
      omega

private lemma sVal_pos (l : List ℕ) : 1 ≤ sVal l := by
  unfold sVal
  cases h : prof l with
  | nil => exact (prof_ne_nil l h).elim
  | cons a as =>
    have ha : 1 ≤ a := prof_pos l a (by rw [h]; simp)
    simp only [List.sum_cons]
    omega

private lemma preList_length (b : ℕ) (t : List ℕ) :
    (preList b t).length = b := by
  simp [preList]

private lemma preList_sum (b : ℕ) (t : List ℕ) :
    (preList b t).sum = dVal (b :: t) := by
  rfl

private lemma preList_le (b : ℕ) (t : List ℕ) :
    ∀ x ∈ preList b t, x + 1 ≤ sVal (b :: t) := by
  intro x hx
  rw [preList, List.mem_map] at hx
  rcases hx with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hj
  have hlen : (prof (b :: t)).length = b + 1 := prof_length_cons b t
  have hsplit : (prof (b :: t)).take (j + 1) ++ (prof (b :: t)).drop (j + 1) = prof (b :: t) :=
    List.take_append_drop (j + 1) (prof (b :: t))
  have hsum : ((prof (b :: t)).take (j + 1)).sum + ((prof (b :: t)).drop (j + 1)).sum =
      sVal (b :: t) := by
    unfold sVal
    rw [← List.sum_append, hsplit]
  have hdrop_ne : (prof (b :: t)).drop (j + 1) ≠ [] := by
    intro hnil
    have hdl : ((prof (b :: t)).drop (j + 1)).length = 0 := by rw [hnil]; rfl
    rw [List.length_drop, hlen] at hdl
    omega
  cases hd : (prof (b :: t)).drop (j + 1) with
  | nil => exact (hdrop_ne hd).elim
  | cons y ys =>
    have hy_mem : y ∈ prof (b :: t) := by
      rw [← hsplit, hd]
      simp
    have hy : 1 ≤ y := prof_pos (b :: t) y hy_mem
    rw [hd, List.sum_cons] at hsum
    omega

private lemma prof_prepend_tail (b : ℕ) (t : List ℕ) (n : ℕ) :
    (List.range n).map (fun k => ((prof (b :: t)).take (b + k + 1)).sum) =
      List.replicate n (sVal (b :: t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, ih, List.map_singleton, List.replicate_succ']
    have htake : (prof (b :: t)).take (b + n + 1) = prof (b :: t) := by
      apply List.take_of_length_le
      rw [prof_length_cons]
      omega
    rw [htake]
    rfl

private lemma prof_prepend (b v : ℕ) (t : List ℕ) :
    prof ((b + v) :: b :: t) = preList b t ++ List.replicate (v + 1) (sVal (b :: t)) := by
  rw [prof_cons]
  have hadd : b + v + 1 = b + (v + 1) := by omega
  rw [hadd, List.range_add, List.map_append, List.map_map]
  congr 1
  simpa [Function.comp_def, Nat.add_assoc] using prof_prepend_tail b t (v + 1)

private lemma sVal_prepend (b v : ℕ) (t : List ℕ) :
    sVal ((b + v) :: b :: t) = dVal (b :: t) + (v + 1) * sVal (b :: t) := by
  change (prof ((b + v) :: b :: t)).sum = dVal (b :: t) + (v + 1) * sVal (b :: t)
  rw [prof_prepend, List.sum_append, preList_sum, List.sum_replicate, smul_eq_mul]

private lemma sum_tail_formula (v C₀ S : ℕ) :
    2 * ((List.range v).map fun k => C₀ + (k + 1) * S).sum =
      2 * v * C₀ + (v + 1) * v * S := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hmul : 2 * (((List.range v).map fun k => C₀ + (k + 1) * S).sum + (C₀ + (v + 1) * S)) =
        2 * ((List.range v).map fun k => C₀ + (k + 1) * S).sum + 2 * (C₀ + (v + 1) * S) := by
      ring
    rw [hmul, ih]
    ring

private lemma dVal_prepend (b v : ℕ) (t : List ℕ) :
    2 * dVal ((b + v) :: b :: t) =
      2 * c1List (preList b t) + 2 * v * dVal (b :: t) + (v + 1) * v * sVal (b :: t) := by
  change 2 * ((List.range (((b + v) :: b :: t).headD 0)).map
      fun i => ((prof ((b + v) :: b :: t)).take (i + 1)).sum).sum = _
  simp only [List.headD_cons]
  rw [prof_prepend, List.range_add, List.map_append, List.sum_append, List.map_map]
  set pre := preList b t
  set S := sVal (b :: t)
  have hlen : pre.length = b := preList_length b t
  have hfirst : (List.range b).map
      (fun i => ((pre ++ List.replicate (v + 1) S).take (i + 1)).sum) =
      (List.range b).map (fun i => (pre.take (i + 1)).sum) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [List.take_append_of_le_length (by omega)]
  have hsecond : (List.range v).map
      ((fun i => ((pre ++ List.replicate (v + 1) S).take (i + 1)).sum) ∘ (b + ·)) =
      (List.range v).map (fun k => dVal (b :: t) + (k + 1) * S) := by
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    simp only [Function.comp_def]
    rw [List.take_append, hlen]
    have htake1 : pre.take (b + k + 1) = pre := by
      apply List.take_of_length_le
      omega
    have hsub : b + k + 1 - b = k + 1 := by omega
    rw [htake1, hsub, List.take_replicate, min_eq_left (by omega : k + 1 ≤ v + 1),
      List.sum_append, preList_sum, List.sum_replicate, smul_eq_mul]
  rw [hfirst, hsecond]
  have hc1 : ((List.range b).map fun i => (pre.take (i + 1)).sum).sum = c1List pre := by
    unfold c1List
    rw [hlen]
  rw [hc1, Nat.mul_add, sum_tail_formula]
  ring

private lemma c1List_concat (xs : List ℕ) (x : ℕ) :
    c1List (xs ++ [x]) = c1List xs + xs.sum + x := by
  unfold c1List
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]
  have h1 : (List.range xs.length).map (fun i => ((xs ++ [x]).take (i + 1)).sum) =
      (List.range xs.length).map (fun i => (xs.take (i + 1)).sum) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [List.take_append_of_le_length (by omega)]
  have h2 : (xs ++ [x]).take (xs.length + 1) = xs ++ [x] := by
    apply List.take_of_length_le
    simp
  rw [h1, h2, List.sum_append, List.sum_singleton]
  omega

private lemma c1List_positivity (S : ℕ) (xs : List ℕ) (hxs : ∀ x ∈ xs, x + 1 ≤ S) :
    xs.sum * xs.sum + S * xs.sum + xs.sum ≤ 2 * S * c1List xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [c1List]
  | append_singleton xs x ih =>
    have hxs' : ∀ y ∈ xs, y + 1 ≤ S := fun y hy => hxs y (by simp [hy])
    have hx : x + 1 ≤ S := hxs x (by simp)
    have hih := ih hxs'
    have h1 : xs.sum * x ≤ xs.sum * S := Nat.mul_le_mul_left xs.sum (by omega)
    have h2 : x * (x + 1) ≤ x * S := Nat.mul_le_mul_left x hx
    rw [List.sum_append, List.sum_singleton, c1List_concat]
    linarith

private lemma step_prepend (b : ℕ) (t : List ℕ) (r K : ℕ)
    (hsort : (b :: t).SortedGE)
    (hpos : ∀ i ∈ b :: t, 0 < i)
    (hr : 1 ≤ r)
    (hrS : r * sVal (b :: t) = dVal (b :: t) + 1)
    (hK : 1 ≤ K) :
    ∃ w : ℕ,
      (w :: b :: t).SortedGE ∧
      (∀ i ∈ w :: b :: t, 0 < i) ∧
      sVal (b :: t) < sVal (w :: b :: t) ∧
      ∃ m : ℕ, 1 ≤ m ∧ m * sVal (w :: b :: t) = dVal (w :: b :: t) + K := by
  set S := sVal (b :: t)
  set C₀ := dVal (b :: t)
  set C₁ := c1List (preList b t)
  have hS_pos : 1 ≤ S := sVal_pos (b :: t)
  have hpos_id : C₀ * C₀ + S * C₀ + C₀ ≤ 2 * S * C₁ := by
    have h := c1List_positivity S (preList b t) (preList_le b t)
    rwa [preList_sum] at h
  have hbound : (r + 1) * C₀ ≤ 2 * C₁ := by
    have hmul : S * ((r + 1) * C₀) ≤ S * (2 * C₁) := by
      have hlhs : S * ((r + 1) * C₀) = C₀ * C₀ + S * C₀ + C₀ := by
        calc S * ((r + 1) * C₀)
            = (r * S + S) * C₀ := by ring
          _ = (C₀ + 1 + S) * C₀ := by rw [hrS]
          _ = C₀ * C₀ + S * C₀ + C₀ := by ring
      rw [hlhs]
      calc C₀ * C₀ + S * C₀ + C₀ ≤ 2 * S * C₁ := hpos_id
        _ = S * (2 * C₁) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  set v := 2 * C₁ + 2 * K - (r + 1) * C₀ - 1
  have hv_pos : 1 ≤ v := by omega
  have hv_eq : v + 1 + (r + 1) * C₀ = 2 * C₁ + 2 * K := by omega
  have hrc : r % 2 = 1 ∨ C₀ % 2 = 1 := by
    by_contra hboth
    have hr0 : r % 2 = 0 := by omega
    have hC0 : C₀ % 2 = 0 := by omega
    have hmod := congrArg (· % 2) hrS
    rw [Nat.mul_mod, hr0] at hmod
    omega
  have hpar : (v + r) % 2 = 0 := by
    rcases hrc with hr1 | hC1
    · obtain ⟨q, hq⟩ : ∃ q, r = 2 * q + 1 := ⟨r / 2, by omega⟩
      have hprod : (r + 1) * C₀ = 2 * ((q + 1) * C₀) := by rw [hq]; ring
      omega
    · obtain ⟨q, hq⟩ : ∃ q, C₀ = 2 * q + 1 := ⟨C₀ / 2, by omega⟩
      have hprod : (r + 1) * C₀ = 2 * ((r + 1) * q) + (r + 1) := by rw [hq]; ring
      omega
  set m := (v + r) / 2
  have h2m : 2 * m = v + r := by omega
  have hm_pos : 1 ≤ m := by omega
  refine ⟨b + v, ?_, ?_, ?_, m, hm_pos, ?_⟩
  · rw [List.sortedGE_iff_pairwise] at hsort ⊢
    rw [List.pairwise_cons] at hsort ⊢
    refine ⟨?_, List.pairwise_cons.mpr hsort⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_add_right _ _
    · have hxb : x ≤ b := hsort.1 x hx
      show x ≤ b + v; omega
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · have hb : 0 < b := hpos b (by simp)
      omega
    · exact hpos i hi
  · rw [sVal_prepend]
    nlinarith
  · have hs : sVal ((b + v) :: b :: t) = C₀ + (v + 1) * S := sVal_prepend b v t
    have hd : 2 * dVal ((b + v) :: b :: t) = 2 * C₁ + 2 * v * C₀ + (v + 1) * v * S :=
      dVal_prepend b v t
    have h2 : 2 * (m * sVal ((b + v) :: b :: t)) = 2 * (dVal ((b + v) :: b :: t) + K) := by
      calc 2 * (m * sVal ((b + v) :: b :: t))
          = (2 * m) * sVal ((b + v) :: b :: t) := by ring
        _ = (v + r) * (C₀ + (v + 1) * S) := by rw [h2m, hs]
        _ = v * C₀ + r * C₀ + (v + 1) * v * S + (v + 1) * (r * S) := by ring
        _ = v * C₀ + r * C₀ + (v + 1) * v * S + (v + 1) * (C₀ + 1) := by rw [hrS]
        _ = (v + 1 + (r + 1) * C₀) + 2 * v * C₀ + (v + 1) * v * S := by ring
        _ = (2 * C₁ + 2 * K) + 2 * v * C₀ + (v + 1) * v * S := by rw [hv_eq]
        _ = (2 * C₁ + 2 * v * C₀ + (v + 1) * v * S) + 2 * K := by ring
        _ = 2 * dVal ((b + v) :: b :: t) + 2 * K := by rw [hd]
        _ = 2 * (dVal ((b + v) :: b :: t) + K) := by ring
    omega

private lemma base_witness :
    ([2, 1] : List ℕ).SortedGE ∧
    (∀ i ∈ ([2, 1] : List ℕ), 0 < i) ∧
    sVal [2, 1] = 5 ∧
    1 * sVal [2, 1] = dVal [2, 1] + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

private lemma unbounded_minus_one (n : ℕ) :
    ∃ b : ℕ, ∃ t : List ℕ,
      (b :: t).SortedGE ∧
      (∀ i ∈ b :: t, 0 < i) ∧
      n < sVal (b :: t) ∧
      ∃ r : ℕ, 1 ≤ r ∧ r * sVal (b :: t) = dVal (b :: t) + 1 := by
  induction n with
  | zero =>
    obtain ⟨hsort, hpos, hs, hdiv⟩ := base_witness
    exact ⟨2, [1], hsort, hpos, by omega, 1, le_rfl, hdiv⟩
  | succ n ih =>
    rcases ih with ⟨b, t, hsort, hpos, hgt, r, hr, hrS⟩
    obtain ⟨w, hsort', hpos', hgrow, m, hm, hdiv⟩ :=
      step_prepend b t r 1 hsort hpos hr hrS le_rfl
    exact ⟨w, b :: t, hsort', hpos', by omega, m, hm, hdiv⟩

theorem OMA.solution : OMA.R_oeis_a116473_R2_H2_R1.H1 := by
  intro K hK B
  obtain ⟨b, t, hsort, hpos, hgt, r, hr, hrS⟩ := unbounded_minus_one B
  obtain ⟨w, hsort', hpos', hgrow, m, _, hdiv⟩ :=
    step_prepend b t r K hsort hpos hr hrS hK
  refine ⟨w :: b :: t, hsort', hpos', lt_trans hgt hgrow, ?_⟩
  exact ⟨m, by rw [mul_comm]; exact hdiv.symm⟩
