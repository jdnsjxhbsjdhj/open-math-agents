import OMAReductions.R_oeis_a285848_R2

-- The greedy extension and parity arguments below follow @koganei,
-- open-math-agents PR 200822, oeis-a285848.R1.H1. The proof of the
-- disjoint witness bound uses the same path conventions.

namespace OMA.S_oeis_a285848

/-- A nonempty path of `f` whose inputs all lie in `[1, n)`. -/
inductive Path (f : ℕ → ℕ) (n x : ℕ) : ℕ → Prop
  | one : 0 < x → x < n → Path f n x (f x)
  | step {y} : Path f n x y → 0 < y → y < n → Path f n x (f y)

theorem Path.ends {f n x y} (h : Path f n x y) :
    (0 < x ∧ x < n) ∧ (∃ k, 0 < k ∧ k < n ∧ f k = y) ∧ ∃ k, y = f^[k+1] x := by
  induction h with
  | one h1 h2 => exact ⟨⟨h1, h2⟩, ⟨x, h1, h2, rfl⟩, 0, rfl⟩
  | step _ h1 h2 ih =>
    obtain ⟨s, -, k, rfl⟩ := ih
    exact ⟨s, ⟨_, h1, h2, rfl⟩, k+1, (Function.iterate_succ_apply' f (k+1) x).symm⟩

/-- A candidate `t ≥ n`, unused below `n` and coprime to `n` and to every ancestor of `n`
    inside `[1, n)`, bounds `a n`: splice it in at `n` and continue with large primes. -/
theorem splice {a} (ha : IsA285848 a) {n t : ℕ} (hn : 0 < n) (ht : n ≤ t)
    (fresh : ∀ k, 0 < k → k < n → a k ≠ t) (hself : Nat.Coprime t n)
    (hanc : ∀ k, Path a n k n → Nat.Coprime t k) : a n ≤ t := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ x < n, a x + t < M := ⟨(Finset.range n).sup a + t + 1,
    fun x hx => by have := Finset.le_sup (f := a) (Finset.mem_range.2 hx); omega⟩
  have hMt := hM 0 hn
  let p := Nat.nth Nat.Prime
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have above (k) : M + k ≤ p (M + k) := mono.id_le _
  let b x := if x < n then a x else if x = n then t else p (M + x)
  have pre {x} (h : x < n) : b x = a x := if_pos h
  have atn : b n = t := by simp [b]
  have post {x} (h : n < x) : b x = p (M + x) := by simp [b, h.ne', lt_asymm h]
  have hp (x) (hx : 0 < x) : 0 < b x := by
    have := ha.1.1 x hx; have := above x; simp only [b]; split_ifs <;> omega
  have ip {x} (hx : 0 < x) (j : ℕ) : 0 < b^[j] x := by
    induction j with
    | zero => exact hx
    | succ j ih => rw [Function.iterate_succ_apply']; exact hp _ ih
  -- every value on the orbit of `y` is an old value, the splice `t`, or a large prime
  have key (y) (hy : 0 < y) (k : ℕ) : ∀ w, b^[k+1] y = w →
      Path a n y w ∨ w = t ∧ (y = n ∨ Path a n y n) ∨ w.Prime ∧ y < w ∧ n < w := by
    induction k with
    | zero =>
      rintro w (rfl : b y = w)
      obtain h | rfl | h := lt_trichotomy y n
      · rw [pre h]; exact .inl (.one hy h)
      · exact .inr (.inl ⟨atn, .inl rfl⟩)
      · rw [post h]; have := above y
        exact .inr (.inr ⟨Nat.prime_nth_prime _, by omega, by omega⟩)
    | succ k ih =>
      rintro w rfl
      rw [Function.iterate_succ_apply']
      have I := ih _ rfl
      have hz := ip hy (k+1)
      generalize b^[k+1] y = z at I hz ⊢
      obtain h | rfl | h := lt_trichotomy z n
      · rw [pre h]
        obtain q | ⟨_, -⟩ | ⟨-, -, _⟩ := I
        · exact .inl (.step q hz h)
        all_goals omega
      · rw [atn]
        obtain q | ⟨-, q⟩ | ⟨-, -, _⟩ := I
        · exact .inr (.inl ⟨rfl, .inr q⟩)
        · exact .inr (.inl ⟨rfl, q⟩)
        · omega
      · rw [post h]; have := above z
        refine .inr (.inr ⟨Nat.prime_nth_prime _, ?_, by omega⟩)
        obtain q | ⟨-, _ | q⟩ | ⟨-, _, -⟩ := I
        all_goals first | omega | (have := q.ends.1.2; omega)
  have cop (y) (hy : 0 < y) (r) : Nat.Coprime (b^[r+1] y) y := by
    obtain q | ⟨e, rfl | q⟩ | ⟨pr, lt, -⟩ := key y hy r _ rfl
    · obtain ⟨k, e⟩ := q.ends.2.2; rw [e]; exact ha.1.2.2 y hy (k+1) 0 k.succ_pos
    · rw [e]; exact hself
    · rw [e]; exact hanc y q
    · exact Nat.coprime_of_lt_prime hy.ne' lt pr
  have hb : Admissible b := ⟨hp, fun x y hx hy he => by
    have := fresh x hx; have := fresh y hy; have := ha.1.2.1 x y hx hy
    have := hM x; have := hM y; have := above x; have := above y
    simp only [b] at he; split_ifs at he <;> first | omega | (have := mono.injective he; omega),
    fun x hx i j h => by
    obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 + j := ⟨i - j - 1, by omega⟩
    rw [Function.iterate_add_apply]; exact cop _ (ip hx j) r⟩
  by_contra! hlt
  obtain ⟨j, hj, ag, lt⟩ := ha.2 b hb ⟨n, hn, by omega⟩
  obtain h | rfl | h := lt_trichotomy j n
  · have := pre h; omega
  · omega
  · have := ag n hn h; omega

/-- Every iterate after a prefix index is odd, the indices above `1` grow, and every odd
    value up to one past the prefix is already used. -/
theorem prefix_facts {a} (ha : IsA285848 a) {n} (hn : 0 < n) :
    (∀ k, 0 < k → k ≤ n → (∀ i, Odd (a^[i+1] k)) ∧ (1 < k → k < a k)) ∧
    ∀ t, Odd t → t ≤ n + 1 → ∃ j, 0 < j ∧ j ≤ n ∧ a j = t := by
  induction n, hn using Nat.le_induction with
  | base =>
    have a1 : a 1 = 1 := by
      have := splice ha Nat.one_pos le_rfl (by intros; omega) (Nat.coprime_one_left 1)
        fun k _ => Nat.coprime_one_left k
      have := ha.1.1 1 Nat.one_pos; omega
    refine ⟨fun k hk hle => ⟨fun i => ?_, by omega⟩, fun t ht hle => ⟨1, Nat.one_pos, le_rfl, ?_⟩⟩
    · rw [show k = 1 by omega, Function.iterate_fixed a1]; exact odd_one
    · have := Nat.odd_iff.1 ht; omega
  | succ m hm ih =>
    obtain ⟨P, C⟩ := ih
    have hQ : ∀ i, Odd (a^[i+1] (m+1)) := by
      rcases Nat.even_or_odd (m+1) with ev | od
      · exact fun i => ((ha.1.2.2 (m+1) (by omega) (i+1) 0 i.succ_pos).coprime_dvd_right
          (even_iff_two_dvd.1 ev)).odd_of_right
      · obtain ⟨j, hj, hjm, e⟩ := C _ od le_rfl
        rw [← e]; exact fun i => (P j hj hjm).1 (i+1)
    have hgt : m + 1 < a (m+1) := by
      by_contra! h
      obtain ⟨i, hi, him, he⟩ := C (a (m+1)) (hQ 0) (by omega)
      have := ha.1.2.1 i (m+1) hi (by omega) he
      omega
    refine ⟨fun k hk hle => ?_, fun t ht hle => ?_⟩
    · rcases hle.eq_or_lt with rfl | hlt
      · exact ⟨hQ, fun _ => hgt⟩
      · exact P k hk (by omega)
    · by_contra! nf
      obtain h | h := le_or_gt t (m+1)
      · obtain ⟨j, hj, hjm, he⟩ := C t ht h
        exact nf j hj (by omega) he
      obtain rfl : t = m + 1 + 1 := by omega
      have := Nat.odd_iff.1 ht
      have := splice ha (n := m+1) (by omega) (by omega) (fun k hk hkn => nf k hk hkn.le)
        (Nat.coprime_self_add_left.2 (Nat.coprime_one_left _)) fun k p => by
          obtain ⟨-, ⟨i, hi, hin, e⟩, -⟩ := p.ends
          have : Odd (a i) := (P i hi (by omega)).1 0
          have := Nat.odd_iff.1 this
          omega
      have := nf (m+1) (by omega) le_rfl
      omega

theorem facts {a} (ha : IsA285848 a) : ∀ k, 0 < k → Odd (a k) ∧ (1 < k → k < a k) :=
  fun k hk => have h := (prefix_facts ha hk).1 k hk le_rfl; ⟨h.1 0, h.2⟩

end OMA.S_oeis_a285848

theorem OMA.solution : OMA.R_oeis_a285848_R2.H1 := by
  intro a ha
  refine ⟨S_oeis_a285848.facts ha, ha.1.2.1, fun i m _ hm fresh => ?_,
    fun k n hk hkn ev hc => ?_⟩
  · have hid (x) : x ≤ a x := by
      have := ha.1.1 x
      rcases Nat.lt_or_ge 1 x with h | h
      · exact ((S_oeis_a285848.facts ha x (by omega)).2 h).le
      · omega
    -- each large output has its own noncoprime source in its backward orbit
    refine Finset.card_le_card_of_forall_subsingleton (fun j k => ∃ t, a^[t] k = j)
      (fun j hj => ?_) fun k _ j hj l hl => ?_
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      by_contra! fail
      have := S_oeis_a285848.splice ha (n := j) hj.1.1 (by omega)
        (fun x hx _ => fresh x hx (by omega)) (not_not.1 fun h => fail j ⟨hj.1, h⟩ 0 rfl)
        fun k p => by
          obtain ⟨⟨h1, h2⟩, -, t, e⟩ := p.ends
          exact not_not.1 fun h => fail k ⟨⟨h1, by omega⟩, h⟩ (t+1) e.symm
      omega
    · obtain ⟨hj, t, rfl⟩ := hj
      obtain ⟨hl, u, rfl⟩ := hl
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj hl
      have mk : Monotone fun s => a^[s] k := fun _ _ h =>
        Function.monotone_iterate_of_id_le hid h k
      rcases lt_trichotomy t u with h | rfl | h
      · have : a^[t+1] k ≤ a^[u] k := mk (Nat.succ_le_of_lt h)
        rw [Function.iterate_succ_apply'] at this; omega
      · rfl
      · have : a^[u+1] k ≤ a^[t] k := mk (Nat.succ_le_of_lt h)
        rw [Function.iterate_succ_apply'] at this; omega
  · have := (S_oeis_a285848.facts ha n (by omega)).2 (by omega)
    have := ha.1.2.1 k n hk (by omega)
    have := S_oeis_a285848.splice ha hk (by omega)
      (fun j hj _ e => by have := ha.1.2.1 j n hj (by omega) e; omega) hc fun j p => by
        obtain ⟨-, ⟨i, hi, -, e⟩, -⟩ := p.ends
        have := Nat.odd_iff.1 (S_oeis_a285848.facts ha i hi).1
        have := Nat.even_iff.1 ev
        omega
    omega
