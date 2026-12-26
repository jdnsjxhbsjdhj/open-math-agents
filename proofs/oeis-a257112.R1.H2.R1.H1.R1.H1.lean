import OMAReductions.R_oeis_a257112_R1_H2_R1_H1_R1

-- Credit: @longvvy

namespace OMA.R_oeis_a257112_R1_H2_R1_H1_R1.H1Proof
open OMA.S_oeis_a257112 OMA.R_oeis_a257112_R1

/-- Divide-and-conquer boolean check over `[lo, lo + len)` (depth `d`, supports `len ≤ 2^d`). -/
def allRange (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len == 0 then true else f lo
  | d + 1, lo, len =>
    if len == 0 then true
    else if len == 1 then f lo
    else
      let half := len / 2
      allRange f d lo half && allRange f d (lo + half) (len - half)

lemma allRange_sound {f : ℕ → Bool} {d lo len : ℕ}
    (hcap : len ≤ 2 ^ d) (h : allRange f d lo len = true) :
    ∀ x, lo ≤ x → x < lo + len → f x = true := by
  induction d generalizing lo len with
  | zero =>
    simp only [allRange] at h
    intro x h1 h2
    simp at hcap
    have hlen : len = 1 := by omega
    subst hlen
    simp at h
    have hx : x = lo := by omega
    subst hx; exact h
  | succ d ih =>
    simp only [allRange] at h
    split_ifs at h with h0 h1
    · intro x h1' h2'; simp at h0; omega
    · intro x h1' h2'; simp at h1; subst h1
      have hx : x = lo := by omega
      subst hx; exact h
    · simp only [Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hlen2 : 2 ≤ len := by simp at h0 h1; omega
      have hhalf_le : len / 2 ≤ 2 ^ d := by omega
      have hrem_le : len - len / 2 ≤ 2 ^ d := by omega
      intro x hx1 hx2
      by_cases hx : x < lo + len / 2
      · exact ih hhalf_le h.1 x hx1 hx
      · exact ih hrem_le h.2 x (by omega) (by omega)

/-- Balanced BST mapping value `v` to its zero-based index `j` in A257112. -/
inductive BTree where
  | leaf
  | node (val idx : ℕ) (left right : BTree)

def BTree.lookup : BTree → ℕ → Option ℕ
  | .leaf, _ => none
  | .node v j l r, m =>
    if m < v then l.lookup m
    else if v < m then r.lookup m
    else some j

def BTree.allValid (tabGet : ℕ → ℕ) : BTree → Bool
  | .leaf => true
  | .node v j l r =>
    decide (j < 296) && (tabGet j == v) && l.allValid tabGet && r.allValid tabGet

lemma BTree.lookup_spec {t : BTree} {tabGet : ℕ → ℕ} {m j : ℕ}
    (hv : t.allValid tabGet = true) (hl : t.lookup m = some j) :
    j < 296 ∧ tabGet j = m := by
  induction t with
  | leaf => simp [BTree.lookup] at hl
  | node v i l r ihl ihr =>
    simp only [BTree.allValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    simp only [BTree.lookup] at hl
    split_ifs at hl with h1 h2
    · exact ihl hv.1.2 hl
    · exact ihr hv.2 hl
    · simp only [Option.some.injEq] at hl
      subst hl
      have hvm : m = v := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
      exact ⟨hv.1.1.1, hv.1.1.2.trans hvm.symm⟩

def peel (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | fuel + 1 =>
    let g := Nat.gcd a b
    if g ≤ 1 then a else peel (a / g) b fuel

lemma peel_eq_one_dvd {a b fuel p : ℕ} (ha : 0 < a)
    (h : peel a b fuel = 1) (hp : p.Prime) (hpa : p ∣ a) : p ∣ b := by
  induction fuel generalizing a with
  | zero =>
    simp only [peel] at h; subst h
    exact absurd (Nat.le_of_dvd (by decide) hpa) (by have := hp.two_le; omega)
  | succ fuel ih =>
    simp only [peel] at h
    split_ifs at h with hg
    · subst h
      exact absurd (Nat.le_of_dvd (by decide) hpa) (by have := hp.two_le; omega)
    · have hg_dvd : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
      have ha_eq : (a / Nat.gcd a b) * Nat.gcd a b = a := Nat.div_mul_cancel hg_dvd
      have ha'_pos : 0 < a / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd ha hg_dvd) (by omega)
      rw [← ha_eq] at hpa
      rcases hp.dvd_mul.mp hpa with h1 | h2
      · exact ih ha'_pos h h1
      · exact h2.trans (Nat.gcd_dvd_right a b)

lemma peel_primeFactors_subset {a b fuel : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : peel a b fuel = 1) : a.primeFactors ⊆ b.primeFactors := by
  intro p hp
  exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,
     peel_eq_one_dvd ha h (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),
     hb.ne'⟩

def notSubsetB (a b : ℕ) : Bool :=
  let r := peel a b 16
  decide (1 < r) && (Nat.gcd r b == 1)

lemma peel_spec {a b fuel : ℕ} :
    ∃ k : ℕ, k ∣ a ∧ peel a b fuel = k ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∣ k ∨ p ∣ b) := by
  induction fuel generalizing a with
  | zero =>
    exact ⟨a, dvd_rfl, rfl, fun _ _ h => .inl h⟩
  | succ fuel ih =>
    simp only [peel]
    split_ifs with hg
    · exact ⟨a, dvd_rfl, rfl, fun _ _ h => .inl h⟩
    · obtain ⟨k, hkd, hkp, hprim⟩ := ih (a := a / Nat.gcd a b)
      have hg_dvd : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
      have ha_eq : (a / Nat.gcd a b) * Nat.gcd a b = a := Nat.div_mul_cancel hg_dvd
      refine ⟨k, hkd.trans ⟨Nat.gcd a b, ha_eq.symm⟩, hkp, fun p hp hpa => ?_⟩
      rw [← ha_eq] at hpa
      rcases hp.dvd_mul.mp hpa with h1 | h2
      · exact hprim p hp h1
      · exact .inr (h2.trans (Nat.gcd_dvd_right a b))

lemma notSubsetB_sound {a b : ℕ} (h : notSubsetB a b = true) :
    ¬ (a.primeFactors ⊆ b.primeFactors) := by
  simp only [notSubsetB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨k, hka, hkeq, _⟩ := peel_spec (a := a) (b := b) (fuel := 16)
  rw [hkeq] at h
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hpa : p ∣ a := hpk.trans hka
  have ha_ne : a ≠ 0 := by
    intro ha0; subst ha0
    have : peel 0 b 16 = 0 := by simp [peel]
    omega
  intro hsub
  have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors (hsub (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha_ne⟩))
  have hpg : p ∣ Nat.gcd k b := Nat.dvd_gcd hpk hpb
  rw [h.2] at hpg
  exact absurd (Nat.le_of_dvd (by decide) hpg) (by have := hp.two_le; omega)

def strictConnB (a b : ℕ) : Bool :=
  decide (1 < a) && decide (1 < b) && ((peel a b 16 == 1) || (peel b a 16 == 1))

lemma strictConnB_sound {a b : ℕ} (h : strictConnB a b = true) : StrictConn a b := by
  simp only [strictConnB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  rcases h.2 with h1 | h2
  · exact .inl (peel_primeFactors_subset (by omega) (by omega) h1)
  · exact .inr (peel_primeFactors_subset (by omega) (by omega) h2)

lemma not_strictConn_of_check {a b : ℕ}
    (h : (b == 1 || (notSubsetB a b && notSubsetB b a)) = true) : ¬ StrictConn a b := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with rfl | ⟨h1, h2⟩
  · rintro ⟨_, hb, _⟩; omega
  · rintro ⟨_, _, hsub | hsub⟩
    · exact notSubsetB_sound h1 hsub
    · exact notSubsetB_sound h2 hsub

/-- Fast prime checker for small primes `p ≤ 288`. -/
def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 => if n < d * d then true else (n % d != 0) && noDivFrom n (d + 1) fuel

lemma noDivFrom_sound {n d fuel : ℕ} (h : noDivFrom n d fuel = true)
    (hf : n < (d + fuel) * (d + fuel)) :
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero =>
    intro m hdm hmn
    simp at hf
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | succ fuel ih =>
    simp only [noDivFrom] at h
    split_ifs at h with hlt
    · intro m hdm hmn
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      intro m hdm hmn
      by_cases heq : m = d
      · subst heq; intro hd; exact h.1 (Nat.mod_eq_zero_of_dvd hd)
      · exact ih h.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf) m (by omega) hmn

def isPrimeSmall (n : ℕ) : Bool := decide (2 ≤ n) && noDivFrom n 2 15 && decide (n < 17 * 17)

lemma isPrimeSmall_sound {n : ℕ} (h : isPrimeSmall n = true) : n.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1.1, fun m hm2 hmlt hmn => ?_⟩
  have hnd := noDivFrom_sound h.1.2 h.2 m hm2
  by_cases hsq : m * m ≤ n
  · exact hnd hsq hmn
  · obtain ⟨q, hq⟩ := hmn
    have hq2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · simp at hq; omega
      · simp at hq; omega
      · omega
    have hqsq : q * q ≤ n := by nlinarith
    have hqn : q ∣ n := ⟨m, by rw [hq, mul_comm]⟩
    exact noDivFrom_sound h.1.2 h.2 q hq2 hqsq hqn

lemma prime_dvd_list_prod {p : ℕ} {r : List ℕ} (hp : p.Prime) (h : p ∣ r.prod) :
    ∃ q ∈ r, p ∣ q := by
  induction r with
  | nil =>
    simp at h
    exact absurd h hp.ne_one
  | cons q qs ih =>
    simp only [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨q, List.mem_cons_self, h1⟩
    · obtain ⟨q', hq', hpq'⟩ := ih h2
      exact ⟨q', List.mem_cons_of_mem _ hq', hpq'⟩

def allLcms : List (List ℕ) → List ℕ
  | [] => [1]
  | r :: rs => (allLcms rs).flatMap fun t => r.map fun q => Nat.lcm q t

lemma allLcms_spec {rems : List (List ℕ)} {m : ℕ}
    (h : ∀ r ∈ rems, ∃ q ∈ r, q ∣ m) :
    ∃ t ∈ allLcms rems, t ∣ m := by
  induction rems with
  | nil => exact ⟨1, by simp [allLcms], one_dvd m⟩
  | cons r rs ih =>
    obtain ⟨q, hq, hqm⟩ := h r List.mem_cons_self
    obtain ⟨t, ht, htm⟩ := ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    exact ⟨Nat.lcm q t, by simp [allLcms]; exact ⟨t, ht, q, hq, rfl⟩, Nat.lcm_dvd hqm htm⟩

lemma exists_prime_dvd_of_peel {m w u : ℕ} {r : List ℕ}
    (hw : 0 < w) (hcop : m.Coprime u) (hnc : ¬ m.Coprime w)
    (hpr : ∀ q ∈ r, q.Prime) (hpeel : peel w (u * r.prod) 16 = 1) :
    ∃ q ∈ r, q ∣ m := by
  obtain ⟨p, hp, hpm, hpw⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hpd := peel_eq_one_dvd hw hpeel hp hpw
  rcases hp.dvd_mul.mp hpd with hpu | hprod
  · have h1 : p ∣ Nat.gcd m u := Nat.dvd_gcd hpm hpu
    rw [hcop.gcd_eq_one] at h1
    exact absurd (Nat.le_of_dvd (by decide) h1) (by have := hp.two_le; omega)
  · obtain ⟨q, hq, hpq⟩ := prime_dvd_list_prod hp hprod
    have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp (hpr q hq)).mp hpq
    exact ⟨q, hq, hqp ▸ hpm⟩

lemma moves_append_of_le {R S : ℕ} (h : R ≤ S) : ∃ rest, moves S = moves R ++ rest := by
  refine ⟨(List.range' R (S - R)).flatMap fun r => List.replicate (r / 2 + 1) (dir r), ?_⟩
  unfold moves
  have hr : List.range S = List.range R ++ List.range' R (S - R) := by
    rw [List.range_eq_range', List.range_eq_range']
    have := List.range'_append (s := 0) (m := R) (n := S - R) (step := 1)
    simpa [show R + (S - R) = S by omega] using this.symm
  rw [hr, List.flatMap_append]

lemma moves_length_eq (R : ℕ) : (moves R).length = ((List.range R).map fun r => r / 2 + 1).sum := by
  unfold moves
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
      List.length_replicate, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih]

lemma moves_length_ge (R : ℕ) : R ≤ (moves R).length := by
  rw [moves_length_eq]
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    omega

lemma pos_eq_take_moves35 (k : ℕ) (hk : k < 296) : pos k = ((moves 35).take k).sum := by
  have hm35 : 296 ≤ (moves 35).length := by
    rw [moves_length_eq]; decide
  have htake : (moves (2 * k + 2)).take k = (moves 35).take k := by
    by_cases h : 2 * k + 2 ≤ 35
    · obtain ⟨rest, hrest⟩ := moves_append_of_le h
      rw [hrest, List.take_append_of_le_length (by have := moves_length_ge (2 * k + 2); omega)]
    · obtain ⟨rest, hrest⟩ := moves_append_of_le (show 35 ≤ 2 * k + 2 by omega)
      rw [hrest, List.take_append_of_le_length (by omega)]
  unfold pos; rw [htake]

lemma sum_replicate_pair (n : ℕ) (d : ℤ × ℤ) :
    (List.replicate n d).sum = ((n : ℤ) * d.1, (n : ℤ) * d.2) := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.sum_cons, ih, Nat.cast_succ]
    ext
    · change d.1 + (n : ℤ) * d.1 = ((n : ℤ) + 1) * d.1; ring
    · change d.2 + (n : ℤ) * d.2 = ((n : ℤ) + 1) * d.2; ring

lemma pos_in_run {r offset : ℕ} (hr : r < 35) (hoff : offset < r / 2 + 1) :
    ((moves 35).take ((moves r).length + offset)).sum =
      ((moves r).sum.1 + (offset : ℤ) * (dir r).1,
       (moves r).sum.2 + (offset : ℤ) * (dir r).2) := by
  obtain ⟨rest, hrest⟩ := moves_append_of_le (show r + 1 ≤ 35 by omega)
  have hsplit : moves (r + 1) = moves r ++ List.replicate (r / 2 + 1) (dir r) := by
    unfold moves
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  rw [hrest, hsplit]
  rw [List.take_append_of_le_length (by
    rw [List.length_append, List.length_replicate]; omega)]
  rw [List.take_append,
    List.take_of_length_le (by omega),
    show (moves r).length + offset - (moves r).length = offset by omega,
    List.take_replicate, Nat.min_eq_left (by omega),
    List.sum_append, sum_replicate_pair]
  rfl

def runStart (r : ℕ) : ℕ := ((List.range r).map fun i => i / 2 + 1).sum
def runSum (r : ℕ) : ℤ × ℤ :=
  ((List.range r).map fun i => (((i / 2 + 1 : ℕ) : ℤ) * (dir i).1, ((i / 2 + 1 : ℕ) : ℤ) * (dir i).2)).sum

lemma moves_sum_eq_runSum (r : ℕ) : (moves r).sum = runSum r := by
  unfold moves runSum
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.sum_append,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      sum_replicate_pair, ih]

def runStarts : List ℕ := (List.range 35).map runStart
def runSums : List (ℤ × ℤ) := (List.range 35).map runSum

def findRun (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    let s := runStarts.getD r 0
    if s ≤ k then r else findRun k r

def posFast (k : ℕ) : ℤ × ℤ :=
  let r := findRun k 35
  let s := runStarts.getD r 0
  let p := runSums.getD r (0, 0)
  let d := dir r
  let off : ℤ := (k - s : ℕ)
  (p.1 + off * d.1, p.2 + off * d.2)

lemma findRun_spec (k : ℕ) (hk : k < 296) :
    let r := findRun k 35
    r < 35 ∧ runStart r ≤ k ∧ k < runStart r + (r / 2 + 1) := by
  have hlen : ∀ r < 35, runStarts.getD r 0 = runStart r := by
    intro r hr; simp [runStarts, List.getD_eq_getElem?_getD, hr]
  have hmono : ∀ r < 34, runStart r + (r / 2 + 1) = runStart (r + 1) := by
    intro r _
    simp [runStart, List.range_succ, List.map_append, List.sum_append]
  have htop : runStart 34 + (34 / 2 + 1) = 324 := by decide
  have aux : ∀ n, n ≤ 35 → (n = 35 ∨ k < runStart n) →
      let r := findRun k n
      r < 35 ∧ runStart r ≤ k ∧ k < runStart r + (r / 2 + 1) := by
    intro n hn hbound
    induction n with
    | zero =>
      simp only [findRun]
      refine ⟨by decide, by simp [runStart], ?_⟩
      rcases hbound with h | h
      · omega
      · simp [runStart] at h
    | succ r ih =>
      simp only [findRun]
      rw [hlen r (by omega)]
      split_ifs with hle
      · refine ⟨by omega, hle, ?_⟩
        by_cases hr34 : r = 34
        · subst hr34; omega
        · rcases hbound with h | h
          · omega
          · rw [hmono r (by omega)]; exact h
      · exact ih (by omega) (.inr (by omega))
  exact aux 35 le_rfl (.inl rfl)

lemma pos_eq_posFast (k : ℕ) (hk : k < 296) : pos k = posFast k := by
  have hlen_s : ∀ r < 35, runStarts.getD r 0 = runStart r := by
    intro r hr; simp [runStarts, List.getD_eq_getElem?_getD, hr]
  have hlen_p : ∀ r < 35, runSums.getD r (0, 0) = runSum r := by
    intro r hr; simp [runSums, List.getD_eq_getElem?_getD, hr]
  obtain ⟨hr, hle, hlt⟩ := findRun_spec k hk
  set r := findRun k 35
  rw [pos_eq_take_moves35 k hk]
  have hkeq : k = (moves r).length + (k - runStart r) := by
    rw [moves_length_eq]; change k = runStart r + (k - runStart r); omega
  conv_lhs => rw [hkeq]
  rw [pos_in_run hr (by omega), moves_sum_eq_runSum]
  unfold posFast
  show ((runSum r).1 + ((k - runStart r : ℕ) : ℤ) * (dir r).1,
        (runSum r).2 + ((k - runStart r : ℕ) : ℤ) * (dir r).2) =
       ((runSums.getD r (0, 0)).1 + ((k - runStarts.getD r 0 : ℕ) : ℤ) * (dir r).1,
        (runSums.getD r (0, 0)).2 + ((k - runStarts.getD r 0 : ℕ) : ℤ) * (dir r).2)
  rw [hlen_s r hr, hlen_p r hr]

-- Actually we only apply pos_in_run when r < 35; add (hr : r < 35) directly below!

def tabRows : List (List ℕ) := [
  [1, 2, 11, 4, 55, 6, 25, 8, 165, 14, 3, 16, 15, 26, 5, 12],
  [35, 18, 7, 22, 21, 32, 9, 28, 27, 10, 33, 20, 77, 34, 49, 38],
  [231, 46, 121, 24, 143, 36, 65, 44, 45, 52, 51, 58, 75, 56, 39, 40],
  [57, 50, 63, 62, 69, 64, 81, 68, 87, 17, 93, 136, 105, 74, 85, 42],
  [95, 48, 115, 54, 161, 76, 119, 80, 91, 82, 117, 86, 99, 70, 111, 88],
  [123, 92, 19, 94, 171, 98, 209, 100, 133, 170, 147, 104, 175, 106, 135, 116],
  [275, 72, 187, 78, 253, 84, 299, 66, 13, 96, 325, 108, 221, 30, 169, 60],
  [1547, 110, 153, 112, 129, 118, 141, 122, 285, 61, 41, 244, 287, 124, 369, 128],
  [159, 130, 177, 134, 59, 142, 531, 272, 183, 146, 189, 148, 245, 114, 125, 102],
  [145, 126, 155, 132, 185, 138, 259, 144, 203, 90, 217, 120, 31, 140, 403, 150],
  [247, 154, 195, 152, 201, 158, 207, 166, 615, 83, 156, 1909, 399, 184, 213, 160],
  [297, 164, 357, 172, 219, 176, 73, 67, 511, 268, 273, 178, 225, 188, 205, 162],
  [385, 174, 341, 168, 319, 182, 407, 192, 481, 186, 377, 180, 533, 190, 559, 194],
  [611, 196, 47, 198, 7943, 200, 329, 202, 423, 206, 237, 208, 243, 212, 255, 488],
  [261, 214, 215, 6527, 410, 671, 315, 242, 249, 218, 267, 220, 279, 224, 885, 469],
  [204, 451, 236, 781, 295, 284, 305, 226, 345, 232, 235, 216, 265, 222, 335, 228],
  [355, 234, 365, 238, 395, 246, 415, 248, 581, 230, 301, 240, 371, 250, 1643, 210],
  [53, 252, 8215, 254, 527, 256, 323, 260, 459, 262, 291, 266, 303, 274, 309, 332],
  [375, 278, 29, 498, 1885, 483, 380, 23, 0, 0, 0, 0, 0, 0, 0, 0]
]
def tabGet (k : ℕ) : ℕ := (tabRows.getD (k / 16) []).getD (k % 16) 0

def posRows : List (List (ℤ × ℤ)) := [
  [(0, 0), (1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0), (-1, 1), (0, 1), (1, 1), (2, 1), (2, 0), (2, -1), (2, -2), (1, -2), (0, -2), (-1, -2)],
  [(-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (3, 1), (3, 0), (3, -1), (3, -2), (3, -3), (2, -3)],
  [(1, -3), (0, -3), (-1, -3), (-2, -3), (-3, -3), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-3, 2), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3)],
  [(3, 3), (4, 3), (4, 2), (4, 1), (4, 0), (4, -1), (4, -2), (4, -3), (4, -4), (3, -4), (2, -4), (1, -4), (0, -4), (-1, -4), (-2, -4), (-3, -4)],
  [(-4, -4), (-4, -3), (-4, -2), (-4, -1), (-4, 0), (-4, 1), (-4, 2), (-4, 3), (-4, 4), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4)],
  [(4, 4), (5, 4), (5, 3), (5, 2), (5, 1), (5, 0), (5, -1), (5, -2), (5, -3), (5, -4), (5, -5), (4, -5), (3, -5), (2, -5), (1, -5), (0, -5)],
  [(-1, -5), (-2, -5), (-3, -5), (-4, -5), (-5, -5), (-5, -4), (-5, -3), (-5, -2), (-5, -1), (-5, 0), (-5, 1), (-5, 2), (-5, 3), (-5, 4), (-5, 5), (-4, 5)],
  [(-3, 5), (-2, 5), (-1, 5), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (5, 5), (6, 5), (6, 4), (6, 3), (6, 2), (6, 1), (6, 0), (6, -1)],
  [(6, -2), (6, -3), (6, -4), (6, -5), (6, -6), (5, -6), (4, -6), (3, -6), (2, -6), (1, -6), (0, -6), (-1, -6), (-2, -6), (-3, -6), (-4, -6), (-5, -6)],
  [(-6, -6), (-6, -5), (-6, -4), (-6, -3), (-6, -2), (-6, -1), (-6, 0), (-6, 1), (-6, 2), (-6, 3), (-6, 4), (-6, 5), (-6, 6), (-5, 6), (-4, 6), (-3, 6)],
  [(-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (6, 6), (7, 6), (7, 5), (7, 4), (7, 3), (7, 2), (7, 1), (7, 0)],
  [(7, -1), (7, -2), (7, -3), (7, -4), (7, -5), (7, -6), (7, -7), (6, -7), (5, -7), (4, -7), (3, -7), (2, -7), (1, -7), (0, -7), (-1, -7), (-2, -7)],
  [(-3, -7), (-4, -7), (-5, -7), (-6, -7), (-7, -7), (-7, -6), (-7, -5), (-7, -4), (-7, -3), (-7, -2), (-7, -1), (-7, 0), (-7, 1), (-7, 2), (-7, 3), (-7, 4)],
  [(-7, 5), (-7, 6), (-7, 7), (-6, 7), (-5, 7), (-4, 7), (-3, 7), (-2, 7), (-1, 7), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)],
  [(7, 7), (8, 7), (8, 6), (8, 5), (8, 4), (8, 3), (8, 2), (8, 1), (8, 0), (8, -1), (8, -2), (8, -3), (8, -4), (8, -5), (8, -6), (8, -7)],
  [(8, -8), (7, -8), (6, -8), (5, -8), (4, -8), (3, -8), (2, -8), (1, -8), (0, -8), (-1, -8), (-2, -8), (-3, -8), (-4, -8), (-5, -8), (-6, -8), (-7, -8)],
  [(-8, -8), (-8, -7), (-8, -6), (-8, -5), (-8, -4), (-8, -3), (-8, -2), (-8, -1), (-8, 0), (-8, 1), (-8, 2), (-8, 3), (-8, 4), (-8, 5), (-8, 6), (-8, 7)],
  [(-8, 8), (-7, 8), (-6, 8), (-5, 8), (-4, 8), (-3, 8), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)],
  [(8, 8), (9, 8), (9, 7), (9, 6), (9, 5), (9, 4), (9, 3), (9, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
]
def posGet (k : ℕ) : ℤ × ℤ := (posRows.getD (k / 16) []).getD (k % 16) (0, 0)

def grid : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 0],
  [0, 256, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 274, 0],
  [0, 255, 196, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 212, 275, 0],
  [0, 254, 195, 144, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 158, 213, 276, 0],
  [0, 253, 194, 143, 100, 65, 66, 67, 68, 69, 70, 71, 72, 73, 112, 159, 214, 277, 0],
  [0, 252, 193, 142, 99, 64, 37, 38, 39, 40, 41, 42, 43, 74, 113, 160, 215, 278, 0],
  [0, 251, 192, 141, 98, 63, 36, 17, 18, 19, 20, 21, 44, 75, 114, 161, 216, 279, 0],
  [0, 250, 191, 140, 97, 62, 35, 16, 5, 6, 7, 22, 45, 76, 115, 162, 217, 280, 0],
  [0, 249, 190, 139, 96, 61, 34, 15, 4, 1, 8, 23, 46, 77, 116, 163, 218, 281, 0],
  [0, 248, 189, 138, 95, 60, 33, 14, 3, 2, 9, 24, 47, 78, 117, 164, 219, 282, 0],
  [0, 247, 188, 137, 94, 59, 32, 13, 12, 11, 10, 25, 48, 79, 118, 165, 220, 283, 0],
  [0, 246, 187, 136, 93, 58, 31, 30, 29, 28, 27, 26, 49, 80, 119, 166, 221, 284, 0],
  [0, 245, 186, 135, 92, 57, 56, 55, 54, 53, 52, 51, 50, 81, 120, 167, 222, 285, 0],
  [0, 244, 185, 134, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 121, 168, 223, 286, 0],
  [0, 243, 184, 133, 132, 131, 130, 129, 128, 127, 126, 125, 124, 123, 122, 169, 224, 287, 0],
  [0, 242, 183, 182, 181, 180, 179, 178, 177, 176, 175, 174, 173, 172, 171, 170, 225, 288, 0],
  [0, 241, 240, 239, 238, 237, 236, 235, 234, 233, 232, 231, 230, 229, 228, 227, 226, 289, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 296, 295, 294, 293, 292, 291, 290, 0]
]

def gridGet (p : ℤ × ℤ) : ℕ :=
  if p.1 < -9 ∨ 9 < p.1 ∨ p.2 < -9 ∨ 9 < p.2 then 0
  else (grid.getD (p.1 + 9).toNat []).getD (p.2 + 9).toNat 0

def invTree : BTree := (BTree.node 169 110 (BTree.node 78 99 (BTree.node 39 46 (BTree.node 19 82 (BTree.node 10 25 (BTree.node 5 14 (BTree.node 3 10 (BTree.node 2 1 (BTree.node 1 0 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 4 3 BTree.leaf BTree.leaf)) (BTree.node 8 7 (BTree.node 7 18 (BTree.node 6 5 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 9 22 BTree.leaf BTree.leaf))) (BTree.node 15 12 (BTree.node 13 104 (BTree.node 12 15 (BTree.node 11 2 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 14 9 BTree.leaf BTree.leaf)) (BTree.node 17 57 (BTree.node 16 11 BTree.leaf BTree.leaf) (BTree.node 18 17 BTree.leaf BTree.leaf)))) (BTree.node 29 290 (BTree.node 24 35 (BTree.node 22 19 (BTree.node 21 20 (BTree.node 20 27 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 23 295 BTree.leaf BTree.leaf)) (BTree.node 27 24 (BTree.node 26 13 (BTree.node 25 6 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 28 23 BTree.leaf BTree.leaf))) (BTree.node 34 29 (BTree.node 32 21 (BTree.node 31 156 (BTree.node 30 109 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 33 26 BTree.leaf BTree.leaf)) (BTree.node 36 37 (BTree.node 35 16 BTree.leaf BTree.leaf) (BTree.node 38 31 BTree.leaf BTree.leaf))))) (BTree.node 59 132 (BTree.node 50 49 (BTree.node 45 40 (BTree.node 42 63 (BTree.node 41 122 (BTree.node 40 47 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 44 39 BTree.leaf BTree.leaf)) (BTree.node 48 65 (BTree.node 47 210 (BTree.node 46 33 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 49 30 BTree.leaf BTree.leaf))) (BTree.node 55 4 (BTree.node 53 272 (BTree.node 52 41 (BTree.node 51 42 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 54 67 BTree.leaf BTree.leaf)) (BTree.node 57 48 (BTree.node 56 45 BTree.leaf BTree.leaf) (BTree.node 58 43 BTree.leaf BTree.leaf)))) (BTree.node 68 55 (BTree.node 64 53 (BTree.node 62 51 (BTree.node 61 121 (BTree.node 60 111 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 63 50 BTree.leaf BTree.leaf)) (BTree.node 66 103 (BTree.node 65 38 BTree.leaf BTree.leaf) (BTree.node 67 183 BTree.leaf BTree.leaf))) (BTree.node 74 61 (BTree.node 72 97 (BTree.node 70 77 (BTree.node 69 52 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 73 182 BTree.leaf BTree.leaf)) (BTree.node 76 69 (BTree.node 75 44 BTree.leaf BTree.leaf) (BTree.node 77 28 BTree.leaf BTree.leaf)))))) (BTree.node 123 80 (BTree.node 100 87 (BTree.node 90 153 (BTree.node 84 101 (BTree.node 82 73 (BTree.node 81 54 (BTree.node 80 71 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 83 169 BTree.leaf BTree.leaf)) (BTree.node 87 56 (BTree.node 86 75 (BTree.node 85 62 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 88 79 BTree.leaf BTree.leaf))) (BTree.node 95 64 (BTree.node 93 58 (BTree.node 92 81 (BTree.node 91 72 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 94 83 BTree.leaf BTree.leaf)) (BTree.node 98 85 (BTree.node 96 105 BTree.leaf BTree.leaf) (BTree.node 99 76 BTree.leaf BTree.leaf)))) (BTree.node 114 141 (BTree.node 108 107 (BTree.node 105 60 (BTree.node 104 91 (BTree.node 102 143 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 106 93 BTree.leaf BTree.leaf)) (BTree.node 111 78 (BTree.node 110 113 BTree.leaf BTree.leaf) (BTree.node 112 115 BTree.leaf BTree.leaf))) (BTree.node 119 70 (BTree.node 117 74 (BTree.node 116 95 (BTree.node 115 66 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 118 117 BTree.leaf BTree.leaf)) (BTree.node 121 34 (BTree.node 120 155 BTree.leaf BTree.leaf) (BTree.node 122 119 BTree.leaf BTree.leaf))))) (BTree.node 146 137 (BTree.node 135 94 (BTree.node 129 116 (BTree.node 126 145 (BTree.node 125 142 (BTree.node 124 125 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 128 127 BTree.leaf BTree.leaf)) (BTree.node 133 88 (BTree.node 132 147 (BTree.node 130 129 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 134 131 BTree.leaf BTree.leaf))) (BTree.node 142 133 (BTree.node 140 157 (BTree.node 138 149 (BTree.node 136 59 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 141 118 BTree.leaf BTree.leaf)) (BTree.node 144 151 (BTree.node 143 36 BTree.leaf BTree.leaf) (BTree.node 145 144 BTree.leaf BTree.leaf)))) (BTree.node 158 165 (BTree.node 153 114 (BTree.node 150 159 (BTree.node 148 139 (BTree.node 147 90 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 152 163 BTree.leaf BTree.leaf)) (BTree.node 155 146 (BTree.node 154 161 BTree.leaf BTree.leaf) (BTree.node 156 170 BTree.leaf BTree.leaf))) (BTree.node 164 177 (BTree.node 161 68 (BTree.node 160 175 (BTree.node 159 128 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 162 191 BTree.leaf BTree.leaf)) (BTree.node 166 167 (BTree.node 165 8 BTree.leaf BTree.leaf) (BTree.node 168 195 BTree.leaf BTree.leaf))))))) (BTree.node 260 279 (BTree.node 214 225 (BTree.node 192 199 (BTree.node 182 197 (BTree.node 175 92 (BTree.node 172 179 (BTree.node 171 84 (BTree.node 170 89 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 174 193 BTree.leaf BTree.leaf)) (BTree.node 178 187 (BTree.node 177 130 (BTree.node 176 181 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 180 203 BTree.leaf BTree.leaf))) (BTree.node 187 98 (BTree.node 185 148 (BTree.node 184 173 (BTree.node 183 136 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 186 201 BTree.leaf BTree.leaf)) (BTree.node 189 138 (BTree.node 188 189 BTree.leaf BTree.leaf) (BTree.node 190 205 BTree.leaf BTree.leaf)))) (BTree.node 204 240 (BTree.node 200 213 (BTree.node 196 209 (BTree.node 195 162 (BTree.node 194 207 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 198 211 BTree.leaf BTree.leaf)) (BTree.node 202 215 (BTree.node 201 164 BTree.leaf BTree.leaf) (BTree.node 203 152 BTree.leaf BTree.leaf))) (BTree.node 209 86 (BTree.node 207 166 (BTree.node 206 217 (BTree.node 205 190 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 208 219 BTree.leaf BTree.leaf)) (BTree.node 212 221 (BTree.node 210 271 BTree.leaf BTree.leaf) (BTree.node 213 174 BTree.leaf BTree.leaf))))) (BTree.node 237 218 (BTree.node 225 188 (BTree.node 219 180 (BTree.node 217 154 (BTree.node 216 251 (BTree.node 215 226 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 218 233 BTree.leaf BTree.leaf)) (BTree.node 222 253 (BTree.node 221 108 (BTree.node 220 235 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 224 237 BTree.leaf BTree.leaf))) (BTree.node 232 249 (BTree.node 230 265 (BTree.node 228 255 (BTree.node 226 247 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 231 32 BTree.leaf BTree.leaf)) (BTree.node 235 250 (BTree.node 234 257 BTree.leaf BTree.leaf) (BTree.node 236 242 BTree.leaf BTree.leaf)))) (BTree.node 248 263 (BTree.node 244 123 (BTree.node 242 231 (BTree.node 240 267 (BTree.node 238 259 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 243 220 BTree.leaf BTree.leaf)) (BTree.node 246 261 (BTree.node 245 140 BTree.leaf BTree.leaf) (BTree.node 247 160 BTree.leaf BTree.leaf))) (BTree.node 254 275 (BTree.node 252 273 (BTree.node 250 269 (BTree.node 249 232 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 253 100 BTree.leaf BTree.leaf)) (BTree.node 256 277 (BTree.node 255 222 BTree.leaf BTree.leaf) (BTree.node 259 150 BTree.leaf BTree.leaf)))))) (BTree.node 371 268 (BTree.node 299 102 (BTree.node 275 96 (BTree.node 267 234 (BTree.node 265 252 (BTree.node 262 281 (BTree.node 261 224 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 266 283 BTree.leaf BTree.leaf)) (BTree.node 273 186 (BTree.node 272 135 (BTree.node 268 185 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 274 285 BTree.leaf BTree.leaf))) (BTree.node 287 124 (BTree.node 284 245 (BTree.node 279 236 (BTree.node 278 289 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 285 120 BTree.leaf BTree.leaf)) (BTree.node 295 244 (BTree.node 291 282 BTree.leaf BTree.leaf) (BTree.node 297 176 BTree.leaf BTree.leaf)))) (BTree.node 329 214 (BTree.node 315 230 (BTree.node 305 246 (BTree.node 303 284 (BTree.node 301 266 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 309 286 BTree.leaf BTree.leaf)) (BTree.node 323 278 (BTree.node 319 196 BTree.leaf BTree.leaf) (BTree.node 325 106 BTree.leaf BTree.leaf))) (BTree.node 355 256 (BTree.node 341 194 (BTree.node 335 254 (BTree.node 332 287 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 345 248 BTree.leaf BTree.leaf)) (BTree.node 365 258 (BTree.node 357 178 BTree.leaf BTree.leaf) (BTree.node 369 126 BTree.leaf BTree.leaf))))) (BTree.node 511 184 (BTree.node 415 262 (BTree.node 395 260 (BTree.node 380 294 (BTree.node 377 202 (BTree.node 375 288 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 385 192 BTree.leaf BTree.leaf)) (BTree.node 407 198 (BTree.node 403 158 (BTree.node 399 172 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 410 228 BTree.leaf BTree.leaf))) (BTree.node 481 200 (BTree.node 459 280 (BTree.node 451 241 (BTree.node 423 216 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 469 239 BTree.leaf BTree.leaf)) (BTree.node 488 223 (BTree.node 483 293 BTree.leaf BTree.leaf) (BTree.node 498 291 BTree.leaf BTree.leaf)))) (BTree.node 781 243 (BTree.node 581 264 (BTree.node 533 204 (BTree.node 531 134 (BTree.node 527 276 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 559 206 BTree.leaf BTree.leaf)) (BTree.node 615 168 (BTree.node 611 208 BTree.leaf BTree.leaf) (BTree.node 671 229 BTree.leaf BTree.leaf))) (BTree.node 1909 171 (BTree.node 1643 270 (BTree.node 1547 112 (BTree.node 885 238 BTree.leaf BTree.leaf) BTree.leaf) (BTree.node 1885 292 BTree.leaf BTree.leaf)) (BTree.node 7943 212 (BTree.node 6527 227 BTree.leaf BTree.leaf) (BTree.node 8215 274 BTree.leaf BTree.leaf))))))))

def certRows : List (List (List (List ℕ) × List ℕ)) := [
  [([], []), ([], []), ([], [1]), ([], []), ([[11]], [11]), ([], []), ([[5, 11]], [5, 11]), ([], []), ([[5], [11]], [55]), ([[2]], [2]), ([], []), ([[2], [2, 7]], [2]), ([[5], [3]], [15]), ([[2]], [2]), ([], []), ([[2, 13], [2, 3]], [2, 39])],
  [([[5], [7]], [35]), ([[2]], [2]), ([], []), ([[2], [2, 3]], [2]), ([[3], [7]], [21]), ([[2]], [2]), ([], []), ([[2], [2]], [2]), ([[3], [3]], [3]), ([[2, 7]], [2, 7]), ([[3, 11]], [3, 11]), ([[2], [2, 5]], [2]), ([[11], [3, 11]], [11]), ([[2, 13], [2]], [2]), ([[7, 11]], [7, 11]), ([[2]], [2])],
  [([[7], [11]], [77]), ([[2, 19], [2]], [2]), ([[7, 11], [5, 11]], [11, 35]), ([[2, 23], [2, 3]], [2, 69]), ([[11]], [11]), ([[2, 3]], [2, 3]), ([[5, 11], [11, 13]], [11, 65]), ([[2, 3], [2, 3]], [2, 3]), ([[5], [5, 13]], [5]), ([[2], [2, 11]], [2]), ([[3, 5]], [3, 5]), ([[2, 11]], [2, 11]), ([[3, 17], [5]], [15, 85]), ([[2, 29], [2]], [2]), ([[3, 5], [3, 5, 11]], [3, 5]), ([[2, 7], [2, 7]], [2, 7])],
  [([[3, 13], [3, 11]], [3, 143]), ([[2, 5]], [2, 5]), ([[3]], [3]), ([[2], [2, 5]], [2]), ([[3], [3, 7]], [3]), ([[2], [2, 31]], [2]), ([[3, 5], [3, 23]], [3, 115]), ([[2, 19], [2]], [2]), ([[3]], [3]), ([[2, 17]], [2, 17]), ([[3, 29], [3, 5]], [3, 145]), ([[17], [2, 13]], [34, 221]), ([[3, 31], [5]], [15, 155]), ([[2, 17], [2]], [2]), ([[5, 7], [5, 7]], [5, 7]), ([[2, 37], [2, 3]], [2, 111])],
  [([[5, 17]], [5, 17]), ([[2, 3]], [2, 3]), ([[5, 7], [5, 19]], [5, 133]), ([[2, 3], [2, 3]], [2, 3]), ([[7], [5, 23]], [35, 161]), ([[2, 11], [2]], [2]), ([[3, 7], [7, 23]], [7, 69]), ([[2, 29], [2, 19]], [2, 551]), ([[7, 17]], [7, 17]), ([[2]], [2]), ([[7, 13], [3, 7]], [7, 39]), ([[2, 41], [2]], [2]), ([[3, 13], [3]], [3]), ([[2, 43], [2, 7]], [2, 301]), ([[3, 11], [3]], [3]), ([[2, 5, 7], [2, 5]], [2, 5])],
  [([[3, 37], [3, 7]], [3, 259]), ([[2, 11]], [2, 11]), ([[3, 19]], [3, 19]), ([[2, 5], [2, 23]], [2, 115]), ([[3, 11], [19]], [57, 209]), ([[2, 5], [2, 47]], [2, 235]), ([[11], [3, 19]], [33, 209]), ([[2, 17], [2, 7]], [2, 119]), ([[7], [11, 19]], [77, 133]), ([[17], [2, 5]], [34, 85]), ([[7, 19]], [7, 19]), ([[2, 17]], [2, 17]), ([[3, 7], [7]], [7]), ([[2, 13], [2, 19]], [2, 247]), ([[5, 7], [3, 7, 11]], [7, 15, 55]), ([[2, 53], [2, 23]], [2, 1219])],
  [([[3, 5], [11]], [33, 55]), ([[2, 29], [2, 3]], [2, 87]), ([[5, 11], [11, 13]], [11, 65]), ([[2, 3], [2, 3]], [2, 3]), ([[11, 17]], [11, 17]), ([[2, 3, 7]], [2, 3, 7]), ([[11, 13], [11, 23]], [11, 299]), ([[2, 3], [2, 3, 7]], [2, 3]), ([[5, 13], [13, 23]], [13, 115]), ([[2, 11], [2, 3, 11]], [2, 11]), ([[5], [13]], [65]), ([[2], [2, 3]], [2]), ([[17], [13]], [221]), ([[2, 41], [2, 3]], [2, 123]), ([[13, 17]], [13, 17]), ([[2, 5]], [2, 5])],
  [([[13], [17]], [221]), ([[2, 5], [2, 29]], [2, 145]), ([[7, 13, 17], [3]], [21, 39, 51]), ([[2, 5], [2, 7]], [2, 35]), ([[3, 17], [3, 13]], [3, 221]), ([[2, 7], [2, 5]], [2, 35]), ([[3, 43], [3, 19]], [3, 817]), ([[2, 59], [2, 5]], [2, 295]), ([[3, 47], [19]], [57, 893]), ([[2, 61]], [2, 61]), ([[3, 41]], [3, 41]), ([[2, 5], [61]], [122, 305]), ([[3, 7], [41]], [123, 287]), ([[2, 31], [2, 61]], [2, 1891]), ([[3, 23], [41]], [123, 943]), ([[2], [2, 31]], [2])],
  [([[3], [3, 41]], [3]), ([[2, 17], [2]], [2]), ([[3, 29], [3, 53]], [3, 1537]), ([[2, 13], [2, 5, 13]], [2, 13]), ([[3, 59]], [3, 59]), ([[2, 5, 17]], [2, 5, 17]), ([[59], [3, 29]], [177, 1711]), ([[2, 71], [17]], [34, 1207]), ([[3, 59], [3, 31]], [3, 1829]), ([[2, 17], [2, 17]], [2, 17]), ([[3, 61], [3, 5, 7]], [3, 305, 427]), ([[2, 73], [2, 37]], [2, 2701]), ([[7], [5, 17]], [35, 119]), ([[2, 37], [2, 3]], [2, 111]), ([[5, 7], [5]], [5]), ([[2, 3, 19], [2, 3, 7]], [2, 3, 133])],
  [([[5]], [5]), ([[2, 3, 13]], [2, 3, 13]), ([[5, 19], [5, 29]], [5, 551]), ([[2, 3], [2, 3, 7]], [2, 3]), ([[5, 23], [5, 31]], [5, 713]), ([[2, 3], [2, 3, 11]], [2, 3]), ([[7], [5, 37]], [35, 259]), ([[2, 19], [2, 3, 23]], [2, 57, 437]), ([[7, 17], [7, 37]], [7, 629]), ([[2, 5], [2, 3]], [2, 15]), ([[7, 13], [7, 29]], [7, 377]), ([[2, 3, 5], [2, 3, 5]], [2, 3, 5]), ([[7, 31]], [7, 31]), ([[2, 3, 5]], [2, 3, 5]), ([[31], [13]], [403]), ([[2, 5], [2, 41]], [2, 205])],
  [([[13, 31], [13]], [13]), ([[2, 5], [2, 43]], [2, 215]), ([[13, 19], [3]], [39, 57]), ([[2, 7, 11], [2, 7]], [2, 7]), ([[3, 5, 13], [3, 37]], [3, 185, 481]), ([[2, 19], [2, 11]], [2, 209]), ([[3, 67], [3, 41]], [3, 2747]), ([[2, 79], [2]], [2]), ([[3, 23], [41]], [123, 943]), ([[2, 83]], [2, 83]), ([[3, 5, 19]], [3, 5, 19]), ([[23], [83]], [1909]), ([[19], [3, 13]], [57, 247]), ([[2, 47], [23, 83]], [46, 166, 1081, 3901]), ([[3, 19], [3, 7, 19]], [3, 19]), ([[2, 7], [2, 23]], [2, 161])],
  [([[11, 19], [3, 71]], [33, 57, 781, 1349]), ([[2, 5], [2, 5]], [2, 5]), ([[7, 19], [3, 11]], [21, 57, 77, 209]), ([[2, 5], [2, 41]], [2, 205]), ([[3, 7], [3, 7, 17]], [3, 7]), ([[2, 71], [2, 43]], [2, 3053]), ([[3, 73]], [3, 73]), ([[2, 67]], [2, 67]), ([[73], [3, 7]], [219, 511]), ([[67], [2, 13]], [134, 871]), ([[7, 73], [5, 7]], [7, 365]), ([[2, 67], [2, 53]], [2, 3551]), ([[3, 7, 13], [3, 5]], [3, 35, 65]), ([[2, 89], [2, 29]], [2, 2581]), ([[3, 5], [5, 11]], [5, 33]), ([[2, 47], [2, 3]], [2, 141])],
  [([[5, 41], [11, 17]], [55, 85, 451, 697]), ([[2, 3], [2, 3, 13]], [2, 3]), ([[5, 7, 11], [11, 23]], [11, 115, 161]), ([[2, 3], [2, 3, 7]], [2, 3]), ([[11, 31]], [11, 31]), ([[2, 3, 17]], [2, 3, 17]), ([[11, 23], [11, 29]], [11, 667]), ([[2, 3, 7], [2, 7, 13]], [2, 7, 39]), ([[13, 23], [37]], [481, 851]), ([[2, 3, 11], [2, 3]], [2, 3]), ([[13], [13, 37]], [13]), ([[2, 3], [2, 3, 31]], [2, 3]), ([[13], [13, 29]], [13]), ([[2, 3], [2, 3, 5]], [2, 3]), ([[13, 17], [13, 41]], [13, 697]), ([[2, 3, 5], [2, 5, 19]], [2, 5, 57])],
  [([[13], [13, 43]], [13]), ([[2, 5, 7], [2, 97]], [2, 485, 679]), ([[13, 47]], [13, 47]), ([[2, 3, 5]], [2, 3, 5]), ([[47], [13]], [611]), ([[2, 3, 11], [2, 3, 5]], [2, 3, 55]), ([[13, 47], [7, 13, 17]], [13, 329, 799]), ([[2, 5], [2, 5, 11]], [2, 5]), ([[47], [3, 17]], [141, 799]), ([[2, 101], [2, 7]], [2, 707]), ([[3, 47], [3, 43]], [3, 2021]), ([[2, 103], [2, 59]], [2, 6077]), ([[3], [3, 47]], [3]), ([[2, 13], [2, 61]], [2, 793]), ([[3], [3, 5, 19]], [3]), ([[2, 53], [61]], [122, 3233])],
  [([[3, 5, 17], [3, 13]], [3, 65, 221]), ([[2, 61]], [2, 61]), ([[3, 5, 41]], [3, 5, 41]), ([[61], [107]], [6527]), ([[41], [5, 43]], [205, 1763]), ([[61], [61, 107]], [61]), ([[7, 41], [5, 41]], [35, 41]), ([[2, 31], [11, 61]], [22, 122, 341, 1891]), ([[3, 41], [3, 7]], [3, 287]), ([[2], [2]], [2]), ([[3, 53], [3, 83]], [3, 4399]), ([[2, 5, 13], [2, 109]], [2, 545, 1417]), ([[3, 59], [3, 89]], [3, 5251]), ([[2, 67], [2, 5, 11]], [2, 335, 737]), ([[59], [3, 31]], [177, 1829]), ([[67], [2, 7]], [134, 469])],
  [([[3, 5, 59]], [3, 5, 59]), ([[11]], [11]), ([[2, 3, 17], [59]], [118, 177, 1003]), ([[11, 41], [71]], [781, 2911]), ([[59], [3, 59]], [59]), ([[11, 71], [2, 17]], [22, 142, 187, 1207]), ([[5, 59], [3, 61]], [15, 177, 305, 3599]), ([[2, 71], [2, 73]], [2, 5183]), ([[5, 61], [3, 7]], [15, 35, 183, 427]), ([[2, 113], [2, 37]], [2, 4181]), ([[5, 23], [5, 7]], [5, 161]), ([[2, 29], [2, 3, 19]], [2, 87, 551]), ([[5, 47], [5]], [5]), ([[2, 3], [2, 3, 17]], [2, 3]), ([[5, 53], [5, 29]], [5, 1537]), ([[2, 3, 37], [2, 7, 13]], [2, 21, 39, 259, 481])],
  [([[5, 67]], [5, 67]), ([[2, 3, 7]], [2, 3, 7]), ([[5, 29], [5, 71]], [5, 2059]), ([[2, 3, 7], [2, 3, 13]], [2, 3, 91]), ([[5, 31], [5, 73]], [5, 2263]), ([[2, 3, 11], [2, 7, 17]], [2, 21, 51, 77, 187]), ([[5, 37], [5, 79]], [5, 2923]), ([[2, 3, 23], [2, 3, 41]], [2, 3, 943]), ([[7, 37], [83]], [581, 3071]), ([[2, 3], [2, 31]], [2, 93]), ([[7, 29], [7, 83]], [7, 2407]), ([[2, 3, 5], [2, 5, 23]], [2, 5, 69]), ([[7, 31], [7, 43]], [7, 1333]), ([[2, 3, 5], [2, 3, 5]], [2, 3, 5]), ([[31], [53]], [1643]), ([[2, 3, 11], [2, 5]], [2, 15, 55])],
  [([[31, 53]], [31, 53]), ([[2, 7]], [2, 7]), ([[53], [31]], [1643]), ([[2, 3, 7], [2, 7]], [2, 7]), ([[31, 53], [13, 31]], [31, 689]), ([[2, 127], [2, 3, 5]], [2, 381, 635]), ([[17, 31], [13, 19]], [221, 323, 403, 589]), ([[2], [2, 7, 11]], [2]), ([[17, 19], [3]], [51, 57]), ([[2, 5, 13], [2, 19]], [2, 95, 247]), ([[3, 17], [3, 67]], [3, 1139]), ([[2, 131], [2, 79]], [2, 10349]), ([[3, 97], [3, 23]], [3, 2231]), ([[2, 7, 19], [2, 83]], [2, 581, 1577]), ([[3, 101], [3, 5, 41]], [3, 505, 4141]), ([[2, 137], [83]], [166, 11371])],
  [([[3, 103], [5, 43]], [15, 129, 515, 4429]), ([[2, 83]], [2, 83]), ([[3, 29]], [3, 29]), ([[83], [2, 139]], [166, 11537]), ([[13], [29]], [377]), ([[23, 83], [3, 83]], [69, 83]), ([[19], [5, 13, 29]], [95, 247, 551]), ([[23], [23]], [23]), ([], []), ([], []), ([], []), ([], []), ([], []), ([], []), ([], []), ([], [])]
]
def certGet (k : ℕ) : List (List ℕ) × List ℕ :=
  (certRows.getD (k / 16) []).getD (k % 16) ([], [])

def d1Offs : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, 1), (0, -1)]
def d2Offs : List (ℤ × ℤ) := [(2, 0), (-2, 0), (0, 2), (0, -2)]
def dkOffs : List (ℤ × ℤ) := [(1, 2), (1, -2), (-1, 2), (-1, -2), (2, 1), (2, -1), (-2, 1), (-2, -1)]

def getNeighbors (k : ℕ) (offs : List (ℤ × ℤ)) : List ℕ :=
  let pk := posGet k
  offs.filterMap fun off =>
    let g := gridGet (pk + off)
    if g == 0 then none
    else
      let j := g - 1
      if j < k ∨ initVal j ≠ 0 then some (tabGet j) else none

lemma mem_getNeighbors {k j : ℕ} {offs : List (ℤ × ℤ)} {off : ℤ × ℤ}
    (hgrid : ∀ i < 296, gridGet (posGet i) = i + 1)
    (hj : j < 296) (hocc : j < k ∨ initVal j ≠ 0)
    (hoff : off ∈ offs) (hdiff : posGet j - posGet k = off) :
    tabGet j ∈ getNeighbors k offs := by
  unfold getNeighbors
  rw [List.mem_filterMap]
  refine ⟨off, hoff, ?_⟩
  have hsum : posGet k + off = posGet j := by
    rw [← hdiff]; abel
  rw [hsum, hgrid j hj]
  simp [hocc]

lemma of_mem_getNeighbors {k w : ℕ} {offs : List (ℤ × ℤ)}
    (hgrid_rev : ∀ p : ℤ × ℤ, ∀ g, gridGet p = g → g ≠ 0 → g - 1 < 296 ∧ posGet (g - 1) = p)
    (hw : w ∈ getNeighbors k offs) :
    ∃ j < 296, (j < k ∨ initVal j ≠ 0) ∧ (posGet j - posGet k ∈ offs) ∧ tabGet j = w := by
  unfold getNeighbors at hw
  rw [List.mem_filterMap] at hw
  obtain ⟨off, hoff, hfe⟩ := hw
  dsimp only at hfe
  by_cases hg : gridGet (posGet k + off) = 0
  · simp [hg] at hfe
  · simp only [beq_iff_eq, hg, ite_false] at hfe
    split_ifs at hfe with hocc
    · simp only [Option.some.injEq] at hfe
      obtain ⟨hjl, hjp⟩ := hgrid_rev _ _ rfl hg
      refine ⟨gridGet (posGet k + off) - 1, hjl, hocc, ?_, hfe⟩
      rw [hjp, add_sub_cancel_left]; exact hoff

def checkOne (k d1U : ℕ) (d2 : List ℕ) (m : ℕ) : Bool :=
  (Nat.gcd m d1U != 1) ||
  (match invTree.lookup m with | some j => decide (j < k) | none => false) ||
  (d2.any fun w => Nat.gcd m w == 1) ||
  ((getNeighbors k dkOffs).any fun w => strictConnB m w)

lemma checkOne_sound {k d1U m : ℕ} {d2 : List ℕ}
    (htree : invTree.allValid tabGet = true)
    (hc : checkOne k d1U d2 m = true) :
    ¬ (Nat.Coprime m d1U ∧
       (∀ j < k, tabGet j ≠ m) ∧
       (∀ w ∈ d2, ¬ Nat.Coprime m w) ∧
       (∀ w ∈ getNeighbors k dkOffs, ¬ StrictConn m w)) := by
  rintro ⟨hcop, hnu, hd2, hdk⟩
  unfold checkOne at hc
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.any_eq_true] at hc
  rcases hc with ((h1 | h2) | h3) | h4
  · exact h1 hcop.gcd_eq_one
  · cases hl : invTree.lookup m with
    | none => rw [hl] at h2; simp at h2
    | some j =>
      rw [hl] at h2; simp only [decide_eq_true_eq] at h2
      exact hnu j h2 (BTree.lookup_spec htree hl).2
  · obtain ⟨w, hw, hg⟩ := h3; exact hd2 w hw (Nat.coprime_iff_gcd_eq_one.mpr hg)
  · obtain ⟨w, hw, hsc⟩ := h4; exact hdk w hw (strictConnB_sound hsc)

def checkD2Rems (d1U : ℕ) : List ℕ → List (List ℕ) → Bool
  | [], [] => true
  | w :: ws, r :: rs =>
    decide (0 < w) &&
    (r.all isPrimeSmall) &&
    (peel w (d1U * r.prod) 16 == 1) &&
    checkD2Rems d1U ws rs
  | _, _ => false

lemma checkD2Rems_sound {d1U m : ℕ} {d2 : List ℕ} {rems : List (List ℕ)}
    (hc : checkD2Rems d1U d2 rems = true)
    (hcop : m.Coprime d1U) (hd2 : ∀ w ∈ d2, ¬ m.Coprime w) :
    ∀ r ∈ rems, ∃ q ∈ r, q ∣ m := by
  induction d2 generalizing rems with
  | nil =>
    cases rems with
    | nil => intro r hr; cases hr
    | cons _ _ => simp [checkD2Rems] at hc
  | cons w ws ih =>
    cases rems with
    | nil => simp [checkD2Rems] at hc
    | cons r rs =>
      simp only [checkD2Rems, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc
      intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr''
      · exact exists_prime_dvd_of_peel hc.1.1.1 hcop (hd2 w List.mem_cons_self)
          (fun q hq => isPrimeSmall_sound (hc.1.1.2 q hq)) hc.1.2
      · exact ih hc.2 (fun w' hw' => hd2 w' (List.mem_cons_of_mem _ hw')) r' hr''

def checkStepsCover (minSteps allS : List ℕ) : Bool :=
  allS.all fun t => minSteps.any fun s => t % s == 0

lemma checkStepsCover_sound {minSteps allS : List ℕ} {m : ℕ}
    (hc : checkStepsCover minSteps allS = true) (h : ∃ t ∈ allS, t ∣ m) :
    ∃ s ∈ minSteps, s ∣ m := by
  simp only [checkStepsCover, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hc
  obtain ⟨t, ht, htm⟩ := h
  obtain ⟨s, hs, hst⟩ := hc t ht
  exact ⟨s, hs, (Nat.dvd_of_mod_eq_zero hst).trans htm⟩

def checkStepList (k v d1U : ℕ) (d2 minSteps : List ℕ) : Bool :=
  minSteps.all fun s =>
    decide (0 < s) &&
    let lo := (10 + s - 1) / s
    let hi := (v - 1) / s
    if hi < lo then true
    else decide (hi - lo + 1 ≤ 2 ^ 9) && allRange (fun t => checkOne k d1U d2 (t * s)) 9 lo (hi - lo + 1)

lemma checkStepList_sound {k v d1U m : ℕ} {d2 minSteps : List ℕ}
    (htree : invTree.allValid tabGet = true)
    (hc : checkStepList k v d1U d2 minSteps = true)
    (h10 : 10 ≤ m) (hvm : m < v) (hex : ∃ s ∈ minSteps, s ∣ m) :
    ¬ (Nat.Coprime m d1U ∧
       (∀ j < k, tabGet j ≠ m) ∧
       (∀ w ∈ d2, ¬ Nat.Coprime m w) ∧
       (∀ w ∈ getNeighbors k dkOffs, ¬ StrictConn m w)) := by
  simp only [checkStepList, List.all_eq_true] at hc
  obtain ⟨s, hs, hsm⟩ := hex
  have hcs := hc s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
  have hspos : 0 < s := hcs.1
  obtain ⟨q, rfl⟩ := hsm
  set lo := (10 + s - 1) / s
  set hi := (v - 1) / s
  have hlo : lo ≤ q := by
    have : 10 + s - 1 < (q + 1) * s := by
      have : s * q = q * s := Nat.mul_comm s q
      have : (q + 1) * s = q * s + s := Nat.succ_mul q s
      omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hspos).mpr this)
  have hhi : q ≤ hi := by
    have : q * s ≤ v - 1 := by
      have : s * q = q * s := Nat.mul_comm s q
      omega
    exact (Nat.le_div_iff_mul_le hspos).mpr this
  have hbody := hcs.2
  rw [if_neg (by omega)] at hbody
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
  have hone := allRange_sound hbody.1 hbody.2 q hlo (by omega)
  rw [Nat.mul_comm] at hone
  exact checkOne_sound htree hone

def checkStep (k : ℕ) : Bool :=
  let v := tabGet k
  if initVal k ≠ 0 then
    v == initVal k
  else
    let d1 := getNeighbors k d1Offs
    let d2 := getNeighbors k d2Offs
    let dk := getNeighbors k dkOffs
    let d1U := d1.prod
    let (rems, minSteps) := certGet k
    decide (10 ≤ v) &&
    (invTree.lookup v == some k) &&
    (Nat.gcd v d1U == 1) &&
    (d2.all fun w => Nat.gcd v w != 1) &&
    (dk.all fun w => w == 1 || (notSubsetB v w && notSubsetB w v)) &&
    checkD2Rems d1U d2 rems &&
    checkStepsCover minSteps (allLcms rems) &&
    checkStepList k v d1U d2 minSteps

lemma coprime_list_prod_iff {m : ℕ} {l : List ℕ} :
    m.Coprime l.prod ↔ ∀ w ∈ l, m.Coprime w := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [Nat.coprime_mul_iff_right, ih]

lemma seed_iff (m : ℕ) : (0 < m ∧ ∀ j, initVal j ≠ m) ↔ 10 ≤ m := by
  constructor
  · rintro ⟨_, h⟩
    have f : ∀ a < 10, 0 < a → ∃ j < 23, initVal j = a := by decide
    by_contra! hm
    obtain ⟨j, _, e⟩ := f m hm (by omega)
    exact h j e
  · intro h
    refine ⟨by omega, ?_⟩
    intro j
    simp only [initVal]
    split_ifs <;> omega

lemma d1_off_iff {p : ℤ × ℤ} : p.1.natAbs + p.2.natAbs = 1 ↔ p ∈ d1Offs := by
  rcases p with ⟨x, y⟩
  simp only [d1Offs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

lemma d2_off_iff {p : ℤ × ℤ} : (p.1.natAbs = 2 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2.natAbs = 2) ↔ p ∈ d2Offs := by
  rcases p with ⟨x, y⟩
  simp only [d2Offs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

lemma dk_off_iff {p : ℤ × ℤ} : (p.1.natAbs = 1 ∧ p.2.natAbs = 2) ∨ (p.1.natAbs = 2 ∧ p.2.natAbs = 1) ↔ p ∈ dkOffs := by
  rcases p with ⟨x, y⟩
  simp only [dkOffs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

-- Kernel checks (all divide-and-conquer / O(1) depth!)
lemma check_pos_eq : allRange (fun k => posGet k == posFast k) 9 0 296 = true := by decide
lemma check_grid_fwd_b : allRange (fun i => gridGet (posGet i) == i + 1) 9 0 296 = true := by decide
lemma check_grid_rev_b :
    allRange (fun x => allRange (fun y =>
      let q : ℤ × ℤ := ((x : ℤ) - 9, (y : ℤ) - 9)
      let g := gridGet q
      (g == 0) || (decide (g - 1 < 296) && (posGet (g - 1) == q))) 5 0 19) 5 0 19 = true := by decide
lemma check_invTree : invTree.allValid tabGet = true := by decide
lemma check_inv_inj_b : allRange (fun i => invTree.lookup (tabGet i) == some i) 9 0 296 = true := by decide
lemma check_init_eq_b : allRange (fun i => (initVal i == 0) || (tabGet i == initVal i)) 5 0 23 = true := by decide

lemma check_c0 : allRange checkStep 5 0 32 = true := by decide
lemma check_c1 : allRange checkStep 5 32 32 = true := by decide
lemma check_c2 : allRange checkStep 5 64 32 = true := by decide
lemma check_c3 : allRange checkStep 5 96 32 = true := by decide
lemma check_c4 : allRange checkStep 5 128 32 = true := by decide
lemma check_c5 : allRange checkStep 5 160 32 = true := by decide
lemma check_c6 : allRange checkStep 5 192 32 = true := by decide
lemma check_c7 : allRange checkStep 5 224 32 = true := by decide
lemma check_c8 : allRange checkStep 5 256 32 = true := by decide
lemma check_c9 : allRange checkStep 3 288 8 = true := by decide

lemma pos_eq_posGet (k : ℕ) (hk : k < 296) : pos k = posGet k := by
  have h := allRange_sound (by decide : 296 ≤ 2 ^ 9) check_pos_eq k (Nat.zero_le _) (by omega)
  simp only [beq_iff_eq] at h
  rw [pos_eq_posFast k hk, h.symm]

lemma grid_fwd (i : ℕ) (hi : i < 296) : gridGet (posGet i) = i + 1 := by
  have h := allRange_sound (by decide : 296 ≤ 2 ^ 9) check_grid_fwd_b i (Nat.zero_le _) (by omega)
  simpa [beq_iff_eq] using h

lemma grid_rev (p : ℤ × ℤ) (g : ℕ) (hgp : gridGet p = g) (hne : g ≠ 0) :
    g - 1 < 296 ∧ posGet (g - 1) = p := by
  have hbox : -9 ≤ p.1 ∧ p.1 ≤ 9 ∧ -9 ≤ p.2 ∧ p.2 ≤ 9 := by
    by_contra h
    unfold gridGet at hgp
    rw [if_pos (by omega)] at hgp
    exact hne hgp.symm
  have hx := allRange_sound (by decide : 19 ≤ 2 ^ 5) check_grid_rev_b (p.1 + 9).toNat
    (Nat.zero_le _) (by omega)
  have hy := allRange_sound (by decide : 19 ≤ 2 ^ 5) hx (p.2 + 9).toNat
    (Nat.zero_le _) (by omega)
  have hpq : (((p.1 + 9).toNat : ℤ) - 9, ((p.2 + 9).toNat : ℤ) - 9) = p := by
    ext <;> omega
  simp only [hpq, hgp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hy
  exact hy.resolve_left hne

lemma inv_inj (i : ℕ) (hi : i < 296) : invTree.lookup (tabGet i) = some i := by
  have h := allRange_sound (by decide : 296 ≤ 2 ^ 9) check_inv_inj_b i (Nat.zero_le _) (by omega)
  simpa [beq_iff_eq] using h

lemma init_eq_tabGet (i : ℕ) (hi : initVal i ≠ 0) : tabGet i = initVal i := by
  have hlt : i < 23 := lt_of_initVal hi
  have h := allRange_sound (by decide : 23 ≤ 2 ^ 5) check_init_eq_b i (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h.resolve_left hi

lemma check_all (k : ℕ) (hk : k < 296) : checkStep k = true := by
  by_cases h0 : k < 32
  · exact allRange_sound (by decide : 32 ≤ 2 ^ 5) check_c0 k (by omega) (by omega)
  · by_cases h1 : k < 64
    · exact allRange_sound (by decide : 32 ≤ 2 ^ 5) check_c1 k (by omega) (by omega)
    · by_cases h2 : k < 96
      · exact allRange_sound (by decide : 32 ≤ 2 ^ 5) check_c2 k (by omega) (by omega)
      · by_cases h3 : k < 128
        · exact allRange_sound (by decide : 32 ≤ 2 ^ 5) check_c3 k (by omega) (by omega)
        · by_cases h4 : k < 160
          · exact allRange_sound (by decide : 32 ≤ 2 ^ 5) check_c4 k (by omega) (by omega)
          · by_cases h5 : k < 192
            · exact allRange_sound (by decide : 32 ≤ 2 ^ 5) check_c5 k (by omega) (by omega)
            · by_cases h6 : k < 224
              · exact allRange_sound (by decide : 32 ≤ 2 ^ 5) check_c6 k (by omega) (by omega)
              · by_cases h7 : k < 256
                · exact allRange_sound (by decide : 32 ≤ 2 ^ 5) check_c7 k (by omega) (by omega)
                · by_cases h8 : k < 288
                  · exact allRange_sound (by decide : 32 ≤ 2 ^ 5) check_c8 k (by omega) (by omega)
                  · exact allRange_sound (by decide : 8 ≤ 2 ^ 3) check_c9 k (by omega) (by omega)

lemma tab_eq_map (k : ℕ) (hk : k ≤ 296) : tab k = (List.range k).map tabGet := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    have hk' : k < 296 := by omega
    have htk : tab k = (List.range k).map tabGet := ih (by omega)
    have hlen : (tab k).length = k := tab_length k
    have hstep := check_all k hk'
    have hval_eq : ∀ j < 296, (j < k ∨ initVal j ≠ 0) → val (tab k) j = tabGet j := by
      intro j _ hocc
      unfold val
      rw [hlen]
      split_ifs with hjk
      · rw [htk]
        simp [List.getD_eq_getElem?_getD, hjk]
      · exact (init_eq_tabGet j (hocc.resolve_left hjk)).symm
    have hnext : next (tab k) = tabGet k := by
      unfold next
      rw [hlen]
      unfold checkStep at hstep
      split_ifs with hinit
      · simp only [if_pos hinit, beq_iff_eq] at hstep
        exact hstep.symm
      · simp only [if_neg hinit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
          bne_iff_ne, ne_eq, List.all_eq_true] at hstep
        set v := tabGet k
        have hv10 : 10 ≤ v := hstep.1.1.1.1.1.1.1
        have hvlk : invTree.lookup v = some k := hstep.1.1.1.1.1.1.2
        have hvd1 : Nat.gcd v (getNeighbors k d1Offs).prod = 1 := hstep.1.1.1.1.1.2
        have hvd2 : ∀ w ∈ getNeighbors k d2Offs, Nat.gcd v w ≠ 1 := hstep.1.1.1.1.2
        have hvdk : ∀ w ∈ getNeighbors k dkOffs, (w == 1 || (notSubsetB v w && notSubsetB w v)) = true := hstep.1.1.1.2
        have hrems : checkD2Rems (getNeighbors k d1Offs).prod (getNeighbors k d2Offs) (certGet k).1 = true := hstep.1.1.2
        have hcov : checkStepsCover (certGet k).2 (allLcms (certGet k).1) = true := hstep.1.2
        have hlist : checkStepList k v (getNeighbors k d1Offs).prod (getNeighbors k d2Offs) (certGet k).2 = true := hstep.2
        let C := {m : ℕ | 0 < m ∧ m ∉ tab k ∧ (∀ j : ℕ, initVal j ≠ m) ∧ Ok (tab k) m}
        have hv_mem : v ∈ C := by
          refine ⟨by omega, ?_, ((seed_iff v).mpr hv10).2, ?_⟩
          · intro hmem
            rw [htk, List.mem_map] at hmem
            obtain ⟨j, hj, hget⟩ := hmem
            have hjk : j < k := List.mem_range.mp hj
            have h1 := inv_inj j (by omega)
            rw [hget, hvlk] at h1
            have := Option.some.inj h1.symm
            omega
          · intro j hjne hocc
            rw [hlen] at hjne hocc ⊢
            have hj296 : j < 296 := hocc.elim (by omega) (fun hi => lt_trans (lt_of_initVal hi) (by decide))
            rw [hval_eq j hj296 hocc, pos_eq_posGet j hj296, pos_eq_posGet k hk']
            refine ⟨?_, ?_, ?_⟩
            · intro hd1
              have hm := mem_getNeighbors grid_fwd hj296 hocc (d1_off_iff.mp hd1) rfl
              exact coprime_list_prod_iff.mp (Nat.coprime_iff_gcd_eq_one.mpr hvd1) _ hm
            · intro hd2
              have hm := mem_getNeighbors grid_fwd hj296 hocc (d2_off_iff.mp hd2) rfl
              exact fun hc => hvd2 _ hm hc.gcd_eq_one
            · intro hdk
              have hm := mem_getNeighbors grid_fwd hj296 hocc (dk_off_iff.mp hdk) rfl
              exact not_strictConn_of_check (hvdk _ hm)
        have hmin : ∀ m ∈ C, v ≤ m := by
          intro m hm
          by_contra hlt
          push Not at hlt
          have hm10 : 10 ≤ m := (seed_iff m).mp ⟨hm.1, hm.2.2.1⟩
          have hok : ∀ j < 296, (j < k ∨ initVal j ≠ 0) →
              let d := posGet j - posGet k
              (d ∈ d1Offs → Nat.Coprime m (tabGet j)) ∧
              (d ∈ d2Offs → ¬ Nat.Coprime m (tabGet j)) ∧
              (d ∈ dkOffs → ¬ StrictConn m (tabGet j)) := by
            intro j hj296 hocc
            have hjne : j ≠ k := by
              intro heq; subst heq
              exact absurd hocc (by simp [hinit])
            have hh := hm.2.2.2 j (by rwa [hlen]) (by rwa [hlen])
            rw [hlen, hval_eq j hj296 hocc, pos_eq_posGet j hj296, pos_eq_posGet k hk'] at hh
            exact ⟨fun h => hh.1 (d1_off_iff.mpr h),
                   fun h => hh.2.1 (d2_off_iff.mpr h),
                   fun h => hh.2.2 (dk_off_iff.mpr h)⟩
          have hcop_d1 : Nat.Coprime m (getNeighbors k d1Offs).prod := by
            rw [coprime_list_prod_iff]
            intro w hw
            obtain ⟨j, hj, hocc, hoff, rfl⟩ := of_mem_getNeighbors grid_rev hw
            exact (hok j hj hocc).1 hoff
          have hnc_d2 : ∀ w ∈ getNeighbors k d2Offs, ¬ Nat.Coprime m w := by
            intro w hw
            obtain ⟨j, hj, hocc, hoff, rfl⟩ := of_mem_getNeighbors grid_rev hw
            exact (hok j hj hocc).2.1 hoff
          have hdk_ok : ∀ w ∈ getNeighbors k dkOffs, ¬ StrictConn m w := by
            intro w hw
            obtain ⟨j, hj, hocc, hoff, rfl⟩ := of_mem_getNeighbors grid_rev hw
            exact (hok j hj hocc).2.2 hoff
          have hnu : ∀ j < k, tabGet j ≠ m := by
            intro j hjk heq
            apply hm.2.1
            rw [htk, List.mem_map]
            exact ⟨j, List.mem_range.mpr hjk, heq⟩
          have hex := checkStepsCover_sound hcov (allLcms_spec (checkD2Rems_sound hrems hcop_d1 hnc_d2))
          exact checkStepList_sound check_invTree hlist hm10 hlt hex ⟨hcop_d1, hnu, hnc_d2, hdk_ok⟩
        exact le_antisymm (Nat.sInf_le hv_mem) (le_csInf ⟨v, hv_mem⟩ hmin)
    rw [tab, hnext, htk, List.range_succ, List.map_append, List.map_singleton]

lemma a_eq_tabGet (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 296) : a n = tabGet (n - 1) := by
  unfold a
  rw [tab_eq_map n h2]
  simp [List.getD_eq_getElem?_getD, show n - 1 < n by omega]

lemma check_small_primes : ∀ p : ℕ, p.Prime → 10 ≤ p → p ≤ 31 →
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 296 ∧ tabGet (n - 1) = p := by
  intro p hp h10 h31
  interval_cases p
  · exact absurd hp (by decide)
  · exact ⟨3, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact ⟨105, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨58, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact ⟨83, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨296, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨291, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact ⟨157, by decide, by decide, by decide⟩

end OMA.R_oeis_a257112_R1_H2_R1_H1_R1.H1Proof

theorem OMA.solution : OMA.R_oeis_a257112_R1_H2_R1_H1_R1.H1 := by
  intro p hp h10 h31
  obtain ⟨n, h1, h2, heq⟩ := OMA.R_oeis_a257112_R1_H2_R1_H1_R1.H1Proof.check_small_primes p hp h10 h31
  exact ⟨n, h1, h2, (OMA.R_oeis_a257112_R1_H2_R1_H1_R1.H1Proof.a_eq_tabGet n h1 h2).trans heq⟩
