import OMAReductions.R_oeis_a377903_R1

-- Reduction oeis-a377903.R1.H2.R1 of step oeis-a377903.R1.H2
-- Credit: @lania980

/-!
# Reading between consecutive powers of ten in A302656

The queue reduction is due to @ddanila, the original statement to
@coulterj. The use of the buffer in the proof of R1.H1 by @natejohn86nh
is helpful background. The two-marker criterion originates in Left to
Solve board note 2433954 by @wzwzwz9394.

We separate the source-word estimates from the reading process. Once
the digit-sum stream reaches a power 10^k at a token boundary, it must
use the whole power. The least integer of sum at least 10^k is the
predicted record. Before the next power, ordinary tokens are controlled
by counting short fresh candidates. A term of sum one needs a separate
count of ones. All larger sums allow two independent choices of positions
for unit digits. This bounds ordinary terms and prevents swallowing the
next power. The proof maintains the exact record count at each crossing.

H1 concerns occurrence of powers only. H2 concerns the spacing of long
zero runs and two numerical bounds on the source prefix. H3 isolates five
finite scales for which the same uniform counting estimate is too coarse.
None of the hypotheses mentions records or their positions.
-/

namespace OMA.R_oeis_a377903_R1_H2_R1
open OMA.S_oeis_a377903


/-- Existence of every power of ten from 100 onwards in the output.
This also follows from the stronger permutation property of the stream. -/
def H1 : Prop :=
  let ds := fun x => (decimal x).sum
  let eligible := fun (xs p : List ℕ) (x : ℕ) =>
    0 < x ∧ x ∉ xs ∧ (∃ r, p = decimal (ds x) ++ r ∧ r.head? ≠ some 0) ∧
    ∀ y : ℕ, 0 < y → y < x → ds y = ds x → y ∈ xs
  ∀ a : ℕ → List ℕ, (∀ n ≤ 11, a n = firstTerms n) →
    (∀ n : ℕ, 11 ≤ n → ∃ p x,
      (a n).flatMap decimal = (a n).flatMap (fun y => decimal (ds y)) ++ p ∧
      IsLeast {y | eligible (a n) p y} x ∧ a (n+1) = a n ++ [x]) →
    ∀ k : ℕ, 2 ≤ k → ∃ i : ℕ, 11 ≤ i ∧ a (i+1) = a i ++ [10^k]

/-- Source words. Between two successive powers there is no equally long
zero run. For k at least seven we also need bounds on the position and
the number of ones before the second power. The two estimates use the
same source-word counts and can be proved together. -/
def H2 : Prop :=
  let ds := fun x => (decimal x).sum
  let eligible := fun (xs p : List ℕ) (x : ℕ) =>
    0 < x ∧ x ∉ xs ∧ (∃ r, p = decimal (ds x) ++ r ∧ r.head? ≠ some 0) ∧
    ∀ y : ℕ, 0 < y → y < x → ds y = ds x → y ∈ xs
  ∀ a : ℕ → List ℕ, (∀ n ≤ 11, a n = firstTerms n) →
    (∀ n : ℕ, 11 ≤ n → ∃ p x,
      (a n).flatMap decimal = (a n).flatMap (fun y => decimal (ds y)) ++ p ∧
      IsLeast {y | eligible (a n) p y} x ∧ a (n+1) = a n ++ [x]) →
    ∀ k : ℕ, 2 ≤ k → ∀ i j : ℕ, 11 ≤ i → i < j →
      a (i+1) = a i ++ [10^k] → a (j+1) = a j ++ [10^(k+1)] →
      let B := (10^k-1)/9
      let W := (a j).flatMap decimal
      (∀ u : List ℕ, W = (a (i+1)).flatMap decimal ++ u →
        ∀ l r : List ℕ, u ≠ l ++ List.replicate k 0 ++ r) ∧
      (7 ≤ k → W.count 1 < B ∧ j*(B+1) < ((B-10^(k-1))/2)^2)

/-- The five small scales where the uniform counting estimate is too
coarse. For every small digit sum there is still a short unused word
while we read the prefix before the indicated power of ten. -/
def H3 : Prop :=
  let ds := fun x => (decimal x).sum
  let eligible := fun (xs p : List ℕ) (x : ℕ) =>
    0 < x ∧ x ∉ xs ∧ (∃ r, p = decimal (ds x) ++ r ∧ r.head? ≠ some 0) ∧
    ∀ y : ℕ, 0 < y → y < x → ds y = ds x → y ∈ xs
  ∀ a : ℕ → List ℕ, (∀ n ≤ 11, a n = firstTerms n) →
    (∀ n : ℕ, 11 ≤ n → ∃ p x,
      (a n).flatMap decimal = (a n).flatMap (fun y => decimal (ds y)) ++ p ∧
      IsLeast {y | eligible (a n) p y} x ∧ a (n+1) = a n ++ [x]) →
    ∀ k : ℕ, 2 ≤ k → k ≤ 6 → ∀ j : ℕ, 11 ≤ j →
      a (j+1) = a j ++ [10^(k+1)] → ∀ n : ℕ, 19 ≤ n →
      (a n).flatMap (fun y => decimal (ds y)) <+: (a j).flatMap decimal →
      ∀ s : ℕ, 0 < s → s ≤ 9 * 10^(k-1) →
        ∃ y : ℕ, 0 < y ∧ y ∉ a n ∧ ds y = s ∧ y < 10^((10^k-1)/9)

-- A digit-sum threshold determines the least possible output.
lemma power_nine (k : ℕ) : 9 * ((10^k - 1) / 9) + 1 = 10^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

lemma word_ten (k : ℕ) :
    decimal (10^k) = 1 :: List.replicate k 0 := by
  have h := Nat.digits_base_pow_mul (k:=k) (b:=10) (m:=1) (by decide) (by decide)
  rw [mul_one] at h
  have o : Nat.digits 10 1 = [1] := by decide
  rw [decimal,h,o]
  simp

lemma word_nines (r : ℕ) :
    Nat.digits 10 (2*10^r-1) = List.replicate r 9 ++ [1] := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ, ← mul_assoc]
    have h : 0 < 2*10^r := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    rw [Nat.digits_def' (by decide : 1<10) (by omega : 0<2*10^r*10-1)]
    rw [show (2*10^r*10-1)%10=9 by omega, show (2*10^r*10-1)/10=2*10^r-1 by omega, ih]
    simp [List.replicate_succ]

lemma spike_digits (k : ℕ) :
    decimal (spike k) = 1 :: List.replicate ((10^k-1)/9) 9 := by
  simp [spike,decimal,word_nines]

lemma spike_sum (k : ℕ) : (decimal (spike k)).sum = 10^k := by
  rw [spike_digits]
  simpa [Nat.mul_comm, Nat.add_comm] using power_nine k

lemma spike_exceeds (k : ℕ) : 10^((10^k-1)/9) ≤ spike k := by
  have h := Nat.pow_pos (n:=(10^k-1)/9) (by decide : 0 < 10)
  unfold spike
  omega

lemma strict_sum (n x : ℕ) (hx : x < 2*10^n-1) :
    (Nat.digits 10 x).sum ≤ 9*n := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by norm_num at hx; omega
    simp [this]
  | succ n ih =>
    by_cases hp : x = 0
    · simp [hp]
    rw [pow_succ, ← mul_assoc] at hx
    rw [Nat.digits_def' (by decide : 1<10) (by omega : 0<x),List.sum_cons]
    rcases lt_or_ge (x/10) (2*10^n-1) with h | h
    · have := ih _ h
      omega
    · rw [show x/10=2*10^n-1 by omega, word_nines]
      simp
      omega

lemma spike_min (x k : ℕ) (hx : 10^k ≤ (decimal x).sum) : spike k ≤ x := by
  by_contra! h
  have u := strict_sum ((10^k-1)/9) x h
  simp [decimal] at hx
  have := power_nine k
  omega

lemma spike_strict (k : ℕ) : spike k < spike (k+1) := by
  have h : (10^k-1)/9 < (10^(k+1)-1)/9 := by
    rw [pow_succ]
    have : 0 < 10^k := Nat.pow_pos (by decide)
    omega
  have g := Nat.pow_lt_pow_right (by decide : 1<10) h
  unfold spike
  omega

lemma head_clean (x : ℕ) : (decimal x).head? ≠ some 0 := by
  by_cases hx : x = 0
  · simp [decimal,hx]
  have hn : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx
  rw [decimal,List.head?_reverse,List.getLast?_eq_some_getLast hn]
  exact fun h => Nat.getLast_digit_ne_zero 10 hx (Option.some.inj h)

lemma digit_nonempty {x : ℕ} (h : 0 < x) : decimal x ≠ [] := by
  simpa [decimal] using (Nat.digits_ne_nil_iff_ne_zero (b:=10)).mpr h.ne'

lemma ds_pos {x : ℕ} (h : 0 < x) : 0 < (decimal x).sum := by
  have a := digit_nonempty h
  have b := head_clean x
  cases he : decimal x with
  | nil => contradiction
  | cons d l =>
    simp [he] at b
    simp only [List.sum_cons]
    omega

lemma ds_lt {k x : ℕ} (h : x < 10^((10^k-1)/9)) :
    (decimal x).sum < 10^k := by
  by_contra! hn
  exact (not_lt.mpr ((spike_exceeds k).trans (spike_min x k hn))) h

lemma decimal_len {k x : ℕ} (h : x < 10^k) : (decimal x).length ≤ k := by
  by_cases he : x = 0
  · simp [he,decimal]
  have ht := Nat.base_pow_length_digits_le 10 x (by decide) he
  by_contra! hn
  rw [decimal,List.length_reverse] at hn
  have p := Nat.pow_le_pow_right (by decide : 0<10) (show k+1 ≤ (Nat.digits 10 x).length by omega)
  rw [pow_succ] at p
  omega

lemma segment_order {u v z : List ℕ} (h : u <+: z) (g : v <+: z)
    (hl : u.length ≤ v.length) : u <+: v := by
  rcases List.prefix_or_prefix_of_prefix h g with e|e
  · exact e
  · exact (e.eq_of_length (le_antisymm e.length_le hl)) ▸ List.prefix_refl u

lemma prepend {u v : List ℕ} (p : List ℕ) (h : u <+: v) : p ++ u <+: p ++ v := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,by rw [List.append_assoc,hs]⟩

lemma strip_pre {u v p : List ℕ} (h : p ++ u <+: p ++ v) : u <+: v := by
  obtain ⟨s,hs⟩ := h
  rw [List.append_assoc] at hs
  exact ⟨s,List.append_cancel_left hs⟩

lemma head_join {u v : List ℕ} (h : u.head? ≠ some 0) (g : v.head? ≠ some 0) :
    (u ++ v).head? ≠ some 0 := by
  cases u with
  | nil => exact g
  | cons => exact h

lemma head_left {u v : List ℕ} (h : (u ++ v).head? ≠ some 0) :
    u.head? ≠ some 0 := by
  cases u with
  | nil => simp
  | cons => exact h

lemma head_of_source (xs : List ℕ) : (xs.flatMap decimal).head? ≠ some 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact head_join (head_clean x) ih

-- A cut followed by a nonzero digit cannot lie strictly inside a zero run.
lemma past_zeros {k : ℕ} {u r v : List ℕ}
    (eq : u ++ r = List.replicate k 0 ++ v) (hr : r.head? ≠ some 0) :
    List.replicate k 0 <+: u := by
  induction k generalizing u with
  | zero => exact List.nil_prefix
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append] at eq
    cases u with
    | nil =>
      simp only [List.nil_append] at eq
      exact (hr (by rw [eq];rfl)).elim
    | cons x u =>
      rw [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl,e⟩ := eq
      obtain ⟨z,hz⟩ := ih e
      exact ⟨z,by rw [List.replicate_succ,List.cons_append,hz]⟩

lemma entire_chunk {d k : ℕ} {a r v : List ℕ}
    (eq : a ++ r = (d :: List.replicate k 0) ++ v)
    (ha : a ≠ []) (hr : r.head? ≠ some 0) :
    (d :: List.replicate k 0) <+: a := by
  cases a with
  | nil => contradiction
  | cons x u =>
    rw [List.cons_append, List.cons_append,List.cons.injEq] at eq
    obtain ⟨rfl,e⟩ := eq
    obtain ⟨z,hz⟩ := past_zeros e hr
    exact ⟨z,by rw [List.cons_append,hz]⟩

lemma boundary_in_buffer {d k : ℕ} {p r v : List ℕ}
    (eq : p ++ r = (d :: List.replicate k 0) ++ v)
    (hp : p ≠ []) (hr : r.head? ≠ some 0) (hv : v.head? ≠ some 0) :
    ∃ z, p = (d :: List.replicate k 0) ++ z ∧ z.head? ≠ some 0 := by
  obtain ⟨z,hz⟩ := entire_chunk eq hp hr
  rw [← hz,List.append_assoc] at eq
  rw [← List.append_cancel_left eq] at hv
  exact ⟨z,hz.symm,head_left hv⟩

lemma short_token_cannot_pass {k : ℕ} {u v t r a : List ℕ}
    (h : t <+: u) (eq : t ++ a ++ r = u ++ decimal (10^k) ++ v)
    (hr : r.head? ≠ some 0) (ha : a.length ≤ k) : t ++ a <+: u := by
  have he : t ++ a <+: u ++ decimal (10^k) ++ v := ⟨r,eq⟩
  have hu : u <+: u ++ decimal (10^k) ++ v :=
    (List.prefix_append _ _).trans (List.prefix_append _ _)
  by_cases hl : (t ++ a).length ≤ u.length
  · exact segment_order he hu hl
  have hd : u <+: t ++ a := segment_order hu he (by omega)
  obtain ⟨w,hw⟩ := hd
  rw [← hw] at eq hl
  have hw0 : w ≠ [] := by intro h0; simp [h0] at hl
  rw [word_ten, List.append_assoc, List.append_assoc] at eq
  have hg := (entire_chunk (List.append_cancel_left eq) hw0 hr).length_le
  have le := h.length_le
  simp only [List.length_cons, List.length_replicate] at hg
  have hs := congrArg List.length hw
  simp only [List.length_append] at hs
  omega

lemma greedy_le {xs p : List ℕ} {x v : ℕ}
    (h : IsLeast {y : ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ xs} x)
    (hv : 0 < v) (hu : v ∉ xs)
    (hp : ∃ r, p = decimal (decimal v).sum ++ r ∧ r.head? ≠ some 0) :
    x ≤ v := by
  let C := {z : ℕ | 0 < z ∧ z ∉ xs ∧ (decimal z).sum = (decimal v).sum}
  have cv : v ∈ C := ⟨hv,hu,rfl⟩
  have hc : 0 < sInf C ∧ sInf C ∉ xs ∧ (decimal (sInf C)).sum = (decimal v).sum :=
    Nat.sInf_mem (Set.nonempty_of_mem cv)
  refine le_trans ?_ (Nat.sInf_le cv)
  apply h.2
  refine ⟨hc.1,hc.2.1,?_,?_⟩
  · rw [hc.2.2]
    exact hp
  · intro z hz hlt heq
    by_contra hne
    exact hlt.not_ge (Nat.sInf_le (show z ∈ C from ⟨hz,hne,heq.trans hc.2.2⟩))

lemma chosen_token {xs p : List ℕ} {x : ℕ}
    (h : IsLeast {y : ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ xs} x) :
    0 < x ∧ x ∉ xs ∧ p ≠ [] ∧ p.head? ≠ some 0 ∧
    ∃ r, p = decimal (decimal x).sum ++ r ∧ r.head? ≠ some 0 := by
  obtain ⟨hp,hu,⟨r,he,hr⟩,_⟩ := h.1
  have hd := digit_nonempty (ds_pos hp)
  exact ⟨hp,hu,by simp [he,hd],by rw [he];exact head_join (head_clean _) hr,r,he,hr⟩

lemma first_follows {a : ℕ → List ℕ} (ini : ∀ n ≤ 11, a n = firstTerms n) (st : ∀ n : ℕ, 11 ≤ n → ∃ p x,
      (a n).flatMap decimal = (a n).flatMap (fun y => decimal (decimal y).sum) ++ p ∧
      IsLeast {y : ℕ | 0 < y ∧ y ∉ a n ∧
        (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ a n} x ∧
      a (n+1) = a n ++ [x])
    (n : ℕ) : ∃ x, a (n+1) = a n ++ [x] := by
  by_cases h : 11 ≤ n
  · obtain ⟨p,x,_,_,e⟩ := st n h
    exact ⟨x,e⟩
  · rw [ini (n+1) (by omega), ini n (by omega),firstTerms]
    exact ⟨_,rfl⟩

lemma prior {a : ℕ → List ℕ} (seq : ∀ n, ∃ x, a (n+1) = a n ++ [x])
    {i j : ℕ} (h : i ≤ j) : a i <+: a j := by
  induction j,h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih =>
    obtain ⟨x,hx⟩ := seq j
    rw [hx]
    exact ih.trans (List.prefix_append _ _)

lemma natural_length {a : ℕ → List ℕ} (seq : ∀ n, ∃ x, a (n+1) = a n ++ [x])
    (e : a 0 = []) (i : ℕ) : (a i).length = i := by
  induction i with
  | zero => simp [e]
  | succ i ih =>
    obtain ⟨x,hx⟩ := seq i
    simp [hx,ih]

lemma value_at_next {a : ℕ → List ℕ} {i x : ℕ} (e : a (i+1) = a i ++ [x]) :
    (a (i+1)).getLastD 0 = x := by
  rw [e]
  exact List.getLastD_concat

lemma source_step {a : ℕ → List ℕ} {i x : ℕ} (e : a (i+1) = a i ++ [x]) :
    (a (i+1)).flatMap decimal = (a i).flatMap decimal ++ decimal x := by simp [e]

lemma read_step {a : ℕ → List ℕ} {i x : ℕ} (e : a (i+1) = a i ++ [x]) :
    (a (i+1)).flatMap (fun y => decimal (decimal y).sum) =
      (a i).flatMap (fun y => decimal (decimal y).sum) ++ decimal (decimal x).sum := by
  simp [e]

lemma align_old {a : ℕ → List ℕ} (seq : ∀ n, ∃ x, a (n+1) = a n ++ [x])
    {i j : ℕ} (h : i ≤ j) :
    ∃ q, (a j).flatMap decimal = (a i).flatMap decimal ++ q ∧ q.head? ≠ some 0 := by
  obtain ⟨s,hs⟩ := prior seq h
  exact ⟨s.flatMap decimal,by rw [← hs,List.flatMap_append],head_of_source s⟩

lemma align_read {a : ℕ → List ℕ} (seq : ∀ n, ∃ x, a (n+1) = a n ++ [x])
    {i j : ℕ} (h : i ≤ j) {p : List ℕ}
    (e : (a i).flatMap decimal = (a i).flatMap (fun y => decimal (decimal y).sum) ++ p) :
    ∃ q, (a j).flatMap decimal =
      (a i).flatMap (fun y => decimal (decimal y).sum) ++ (p ++ q) ∧
      q.head? ≠ some 0 := by
  obtain ⟨q,hq,hc⟩ := align_old seq h
  exact ⟨q,by rw [hq,e,List.append_assoc],hc⟩

lemma gap_zeros (xs : List ℕ) :
    ∃ (l : ℕ) (z : List ℕ), xs = List.replicate l 0 ++ z ∧ z.head? ≠ some 0 := by
  induction xs with
  | nil => exact ⟨0, [], rfl, by decide⟩
  | cons x xs ih =>
    by_cases h : x = 0
    · obtain ⟨l, z, he, hz⟩ := ih
      exact ⟨l+1, z, by rw [h, he, List.replicate_succ, List.cons_append], hz⟩
    · exact ⟨0, x :: xs, rfl, by simpa using h⟩

lemma gap_letter {u v r : List ℕ} {k : ℕ} (hk : 2 ≤ k)
    (dd : ∀ d ∈ u, d < 10)
    (hn : ∀ a b : List ℕ, u ≠ a ++ List.replicate k 0 ++ b)
    (e : u = v ++ r) (ne : r ≠ []) (hd : r.head? ≠ some 0) :
    ∃ (s d l : ℕ) (z : List ℕ), 0 < s ∧ s ≤ 9 * 10^(k-1) ∧
      decimal s = d :: List.replicate l 0 ∧ r = decimal s ++ z ∧ z.head? ≠ some 0 := by
  cases r with
  | nil => contradiction
  | cons d t =>
    have hd0 : d ≠ 0 := by simpa using hd
    have hd9 : d < 10 := dd d (by simp [e])
    obtain ⟨l, z, ht, hz⟩ := gap_zeros t
    have hl : l < k := by
      by_contra! h
      apply hn (v ++ [d]) (List.replicate (l-k) 0 ++ z)
      have hr : List.replicate l (0 : ℕ) = List.replicate k 0 ++ List.replicate (l-k) 0 := by
        rw [← List.replicate_add, Nat.add_sub_of_le h]
      rw [e, ht, hr]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hp : 10^l ≤ 10^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have ho : decimal (10^l * d) = d :: List.replicate l 0 := by
      rw [decimal, Nat.digits_base_pow_mul (by decide) (Nat.pos_of_ne_zero hd0),
        Nat.digits_of_lt 10 d hd0 hd9]
      simp
    refine ⟨10^l*d, d, l, z, Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.pos_of_ne_zero hd0), ?_, ho, ?_, hz⟩
    · rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) hp
    · rw [ho, List.cons_append, ht]

lemma supply_missing {α : Type} (u : Finset α) (f : α → ℕ) (xs : List ℕ)
    (h : xs.length < u.card) (hf : Set.InjOn f ↑u) :
    ∃ i ∈ u, f i ∉ xs := by
  by_contra! hn
  have hm : Set.MapsTo f ↑u ↑xs.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hn i hi)
  exact (Nat.not_le.mpr h) ((Finset.card_le_card_of_injOn f hm hf).trans xs.toFinset_card_le)

lemma supply_pow_sum (i : ℕ) : (decimal (10^i)).sum = 1 := by
  have h := Nat.digits_base_pow_mul (k:=i) (b:=10) (m:=1) (by decide) (by decide)
  rw [mul_one] at h
  rw [decimal, List.sum_reverse, h, show Nat.digits 10 1 = [1] by decide]
  simp

lemma supply_count_one (xs : List ℕ) :
    (xs.filter (fun y => (decimal y).sum == 1)).length ≤
      (xs.flatMap (fun y => decimal (decimal y).sum)).count 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.filter_cons, List.flatMap_cons, List.count_append]
    split
    · rename_i he
      have ha : (decimal a).sum = 1 := by simpa using he
      rw [ha, show decimal 1 = [1] by decide, List.length_cons]
      have ho : ([1] : List ℕ).count 1 = 1 := by decide
      omega
    · omega

lemma supply_prefix (n t : ℕ) (ht : t ≤ 9*n) :
    ∃ P : List ℕ, P.length = n ∧ P.sum = t ∧ ∀ z ∈ P, z < 10 := by
  induction n generalizing t with
  | zero =>
    have : t = 0 := by omega
    exact ⟨[], rfl, this.symm, by simp⟩
  | succ n ih =>
    obtain ⟨P, hl, hs, hd⟩ := ih (t-9) (by omega)
    refine ⟨min t 9 :: P, by simp [hl], ?_, ?_⟩
    · rw [List.sum_cons, hs]
      omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact hd z hz

-- Two independent positions, one in each padded block of d digits.
lemma supply_many (n d B : ℕ) (hw : d + (d + n) ≤ B)
    (xs : List ℕ) (hx : xs.length < d^2)
    (s : ℕ) (hs : 2 ≤ s) (hu : s ≤ 9*n) :
    ∃ y : ℕ, 0 < y ∧ y ∉ xs ∧ (decimal y).sum = s ∧ y < 10^B := by
  obtain ⟨P, hP, hS, hD⟩ := supply_prefix n (s-2) (by omega)
  let block := fun i : ℕ => Nat.digitsAppend 10 d (10^i)
  have bl (i : ℕ) (hi : i < d) : (block i).length = d :=
    Nat.length_digitsAppend (by decide) d (Nat.pow_lt_pow_right (by decide) hi)
  have bs (i : ℕ) : (block i).sum = 1 := by
    have h := supply_pow_sum i
    rw [decimal, List.sum_reverse] at h
    unfold block Nat.digitsAppend
    rw [List.sum_append, h, List.sum_replicate]
    simp
  have bi : Function.Injective block := by
    intro i j he
    have h := congrArg (Nat.ofDigits 10) he
    simp only [block, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits] at h
    exact Nat.pow_right_injective (by decide : 2 ≤ 10) h
  let word := fun a : ℕ × ℕ => block a.1 ++ (block a.2 ++ P)
  have valid (a : ℕ × ℕ) : ∀ z ∈ word a, z < 10 := by
    intro z hz
    simp only [word, List.mem_append] at hz
    rcases hz with h | h | h
    · exact Nat.lt_of_mem_digitsAppend (by decide) d z h
    · exact Nat.lt_of_mem_digitsAppend (by decide) d z h
    · exact hD z h
  let u := Finset.range d ×ˢ Finset.range d
  have dims (a : ℕ × ℕ) (ha : a ∈ u) :
      (block a.1).length = d ∧ (block a.2).length = d := by
    simp only [u, Finset.mem_product, Finset.mem_range] at ha
    exact ⟨bl _ ha.1, bl _ ha.2⟩
  have width (a : ℕ × ℕ) (ha : a ∈ u) : (word a).length = d + (d + n) := by
    simp [word, (dims a ha).1, (dims a ha).2, hP]
  have hinj : Set.InjOn (fun a => Nat.ofDigits 10 (word a)) ↑u := by
    intro a ha b hb he
    have h := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10)
      ((width a ha).trans (width b hb).symm) (valid a) (valid b) he
    have h1 := List.append_inj h ((dims a ha).1.trans (dims b hb).1.symm)
    exact Prod.ext (bi h1.1) (bi (List.append_cancel_right h1.2))
  have hcard : xs.length < u.card := by simpa [u, pow_two] using hx
  obtain ⟨a, ha, hnew⟩ := supply_missing u (fun a => Nat.ofDigits 10 (word a)) xs hcard hinj
  have hsum : (Nat.digits 10 (Nat.ofDigits 10 (word a))).sum = s := by
    rw [Nat.sum_digits_ofDigits_eq_sum (by decide : 1 < 10)
      (l:=d+(d+n)) (L:=word a) ⟨width a ha, valid a⟩]
    simp only [word, List.sum_append, bs, hS]
    omega
  refine ⟨Nat.ofDigits 10 (word a), ?_, hnew, by simpa [decimal] using hsum, ?_⟩
  · have h := Nat.digit_sum_le 10 (Nat.ofDigits 10 (word a))
    omega
  · exact (Nat.ofDigits_lt_base_pow_length (by decide) (valid a)).trans_le
      (Nat.pow_le_pow_right (by decide) ((width a ha).le.trans hw))

lemma supply_decimal (k : ℕ) (hk : 7 ≤ k) :
    let B := (10^k-1)/9
    let D := B-10^(k-1)
    ∀ xs : List ℕ, xs.length < (D/2)^2 →
    ((xs.flatMap (fun y => decimal (decimal y).sum)).count 1) < B →
    ∀ s : ℕ, 0 < s → s ≤ 9 * 10^(k-1) →
    ∃ y : ℕ, 0 < y ∧ y ∉ xs ∧ (decimal y).sum = s ∧ y < 10^B := by
  intro B D xs hx hc s hs hu
  by_cases h : s = 1
  · subst s
    let ys := xs.filter (fun y => (decimal y).sum == 1)
    have hcard : ys.length < (Finset.range B).card := by
      rw [Finset.card_range]
      exact (supply_count_one xs).trans_lt hc
    obtain ⟨i, hi, hnew⟩ := supply_missing (Finset.range B) (fun i => 10^i) ys hcard
      (Nat.pow_right_injective (by decide : 2 ≤ 10)).injOn
    refine ⟨10^i, Nat.pow_pos (by decide), ?_, supply_pow_sum i,
      Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hi)⟩
    exact fun hm => hnew (List.mem_filter.mpr ⟨hm, by simp [supply_pow_sum]⟩)
  · have hw : D/2 + (D/2 + 10^(k-1)) ≤ B := by
      have hpow : 10^k = 10^(k-1) * 10 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      have hp : 0 < 10^(k-1) := Nat.pow_pos (by decide)
      unfold D B
      omega
    exact supply_many _ _ _ hw xs hx s (by omega) hu

/-!
# A finite certificate for the first nineteen terms of A302656

@lania980 with OpenAI Codex (GPT-6), 25 December 2026.

We use the two rules in the original A377903 reduction. Through eleven
terms the test is `canAppend`. Later steps test the previous buffer.
The initial eleven values and the use of kernel evaluation on finite
candidate lists follow
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a377903.R1.lean .
The original statement credits @coulterj.
-/


lemma finite_queue_test (xs p : List ℕ) (x : ℕ) :
    (fun y : ℕ => decide (0 < y) && !(xs.contains y) &&
      (decimal (decimal y).sum).isPrefixOf p &&
      (p.drop (decimal (decimal y).sum).length).head? != some 0) x = true ↔
    0 < x ∧ x ∉ xs ∧ (∃ r, p = decimal (decimal x).sum ++ r ∧ r.head? ≠ some 0) := by
  have hmem : xs.contains x = false ↔ x ∉ xs := by simp
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',hmem,
    List.isPrefixOf_iff_prefix,bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨hp,hu⟩,⟨r,hr⟩⟩,hl⟩
    rw [← hr,List.drop_left] at hl
    exact ⟨hp,hu,r,hr.symm,hl⟩
  · rintro ⟨hp,hu,r,hr,hl⟩
    refine ⟨⟨⟨hp,hu⟩,⟨r,hr.symm⟩⟩,?_⟩
    rw [hr,List.drop_left]
    exact hl

lemma finite_range (x : ℕ) (test : ℕ → Bool)
    (h : (List.range x).any test = false) (y : ℕ) (hy : test y = true) : x ≤ y := by
  by_contra! hlt
  have ha : (List.range x).any test = true :=
    List.any_eq_true.mpr ⟨y,List.mem_range.mpr hlt,hy⟩
  rw [h] at ha
  contradiction

lemma finite_check (n : Fin 19) :
    let data : List ℕ := [1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36]
    let xs := data.take n.val
    let x := data[n.val]!
    let p := (xs.flatMap decimal).drop (xs.flatMap (fun y => decimal (decimal y).sum)).length
    let test := if n.val < 11 then canAppend xs else
      (fun y : ℕ => decide (0 < y) && !(xs.contains y) &&
      (decimal (decimal y).sum).isPrefixOf p &&
      (p.drop (decimal (decimal y).sum).length).head? != some 0)
    data.take (n.val+1) = xs ++ [x] ∧ test x = true ∧ (List.range x).any test = false := by
  revert n
  decide +kernel

lemma initial_nineteen {a : ℕ → List ℕ}
    (h0 : ∀ n ≤ 11, a n = firstTerms n)
    (hs : ∀ n : ℕ, 11 ≤ n → ∃ p x,
      (a n).flatMap decimal = (a n).flatMap (fun y => decimal (decimal y).sum) ++ p ∧
      IsLeast {y : ℕ | 0 < y ∧ y ∉ a n ∧
        (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ a n} x ∧
      a (n+1) = a n ++ [x]) :
    a 19 = [1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36] := by
  let data : List ℕ := [1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36]
  have h (n : ℕ) (hn : n ≤ 19) : a n = data.take n := by
    induction n with
    | zero => rw [h0 _ (by decide),firstTerms];rfl
    | succ n ih =>
      let xs := data.take n
      let x := data[n]!
      have he : a n = xs := ih (by omega)
      have ht := finite_check ⟨n,hn⟩
      dsimp only [Fin.val_mk] at ht
      change a (n+1) = data.take (n+1)
      have ht1 : data.take (n+1) = xs ++ [x] := ht.1
      rw [ht1]
      by_cases hl : n < 11
      · simp only [if_pos hl] at ht
        rw [h0 (n+1) hl,firstTerms,← h0 n hl.le,he]
        let S := {y | canAppend xs y = true}
        have hx : x ∈ S := ht.2.1
        have hmem : sInf S ∈ S := Nat.sInf_mem ⟨x,hx⟩
        have hmin := finite_range x (canAppend xs) ht.2.2 (sInf S) hmem
        exact congrArg (fun t => xs ++ [t]) (le_antisymm (Nat.sInf_le hx) hmin)
      · simp only [if_neg hl] at ht
        obtain ⟨p,y,hp,hy,ha⟩ := hs n (by omega)
        rw [he] at hp hy ha
        have hbuf : (xs.flatMap decimal).drop
            (xs.flatMap (fun y => decimal (decimal y).sum)).length = p := by
          rw [hp,List.drop_left]
        let test := (fun y : ℕ => decide (0 < y) && !(xs.contains y) &&
             (decimal (decimal y).sum).isPrefixOf p &&
             (p.drop (decimal (decimal y).sum).length).head? != some 0)
        have hx : test x = true ∧ (List.range x).any test = false := by
          unfold test
          rw [← hbuf]
          exact ht.2
        obtain ⟨hx0,hxu,hxr⟩ := (finite_queue_test xs p x).mp hx.1
        obtain ⟨hy0,hyu,hyr,_⟩ := hy.1
        have hxy := finite_range x test hx.2 y
          ((finite_queue_test xs p y).mpr ⟨hy0,hyu,hyr⟩)
        have hyx : y ≤ x := by
          apply hy.2
          refine ⟨hx0,hxu,hxr,?_⟩
          intro z hz hlt heq
          by_contra hu
          exact hlt.not_ge (finite_range x test hx.2 z
            ((finite_queue_test xs p z).mpr ⟨hz,hu,by rw [heq];exact hxr⟩))
        rw [ha,le_antisymm hyx hxy]
  exact h 19 le_rfl

lemma gap_digit {xs u v : List ℕ} (e : xs.flatMap decimal = v ++ u) :
    ∀ d ∈ u, d < 10 := by
  intro d hd
  have h : d ∈ xs.flatMap decimal := by rw [e]; exact List.mem_append_right _ hd
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
  exact Nat.digits_lt_base (by decide : 1<10) (List.mem_reverse.mp hx)

lemma at_small_letter {k x : ℕ} {xs p q u v r w : List ℕ} (hk : 2 ≤ k)
    (good : IsLeast {y : ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ xs} x)
    (dd : ∀ d ∈ u, d < 10)
    (clear : ∀ a b : List ℕ, u ≠ a ++ List.replicate k 0 ++ b)
    (avail : ∀ s : ℕ, 0 < s → s ≤ 9 * 10^(k-1) →
      ∃ y : ℕ, 0 < y ∧ y ∉ xs ∧ (decimal y).sum = s ∧ y < 10^((10^k-1)/9))
    (before : u = v ++ r) (hn : r ≠ [])
    (full : p ++ q = r ++ (decimal (10^(k+1)) ++ w)) (hq : q.head? ≠ some 0) :
    x < 10^((10^k-1)/9) ∧ decimal (decimal x).sum <+: r := by
  obtain ⟨_,_,np,hp,z,hz,cz⟩ := chosen_token good
  have hr : r.head? ≠ some 0 := by
    have t := head_join hp hq
    rw [full] at t
    exact head_left t
  obtain ⟨s,d,l,e,hs,hb,word,he,ce⟩ := gap_letter hk dd clear before hn hr
  obtain ⟨y,hy,hu,hdy,hlt⟩ := avail s hs hb
  have e1 : p ++ q = (d :: List.replicate l 0) ++ (e ++ (decimal (10^(k+1)) ++ w)) := by
    rw [full,he,word,List.append_assoc]
  have clean : (e ++ (decimal (10^(k+1)) ++ w)).head? ≠ some 0 := by
    rw [word_ten]
    apply head_join ce
    simp
  obtain ⟨t,ht,ct⟩ := boundary_in_buffer e1 np hq clean
  have hh : x < 10^((10^k-1)/9) := by
    apply lt_of_le_of_lt _ hlt
    apply greedy_le good hy hu
    exact ⟨t,by rw [hdy,word,ht],ct⟩
  refine ⟨hh,?_⟩
  have hd := decimal_len (ds_lt hh)
  have hlen : (decimal (decimal x).sum).length ≤ k+1 := by omega
  have eq : [] ++ decimal (decimal x).sum ++ (z ++ q) = r ++ decimal (10^(k+1)) ++ w := by
    rw [List.nil_append,← List.append_assoc,← hz,full,List.append_assoc]
  exact short_token_cannot_pass List.nil_prefix eq (head_join cz hq) hlen

lemma at_power {k x : ℕ} {xs p v : List ℕ}
    (good : IsLeast {y : ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ xs} x)
    (start : p = decimal (10^k) ++ v) (hv : v.head? ≠ some 0)
    (new : spike k ∉ xs) : x = spike k := by
  have upper : x ≤ spike k := by
    have hp := (Nat.pow_pos (n:=((10^k-1)/9)) (by decide : 0<10)).trans_le (spike_exceeds k)
    apply greedy_le good hp new
    exact ⟨v,by rw [spike_sum,start],hv⟩
  obtain ⟨hx,_,_,_,r,hr,cr⟩ := chosen_token good
  have eq := hr.symm.trans start
  rw [word_ten] at eq
  have hs := (entire_chunk eq (digit_nonempty (ds_pos hx)) cr).length_le
  simp only [List.length_cons,List.length_replicate] at hs
  refine le_antisymm upper (spike_min _ _ ?_)
  by_contra! h
  have := decimal_len h
  omega

lemma force_power {a : ℕ → List ℕ} (seq : ∀ n, ∃ x, a (n+1) = a n ++ [x]) (st : ∀ n : ℕ, 11 ≤ n → ∃ p x,
      (a n).flatMap decimal = (a n).flatMap (fun y => decimal (decimal y).sum) ++ p ∧
      IsLeast {y : ℕ | 0 < y ∧ y ∉ a n ∧
        (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ a n} x ∧
      a (n+1) = a n ++ [x])
    {k j t : ℕ} (ht : 11 ≤ t) (hj : a (j+1) = a j ++ [10^k])
    (arrive : (a t).flatMap (fun y => decimal (decimal y).sum) = (a j).flatMap decimal)
    (fresh : spike k ∉ a t) :
    a (t+1) = a t ++ [spike k] ∧
    (a (t+1)).flatMap (fun y => decimal (decimal y).sum) = (a (j+1)).flatMap decimal := by
  obtain ⟨p,x,ex,gx,ax⟩ := st t ht
  have np := (chosen_token gx).2.2.1
  rw [arrive] at ex
  have jt : j+1 ≤ t := by
    by_contra! h
    have hh := ((prior seq (show t ≤ j by omega)).flatMap decimal).length_le
    rw [ex,List.length_append] at hh
    have := List.length_pos_iff.mpr np
    omega
  obtain ⟨v,hv,cv⟩ := align_old seq jt
  rw [ex,source_step hj,List.append_assoc] at hv
  have hx := at_power gx (List.append_cancel_left hv) cv fresh
  subst x
  exact ⟨ax,by rw [read_step ax,spike_sum,arrive,source_step hj]⟩

lemma record_length {a : ℕ → List ℕ} (seq : ∀ n, ∃ x, a (n+1) = a n ++ [x]) {i j : ℕ} (h : i ≤ j)
    (len : (a i).length = i) : a i = (a j).take i := by
  obtain ⟨z,hz⟩ := prior seq h
  rw [← hz,List.take_left' len]

lemma count_alter {R : ℕ → Prop} {n : ℕ} (h : ¬ R (n+1)) :
    {i | i ≤ n+1 ∧ R i}.ncard = {i | i ≤ n ∧ R i}.ncard := by
  apply congrArg Set.ncard
  ext i
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun p => ⟨by
    by_contra! hf
    exact h ((show i=n+1 by omega) ▸ p.2), p.2⟩, fun p => ⟨by omega, p.2⟩⟩

lemma count_rise {R : ℕ → Prop} {n : ℕ} (h : R (n+1)) :
    {i | i ≤ n+1 ∧ R i}.ncard = {i | i ≤ n ∧ R i}.ncard + 1 := by
  have e : {i | i ≤ n+1 ∧ R i} = insert (n+1) {i | i ≤ n ∧ R i} := by
    ext i
    simp only [Set.mem_ofPred_eq,Set.mem_insert_iff]
    rcases eq_or_ne i (n+1) with rfl|hne
    · simp [h]
    · simp [hne,show (i ≤ n+1 ↔ i ≤ n) by omega]
  rw [e]
  exact Set.ncard_insert_of_notMem (by simp) ((Set.finite_Iic n).subset (fun _ h => h.1))

lemma positive_values {a : ℕ → List ℕ} (seq : ∀ n, ∃ x, a (n+1) = a n ++ [x])
    {i n : ℕ} (hp : 0 < i) (h : i ≤ n) : (a i).getLastD 0 ∈ a n := by
  cases i with
  | zero => omega
  | succ j =>
    obtain ⟨x,hx⟩ := seq j
    exact (prior seq h).subset (by rw [value_at_next hx,hx]; simp)

lemma attain_next {a : ℕ → List ℕ} (seq : ∀ n, ∃ x, a (n+1) = a n ++ [x])
    {R : ℕ → Prop} (recog : ∀ i, R i ↔ 0 < i ∧
      ∀ j, 0 < j → j < i → (a j).getLastD 0 < (a i).getLastD 0)
    {k n j : ℕ} (hn : 11 ≤ n) (hj : a (j+1) = a j ++ [10^k])
    (eq : (a n).flatMap (fun y => decimal (decimal y).sum) = (a j).flatMap decimal)
    (top : ∀ x ∈ a n, x < spike k)
    (nums : {i | i ≤ n ∧ R i}.ncard = k+8)
    (st : ∀ n : ℕ, 11 ≤ n → ∃ p x,
      (a n).flatMap decimal = (a n).flatMap (fun y => decimal (decimal y).sum) ++ p ∧
      IsLeast {y : ℕ | 0 < y ∧ y ∉ a n ∧
        (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ a n} x ∧
      a (n+1) = a n ++ [x]) :
    R (n+1) ∧ {i | i ≤ n+1 ∧ R i}.ncard = k+9 ∧
    (a (n+1)).getLastD 0 = spike k ∧
    (a (n+1)).flatMap (fun y => decimal (decimal y).sum) = (a (j+1)).flatMap decimal ∧
    ∀ x ∈ a (n+1), x ≤ spike k := by
  have fresh : spike k ∉ a n := fun h => lt_irrefl _ (top _ h)
  obtain ⟨e,hread⟩ := force_power seq st hn hj eq fresh
  have ht := value_at_next e
  have hr : R (n+1) := (recog _).2 ⟨by omega,fun i hi hn' => by
    rw [ht]
    exact top _ (positive_values seq hi (by omega))⟩
  refine ⟨hr,by rw [count_rise hr,nums],ht,hread,?_⟩
  rw [e]
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact (top _ h).le
  · exact (List.mem_singleton.mp h).le

lemma base_rank {a : ℕ → List ℕ} (seq : ∀ n, ∃ x, a (n+1) = a n ++ [x])
    {R : ℕ → Prop} (recog : ∀ i, R i ↔ 0 < i ∧
      ∀ j, 0 < j → j < i → (a j).getLastD 0 < (a i).getLastD 0)
    (h0 : a 0 = [])
    (h19 : a 19 = [1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36]) :
    {i | i ≤ 19 ∧ R i}.ncard = 10 := by
  let data : List ℕ := [1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36]
  have he : ∀ i ≤ 19, a i = data.take i := by
    intro i hi
    rw [record_length seq hi (natural_length seq h0 i),h19]
  have hc : ∀ i : Fin 20, (0 < i.val ∧ ∀ j < i.val, 0 < j →
        (data.take j).getLastD 0 < (data.take i.val).getLastD 0) ↔
        i.val ∈ Finset.Icc 1 10 := by decide +kernel
  have eq : {i | i ≤ 19 ∧ R i} = (↑(Finset.Icc 1 10) : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred_eq,SetLike.mem_coe,recog]
    by_cases hi : i ≤ 19
    · rw [and_iff_right hi,← show (0 < i ∧ ∀ j < i, 0 < j →
         (data.take j).getLastD 0 < (data.take i).getLastD 0) ↔ i ∈ Finset.Icc 1 10 from
          hc ⟨i,by omega⟩,he i hi]
      apply and_congr_right
      intro _
      exact ⟨fun h j hj hp => by rw [← he j (by omega)];exact h j hp hj,
        fun h j hp hj => by rw [he j (by omega)];exact h j hj hp⟩
    · simp [hi, Finset.mem_Icc,show ¬ i ≤ 10 by omega]
  rw [eq,Set.ncard_coe_finset]
  decide

lemma read_ge {a : ℕ → List ℕ} (st : ∀ n : ℕ, 11 ≤ n → ∃ p x,
      (a n).flatMap decimal = (a n).flatMap (fun y => decimal (decimal y).sum) ++ p ∧
      IsLeast {y : ℕ | 0 < y ∧ y ∉ a n ∧
        (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ a n} x ∧
      a (n+1) = a n ++ [x])
    (h19 : a 19 = [1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36])
    {n : ℕ} (hn : 19 ≤ n) : n ≤ ((a n).flatMap (fun y => decimal (decimal y).sum)).length := by
  induction n,hn using Nat.le_induction with
  | base => rw [h19]; decide +kernel
  | succ n h ih =>
    obtain ⟨p,x,_,g,e⟩ := st n (by omega)
    have hpos := List.length_pos_iff.mpr (digit_nonempty (ds_pos (chosen_token g).1))
    rw [read_step e,List.length_append]
    omega

lemma widths {k : ℕ} (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ spike k) :
    (xs.flatMap decimal).length ≤ xs.length * ((10^k-1)/9+1) := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have hu : (decimal x).length ≤ (10^k-1)/9+1 := by
      apply decimal_len
      rw [pow_succ]
      unfold spike at hx
      have hp := Nat.pow_pos (n:=((10^k-1)/9)) (by decide : 0<10)
      omega
    have hl := ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

lemma count_one_pre {r t : List ℕ} (h : r <+: t) : r.count 1 ≤ t.count 1 := by
  obtain ⟨s,hs⟩ := h
  rw [← hs,List.count_append]
  omega

lemma supply_long {a : ℕ → List ℕ} (seq : ∀ n, ∃ x, a (n+1) = a n ++ [x])
    (len : ∀ i, (a i).length = i) {t j k : ℕ} (hk : 7 ≤ k)
    (enough : let B := (10^k-1)/9
              ((a j).flatMap decimal).count 1 < B ∧ j*(B+1) < ((B-10^(k-1))/2)^2)
    (hp : (a t).flatMap (fun y => decimal (decimal y).sum) <+: (a j).flatMap decimal)
    (ht : t ≤ ((a t).flatMap (fun y => decimal (decimal y).sum)).length)
    (h : ∀ x ∈ a t, x ≤ spike k) :
    ∀ s : ℕ, 0 < s → s ≤ 9 * 10^(k-1) →
    ∃ y : ℕ, 0 < y ∧ y ∉ a t ∧ (decimal y).sum = s ∧ y < 10^((10^k-1)/9) := by
  obtain ⟨ones,time⟩ := enough
  apply supply_decimal k hk (a t) _ ((count_one_pre hp).trans_lt ones)
  rw [len]
  apply lt_of_le_of_lt _ time
  rcases le_total j t with hle|hle
  · have u := widths (k:=k) (a j) (fun x hx => h _ ((prior seq hle).subset hx))
    rw [len] at u
    exact ht.trans (hp.length_le.trans u)
  · exact hle.trans (Nat.le_mul_of_pos_right _ (by omega))

lemma ordered_powers {a : ℕ → List ℕ} (seq : ∀ n, ∃ x, a (n+1) = a n ++ [x]) (st : ∀ n : ℕ, 11 ≤ n → ∃ p x,
      (a n).flatMap decimal = (a n).flatMap (fun y => decimal (decimal y).sum) ++ p ∧
      IsLeast {y : ℕ | 0 < y ∧ y ∉ a n ∧
        (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ a n} x ∧
      a (n+1) = a n ++ [x])
    {i j k : ℕ} (hi : 11 ≤ i) (hj : 11 ≤ j)
    (ei : a (i+1) = a i ++ [10^k])
    (ej : a (j+1) = a j ++ [10^(k+1)]) : i+1 ≤ j := by
  obtain ⟨p,x,_,gx,ax⟩ := st i hi
  obtain ⟨q,y,_,gy,ay⟩ := st j hj
  have he : x = 10^k := (value_at_next ax).symm.trans (value_at_next ei)
  have hf : y = 10^(k+1) := (value_at_next ay).symm.trans (value_at_next ej)
  subst x y
  have hsum : (decimal (10^k)).sum = (decimal (10^(k+1))).sum := by simp [word_ten]
  have old : 10^k ∈ a j :=
    gy.1.2.2.2 (10^k) (Nat.pow_pos (by decide)) (Nat.pow_lt_pow_right (by decide) (by omega)) hsum
  by_contra! hn
  exact (chosen_token gx).2.1 ((prior seq (show j ≤ i by omega)).subset old)

lemma advance_small {a : ℕ → List ℕ} (seq : ∀ n, ∃ x, a (n+1) = a n ++ [x]) (st : ∀ n : ℕ, 11 ≤ n → ∃ p x,
      (a n).flatMap decimal = (a n).flatMap (fun y => decimal (decimal y).sum) ++ p ∧
      IsLeast {y : ℕ | 0 < y ∧ y ∉ a n ∧
        (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ a n} x ∧
      a (n+1) = a n ++ [x])
    {k j t : ℕ} (hk : 2 ≤ k) (ht : 11 ≤ t)
    (mark : a (j+1) = a j ++ [10^(k+1)])
    {b u : List ℕ} (gap : (a j).flatMap decimal = b ++ u)
    (clear : ∀ l r : List ℕ, u ≠ l ++ List.replicate k 0 ++ r)
    (past : b <+: (a t).flatMap (fun y => decimal (decimal y).sum))
    (soon : (a t).flatMap (fun y => decimal (decimal y).sum) <+: (a j).flatMap decimal)
    (short : (a t).flatMap (fun y => decimal (decimal y).sum) ≠ (a j).flatMap decimal)
    (avail : ∀ s : ℕ, 0 < s → s ≤ 9 * 10^(k-1) →
      ∃ y : ℕ, 0 < y ∧ y ∉ a t ∧ (decimal y).sum = s ∧ y < 10^((10^k-1)/9)) :
    (∃ x, a (t+1) = a t ++ [x] ∧ x < spike k) ∧
    (a (t+1)).flatMap (fun y => decimal (decimal y).sum) <+: (a j).flatMap decimal := by
  obtain ⟨p,x,eq,gx,ax⟩ := st t ht
  obtain ⟨v,hv⟩ := past
  obtain ⟨r,hr⟩ := soon
  have n : r ≠ [] := by intro h; subst r; rw [List.append_nil] at hr; exact short hr
  have eg : u = v ++ r := by
    have h := hr.trans gap
    rw [← hv,List.append_assoc] at h
    exact (List.append_cancel_left h).symm
  obtain ⟨q,hq,cq⟩ := align_read seq (show t ≤ t+j+1 by omega) eq
  obtain ⟨w,hw,_⟩ := align_old seq (show j+1 ≤ t+j+1 by omega)
  have e := hq.symm.trans hw
  rw [source_step mark,← hr,List.append_assoc,List.append_assoc] at e
  obtain ⟨hh,hp⟩ := at_small_letter hk gx (gap_digit gap) clear avail eg n
    (List.append_cancel_left e) cq
  refine ⟨⟨x,ax,hh.trans_le (spike_exceeds k)⟩,?_⟩
  rw [read_step ax,← hr]
  exact prepend _ hp

-- Read up to a selected power. The clock t counts terms already emitted.
-- At every ordinary step the count of records stays fixed.
lemma to_next {a : ℕ → List ℕ} (seq : ∀ n, ∃ x, a (n+1) = a n ++ [x]) (st : ∀ n : ℕ, 11 ≤ n → ∃ p x,
      (a n).flatMap decimal = (a n).flatMap (fun y => decimal (decimal y).sum) ++ p ∧
      IsLeast {y : ℕ | 0 < y ∧ y ∉ a n ∧
        (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ a n} x ∧
      a (n+1) = a n ++ [x])
    {R : ℕ → Prop} (recog : ∀ i, R i ↔ 0 < i ∧
      ∀ j, 0 < j → j < i → (a j).getLastD 0 < (a i).getLastD 0)
    {k j m : ℕ} (hk : 2 ≤ k) (hm : 19 ≤ m)
    (mark : a (j+1) = a j ++ [10^(k+1)])
    {b u : List ℕ} (gap : (a j).flatMap decimal = b ++ u)
    (clear : ∀ l r : List ℕ, u ≠ l ++ List.replicate k 0 ++ r)
    (sup : ∀ t : ℕ, 19 ≤ t →
      (a t).flatMap (fun y => decimal (decimal y).sum) <+: (a j).flatMap decimal →
      (∀ x ∈ a t, x ≤ spike k) →
      ∀ s : ℕ, 0 < s → s ≤ 9 * 10^(k-1) →
      ∃ y : ℕ, 0 < y ∧ y ∉ a t ∧ (decimal y).sum = s ∧ y < 10^((10^k-1)/9))
    (held : (a m).getLastD 0 = spike k)
    (ini : (a m).flatMap (fun y => decimal (decimal y).sum) = b)
    (top : ∀ x ∈ a m, x ≤ spike k)
    (nums : {i | i ≤ m ∧ R i}.ncard = k+9)
    (lower : ∀ t, 19 ≤ t → t ≤ ((a t).flatMap (fun y => decimal (decimal y).sum)).length) :
    ∃ t, 19 ≤ t ∧ (a t).flatMap (fun y => decimal (decimal y).sum) = (a j).flatMap decimal ∧
        (∀ x ∈ a t, x ≤ spike k) ∧ {i | i ≤ t ∧ R i}.ncard = k+9 := by
  by_contra no
  have keep (t : ℕ) (h : m ≤ t) :
      (a t).flatMap (fun y => decimal (decimal y).sum) <+: (a j).flatMap decimal ∧
      (∀ x ∈ a t, x ≤ spike k) ∧ {i | i ≤ t ∧ R i}.ncard = k+9 := by
    induction t,h using Nat.le_induction with
    | base => exact ⟨by rw [ini,gap]; exact List.prefix_append _ _,top,nums⟩
    | succ t ht ih =>
      have old := (prior seq ht).flatMap (fun y => decimal (decimal y).sum)
      rw [ini] at old
      have short : (a t).flatMap (fun y => decimal (decimal y).sum) ≠ (a j).flatMap decimal :=
        fun he => no ⟨t,by omega,he,ih.2⟩
      obtain ⟨⟨x,hx,xs⟩,hp⟩ := advance_small seq st hk (by omega) mark gap clear old ih.1
        short (sup t (by omega) ih.1 ih.2.1)
      have miss : ¬ R (t+1) := by
        intro h
        have high := ((recog _).mp h).2 m (by omega) (by omega)
        rw [held,value_at_next hx] at high
        exact xs.not_ge high.le
      refine ⟨hp,?_,by rw [count_alter miss,ih.2.2]⟩
      intro y hy
      rw [hx] at hy
      rcases List.mem_append.mp hy with hy|hy
      · exact ih.2.1 y hy
      · rw [List.mem_singleton.mp hy];exact xs.le
  let t := m + ((a j).flatMap decimal).length + 1
  have h := (lower t (by unfold t;omega)).trans (keep t (by unfold t;omega)).1.length_le
  unfold t at h
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a377903_R1.H2 := by
  intro powers gaps early a ini step value record
  have seq := first_follows ini step
  have nil : a 0 = [] := by rw [ini _ (by decide),firstTerms]
  have len := natural_length seq nil
  have pref := initial_nineteen ini step
  have clock := fun {t : ℕ} (ht : 19 ≤ t) => read_ge step pref ht
  have recog : ∀ i, record i ↔ 0 < i ∧
      ∀ j, 0 < j → j < i → (a j).getLastD 0 < (a i).getLastD 0 := fun _ => Iff.rfl
  let W := fun j => (a j).flatMap decimal
  let T := fun n => (a n).flatMap (fun y => decimal (decimal y).sum)
  -- The induction remembers the exact cut in the input and a bound
  -- on all previous terms. It does not assume any future record ranks.
  have find (k : ℕ) (hk : 2 ≤ k) :
      ∃ i m : ℕ, 11 ≤ i ∧ a (i+1) = a i ++ [10^k] ∧ 19 ≤ m ∧
        record m ∧ {r | r ≤ m ∧ record r}.ncard = k+9 ∧
        value m = spike k ∧ T m = W (i+1) ∧ ∀ x ∈ a m, x ≤ spike k := by
    induction k,hk using Nat.le_induction with
    | base =>
      have h15 := (record_length seq (show 15 ≤ 19 by decide) (len 15)).trans
        (congrArg (List.take 15) pref)
      have h16 := (record_length seq (show 16 ≤ 19 by decide) (len 16)).trans
        (congrArg (List.take 16) pref)
      have mark : a (15+1) = a 15 ++ [10^2] := by rw [h16,h15];decide +kernel
      have read : T 19 = W 15 := by unfold T W; rw [pref,h15];decide +kernel
      have below : ∀ x ∈ a 19, x < spike 2 := by rw [pref];decide +kernel
      have num := base_rank seq recog nil pref
      exact ⟨15,20,by decide,mark,by decide,
        attain_next seq recog (by decide : 11 ≤ 19) mark read below num step⟩
    | succ k hk ih =>
      obtain ⟨i,m,hi,mi,hm,_,hc,hv,hr,hu⟩ := ih
      obtain ⟨j,hj,mj⟩ := powers a ini step (k+1) (by omega)
      have ij := ordered_powers seq step hi hj mi mj
      obtain ⟨clear,late⟩ := gaps a ini step k hk i j hi ij mi mj
      obtain ⟨u,hgap⟩ := (prior seq ij).flatMap decimal
      have supply (t : ℕ) (ht : 19 ≤ t) (hp : T t <+: W j)
          (ha : ∀ x ∈ a t, x ≤ spike k) :
          ∀ s : ℕ, 0 < s → s ≤ 9 * 10^(k-1) →
          ∃ y : ℕ, 0 < y ∧ y ∉ a t ∧ (decimal y).sum = s ∧ y < 10^((10^k-1)/9) := by
        by_cases big : 7 ≤ k
        · exact supply_long seq len big (late big) hp (clock ht) ha
        · exact early a ini step k hk (by omega) j hj mj t ht hp
      obtain ⟨t,ht,hit,old,ct⟩ :=
        to_next seq step recog hk hm mj hgap.symm (clear u hgap.symm)
          supply hv hr hu hc (fun _ => clock)
      have below := fun x hx => (old x hx).trans_lt (spike_strict k)
      exact ⟨j,t+1,hj,mj,by omega,
        attain_next seq recog (by omega) mj hit below (by rw [ct]) step⟩
  intro n hn
  obtain ⟨i,m,_,_,_,hr,hc,hv,_,_⟩ := find (n-9) (by omega)
  exact ⟨m,hr,hc.trans (by omega),hv⟩

end OMA.R_oeis_a377903_R1_H2_R1
