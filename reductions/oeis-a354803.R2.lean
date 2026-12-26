import OMAStatements.S_oeis_a354803

-- Reduction oeis-a354803.R2
-- Credit: @MonMothma1ABY

/-!
# A finite coverage test using two consecutive terms of A354803

Scott R. Shannon's sequence, formalized by Sudharsan Rajendiran.
https://oeis.org/A354803

The row bound builds on the first-multiple and width arguments of
mariebks, brennanmceachran and Cameron-Lyons in the project notes.
-- uses note #2531329
-- uses note #2535345
-- uses note #2925731

Until a prime p has a proper multiple in the walk, a missing m below p
bounds visits to every value at least p by 2(m-1). When such a value
sends the next step beyond another prime q with the same property,
the earlier contact with q must have been an outgoing step. This gives
a finite test in prefix_coverage. It allows a composite departure
vertex and does not restrict the maximum of the preceding walk.

H1 is the outstanding dynamical condition. H2 only concerns primes.
-/

namespace OMA.R_oeis_a354803_R2
open OMA.S_oeis_a354803

/-- Along some steps starting at or above a prime p with no proper multiple
so far, the next term passes an interval of relative length 1/d. At least
a 1/d fraction of its primes still have no proper multiple in the prefix.
The starting primes p can be taken arbitrarily large. -/
def H1 : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ B : ℕ, ∃ T p : ℕ, B < p ∧ p.Prime ∧
    (∀ j ≤ T, p ∣ a (j+1) → a (j+1) = p) ∧
    p ≤ a (T+1) ∧ p + p/d ≤ a (T+2) ∧
    ∃ Q : Finset ℕ, ((Finset.Ico p (p + p/d)).filter Nat.Prime).card ≤ d * Q.card ∧
      ∀ q ∈ Q, q.Prime ∧ p ≤ q ∧ q < p + p/d ∧
        ∀ j ≤ T, q ∣ a (j+1) → a (j+1) = q

/-- A standard consequence of the prime number theorem, independent of
the greedy sequence. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    K ≤ ((Finset.Ico n (n + n/d)).filter Nat.Prime).card

-- Credit: @KoaOkano
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/112058
-- List history argument from R1, inlined to avoid new definitions.
theorem x_zero : a 1 = 1 := rfl
theorem x_succ (t : ℕ) : a (t+2) = next (terms t) := rfl

theorem least_next (l : List ℕ) (h : 0 < l.headD 0) :
    IsLeast {m : ℕ | 0 < m ∧ m.Coprime (l.headD 0) ∧ m * l.headD 0 ∉ prods l} (next l) := by
  apply isLeast_csInf
  let B := ((prods l).toFinset).sum id
  obtain ⟨p,hpbig,hp⟩ := Nat.exists_infinite_primes (B+l.headD 0+1)
  refine ⟨p,hp.pos,hp.coprime_iff_not_dvd.2 (fun hd => ?_),fun hm => ?_⟩
  · have := Nat.le_of_dvd h hd
    omega
  · have hb : p*l.headD 0 ≤ B :=
      Finset.single_le_sum_of_canonicallyOrdered (f := id) (List.mem_toFinset.2 hm)
    have := Nat.le_mul_of_pos_right p h
    omega

theorem pos (t : ℕ) : 0 < a (t+1) := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ t ih => exact (least_next (terms t) ih).1.1

theorem step (t : ℕ) :
    IsLeast {m : ℕ | 0 < m ∧ m.Coprime (a (t+1)) ∧ m*a (t+1) ∉ prods (terms t)} (a (t+2)) :=
  least_next (terms t) (pos t)

theorem history_succ (t : ℕ) :
    prods (terms (t+1)) = a (t+2) * a (t+1) :: prods (terms t) := by
  have hn : terms t ≠ [] := by
    intro h
    have q := pos t
    change 0 < (terms t).headD 0 at q
    simp [h] at q
  change prods (next (terms t) :: terms t) = (next (terms t) * (terms t).headD 0) :: _
  cases h : terms t with
  | nil => contradiction
  | cons a rest => rfl

theorem history (t y : ℕ) : y ∈ prods (terms t) ↔ ∃ i < t, a (i+2) * a (i+1) = y := by
  induction t with
  | zero => simp [terms,prods]
  | succ t ih =>
    rw [history_succ,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨i,hi,he⟩)
      · exact ⟨t,by omega,rfl⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Or.inr ⟨i,h,he⟩
      · exact Or.inl he.symm

/-- No adjacent product is repeated. -/
theorem edges_injective : Function.Injective (fun i : ℕ => a (i+2) * a (i+1)) := by
  intro i j h
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((step j).1.2.2 ((history j _).2 ⟨i,lt,h⟩)).elim
  · exact eq
  · exact ((step i).1.2.2 ((history i _).2 ⟨j,gt,h.symm⟩)).elim

section
variable {x : ℕ → ℕ} (start : x 0 = 1) (positive : ∀ i, 0 < x i)
    (unique : Function.Injective (fun i => x (i+1) * x i))
    (greedy : ∀ i v, 0 < v → v.Coprime (x i) → v < x (i+1) →
      ∃ j < i, x (j+1) * x j = v * x i)
    {T m : ℕ} (hm : 1 ≤ m) (missing : ∀ i ≤ T+1, x i ≠ m)

/- A prime which so far has no proper multiple in the walk cannot be skipped
without a previous direct contact. -/
include greedy in
theorem direct {p i : ℕ} (hp : p.Prime)
    (clean : ∀ j ≤ T, p ∣ x j → x j = p) (hi : i ≤ T)
    (hpi : p < x (i+1)) (hne : x i ≠ p) :
    ∃ j < i, (x j = p ∧ x (j+1) = x i) ∨ (x j = x i ∧ x (j+1) = p) := by
  obtain ⟨j,hj,he⟩ := greedy i p hp.pos
    (hp.coprime_iff_not_dvd.mpr fun hd => hne (clean i hi hd)) hpi
  refine ⟨j,hj,?_⟩
  have hd : p ∣ x (j+1) * x j := he.symm ▸ dvd_mul_right p _
  rcases hp.dvd_mul.mp hd with h | h
  · have eq := clean (j+1) (by omega) h
    rw [eq] at he
    exact Or.inr ⟨mul_left_cancel₀ hp.ne_zero he, eq⟩
  · have eq := clean j (by omega) h
    rw [eq, mul_comm] at he
    exact Or.inl ⟨eq,mul_left_cancel₀ hp.ne_zero he⟩

include greedy hm missing in
theorem small_exit {p i : ℕ} (hp : p.Prime) (hmp : m < p)
    (clean : ∀ j ≤ T, p ∣ x j → x j = p) (hi : i ≤ T)
    (hex : x i = p) : x (i+1) < m := by
  by_contra! h
  have hc : m.Coprime (x i) := by
    rw [hex, Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr fun hd => hmp.not_ge (Nat.le_of_dvd hm hd)
  obtain ⟨j,hj,he⟩ := greedy i m hm hc (lt_of_le_of_ne h (missing _ (by omega)).symm)
  rw [hex, mul_comm m] at he
  have hd : p ∣ x (j+1) * x j := he.symm ▸ dvd_mul_right p _
  rcases hp.dvd_mul.mp hd with h | h
  · rw [clean (j+1) (by omega) h] at he
    exact missing j (by omega) (mul_left_cancel₀ hp.ne_zero he)
  · rw [clean j (by omega) h, mul_comm] at he
    exact missing (j+1) (by omega) (mul_left_cancel₀ hp.ne_zero he)

/- Before the first proper multiple of p, all rows that have sent a term
at least p lie among the incoming and outgoing neighbors of p. -/
include positive unique greedy hm missing in
theorem few_rows {p : ℕ} (hp : p.Prime) (hmp : m < p)
    (clean : ∀ j ≤ T, p ∣ x j → x j = p) :
    ∃ S : Finset ℕ, S.card ≤ 2 * (m - 1) ∧
      ∀ i < T, p ≤ x (i+1) → x i ∈ S := by
  classical
  let D := (Finset.range (T+1)).filter (fun i => x i = p)
  have dm : ∀ i ∈ D, i ≤ T ∧ x i = p := by
    intro i hi
    simpa [D, Nat.lt_succ_iff] using hi
  have dc : D.card ≤ m - 1 := by
    have b : D.card ≤ (Finset.Ico 1 m).card := by
      apply Finset.card_le_card_of_injOn (fun i => x (i+1))
      · intro i hi
        obtain ⟨ht,he⟩ := dm i hi
        exact Finset.mem_Ico.mpr ⟨positive _,small_exit greedy hm missing hp hmp clean ht he⟩
      · intro i hi j hj hij
        apply unique
        change x (i+1) * x i = x (j+1) * x j
        rw [(dm i hi).2,(dm j hj).2,show x (i+1) = x (j+1) from hij]
    simpa using b
  refine ⟨(D.image fun i => x (i-1)) ∪ (D.image fun i => x (i+1)),?_,?_⟩
  · exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add (Finset.card_image_le.trans dc) (Finset.card_image_le.trans dc)).trans
        (by rw [two_mul]))
  intro i hi hv
  refine Finset.mem_union.mpr ?_
  have ent : ∀ j < T, x (j+1) = p → x j = x i →
      x i ∈ D.image (fun k => x (k-1)) := by
    intro j hj he hji
    exact Finset.mem_image.mpr ⟨j+1,by simp [D,he]; omega,by simpa using hji⟩
  rcases hv.eq_or_lt with he | hl
  · exact Or.inl (ent i hi he.symm rfl)
  have hne : x i ≠ p := fun h => by
    have := small_exit greedy hm missing hp hmp clean hi.le h
    omega
  obtain ⟨j,hj,he⟩ := direct greedy hp clean hi.le hl hne
  rcases he with ⟨e,f⟩ | ⟨e,f⟩
  · exact Or.inr (Finset.mem_image.mpr ⟨j,by simp [D,e]; omega,f⟩)
  · exact Or.inl (ent j (by omega) f e)

/- Thus any given value at least p has very few visits, even if it is
composite. Charge each visit to the distinct row immediately preceding it. -/
include start positive unique greedy hm missing in
theorem few_visits {p v : ℕ} (hp : p.Prime) (hmp : m < p)
    (clean : ∀ j ≤ T, p ∣ x j → x j = p) (hv : p ≤ v) :
    ((Finset.range (T+1)).filter (fun i => x i = v)).card ≤ 2 * (m - 1) := by
  obtain ⟨S,hS,hmem⟩ := few_rows positive unique greedy hm missing hp hmp clean
  refine le_trans ?_ hS
  apply Finset.card_le_card_of_injOn (fun i => x (i-1))
  · intro i hi
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp ht
    cases i with
    | zero => rw [start] at he; omega
    | succ j => exact hmem j (by omega) (he.symm ▸ hv)
  · intro i hi j hj h
    have ei := (Finset.mem_filter.mp hi).2
    have ej := (Finset.mem_filter.mp hj).2
    have ni : i ≠ 0 := by intro e; rw [e,start] at ei; omega
    have nj : j ≠ 0 := by intro e; rw [e,start] at ej; omega
    have h' : i-1 = j-1 := by
      apply unique
      change x (i-1+1) * x (i-1) = x (j-1+1) * x (j-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.sub_add_cancel (by omega : 1 ≤ j),
        ei, ej, show x (i-1) = x (j-1) from h]
    omega

/- A step starting above one such prime cannot skip many others.
This compares two successive terms, independently of the running maximum. -/
include start positive unique greedy hm missing in
theorem short_jump {p : ℕ} (hp : p.Prime) (hmp : m < p)
    (clean : ∀ j ≤ T, p ∣ x j → x j = p) (hv : p ≤ x T)
    (Q : Finset ℕ)
    (hq : ∀ q ∈ Q, q.Prime ∧ m < q ∧ q < x (T+1) ∧
      ∀ j ≤ T, q ∣ x j → x j = q) :
    Q.card + 1 ≤ 2 * (m - 1) := by
  classical
  let D := (Finset.range (T+1)).filter fun i => x i = x T
  have ds : insert (x (T+1)) Q ⊆ D.image (fun i => x (i+1)) := by
    intro q h
    rcases Finset.mem_insert.mp h with e | h
    · exact Finset.mem_image.mpr ⟨T, by simp [D], e.symm⟩
    obtain ⟨prime,mq,lt,cl⟩ := hq q h
    have ne : x T ≠ q := by
      intro eq
      have := small_exit greedy hm missing prime mq cl le_rfl eq
      omega
    obtain ⟨i,hi,he⟩ := direct greedy prime cl le_rfl lt ne
    rcases he with ⟨e,f⟩ | ⟨e,f⟩
    · have := small_exit greedy hm missing prime mq cl hi.le e
      omega
    exact Finset.mem_image.mpr ⟨i, by simp [D,e]; omega, f⟩
  have hn : x (T+1) ∉ Q := fun h => lt_irrefl _ (hq _ h).2.2.1
  have hc := (Finset.card_le_card ds).trans Finset.card_image_le
  rw [Finset.card_insert_of_notMem hn] at hc
  exact hc.trans (few_visits start positive unique greedy hm missing hp hmp clean hv)

end

/-- Finite certificate. Every m satisfying the bounds is already present
by the end of this very step. No assumption on future terms is needed. -/
theorem prefix_coverage {T m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hmp : m < p)
    (clean : ∀ j ≤ T, p ∣ a (j+1) → a (j+1) = p) (hv : p ≤ a (T+1))
    (Q : Finset ℕ)
    (hq : ∀ q ∈ Q, q.Prime ∧ m < q ∧ q < a (T+2) ∧
      ∀ j ≤ T, q ∣ a (j+1) → a (j+1) = q)
    (hc : 2 * (m-1) ≤ Q.card) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ T+2 ∧ a n = m := by
  by_contra h
  have miss : ∀ j ≤ T+1, a (j+1) ≠ m :=
    fun j hj he => h ⟨j+1,by omega,by omega,he⟩
  have greedy : ∀ i v, 0 < v → v.Coprime (a (i+1)) → v < a (i+2) →
      ∃ j < i, a (j+2) * a (j+1) = v * a (i+1) := by
    intro i v hpos hcop hlt
    apply (history i _).mp
    by_contra hv'
    exact hlt.not_ge ((step i).2 ⟨hpos,hcop,hv'⟩)
  have := short_jump (x := fun j => a (j+1)) x_zero pos edges_injective greedy
    hm miss hp hmp clean hv Q hq
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354803.main := by
  rintro ⟨d, hd, windows⟩ primes m hm
  obtain ⟨N,hN⟩ := primes d hd (d * (2 * (m-1)))
  obtain ⟨T,p,hB,hp,hclean,hv,hy,Q,hsize,hQ⟩ := windows (max N m)
  have hc : 2 * (m-1) ≤ Q.card := by
    exact Nat.le_of_mul_le_mul_left ((hN p (by omega)).trans hsize) hd
  have hq : ∀ q ∈ Q, q.Prime ∧ m < q ∧ q < a (T+2) ∧
      ∀ j ≤ T, q ∣ a (j+1) → a (j+1) = q := by
    intro q h
    obtain ⟨hq,hlo,hhi,hcl⟩ := hQ q h
    exact ⟨hq,by omega,by omega,hcl⟩
  obtain ⟨n,hn,_,he⟩ := prefix_coverage hm hp (by omega) hclean hv Q hq hc
  exact ⟨n,hn,he⟩

end OMA.R_oeis_a354803_R2
