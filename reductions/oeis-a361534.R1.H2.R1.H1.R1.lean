import OMAReductions.R_oeis_a361534_R1_H2_R1

-- Reduction oeis-a361534.R1.H2.R1.H1.R1 of the permutation step.
-- Credit: @GTXFerrari

/-!
# A prime-indexed sufficient condition for the greedy permutation A361534

Desk note 2424087 by @billylubanski suggested looking at the triples
q*k, p*(q-1), p*q with consecutive primes p,q and replacing k by q-3-k.
Here the appearance of the triples is proved from two numerical bounds.
None of the remaining conditions refers to the unknown sequence.

Index the primes starting with P 0 = 31. At stage i write h,p,q,r for
four successive primes beginning at P i. The initial state at term 261
is checked in this file. At a crossing the prime W i divides exactly
one of k and q-1 and is the greatest such prime. The next term is
exceptional. We only need to ensure that W i has a free multiplier
below q. This keeps every prime factor of that term below p.

The terms then alternate between multiples of q and p until p*r is
reached. The term r follows. Next the choices are q,q,r,r in groups,
finishing with q,q. Skip the two used products h*q and p*q. The final
three terms are r*(q-3-k), q*(r-1), q*r, in the required new state.

H1 gives room for each group of terms. H2 asks for enough candidates
to outnumber the earlier exceptional terms. All other used values
belong to the fixed initial table or to explicit ranges of products.
H3 asks for recurrence in a process which only uses primes. All three
bounds are open. The proof establishes sufficiency.
-/

open OMA.S_oeis_a361534 Finset

namespace OMA.R_oeis_a361534_R1_H2_R1_H1_R1

/-- Space for the alternating part before the first skipped product. -/
def H1 : Prop :=
  let P : ℕ → ℕ := fun i : ℕ => Nat.nth Nat.Prime (i+10)
  let K : ℕ → ℕ := fun i : ℕ =>
    Nat.rec (motive := fun _ => ℕ) 27 (fun j k => P (j+2) - 3 - k) i
  ∀ i : ℕ, P (i+3) < 2 * P (i+1) ∧ K i + (P (i+3)-P (i+2)) < P i

/-- For the exceptional prime, more than i distinct candidate multipliers
remain after deleting the initial table and every possible regular term.
The i earlier exceptional terms cannot exhaust these candidates. -/
def H2 : Prop :=
  let P : ℕ → ℕ := fun i : ℕ => Nat.nth Nat.Prime (i+10)
  let K : ℕ → ℕ := fun i : ℕ =>
    Nat.rec (motive := fun _ => ℕ) 27 (fun j k => P (j+2) - 3 - k) i
  let winner := fun p q k : ℕ =>
    ((range p).filter fun t => t.Prime ∧ ¬ (t ∣ k ↔ t ∣ q-1)).sup id
  let W := fun i : ℕ => winner (P (i+1)) (P (i+2)) (K i)
  let L : List ℕ := [1,2,3,6,9,4,12,15,5,8,18,10,20,21,7,25,30,14,28,35,40,42,24,49,
     56,27,33,11,22,36,39,13,16,45,26,52,50,55,65,78,44,66,91,104,77,88,117,130,
     99,110,143,156,60,121,169,182,132,154,195,208,165,176,221,17,234,48,34,51,68,54,85,70,
     102,63,119,32,136,84,153,98,170,105,187,198,204,238,209,19,255,272,38,57,289,306,76,95,
     323,340,46,23,357,374,69,92,391,408,72,115,138,75,58,29,80,90,87,116,100,120,145,174,
     203,112,81,232,261,62,31,290,319,93,124,348,377,155,186,406,435,217,248,464,493,279,310,522,
     551,341,372,580,609,403,434,638,667,465,496,696,725,527,558,754,783,589,620,812,841,651,682,870,
     899,220,713,928,744,957,775,986,806,1015,837,1044,868,1073,37,930,961,74,111,992,1023,148,185,1054,
     1085,222,259,1116,1147,126,296,1178,333,1209,370,1240,407,1271,41,444,481,82,123,518,555,164,205,592,
     629,246,287,666,703,328,369,740,777,410,451,814,851,492,533,888,925,574,615,962,999,656,697,1036,
     1110,738,779,1184,1221,820,861,1258,1295,902,943,1332,1369,984,1025,1406,1443,1066,1107,1480,1517]
  let regular := fun (i x : ℕ) =>
    x ∈ L ∨ ∃ j < i+2, P (j+1) ∣ x ∧ x ≤ P (j+1) * P (j+3)
  ∀ i : ℕ, ∃ U : Finset ℕ, i < U.card ∧
    ∀ u ∈ U, 0 < u ∧ u < P (i+2) ∧ ¬ regular i (W i * u)

/-- Recurrence of the largest prime dividing exactly one of two numbers. -/
def H3 : Prop :=
  let P : ℕ → ℕ := fun i : ℕ => Nat.nth Nat.Prime (i+10)
  let K : ℕ → ℕ := fun i : ℕ =>
    Nat.rec (motive := fun _ => ℕ) 27 (fun j k => P (j+2) - 3 - k) i
  let winner := fun p q k : ℕ =>
    ((range p).filter fun t => t.Prime ∧ ¬ (t ∣ k ↔ t ∣ q-1)).sup id
  let W := fun i : ℕ => winner (P (i+1)) (P (i+2)) (K i)
  ∀ t : ℕ, t.Prime → ∀ N : ℕ, ∃ i ≥ N, W i = t



/- Encode the prime divisors at least p by the unique one visible there.
A signature of zero means that there is no such divisor. -/
section
variable {sig : ℕ → ℕ → ℕ → Prop}
    (hs : ∀ p x r, sig p x r ↔ ∀ t : ℕ, t.Prime → p ≤ t → (t ∣ x ↔ t = r))

include hs in
lemma sig_small {p x : ℕ} (pos : 0 < x) (lt : x < p) : sig p x 0 := by
  rw [hs]
  intro t ht le
  exact iff_of_false (fun d => lt.not_ge (le.trans (Nat.le_of_dvd pos d))) ht.ne_zero

include hs in
lemma sig_mul {p r u : ℕ} (hr : r.Prime) (s : sig p u 0) : sig p (r*u) r := by
  rw [hs]
  intro t ht le
  rw [ht.dvd_mul, (hs _ _ _).mp s t ht le, or_iff_left ht.ne_zero]
  exact (Nat.prime_dvd_prime_iff_eq ht hr)

include hs in
lemma sig_lift {p q x : ℕ} (lt : p < q) (s : sig p x p) : sig q x 0 := by
  rw [hs]
  intro t ht le
  rw [(hs _ _ _).mp s t ht (by omega)]
  exact iff_of_false (by omega) ht.ne_zero

include hs in
lemma avoid {p r x : ℕ} (hp : p.Prime) (s : sig p x r) (ne : p ≠ r) : ¬p ∣ x :=
  fun d => ne (((hs _ _ _).mp s p hp le_rfl).mp d)

include hs in
lemma sig_gap {p q u : ℕ} (hp : p.Prime) (pos : 0 < u) (lt : u < q)
    (gap : ∀ t : ℕ, t.Prime → p < t → q ≤ t) :
    sig p (p*u) p := by
  rw [hs]
  intro t ht le
  rw [ht.dvd_mul,Nat.prime_dvd_prime_iff_eq ht hp]
  exact or_iff_left_of_imp fun d =>
    le_antisymm (le_of_not_gt fun high => lt.not_ge ((gap t ht high).trans (Nat.le_of_dvd pos d))) le

include hs in
lemma sig_between {p q r u : ℕ} (small : r < 2*p) (l : q < u) (h : u < r)
    (gap : ∀ t : ℕ, t.Prime → p ≤ t → t < r → t ≤ q) : sig p u 0 := by
  rw [hs]
  intro t ht le
  refine iff_of_false (fun d => ?_) ht.ne_zero
  have lo := Nat.le_of_dvd (show 0 < u by omega) d
  have hi := gap t ht le (by omega)
  obtain ⟨b,e⟩ := d
  have : 2 ≤ b := by
    by_contra! hb
    interval_cases b <;> simp at e <;> omega
  have := Nat.mul_le_mul_left t this
  omega

lemma rotate {p x y z : ℕ} (h : IsChosenPrime x y z p) : IsChosenPrime y z x p := by
  have eq (t : ℕ) : divisibilityCount y z x t = divisibilityCount x y z t := by
    unfold divisibilityCount
    omega
  simpa only [IsChosenPrime,eq] using h

include hs in
lemma single {p q x y z : ℕ} (hp : p.Prime) (ne : p ≠ q)
    (sx : sig p x p) (sy : sig p y q) (sz : sig p z q) : IsChosenPrime x y z p := by
  have one : divisibilityCount x y z p = 1 := by
    simp only [divisibilityCount, (hs _ _ _).mp sx p hp le_rfl,
      (hs _ _ _).mp sy p hp le_rfl, (hs _ _ _).mp sz p hp le_rfl]
    simp [ne]
  refine ⟨hp,by omega,?_⟩
  intro t ht pos
  by_cases le : t ≤ p
  · omega
  have ex := (hs _ _ _).mp sx t ht (by omega)
  have ey := (hs _ _ _).mp sy t ht (by omega)
  have ez := (hs _ _ _).mp sz t ht (by omega)
  have h : t ≠ p := by omega
  left
  rw [one]
  unfold divisibilityCount at pos ⊢
  simp only [ex,ey,ez,h,if_false] at pos ⊢
  by_cases e : t=q <;> simp [e] at pos ⊢

include hs in
lemma after_cross {p q k y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) (sy : sig p y 0) (sk : sig p (q*k) q) :
    IsChosenPrime (p*q) y (q*k) p := by
  have one : divisibilityCount (p*q) y (q*k) p = 1 := by
    simp [divisibilityCount, (hs _ _ _).mp sy p hp le_rfl,
      (hs _ _ _).mp sk p hp le_rfl,hp.ne_zero,pq.ne]
  refine ⟨hp,by omega,?_⟩
  intro t ht pos
  by_cases le : t ≤ p
  · omega
  have ey := (hs _ _ _).mp sy t ht (by omega)
  have ez := (hs _ _ _).mp sk t ht (by omega)
  have h : t ≠ p := by omega
  left
  rw [one]
  unfold divisibilityCount at pos ⊢
  simp only [ey,ez,ht.dvd_mul,Nat.prime_dvd_prime_iff_eq ht hp,
    Nat.prime_dvd_prime_iff_eq ht hq, ht.ne_zero,h,false_or,if_false] at pos ⊢
  by_cases e : t=q <;> simp [e] at pos ⊢

end


lemma unique {x y z p q : ℕ} (h : IsChosenPrime x y z p) (k : IsChosenPrime x y z q) : p=q := by
  have e := h.2.2 q k.1 k.2.1
  have f := k.2.2 p h.1 h.2.1
  omega

section
variable {a : ℕ → ℕ} {col : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hc : ∀ n p u v w, col n p u v w ↔ ∀ t : ℕ, 0 < t →
      ((∃ i < n+3, a i = p*t) ↔ t ≤ u ∨ t=v ∨ t=w))
    (rec : ∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3)))

include rec in
lemma take_min {n p : ℕ} (h : IsChosenPrime (a n) (a (n+1)) (a (n+2)) p) :
    IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n+3, a j ≠ v} (a (n+3)) := by
  obtain ⟨q,hq,m⟩ := rec n
  rw [unique h hq]
  exact m

include hc in
lemma rewrite_col {n p u v w l v' w' : ℕ} (base : col n p u v w)
    (eq : ∀ t : ℕ, 0 < t → (t ≤ u ∨ t=v ∨ t=w ↔ t ≤ l ∨ t=v' ∨ t=w')) :
    col n p l v' w' := by
  rw [hc]
  intro t ht
  exact ((hc _ _ _ _ _).mp base t ht).trans (eq t ht)

include hc in
lemma append_col {n p u v w l v' w' : ℕ} (base : col n p u v w)
    (eq : ∀ t : ℕ, 0 < t →
      ((t ≤ u ∨ t=v ∨ t=w) ∨ a (n+3) = p*t ↔ t ≤ l ∨ t=v' ∨ t=w')) :
    col (n+1) p l v' w' := by
  rw [hc]
  intro t ht
  rw [← eq t ht, ← (hc _ _ _ _ _).mp base t ht]
  constructor
  · rintro ⟨i,hi,e⟩
    by_cases j : i < n+3
    · exact Or.inl ⟨i,j,e⟩
    · right; rwa [show n+3=i by omega]
  · rintro (⟨i,h,e⟩ | e)
    · exact ⟨i,by omega,e⟩
    · exact ⟨n+3,by omega,e⟩

include hc in
lemma keep_col {n p u v w : ℕ} (base : col n p u v w) (d : ¬p ∣ a (n+3)) :
    col (n+1) p u v w := by
  apply append_col hc base
  intro t _
  exact or_iff_left (fun eq => d ⟨t,eq⟩)

include hc rec in
lemma advance {n p u v w : ℕ} (base : col n p u v w)
    (h : IsChosenPrime (a n) (a (n+1)) (a (n+2)) p)
    (nv : u+1 ≠ v) (nw : u+1 ≠ w) :
    a (n+3) = p*(u+1) ∧ col (n+1) p (u+1) v w := by
  have least := take_min rec h
  obtain ⟨t,e⟩ := least.1.2.1
  have pos : 0 < t := Nat.pos_of_ne_zero (by
    intro z
    have g := least.1.1
    rw [e,z,mul_zero] at g
    omega)
  have lt : u < t := by
    by_contra! ut
    obtain ⟨j,hj,ej⟩ := ((hc _ _ _ _ _).mp base t pos).mpr (.inl ut)
    exact least.1.2.2 j hj (ej.trans e.symm)
  have bound : a (n+3) ≤ p*(u+1) := by
    refine least.2 ⟨Nat.mul_pos h.1.pos (by omega),dvd_mul_right _ _,?_⟩
    intro j hj eq
    have := ((hc _ _ _ _ _).mp base (u+1) (by omega)).mp ⟨j,hj,eq⟩
    omega
  rw [e] at bound
  have eq : a (n+3) = p*(u+1) := by
    have := Nat.le_of_mul_le_mul_left bound h.1.pos
    rwa [show u+1=t by omega]
  refine ⟨eq,append_col hc base ?_⟩
  intro x _
  rw [eq, Nat.mul_right_inj h.1.ne_zero]
  omega
end


lemma pass {a : ℕ → ℕ} {T : ℕ → Prop} {n : ℕ} (h : ∀ i < n+3, T (a i))
    (next : T (a (n+3))) : ∀ i < n+1+3, T (a i) := by
  intro i hi
  by_cases lt : i < n+3
  · exact h i lt
  rwa [show i=n+3 by omega]


section
variable {a : ℕ → ℕ} {col : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hc : ∀ n p u v w, col n p u v w ↔ ∀ t : ℕ, 0 < t →
      ((∃ i < n+3, a i = p*t) ↔ t ≤ u ∨ t=v ∨ t=w))
    (rec : ∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3)))
variable {sig : ℕ → ℕ → ℕ → Prop}
    (hs : ∀ p x r, sig p x r ↔ ∀ t : ℕ, t.Prime → p ≤ t → (t ∣ x ↔ t = r))

include hs in
lemma move_up {j k x p : ℕ} (lo : j ≤ k) (lt : p < k)
    (s : sig j x p) : sig k x 0 := by
  rw [hs]
  intro t ht le
  rw [(hs _ _ _).mp s t ht (by omega)]
  exact iff_of_false (by omega) ht.ne_zero

include hs in
lemma mark_up {j k x p : ℕ} (lo : j ≤ k) (s : sig j x p) : sig k x p := by
  rw [hs]
  exact fun t ht le => (hs _ _ _).mp s t ht (lo.trans le)

/- Starting immediately after the exceptional choice, take q once,
then p once, until the first occurrence of p*r. -/
include hc rec hs in
lemma alternate {h p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hh : h < p)
    (pq : p < q) (qr : q < r) (short : r < 2*p)
    (gap : ∀ t : ℕ, t.Prime → p ≤ t → t < r → t ≤ q)
    {T : ℕ → Prop} (allow_p : ∀ j, q < j → j ≤ r → T (p*j))
    (allow_q : ∀ j, 0 < j → j < h → T (q*j))
    (d n u v : ℕ) (hd : 0 < d) (total : v+d = r) (lv : q ≤ v) (fit : u+d < h)
    (cp : col n p v 0 0) (cq : col n q u h p) (low : sig q (a (n+2)) 0)
    (start : IsChosenPrime (a n) (a (n+1)) (a (n+2)) q)
    (next : IsChosenPrime (a (n+1)) (a (n+2)) (q*(u+1)) p)
    (ok : ∀ i < n+3, T (a i)) :
    ∃ m ≥ n, sig r (a m) 0 ∧ a (m+1)=q*(u+d) ∧ a (m+2)=p*r ∧
      col m q (u+d) h p ∧ ∀ i < m+3, T (a i) := by
  induction d generalizing n u v with
  | zero => omega
  | succ d ih =>
    obtain ⟨e1,cq'⟩ := advance hc rec cq start (by omega) (by omega)
    have sq : sig p (q*(u+1)) q :=
      sig_mul hs hq (sig_small hs (by omega) (by omega))
    have cp' := keep_col hc cp (by rw [e1]; exact avoid hs hp sq pq.ne)
    rw [← e1] at next
    obtain ⟨e2,cp''⟩ := advance hc rec cp' next (by omega) (by omega)
    have reject : ¬q ∣ p*(v+1) := by
      intro hx
      rcases hq.dvd_mul.mp hx with e|⟨b,e⟩
      · have := Nat.le_of_dvd hp.pos e
        omega
      · have : 2 ≤ b := by
          by_contra! hb
          interval_cases b <;> simp at e
          omega
        have := Nat.mul_le_mul_left q this
        omega
    have cq'' := keep_col hc cq' (by rw [e2];exact reject)
    have ok' := pass ok (by rw [e1];exact allow_q _ (by omega) (by omega))
    have ok'' := pass ok' (by rw [e2];exact allow_p _ (by omega) (by omega))
    by_cases last : d=0
    · subst d
      refine ⟨n+2,by omega,move_up hs qr.le (by omega) low,e1,?_,cq'',ok''⟩
      rw [← total]
      exact e2
    have sp : sig p (p*(v+1)) p :=
      sig_mul hs hp (sig_between hs short (by omega) (by omega) gap)
    have first : IsChosenPrime (a (n+2)) (a (n+3)) (a (n+4)) q := by
      rw [e1,show a (n+4) = p*(v+1) from e2]
      exact rotate (rotate (single hs hq hq.ne_zero (mark_up hs pq.le sq)
        (sig_lift hs pq sp) low))
    have second : IsChosenPrime (a (n+3)) (a (n+4)) (q*(u+1+1)) p := by
      rw [e1,show a (n+4) = p*(v+1) from e2]
      exact rotate (rotate (single hs hp pq.ne sp
        (sig_mul hs hq (sig_small hs (by omega) (by omega))) sq))
    obtain ⟨m,ml,sm,em,fm,cm,om⟩ :=
      ih (n+2) (u+1) (v+1) (by omega) (by omega) (by omega) (by omega)
        cp'' cq'' (by rw [show a (n+2+2) = p*(v+1) from e2]; exact sig_lift hs pq sp)
        first second ok''
    rw [show u+d.succ = u+1+d by omega]
    exact ⟨m,by omega,sm,em,fm,cm,om⟩
end


section
variable {a : ℕ → ℕ} {col : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hc : ∀ n p u v w, col n p u v w ↔ ∀ t : ℕ, 0 < t →
      ((∃ i < n+3, a i = p*t) ↔ t ≤ u ∨ t=v ∨ t=w))
    (rec : ∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3)))

/- When q first appeared, h*q was already taken. The crossing that
starts this block also uses p*q. Skip both without appending a term. -/
include hc rec in
lemma skip_two {n h p q v d r : ℕ} (hp : h < p) (pq : p < q) (qr : q < r)
    (base : col n q v h p) (count :
      v + (if v<h then 1 else 0) + (if v<p then 1 else 0) + (d+1) = r)
    (win : IsChosenPrime (a n) (a (n+1)) (a (n+2)) q) :
    ∃ x, 0 < x ∧ x+(if x<h then 1 else 0)+(if x<p then 1 else 0)+d = r ∧
      (d=0 → x=r) ∧ (d=1 → x=r-1) ∧ a (n+3)=q*x ∧ col (n+1) q x h p := by
  have case_of (w : ℕ) (equiv : ∀ t : ℕ, 0 < t →
      (t ≤ v ∨ t=h ∨ t=p ↔ t ≤ w ∨ t=h ∨ t=p))
      (ne1 : w+1 ≠ h) (ne2 : w+1 ≠ p)
      (size : w+1+(if w+1<h then 1 else 0)+(if w+1<p then 1 else 0)+d = r) :
      a (n+3) = q*(w+1) ∧ col (n+1) q (w+1) h p ∧
      (d=0 → w+1=r) ∧ (d=1 → w+1=r-1) := by
    obtain ⟨term,cn⟩ := advance hc rec (rewrite_col hc base equiv) win ne1 ne2
    exact ⟨term,cn,by split_ifs at size <;> omega,by split_ifs at size <;> omega⟩
  let w := if v+1=h then (if h+1=p then p else h) else if v+1=p then p else v
  have equiv : ∀ t : ℕ, 0 < t → (t ≤ v ∨ t=h ∨ t=p ↔ t ≤ w ∨ t=h ∨ t=p) := by
    intro t ht
    unfold w
    split_ifs <;> omega
  have ne1 : w+1 ≠ h := by unfold w; split_ifs <;> omega
  have ne2 : w+1 ≠ p := by unfold w; split_ifs <;> omega
  have size : w+1+(if w+1<h then 1 else 0)+(if w+1<p then 1 else 0)+d = r := by
    unfold w
    split_ifs at count ⊢ <;> omega
  obtain ⟨term,cn,z,o⟩ := case_of w equiv ne1 ne2 size
  exact ⟨w+1,by omega,size,z,o,term,cn⟩
end


section
variable {a : ℕ → ℕ} {col : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hc : ∀ n p u v w, col n p u v w ↔ ∀ t : ℕ, 0 < t →
      ((∃ i < n+3, a i = p*t) ↔ t ≤ u ∨ t=v ∨ t=w))
    (rec : ∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3)))
variable {sig : ℕ → ℕ → ℕ → Prop}
    (hs : ∀ p x r, sig p x r ↔ ∀ t : ℕ, t.Prime → p ≤ t → (t ∣ x ↔ t = r))

/- Each group contributes two q terms. Unless this is the last pair it
also contributes two r terms. The last q term is the product q*r. -/
set_option maxHeartbeats 1400000 in
include hc rec hs in
lemma pairs {h p q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hh : h < p)
    (pq : p < q) (qr : q < r) (gap : ∀ t : ℕ, t.Prime → q < t → r ≤ t)
    {T : ℕ → Prop} (allow_q : ∀ j, 0 < j → j ≤ r → T (q*j))
    (allow_r : ∀ j, 0 < j → j < p → T (r*j))
    (b n u v : ℕ) (pos : 0 < v) (fit : v+2*b < p)
    (count : u+(if u<h then 1 else 0)+(if u<p then 1 else 0)+(2*b+1+1) = r)
    (cq : col n q u h p) (cr : col n r v p 0)
    (sx : sig q (a n) q) (sy : sig q (a (n+1)) r) (z : a (n+2)=r*v)
    (ok : ∀ i < n+3, T (a i)) :
    ∃ m ≥ n, a m=r*(v+2*b) ∧ a (m+1)=q*(r-1) ∧ a (m+2)=q*r ∧
      col m q r 0 0 ∧ col m r (v+2*b) p q ∧ ∀ i < m+3, T (a i) := by
  induction b generalizing n u v
  all_goals
    have sz : sig q (a (n+2)) r := by
      rw [z]
      exact sig_mul hs hr (sig_small hs pos (by omega))
    obtain ⟨x,lx,cx,zerox,lastx,ex,cq1⟩ :=
      skip_two hc rec hh pq qr cq count (single hs hq qr.ne sx sy sz)
    have xr : x < r := by omega
    have mx := sig_gap hs hq lx xr gap
    have nq : sig r (a (n+3)) 0 := by rw [ex];exact sig_lift hs qr mx
    have cr1 := keep_col hc cr (avoid hs hr nq hr.ne_zero)
    have ok1 := pass ok (by rw [ex];exact allow_q _ lx xr.le)
    have nx : sig q (a (n+3)) q := by rw [ex];exact mx
    obtain ⟨y,ly,cy,lasty,oney,ey,cq2⟩ :=
      skip_two hc rec hh pq qr cq1 cx (rotate (single hs hq qr.ne nx sy sz))
    have ok2 := pass ok1 (by rw [ey];exact allow_q _ ly (by omega))

  case zero =>
    have ex' : x=r-1 := lastx rfl
    have ey' : y=r := lasty rfl
    rw [ex'] at ex
    rw [ey'] at ey cq2
    refine ⟨n+2,by omega,?_,ex,ey,?_,?_,ok2⟩
    · simpa using z
    · exact rewrite_col hc cq2 (fun t ht => by omega)
    · simp only [mul_zero,add_zero]
      refine append_col hc cr1 ?_
      intro t ht
      rw [ey,show q*r=r*q by ring,Nat.mul_right_inj hr.ne_zero]
      omega
  case succ b ih =>
    have yr : y < r := by omega
    have ny : sig q (a (n+4)) q := by
      rw [show a (n+4)=q*y from ey]
      exact sig_gap hs hq ly yr gap
    have y0 := sig_lift hs qr ny
    have cr2 := keep_col hc cr1 (avoid hs hr y0 hr.ne_zero)
    have x0 := sig_lift hs qr nx
    have zr := mark_up hs qr.le sz
    obtain ⟨ep,cr3⟩ := advance hc rec cr2
      (single hs hr hr.ne_zero zr x0 y0) (by omega) (by omega)
    have sr : sig q (a (n+5)) r := by
      rw [show a (n+5)=r*(v+1) from ep]
      exact sig_mul hs hr (sig_small hs (by omega) (by omega))
    have cq3 := keep_col hc cq2 (avoid hs hq sr qr.ne)
    have ok3 := pass ok2 (by rw [ep];exact allow_r _ (by omega) (by omega))
    obtain ⟨el,cr4⟩ := advance hc rec cr3
      (rotate (single hs hr hr.ne_zero (mark_up hs qr.le sr) x0 y0))
        (by omega) (by omega)
    have sl : sig q (a (n+6)) r := by
      rw [show a (n+6)=r*(v+1+1) from el]
      exact sig_mul hs hr (sig_small hs (by omega) (by omega))
    have cq4 := keep_col hc cq3 (avoid hs hq sl qr.ne)
    have ok4 := pass ok3 (by rw [el];exact allow_r _ (by omega) (by omega))
    have rem : y+(if y<h then 1 else 0)+(if y<p then 1 else 0)+(2*b+1+1) = r :=
      by omega
    obtain ⟨m,ml,sm,em,fm,cm,dm,om⟩ :=
      ih (n+4) y (v+1+1) (by omega) (by omega) rem cq4 cr4 ny sr el ok4
    rw [show v+2*b.succ=v+1+1+2*b by omega]
    exact ⟨m,by omega,sm,em,fm,cm,dm,om⟩
end


/- At q*k, p*(q-1), p*q the competing primes p,q both occur at
least twice. Among the smaller primes we need just the greatest
one dividing exactly one of k and q-1. -/
lemma crossing {p q k s : ℕ} (hp : p.Prime) (hq : q.Prime) (bp : 2 < p)
    (pq : p < q) (short : q < 2*p) (small : k < p) (odd : Odd k)
    (eq : s = ((range p).filter (fun t => t.Prime ∧ ¬ (t ∣ k ↔ t ∣ q-1))).sup id) :
    s < p ∧ IsChosenPrime (q*k) (p*(q-1)) (p*q) s := by
  let X := (range p).filter (fun t => t.Prime ∧ ¬ (t ∣ k ↔ t ∣ q-1))
  obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := odd
  have ne : X.Nonempty := ⟨2,mem_filter.mpr ⟨mem_range.mpr bp,Nat.prime_two,by omega⟩⟩
  have mem : s ∈ X := by
    obtain ⟨u,hu,e⟩ := X.exists_mem_eq_sup ne id
    have : s=u := eq.trans e
    exact this.symm ▸ hu
  obtain ⟨ls,sp,ds⟩ := mem_filter.mp mem
  have count (t : ℕ) (ht : t.Prime) (np : t ≠ p) (nq : t ≠ q) :
      divisibilityCount (q*k) (p*(q-1)) (p*q) t = 1 ↔ ¬ (t ∣ k ↔ t ∣ q-1) := by
    simp only [divisibilityCount,ht.dvd_mul,Nat.prime_dvd_prime_iff_eq ht hp,
      Nat.prime_dvd_prime_iff_eq ht hq,np,nq,false_or,if_false,add_zero]
    by_cases u : t ∣ k <;> by_cases v : t ∣ q-1 <;> simp [u,v]
  have lt := mem_range.mp ls
  have once := (count s sp lt.ne (lt.trans pq).ne).mpr ds
  refine ⟨lt,sp,by omega,?_⟩
  intro t ht pos
  by_cases higher : 1 < divisibilityCount (q*k) (p*(q-1)) (p*q) t
  · left;omega
  have hit : divisibilityCount (q*k) (p*(q-1)) (p*q) t = 1 := by omega
  have np : t ≠ p := by
    rintro rfl
    simp [divisibilityCount] at hit
  have nq : t ≠ q := by
    rintro rfl
    simp [divisibilityCount] at hit
  have d := (count t ht np nq).mp hit
  have low : t < p := by
    by_contra! ge
    have dk : ¬ t ∣ k := fun f => small.not_ge (ge.trans (Nat.le_of_dvd (by omega) f))
    have di : ¬ t ∣ i := fun f => (show i < p by omega).not_ge (ge.trans (Nat.le_of_dvd (by omega) f))
    have d2 : ¬ t ∣ 2 := by intro f; have := Nat.le_of_dvd (by decide : 0 < 2) f; omega
    rw [show q-1=2*i by omega,ht.dvd_mul] at d
    exact d (iff_of_false dk (not_or.mpr ⟨d2,di⟩))
  have tv : t ∈ X := mem_filter.mpr ⟨mem_range.mpr low,ht,d⟩
  exact Or.inr ⟨once.trans hit.symm,eq.symm ▸ (le_sup (f:=id) tv)⟩


section
variable {a : ℕ → ℕ} {col : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hc : ∀ n p u v w, col n p u v w ↔ ∀ t : ℕ, 0 < t →
      ((∃ i < n+3, a i = p*t) ↔ t ≤ u ∨ t=v ∨ t=w))
    (rec : ∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3)))
variable {sig : ℕ → ℕ → ℕ → Prop}
    (hs : ∀ p x r, sig p x r ↔ ∀ t : ℕ, t.Prime → p ≤ t → (t ∣ x ↔ t = r))

include hc rec hs in
lemma pivot_term {n s p q : ℕ} (hp : p.Prime) (lt : s < p)
    (gap : ∀ t : ℕ, t.Prime → p < t → q ≤ t)
    (cp : col n p q 0 0) (win : IsChosenPrime (a n) (a (n+1)) (a (n+2)) s)
    (spare : ∃ u : ℕ, 0 < u ∧ u < q ∧ ∀ j < n+3, a j ≠ s*u) :
    sig p (a (n+3)) 0 := by
  have least := take_min rec win
  obtain ⟨u,up,uq,miss⟩ := spare
  have pos := least.1.1
  have bound : a (n+3) ≤ s*u := least.2
    ⟨Nat.mul_pos win.1.pos up,dvd_mul_right s u,miss⟩
  rw [hs]
  intro t ht le
  refine iff_of_false (fun dv => ?_) ht.ne_zero
  rcases eq_or_lt_of_le le with rfl|high
  · obtain ⟨k,e⟩ := dv
    have low : 0 < k := by by_contra! h; rw [e,show k=0 by omega,mul_zero] at pos;omega
    have lim : k ≤ q := Nat.le_of_mul_le_mul_left
      (by rw [← e];exact bound.trans (Nat.mul_le_mul lt.le uq.le)) hp.pos
    obtain ⟨j,hj,ej⟩ := ((hc _ _ _ _ _).mp cp k low).mpr (.inl lim)
    exact least.1.2.2 j hj (ej.trans e.symm)
  · obtain ⟨k,e⟩ := least.1.2.1
    have kt : 0 < k := by by_contra! h;rw [e,show k=0 by omega,mul_zero] at pos;omega
    have lim := Nat.le_of_mul_le_mul_left (e.ge.trans bound) win.1.pos
    rw [e] at dv
    rcases ht.dvd_mul.mp dv with f | f
    · exact (lt.trans high).not_ge (Nat.le_of_dvd win.1.pos f)
    · exact (lim.trans_lt uq).not_ge ((gap t ht high).trans (Nat.le_of_dvd kt f))
end


/- The finite input uses no assumption about the long-run behavior.
The lists of proposed factors are witnesses checked by the kernel. -/
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
lemma seed_data :
    let L : List ℕ := [1,2,3,6,9,4,12,15,5,8,18,10,20,21,7,25,30,14,28,35,40,42,24,49,
     56,27,33,11,22,36,39,13,16,45,26,52,50,55,65,78,44,66,91,104,77,88,117,130,
     99,110,143,156,60,121,169,182,132,154,195,208,165,176,221,17,234,48,34,51,68,54,85,70,
     102,63,119,32,136,84,153,98,170,105,187,198,204,238,209,19,255,272,38,57,289,306,76,95,
     323,340,46,23,357,374,69,92,391,408,72,115,138,75,58,29,80,90,87,116,100,120,145,174,
     203,112,81,232,261,62,31,290,319,93,124,348,377,155,186,406,435,217,248,464,493,279,310,522,
     551,341,372,580,609,403,434,638,667,465,496,696,725,527,558,754,783,589,620,812,841,651,682,870,
     899,220,713,928,744,957,775,986,806,1015,837,1044,868,1073,37,930,961,74,111,992,1023,148,185,1054,
     1085,222,259,1116,1147,126,296,1178,333,1209,370,1240,407,1271,41,444,481,82,123,518,555,164,205,592,
     629,246,287,666,703,328,369,740,777,410,451,814,851,492,533,888,925,574,615,962,999,656,697,1036,
     1110,738,779,1184,1221,820,861,1258,1295,902,943,1332,1369,984,1025,1406,1443,1066,1107,1480,1517]
    L.length=261 ∧ L.getD 0 0=1 ∧ L.getD 1 0=2 ∧ L.getD 2 0=3 ∧
    L.getD 258 0=41*27 ∧ L.getD 259 0=37*(41-1) ∧ L.getD 260 0=37*41 ∧
    (∀ n < 261, L.getD n 0 ≤ 1517 ∧ L.getD n 0 ∣ (Nat.factorial 41)^2) ∧
    (∀ t < 42, 0 < t → (37*t ∈ L ↔ t ≤ 41)) ∧
    (∀ t < 42, 0 < t → (41*t ∈ L ↔ t ≤ 27 ∨ t=31 ∨ t=37)) ∧
    ∀ i < 258, ∃ p k : ℕ,
      let C := divisibilityCount (L.getD i 0) (L.getD (i+1) 0) (L.getD (i+2) 0)
      p.Prime ∧ 0 < C p ∧
      (∀ s < 42, s.Prime → 0 < C s → C p < C s ∨ (C p=C s ∧ s ≤ p)) ∧
      0 < k ∧ L.getD (i+3) 0 = p*k ∧ p*k ∉ L.take (i+3) ∧
      ∀ j < k, 0 < j → p*j ∈ L.take (i+3) := by
  intro L
  let P : List ℕ := [3,3,2,3,3,5,2,3,5,5,3,7,5,5,7,7,5,5,7,3,7,7,3,3,
     11,11,3,3,13,2,3,13,13,5,5,13,13,11,11,13,13,11,11,13,13,11,11,13,
     13,5,11,13,13,11,11,13,13,11,11,13,17,13,3,17,17,17,3,17,5,17,7,17,
     2,17,7,17,7,17,7,17,11,17,17,11,19,17,17,19,19,17,17,19,19,17,17,2,
     23,17,17,23,23,17,17,3,23,23,5,2,29,5,5,29,29,5,5,29,29,29,7,3,
     29,29,2,31,29,29,31,31,29,29,31,31,29,29,31,31,29,29,31,31,29,29,31,31,
     29,29,31,31,29,29,31,31,29,29,31,31,29,29,31,31,29,29,31,31,29,29,11,31,
     29,31,29,31,29,31,29,31,29,31,29,37,31,31,37,37,31,31,37,37,31,31,37,37,
     31,31,7,37,31,37,31,37,31,37,31,41,37,37,41,41,37,37,41,41,37,37,41,41,
     37,37,41,41,37,37,41,41,37,37,41,41,37,37,41,41,37,37,41,41,37,37,41,41,
     37,37,41,41,37,37,41,41,37,37,41,41,37,37,41,41,37,37]
  let K : List ℕ := [2,3,2,4,5,1,4,6,2,4,7,1,5,6,2,4,7,8,6,8,7,8,9,11,
     1,2,12,13,1,8,15,2,4,10,11,5,6,4,6,7,8,7,8,9,10,9,10,11,
     12,12,11,13,14,12,14,15,16,15,16,17,1,18,16,2,3,4,18,5,14,6,9,7,
     16,8,12,9,14,10,15,11,18,12,14,19,1,15,16,2,3,17,18,4,5,19,20,23,
     1,21,22,3,4,23,24,24,5,6,15,29,1,16,18,3,4,20,24,5,6,7,16,27,
     8,9,31,1,10,11,3,4,12,13,5,6,14,15,7,8,16,17,9,10,18,19,11,12,
     20,21,13,14,22,23,15,16,24,25,17,18,26,27,19,20,28,29,21,22,30,31,20,23,
     32,24,33,25,34,26,35,27,36,28,37,1,30,31,2,3,32,33,4,5,34,35,6,7,
     36,37,18,8,38,9,39,10,40,11,41,1,12,13,2,3,14,15,4,5,16,17,6,7,
     18,19,8,9,20,21,10,11,22,23,12,13,24,25,14,15,26,27,16,17,28,30,18,19,
     32,33,20,21,34,35,22,23,36,37,24,25,38,39,26,27,40,41]
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_⟩
  have rows : ∀ i < 258,
      let C := divisibilityCount (L.getD i 0) (L.getD (i+1) 0) (L.getD (i+2) 0)
      let p := P.getD i 0
      let k := K.getD i 0
      p.Prime ∧ 0 < C p ∧
      (∀ s < 42, s.Prime → 0 < C s → C p < C s ∨ (C p=C s ∧ s ≤ p)) ∧
      0 < k ∧ L.getD (i+3) 0 = p*k ∧ p*k ∉ L.take (i+3) ∧
      ∀ j < k, 0 < j → p*j ∈ L.take (i+3) := by
    unfold divisibilityCount
    decide +kernel
  exact fun i hi => ⟨P.getD i 0,K.getD i 0,rows i hi⟩



section
variable {a : ℕ → ℕ} (h0 : a 0 = 1) (h1 : a 1 = 2) (h2 : a 2 = 3)
  (rec : ∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3)))

include h0 h1 h2 rec in
lemma positive (j : ℕ) : 0 < a j := by
  by_cases l : j < 3
  · interval_cases j <;> simp [h0,h1,h2]
  obtain ⟨p,_,s⟩ := rec (j-3)
  rw [Nat.sub_add_cancel (by omega : 3 ≤ j)] at s
  exact s.1.1

include h0 h1 h2 rec in
lemma injective : Function.Injective a := by
  have fresh (i j : ℕ) (lt : i < j) : a i ≠ a j := by
    by_cases l : j < 3
    · interval_cases j <;> interval_cases i <;> norm_num [h0,h1,h2]
    obtain ⟨p,_,s⟩ := rec (j-3)
    rw [Nat.sub_add_cancel (by omega : 3 ≤ j)] at s
    exact s.1.2.2 i lt
  intro i j h
  exact (lt_trichotomy i j).elim (fun e => (fresh i j e h).elim)
    (fun e => e.elim id (fun e => (fresh j i e h.symm).elim))

end

lemma present {x y z p : ℕ} :
    0 < divisibilityCount x y z p ↔ p ∣ x ∨ p ∣ y ∨ p ∣ z := by
  unfold divisibilityCount
  split_ifs <;> simp_all



section
variable {a : ℕ → ℕ} {col : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hc : ∀ n p u v w, col n p u v w ↔ ∀ t : ℕ, 0 < t →
      ((∃ i < n+3, a i = p*t) ↔ t ≤ u ∨ t=v ∨ t=w))
    (rec : ∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
include hc rec in
lemma initial (h0 : a 0 = 1) (h1 : a 1 = 2) (h2 : a 2 = 3) :
    let L : List ℕ := [1,2,3,6,9,4,12,15,5,8,18,10,20,21,7,25,30,14,28,35,40,42,24,49,
     56,27,33,11,22,36,39,13,16,45,26,52,50,55,65,78,44,66,91,104,77,88,117,130,
     99,110,143,156,60,121,169,182,132,154,195,208,165,176,221,17,234,48,34,51,68,54,85,70,
     102,63,119,32,136,84,153,98,170,105,187,198,204,238,209,19,255,272,38,57,289,306,76,95,
     323,340,46,23,357,374,69,92,391,408,72,115,138,75,58,29,80,90,87,116,100,120,145,174,
     203,112,81,232,261,62,31,290,319,93,124,348,377,155,186,406,435,217,248,464,493,279,310,522,
     551,341,372,580,609,403,434,638,667,465,496,696,725,527,558,754,783,589,620,812,841,651,682,870,
     899,220,713,928,744,957,775,986,806,1015,837,1044,868,1073,37,930,961,74,111,992,1023,148,185,1054,
     1085,222,259,1116,1147,126,296,1178,333,1209,370,1240,407,1271,41,444,481,82,123,518,555,164,205,592,
     629,246,287,666,703,328,369,740,777,410,451,814,851,492,533,888,925,574,615,962,999,656,697,1036,
     1110,738,779,1184,1221,820,861,1258,1295,902,943,1332,1369,984,1025,1406,1443,1066,1107,1480,1517]
    a 258=41*27 ∧ a 259=37*(41-1) ∧ a 260=37*41 ∧
    col 258 37 41 0 0 ∧ col 258 41 27 31 37 ∧
    ∀ i < 261, a i ∈ L ∧ ∀ t : ℕ, t.Prime → t ∣ a i → t ≤ 41 := by
  intro L
  have data :
    L.length=261 ∧ L.getD 0 0=1 ∧ L.getD 1 0=2 ∧ L.getD 2 0=3 ∧
    L.getD 258 0=41*27 ∧ L.getD 259 0=37*(41-1) ∧ L.getD 260 0=37*41 ∧
    (∀ n < 261, L.getD n 0 ≤ 1517 ∧ L.getD n 0 ∣ (Nat.factorial 41)^2) ∧
    (∀ t < 42, 0 < t → (37*t ∈ L ↔ t ≤ 41)) ∧
    (∀ t < 42, 0 < t → (41*t ∈ L ↔ t ≤ 27 ∨ t=31 ∨ t=37)) ∧
    ∀ i < 258, ∃ p k : ℕ,
      let C := divisibilityCount (L.getD i 0) (L.getD (i+1) 0) (L.getD (i+2) 0)
      p.Prime ∧ 0 < C p ∧
      (∀ s < 42, s.Prime → 0 < C s → C p < C s ∨ (C p=C s ∧ s ≤ p)) ∧
      0 < k ∧ L.getD (i+3) 0 = p*k ∧ p*k ∉ L.take (i+3) ∧
      ∀ j < k, 0 < j → p*j ∈ L.take (i+3) := seed_data
  clear_value L
  obtain ⟨len,e0,e1,e2,x,y,z,bnd,c37,c41,rows⟩ := data
  have small (i : ℕ) (hi : i < 261) (t : ℕ) (ht : t.Prime) (d : t ∣ L.getD i 0) :
      t ≤ 41 :=
    ht.dvd_factorial.mp (ht.dvd_of_dvd_pow (dvd_trans d (bnd i hi).2))
  have agree (i : ℕ) (hi : i < 261) : a i = L.getD i 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases lo : i < 3
      · interval_cases i
        · exact h0.trans e0.symm
        · exact h1.trans e1.symm
        · exact h2.trans e2.symm
      let n := i-3
      have ni : n+3=i := by unfold n;omega
      obtain ⟨p,k,hp,pos,cmp,kp,eq,miss,skip⟩ := rows n (by omega)
      have win : IsChosenPrime (a n) (a (n+1)) (a (n+2)) p := by
        rw [ih n (by omega) (by omega),ih (n+1) (by omega) (by omega),
          ih (n+2) (by omega) (by omega)]
        refine ⟨hp,pos,?_⟩
        intro t ht d
        apply cmp t _ ht d
        rcases present.mp d with dv | dv | dv
        · exact Nat.lt_succ_of_le (small n (by omega) t ht dv)
        · exact Nat.lt_succ_of_le (small (n+1) (by omega) t ht dv)
        · exact Nat.lt_succ_of_le (small (n+2) (by omega) t ht dv)
      have least := take_min rec win
      have bound : a (n+3) ≤ p*k := by
        refine least.2 ⟨Nat.mul_pos hp.pos kp,dvd_mul_right p k,?_⟩
        intro j hj e
        apply miss
        refine List.mem_take_iff_getElem.mpr ⟨j,by omega,?_⟩
        rw [← List.getD_eq_getElem _ 0 (by omega : j < L.length)]
        exact (ih j (by omega) (by omega)).symm.trans e
      obtain ⟨v,ev⟩ := least.1.2.1
      have vp : 0 < v := Nat.pos_of_ne_zero (by
        intro zero
        have hv := least.1.1
        rw [ev,zero,mul_zero] at hv
        omega)
      rw [ev] at bound
      have vk := Nat.le_of_mul_le_mul_left bound hp.pos
      have same : v=k := by
        by_contra ne
        obtain ⟨j,hj,ej⟩ := List.mem_take_iff_getElem.mp (skip v (by omega) vp)
        apply least.1.2.2 j (by omega)
        rw [ih j (by omega) (by omega),List.getD_eq_getElem L 0 (by omega : j<L.length),ev]
        exact ej
      rw [← ni,ev,same,eq]
  have used (x : ℕ) : (∃ j < 261, a j=x) ↔ x ∈ L := by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨j,hj,e⟩
      exact ⟨j,by omega, (List.getD_eq_getElem L 0 (by omega : j<L.length)).symm.trans
        ((agree j hj).symm.trans e)⟩
    · rintro ⟨j,hj,e⟩
      exact ⟨j,by omega,(agree j (by omega)).trans ((List.getD_eq_getElem L 0 hj).trans e)⟩
  have maxV (x : ℕ) (mem : x ∈ L) : x ≤ 1517 := by
    obtain ⟨j,hj,e⟩ := (used x).mpr mem
    rw [← e,agree j hj]
    exact (bnd j hj).1
  refine ⟨(agree _ (by decide)).trans x,(agree _ (by decide)).trans y,
    (agree _ (by decide)).trans z,?_,?_,?_⟩
  · rw [hc]
    intro t ht
    rw [used]
    by_cases b : t<42
    · rw [c37 t b ht];omega
    · have : 37*t ∉ L := fun h => by have := maxV _ h;omega
      exact iff_of_false this (by omega)
  · rw [hc]
    intro t ht
    rw [used]
    by_cases b : t<42
    · exact c41 t b ht
    · have : 41*t ∉ L := fun h => by have := maxV _ h;omega
      exact iff_of_false this (by omega)
  · intro i hi
    refine ⟨(used _).mp ⟨i,hi,rfl⟩,?_⟩
    rw [agree i hi]
    exact small i hi
end


section
variable {a : ℕ → ℕ} {col : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hc : ∀ n p u v w, col n p u v w ↔ ∀ t : ℕ, 0 < t →
      ((∃ i < n+3, a i = p*t) ↔ t ≤ u ∨ t=v ∨ t=w))
    (rec : ∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3)))
variable {sig : ℕ → ℕ → ℕ → Prop}
    (hs : ∀ p x r, sig p x r ↔ ∀ t : ℕ, t.Prime → p ≤ t → (t ∣ x ↔ t = r))

include hs in
lemma low_mul {p x y : ℕ} (lx : 0 < x) (ux : x < p) (ly : 0 < y) (uy : y < p) :
    sig p (x*y) 0 := by
  rw [hs]
  intro t ht le
  rw [ht.dvd_mul]
  exact iff_of_false (not_or.mpr
    ⟨fun d => ux.not_ge (le.trans (Nat.le_of_dvd lx d)),
     fun d => uy.not_ge (le.trans (Nat.le_of_dvd ly d))⟩) ht.ne_zero

/- Transfer the two incomplete rows to the next pair of primes. -/
set_option maxHeartbeats 1600000 in
include hc rec hs in
lemma transfer {n h p q r k l : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hh : h < p) (pq : p < q) (qr : q < r) (short : r < 2*p)
    (gap : ∀ t : ℕ, t.Prime → q < t → r ≤ t)
    (fit : k+(r-q)<h) (odd : Odd l) (eq : l = q-3-k) (lq : l < p)
    (one : a (n+1)=p*(q-1)) (two : a (n+2)=p*q)
    (cp : col n p q 0 0) (cq : col n q k h p) (prev : ∀ j < n+3, ¬r ∣ a j)
    (ys : sig p (a (n+3)) 0)
    {T : ℕ → Prop} (ok : ∀ j < n+1+3, T (a j))
    (allow_p : ∀ j, q < j → j ≤ r → T (p*j))
    (allow_q : ∀ j, 0 < j → j ≤ r → T (q*j))
    (allow_r : ∀ j, 0 < j → j < p → T (r*j)) :
    ∃ m > n, a m = r*l ∧ a (m+1) = q*(r-1) ∧ a (m+2) = q*r ∧
      col m q r 0 0 ∧ col m r l p q ∧ ∀ j < m+3, T (a j) := by
  have pp := hp.pos
  have sy := mark_up hs pq.le ys
  have cp1 := keep_col hc cp (avoid hs hp ys hp.ne_zero)
  have cq1 := keep_col hc cq (avoid hs hq sy hq.ne_zero)
  have start : IsChosenPrime (a (n+1)) (a (n+2)) (a (n+3)) q := by
    rw [one,two,mul_comm p q]
    exact rotate (rotate (single hs hq hq.ne_zero
      (sig_mul hs hq (sig_small hs pp pq)) sy (low_mul hs pp pq (by omega) (by omega))))
  have next : IsChosenPrime (a (n+2)) (a (n+3)) (q*(k+1)) p := by
    rw [two]
    exact after_cross hs hp hq pq ys (sig_mul hs hq (sig_small hs (by omega) (by omega)))
  let U := fun x => T x ∧ (r ∣ x → x=p*r)
  have before : ∀ j < n+1+3, U (a j) := by
    intro j hj
    refine ⟨ok j hj, fun d => False.elim ?_⟩
    by_cases lt : j < n+3
    · exact prev j lt d
    · rw [show j=n+3 by omega] at d
      exact avoid hs hr (mark_up hs (pq.trans qr).le ys) hr.ne_zero d
  have up (j : ℕ) (lo : q < j) (hi : j ≤ r) : U (p*j) := by
    refine ⟨allow_p j lo hi, fun d => ?_⟩
    rcases hr.dvd_mul.mp d with e | e
    · have := Nat.le_of_dvd pp e
      omega
    · rw [le_antisymm hi (Nat.le_of_dvd (by omega) e)]
  have uq (j : ℕ) (lo : 0 < j) (hi : j < h) : U (q*j) := by
    refine ⟨allow_q j lo (by omega),fun d => False.elim ?_⟩
    rcases hr.dvd_mul.mp d with e|e
    · have := Nat.le_of_dvd hq.pos e
      omega
    · have := Nat.le_of_dvd lo e
      omega
  have none (t : ℕ) (ht : t.Prime) (_ : p ≤ t) (lt : t < r) : t ≤ q :=
    le_of_not_gt fun e => lt.not_ge (gap t ht e)
  obtain ⟨b,bl,sb,eb,fb,cqb,ob⟩ :=
    alternate hc rec hs hp hq hh pq qr short none up uq (r-q) (n+1) k q
      (by omega) (by omega) le_rfl fit cp1 cq1 sy start next before
  have cr : col b r 0 p 0 := by
    rw [hc]
    intro t ht
    constructor
    · rintro ⟨i,hi,ei⟩
      have e := (ob i hi).2 ⟨t,ei⟩
      rw [ei,mul_comm p r,Nat.mul_right_inj hr.ne_zero] at e
      omega
    · intro x
      have e : t=p := by omega
      exact ⟨b+2,by omega,by rw [fb,e,mul_comm]⟩
  have sq : sig q (a (b+1)) q := by
    rw [eb]
    exact sig_mul hs hq (sig_small hs (by omega) (by omega))
  have sr : sig q (a (b+2)) r := by
    rw [fb,mul_comm]
    exact sig_mul hs hr (sig_small hs pp pq)
  have winner : IsChosenPrime (a b) (a (b+1)) (a (b+2)) r :=
    rotate (single hs hr hr.ne_zero (mark_up hs qr.le sr) sb (sig_lift hs qr sq))
  obtain ⟨term,cr'⟩ := advance hc rec cr winner (by have := hp.two_le;omega) (by decide)
  have er : a (b+3)=r := by simpa using term
  have cq' := keep_col hc cqb (by
    rw [er, Nat.prime_dvd_prime_iff_eq hq hr]
    exact qr.ne)
  have ob' : ∀ i < b+1+3, T (a i) :=
    pass (fun i hi => (ob i hi).1) (by
      rw [er]
      simpa using allow_r 1 (by decide) (by have := hp.two_le;omega))
  obtain ⟨j,ej⟩ := odd
  have rem : k+(r-q)+(if k+(r-q)<h then 1 else 0)+
      (if k+(r-q)<p then 1 else 0)+(2*j+1+1) = r := by
    rw [if_pos fit,if_pos (fit.trans hh)]
    omega
  obtain ⟨m,ml,x,y,z,c,d,o⟩ := pairs hc rec hs hq hr hh pq qr gap allow_q allow_r
    j (b+1) (k+(r-q)) 1 (by decide) (by omega) rem cq' cr' sq sr term ob'
  rw [show 1+2*j=l by omega] at x d
  exact ⟨m,by omega,x,y,z,c,d,o⟩
end


lemma consecutive_prime (i : ℕ) :
    let P := fun i : ℕ => Nat.nth Nat.Prime (i+10)
    (P i).Prime ∧ P i < P (i+1) ∧
    (∀ t : ℕ, t.Prime → P i < t → P (i+1) ≤ t) := by
  intro P
  have inf := Nat.infinite_setOfPred_prime
  have lt := @Nat.nth_lt_nth Nat.Prime inf
  refine ⟨Nat.nth_mem_of_infinite inf _, (lt).mpr (by omega),?_⟩
  intro t ht low
  by_contra! high
  have l : i+10 < Nat.count Nat.Prime t := (lt).mp (by rw [Nat.nth_count ht];exact low)
  have r : Nat.count Nat.Prime t < i+1+10 := (lt).mp (by rw [Nat.nth_count ht];exact high)
  omega

lemma first_primes :
    let P := fun i : ℕ => Nat.nth Nat.Prime (i+10)
    P 0=31 ∧ P 1=37 ∧ P 2=41 := by
  intro P
  have aux (j t : ℕ) (ht : t.Prime) (hc : Nat.count Nat.Prime t = j+10) : P j=t := by
    unfold P
    rw [← hc,Nat.nth_count ht]
  exact ⟨aux 0 31 (by decide) (by decide +kernel),
    aux 1 37 (by decide) (by decide +kernel),
    aux 2 41 (by decide) (by decide +kernel)⟩

lemma auxiliary_odd (P K : ℕ → ℕ)
    (hp : ∀ i, (P i).Prime) (lt : ∀ i, P i < P (i+1))
    (P0 : P 0 = 31) (K0 : K 0 = 27)
    (next : ∀ i, K (i+1) = P (i+2) - 3 - K i)
    (room : ∀ i : ℕ, P (i+3) < 2 * P (i+1) ∧ K i + (P (i+3)-P (i+2)) < P i) :
    ∀ i, Odd (K i) := by
  have mono := strictMono_nat_of_lt_succ lt
  have lower (j : ℕ) : 31 ≤ P j := by rw [← P0];exact mono.monotone (Nat.zero_le _)
  have odd (j : ℕ) : Odd (P j) := (hp j).odd_of_ne_two (by have := lower j;omega)
  intro i
  induction i with
  | zero => rw [K0]; decide
  | succ i ih =>
    obtain ⟨a,ha⟩ := odd i
    obtain ⟨b,hb⟩ := odd (i+1)
    obtain ⟨c,hc⟩ := odd (i+2)
    obtain ⟨d,hd⟩ := ih
    have := (room i).2
    have h := lt i
    have g : P (i+1) < P (i+2) := lt (i+1)
    rw [next,Nat.odd_iff]
    omega

lemma some_free {i s q : ℕ} (hs : s.Prime) {E : Finset ℕ} (size : E.card ≤ i)
    {A : ℕ → Prop} (many : ∃ U : Finset ℕ, i < U.card ∧
      ∀ u ∈ U, 0 < u ∧ u < q ∧ ¬ A (s*u)) :
    ∃ u : ℕ, 0 < u ∧ u < q ∧ s*u ∉ E ∧ ¬ A (s*u) := by
  obtain ⟨U,cap,free⟩ := many
  by_contra! h
  have maps : Set.MapsTo (fun u => s*u) (↑U : Set ℕ) (↑E : Set ℕ) := by
    intro u hu
    obtain ⟨pos,lo,miss⟩ := free u hu
    by_contra bad
    exact miss (h u pos lo bad)
  have sz := card_le_card_of_injOn (fun u => s*u) maps
    (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hs.pos e)
  omega



section
variable {a : ℕ → ℕ} {col : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hc : ∀ n p u v w, col n p u v w ↔ ∀ t : ℕ, 0 < t →
      ((∃ i < n+3, a i = p*t) ↔ t ≤ u ∨ t=v ∨ t=w))
    (rec : ∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3)))
variable {sig : ℕ → ℕ → ℕ → Prop}
    (hs : ∀ p x r, sig p x r ↔ ∀ t : ℕ, t.Prime → p ≤ t → (t ∣ x ↔ t = r))

/- E records just the exceptional choices. All other terms lie either
in the initial table or in one of the explicit product ranges. -/
set_option maxHeartbeats 2500000 in
include hc rec hs in
lemma stages (P K W : ℕ → ℕ) (L : List ℕ)
    (regular : ℕ → ℕ → Prop) (reg : ∀ i x, regular i x ↔
      x ∈ L ∨ ∃ j < i+2, P (j+1) ∣ x ∧ x ≤ P (j+1) * P (j+3))
    (prime : ∀ i, (P i).Prime) (lt : ∀ i, P i < P (i+1))
    (adj : ∀ i t : ℕ, t.Prime → P i < t → P (i+1) ≤ t)
    (beg : P 0=31 ∧ P 1=37 ∧ P 2=41) (start : K 0=27)
    (suc : ∀ i, K (i+1)=P (i+2)-3-K i)
    (choice : W = fun i : ℕ =>
    ((range (P (i+1))).filter fun t => t.Prime ∧ ¬ (t ∣ K i ↔ t ∣ P (i+2)-1)).sup id)
    (room : ∀ i : ℕ, P (i+3) < 2 * P (i+1) ∧ K i + (P (i+3)-P (i+2)) < P i)
    (stock : ∀ i : ℕ, ∃ U : Finset ℕ, i < U.card ∧
    ∀ u ∈ U, 0 < u ∧ u < P (i+2) ∧ ¬ regular i (W i * u))
      (boot : a 258=41*27 ∧ a 259=37*(41-1) ∧ a 260=37*41 ∧
    col 258 37 41 0 0 ∧ col 258 41 27 31 37 ∧
    ∀ i < 261, a i ∈ L ∧ ∀ t : ℕ, t.Prime → t ∣ a i → t ≤ 41) :
    ∀ i, ∃ n ≥ i, IsChosenPrime (a n) (a (n+1)) (a (n+2)) (W i) := by
  have odd := auxiliary_odd P K prime lt beg.1 start suc room
  have mono := strictMono_nat_of_lt_succ lt
  have lower (j : ℕ) : 31 ≤ P j := by rw [← beg.1];exact mono.monotone (Nat.zero_le _)
  let state (i : ℕ) := ∃ n ≥ i,
    a n = P (i+2) * K i ∧ a (n+1) = P (i+1) * (P (i+2)-1) ∧
    a (n+2) = P (i+1) * P (i+2) ∧
    col n (P (i+1)) (P (i+2)) 0 0 ∧ col n (P (i+2)) (K i) (P i) (P (i+1)) ∧
    ∃ E : Finset ℕ, E.card ≤ i ∧
      ∀ j < n+3, (a j ∈ E ∨ regular i (a j)) ∧
        ∀ t : ℕ, t.Prime → t ∣ a j → t ≤ P (i+2)
  have init : state 0 := by
    obtain ⟨e,f,g,c,d,old⟩ := boot
    unfold state
    refine ⟨258,by decide,?_⟩
    simp only [Nat.zero_add,beg.1,beg.2.1,beg.2.2,start]
    refine ⟨e,f,g,c,d,∅,by simp,?_⟩
    intro j hj
    have b := old j hj
    exact ⟨.inr ((reg _ _).mpr (.inl b.1)), b.2⟩
  have next (i : ℕ) (s : state i) :
      (∃ n ≥ i, IsChosenPrime (a n) (a (n+1)) (a (n+2)) (W i)) ∧ state (i+1) := by
    obtain ⟨n,ni,x,y,z,cp,cq,E,size,old⟩ := s
    let h := P i
    let p := P (i+1)
    let q := P (i+2)
    let r := P (i+3)
    have hh : h < p := lt i
    have pq : p < q := lt (i+1)
    have qr : q < r := lt (i+2)
    have hp : p.Prime := prime _
    have hq : q.Prime := prime _
    have hr : r.Prime := prime _
    have bp : 31 ≤ p := lower _
    have short : r < 2*p := (room i).1
    have fit : K i+(r-q)<h := (room i).2
    have limit : K (i+1)<p := lt_of_le_of_lt (Nat.le_add_right _ _) (room (i+1)).2
    have chosen : W i = ((range p).filter
        (fun t => t.Prime ∧ ¬(t ∣ K i ↔ t ∣ q-1))).sup id := by rw [choice]
    obtain ⟨wp,w⟩ := crossing hp hq (by omega) pq (by omega) (by omega : K i < p)
      (odd i) chosen
    have win : IsChosenPrime (a n) (a (n+1)) (a (n+2)) (W i) := by
      rw [x,y,z]
      exact w
    refine ⟨⟨n,ni,win⟩,?_⟩
    obtain ⟨u,lu,uq,ue,ur⟩ := some_free win.1 size (stock i)
    have empty : ∀ j < n+3, a j ≠ W i*u := by
      intro j hj e
      have prev := (old j hj).1
      rw [e] at prev
      exact prev.elim ue ur
    have ys := pivot_term hc rec hs hp wp (adj (i+1)) cp win ⟨u,lu,uq,empty⟩
    have prev (j : ℕ) (hj : j < n+3) : ¬r ∣ a j :=
      fun dv => qr.not_ge ((old j hj).2 r hr dv)
    let F := insert (a (n+3)) E
    let T := fun v => (v ∈ F ∨ regular (i+1) v) ∧
      ∀ t : ℕ, t.Prime → t ∣ v → t ≤ r
    have ok : ∀ j < n+1+3, T (a j) := by
      apply pass
      · intro j hj
        obtain ⟨e,b⟩ := old j hj
        refine ⟨?_,fun t ht dv => (b t ht dv).trans qr.le⟩
        rcases e with e | e
        · exact .inl (mem_insert_of_mem e)
        right
        rw [reg] at e ⊢
        rcases e with e|⟨l,lo,f⟩
        · exact .inl e
        · exact .inr ⟨l,by omega,f⟩
      · refine ⟨.inl (mem_insert_self _ _),?_⟩
        intro t ht dv
        by_contra! high
        exact ht.ne_zero (((hs _ _ _).mp ys t ht (by omega)).mp dv)
    have prod (j k : ℕ) (jl : j < i+1+2) (jp : P (j+1) ≤ r) (kp : 0 < k)
        (kl : k ≤ P (j+3)) (kr : k ≤ r) : T (P (j+1) * k) := by
      refine ⟨.inr ((reg _ _).mpr (.inr ⟨j,jl,dvd_mul_right _ _,Nat.mul_le_mul_left _ kl⟩)),?_⟩
      intro t ht dv
      rcases ht.dvd_mul.mp dv with b | b
      · exact (Nat.le_of_dvd (prime _).pos b).trans jp
      · exact (Nat.le_of_dvd kp b).trans kr
    have ap (j : ℕ) (lj : q < j) (jr : j ≤ r) : T (p*j) :=
      prod i j (by omega) (pq.trans qr).le (by omega) jr jr
    have aq (j : ℕ) (lj : 0 < j) (jr : j ≤ r) : T (q*j) :=
      prod (i+1) j (by omega) qr.le lj (jr.trans (mono.monotone (by change i+3 ≤ i+1+3;omega))) jr
    have ar (j : ℕ) (lj : 0 < j) (jp : j < p) : T (r*j) :=
      prod (i+2) j (by omega) le_rfl lj
        ((show j ≤ r by omega).trans (mono.monotone (by change i+3 ≤ i+2+3;omega))) (by omega)
    obtain ⟨m,mn,e,f,g,c,d,o⟩ :=
      transfer hc rec hs hp hq hr hh pq qr short (adj (i+2)) fit (odd (i+1)) (suc i)
        limit y z cp cq prev ys ok ap aq ar
    exact ⟨m,by omega,e,f,g,c,d,F,(card_insert_le _ _).trans (by omega),o⟩
  have all (i : ℕ) : state i := by
    induction i with
    | zero => exact init
    | succ j ih => exact (next j ih).2
  exact fun i => (next i (all i)).1
end


section
variable {a : ℕ → ℕ} (h0 : a 0 = 1) (h1 : a 1 = 2) (h2 : a 2 = 3)
  (rec : ∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3)))

include h0 h1 h2 rec in
lemma permutation
    (again : ∀ t : ℕ, t.Prime → ∀ N : ℕ, ∃ n ≥ N,
      IsChosenPrime (a n) (a (n+1)) (a (n+2)) t) :
    Set.BijOn a Set.univ (Set.Ioi 0) := by
  have inj := injective h0 h1 h2 rec
  refine ⟨fun j _ => positive h0 h1 h2 rec j,inj.injOn,?_⟩
  intro m hm
  change 0 < m at hm
  by_cases eq : m=1
  · exact ⟨0,Set.mem_univ _,h0.trans eq.symm⟩
  obtain ⟨t,ht,d⟩ := Nat.exists_prime_and_dvd eq
  have finite : (a ⁻¹' Set.Iic m).Finite := (Set.finite_Iic m).preimage inj.injOn
  obtain ⟨N,bound⟩ := finite.bddAbove
  obtain ⟨n,hn,win⟩ := again t ht N
  by_contra miss
  have small : a (n+3) ≤ m :=
    (take_min rec win).2 ⟨hm,d,fun j _ h => miss ⟨j,Set.mem_univ _,h⟩⟩
  have : n+3 ≤ N := bound (show n+3 ∈ a ⁻¹' Set.Iic m from small)
  omega
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a361534_R1_H2_R1.H1 := by
  intro room supply recur a h0 h1 h2 rec
  let P : ℕ → ℕ := fun i : ℕ => Nat.nth Nat.Prime (i+10)
  let K : ℕ → ℕ := fun i : ℕ =>
    Nat.rec (motive := fun _ => ℕ) 27 (fun j k => P (j+2) - 3 - k) i
  let winner := fun p q k : ℕ =>
    ((range p).filter fun t => t.Prime ∧ ¬ (t ∣ k ↔ t ∣ q-1)).sup id
  let W := fun i : ℕ => winner (P (i+1)) (P (i+2)) (K i)
  let L : List ℕ := [1,2,3,6,9,4,12,15,5,8,18,10,20,21,7,25,30,14,28,35,40,42,24,49,
     56,27,33,11,22,36,39,13,16,45,26,52,50,55,65,78,44,66,91,104,77,88,117,130,
     99,110,143,156,60,121,169,182,132,154,195,208,165,176,221,17,234,48,34,51,68,54,85,70,
     102,63,119,32,136,84,153,98,170,105,187,198,204,238,209,19,255,272,38,57,289,306,76,95,
     323,340,46,23,357,374,69,92,391,408,72,115,138,75,58,29,80,90,87,116,100,120,145,174,
     203,112,81,232,261,62,31,290,319,93,124,348,377,155,186,406,435,217,248,464,493,279,310,522,
     551,341,372,580,609,403,434,638,667,465,496,696,725,527,558,754,783,589,620,812,841,651,682,870,
     899,220,713,928,744,957,775,986,806,1015,837,1044,868,1073,37,930,961,74,111,992,1023,148,185,1054,
     1085,222,259,1116,1147,126,296,1178,333,1209,370,1240,407,1271,41,444,481,82,123,518,555,164,205,592,
     629,246,287,666,703,328,369,740,777,410,451,814,851,492,533,888,925,574,615,962,999,656,697,1036,
     1110,738,779,1184,1221,820,861,1258,1295,902,943,1332,1369,984,1025,1406,1443,1066,1107,1480,1517]
  let regular := fun (i x : ℕ) =>
    x ∈ L ∨ ∃ j < i+2, P (j+1) ∣ x ∧ x ≤ P (j+1) * P (j+3)
  let col := fun (n p u v w : ℕ) => ∀ t : ℕ, 0 < t →
      ((∃ i < n+3, a i = p*t) ↔ t ≤ u ∨ t=v ∨ t=w)
  let sig := fun (p x r : ℕ) => ∀ t : ℕ, t.Prime → p ≤ t → (t ∣ x ↔ t = r)
  have boot := initial (a:=a) (col:=col) (fun _ _ _ _ _ => Iff.rfl) rec h0 h1 h2
  have step := stages (a:=a) (col:=col) (sig:=sig)
    (fun _ _ _ _ _ => Iff.rfl) rec (fun _ _ _ => Iff.rfl) P K W L regular
    (fun _ _ => Iff.rfl) (fun i => (consecutive_prime i).1)
    (fun i => (consecutive_prime i).2.1) (fun i => (consecutive_prime i).2.2)
    first_primes rfl (fun _ => rfl) rfl room supply boot
  apply permutation h0 h1 h2 rec
  intro t ht N
  obtain ⟨i,hi,e⟩ := recur t ht N
  obtain ⟨n,hn,w⟩ := step i
  change W i = t at e
  exact ⟨n,hi.trans hn,e ▸ w⟩

end OMA.R_oeis_a361534_R1_H2_R1_H1_R1
