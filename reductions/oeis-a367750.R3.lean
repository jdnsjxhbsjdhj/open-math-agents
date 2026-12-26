import OMAStatements.S_oeis_a367750

/- OEIS A367750. We reduce both coverage and order to the local successor
of each prime, plus a finite check. We prove that prime values are unbounded
without either hypothesis. A prime followed by its square certifies the
entire interval of smaller positive integers. This only gives a sufficient
condition. A failure of H2 would not disprove the OEIS conjecture.

Credit to Sudharsan Rajendiran for the statement and @YouXiangyu for R2
(PR 175874). The initial lemmas through unequal_in_order are reused from
R2 with the order predicate expanded. The rest of the proof is new. -/
namespace OMA.R_oeis_a367750_R3
open OMA.S_oeis_a367750

lemma member_le_sum (l : List ℕ) {v : ℕ} (hv : v ∈ l) : v ≤ l.sum := by
  induction l with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | h
    · simp
    · have hle := ih h; simp only [List.sum_cons]; omega

lemma least_novel_spec (l : List ℕ) {p : ℕ} (hp : 0 < p) :
    0 < lnm l p ∧ p ∣ lnm l p ∧ lnm l p ∉ l := by
  apply Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ p ∣ t ∧ t ∉ l})
  refine ⟨p * (l.sum + 1), by positivity, dvd_mul_right _ _, ?_⟩
  intro h
  have hm := member_le_sum l h
  have hlt := Nat.mul_le_mul_right (l.sum + 1) hp
  omega

lemma least_novel_prior (l : List ℕ) {p m : ℕ}
    (hm : 0 < m) (hd : p ∣ m) (hlt : m < lnm l p) : m ∈ l := by
  by_contra habs
  have hmin : lnm l p ≤ m := Nat.sInf_le (show m ∈ {t : ℕ | 0 < t ∧ p ∣ t ∧ t ∉ l} from ⟨hm, hd, habs⟩)
  omega

lemma fresh_prime_spec {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    let q := sInf {q : ℕ | q.Prime ∧ ¬ q ∣ i*j}
    q.Prime ∧ ¬ q ∣ i*j := by
  apply Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ ¬ q ∣ i*j})
  obtain ⟨p, hbig, hprime⟩ := Nat.exists_infinite_primes (i*j+1)
  refine ⟨p,hprime,?_⟩
  intro hd
  have := Nat.le_of_dvd (Nat.mul_pos hi hj) hd
  omega

lemma length_terms (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih,Nat.add_assoc]

lemma a_one : a 1 = 1 := by rfl

lemma next_eq_a (k : ℕ) : a (k+3) = next (terms k) := by
  unfold a
  rw [show k+3-1=k+2 by omega, terms, terms, List.reverse_cons, List.reverse_cons, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [length_terms])]
  rw [List.getElem?_append_right (by simp [length_terms])]
  simp [length_terms]

lemma head_eq_a (k : ℕ) : (terms k).headD 0 = a (k+2) := by
  cases k with
  | zero => rfl
  | succ k => exact (next_eq_a k).symm

lemma tail_head_eq_a (k : ℕ) : (terms k).tail.headD 0 = a (k+1) := by
  cases k with
  | zero => rfl
  | succ k => exact head_eq_a k

lemma mem_terms_iff {k x : ℕ} : x ∈ terms k ↔ ∃ j, 1 ≤ j ∧ j ≤ k+2 ∧ a j = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      have hh : x=2 ∨ x=1 := by simpa [terms] using h
      rcases hh with rfl | rfl
      · exact ⟨2, by decide, by decide, rfl⟩
      · exact ⟨1, by decide, by decide, rfl⟩
    · rintro ⟨j,hj,hj',h⟩
      interval_cases j <;> subst x <;> decide
  | succ k ih =>
    rw [terms, List.mem_cons, ih, ← next_eq_a]
    constructor
    · rintro (rfl | ⟨j,hj,hk,h⟩)
      · exact ⟨k+3,by omega,by omega,rfl⟩
      · exact ⟨j,hj,by omega,h⟩
    · rintro ⟨j,hj,hk,h⟩
      by_cases he : j = k+3
      · subst j; exact Or.inl h.symm
      · exact Or.inr ⟨j,hj,by omega,h⟩

lemma lnm_composite {l : List ℕ} {p : ℕ} (hp : p.Prime) (hm : p ∈ l) : ¬ (lnm l p).Prime := by
  intro h
  have hx := least_novel_spec l hp.pos
  have he := (Nat.prime_dvd_prime_iff_eq hp h).mp hx.2.1
  exact hx.2.2 (he ▸ hm)

lemma forced_composite {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m) : ¬ (p*m).Prime := by
  have hl := (hp.two_le).trans (Nat.le_of_dvd hm hd)
  intro h
  have he := (Nat.prime_dvd_prime_iff_eq hp h).mp (dvd_mul_right _ _)
  nlinarith [Nat.mul_le_mul_left p hl, hp.two_le]

lemma local_transition {l : List ℕ} {i j : ℕ}
    (hi' : l.tail.headD 0 = i) (hj' : l.headD 0 = j) (hi : 0 < i) (hj : 0 < j)
    (hmi : i ∈ l) (hmj : j ∈ l) (hadj : ¬(i.Prime ∧ j.Prime)) :
    0 < next l ∧ ((next l).Prime → ¬ j.Prime ∧ ¬ (next l) ∣ j) := by
  simp only [next,hi',hj']
  by_cases hpi : i.Prime
  · have hpj : ¬j.Prime := fun h => hadj ⟨hpi,h⟩
    simp only [hpi,hpj,not_false_eq_true,and_self,if_true]
    by_cases hd : i ∣ j
    · simp [hd,Nat.mul_pos hi hj,forced_composite hpi hj hd]
    · simp [hd,(least_novel_spec l hpi.pos).1,lnm_composite hpi hmi]
  · by_cases hpj : j.Prime
    · simp only [hpi,hpj,false_and,if_false,not_false_eq_true,and_self,if_true]
      by_cases hd : j ∣ i
      · have hc : ¬ (i*j).Prime := by simpa only [Nat.mul_comm] using (forced_composite hpj hi hd)
        simp [hd,hc,hi,hj]
      · simp [hd,(least_novel_spec l hpj.pos).1,lnm_composite hpj hmj]
    · simp only [hpi,hpj,false_and,if_false]
      let q := sInf {q : ℕ | q.Prime ∧ ¬q ∣ i*j}
      change 0 < lnm l q ∧ ((lnm l q).Prime → ¬False ∧ ¬lnm l q ∣ j)
      have hq := fresh_prime_spec hi hj
      have hf := least_novel_spec l hq.1.pos
      refine ⟨hf.1,fun _ => ⟨by simp,?_⟩⟩
      intro hd
      exact hq.2 (dvd_mul_of_dvd_right (hf.2.1.trans hd) i)

lemma list_state (k : ℕ) : (∀ x ∈ terms k, 0 < x) ∧
    (((terms k).headD 0).Prime → ¬((terms k).tail.headD 0).Prime ∧ ¬((terms k).headD 0) ∣ ((terms k).tail.headD 0)) := by
  induction k with
  | zero =>
    constructor
    · simp [terms]
    · decide
  | succ k ih =>
    have hmj : (terms k).headD 0 ∈ terms k := by rw [head_eq_a]; exact mem_terms_iff.mpr ⟨k+2,by omega,by omega,rfl⟩
    have hmi : (terms k).tail.headD 0 ∈ terms k := by rw [tail_head_eq_a]; exact mem_terms_iff.mpr ⟨k+1,by omega,by omega,rfl⟩
    have hnew := local_transition (l := terms k) rfl rfl (ih.1 _ hmi) (ih.1 _ hmj) hmi hmj (fun h => (ih.2 h.2).1 h.1)
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hnew.1
      · exact ih.1 _ hx
    · exact hnew.2

lemma a_pos {j : ℕ} (hj : 1 ≤ j) : 0 < a j :=
  (list_state j).1 _ (mem_terms_iff.mpr ⟨j,hj,by omega,rfl⟩)

lemma prime_guard (k : ℕ) (h : (a (k+2)).Prime) :
    ¬ (a (k+1)).Prime ∧ ¬ a (k+2) ∣ a (k+1) := by
  simpa only [head_eq_a,tail_head_eq_a] using (list_state k).2 (by simpa only [head_eq_a] using h)

lemma recurrence (k : ℕ) : a (k+3) =
    let i := a (k+1)
    let j := a (k+2)
    if i.Prime ∧ ¬j.Prime then (if i ∣ j then i*j else lnm (terms k) i)
    else if j.Prime ∧ ¬i.Prime then (if j ∣ i then i*j else lnm (terms k) j)
    else lnm (terms k) (sInf {q : ℕ | q.Prime ∧ ¬ q ∣ i*j}) := by
  rw [next_eq_a]
  simp only [next,head_eq_a,tail_head_eq_a]

lemma after_prime (k : ℕ) (h : (a (k+2)).Prime) :
    a (k+3) = lnm (terms k) (a (k+2)) := by
  have hg := prime_guard k h
  rw [recurrence]
  simp [hg.1,hg.2,h]

/-- Every term beyond the initial pair either enters as a least novel multiple
or is the forced product of a prime and its own preceding least novel multiple. -/
lemma classify (k : ℕ) :
    (∃ q : ℕ, q.Prime ∧ a (k+3) = lnm (terms k) q) ∨
    (1 ≤ k ∧ (a (k+1)).Prime ∧ a (k+1) ∣ a (k+2) ∧
      a (k+2) = lnm (terms (k-1)) (a (k+1)) ∧ a (k+3) = a (k+1) * a (k+2)) := by
  by_cases hj : (a (k+2)).Prime
  · exact Or.inl ⟨_,hj,after_prime k hj⟩
  by_cases hi : (a (k+1)).Prime
  · by_cases hd : a (k+1) ∣ a (k+2)
    · have hpos : 0 < k := by
        by_contra! h
        have hk : k=0 := by omega
        simp [hk,a_one] at hi
        exact Nat.not_prime_one hi
      refine Or.inr ⟨hpos,hi,hd,?_,?_⟩
      · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        simpa using after_prime t hi
      · rw [recurrence]; simp [hi,hj,hd]
    · refine Or.inl ⟨_,hi,?_⟩
      rw [recurrence];simp [hi,hj,hd]
  · let q := sInf {q : ℕ | q.Prime ∧ ¬q ∣ a (k+1)*a (k+2)}
    have hf := fresh_prime_spec (a_pos (j:=k+1) (by omega)) (a_pos (j:=k+2) (by omega))
    refine Or.inl ⟨q,hf.1,?_⟩
    rw [recurrence];simp [q,hi,hj]

lemma mem_prior_terms {u v x : ℕ} (huv : u ≤ v) (h : x ∈ terms u) : x ∈ terms v := by
  obtain ⟨j,hj,hju,he⟩ := mem_terms_iff.mp h
  exact mem_terms_iff.mpr ⟨j,hj,by omega,he⟩

/-- At a first putative collision with a forced product p*x, x is still absent
from the prefix preceding its selection. For an earlier ordinary choice q,
q divides x, so x would have blocked that choice. For an earlier forced
product q*y, prime order gives q < p and hence x < y, so x would have blocked
the choice of y as the least novel multiple of q. -/
lemma unequal_in_order (horder : ∀ n m : ℕ, 1 ≤ n → n < m → (a n).Prime → (a m).Prime → a n < a m) (n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) : a n ≠ a m := by
  intro he
  by_cases hm : m < 3
  · have hn' : n=1 := by omega
    have hm' : m=2 := by omega
    subst n; subst m; exact (by decide : a 1 ≠ a 2) he
  let k := m-3
  have hmk : m=k+3 := by dsimp [k]; omega
  have hpre : a n ∈ terms k := mem_terms_iff.mpr ⟨n,hn,by omega,rfl⟩
  rcases classify k with ⟨q,hq,hval⟩ | ⟨hk,hp,hdiv,hnovel,hforced⟩
  · have hx : a n = lnm (terms k) q := he.trans (hmk ▸ hval)
    exact (least_novel_spec _ hq.pos).2.2 (hx ▸ hpre)
  · let p := a (k+1)
    let x := a (k+2)
    have hpx : p ∣ x := hdiv
    have hxpos : 0 < x := a_pos (by omega)
    have hp2 : 2 ≤ p := hp.two_le
    have hx2 : 2 ≤ x := hp2.trans (Nat.le_of_dvd hxpos hpx)
    have hvalue : a n = p*x := he.trans (hmk ▸ hforced)
    have hmiss : x ∉ terms (k-1) := by
      change a (k+2) ∉ terms (k-1)
      rw [hnovel]; exact (least_novel_spec _ hp.pos).2.2
    have hbig : 2 < p*x := by nlinarith [Nat.mul_le_mul hp2 hx2]
    have hn3 : 3 ≤ n := by
      by_contra! h
      interval_cases n <;> norm_num [a,terms] at hvalue <;> omega
    let j := n-3
    have hnj : n=j+3 := by dsimp [j];omega
    have hjk : j < k := by omega
    rcases classify j with ⟨q,hq,hordinary⟩ | ⟨hj,hq,hqdiv,hqnov,hqforced⟩
    · have hqM : q ∣ p*x := by
        rw [←hvalue,hnj,hordinary]
        exact (least_novel_spec _ hq.pos).2.1
      have hqx : q ∣ x := by
        rcases hq.dvd_mul.mp hqM with hd | hd
        · exact hd.trans hpx
        · exact hd
      have hless : x < lnm (terms j) q := by
        rw [←hordinary,←hnj,hvalue]
        nlinarith [Nat.mul_le_mul_right x hp2]
      exact hmiss (mem_prior_terms (by omega : j ≤ k-1) (least_novel_prior _ hxpos hqx hless))
    · let q := a (j+1)
      let y := a (j+2)
      have hqp : q < p := horder (j+1) (k+1) (by omega) (by omega) hq hp
      have heq : q*y=p*x := by rw [←hqforced,←hnj];exact hvalue
      have hqx : q ∣ x := by
        have hd : q ∣ p*x := heq ▸ dvd_mul_right q y
        rcases hq.dvd_mul.mp hd with h | h
        · exact h.trans hpx
        · exact h
      have hless : x < y := by
        by_contra! h
        have h1 := Nat.mul_le_mul_left q h
        have h2 := Nat.mul_lt_mul_of_pos_right hqp hxpos
        omega
      have hxold : x ∈ terms (j-1) := least_novel_prior _ hxpos hqx (by rw [← hqnov];exact hless)
      exact hmiss (mem_prior_terms (by omega : j-1 ≤ k-1) hxold)

/- Every value that ever occurs below a fixed cutoff has a first occurrence
in one sufficiently long prefix. No effectiveness is needed here. -/
private theorem settled (u : Nat → Nat) (B : Nat) :
    ∃ L : Nat, ∀ v, v ≤ B → (∃ n, 1 ≤ n ∧ u n = v) →
      ∃ j, 1 ≤ j ∧ j ≤ L ∧ u j = v := by
  induction B with
  | zero =>
    by_cases h : ∃ n, 1 ≤ n ∧ u n = 0
    · obtain ⟨n,hn,e⟩ := h
      exact ⟨n, fun v hv _ => ⟨n,hn,Nat.le_refl n,by omega⟩⟩
    · exact ⟨0, fun v hv ex => False.elim (h (by rw [show v = 0 by omega] at ex; exact ex))⟩
  | succ B ih =>
    obtain ⟨L,hL⟩ := ih
    by_cases h : ∃ n, 1 ≤ n ∧ u n = B+1
    · obtain ⟨n,hn,e⟩ := h
      refine ⟨L+n, ?_⟩
      intro v hv ex
      by_cases g : v ≤ B
      · obtain ⟨j,hj,lt,r⟩ := hL v g ex
        exact ⟨j,hj,by omega,r⟩
      · exact ⟨n,hn,by omega,by omega⟩
    · refine ⟨L, ?_⟩
      intro v hv ex
      by_cases g : v ≤ B
      · exact hL v g ex
      · rw [show v = B+1 by omega] at ex
        exact False.elim (h ex)

private theorem huge (u : Nat → Nat) (B L : Nat) :
    ∃ m, 0 < m ∧ (∀ j, j ≤ L → u j < m) ∧ (∀ d, 0 < d → d ≤ B → d ∣ m) := by
  have h : ∃ w, 0 < w ∧ ∀ d, 0 < d → d ≤ B → d ∣ w := by
    induction B with
    | zero => exact ⟨1, by decide, fun d hd hle => by omega⟩
    | succ b ih =>
      obtain ⟨w,hw,g⟩ := ih
      refine ⟨w*(b+1),Nat.mul_pos hw (Nat.succ_pos _),?_⟩
      intro d hd le
      by_cases f : d ≤ b
      · exact Nat.dvd_trans (g d hd f) ⟨b+1,rfl⟩
      · rw [show d = b+1 by omega]
        exact ⟨w,Nat.mul_comm _ _⟩
  obtain ⟨w,hw,g⟩ := h
  have bound : ∃ t, ∀ j, j ≤ L → u j < t := by
    induction L with
    | zero =>
      refine ⟨u 0 + 1,?_⟩
      intro j hj
      rw [show j = 0 by omega]
      omega
    | succ k ih =>
      obtain ⟨t,f⟩ := ih
      refine ⟨t+u (k+1)+1,?_⟩
      intro j hj
      by_cases h' : j ≤ k
      · have := f j h'
        omega
      · rw [show j = k+1 by omega]
        omega
  obtain ⟨t,hb⟩ := bound
  have hw' := Nat.mul_le_mul_right t hw
  rw [Nat.one_mul] at hw'
  have := hb 0 (Nat.zero_le _)
  exact ⟨w*t,by omega,fun j hj => Nat.lt_of_lt_of_le (hb j hj) hw',
    fun d h₁ h₂ => Nat.dvd_trans (g d h₁ h₂) ⟨t,rfl⟩⟩

/-- Bounded primes would eventually leave only ordinary moves. Such moves
force a late common multiple, then immediately require a new prime. -/
private theorem escape (u : Nat → Nat) (P : Nat → Prop)
    (fresh : ∀ n, 1 ≤ n → P (u n) → ∀ j, 1 ≤ j → j < n → u j ≠ u n)
    (move : ∀ k, ¬ P (u (k+1)) → ¬ P (u (k+2)) →
      ∃ q, 0 < q ∧ ¬ q ∣ u (k+1)*u (k+2) ∧
        (∃ i, 1 ≤ i ∧ P (u i) ∧ u i = q) ∧
        (∀ j, 1 ≤ j → j < k+3 → u j ≠ u (k+3)) ∧
        ∀ m, 0 < m → q ∣ m → m < u (k+3) → ∃ j, 1 ≤ j ∧ u j = m)
    (B : Nat) : ∃ n, 1 ≤ n ∧ P (u n) ∧ B < u n := by
  apply Classical.byContradiction
  intro contra
  have cap (n : Nat) (hn : 1 ≤ n) (hp : P (u n)) : u n ≤ B :=
    Nat.le_of_not_gt fun h => contra ⟨n,hn,hp,h⟩
  obtain ⟨L,hL⟩ := settled u B
  have late (n : Nat) (hn : L < n) : ¬ P (u n) := by
    intro hp
    obtain ⟨j,hj,l,e⟩ := hL _ (cap n (by omega) hp) ⟨n,by omega,rfl⟩
    exact fresh n (by omega) hp j hj (by omega) e
  obtain ⟨m,hm,large,mul⟩ := huge u B (L+3)
  obtain ⟨K,hK⟩ := settled u m
  let k := K+L
  obtain ⟨q,hq,_,⟨i,hi,pi,ei⟩,new,prior⟩ :=
    move k (late _ (by unfold k; omega)) (late _ (by unfold k; omega))
  have high : m < u (k+3) := by
    apply Nat.lt_of_not_ge
    intro h
    obtain ⟨j,hj,le,e⟩ := hK _ h ⟨k+3,by omega,rfl⟩
    exact new j hj (by unfold k; omega) e
  have hqi := cap i hi pi
  obtain ⟨j,hj,e⟩ := prior m hm (mul _ hq (by omega)) high
  have after : L+3 < j := Nat.lt_of_not_ge fun h => (Nat.ne_of_lt (large j h)) e
  let b := j-2
  obtain ⟨r,hr,avoid,⟨v,hv,pv,ev⟩,_⟩ :=
    move b (late _ (by unfold b; omega)) (late _ (by unfold b; omega))
  have hr' := cap v hv pv
  have dv : r ∣ u (b+2) := by
    rw [show b+2 = j by unfold b; omega, e]
    exact mul _ hr (by omega)
  exact avoid (Nat.dvd_trans dv ⟨u (b+1),Nat.mul_comm _ _⟩)


/-- When a new prime p is followed by p², all smaller positive x have
already appeared. In fact the least multiple p*x is enough to certify x,
even if p*x itself entered via the forced-product branch. -/
private theorem saturation (u : Nat → Nat) (P : Nat → Prop)
    (two : ∀ r, P r → 2 ≤ r)
    (split : ∀ r p x, P r → P p → r ∣ p*x → r = p ∨ r ∣ x)
    (one : u 1 = 1) (second : u 2 = 2)
    (classifyTerm : ∀ i, 3 ≤ i →
      ∃ r y, P r ∧ r ∣ y ∧ (u i = y ∨ u i = r*y) ∧
        ∀ d, 0 < d → r ∣ d → d < y → ∃ j, 1 ≤ j ∧ j < i ∧ u j = d)
    (n : Nat) (hn : 1 ≤ n) (pn : P (u n))
    (fresh : ∀ j, 1 ≤ j → j < n → u j ≠ u n)
    (before : ∀ t, 0 < t → u n ∣ t → t < u (n+1) → ∃ i, 1 ≤ i ∧ i ≤ n ∧ u i = t)
    (x : Nat) (hx : 1 ≤ x) (small : x < u n) (tight : u n*x < u (n+1)) :
    ∃ j, 1 ≤ j ∧ j < n ∧ u j = x := by
  have p2 := two _ pn
  by_cases t : x = 1
  · have ne : n ≠ 1 := by intro e; rw [e,one] at p2; omega
    exact ⟨1,by decide,by omega,by omega⟩
  have z := Nat.mul_le_mul_right x p2
  have big : u n < u n*x := by
    have h := Nat.mul_le_mul_left (u n) (show 2 ≤ x by omega)
    omega
  obtain ⟨i,hi,le,e⟩ := before (u n*x) (by omega) ⟨x,rfl⟩ tight
  have lt : i < n := by
    by_cases h : i = n
    · rw [h] at e
      omega
    omega
  have h3 : 3 ≤ i := by
    by_cases h : i = 1
    · rw [h,one] at e
      omega
    by_cases h' : i = 2
    · rw [h',second] at e
      omega
    omega
  obtain ⟨r,y,pr,dy,form,prior⟩ := classifyTerm i h3
  have dvd : r ∣ u n*x := by
    rw [← e]
    rcases form with he|he
    · rw [he]; exact dy
    · rw [he]; exact ⟨y,rfl⟩
  have rn : r ≠ u n := by
    intro eq
    subst r
    rcases form with h|h
    · obtain ⟨j,hj,hji,ej⟩ := prior (u n) (by omega) (Nat.dvd_refl _) (by omega)
      exact fresh j hj (by omega) ej
    · have he : y = x := Nat.eq_of_mul_eq_mul_left (show 0 < u n by omega) (h.symm.trans e)
      have := Nat.le_of_dvd (show 0 < y by omega) dy
      omega
  have dx : r ∣ x := (split r (u n) x pr pn dvd).resolve_left rn
  have yr : x < y := by
    rcases form with he|he
    · omega
    · have h₁ := Nat.le_of_dvd hx dx
      have h₂ := Nat.mul_lt_mul_of_pos_right (show r < u n by omega) hx
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.mul_le_mul_left r h
      omega
  obtain ⟨j,hj,l,ej⟩ := prior x hx dx yr
  exact ⟨j,hj,by omega,ej⟩


private theorem prime_new (n : ℕ) (hn : 1 ≤ n) (pn : (a n).Prime) :
    ∀ j, 1 ≤ j → j < n → a j ≠ a n := by
  intro j hj lt
  by_cases small : n < 3
  · have h : j = 1 := by omega
    rw [h,a_one]
    have := pn.two_le
    omega
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  rcases classify k with ⟨q,hq,e⟩ | ⟨_,hp,d,_,e⟩
  · intro eq
    have h : a (k+3) ∈ terms k := mem_terms_iff.mpr ⟨j,hj,by omega,eq⟩
    rw [e] at h
    exact (least_novel_spec _ hq.pos).2.2 h
  · rw [e] at pn
    exact False.elim (forced_composite hp (a_pos (by omega)) d pn)

private theorem ordinary (k : ℕ) (hi : ¬ (a (k+1)).Prime) (hj : ¬ (a (k+2)).Prime) :
    ∃ q, 0 < q ∧ ¬ q ∣ a (k+1)*a (k+2) ∧
      (∃ i, 1 ≤ i ∧ (a i).Prime ∧ a i = q) ∧
      (∀ j, 1 ≤ j → j < k+3 → a j ≠ a (k+3)) ∧
      ∀ m, 0 < m → q ∣ m → m < a (k+3) → ∃ j, 1 ≤ j ∧ a j = m := by
  let q := sInf {q : ℕ | q.Prime ∧ ¬q ∣ a (k+1)*a (k+2)}
  have hf := fresh_prime_spec (a_pos (j:=k+1) (by omega)) (a_pos (j:=k+2) (by omega))
  have hq : q.Prime := hf.1
  have e : a (k+3) = lnm (terms k) q := by rw [recurrence]; simp [q,hi,hj]
  have spec := least_novel_spec (terms k) hq.pos
  refine ⟨q,hq.pos,hf.2,?_,?_,?_⟩
  · by_cases present : q ∈ terms k
    · obtain ⟨j,hj,_,ej⟩ := mem_terms_iff.mp present
      exact ⟨j,hj,by rw [ej]; exact hq,ej⟩
    · have le := Nat.le_of_dvd spec.1 spec.2.1
      have h : a (k+3) = q := by
        rw [e]
        exact Nat.le_antisymm (Nat.le_of_not_gt fun l =>
          present (least_novel_prior _ hq.pos (Nat.dvd_refl q) l)) le
      exact ⟨k+3,by omega,by rw [h]; exact hq,h⟩
  · intro j hj lt he
    exact spec.2.2 (mem_terms_iff.mpr ⟨j,hj,by omega,he.trans e⟩)
  · intro m hm hd hlt
    rw [e] at hlt
    obtain ⟨j,hj,_,ej⟩ := mem_terms_iff.mp (least_novel_prior (terms k) hm hd hlt)
    exact ⟨j,hj,ej⟩

/-- Unconditional unboundedness of the prime entries. -/
theorem large_prime (B : ℕ) : ∃ n, 1 ≤ n ∧ (a n).Prime ∧ B < a n :=
  escape a Nat.Prime prime_new ordinary B

private theorem history (i : ℕ) (hi : 3 ≤ i) :
    ∃ r y : ℕ, r.Prime ∧ r ∣ y ∧ (a i = y ∨ a i = r*y) ∧
      ∀ d, 0 < d → r ∣ d → d < y → ∃ j, 1 ≤ j ∧ j < i ∧ a j = d := by
  obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3,by omega⟩
  rcases classify k with ⟨q,hq,e⟩ | ⟨hk,hp,dv,h,e⟩
  · refine ⟨q,lnm (terms k) q,hq,(least_novel_spec _ hq.pos).2.1,Or.inl e,?_⟩
    intro d hd dd l
    obtain ⟨j,hj,hlt,ej⟩ := mem_terms_iff.mp (least_novel_prior (terms k) hd dd l)
    exact ⟨j,hj,by omega,ej⟩
  · refine ⟨a (k+1),a (k+2),hp,dv,Or.inr e,?_⟩
    intro d hd dd l
    rw [h] at l
    obtain ⟨j,hj,hlt,ej⟩ := mem_terms_iff.mp (least_novel_prior (terms (k-1)) hd dd l)
    exact ⟨j,hj,by omega,ej⟩

theorem before_square (n : ℕ) (hn : 1 ≤ n) (pn : (a n).Prime)
    (sq : a (n+1) = a n * a n) (x : ℕ) (hx : 1 ≤ x) (sm : x < a n) :
    ∃ j, 1 ≤ j ∧ j < n ∧ a j = x := by
  refine saturation a Nat.Prime (fun _ hp => hp.two_le) ?_ a_one
    (by decide : a 2 = 2) history n hn pn (prime_new n hn pn) ?_ x hx sm ?_
  · intro r p t hr hp d
    rcases hr.dvd_mul.mp d with e|e
    · rcases hp.eq_one_or_self_of_dvd r e with u|u
      · have := hr.two_le
        omega
      · exact Or.inl u
    · exact Or.inr e
  · intro t ht hd hlt
    have n2 : 2 ≤ n := by
      have h := pn.two_le
      by_cases e : n = 1
      · rw [e,a_one] at h
        omega
      omega
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    rw [after_prime k pn] at hlt
    exact mem_terms_iff.mp (least_novel_prior (terms k) ht hd hlt)
  · rw [sq]
    exact Nat.mul_lt_mul_of_pos_left sm pn.pos


/-- Finite initial segment through the appearance of 13. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 76 → (a n).Prime →
    ∀ p : ℕ, p.Prime → p < a n → ∃ j, 1 ≤ j ∧ j < n ∧ a j = p

/-- Open local sufficient condition. Each later prime is followed by its square. -/
def H2 : Prop :=
  ∀ n : ℕ, 76 < n → (a n).Prime → a (n+1) = a n * a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367750.main := by
  intro init sq
  have order : ∀ n m : ℕ, 1 ≤ n → n < m → (a n).Prime → (a m).Prime → a n < a m := by
    intro n m hn lt pn pm
    have ne := prime_new m (by omega) pm n hn lt
    by_cases l : a n < a m
    · exact l
    have sm : a m < a n := by omega
    have earlier : ∃ j, 1 ≤ j ∧ j < n ∧ a j = a m := by
      by_cases h : n ≤ 76
      · exact init n hn h pn (a m) pm sm
      · exact before_square n hn pn (sq n (by omega) pn) (a m) pm.pos sm
    obtain ⟨j,hj,hjn,e⟩ := earlier
    exact False.elim (prime_new m (by omega) pm j hj (by omega) e)
  refine ⟨?_,?_,order⟩
  · intro n m hn hm e
    by_cases l : n < m
    · exact False.elim (unequal_in_order order n m hn l e)
    by_cases g : m < n
    · exact False.elim (unequal_in_order order m n hm g e.symm)
    omega
  · intro x hx
    obtain ⟨b,_,above,_⟩ := huge a 0 76
    obtain ⟨n,hn,pn,h⟩ := large_prime (b+x)
    have late : 76 < n := by
      by_cases le : n ≤ 76
      · have := above n le
        omega
      omega
    obtain ⟨j,hj,_,e⟩ := before_square n hn pn (sq n late pn) x hx (by omega)
    exact ⟨j,hj,e⟩

end OMA.R_oeis_a367750_R3
