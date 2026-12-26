import OMAStatements.S_oeis_a356851

/- A356851 (Sudharsan Rajendiran). Prime coverage and a criterion for
surjectivity by growth of the exponent of an occurring prime power.

Every prime divides arbitrarily late terms and occurs as a value. These
results are unconditional, as is occurrence of 2p and 3p for every prime p. If the multiples of p stopped, then every
multiple of a suitable semiprime pr would be absent. Two disjoint pairs
would force a large prime term q. An unused pq would keep the subsequent
q-cofactors bounded by p. At the first exit y, gcd(y,p!) retains all the
needed common factors but costs at least one fewer prime factor. This
makes a bounded missing multiple of pr admissible, a contradiction.

Credit to @perturbedmuffin (R1, PR 193537) for the invariant and to
@brendan-sherrin (PR 281195) for the finite-history helpers from shares
through new_after, the escape argument, power_test, pair_gcd and the
index conversion. The prime-power direction was also highlighted in
@Antamansid's note 2768881 on R1.H2. See team note 2780517 for the
new prime-coverage proof. -/

namespace OMA.R_oeis_a356851_R3
open OMA.S_oeis_a356851 ArithmeticFunction Filter

/-- From an occurring prime above 3 to its first proper power. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 3 < p → (∃ t, p ∈ terms t) → ∃ t, p^2 ∈ terms t

/-- There is no final exponent among the proper powers of a fixed prime. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 2 ≤ k → (∃ t, p^k ∈ terms t) →
    ∃ l, k < l ∧ ∃ t, p^l ∈ terms t

lemma shares {p m x : ℕ} (hp : p.Prime) (hm : 0 < m) (d : p ∣ m) (e : p ∣ x) :
    1 < Nat.gcd m x :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x hm) (Nat.dvd_gcd d e))

lemma two_factors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).primeFactorsList.length = 2 := by
  rw [← cardFactors_apply, cardFactors_mul hp.ne_zero hq.ne_zero,
      cardFactors_apply_prime hp, cardFactors_apply_prime hq]

lemma absent {l : List ℕ} {p q : ℕ} (hp : 0 < p) (h : l.sum < q) : p*q ∉ l := by
  intro mem
  have le : p*q ≤ l.sum := by
    clear h
    induction l with
    | nil => simp at mem
    | cons a l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with e | m
      · omega
      · exact (ih m).trans (Nat.le_add_left _ _)
  exact h.not_ge ((Nat.le_mul_of_pos_left q hp).trans le)

lemma seed (t : ℕ) : 1 ∈ terms t := by
  induction t with
  | zero => simp [terms]
  | succ t ih => exact List.mem_cons_of_mem _ ih

lemma admissible (l : List ℕ) (pair : ∃ x y r, l = x::y::r ∧ 1 < Nat.gcd x y) :
    0 < «next» l ∧ «next» l ∉ l ∧
      ∀ x ∈ l.take («next» l).primeFactorsList.length, 1 < Nat.gcd («next» l) x := by
  let S := {m : ℕ | 0 < m ∧ m ∉ l ∧
      ∀ x ∈ l.take m.primeFactorsList.length, 1 < Nat.gcd m x}
  change sInf S ∈ S
  apply Nat.sInf_mem
  obtain ⟨x,y,r,e,h⟩ := pair
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  obtain ⟨q,b,hq⟩ := Nat.exists_infinite_primes (l.sum+1)
  have pos := Nat.mul_pos hp.pos hq.pos
  refine ⟨p*q,pos,absent hp.pos b,?_⟩
  rw [two_factors hp hq, e]
  intro z hz
  apply shares hp pos (dvd_mul_right _ _)
  simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
    or_false] at hz
  rcases hz with rfl | rfl
  · exact d.trans (Nat.gcd_dvd_left _ _)
  · exact d.trans (Nat.gcd_dvd_right _ _)

lemma adjacent (t : ℕ) : ∃ x y r, terms t = x::y::r ∧ 1 < Nat.gcd x y := by
  induction t with
  | zero => exact ⟨4,2,[1],rfl,by decide⟩
  | succ t ih =>
    obtain ⟨pos,fresh,rule⟩ := admissible _ ih
    obtain ⟨x,y,r,e,_⟩ := ih
    refine ⟨«next» (terms t),x,y::r,?_,rule x ?_⟩
    · exact congrArg (List.cons («next» (terms t))) e
    have ne : «next» (terms t) ≠ 1 := fun eq => fresh (eq.symm ▸ seed t)
    have nz := (Nat.primeFactorsList_ne_nil _).mpr (show 1 < «next» (terms t) by omega)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr nz).ne'
    rw [hk,e,List.take_succ_cons]
    exact List.mem_cons_self

lemma valid (t : ℕ) :
    0 < «next» (terms t) ∧ «next» (terms t) ∉ terms t ∧
    ∀ x ∈ (terms t).take («next» (terms t)).primeFactorsList.length,
      1 < Nat.gcd («next» (terms t)) x := admissible _ (adjacent t)

lemma extends_list {i j : ℕ} (le : i ≤ j) :
    (terms i).reverse <+: (terms j).reverse := by
  induction j, le using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih =>
    apply ih.trans
    rw [terms,List.reverse_cons]
    exact ⟨_,rfl⟩

lemma persists {i j m : ℕ} (le : i ≤ j) (h : m ∈ terms i) : m ∈ terms j :=
  List.mem_reverse.mp ((extends_list le).subset (List.mem_reverse.mpr h))

lemma len (t : ℕ) : (terms t).length = t + 3 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [terms,List.length_cons,ih]

lemma read_at (t i : ℕ) (hi : i < (terms t).reverse.length) :
    a (i+1) = (terms t).reverse[i] := by
  have bound : i < (terms (i+1)).reverse.length := by rw [List.length_reverse,len]; omega
  rw [a,if_neg (by omega),Nat.add_sub_cancel,List.getD_eq_getElem _ _ bound]
  rcases le_total (i+1) t with le | le
  · exact (extends_list le).getElem bound
  · exact ((extends_list le).getElem hi).symm

lemma positive (t : ℕ) : ∀ m ∈ terms t, 0 < m := by
  induction t with
  | zero => simp [terms]
  | succ t ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | mem
    · exact (valid t).1
    · exact ih _ mem

lemma into : Set.MapsTo a (Set.Ici 1) (Set.Ici 1) := by
  rintro (_ | i) hi
  · exact False.elim (Nat.not_succ_le_zero _ hi)
  rw [read_at (i+1) i (by rw [List.length_reverse,len]; omega)]
  exact positive _ _ (List.mem_reverse.mp (List.getElem_mem _))

lemma injects : Set.InjOn a (Set.Ici 1) := by
  have distinct (t : ℕ) : (terms t).Nodup := by
    induction t with
    | zero => simp [terms]
    | succ t ih => exact ih.cons (valid t).2.1
  intro i hi j hj eq
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (show 0 < i from hi))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (show 0 < j from hj))
  rw [read_at (i+j) i (by rw [List.length_reverse,len]; omega),
      read_at (i+j) j (by rw [List.length_reverse,len]; omega)] at eq
  exact congrArg Nat.succ ((List.nodup_reverse.mpr (distinct (i+j))).getElem_inj_iff.mp eq)

lemma new_after {m N t : ℕ} (h : m ∈ terms t) (miss : m ∉ terms N) :
    ∃ j ≥ N, «next» (terms j) = m := by
  induction t with
  | zero => exact (miss (persists (Nat.zero_le _) h)).elim
  | succ t ih =>
    have lt : N < t+1 := lt_of_not_ge (fun le => miss (persists le h))
    rcases List.mem_cons.mp h with e | mem
    · exact ⟨t,by omega,e.symm⟩
    · exact ih mem

lemma power_test {p k x : ℕ} (hp : p.Prime) (h : 1 < Nat.gcd (p^k) x) : p ∣ x := by
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow (d.trans (Nat.gcd_dvd_left _ _)))
  exact e ▸ d.trans (Nat.gcd_dvd_right _ _)

lemma pair_gcd {t x y : ℕ} {l : List ℕ} (e : terms t = x::y::l) : 1 < Nat.gcd x y := by
  obtain ⟨a,b,r,h,g⟩ := adjacent t
  rw [e] at h
  simp only [List.cons.injEq] at h
  rw [h.1,h.2.1]
  exact g

lemma escape (m : ℕ) : ∃ N : ℕ, ∀ t, N ≤ t → m < «next» (terms t) := by
  let g := fun t => «next» (terms t)
  have diff {i j : ℕ} (h : i < j) : g i ≠ g j := by
    intro e
    have mem : g i ∈ terms (i+1) := List.mem_cons_self
    have memj : g j ∈ terms j := e ▸ persists h mem
    exact (valid j).2.1 memj
  have inj : Function.Injective g := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => diff h e.symm) (le_of_not_gt fun h => diff h e)
  have lim : Tendsto g atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (eventually_gt_atTop m))
  exact ⟨N,fun t ht => hN t ht⟩

lemma minimum_at (t m : ℕ) (pos : 0 < m) (unused : m ∉ terms t)
    (ok : ∀ x ∈ (terms t).take m.primeFactorsList.length, 1 < Nat.gcd m x) :
    «next» (terms t) ≤ m := by
  unfold «next»
  exact Nat.sInf_le ⟨pos,unused,ok⟩

lemma fewer (d y : ℕ) (dp : 0 < d) (dv : d ∣ y) (lt : d < y) :
    d.primeFactorsList.length < y.primeFactorsList.length := by
  obtain ⟨j,rfl⟩ := dv
  have hj : 1 < j := by
    by_cases z : 1 < j
    · exact z
    have h : j ≤ 1 := by omega
    have hle := Nat.mul_le_mul (Nat.le_refl d) h
    rw [Nat.mul_one] at hle
    omega
  have nz : j ≠ 0 := by omega
  have hjp := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil j).mpr hj)
  rw [(Nat.perm_primeFactorsList_mul (Nat.ne_of_gt dp) nz).length_eq,List.length_append]
  omega

lemma strip_prime (q y j : ℕ) (hq : q.Prime) (miss : ¬ q ∣ y)
    (h : 1 < Nat.gcd y (q*j)) : 1 < Nat.gcd y j := by
  obtain ⟨f,hf,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  have fy := d.trans (Nat.gcd_dvd_left _ _)
  have yp : 0 < y := Nat.pos_of_ne_zero (fun e => miss (by rw [e]; exact Nat.dvd_zero _))
  rcases hf.dvd_mul.mp (d.trans (Nat.gcd_dvd_right _ _)) with a | b
  · have eq := (Nat.prime_dvd_prime_iff_eq hf hq).mp a
    exact False.elim (miss (eq ▸ fy))
  · exact shares hf yp fy b

/- The argument below uses only elementary properties of primes, factor
counts and finite histories. Histories are newest first. -/
private theorem common_bound (p : Nat) :
    ∃ M : Nat, 0 < M ∧ ∀ j, 0 < j → j ≤ p → j ∣ M := by
  induction p with
  | zero => exact ⟨1, by decide, by intro j hj h; omega⟩
  | succ p ih =>
    obtain ⟨M,hM,b⟩ := ih
    refine ⟨M*(p+1),Nat.mul_pos hM (Nat.succ_pos _),?_⟩
    intro j hj le
    by_cases e : j = p+1
    · rw [e]
      exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (b j hj (by omega)) (Nat.dvd_mul_right _ _)

private theorem via_factor {d m x : Nat} (big : 1 < d) (pos : 0 < m)
    (a : d ∣ m) (b : d ∣ x) : 1 < Nat.gcd m x :=
  Nat.lt_of_lt_of_le big (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x pos) (Nat.dvd_gcd a b))

/-- Two disjoint edges in a late block of four cannot both use small primes
if every multiple of a fixed semiprime is missing. -/
private theorem big_entry (P : Nat → Prop) (w g : Nat → Nat) (L : Nat → List Nat)
    (stepL : ∀ t, L (t+1) = g t :: L t)
    (lim : ∀ B, ∃ N, ∀ t, N ≤ t → B < g t)
    (gp_all : ∀ i, 0 < g i)
    (edge : ∀ t, ∃ f, P f ∧ f ∣ g t ∧ f ∣ g (t+1))
    (prime : ∀ f, P f → 1 < f ∧ w f = 1)
    (pair : ∀ f h, P f → P h → w (f*h) = 2)
    (pick : ∀ t m, 0 < m → m ∉ L t →
      (∀ x ∈ (L t).take (w m), 1 < Nat.gcd m x) → g t ≤ m)
    (history : ∀ t m, m ∈ L t → m ≤ (L t).sum)
    (old : ∀ N t m, m ∈ L t → m ∉ L N → ∃ j, N ≤ j ∧ g j = m)
    (A : Nat) (apos : 0 < A)
    (ban : ∀ t d, 0 < d → A*d ∉ L t)
    (weight : ∀ d, 0 < d → w (A*d) = w d + 2)
    (N B : Nat) : ∃ i, N ≤ i ∧ P (g i) ∧ B < g i := by
  let C := (L N).sum + B
  have bound (t f : Nat) (hf : P f) (left : f ∣ g t) (right : f ∣ g (t+1))
      (no : ¬ ∃ i, N ≤ i ∧ P (g i) ∧ B < g i) : f ≤ C := by
    have mem : f ∈ L (t+2) := by
      rw [stepL]
      by_cases used : f ∈ L (t+1)
      · exact List.mem_cons_of_mem _ used
      obtain ⟨big,one⟩ := prime f hf
      have fp : 0 < f := by omega
      have le := pick (t+1) f fp used (by
        rw [one,stepL,List.take_succ_cons,List.take_zero]
        intro x hx
        have ex : x = g t := by simpa using hx
        rw [ex]
        exact via_factor big fp (Nat.dvd_refl f) left)
      have low := Nat.le_of_dvd (gp_all (t+1)) right
      exact List.mem_cons.mpr (Or.inl (by omega))
    by_cases le : f ≤ C
    · exact le
    have notold : f ∉ L N := fun h => le (Nat.le_trans (history N f h) (Nat.le_add_right _ _))
    obtain ⟨i,hi,eq⟩ := old N (t+2) f mem notold
    exact False.elim (no ⟨i,hi,eq.symm ▸ hf,by unfold C at le; omega⟩)
  apply Classical.byContradiction
  intro no
  obtain ⟨t,ht⟩ := lim (A*(C*C))
  obtain ⟨f,hf,fl,fr⟩ := edge t
  obtain ⟨h,hh,hl,hr⟩ := edge (t+2)
  have fb := bound t f hf fl fr no
  have hb := bound (t+2) h hh hl hr no
  have f1 := (prime f hf).1
  have h1 := (prime h hh).1
  have pos : 0 < f*h := Nat.mul_pos (by omega) (by omega)
  have mp := Nat.mul_pos apos pos
  have df := Nat.dvd_trans (Nat.dvd_mul_right f h) (Nat.dvd_mul_left (f*h) A)
  have dh := Nat.dvd_trans (Nat.dvd_mul_left h f) (Nat.dvd_mul_left (f*h) A)
  have le := pick (t+4) _ mp (ban (t+4) _ pos) (by
    rw [weight _ pos,pair _ _ hf hh,stepL,stepL,stepL,stepL]
    intro x hx
    simp only [List.take_succ_cons,List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact via_factor h1 mp dh hr
    · exact via_factor h1 mp dh hl
    · exact via_factor f1 mp df fr
    · exact via_factor f1 mp df fl)
  have up := Nat.le_trans le (Nat.mul_le_mul (Nat.le_refl A) (Nat.mul_le_mul fb hb))
  exact Nat.not_le_of_lt (ht (t+4) (by omega)) up

/-- A late prime q cannot start a run with all q-cofactors bounded by p
if every multiple of the semiprime A is absent. On leaving the run, compress
the new term y to gcd(y,M), retaining every required common factor. -/
private theorem trapped (w g : Nat → Nat) (L : Nat → List Nat)
    (stepL : ∀ t, L (t+1) = g t :: L t)
    (lim : ∀ B, ∃ N, ∀ t, N ≤ t → B < g t)
    (gp : ∀ t, 0 < g t)
    (validG : ∀ t, ∀ x ∈ (L t).take (w (g t)), 1 < Nat.gcd (g t) x)
    (pick : ∀ t m, 0 < m → m ∉ L t →
      (∀ x ∈ (L t).take (w m), 1 < Nat.gcd m x) → g t ≤ m)
    (less : ∀ d y, 0 < d → d ∣ y → d < y → w d < w y)
    (A : Nat) (apos : 0 < A)
    (ban : ∀ t d, 0 < d → A*d ∉ L t)
    (weight : ∀ d, 0 < d → w (A*d) = w d + 2)
    (p M : Nat) (Mpos0 : 0 < M) (pp : 0 < p) (common : ∀ j, 0 < j → j ≤ p → j ∣ M)
    (i q : Nat) (qbig : 1 < q)
    (qhit : g i = q) (prev : ∀ x ∈ (L i).take 1, q ∣ x)
    (strip : ∀ y j, ¬ q ∣ y → 1 < Nat.gcd y (q*j) → 1 < Nat.gcd y j)
    (only : ∀ y, 1 < Nat.gcd y q → q ∣ y)
    (late : ∀ t, i ≤ t → A*M < g t)
    (pair : w (q*p) = 2) (unused : ∀ t, q*p ∉ L t) : False := by
  have qp : 0 < q := by omega
  have qpp := Nat.mul_pos qp pp
  have bound (t : Nat) (two : ∀ x ∈ (L t).take 2, q ∣ x) : g t ≤ q*p := by
    apply pick t _ qpp (unused t)
    rw [pair]
    exact fun x hx => via_factor qbig qpp (Nat.dvd_mul_right _ _) (two x hx)
  have invG (n : Nat) :
      (∀ x ∈ (L (i+n+1)).take 2, q ∣ x) ∧
      (∀ k, q ∉ (L (i+n+1)).take k →
        ∀ x ∈ (L (i+n+1)).take k, ∃ j, 0 < j ∧ j ≤ p ∧ x = q*j) := by
    induction n with
    | zero =>
      rw [Nat.add_zero,stepL,qhit]
      constructor
      · intro x hx
        rw [List.take_succ_cons] at hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact Nat.dvd_refl _
        · exact prev _ h
      · intro k h x hx
        cases k with
        | zero => exact False.elim (List.not_mem_nil hx)
        | succ k => exact False.elim (h List.mem_cons_self)
    | succ n ih =>
      let t := i+n+1
      have two : ∀ x ∈ (L t).take 2, q ∣ x := ih.1
      have le := bound t two
      have dq : q ∣ g t := by
        apply Classical.byContradiction
        intro miss
        have skip : q ∉ (L t).take (w (g t)) :=
          fun hx => miss (only _ (validG t q hx))
        let d := Nat.gcd (g t) M
        have dp : 0 < d := Nat.gcd_pos_of_pos_left _ (gp t)
        have dy : d ∣ g t := Nat.gcd_dvd_left _ _
        have dM : d ≤ M := by
          have Mpos : 0 < M := Mpos0
          exact Nat.le_of_dvd Mpos (Nat.gcd_dvd_right _ _)
        have gre := late t (by unfold t; omega)
        have mle := Nat.le_mul_of_pos_left M apos
        have small := less d (g t) dp dy (by omega)
        have mp := Nat.mul_pos apos dp
        have dm := Nat.dvd_mul_left d A
        have cov (x : Nat) (hx : x ∈ (L t).take (w (g t))) :
            1 < Nat.gcd (A*d) x ∧ 1 < d := by
          obtain ⟨j,hj,jle,rfl⟩ := ih.2 _ skip x hx
          have shared := strip _ j miss (validG t _ hx)
          have dd : Nat.gcd (g t) j ∣ d :=
            Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
              (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (common j hj jle))
          exact ⟨via_factor shared mp (Nat.dvd_trans dd dm)
            (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ _)),
            Nat.lt_of_lt_of_le shared (Nat.le_of_dvd dp dd)⟩
        have d1 : 1 < d := by
          have wt : 1 ≤ w (g t) := by omega
          have mem : g (i+n) ∈ (L t).take 1 := by
            unfold t
            rw [stepL]
            exact List.mem_cons_self
          exact (cov _ ((List.take_prefix_take_left wt).subset mem)).2
        have nextle := pick (t+1) _ mp (ban (t+1) d dp) (by
          rw [weight d dp,stepL,List.take_succ_cons]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | h
          · exact via_factor d1 mp dm dy
          · exact (cov _ ((List.take_prefix_take_left small).subset h)).1)
        have out := late (t+1) (by unfold t; omega)
        exact Nat.not_le_of_lt out
          (Nat.le_trans nextle (Nat.mul_le_mul (Nat.le_refl A) dM))
      change (∀ x ∈ (L (t+1)).take 2, q ∣ x) ∧
        (∀ k, q ∉ (L (t+1)).take k →
          ∀ x ∈ (L (t+1)).take k, ∃ j, 0 < j ∧ j ≤ p ∧ x = q*j)
      rw [stepL]
      constructor
      · intro x hx
        rw [List.take_succ_cons] at hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact dq
        · exact two _ ((List.take_prefix_take_left (by decide : 1 ≤ 2)).subset h)
      · intro k h x hx
        cases k with
        | zero => exact False.elim (List.not_mem_nil hx)
        | succ k =>
          rw [List.take_succ_cons] at h hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · obtain ⟨j,e⟩ := dq
            have pos := gp t
            rw [e] at le pos
            refine ⟨j,?_,Nat.le_of_mul_le_mul_left le qp,e⟩
            cases j with
            | zero => rw [Nat.mul_zero] at pos; omega
            | succ j => exact Nat.succ_pos _
          · exact ih.2 k (fun he => h (List.mem_cons_of_mem _ he)) _ hmem
  obtain ⟨N,hN⟩ := lim (q*p)
  exact Nat.not_le_of_lt (hN (i+N+1) (by omega)) (bound _ (invG N).1)

/-- Every prime divides arbitrarily late terms. No assumption about returns
to pairs, triples, or longer runs is required. -/
private theorem recurrence (P : Nat → Prop) (w g : Nat → Nat) (L : Nat → List Nat)
    (stepL : ∀ t, L (t+1) = g t :: L t)
    (lim : ∀ B, ∃ N, ∀ t, N ≤ t → B < g t)
    (gp : ∀ t, 0 < g t)
    (edge : ∀ t, ∃ f, P f ∧ f ∣ g t ∧ f ∣ g (t+1))
    (prime : ∀ f, P f → 1 < f ∧ w f = 1)
    (pair : ∀ f h, P f → P h → w (f*h) = 2)
    (pick : ∀ t m, 0 < m → m ∉ L t →
      (∀ x ∈ (L t).take (w m), 1 < Nat.gcd m x) → g t ≤ m)
    (history : ∀ t m, m ∈ L t → m ≤ (L t).sum)
    (old : ∀ N t m, m ∈ L t → m ∉ L N → ∃ j, N ≤ j ∧ g j = m)
    (validG : ∀ t, ∀ x ∈ (L t).take (w (g t)), 1 < Nat.gcd (g t) x)
    (less : ∀ d y, 0 < d → d ∣ y → d < y → w d < w y)
    (fresh : ∀ B, ∃ r, B < r ∧ P r)
    (weight : ∀ p r d, P p → P r → 0 < d → w (p*r*d) = w d + 2)
    (strip : ∀ q y j, P q → ¬ q ∣ y → 1 < Nat.gcd y (q*j) → 1 < Nat.gcd y j)
    (only : ∀ q y, P q → 1 < Nat.gcd y q → q ∣ y)
    (p : Nat) (hp : P p) (N : Nat) : ∃ t, N ≤ t ∧ p ∣ g t := by
  apply Classical.byContradiction
  intro no
  have pp : 0 < p := Nat.lt_trans (by decide) (prime p hp).1
  have forbid (m : Nat) (large : (L N).sum < m) (dv : p ∣ m) (t : Nat) : m ∉ L t := by
    intro mem
    obtain ⟨j,hj,e⟩ := old N t m mem (fun h => Nat.not_le_of_lt large (history _ _ h))
    exact no ⟨j,hj,by rw [e]; exact dv⟩
  obtain ⟨r,rb,hr⟩ := fresh (L N).sum
  have ap := Nat.mul_pos pp (Nat.lt_trans (by decide) (prime r hr).1)
  have ban (t d : Nat) (dp : 0 < d) : p*r*d ∉ L t := by
    apply forbid
    · exact Nat.lt_of_lt_of_le rb (Nat.le_trans (Nat.le_mul_of_pos_left r pp)
        (Nat.le_mul_of_pos_right (p*r) dp))
    · exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have wt := fun d => weight p r d hp hr
  obtain ⟨M,mp,cm⟩ := common_bound p
  obtain ⟨K,hK⟩ := lim (p*r*M)
  obtain ⟨i,hi,hq,large⟩ :=
    big_entry P w g L stepL lim gp edge prime pair pick history old (p*r) ap ban wt
      (K+1) (L N).sum
  have prev : ∀ x ∈ (L i).take 1, g i ∣ x := by
    cases i with
    | zero => omega
    | succ j =>
      obtain ⟨f,hf,fl,fr⟩ := edge j
      have sh := via_factor (prime f hf).1 (gp j) fl fr
      rw [stepL,List.take_succ_cons,List.take_zero]
      intro x hx
      have eq : x = g j := by simpa using hx
      rw [eq]
      exact only _ _ hq sh
  exact trapped w g L stepL lim gp validG pick less (p*r) ap ban wt p M mp pp cm i
    (g i) (prime _ hq).1 rfl prev (fun y j => strip _ y j hq)
    (fun y => only _ y hq) (fun t h => hK _ (by omega)) (pair _ _ hq hp)
    (forbid _ (Nat.lt_of_lt_of_le large (Nat.le_mul_of_pos_right _ pp)) (Nat.dvd_mul_left p _))

theorem recurring_multiples (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ∃ t, N ≤ t ∧ p ∣ «next» (terms t) := by
  refine recurrence Nat.Prime (fun n => n.primeFactorsList.length)
    (fun t => «next» (terms t)) terms (fun _ => rfl) escape (fun t => (valid t).1)
    ?_ ?_ (fun _ _ a b => two_factors a b) minimum_at
    (fun _ _ h => List.le_sum_of_mem h) (fun _ _ _ h n => new_after h n)
    (fun t => (valid t).2.2) fewer ?_ ?_ strip_prime ?_ p hp N
  · intro t
    have h := pair_gcd (t := t+2) (x := «next» (terms (t+1)))
      (y := «next» (terms t)) (l := terms t) rfl
    obtain ⟨f,hf,d⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt h)
    exact ⟨f,hf,d.trans (Nat.gcd_dvd_right _ _),d.trans (Nat.gcd_dvd_left _ _)⟩
  · intro f hf
    exact ⟨hf.one_lt,by rw [Nat.primeFactorsList_prime hf]; rfl⟩
  · intro B
    obtain ⟨r,b,hr⟩ := Nat.exists_infinite_primes (B+1)
    exact ⟨r,b,hr⟩
  · intro u r d hu hr hd
    rw [(Nat.perm_primeFactorsList_mul (Nat.ne_of_gt (Nat.mul_pos hu.pos hr.pos)) (Nat.ne_of_gt hd)).length_eq,
      List.length_append,two_factors hu hr,Nat.add_comm]
  · intro q y hq h
    exact power_test (k := 1) hq (by rw [pow_one,Nat.gcd_comm]; exact h)

/-- Every prime occurs as a term, without either growth hypothesis. -/
theorem prime_hit (p : ℕ) (hp : p.Prime) : ∃ t, p ∈ terms t := by
  obtain ⟨N,hN⟩ := escape p
  obtain ⟨t,ht,d⟩ := recurring_multiples p hp N
  refine ⟨t+1,?_⟩
  apply Classical.byContradiction
  intro miss
  apply Nat.not_le_of_lt (hN (t+1) (by omega))
  apply minimum_at _ _ hp.pos miss
  rw [Nat.primeFactorsList_prime hp,List.length_cons,List.length_nil,terms]
  intro x hx
  have e : x = «next» (terms t) := by simpa using hx
  rw [e]
  exact shares hp hp.pos (Nat.dvd_refl p) d

/-- If p itself was just chosen, p and its predecessor are multiples
of p. The next value is a multiple of p too. -/
lemma flank (p t : ℕ) (hp : p.Prime) (e : «next» (terms t) = p) :
    (∀ x ∈ (terms (t+1)).take 2, p ∣ x) ∧ p ∣ «next» (terms (t+1)) := by
  obtain ⟨x,y,l,shape,_⟩ := adjacent t
  have left : terms (t+1) = p::x::y::l := by rw [terms,e,shape]
  have right : terms (t+2) = «next» (terms (t+1)) :: p :: terms t := by
    rw [terms]
    exact congrArg (List.cons _) (show terms (t+1) = p :: terms t by rw [terms,e])
  have dx := power_test (k := 1) (x := x) hp (by rw [Nat.pow_one]; exact pair_gcd left)
  constructor
  · rw [left]
    intro z hz
    simp only [List.take_succ_cons,List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact Nat.dvd_refl _
    · exact dx
  · exact power_test (k := 1) hp (by rw [Nat.pow_one,Nat.gcd_comm]; exact pair_gcd right)

/-- When a multiple of p is selected after a pair of multiples, an
unused p*r bounds its cofactor by r. -/
lemma cofactor_bound (p r t : ℕ) (hp : p.Prime) (hr : r.Prime)
    (two : ∀ x ∈ (terms t).take 2, p ∣ x) (d : p ∣ «next» (terms t))
    (miss : p*r ∉ terms t) :
    ∃ j, 0 < j ∧ j ≤ r ∧ p*j ∉ terms t ∧ «next» (terms t) = p*j := by
  have mp := Nat.mul_pos hp.pos hr.pos
  have le := minimum_at t _ mp miss (by
    rw [two_factors hp hr]
    exact fun x hx => shares hp mp (Nat.dvd_mul_right _ _) (two x hx))
  obtain ⟨j,e⟩ := d
  have pos := (valid t).1
  have fresh := (valid t).2.1
  rw [e] at pos fresh le
  refine ⟨j,?_,Nat.le_of_mul_le_mul_left le hp.pos,fresh,e⟩
  cases j with
  | zero => rw [Nat.mul_zero] at pos; omega
  | succ j => exact Nat.succ_pos _

lemma after_double (p t : ℕ) (hp : p.Prime) (e : «next» (terms t) = p)
    (f : «next» (terms (t+1)) = p*2) : p ∣ «next» (terms (t+2)) := by
  let y := «next» (terms (t+2))
  have shape : terms (t+2) = p*2 :: p :: terms t := by
    rw [terms,f,terms,e]
  have right : terms (t+3) = y :: p*2 :: p :: terms t := congrArg (List.cons y) shape
  apply Classical.byContradiction
  intro miss
  have g := strip_prime p y 2 hp miss (pair_gcd right)
  have dy := power_test (p := 2) (k := 1) (x := y) Nat.prime_two
    (by rw [Nat.pow_one,Nat.gcd_comm]; exact g)
  have pos : 0 < y := (valid (t+2)).1
  have ne : y ≠ 2 := by
    intro h
    have old : 2 ∈ terms (t+2) := persists (Nat.zero_le _) (by change 2 ∈ [4,2,1]; decide)
    exact (valid (t+2)).2.1 (show y ∈ terms (t+2) by rw [h]; exact old)
  have le := Nat.le_of_dvd pos dy
  have count := fewer 2 y (by decide) dy (by omega)
  rw [Nat.primeFactorsList_prime Nat.prime_two,List.length_cons,List.length_nil] at count
  have mem : p ∈ (terms (t+2)).take 2 := by
    rw [shape,List.take_succ_cons,List.take_succ_cons]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have h := (valid (t+2)).2.2 p ((List.take_prefix_take_left count).subset mem)
  exact miss (power_test (k := 1) hp (by rw [Nat.pow_one,Nat.gcd_comm]; exact h))

lemma small_products (p t : ℕ) (hp : p.Prime) (e : «next» (terms t) = p) :
    p*2 ∈ terms (t+2) ∧ p*3 ∈ terms (t+3) := by
  have prev : p ∈ terms (t+1) := by rw [terms,e]; exact List.mem_cons_self
  obtain ⟨two,d⟩ := flank p t hp e
  have double : p*2 ∈ terms (t+2) := by
    by_cases h : p*2 ∈ terms (t+1)
    · exact List.mem_cons_of_mem _ h
    obtain ⟨j,a,b,n,f⟩ := cofactor_bound _ _ _ hp Nat.prime_two two d h
    have ne : j ≠ 1 := fun je => n (by rw [je,Nat.mul_one]; exact prev)
    rw [terms,f,show j = 2 by omega]
    exact List.mem_cons_self
  refine ⟨double,?_⟩
  by_cases h : p*3 ∈ terms (t+2)
  · exact List.mem_cons_of_mem _ h
  have h' : p*3 ∉ terms (t+1) := fun m => h (List.mem_cons_of_mem _ m)
  obtain ⟨j,a,b,n,f⟩ := cofactor_bound _ _ _ hp Nat.prime_three two d h'
  have ne : j ≠ 1 := fun je => n (by rw [je,Nat.mul_one]; exact prev)
  have ne3 : j ≠ 3 := by
    intro je
    apply h
    rw [terms,f,je]
    exact List.mem_cons_self
  rw [show j = 2 by omega] at f
  have newtwo : ∀ x ∈ (terms (t+2)).take 2, p ∣ x := by
    rw [terms,f,terms,e]
    intro x hx
    simp only [List.take_succ_cons,List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_refl _
  obtain ⟨k,c,l,u,z⟩ := cofactor_bound _ _ _ hp Nat.prime_three newtwo (after_double p t hp e f) h
  have k1 : k ≠ 1 := fun he => u (by rw [he,Nat.mul_one]; exact List.mem_cons_of_mem _ prev)
  have k2 : k ≠ 2 := fun he => u (by rw [he]; exact double)
  rw [terms,z,show k = 3 by omega]
  exact List.mem_cons_self

lemma entry_after_seed (p : ℕ) (hp : p.Prime) (ne : p ≠ 2) :
    ∃ t, «next» (terms t) = p := by
  have out : p ∉ terms 0 := by
    change p ∉ [4,2,1]
    intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with e | e | e
    · have dv : 2 ∣ p := by rw [e]; decide
      exact ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp dv).symm
    · exact ne e
    · have := hp.one_lt
      omega
  obtain ⟨t,mem⟩ := prime_hit p hp
  obtain ⟨j,_,h⟩ := new_after mem out
  exact ⟨j,h⟩

/-- Two infinite families of composites are unconditionally present. -/
theorem double_and_triple (p : ℕ) (hp : p.Prime) :
    (∃ t, p*2 ∈ terms t) ∧ (∃ t, p*3 ∈ terms t) := by
  by_cases e : p = 2
  · obtain ⟨j,h⟩ := entry_after_seed 3 Nat.prime_three (by decide)
    rw [e,Nat.mul_comm 2 3]
    exact ⟨⟨0,by change 4 ∈ [4,2,1]; decide⟩,⟨j+2,(small_products 3 j Nat.prime_three h).1⟩⟩
  obtain ⟨t,h⟩ := entry_after_seed p hp e
  have pair := small_products p t hp h
  exact ⟨⟨t+2,pair.1⟩,⟨t+3,pair.2⟩⟩

/-- At the selection of p^k every smaller multiple of p with at most
k prime factors is already in the history. -/
theorem before_power (p k t m : ℕ) (hp : p.Prime) (hm : 0 < m) (d : p ∣ m)
    (size : m < p^k) (count : m.primeFactorsList.length ≤ k)
    (e : «next» (terms t) = p^k) : m ∈ terms t := by
  have rule := (valid t).2.2
  rw [e,hp.primeFactorsList_pow,List.length_replicate] at rule
  apply Classical.byContradiction
  intro miss
  have le := minimum_at t m hm miss (by
    intro x hx
    exact shares hp hm d (power_test hp (rule x ((List.take_prefix_take_left count).subset hx))))
  rw [e] at le
  exact Nat.not_le_of_lt size le

lemma higher (start : H1) (grow : H2) (p : ℕ) (hp : p.Prime) (B : ℕ) :
    ∃ k, B+2 ≤ k ∧ ∃ t, p^k ∈ terms t := by
  induction B with
  | zero =>
    refine ⟨2,Nat.le_refl _,?_⟩
    by_cases large : 3 < p
    · exact start p hp large (prime_hit p hp)
    have := hp.two_le
    rw [show p^2 = p*p by rw [Nat.pow_succ,Nat.pow_one]]
    have cases23 : p = 2 ∨ p = 3 := by omega
    rcases cases23 with e | e
    · rw [e]
      exact (double_and_triple 2 Nat.prime_two).1
    · rw [e]
      exact (double_and_triple 3 Nat.prime_three).2
  | succ B ih =>
    obtain ⟨k,b,h⟩ := ih
    obtain ⟨l,lt,mem⟩ := grow p k hp (by omega) h
    exact ⟨l,by omega,mem⟩

lemma cover (start : H1) (grow : H2) (m : ℕ) (hm : 0 < m) : ∃ t, m ∈ terms t := by
  by_cases one : m = 1
  · exact ⟨0,one.symm ▸ seed 0⟩
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨k,b,t,mem⟩ := higher start grow p hp (m + m.primeFactorsList.length + 4)
  have mk : m < p^k :=
    Nat.lt_of_lt_of_le (by omega : m < k)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.two_le _))
  have big : 4 < p^k :=
    Nat.lt_of_lt_of_le (by omega : 4 < k)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.two_le _))
  have miss : p^k ∉ terms 0 := by
    change p^k ∉ [4,2,1]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  obtain ⟨j,_,e⟩ := new_after mem miss
  exact ⟨j,before_power p k j m hp hm d mk (by omega) e⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356851.main := by
  intro start grow
  refine ⟨into,injects,?_⟩
  intro m hm
  obtain ⟨t,mem⟩ := cover start grow m hm
  obtain ⟨i,h,e⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr mem)
  exact ⟨i+1,Nat.succ_pos _,(read_at t i h).trans e⟩

end OMA.R_oeis_a356851_R3
