import OMAReductions.R_oeis_a362855_R1

/-!
# Prime support records in A362855

By @pankajarm. Target due to @perturbedmuffin. The elementary table lemmas
through eligible are adapted from @i-qedaudit, reductions/oeis-a362855.R1.H2.R1.lean
(receipt 21610). @retiredrats used bit masks for numerical work in desk note 1237598.

A step with controller k and output z certifies *every* positive multiple
of k up to z. For x at least four, the largest output from all controllers
dividing x is therefore an exact membership test. Increasing prime support
only increases that record. No factorization of the large outputs is needed.

It suffices to check only transitions that insert a prime or a powerful
number v. At a cutoff s where every such smaller number except v has
been covered, only test m between v and s for which no larger number
below s has prime support contained in that of m. The two hypotheses
are inequalities for the records strictly BEFORE insertion. Neither
refers to the least missing number.
-/

namespace OMA.R_oeis_a362855_R1_H3_R1

open OMA.S_oeis_a362855 Finset
private lemma controller_pos (x y : ℕ) : 0 < kOf x y := by
  unfold kOf
  exact Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos

private lemma controller_dvd_iff {x y m : ℕ} (hm : m ≠ 0) :
    kOf x y ∣ m ↔ ∀ p ∈ x.primeFactors, ¬ p ∣ y → p ∣ m := by
  constructor
  · intro hd p hp hy
    have hmem : p ∈ (x.primeFactors.filter fun z => ¬ z ∣ y) := Finset.mem_filter.mpr ⟨hp,hy⟩
    exact (Finset.dvd_prod_of_mem id hmem).trans hd
  · intro h
    have hs : (x.primeFactors.filter fun p => ¬ p ∣ y) ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hx).1,h p hx hy,hm⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd m)

private lemma le_sum_of_entry {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · exact (ih h).trans (by simp)

private lemma selection (L : List ℕ) :
    0 < next L ∧ next L ∉ L ∧
      kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0) ∣ next L := by
  let k := kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0)
  have hk : 0 < k := controller_pos _ _
  have hb : L.sum < k*(L.sum+1) := by
    have := Nat.mul_le_mul_right (L.sum+1) (show 1 ≤ k from hk)
    simpa using (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by simpa using this : L.sum+1 ≤ k*(L.sum+1)))
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧ k ∣ m})
  exact ⟨k*(L.sum+1),by omega,fun hn => hb.not_ge (le_sum_of_entry hn),dvd_mul_right k _⟩

private lemma size_tab (n : ℕ) : (tab n).length = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma tab_stable {u v i : ℕ} (huv : u ≤ v) (hi : i < (tab u).length) :
    (tab v).getD i 0 = (tab u).getD i 0 := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v hv ih =>
    rw [tab, List.getD_append, ih]
    rw [size_tab] at *
    omega

private lemma value_tab {n i : ℕ} (hi : i < n+3) : (tab n).getD i 0 = a (i+1) := by
  change _ = (tab (i+1)).getD i 0
  rcases le_total n (i+1) with h|h
  · exact (tab_stable h (by simpa [size_tab] using hi)).symm
  · exact tab_stable h (by rw [size_tab]; omega)

private lemma history_iff {v n : ℕ} :
    v ∈ tab n ↔ ∃ i, 1 ≤ i ∧ i ≤ n+3 ∧ a i = v := by
  constructor
  · intro hv
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hv
    have hj' := hj
    rw [size_tab] at hj'
    exact ⟨j+1,by omega,by omega,(value_tab hj').symm.trans ((List.getD_eq_getElem _ 0 hj).trans he)⟩
  · rintro ⟨i,hi,hj,he⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hj' : j < n+3 := by omega
    have hj'' : j < (tab n).length := by rwa [size_tab]
    rw [← he, ← value_tab hj', List.getD_eq_getElem _ 0 hj'']
    exact List.getElem_mem _

private lemma next_eq_term (n : ℕ) : next (tab n) = a (n+4) := by
  have he := value_tab (n := n+1) (i := n+3) (by omega)
  rw [tab, List.getD_append_right, size_tab, Nat.sub_self] at he
  · exact he
  · rw [size_tab]

private lemma selected (n : ℕ) :
    0 < a (n+4) ∧ a (n+4) ∉ tab n ∧ kOf (a (n+2)) (a (n+3)) ∣ a (n+4) := by
  have h := selection (tab n)
  rw [next_eq_term, size_tab, show n+3-2=n+1 by omega, show n+3-1=n+2 by omega,
    value_tab (show n+1<n+3 by omega), value_tab (show n+2<n+3 by omega)] at h
  exact h

private lemma eligible {n m : ℕ} (hm : 0 < m) (hnew : m ∉ tab n)
    (hdiv : kOf (a (n+2)) (a (n+3)) ∣ m) : a (n+4) ≤ m := by
  rw [← next_eq_term]
  apply Nat.sInf_le
  refine ⟨hm,hnew,?_⟩
  rw [size_tab, show n+3-2=n+1 by omega, show n+3-1=n+2 by omega,
    value_tab (show n+1<n+3 by omega), value_tab (show n+2<n+3 by omega)]
  exact hdiv

private lemma enter {n x : ℕ} :
    x ∈ tab (n+1) ↔ x ∈ tab n ∨ x = a (n+4) := by
  rw [tab, List.mem_append, List.mem_singleton, next_eq_term]

private lemma past {n j : ℕ} (hj : j < n) (x : ℕ) (hx : x ∈ tab j) : x ∈ tab n := by
  obtain ⟨i,h1,h2,h3⟩ := history_iff.mp hx
  exact history_iff.mpr ⟨i,h1,by omega,h3⟩

private lemma attained {n x : ℕ} (hx : 4 ≤ x) (h : x ∈ tab n) :
    ∃ j < n, x = a (j+4) := by
  obtain ⟨i,hi,hb,he⟩ := history_iff.mp h
  have hi4 : 4 ≤ i := by
    by_contra! hlt
    have h0 := (history_iff (n:=0) (v:=x)).mpr ⟨i,hi,by omega,he⟩
    simp [tab] at h0
    omega
  exact ⟨i-4,by omega,by rw [Nat.sub_add_cancel hi4,he]⟩

private lemma record_iff (n x : ℕ) (hx : 4 ≤ x) :
    x ∈ tab n ↔ x ≤ (range n).sup (fun i =>
      if kOf (a (i+2)) (a (i+3)) ∣ x then a (i+4) else 0) := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := attained hx h
    exact le_trans (by rw [if_pos (selected j).2.2]) (le_sup (f:=fun i =>
      if kOf (a (i+2)) (a (i+3)) ∣ a (j+4) then a (i+4) else 0) (mem_range.mpr hj))
  · intro h
    by_contra he
    have u : (range n).sup (fun i =>
        if kOf (a (i+2)) (a (i+3)) ∣ x then a (i+4) else 0) ≤ x-1 := by
      apply Finset.sup_le
      intro i hi
      have lt := mem_range.mp hi
      split
      · next hd =>
        have hle := eligible (n:=i) (by omega : 0 < x) (fun w => he (past lt x w)) hd
        have hne : a (i+4) ≠ x := fun heq =>
          he (history_iff.mpr ⟨i+4,by omega,by omega,heq⟩)
        omega
      · omega
    omega

private lemma lift_support {n x y : ℕ} (hx : 4 ≤ x) (hlt : x < y)
    (hy : y ∈ tab n) (sub : ∀ p : ℕ, p.Prime → p ∣ y → p ∣ x) : x ∈ tab n := by
  obtain ⟨j,hj,rfl⟩ := attained (by omega : 4 ≤ y) hy
  have hd : kOf (a (j+2)) (a (j+3)) ∣ x := by
    rw [controller_dvd_iff (by omega : x ≠ 0)]
    intro p hp hn
    refine sub p (Nat.mem_primeFactors.mp hp).1 ?_
    exact (controller_dvd_iff (selected j).1.ne').mp (selected j).2.2 p hp hn
  by_contra hn
  exact hlt.not_ge (eligible (n:=j) (by omega : 0 < x) (fun u => hn (past hj x u)) hd)

private lemma four : Powerful 4 := by
  intro p hp hd
  have h : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 by exact hd)
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
  subst p
  decide

/-- Only prime insertion times. The threshold must already hold beforehand. -/
def H1 : Prop :=
  ∀ n s : ℕ,
    let B := fun x : ℕ => (range n).sup (fun i =>
      if kOf (a (i+2)) (a (i+3)) ∣ x then a (i+4) else 0)
    let v := a (n+4)
    4 ≤ v → v < s → v.Prime → (s.Prime ∨ Powerful s) →
    (∀ d : ℕ, 4 ≤ d → d < s → d ≠ v → (d.Prime ∨ Powerful d) → d ≤ B d) →
    ∀ m : ℕ, v < m → m < s → ¬m.Prime → ¬Powerful m →
      (∀ y : ℕ, m < y → y < s → ∃ p : ℕ, p.Prime ∧ p ∣ y ∧ ¬p ∣ m) →
      m ≤ B m

/-- The corresponding test only at powerful insertions. -/
def H2 : Prop :=
  ∀ n s : ℕ,
    let B := fun x : ℕ => (range n).sup (fun i =>
      if kOf (a (i+2)) (a (i+3)) ∣ x then a (i+4) else 0)
    let v := a (n+4)
    4 ≤ v → v < s → Powerful v → (s.Prime ∨ Powerful s) →
    (∀ d : ℕ, 4 ≤ d → d < s → d ≠ v → (d.Prime ∨ Powerful d) → d ≤ B d) →
    ∀ m : ℕ, v < m → m < s → ¬m.Prime → ¬Powerful m →
      (∀ y : ℕ, m < y → y < s → ∃ p : ℕ, p.Prime ∧ p ∣ y ∧ ¬p ∣ m) →
      m ≤ B m


theorem main : H1 → H2 → OMA.R_oeis_a362855_R1.H3 := by
  classical
  intro hp hu t ht
  have cover (n : ℕ) :
      ∀ s : ℕ, (s.Prime ∨ Powerful s) →
        (∀ d : ℕ, 4 ≤ d → d < s → (d.Prime ∨ Powerful d) → d ∈ tab n) →
        ∀ m : ℕ, 4 ≤ m → m < s → m ∈ tab n := by
    classical
    induction n with
    | zero =>
      intro s hs h m hm lt
      have hf := h 4 le_rfl (by omega) (Or.inr four)
      simp [tab] at hf
    | succ n ih =>
      intro s hs h m hm lt
      by_cases old : ∀ d : ℕ, 4 ≤ d → d < s → (d.Prime ∨ Powerful d) → d ∈ tab n
      · exact enter.mpr (.inl (ih s hs old m hm lt))
      push Not at old
      obtain ⟨v,hv,hvs,hkind,hfresh⟩ := old
      have ev := (enter.mp (h v hv hvs hkind)).resolve_left hfresh
      subst v
      have known (d : ℕ) (hd : 4 ≤ d) (hds : d < s) (ne : d ≠ a (n+4))
          (hdg : d.Prime ∨ Powerful d) : d ∈ tab n :=
        (enter.mp (h d hd hds hdg)).resolve_right ne
      have first := ih _ hkind (fun d hd hl => known d hd (by omega) hl.ne)
      by_contra hmiss
      let gaps := (Ico 4 s).filter (fun d => d ∉ tab (n+1))
      have mem : m ∈ gaps := mem_filter.mpr ⟨mem_Ico.mpr ⟨hm,lt⟩,hmiss⟩
      let t := gaps.max' ⟨m,mem⟩
      obtain ⟨ht,htmiss⟩ := mem_filter.mp (show t ∈ gaps from max'_mem _ _)
      obtain ⟨ht4,hts⟩ := mem_Ico.mp ht
      have tv : a (n+4) < t := by
        rcases lt_trichotomy t (a (n+4)) with hl|he|hg
        · exact (htmiss (enter.mpr (.inl (first t ht4 hl)))).elim
        · exact (htmiss (enter.mpr (.inr he))).elim
        · exact hg
      have fr (y : ℕ) (hyt : t < y) (hys : y < s) : ∃ p : ℕ, p.Prime ∧ p ∣ y ∧ ¬p ∣ t := by
        by_contra! hsupp
        have hy : y ∈ tab (n+1) := by
          by_contra ne
          have f : y ∈ gaps := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hys⟩,ne⟩
          exact hyt.not_ge (le_max' gaps y f)
        exact htmiss (lift_support ht4 hyt hy hsupp)
      have np : ¬ t.Prime := fun ht => htmiss (h t ht4 hts (.inl ht))
      have nu : ¬ Powerful t := fun ht => htmiss (h t ht4 hts (.inr ht))
      apply htmiss
      apply enter.mpr
      apply Or.inl
      apply (record_iff n t ht4).mpr
      rcases hkind with hvp|hvu
      · exact hp n s hv hvs hvp hs (fun d hd lt ne hk =>
          (record_iff n d hd).mp (known d hd lt ne hk)) t tv hts np nu fr
      · exact hu n s hv hvs hvu hs (fun d hd lt ne hk =>
          (record_iff n d hd).mp (known d hd lt ne hk)) t tv hts np nu fr
  let missing := {m : ℕ | 0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → a i ≠ m}
  let M := sInf missing
  change M.Prime ∨ Powerful M
  have ex : missing.Nonempty := by
    refine ⟨(tab t).sum+1,by omega,fun i hi hit he => ?_⟩
    have hv : a i ∈ tab t := history_iff.mpr ⟨i,hi,by omega,rfl⟩
    have hh := le_sum_of_entry hv
    omega
  have hM : 0 < M ∧ ∀ i, 1 ≤ i → i ≤ t → a i ≠ M := Nat.sInf_mem ex
  have seen (d : ℕ) (hd : 0 < d) (lt : d < M) : ∃ i, 1 ≤ i ∧ i ≤ t ∧ a i = d := by
    by_contra! hn
    exact lt.not_ge (Nat.sInf_le (s:=missing) ⟨hd,hn⟩)
  have se1 : a 1 = 1 := (value_tab (n:=0) (i:=0) (by decide)).symm
  have se2 : a 2 = 2 := (value_tab (n:=0) (i:=1) (by decide)).symm
  have se3 : a 3 = 3 := (value_tab (n:=0) (i:=2) (by decide)).symm
  have h2 : 2 ≤ M := by
    have := hM.2 1 le_rfl ht
    omega
  by_cases h3 : M ≤ 3
  · left
    interval_cases M <;> decide
  have ht3 : 3 ≤ t := by
    obtain ⟨i,h1,h2,h3⟩ := seen 3 (by decide) (by omega)
    have hne : i ≠ 1 := fun h => by rw [h,se1] at h3; omega
    have hne' : i ≠ 2 := fun h => by rw [h,se2] at h3; omega
    omega
  by_contra hbad
  have ns : ∃ s : ℕ, M < s ∧ (s.Prime ∨ Powerful s) := by
    obtain ⟨p,hl,pr⟩ := Nat.exists_infinite_primes (M+1)
    exact ⟨p,hl,.inl pr⟩
  obtain ⟨hm,sp⟩ := Nat.find_spec ns
  have hd (d : ℕ) (lo : 4 ≤ d) (hi : d < Nat.find ns) (good : d.Prime ∨ Powerful d) :
      d ∈ tab (t-3) := by
    have hle : d ≤ M := le_of_not_gt fun h => (Nat.find_min ns hi) ⟨h,good⟩
    have hne : d ≠ M := fun he => hbad (he ▸ good)
    obtain ⟨i,h1,h2,he⟩ := seen d (by omega) (by omega)
    exact history_iff.mpr ⟨i,h1,by omega,he⟩
  have ins := cover (t-3) _ sp hd M (by omega) hm
  obtain ⟨i,h1,h2,he⟩ := history_iff.mp ins
  exact hM.2 i h1 (by omega) he

end OMA.R_oeis_a362855_R1_H3_R1
