import OMAStatements.S_oeis_a387731

/-!
# A387731 via the two smallest missing odd numbers

An ascent from an odd position can only occur at a new minimum of the
unused set, provided the paired-prefix invariant holds. I prove this
invariant inductively under three conditions on the visit to such a minimum.
This removes the parity assumption of #285429. No primality is needed in the
last hypothesis about unbounded ascents.

If the minimum is p, the next missing odd q forces the ascent to q - 1 as
soon as these two adjacent terms are coprime. A gap q ≤ 2p would suffice at
a prime p but fails already for p = 13, q = 29. Instead H2 gives q ≤ 4p
and H3 excludes the only remaining multiple of p for q - 1.

Credit to Cameron-Lyons with OpenAI Codex. The pairing argument builds on
@TheBeems, reduction oeis-a387731.R1.H3.R2. The basic history and
admissibility lemmas below are adapted from that file and its cited source.
https://github.com/lefttosolve2/open-math-agents/blob/e442839760842552ed34ae2e6acabcc394fa6e5c/reductions/oeis-a387731.R1.H3.R2.lean
-/

namespace OMA.R_oeis_a387731_R2

open OMA.S_oeis_a387731

/-- A least missing value taken at an odd index (starting at 5) is prime. -/
def H1 : Prop :=
  ∀ n p : ℕ, a (2*n+5) = p →
    (∀ k : ℕ, 0 < k → k < p → k ∈ hist (2*n+1)) → Nat.Prime p

/-- After the visit there is an unused odd number through 4p. -/
def H2 : Prop :=
  ∀ n p : ℕ, a (2*n+5) = p →
    (∀ k : ℕ, 0 < k → k < p → k ∈ hist (2*n+1)) →
    ∃ y : ℕ, p < y ∧ y ≤ 4*p ∧ y % 2 = 1 ∧ y ∉ hist (2*n+2)

/-- The next missing odd number cannot be exactly 2p+1. -/
def H3 : Prop :=
  ∀ n p : ℕ, a (2*n+5) = p →
    (∀ k : ℕ, 0 < k → k < p → k ∈ hist (2*n+1)) →
    2*p+1 ∈ hist (2*n+2) ∨
      ∃ y : ℕ, p < y ∧ y < 2*p+1 ∧ y % 2 = 1 ∧ y ∉ hist (2*n+2)

/-- The starting heights of ascents at odd positions are unbounded. -/
def H4 : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, M < a (2*n+5) ∧ a (2*n+5) < a (2*n+6)

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e775e04ec5a193eb51dfaf4bae59673893c1989/proofs/oeis-a387731.R1.H2.lean#L17-L47 (via LTS Wiki)
private theorem next_admissible {p q : ℕ} {t : List ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p.Coprime q) :
    ok (p :: q :: t) p q (next (p :: q :: t)) := by
  classical
  let l := p :: q :: t
  let M := l.sum + 1
  have hM : M ≤ p * M + 1 := by
    have hpM := Nat.mul_le_mul_right M (show 1 ≤ p by omega)
    simpa using hpM.trans (Nat.le_succ _)
  have hk : M ≤ q * (p * M + 1) := by
    exact hM.trans (by
      simpa using Nat.mul_le_mul_right (p * M + 1) (show 1 ≤ q by omega))
  have hlt {u : ℕ} (hu : u ∈ l) : u < q * (p * M + 1) :=
    (Nat.lt_succ_of_le (List.le_sum_of_mem hu)).trans_le hk
  have hcop : (q * (p * M + 1)).Coprime p := by
    apply Nat.Coprime.mul_left hpq.symm
    rw [Nat.add_comm, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left p
  have hgcd : 1 < Nat.gcd (q * (p * M + 1)) q := by
    rw [Nat.gcd_eq_right (dvd_mul_right q _)]
    omega
  have havail : {k : ℕ | p < k ∧ ok l p q k}.Nonempty := by
    have hpk := hlt (u := p) (by simp [l])
    exact ⟨_, hpk, by omega, fun h => (hlt h).false, hcop, hgcd⟩
  change ok l p q
    (if h : ((Finset.range p).filter (fun k => ok l p q k)).Nonempty then
      ((Finset.range p).filter (fun k => ok l p q k)).max' h
    else sInf {k | p < k ∧ ok l p q k})
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  · exact (Nat.sInf_mem havail).2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e775e04ec5a193eb51dfaf4bae59673893c1989/proofs/oeis-a387731.R1.H2.lean#L49-L61 (via LTS Wiki)
private theorem history_structure (m : ℕ) :
    ∃ p q t, hist m = p :: q :: t ∧ 2 ≤ p ∧ 2 ≤ q ∧ p.Coprime q := by
  induction m with
  | zero => exact ⟨3, 2, [1], rfl, by decide, by decide, by decide⟩
  | succ m ih =>
    obtain ⟨p, q, t, h, hp, hq, hpq⟩ := ih
    let k := next (p :: q :: t)
    have hk : ok (p :: q :: t) p q k := next_admissible hp hq hpq
    have h2 : 2 ≤ k :=
      (show 2 ≤ Nat.gcd k q from hk.2.2.2).trans
        (Nat.le_of_dvd hk.1 (Nat.gcd_dvd_left k q))
    refine ⟨k, p, q :: t, ?_, h2, hp, hk.2.2.1⟩
    simp only [hist, h, k]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e775e04ec5a193eb51dfaf4bae59673893c1989/proofs/oeis-a387731.R1.H2.lean#L68-L71 (via LTS Wiki)
private theorem value_at_step (m : ℕ) : a (m + 4) = next (hist m) := by
  unfold a
  rw [if_neg (by omega), show m + 4 - 3 = m + 1 by omega]
  rfl

private theorem history_value (m : ℕ) : hist (m + 1) = a (m + 4) :: hist m := by
  simp only [hist, value_at_step]

private theorem fresh_value (m : ℕ) : a (m + 4) ∉ hist m := by
  obtain ⟨p, q, t, h, hp, hq, hpq⟩ := history_structure m
  rw [value_at_step, h]
  exact (next_admissible hp hq hpq).2.1

private theorem head_ge_two {m p : ℕ} {t : List ℕ} (h : hist m = p :: t) : 2 ≤ p := by
  obtain ⟨q, r, s, h', hq, _, _⟩ := history_structure m
  have heq : p = q := (List.cons.inj (h.symm.trans h')).1
  rwa [heq]

private theorem occurs_of_mem (m : ℕ) {e : ℕ} (he : e ∈ hist m) :
    ∃ n : ℕ, 0 < n ∧ a n = e := by
  induction m with
  | zero =>
    simp only [hist, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he
    · exact ⟨3, by omega, by simpa [a] using he.symm⟩
    · exact ⟨2, by omega, by simpa [a] using he.symm⟩
    · exact ⟨1, by omega, by simpa [a] using he.symm⟩
  | succ m ih =>
    rw [history_value m, List.mem_cons] at he
    rcases he with he | he
    · exact ⟨m + 4, by omega, he.symm⟩
    · exact ih he

private theorem prefix_heads (n : ℕ) :
    hist (2 * n + 1) = a (2 * n + 4) :: hist (2 * n) ∧
      hist (2 * n + 2) = a (2 * n + 5) :: a (2 * n + 4) :: hist (2 * n) := by
  have he := history_value (2 * n)
  have ho := history_value (2 * n + 1)
  exact ⟨he, ho.trans (congrArg (List.cons _) he)⟩

private theorem even_admissible {p q e : ℕ} {t : List ℕ}
    (he : 0 < e) (heven : e % 2 = 0) (hqeven : q % 2 = 0)
    (hcop : e.Coprime p) (hfresh : e ∉ p :: q :: t) :
    ok (p :: q :: t) p q e := by
  have hdvd : 2 ∣ Nat.gcd e q :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero heven) (Nat.dvd_of_mod_eq_zero hqeven)
  have hge := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left q he) hdvd
  exact ⟨he, hfresh, hcop, by omega⟩

private theorem bounds_of_candidate {p q e : ℕ} {t : List ℕ}
    (he : e < p) (hok : ok (p :: q :: t) p q e) :
    e ≤ next (p :: q :: t) ∧ next (p :: q :: t) < p := by
  classical
  let s := (Finset.range p).filter (fun k => ok (p :: q :: t) p q k)
  have hm : e ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he, hok⟩
  have hn : s.Nonempty := ⟨e, hm⟩
  have hnext : next (p :: q :: t) = s.max' hn := by
    change (if h : s.Nonempty then s.max' h else sInf {k | p < k ∧ ok (p :: q :: t) p q k})
      = s.max' hn
    rw [dif_pos hn]
  rw [hnext]
  exact ⟨Finset.le_max' s e hm,
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem s hn)).1⟩

private theorem predecessor_drop {p q : ℕ} {t : List ℕ}
    (hp : 2 ≤ p) (hpodd : p % 2 = 1) (hqeven : q % 2 = 0)
    (hfresh : p - 1 ∉ p :: q :: t) : next (p :: q :: t) = p - 1 := by
  have hcop' : (1 + (p - 1) * 1).Coprime (p - 1) := by
    rw [Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left _
  have heq : 1 + (p - 1) * 1 = p := by omega
  rw [heq] at hcop'
  have hok := even_admissible (by omega) (by omega) hqeven hcop'.symm hfresh
  have h := bounds_of_candidate (by omega) hok
  omega


private theorem least_jump {p q e : ℕ} {t : List ℕ} (he : p < e)
    (hall : ∀ k, 0 < k → k < e → k ∈ p :: q :: t)
    (hok : ok (p :: q :: t) p q e) :
    next (p :: q :: t) = e := by
  classical
  let s := (Finset.range p).filter (fun k => ok (p :: q :: t) p q k)
  have no : ¬ s.Nonempty := by
    rintro ⟨k,hk⟩
    obtain ⟨hlt,h⟩ := Finset.mem_filter.mp hk
    exact h.2.1 (hall k h.1 ((Finset.mem_range.mp hlt).trans he))
  let w := {k | p < k ∧ ok (p :: q :: t) p q k}
  have hew : e ∈ w := ⟨he,hok⟩
  have hm : sInf w ∈ w := Nat.sInf_mem ⟨_,hew⟩
  change (if h : s.Nonempty then s.max' h else sInf w) = e
  rw [dif_neg no]
  refine le_antisymm (Nat.sInf_le hew) (le_of_not_gt ?_)
  intro hlt
  exact hm.2.2.1 (hall _ hm.2.1 hlt)

private theorem start : hist 1 = [4,3,2,1] := by
  have eq : next [3,2,1] = 4 := by
    apply least_jump (by decide)
    · intro k hk hlt
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · unfold ok
      decide
  simp only [hist,eq]

private theorem no_shared_factor {p e : ℕ}
    (hp : Nat.Prime p) (hpodd : p % 2 = 1)
    (he : e % 2 = 0) (hpe : p < e) (h4 : e < 4*p) (h2 : e ≠ 2*p) :
    e.Coprime p := by
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd]
  rintro ⟨m,hm⟩
  have lo : 1 < m := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have hi : m < 4 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    rw [Nat.mul_comm p 4] at this
    omega
  rcases show m = 2 ∨ m = 3 by omega with h | h <;> subst m <;> omega


/-- When p fills the old hole, all larger even-odd pairs are still synchronized.
The first new even hole e therefore has e+1 missing as well. -/
private theorem jump (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {n p q : ℕ} {t : List ℕ}
    (ha : a (2*n+5) = p) (hl : hist (2*n+1) = q :: t)
    (hpo : p % 2 = 1) (hqe : q % 2 = 0)
    (hsmall : ∀ k, 0 < k → k < p → k ∈ q :: t)
    (hpairs : ∀ u, p < u → u % 2 = 0 → (u ∈ q :: t ↔ u+1 ∈ q :: t)) :
    ∃ e, next (p :: q :: t) = e ∧ e % 2 = 0 ∧ p < e ∧
      e+1 ∉ p :: q :: t ∧ (∀ k, 0 < k → k < e → k ∈ p :: q :: t) := by
  have hpre : ∀ k, 0 < k → k < p → k ∈ hist (2*n+1) := by
    rw [hl]
    exact hsmall
  have hl' : hist (2*n+2) = p :: q :: t :=
    (history_value (2*n+1)).trans (by rw [hl, show 2*n+1+4 = 2*n+5 by omega, ha])
  let E := {u : ℕ | p < u ∧ u % 2 = 0 ∧ u ∉ p :: q :: t}
  have below {y : ℕ} (hy : p < y) (ho : y % 2 = 1)
      (hu : y ∉ hist (2*n+2)) : y-1 ∈ E := by
    refine ⟨by omega, by omega, ?_⟩
    rw [hl'] at hu
    intro hv
    rcases List.mem_cons.mp hv with eq | mem
    · omega
    have h' := (hpairs (y-1) (by omega) (by omega)).mp mem
    rw [Nat.sub_add_cancel (by omega : 1 ≤ y)] at h'
    exact hu (List.mem_cons_of_mem _ h')
  obtain ⟨y,hy,hby,hyo,hym⟩ := h₂ n p ha hpre
  have hw := below hy hyo hym
  let e := sInf E
  obtain ⟨hpe,he,hef⟩ : p < e ∧ e % 2 = 0 ∧ e ∉ p :: q :: t :=
    Nat.sInf_mem (show E.Nonempty from ⟨_,hw⟩)
  have he4 : e < 4*p := by
    have he' : e ≤ y - 1 := Nat.sInf_le hw
    omega
  have hsucc : e+1 ∉ p :: q :: t := by
    intro h
    rcases List.mem_cons.mp h with eq | mem
    · omega
    exact hef (List.mem_cons_of_mem _ ((hpairs e hpe he).mpr mem))
  have hne : e ≠ 2*p := by
    rintro heq
    rcases h₃ n p ha hpre with hm | ⟨z,hz,hbz,hzo,hzm⟩
    · rw [hl'] at hm
      exact hsucc (by simpa only [heq] using hm)
    · have : e ≤ z-1 := Nat.sInf_le (below hz hzo hzm)
      omega
  have hmid (u : ℕ) (hpu : p < u) (hue : u < e) (hu : u % 2 = 0) :
      u ∈ q :: t := by
    by_contra hno
    have hv : u ∈ E := ⟨hpu, hu, by simp [hno, ne_of_gt hpu]⟩
    exact (not_le.mpr hue) (Nat.sInf_le hv)
  have all (k : ℕ) (hk : 0 < k) (hlt : k < e) : k ∈ p :: q :: t := by
    rcases lt_trichotomy k p with h | h | h
    · exact List.mem_cons_of_mem _ (hsmall k hk h)
    · exact List.mem_cons.mpr (.inl h)
    apply List.mem_cons_of_mem
    by_cases even : k % 2 = 0
    · exact hmid k h hlt even
    have hm := (hpairs (k-1) (by omega) (by omega)).mp
      (hmid _ (by omega) (by omega) (by omega))
    rwa [Nat.sub_add_cancel hk] at hm
  have hcop := no_shared_factor (h₁ n p ha hpre) hpo he hpe he4 hne
  exact ⟨e, least_jump hpe all (even_admissible (by omega) he hqe hcop hef),
    he, hpe, hsucc, all⟩


private theorem odd_after_even {n : ℕ} (he : a (2*n+4) % 2 = 0) :
    a (2*n+5) % 2 = 1 := by
  obtain ⟨p,q,t,hs,hp,hq,hpq⟩ := history_structure (2*n+1)
  have hsame := (List.cons.inj ((prefix_heads n).1.symm.trans hs)).1
  rw [hsame] at he
  have ad := next_admissible (t := t) hp hq hpq
  rw [show 2*n+5 = 2*n+1+4 by omega, value_at_step, hs]
  by_contra h
  have hev : next (p :: q :: t) % 2 = 0 := by omega
  have hdiv := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hev) (Nat.dvd_of_mod_eq_zero he)
  rw [ad.2.2.1] at hdiv
  omega

private theorem pair_drop {p q r : ℕ} {t : List ℕ}
    (hpo : p % 2 = 1) (hqe : q % 2 = 0)
    (hpairs : ∀ u, r < u → u % 2 = 0 → (u ∈ q :: t ↔ u+1 ∈ q :: t))
    (hp : p ∉ q :: t) (hfar : r+1 < p) :
    next (p :: q :: t) = p-1 := by
  apply predecessor_drop (by omega) hpo hqe
  intro hm
  rcases List.mem_cons.mp hm with h | h
  · omega
  have h' := (hpairs (p-1) (by omega) (by omega)).mp h
  exact hp (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h')

/-- After every even index there is one unmatched even r. Every positive
number through r has occurred. All higher pairs are intact or both absent. -/
private theorem paired (h₁ : H1) (h₂ : H2) (h₃ : H3) (n : ℕ) :
    a (2*n+4) % 2 = 0 ∧
    ∃ r : ℕ, r % 2 = 0 ∧ r+1 ∉ hist (2*n+1) ∧
      (∀ k, 0 < k → k ≤ r → k ∈ hist (2*n+1)) ∧
      (∀ u, r < u → u % 2 = 0 →
        (u ∈ hist (2*n+1) ↔ u+1 ∈ hist (2*n+1))) := by
  induction n with
  | zero =>
    change a 4 % 2 = 0 ∧ _
    simp only [Nat.mul_zero, Nat.zero_add, start]
    refine ⟨?_, 4, by decide, by decide, ?_, ?_⟩
    · have h : a 4 = 4 := by
        change (hist 1).headD 0 = 4
        rw [start]
        rfl
      rw [h]
    · intro k hk hkr
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · intro u hu _
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  | succ n ih =>
    obtain ⟨he,r,hr,hopen,hsmall,hhigh⟩ := ih
    let p := a (2*n+5)
    let q := a (2*n+4)
    let t := hist (2*n)
    let z := a (2*n+6)
    have hl : hist (2*n+1) = q :: t := (prefix_heads n).1
    have hodd : p % 2 = 1 := odd_after_even he
    have hf : p ∉ hist (2*n+1) := fresh_value (2*n+1)
    rw [hl] at hf hopen hsmall hhigh
    have hp : r < p := by
      by_contra! h
      exact hf (hsmall p (by omega) h)
    have hz : z = next (p :: q :: t) :=
      (value_at_step (2*n+2)).trans (congrArg next (prefix_heads n).2)
    have hist' : hist (2*(n+1)+1) = z :: p :: q :: t := by
      rw [show 2*(n+1)+1 = (2*n+2)+1 by omega, history_value, (prefix_heads n).2]
    rw [hist', show 2*(n+1)+4 = 2*n+6 by omega]
    change z % 2 = 0 ∧ _
    by_cases hfill : p = r+1
    · obtain ⟨e,hen,hee,hpe,hsucc,hbefore⟩ :=
        jump h₁ h₂ h₃ (n := n) (p := p) rfl hl hodd he
          (fun k hk hlt => hsmall k hk (by omega))
          (fun u hu => hhigh u (by omega))
      rw [hz.trans hen]
      refine ⟨hee,e,hee,?_,?_,?_⟩
      · rw [List.mem_cons]
        exact fun h => h.elim (by omega) hsucc
      · intro k hk hke
        rw [List.mem_cons]
        exact (eq_or_lt_of_le hke).imp_right (hbefore k hk)
      · intro u hu hu2
        have h := hhigh u (by omega) hu2
        simp only [List.mem_cons] at h ⊢
        grind
    · have eq := hz.trans (pair_drop hodd (q := q) he hhigh hf (by omega))
      rw [eq]
      refine ⟨by omega,r,hr,?_,?_,?_⟩
      · rw [List.mem_cons, List.mem_cons]
        exact fun h => by rcases h with h | h | h <;> first | omega | exact hopen h
      · intro k hk hkr
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsmall k hk hkr))
      · intro u hu hu2
        have h := hhigh u hu hu2
        simp only [List.mem_cons] at h ⊢
        grind

private theorem positive_at (i : ℕ) (hi : 0 < i) : 0 < a i := by
  by_cases h : i ≤ 3
  · simpa only [a, if_pos h] using hi
  let m := i-4
  obtain ⟨p,q,t,hst,hp,hq,hcop⟩ := history_structure m
  rw [show i = m+4 by dsimp [m]; omega, value_at_step, hst]
  exact (next_admissible hp hq hcop).1

private theorem already (m i : ℕ) (hi : 0 < i) (hb : i ≤ m+3) :
    a i ∈ hist m := by
  induction m with
  | zero =>
    rw [show a i = i by simp [a, show i ≤ 3 by omega]]
    simp only [hist, List.mem_cons, List.not_mem_nil, or_false]
    omega
  | succ m ih =>
    rw [history_value, List.mem_cons]
    rcases eq_or_lt_of_le hb with heq | hlt
    · left
      rw [show i = m+4 by omega]
    · right
      exact ih (by omega)

private theorem different {i j : ℕ} (hi : 0 < i) (hlt : i < j) : a i ≠ a j := by
  by_cases h : j ≤ 3
  · simpa [a, h, show i ≤ 3 by omega] using (ne_of_lt hlt)
  intro heq
  have hm := already (j-4) i hi (by omega)
  rw [heq, show j = (j-4)+4 by omega] at hm
  exact fresh_value (j-4) (by simpa only [show j-4+4-4 = j-4 by omega] using hm)

/-- An upward choice after an odd index visits the exceptional pair.
Consequently everything below its starting height has already appeared. -/
private theorem covered (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (n : ℕ) (hup : a (2*n+5) < a (2*n+6)) (k : ℕ) (hk : 0 < k)
    (hlt : k < a (2*n+5)) : k ∈ hist (2*n+1) := by
  obtain ⟨he,r,_,_,hsmall,hhigh⟩ := paired h₁ h₂ h₃ n
  by_cases hkr : k ≤ r
  · exact hsmall k hk hkr
  have hodd := odd_after_even he
  have hf : a (2*n+5) ∉ hist (2*n+1) := fresh_value (2*n+1)
  rw [(prefix_heads n).1] at hhigh hf
  have hd := pair_drop hodd he hhigh hf (by omega)
  have hnext : a (2*n+6) = a (2*n+5)-1 :=
    (value_at_step (2*n+2)).trans ((congrArg next (prefix_heads n).2).trans hd)
  omega

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a387731.main := by
  intro h₁ h₂ h₃ h₄
  refine ⟨positive_at, ?_, ?_⟩
  · intro i j hi hj h
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact (different hi hlt h).elim
    · exact he
    · exact (different hj hgt h.symm).elim
  · intro k hk
    obtain ⟨n,hlt,hup⟩ := h₄ k
    exact occurs_of_mem _ (covered h₁ h₂ h₃ n hup k hk hlt)

end OMA.R_oeis_a387731_R2
