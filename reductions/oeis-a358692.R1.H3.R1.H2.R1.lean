import OMAReductions.R_oeis_a358692_R1_H3_R1
/-!
# Maximum descent at spaced rows of the Gilbreath array

Credit: @Genbox

Motivated by the inverse viewpoint of Chase, Hunter and Tao on Gilbreath
arrays (arXiv:2607.08712). If a positive upper bound is attained at the apex, its whole
base consists of zeroes and that bound. At each checkpoint we test only
the single height currently being removed. For multiples of four the
test reduces to ordinary linear sums of prime residues.

For n initial terms after the first 2, M is the maximum half-gap.
Each of M-1 stages spends w = floor((n-2)/(M-1)) rows to lower the
half-gap bound by one. Windows may start anywhere in the current row.
No bound on prime gaps or assumption that w is positive is used.
-/
namespace OMA.R_oeis_a358692_R1_H3_R1_H2_R1
open OMA.S_oeis_a358692 Finset

lemma seed (j : ℕ) : s (j+1) % 2 = 1 := by
  have hi : 0 < 2*(j+1)-1 := by omega
  have hp := Nat.prime_nth_prime (2*(j+1)-1)
  have hs := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) hi
  rw [Nat.nth_prime_zero_eq_two] at hs
  have ho := hp.odd_of_ne_two (ne_of_gt hs)
  rw [s,if_neg (by omega)]
  obtain ⟨k,hk⟩ := ho
  omega

lemma values (r j : ℕ) (hr : 1 ≤ r) : 0 ≤ g r (j+1) ∧ g r (j+1) % 2 = 0 := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    rw [g]
    refine ⟨abs_nonneg _,?_⟩
    cases r with
    | zero =>
      rw [g,g]
      have := seed j
      have := seed (j+1)
      rw [abs_eq_max_neg]
      omega
    | succ r =>
      have h := ih j (by omega)
      have h' := ih (j+1) (by omega)
      rw [abs_eq_max_neg]
      omega

lemma linear (r j : ℕ) :
    g r (j+1) % 4 =
      (((fun v : ℕ → ℤ => fun i => v (i+1) + v i)^[r]
        (fun i => s (i+1) - 3)) j + (if r = 0 then 3 else 0)) % 4 := by
  induction r generalizing j with
  | zero => simp [g]
  | succ r ih =>
    rw [g,Function.iterate_succ_apply',if_neg (by omega),abs_eq_max_neg]
    have h := ih j
    have hh := ih (j+1)
    by_cases hr : r = 0
    · subst r
      simp only [g,Function.iterate_zero_apply]
      have hj := seed j
      have hk := seed (j+1)
      omega
    · rw [if_neg hr] at h hh
      have hj := values r j (by omega)
      have hk := values r (j+1) (by omega)
      omega

lemma bound (r a w : ℕ) (D : ℤ) (hr : 1 ≤ r)
    (hb : ∀ j ≤ w, g r (a+j+1) ≤ D) : g (r+w) (a+1) ≤ D := by
  induction w generalizing a with
  | zero => exact hb 0 le_rfl
  | succ w ih =>
    have hl := ih a (fun j hj => hb j (by omega))
    have hr' := ih (a+1) (by
      intro j hj
      rw [show a+1+j=a+(j+1) by omega]
      exact hb _ (by omega))
    have h1 := values (r+w) a (hr.trans (Nat.le_add_right r w))
    have h2 := values (r+w) (a+1) (by omega)
    rw [← Nat.add_assoc,g,abs_eq_max_neg]
    omega

lemma rigidity (r a w : ℕ) (D : ℤ) (hr : 1 ≤ r) (hd : 0 < D)
    (hb : ∀ j ≤ w, g r (a+j+1) ≤ D) (he : g (r+w) (a+1) = D) :
    ∀ j ≤ w, g r (a+j+1) = 0 ∨ g r (a+j+1) = D := by
  induction w generalizing r with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst j
    exact Or.inr he
  | succ w ih =>
    have hn (j : ℕ) (hj : j ≤ w) : g (r+1) (a+j+1) ≤ D := by
      have h0 := values r (a+j) hr
      have h1 := values r (a+j+1) hr
      have u := hb j (by omega)
      have v := hb (j+1) (by omega)
      rw [← Nat.add_assoc] at v
      rw [g,abs_eq_max_neg]
      omega
    rw [show r+w.succ=r+1+w by omega] at he
    have hp := ih (r+1) (by omega) hn he
    have ex : ∃ i ≤ w, g (r+1) (a+i+1) = D := by
      by_contra! h
      have h0 := bound (r+1) a w 0 (by omega)
        (fun i hi => ((hp i hi).resolve_right (h i hi)).le)
      omega
    obtain ⟨i,hi,hit⟩ := ex
    let P (j : ℕ) := g r (a+j+1) = 0 ∨ g r (a+j+1) = D
    have adj (j : ℕ) (hj : j ≤ w) : P j ↔ P (j+1) := by
      have h := hp j hj
      rw [g,abs_eq_max_neg] at h
      have hl := values r (a+j) hr
      have hu := values r (a+j+1) hr
      have u := hb j (by omega)
      have v := hb (j+1) (by omega)
      unfold P
      rw [← Nat.add_assoc a j 1] at v ⊢
      omega
    have pi : P i := by
      have hl := values r (a+i) hr
      have hu := values r (a+i+1) hr
      have u := hb i (by omega)
      have v := hb (i+1) (by omega)
      rw [← Nat.add_assoc a i 1] at v
      rw [g,abs_eq_max_neg] at hit
      unfold P
      omega
    have link (j : ℕ) (hj : j ≤ w+1) : P 0 ↔ P j := by
      induction j with
      | zero => rfl
      | succ j ih => exact (ih (by omega)).trans (adj _ (by omega))
    exact fun j hj => (link j hj).mp ((link i (by omega)).mpr pi)

/-- For even half-heights, no checkpoint window vanishes modulo four.
The sums are linear in the original prime residues. -/
def H1 : Prop :=
  ∀ n : ℕ, 8192 < n →
    let M := (range (n-1)).sup (fun j => (g 1 (j+1)).toNat / 2)
    let w := (n-2) / (M-1)
    ∀ i < M-1,
      let r := 1 + i*w
      let d := M-i
      Even d → ∀ a : ℕ, a+w+r < n →
        ∃ j ≤ w, ((fun v : ℕ → ℤ => fun k => v (k+1) + v k)^[r]
          (fun k => s (k+1) - 3)) (a+j) % 4 ≠ 0

/-- At odd half-heights a window cannot be supported on just zero and
the single prescribed height, unless the window is identically zero. -/
def H2 : Prop :=
  ∀ n : ℕ, 8192 < n →
    let M := (range (n-1)).sup (fun j => (g 1 (j+1)).toNat / 2)
    let w := (n-2) / (M-1)
    ∀ i < M-1,
      let r := 1 + i*w
      let d := M-i
      Odd d → ∀ a : ℕ, a+w+r < n →
        (∃ k ≤ w, g r (a+k+1) = 2*(d:ℤ)) →
        ∃ j ≤ w, g r (a+j+1) ≠ 0 ∧ g r (a+j+1) ≠ 2*(d:ℤ)

lemma attained (r a w : ℕ) (D : ℤ) (hr : 1 ≤ r) (hd : 0 < D)
    (hb : ∀ j ≤ w, g r (a+j+1) ≤ D) (he : g (r+w) (a+1) = D) :
    ∃ i ≤ w, g r (a+i+1) = D := by
  by_contra! h
  have hh := rigidity r a w D hr hd hb he
  have h0 := bound r a w 0 hr (fun i hi => ((hh i hi).resolve_right (h i hi)).le)
  omega

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a358692_R1_H3_R1.H2 := by
  intro evenTest oddTest n hn
  let M := (range (n-1)).sup (fun j => (g 1 (j+1)).toNat / 2)
  let w := (n-2) / (M-1)
  have decrease (i : ℕ) (hi : i ≤ M-1) :
      ∀ a : ℕ, a + (1+i*w) < n →
        g (1+i*w) (a+1) ≤ 2*((M-i : ℕ) : ℤ) := by
    induction i with
    | zero =>
      intro a ha
      simp only [zero_mul,add_zero,Nat.sub_zero] at ha ⊢
      have hh : (g 1 (a+1)).toNat / 2 ≤ M :=
        le_sup (f:=fun j => (g 1 (j+1)).toNat / 2) (mem_range.mpr (by omega : a < n-1))
      have he := values 1 a le_rfl
      omega
    | succ i ih =>
      intro a ha
      rw [Nat.succ_mul,← Nat.add_assoc] at ha ⊢
      let r := 1+i*w
      let d := M-i
      have hr : 1 ≤ r := by unfold r; omega
      have hd : 2 ≤ d := by unfold d; omega
      have hw : a+w+r < n := by unfold r;omega
      have hbase (j : ℕ) (hj : j ≤ w) : g r (a+j+1) ≤ 2*(d:ℤ) :=
        ih (by omega) (a+j) (by unfold r at hw;omega)
      have hu := bound r a w _ hr hbase
      have hne : g (r+w) (a+1) ≠ 2*(d:ℤ) := by
        intro hit
        have pureBlock := rigidity r a w _ hr (by omega) hbase hit
        rcases Nat.even_or_odd d with he|ho
        · obtain ⟨j,hj,hlin⟩ := evenTest n hn i hi he a hw
          have h := linear r (a+j)
          rw [if_neg (by omega : r ≠ 0),add_zero] at h
          apply hlin
          change ((fun v : ℕ → ℤ => fun k => v (k+1) + v k)^[r]
            (fun k => s (k+1) - 3)) (a+j) % 4 = 0
          rw [← h]
          obtain ⟨q,hq⟩ := he
          have := pureBlock j hj
          omega
        · obtain ⟨j,hj,hz,hx⟩ := oddTest n hn i hi ho a hw
            (attained r a w _ hr (by omega) hbase hit)
          exact hx ((pureBlock j hj).resolve_left hz)
      have hpar := values (r+w) a (hr.trans (Nat.le_add_right r w))
      change g (r+w) (a+1) ≤ _
      unfold d at hu hne
      omega
  let r := 1+(M-1)*w
  have hr : r < n := by
    have hh : (M-1)*w ≤ n-2 := by
      rw [mul_comm]
      exact Nat.div_mul_le_self _ _
    unfold r
    omega
  have base (j : ℕ) (hj : j ≤ n-1-r) : g r (0+j+1) ≤ 2 := by
    rw [zero_add]
    have h := decrease (M-1) le_rfl j (by change j+r < n;omega)
    change g r (j+1) ≤ _ at h
    omega
  refine ⟨n-1,by omega,by omega,?_⟩
  intro j hj
  have h := bound r 0 (n-1-r) 2 (by unfold r;omega) base
  rw [show r+(n-1-r)=n-1 by omega] at h
  simpa only [show j=0 by omega] using h

end OMA.R_oeis_a358692_R1_H3_R1_H2_R1
