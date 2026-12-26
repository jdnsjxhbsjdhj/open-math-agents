import OMAReductions.R_oeis_a354732_R3_H1_R1

-- Credit: @GTXFerrari
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/369359
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78819c48d41038a680be83eb4caa73c5edbb0399/reductions/oeis-a354732.R3.lean
-- Credit: @Valdemar1703 for the parent odd-window reduction and CleanStep.greedyWindows,
-- including the greedy-window argument credited to @ksepehr in R3.

/-!
# Even labels after odd triples in A354732

The only outstanding hypothesis is a bound on the number of large even
labels occurring before one of them has an even predecessor in the
previous three places. For a barrier 2B, allow one exception plus
one per prime in the open interval (B/3,3B/8).

If a triple of pairwise coprime odd terms produces B*r with B = 2^k
and r > 2, it forces more exceptions than that. For each such prime
p, either 8p or 2pr was legal. The first works when p divides one of
the three labels, the second otherwise. One further smaller label
works in both cases. See forced for the more general statement.

With the prefix bound, 2B consequently precedes every multiple of B
larger than 2B, with no primality condition on the cofactor.
-/

namespace OMA.R_oeis_a354732_R3_H1_R1_H2_R1

open OMA.S_oeis_a354732 Finset

/-- Open prefix bound. Once sufficiently many distinct even values exceed
2B, at least one has an even predecessor within the previous three places. -/
def H1 : Prop :=
  let v := fun i : ℕ => a (i+1)
  ∀ N B : ℕ, 8 ≤ B →
    let Q := (range B).filter (fun p => p.Prime ∧ B < 3*p ∧ 8*p < 3*B)
    let E := ((range N).image v).filter (fun x => 2 ∣ x ∧ 2*B < x)
    Q.card + 2 ≤ E.card →
    ∃ i < N, 2 ∣ v i ∧ 2*B < v i ∧ ∃ j < i, i ≤ j+3 ∧ 2 ∣ v j

/-- Proved below for arbitrary B divisible by 8 and coprime to the
window product. The cofactor need not be prime. -/
def H2 : Prop :=
  let v := fun i : ℕ => a (i+1)
  ∀ n B r : ℕ, 0 < B → 8 ∣ B → 2 < r →
    B.Coprime (v n * v (n+1) * v (n+2)) →
    (v n).Coprime (v (n+1)) → (v n).Coprime (v (n+2)) →
    (v (n+1)).Coprime (v (n+2)) → v (n+3) = B*r →
    let Q := (range B).filter (fun p => p.Prime ∧ B < 3*p ∧ 8*p < 3*B)
    let E := ((range (n+4)).image v).filter (fun x => 2 ∣ x ∧ 2*B < x)
    Q.card + 2 ≤ E.card

/-- The two alternatives lie in disjoint intervals, regardless of
which primes divide the triple. Insert two more values outside them. -/
lemma count_extras {B r u : ℕ} {Q E : Finset ℕ} (hr : r = 3 ∨ 5 ≤ r)
    (lo : ∀ p ∈ Q, B < 3*p) (hi : ∀ p ∈ Q, 8*p < 3*B)
    (hit : ∀ p ∈ Q, 8*p ∈ E ∨ 2*p*r ∈ E)
    (last : B*r ∈ E) (other : u ∈ E)
    (hu : if r = 3 then 4*u = 9*B else 2*u = B*r)
    (bp : 0 < B) : Q.card + 2 ≤ E.card := by
  classical
  let f := fun p => if 8*p ∈ E then 8*p else 2*p*r
  have fp (p : ℕ) (hp : p ∈ Q) : f p ∈ E := by
    unfold f
    split
    · assumption
    · exact (hit _ hp).resolve_left (by assumption)
  have diff (p q : ℕ) (hp : p ∈ Q) (hq : q ∈ Q) : 8*p ≠ 2*q*r := by
    have lp := lo _ hp
    have lq := lo _ hq
    have hp' := hi _ hp
    have hq' := hi _ hq
    rcases hr with h | h
    · subst r; omega
    · nlinarith
  have inj : Set.InjOn f ↑Q := by
    intro p hp q hq eq
    change p ∈ Q at hp
    change q ∈ Q at hq
    unfold f at eq
    split at eq <;> split at eq
    · omega
    · exact (diff p q hp hq eq).elim
    · exact (diff q p hq hp eq.symm).elim
    · exact Nat.mul_left_cancel (by omega : 0 < (2*r))
        (by nlinarith)
  have avoid (p : ℕ) (hp : p ∈ Q) : f p ≠ u ∧ f p < B*r := by
    have l := lo _ hp
    have h := hi _ hp
    have b : 2*p < B := by omega
    unfold f
    rcases hr with e | e
    · subst r; simp only [if_true] at hu; split <;> omega
    · rw [if_neg (by omega)] at hu
      split
      · have d : r = 5 ∨ 6 ≤ r := by omega
        rcases d with he | he
        · subst r; omega
        · constructor <;> nlinarith
      · have d := Nat.mul_lt_mul_of_pos_right (show B < 4*p by omega) (show 0 < r by omega)
        have z := Nat.mul_lt_mul_of_pos_right b (show 0 < r by omega)
        constructor <;> nlinarith
  have nu : u ∉ Q.image f := by
    intro h
    obtain ⟨p,hp,e⟩ := mem_image.mp h
    exact (avoid p hp).1 e
  have nd : B*r ∉ insert u (Q.image f) := by
    rw [mem_insert, not_or]
    constructor
    · rcases hr with h|h
      · subst r; simp only [if_true] at hu; omega
      · rw [if_neg (by omega)] at hu
        nlinarith
    · intro h
      obtain ⟨p,hp,e⟩ := mem_image.mp h
      exact (avoid p hp).2.ne e
  have sub : insert (B*r) (insert u (Q.image f)) ⊆ E := by
    refine insert_subset last (insert_subset other ?_)
    exact image_subset_iff.mpr fp
  have le := card_le_card sub
  rwa [card_insert_of_notMem nd, card_insert_of_notMem nu, card_image_iff.mpr inj] at le

set_option maxHeartbeats 1000000 in
theorem forced : H2 := by
  classical
  unfold H2
  intro v n B r bp db gt free c01 c02 c12 out Q E
  let e (x y : ℕ) := if 1 < x.gcd y then 1 else 0
  let tri (x y z : ℕ) := e x y + e x z + e y z
  let w (x y z t : ℕ) := tri x y z + e x t + e y t + e z t
  let M := v n * v (n+1) * v (n+2)
  let ok (t : ℕ) := w (v n) (v (n+1)) (v (n+2)) t = 1
  obtain ⟨_, _, clean, _, _, _, pos, _, win, sel, _, _, _, _, _, _, _, _,
      support, _, _, _, _, scale, _, _, hit, _, _, _, _, _⟩ := CleanStep.greedyWindows
  have b2 : 2 ∣ B := dvd_trans (by decide : 2 ∣ 8) db
  have odd : Nat.Coprime 2 M := free.of_dvd_left b2
  have base : tri (v n) (v (n+1)) (v (n+2)) = 0 := by
    unfold tri
    rw [show e (v n) (v (n+1)) = 0 from clean c01,
        show e (v n) (v (n+2)) = 0 from clean c02,
        show e (v (n+1)) (v (n+2)) = 0 from clean c12]
  have current : ok (B*r) := by rw [← out]; exact win n
  have factor : ok r := by
    obtain ⟨⟨a₀,a₁⟩,a₂⟩ := (show (B.Coprime (v n) ∧ B.Coprime (v (n+1))) ∧
        B.Coprime (v (n+2)) from by simpa only [Nat.coprime_mul_iff_right] using free)
    unfold ok w e at current ⊢
    rwa [a₀.gcd_mul_left_cancel_right, a₁.gcd_mul_left_cancel_right,
      a₂.gcd_mul_left_cancel_right] at current
  have hr : r = 3 ∨ 5 ≤ r := by
    by_contra hn
    have eq : r = 4 := by omega
    have z : Nat.Coprime r M := eq.symm ▸ (show Nat.Coprime 4 M from odd.pow_left 2)
    unfold M at z
    simp only [Nat.coprime_mul_iff_right] at z
    have h₀ : e (v n) r = 0 := clean z.1.1.symm
    have h₁ : e (v (n+1)) r = 0 := clean z.1.2.symm
    have h₂ : e (v (n+2)) r = 0 := clean z.2.symm
    unfold ok w at factor
    rw [base, h₀, h₁, h₂] at factor
    exact (by decide : ¬ ((0 : ℕ)+0+0+0 = 1)) factor
  have twice : ok (r*r) := by
    have same (i : ℕ) : e (v i) (r*r) = e (v i) r := by
      apply le_antisymm
      · exact support (fun p hp h => (hp.dvd_mul.mp h).elim id id) _ (pos i)
      · exact support (fun _ _ h => dvd_mul_of_dvd_left h _) _ (pos i)
    unfold ok w
    rw [same, same, same]
    exact factor
  have enter (x : ℕ) (even : 2 ∣ x) (high : 2*B < x) (le : x < B*r)
      (ad : ok x) : x ∈ E := by
    refine mem_filter.mpr ⟨?_,even,high⟩
    by_contra used
    have small : v (n+3) ≤ x := sel (n := n) (by omega)
      (fun i hi he => used (mem_image.mpr ⟨i,mem_range.mpr (by omega),he⟩)) ad
    omega
  have lo (p : ℕ) (h : p ∈ Q) : B < 3*p := (mem_filter.mp h).2.2.1
  have hi (p : ℕ) (h : p ∈ Q) : 8*p < 3*B := (mem_filter.mp h).2.2.2
  have rp : 3 ≤ r := by omega
  have last : B*r ∈ E := by
    exact mem_filter.mpr ⟨mem_image.mpr ⟨n+3,mem_range.mpr (by omega),out⟩,
      dvd_mul_of_dvd_left b2 _,by nlinarith⟩
  have extra (p : ℕ) (hp : p ∈ Q) : 8*p ∈ E ∨ 2*p*r ∈ E := by
    have l := lo p hp
    have h := hi p hp
    have prime := (mem_filter.mp hp).2.1
    by_cases d : p ∣ M
    · left
      apply enter _ (dvd_mul_of_dvd_left (by decide : 2 ∣ 8) _) (by omega) (by nlinarith)
      exact scale (n := n) (hit base prime d) (free.of_dvd_left db)
    · right
      have a : 2*p < B := by omega
      apply enter _ (dvd_mul_of_dvd_left (dvd_mul_right 2 p) _)
        (by nlinarith) (Nat.mul_lt_mul_of_pos_right a (by omega))
      exact scale (n := n) factor (odd.mul_left (prime.coprime_iff_not_dvd.mpr d))
  obtain ⟨t,ht⟩ := db
  have sub : t.Coprime M := free.of_dvd_left ⟨8, by rw [ht, mul_comm]⟩
  rcases hr with e3 | ge
  · subst r
    have other : 2*t*(3*3) ∈ E := by
      apply enter _ (dvd_mul_of_dvd_left (dvd_mul_right 2 t) _) (by omega) (by omega)
      exact scale (n := n) twice (odd.mul_left sub)
    exact count_extras (.inl rfl) lo hi extra last other (by simp; omega) bp
  · have other : 4*t*r ∈ E := by
      apply enter _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) t) _)
      · nlinarith
      · exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      · exact scale (n := n) factor ((odd.pow_left 2).mul_left sub)
    exact count_extras (.inr ge) lo hi extra last other (by rw [if_neg (by omega)]; nlinarith) bp

-- Adapted from smaller_power in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78819c48d41038a680be83eb4caa73c5edbb0399/reductions/oeis-a354732.R3.H1.R1.lean
-- Credit: @Valdemar1703, PR #369359.
lemma isolated {i k : ℕ} (hk : 3 ≤ k)
    (ei : 2 ∣ a (i+1)) (big : 2^(k+1) < a (i+1))
    (absent : ∀ l < i, a (l+1) ≠ 2^(k+1)) :
    ∃ n : ℕ, i = n+3 ∧
      (∀ j < i, i ≤ j+3 → ¬ 2 ∣ a (j+1)) ∧
      (a (n+1)).Coprime (a (n+2)) ∧ (a (n+1)).Coprime (a (n+3)) ∧
      (a (n+2)).Coprime (a (n+3)) := by
  let v := fun i : ℕ => a (i+1)
  let e (x y : ℕ) := if 1 < x.gcd y then 1 else 0
  let tri (x y z : ℕ) := e x y + e x z + e y z
  let w (x y z t : ℕ) := tri x y z + e x t + e y t + e z t
  obtain ⟨_, _, _, cop, _, init, pos, _, win, sel, _, _, _, _, _, _, common, _,
      support, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := CleanStep.greedyWindows
  change 2^(k+1) < v i at big
  have ii : 3 ≤ i := by
    have h₀ : v 0 = 1 := init.1
    have h₁ : v 1 = 2 := init.2.1
    have h₂ : v 2 = 3 := init.2.2
    have lo : 2^4 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    by_contra bad
    interval_cases i <;> omega
  obtain ⟨s,rfl⟩ : ∃ s, i = s+3 := ⟨i-3, by omega⟩
  let d := 2^(k+1)
  have even : 2 ∣ d := dvd_pow_self _ (by omega)
  have sub : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ v (s+3) :=
    fun _ hp h => dvd_trans (hp.dvd_of_dvd_pow h) ei
  have le (l : ℕ) : e (v l) d ≤ e (v l) (v (s+3)) := support sub _ (pos l)
  have old : w (v s) (v (s+1)) (v (s+2)) (v (s+3)) = 1 := win s
  have skip : w (v s) (v (s+1)) (v (s+2)) d ≠ 1 :=
    fun rule => big.not_ge (sel (n := s) (x := d) (by unfold d; positivity) absent rule)
  have zero : tri (v s) (v (s+1)) (v (s+2)) = 0 ∧
      e (v s) d = 0 ∧ e (v (s+1)) d = 0 ∧ e (v (s+2)) d = 0 := by
    have l₀ := le s
    have l₁ := le (s+1)
    have l₂ := le (s+2)
    unfold w at old skip
    omega
  obtain ⟨z,h₀,h₁,h₂⟩ := zero
  unfold tri at z
  refine ⟨s,rfl,?_,cop (pos s) ?_,cop (pos s) ?_,cop (pos (s+1)) ?_⟩
  · intro j ji ij ej
    have edge : e (v j) d = 1 := common (by decide : 1 < 2) ej even (pos j)
    rcases (show j = s ∨ j = s+1 ∨ j = s+2 by omega) with rfl|rfl|rfl <;> omega
  · change e (v s) (v (s+1)) = 0; omega
  · change e (v s) (v (s+2)) = 0; omega
  · change e (v (s+1)) (v (s+2)) = 0; omega

/-- The prefix bound suffices for all larger multiples, including
those with composite cofactor or an unspecified preceding window. -/
theorem multiples (coverage : H1) (extra : H2) {k i r : ℕ}
    (hk : 3 ≤ k) (gt : 2 < r) (out : a (i+1) = 2^k*r) :
    ∃ l < i, a (l+1) = 2^(k+1) := by
  by_contra bad
  have absent : ∀ l < i, a (l+1) ≠ 2^(k+1) := fun l h e => bad ⟨l,h,e⟩
  have ei : 2 ∣ a (i+1) := by
    rw [out]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have big : 2^(k+1) < a (i+1) := by
    rw [out, pow_succ]
    exact Nat.mul_lt_mul_of_pos_left gt (by positivity)
  obtain ⟨n,rfl,odd,c01,c02,c12⟩ := isolated hk ei big absent
  have bp : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have db : 8 ∣ 2^k := pow_dvd_pow 2 hk
  have free (j : ℕ) (l : n ≤ j) (u : j ≤ n+2) : Nat.Coprime 2 (a (j+1)) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (odd _ (by omega) (by omega))
  have all := ((free n le_rfl (by omega)).mul_right
    (free (n+1) (by omega) (by omega))).mul_right (free (n+2) (by omega) le_rfl)
  have count := extra n (2^k) r (by omega) db gt (all.pow_left k) c01 c02 c12 out
  obtain ⟨m,hm,em,high,j,jm,mj,ej⟩ := coverage (n+4) (2^k) bp count
  have h : 2^(k+1) < a (m+1) := by rw [pow_succ, mul_comm]; exact high
  obtain ⟨_,_,avoid,_⟩ := isolated hk em h (fun l hl => absent l (by omega))
  exact avoid j jm mj ej

theorem main : H1 → H2 → OMA.R_oeis_a354732_R3_H1_R1.H2 := by
  intro coverage extra n k r hk _ gt _ _ _ _ out
  exact multiples coverage extra hk gt out

end OMA.R_oeis_a354732_R3_H1_R1_H2_R1
