import OMAReductions.R_oeis_a377027_R1_H1_R1

-- Reduction oeis-a377027.R1.H1.R1.H2.R1 of step oeis-a377027.R1.H1.R1.H2
-- Credit: @snowmanonice
-- SPDX-License-Identifier: Apache-2.0

/-!
# Two sieves for the repeated values of A377027

Source: https://oeis.org/A377027 (David James Sycamore, corrected by Michael De Vlieger).
The parent by @czm111111 supplies the parity and hyperbola estimates. We use
the doubling argument from the root discussion (notes 2430304 and 2566431).
The new application counts missing multiples of large primes or, in the
opposite regime, rough half-labels near the end of a prefix.
Each reset costs at most two excluded progressions. No permanent tail
assumption is used in the finite sieve inequality.
-/

namespace OMA.R_oeis_a377027_R1_H1_R1_H2_R1
open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 OMA.R_oeis_a377027_R1_H1_R1 Finset

variable {a : ℕ → ℕ} {N d k w s r Q B : ℕ} {S : ℕ → Prop}

private theorem two_hits {i j y : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (iN : i ≤ N) (jN : j ≤ N) (ne : i ≠ j) (ei : a i = y) (ej : a j = y) :
    2 ≤ count a N y := by
  classical
  have h : ({i,j} : Finset ℕ) ⊆ {v ∈ Icc 1 N | a v = y} := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl|rfl <;> simp [hi,hj,iN,jN,ei,ej]
  have h' := card_le_card h
  simpa [count,ne] using h'

private theorem value_le (ha : IsA377027 a) (h : 2 ≤ count a N d) : d ≤ N := by
  obtain ⟨i,hi,e,_⟩ := rk_bounded (by decide : 1 ≤ 2) h
  exact e ▸ (term_bounds ha i (mem_Icc.mp hi).1).2.1.trans (mem_Icc.mp hi).2

/-- If the source or its rank rules out a reset
on the prescribed set of positions, the departure is forced. -/
private theorem emit (ha : IsA377027 a)
    (ok : ∀ i ∈ Icc 1 B, 2 ≤ count a i (a i) →
      S (a i) ∨ S (count a i (a i)) → a (i+1) ≠ 1)
    (nb : N ≤ B) (hd : S d ∨ S k) (hk : 2 ≤ k) (hc : k ≤ count a N d) :
    k*d ≤ N ∧ ∃ i ∈ Icc 1 N, a i = d ∧ a (i+1) = k*d := by
  obtain ⟨i,hi,ei,ci⟩ := rk_bounded (by omega) hc
  obtain ⟨il,iu⟩ := mem_Icc.mp hi
  have notone := ok i (mem_Icc.mpr ⟨il,iu.trans nb⟩) (by omega) (by rwa [ci,ei])
  have hr := rules ha il
  rw [ci,ei] at hr
  have hl : k*d ≤ i := by
    by_contra! h
    exact notone (hr.2.2 hk h)
  exact ⟨hl.trans iu,i,hi,ei,hr.2.1 hk hl⟩

private theorem collision {M u v : ℕ} (ha : IsA377027 a)
    (ok : ∀ i ∈ Icc 1 B, 2 ≤ count a i (a i) →
      S (a i) ∨ S (count a i (a i)) → a (i+1) ≠ 1)
    (nb : N ≤ B) (mb : M ≤ B)
    (ne : d ≠ w) (hd : S d ∨ S u) (hw : S w ∨ S v)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (cu : u ≤ count a N d)
    (cv : v ≤ count a M w) (eq : u*d = v*w) :
    2 ≤ count a (max N M + 1) (u*d) := by
  obtain ⟨i,hi,ei,fi⟩ := (emit ha ok nb hd hu cu).2
  obtain ⟨j,hj,ej,fj⟩ := (emit ha ok mb hw hv cv).2
  have ni : i ≠ j := by rintro rfl; exact ne (ei.symm.trans ej)
  have h1 := (mem_Icc.mp hi).2
  have h2 := (mem_Icc.mp hj).2
  exact two_hits (by omega) (by omega) (by omega) (by omega) (by omega)
    fi (fj.trans eq.symm)

/-- Repeats at 2sd and 3sd can be advanced one doubling at a time.
The allowance 2s absorbs the extra successor indices without logarithms. -/
private theorem advance (ha : IsA377027 a)
    (ok : ∀ i ∈ Icc 1 (2*N), 2 ≤ count a i (a i) →
      S (a i) ∨ S (count a i (a i)) → a (i+1) ≠ 1)
    (closed : ∀ x, S x → S (2*x) ∧ S (3*x))
    (td : S d) (hsd : S (s*d)) (ld : 10 ≤ d) (ls : 1 ≤ s)
    (cr : r ≤ count a N d) (big : 9*N < 10*(r*d))
    (h2 : 2 ≤ count a (N+2*s) (2*(s*d)))
    (h3 : 2 ≤ count a (N+2*s) (3*(s*d))) :
    2 ≤ count a (N+2*(2*s)) (2*(2*s*d)) ∧
    2 ≤ count a (N+2*(2*s)) (3*(2*s*d)) := by
  have sd := Nat.mul_le_mul_right d ls
  have sd' : 10*s ≤ s*d := by rw [mul_comm]; exact Nat.mul_le_mul_left s ld
  have v3 := value_le ha h3
  have ib : N+2*s+1 ≤ 2*N := by omega
  obtain ⟨c2,c3⟩ := closed _ hsd
  have h6 := (emit ha ok (by omega) (.inl c3) le_rfl h3).1
  have r4 : 4*s ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < d)
    rw [mul_assoc]
    omega
  have h4 := collision ha ok (by omega : N ≤ 2*N) (by omega : N+2*s ≤ 2*N)
    (by omega : d ≠ 2*(s*d)) (.inl td) (.inl c2)
    (by omega : 2 ≤ 4*s) le_rfl (r4.trans cr) h2 (by ring)
  rw [max_eq_right (by omega : N ≤ N + 2*s), mul_assoc] at h4
  have c4 : S (4*(s*d)) := by
    rw [show 4*(s*d) = 2*(2*(s*d)) by ring]
    exact (closed _ c2).1
  have h8 := (emit ha ok ib (.inl c4) le_rfl h4).1
  have r6 : 6*s ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < d)
    rw [mul_assoc]
    omega
  have h6' := collision ha ok (by omega : N ≤ 2*N) (by omega : N+2*s ≤ 2*N)
    (by omega : d ≠ 3*(s*d)) (.inl td) (.inl c3)
    (by omega : 2 ≤ 6*s) le_rfl (r6.trans cr) h3 (by ring)
  rw [max_eq_right (by omega : N ≤ N + 2*s), mul_assoc] at h6'
  rw [show 2*(2*s*d)=4*(s*d) by ring, show 3*(2*s*d)=6*(s*d) by ring]
  exact ⟨h4.trans (count_mono (by omega)), h6'.trans (count_mono (by omega))⟩

private theorem no_pair (ha : IsA377027 a)
    (ok : ∀ i ∈ Icc 1 (2*N), 2 ≤ count a i (a i) →
      S (a i) ∨ S (count a i (a i)) → a (i+1) ≠ 1)
    (closed : ∀ x, S x → S (2*x) ∧ S (3*x))
    (td : S d) (hsd : S (s*d)) (ld : 10 ≤ d) (ls : 1 ≤ s)
    (cr : r ≤ count a N d) (big : 9*N < 10*(r*d))
    (h2 : 2 ≤ count a (N+2*s) (2*(s*d)))
    (h3 : 2 ≤ count a (N+2*s) (3*(s*d))) : False := by
  have grow : ∀ j : ℕ, ∃ u : ℕ, j+1 ≤ u ∧ S (u*d) ∧
      2 ≤ count a (N+2*u) (2*(u*d)) ∧ 2 ≤ count a (N+2*u) (3*(u*d)) := by
    intro j
    induction j with
    | zero => exact ⟨s,ls,hsd,h2,h3⟩
    | succ j ih =>
      obtain ⟨u,hu,su,h2',h3'⟩ := ih
      exact ⟨2*u, by omega, by rw [mul_assoc]; exact (closed _ su).1,
        advance ha ok closed td su ld (by omega : 1 ≤ u) cr big h2' h3'⟩
  obtain ⟨u,hu,_,_,q⟩ := grow N
  have h' := Nat.mul_le_mul_left u ld
  have he := value_le ha q
  omega

/-- A frequently occurring small label bars high ranks near N
from sources that survived the exclusions. -/
theorem rank_ceiling (ha : IsA377027 a)
    (ok : ∀ i ∈ Icc 1 (2*N), 2 ≤ count a i (a i) →
      S (a i) ∨ S (count a i (a i)) → a (i+1) ≠ 1)
    (closed : ∀ x, S x → S (2*x) ∧ S (3*x)) (sd : S d) (swd : S (w*d))
    (lq : 10 ≤ Q) (lw : 1 ≤ w) (uw : w ≤ Q) (cw : N < Q * count a N w)
    (ld : Q < d) (cr : r ≤ count a N d) (big : 9*N < 10*(r*d)) :
    r < 4*Q*Q := by
  by_contra! hr
  have q2 := Nat.mul_le_mul_right Q (show 1 ≤ 4*Q by omega)
  have rd := (emit ha ok (by omega) (.inl sd) (show 2 ≤ r by omega) cr).1
  have dw : 4*Q*d < count a N w := by
    apply Nat.lt_of_mul_lt_mul_left (a := Q)
    calc
      Q*(4*Q*d) = (4*Q*Q)*d := by ring
      _ ≤ r*d := Nat.mul_le_mul_right _ hr
      _ ≤ N := rd
      _ < _ := cw
  have c4 := Nat.mul_le_mul_right d (show 4 ≤ 4*Q by omega)
  have bound := Nat.mul_le_mul_right Q (show 4 ≤ 4*Q by omega)
  obtain ⟨s2,s3⟩ := closed _ sd
  have a2 := collision ha ok (by omega : N ≤ 2*N) (by omega : N ≤ 2*N)
    (by omega : d ≠ w) (.inl sd) (.inr s2)
    (by omega : 2 ≤ 2*w) (by omega : 2 ≤ 2*d) (by omega : 2*w ≤ count a N d)
    (by omega : 2*d ≤ count a N w) (by ring)
  have a3 := collision ha ok (by omega : N ≤ 2*N) (by omega : N ≤ 2*N)
    (by omega : d ≠ w) (.inl sd) (.inr s3)
    (by omega : 2 ≤ 3*w) (by omega : 2 ≤ 3*d) (by omega : 3*w ≤ count a N d)
    (by omega : 3*d ≤ count a N w) (by ring)
  rw [max_self,mul_assoc] at a2
  rw [max_self,mul_assoc] at a3
  exact no_pair ha ok closed sd swd (by omega) lw cr big
    (a2.trans (count_mono (by omega))) (a3.trans (count_mono (by omega)))

private theorem factor_test {m x : ℕ}
    (rough : ∀ j, 2 ≤ j → j ≤ 4*Q*Q → ¬ j ∣ m)
    (prod : x*d = 2*m) (hx : x ≤ 4*Q*Q) : x ≤ 2 := by
  by_contra! big
  have h : 2 ∣ x*d := ⟨m,prod⟩
  rcases Nat.prime_two.dvd_mul.mp h with hx2|hd2
  · obtain ⟨u,rfl⟩ := hx2
    rw [mul_assoc] at prod
    exact rough u (by omega) (by omega) ⟨d,(Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) prod).symm⟩
  · obtain ⟨u,rfl⟩ := hd2
    rw [mul_left_comm] at prod
    exact rough x (by omega) hx ⟨u,(Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) prod).symm⟩

private theorem marker (Z : ℕ) : ∃ tag : ℕ → ℕ, ∀ v, Z < tag v ∧
    ((∃ p, Nat.Prime p ∧ Z < p ∧ p ∣ v) → Nat.Prime (tag v) ∧ tag v ∣ v) := by
  classical
  have h : ∀ v : ℕ, ∃ t : ℕ, Z < t ∧
      ((∃ p, Nat.Prime p ∧ Z < p ∧ p ∣ v) → Nat.Prime t ∧ t ∣ v) := by
    intro v
    by_cases ex : ∃ p, Nat.Prime p ∧ Z < p ∧ p ∣ v
    · obtain ⟨p,hp,l,dv⟩ := ex
      exact ⟨p,l,fun _ => ⟨hp,dv⟩⟩
    · exact ⟨Z+1,by omega,fun h' => (ex h').elim⟩
  exact Classical.skolem.mp h

/-- Charge each forced reset to two short progressions of excluded
half-labels. The markers refer to the preceding value and its occurrence rank. -/
private theorem exclusions (a : ℕ → ℕ) (N Z : ℕ) (lz : 1 ≤ Z) :
    let resets := {i ∈ Icc 1 (2*N) | 2 ≤ count a i (a i) ∧ a (i+1) = 1}
    ∃ E : Finset ℕ, E.card ≤ resets.card * (2 * (N/Z)) ∧
      ∀ m ∈ Icc 1 (N/2), m ∉ E →
        let safe := fun v : ℕ =>
          (∃ p, Nat.Prime p ∧ Z < p ∧ p ∣ v) ∧
          (∀ p, Nat.Prime p → Z < p → p ∣ v → p ∣ m)
        ∀ i ∈ Icc 1 (2*N), 2 ≤ count a i (a i) → safe (a i) ∨ safe (count a i (a i)) → a (i+1) ≠ 1 := by
  intro resets
  obtain ⟨tag,ht⟩ := marker Z
  let multiples := fun v => (Icc 1 (N/Z)).image (fun k => tag v * k)
  let bad := fun j => multiples (a j) ∪ multiples (count a j (a j))
  refine ⟨resets.biUnion bad, ?_, ?_⟩
  · have short (v) : (multiples v).card ≤ N/Z := by
      have h := card_image_le (s := Icc 1 (N/Z)) (f := fun k => tag v * k)
      simpa [Nat.card_Icc, multiples] using h
    calc
      _ ≤ ∑ j ∈ resets, (bad j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ resets, 2*(N/Z) := by
        apply sum_le_sum
        intro j _
        unfold bad
        rw [two_mul]
        exact (card_union_le _ _).trans (Nat.add_le_add (short _) (short _))
      _ = _ := by simp
  · intro m hm hgood safe i hi rk hsafe e
    apply hgood
    have hj : i ∈ resets := mem_filter.mpr ⟨hi,rk,e⟩
    refine mem_biUnion.mpr ⟨i,hj,?_⟩
    have mark (v) (h : safe v) : m ∈ multiples v := by
      obtain ⟨gt,g⟩ := ht v
      obtain ⟨prime,dv⟩ := g h.1
      obtain ⟨k,hk⟩ := h.2 _ prime gt dv
      obtain ⟨ml,mu⟩ := mem_Icc.mp hm
      refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,?_⟩,hk.symm⟩
      · by_contra! kl
        rw [show k = 0 by omega,mul_zero] at hk
        omega
      · apply (Nat.le_div_iff_mul_le lz).mpr
        rw [mul_comm]
        exact (Nat.mul_le_mul_right k gt.le).trans (by omega)
    exact mem_union.mpr (hsafe.imp (mark _) (mark _))

private theorem safe_mul {m x b Z : ℕ} (lb : 0 < b) (ub : b ≤ Z)
    (h : (∃ p, Nat.Prime p ∧ Z < p ∧ p ∣ x) ∧
      (∀ p, Nat.Prime p → Z < p → p ∣ x → p ∣ m)) :
    (∃ p, Nat.Prime p ∧ Z < p ∧ p ∣ b*x) ∧
      (∀ p, Nat.Prime p → Z < p → p ∣ b*x → p ∣ m) := by
  obtain ⟨⟨p,hp,lp,dv⟩,all⟩ := h
  refine ⟨⟨p,hp,lp,dvd_mul_of_dvd_right dv b⟩,?_⟩
  intro q hq lq dq
  rcases hq.dvd_mul.mp dq with db|dx
  · have := Nat.le_of_dvd lb db
    omega
  · exact all q hq lq dx

/-- A rough half-label near the endpoint can be produced only at rank two. -/
theorem rough_repeat {m : ℕ} (ha : IsA377027 a)
    (lq : 10 ≤ Q)
    (ok : let safe := fun v : ℕ =>
            (∃ p, Nat.Prime p ∧ 4*Q*Q < p ∧ p ∣ v) ∧
            (∀ p, Nat.Prime p → 4*Q*Q < p → p ∣ v → p ∣ m)
          ∀ i ∈ Icc 1 (2*N), 2 ≤ count a i (a i) → safe (a i) ∨ safe (count a i (a i)) → a (i+1) ≠ 1)
    (ones : 3 * count a N 1 ≤ N)
    (lw : 1 ≤ w) (uw : w ≤ Q) (cw : N < Q * count a N w)
    (hi : 9*N < 20*m) (rough : ∀ j, 2 ≤ j → j ≤ 4*Q*Q → ¬ j ∣ m)
    (seen : 2*m ∈ (Icc 1 N).image a) : 2 ≤ count a N m := by
  obtain ⟨i,hi',hr,e⟩ := product_source ha (by omega : 1 < 2*m) seen
  obtain ⟨il,iu⟩ := mem_Icc.mp hi'
  have hl := (term_bounds ha i il).1
  have cr : count a i (a i) ≤ count a N (a i) := count_mono iu
  have hQ := Nat.mul_le_mul_left Q (show 1 ≤ Q by omega)
  have ty : 9*N < 10*(count a i (a i) * a i) := by rw [e]; omega
  have ld : Q < a i := by
    by_contra! h
    have hq : Q ≤ 4*Q*Q := by rw [mul_assoc]; omega
    have hd := factor_test rough ((mul_comm _ _).trans e) (h.trans hq)
    rcases (show a i = 1 ∨ a i = 2 by omega) with hj|hj
    · rw [hj,mul_one] at e
      rw [hj] at cr
      omega
    · rw [hj] at cr e
      have := twos_bound ha N
      omega
  let safe := fun v : ℕ =>
    (∃ p, Nat.Prime p ∧ 4*Q*Q < p ∧ p ∣ v) ∧
    (∀ p, Nat.Prime p → 4*Q*Q < p → p ∣ v → p ∣ m)
  have hq : Q ≤ 4*Q*Q := by rw [mul_assoc]; omega
  have sd : safe (a i) := by
    have fac : ∀ p, Nat.Prime p → 2 < p → p ∣ a i → p ∣ m := by
      intro p hp lt dv
      have h : p ∣ 2*m := e ▸ dvd_mul_of_dvd_right dv (count a i (a i))
      exact (hp.dvd_mul.mp h).resolve_left (fun t => lt.not_ge (Nat.le_of_dvd (by decide) t))
    refine ⟨?_,fun p hp lp => fac p hp (by omega)⟩
    have hp : 2 < a i := by omega
    have f := (mul_comm _ _).trans e
    have dh : a i ∣ 2*m := ⟨_,f.symm⟩
    have ex : ∃ t, 2 ≤ t ∧ t ∣ a i ∧ t ∣ m := by
      by_cases h2 : 2 ∣ a i
      · obtain ⟨t,et⟩ := h2
        have prod : 2*(t*count a i (a i)) = 2*m := by
          rw [← mul_assoc,← et]
          exact f
        have e' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) prod
        exact ⟨t,by omega,⟨2,by rw [et,mul_comm]⟩,⟨_,e'.symm⟩⟩
      · have cop : Nat.Coprime 2 (a i) := Nat.prime_two.coprime_iff_not_dvd.mpr h2
        exact ⟨a i,hp.le,dvd_refl _,cop.symm.dvd_of_dvd_mul_left dh⟩
    obtain ⟨t,ht,tv,tm⟩ := ex
    obtain ⟨p,hp',pt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
    exact ⟨p,hp',lt_of_not_ge (fun h => rough p hp'.two_le h (pt.trans tm)),pt.trans tv⟩
  have closed : ∀ x, safe x → safe (2*x) ∧ safe (3*x) :=
    fun _ hx => ⟨safe_mul (by decide) (by omega) hx,safe_mul (by decide) (by omega) hx⟩
  have bound := rank_ceiling (S := safe) ha ok closed sd
    (safe_mul lw (by omega) sd) lq lw uw cw ld cr ty
  have f := factor_test rough e bound.le
  rw [show count a i (a i) = 2 by omega] at e
  rw [← show a i = m by omega]
  omega

/-- In the absence of a large count, no prime above N/Q can enter. -/
theorem large_factor_hole {p v : ℕ} (ha : IsA377027 a)
    (small : ∀ w ≥ 1, w ≤ Q → Q * count a N w ≤ N)
    (hp : Nat.Prime p) (large : N < Q*p) (dvd : p ∣ v) :
    v ∉ (Icc 1 N).image a := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hs
    obtain ⟨j,hj,ej⟩ := mem_image.mp hs
    have hv : 0 < v := ej ▸ (term_bounds ha j (mem_Icc.mp hj).1).1
    have := Nat.le_of_dvd hv dvd
    have := hp.two_le
    obtain ⟨i,hi,hr,e⟩ := product_source ha (by omega : 1 < v) hs
    have l := (term_bounds ha i (mem_Icc.mp hi).1).1
    have dp : p ∣ count a i (a i) * a i := by rwa [e]
    rcases hp.dvd_mul.mp dp with h|h
    · have c : p ≤ count a N (a i) :=
        (Nat.le_of_dvd (by omega : 0 < count a i (a i)) h).trans
          (count_mono (mem_Icc.mp hi).2)
      have ub : a i ≤ Q := by
        have m : v ≤ N := ej ▸ (term_bounds ha j (mem_Icc.mp hj).1).2.1.trans (mem_Icc.mp hj).2
        apply Nat.le_of_mul_le_mul_left _ hp.pos
        rw [mul_comm p Q]
        exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by omega : 0 < count a i (a i)) h)).trans
          (by omega)
      exact large.not_ge ((Nat.mul_le_mul_left Q c).trans (small _ l ub))
    · have lt : a i < v := by nlinarith
      exact ih _ lt h (mem_image.mpr ⟨i,hi,rfl⟩)

/-- Count all missing even numbers, allowing half-labels already repeated. -/
theorem missing_bound (ha : IsA377027 a) (N K : ℕ) (hK : 1 ≤ K)
    (P : Finset ℕ) (subP : P ⊆ Icc 1 (N/2))
    (exception : ∀ m ∈ P, 2*m ∈ (Icc 1 N).image a → 2 ≤ count a N m) :
    let D := {v ∈ Icc 1 N | 2 ≤ count a N v}
    (#P) ≤ 24 * (N/K * (Nat.log 2 N + 1) + #D * K + count a N 1 + 2) := by
  intro D
  let S := (Icc 1 N).image a
  let U := {j ∈ Icc 1 (N/2) | 2*j ∈ S}
  have overlap : P ∩ U ⊆ D := by
    intro m hm
    obtain ⟨h,h'⟩ := mem_inter.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp (subP h)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,by omega⟩,exception m h (mem_filter.mp h').2⟩
  have union : #(P ∪ U) ≤ N/2 := by
    have h : P ∪ U ⊆ Icc 1 (N/2) := union_subset subP (filter_subset _ _)
    simpa [Nat.card_Icc] using card_le_card h
  have eq := card_union_add_card_inter P U
  have d := (card_le_card overlap).trans (Nat.le_mul_of_pos_right (#D) hK)
  have dk := Nat.le_mul_of_pos_right (#D) hK
  have e := exceptional_bound ha N K hK
  have h := matched_lower ha N
  have f := matched_upper N S
  have z := alternation ha N
  dsimp only [D,S,U] at *
  omega

/-- Among indices at most n the first c(n,1)-1 labels have all appeared. -/
private theorem initial_interval (ha : IsA377027 a) (n : ℕ) :
    Icc 1 (count a n 1 - 1) ⊆ (Icc 1 n).image a := by
  intro v hv
  obtain ⟨lo,hi⟩ := mem_Icc.mp hv
  have := count_le a n 1
  by_cases h : v = 1
  · exact mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,ha.1.trans h.symm⟩
  have pred : v ≤ count a (n-1) 1 := by
    have eq := count_succ a (n-1) 1
    rw [show n-1+1=n by omega] at eq
    split at eq <;> omega
  obtain ⟨i,hi',e,ci⟩ := rk_bounded lo pred
  obtain ⟨il,iu⟩ := mem_Icc.mp hi'
  have vlim := count_le a i (a i)
  have act := (rules ha il).2.1
  rw [ci,e,mul_one] at act
  exact mem_image.mpr ⟨i+1,mem_Icc.mpr ⟨by omega,by omega⟩,act (by omega) (by omega)⟩

/-- Every multiplication step gains at least one unit of binary logarithm.
Only a first visit or a return to one can spend the accumulated gain. -/
private theorem run_length (ha : IsA377027 a) (N : ℕ) :
    N ≤ (2 * #((Icc 1 N).image a) + 2) * (Nat.log 2 N + 1) := by
  let G := Nat.log 2 N + 1
  let f := fun n => #{i ∈ Icc 1 n | count a i (a i) = 1}
  have step (i : ℕ) (hi : 1 ≤ i) :
      f i = f (i-1) + if count a i (a i) = 1 then 1 else 0 := by
    have e : Icc 1 i = insert i (Icc 1 (i-1)) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    have fresh : i ∉ {j ∈ Icc 1 (i-1) | count a j (a j) = 1} := by
      simp only [mem_filter,mem_Icc]; omega
    unfold f
    rw [e,filter_insert]
    split <;> simp [fresh]
  have pot : ∀ i, 1 ≤ i → i ≤ N →
      i ≤ (f (i-1) + count a i 1) * G + Nat.log 2 (a i) := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro il iu
      rw [Nat.add_sub_cancel]
      by_cases iz : i = 0
      · subst i
        have eg : 1 ≤ G := by unfold G; omega
        have hc := count_pos (a := a) (by decide : 1 ≤ 1)
        rw [ha.1] at hc
        have h := Nat.le_mul_of_pos_left G (by omega : 0 < f 0 + count a 1 1)
        exact eg.trans (h.trans (Nat.le_add_right _ _))
      have h := ih (by omega) (by omega)
      have hi : 1 ≤ i := by omega
      have hv := term_bounds ha i hi
      have loglt : Nat.log 2 (a i) < G :=
        Nat.lt_succ_of_le (Nat.log_mono_right (hv.2.1.trans (by omega)))
      have hc := count_pos (a := a) hi
      by_cases first : count a i (a i) = 1
      · rw [step i hi, if_pos first, add_right_comm (f (i-1)) 1, add_mul, one_mul]
        have hmon := Nat.mul_le_mul_right G (Nat.add_le_add_left (count_mono
          (a := a) (v := 1) (show i ≤ i+1 by omega)) (f (i-1)))
        omega
      rw [step i hi,if_neg first,add_zero,count_succ]
      split
      · rw [← add_assoc,add_mul,one_mul]
        omega
      · rename_i ne
        have r := rules ha hi
        have l : 2 ≤ count a i (a i) := by omega
        have fit : count a i (a i) * a i ≤ i :=
          le_of_not_gt (fun lt => ne (r.2.2 l lt))
        have le : a i * 2 ≤ a (i+1) := by
          rw [r.2.1 l fit,mul_comm (a i)]
          exact Nat.mul_le_mul_right _ l
        have hlog := Nat.log_mono_right (b := 2) le
        rw [Nat.log_mul_base (by decide) hv.1.ne'] at hlog
        rw [add_zero]
        omega
  by_cases hn : N = 0
  · omega
  have h := pot N (by omega) le_rfl
  have last : Nat.log 2 (a N) < G :=
    Nat.lt_succ_of_le (Nat.log_mono_right (term_bounds ha N (by omega)).2.1)
  have ones := card_le_card (initial_interval ha N)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at ones
  have mono : f (N-1) ≤ #((Icc 1 N).image a) := by
    rw [seen_first_size]
    apply card_le_card
    intro i hi
    simp only [mem_filter,mem_Icc] at hi ⊢
    omega
  calc
    N ≤ (f (N-1) + count a N 1 + 1)*G := by rw [add_mul,one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- The number of ones in a prefix is controlled by its repeated labels. -/
theorem ones_bound (ha : IsA377027 a) (N : ℕ) :
    count a N 1 ≤ (2 * #{v ∈ Icc 1 N | 2 ≤ count a N v} + 4) * (Nat.log 2 N + 1) + 1 := by
  let t := count a N 1 - 1
  have tn : t ≤ N := (Nat.sub_le _ _).trans (count_le a N 1)
  have few : #((Icc 1 t).image a) ≤ #{v ∈ Icc 1 N | 2 ≤ count a N v} + 1 := by
    rw [seen_first_size]
    apply le_trans _ (overlap_bound ha N)
    apply card_le_card
    intro i hi
    obtain ⟨a1,a2⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨initial_interval ha N a1,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp a1).1,(mem_Icc.mp a1).2.trans tn⟩,a2⟩⟩
  have h := (run_length ha t).trans (Nat.mul_le_mul
    (show 2 * #((Icc 1 t).image a) + 2 ≤ 2 * #{v ∈ Icc 1 N | 2 ≤ count a N v} + 4 by omega)
    (Nat.add_le_add_right (Nat.log_mono_right tn) 1))
  unfold t at h
  omega

/-- At every N ≥ 2 satisfying the prime window of the parent, we obtain
the cubic-log bound without any hypothesis on ones, resets or roughness.
The prime window holds eventually by the merged sibling step #347728. -/
theorem cubic_at (ha : IsA377027 a) (N : ℕ) (two : 2 ≤ N)
    (hp : N ≤ 16 * (Nat.log 2 N + 1) * #{p ∈ Ioc (N/9) (N/2) | Nat.Prime p}) :
    N ≤ 6576640 * (Nat.log 2 N + 1)^3 *
      #{v ∈ Icc 1 N | 2 ≤ count a N v} := by
  let G := Nat.log 2 N + 1
  let D := #{v ∈ Icc 1 N | 2 ≤ count a N v}
  have pos : 1 ≤ D := by
    apply Finset.card_pos.mpr
    have h := second_one ha
    have c : 2 ≤ count a N (a 2) := h.2.ge.trans
      (count_mono two)
    exact ⟨a 2,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,c⟩⟩
  have one : count a N 1 ≤ (2*D+4)*G+1 := ones_bound ha N
  have gp : 1 ≤ G := by dsimp [G]; omega
  have lim : count a N 1 + 2 ≤ 9*G*D := by nlinarith
  have gg : G^2 ≤ G^3 := Nat.pow_le_pow_right gp (by decide)
  calc
    N ≤ 2560^2 * G^3 * D + 2560 * G * (count a N 1 + 2) :=
      obstruction ha N hp
    _ ≤ 2560^2 * G^3 * D + 2560 * G * (9*G*D) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ lim) _
    _ = 2560^2 * G^3 * D + 23040 * G^2 * D := by ring
    _ ≤ 2560^2 * G^3 * D + 23040 * G^3 * D := by gcongr
    _ = _ := by ring

/-- Finite inequality with an explicit cost for actual reset transitions.
No asymptotic hypothesis or bound on the number of ones is needed. -/
theorem sieve_bound (ha : IsA377027 a) (N Q K : ℕ) (lq : 10 ≤ Q) (hK : 1 ≤ K) :
    let D := {v ∈ Icc 1 N | 2 ≤ count a N v}
    let Y := {i ∈ Icc 1 (2*N) | 2 ≤ count a i (a i) ∧ a (i+1) = 1}
    let P := {m ∈ Icc 1 (N/2) | ∃ p ∈ Icc 1 N, Nat.Prime p ∧ N < Q*p ∧ p ∣ m}
    let R := {m ∈ Icc 1 (N/2) | 9*N < 20*m ∧ ∀ j ∈ Icc 2 (4*Q*Q), ¬ j ∣ m}
    min (#P) (#R) ≤ 24 * (N/K * (Nat.log 2 N + 1) + #D * K + count a N 1 + 2) +
      #Y * (2 * (N/(4*Q*Q))) := by
  intro D Y P R
  by_cases small : ∀ w ≥ 1, w ≤ Q → Q * count a N w ≤ N
  · apply le_trans (min_le_left _ _)
    refine le_trans (missing_bound ha N K hK P (filter_subset _ _) ?_) (Nat.le_add_right _ _)
    intro m hm hs
    obtain ⟨p,_,hp,gt,dv⟩ := (mem_filter.mp hm).2
    exact (large_factor_hole ha small hp gt (dvd_mul_of_dvd_right dv 2) hs).elim
  push Not at small
  obtain ⟨w,lw,uw,cw⟩ := small
  by_cases ones : 3 * count a N 1 ≤ N
  · obtain ⟨E,he,safe⟩ := exclusions a N (4*Q*Q) (by nlinarith)
    have sub : R \ E ⊆ Icc 1 (N/2) := sdiff_subset.trans (filter_subset _ _)
    have low : #R ≤ #(R \ E) + #E := by
      apply ncard_cover
      intro m hm
      by_cases e : m ∈ E
      · exact .inr e
      · exact .inl (mem_sdiff.mpr ⟨hm,e⟩)
    refine (min_le_right _ _).trans (low.trans
      (Nat.add_le_add (missing_bound ha N K hK _ sub ?_) he))
    intro m hm hs
    obtain ⟨rm,em⟩ := mem_sdiff.mp hm
    obtain ⟨hi,rough⟩ := (mem_filter.mp rm).2
    exact rough_repeat ha lq (safe m (sub hm) em) ones lw uw cw hi
      (fun j hj uj => rough j (mem_Icc.mpr ⟨hj,uj⟩)) hs
  · have le : #R ≤ N/2 := by
      have sub : R ⊆ Icc 1 (N/2) := filter_subset _ _
      simpa [Nat.card_Icc] using card_le_card sub
    omega

/-- The factor 4 in the budget reserves one quarter each for the
hyperbola term and the charge to reset positions. -/
private theorem absorb (N G D M C L Y Q : ℕ)
    (hl : 1 ≤ L) (ls : L^2 ≤ G) (hy : 2*C*L*Y ≤ Q^2)
    (hm : M ≤ (2*D + 4)*G + 1)
    (h : let K := 96*C*L*G
         N ≤ C*L*(24*(N/K*G + D*K + M + 2) + Y*(2*(N/(4*Q*Q))))) :
    N ≤ ((96*C)^2 + 672*C)*G^2*(D+1) := by
  let K := 96*C*L*G
  let W := N/(4*Q*Q)
  have cost : 4*(C*L*(Y*(2*W))) ≤ N := by
    calc
      _ = W * (4 * (2*C*L*Y)) := by ring
      _ ≤ W * (4 * Q^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy)
      _ ≤ N := by rw [pow_two,← mul_assoc 4]; exact Nat.div_mul_le_self N _
  have bound : N ≤ (96*C)^2*(L^2*G)*D + 96*C*L*(M+2) := by
    have e : 4*(C*L*(24*(N/K*G + D*K + M + 2) + Y*(2*W))) =
        N/K*K + (96*C)^2*(L^2*G)*D + 96*C*L*(M+2) + 4*(C*L*(Y*(2*W))) := by
      dsimp only [K]
      ring
    have z := Nat.div_mul_le_self N K
    change N ≤ C*L*(24*(N/K*G + D*K + M + 2) + Y*(2*W)) at h
    omega
  have lg : L ≤ G := by nlinarith
  have g2 : L^2*G ≤ G^2 := by rw [pow_two G]; exact Nat.mul_le_mul_right G ls
  have m : M+2 ≤ 7*G*(D+1) := by nlinarith
  calc
    N ≤ _ := bound
    _ ≤ (96*C)^2*G^2*(D+1) + 96*C*G*(7*G*(D+1)) :=
      Nat.add_le_add
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ g2) (Nat.le_succ _))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ lg) m)
    _ = _ := by ring

/-- Finite alternative. The arithmetic input concerns only N,Q,L,C.
The first branch counts actual resets rather than all returns to one. -/
theorem finite_alternative (ha : IsA377027 a) (N Q L C : ℕ) (lq : 10 ≤ Q)
    (hl : 1 ≤ L) (lc : 1 ≤ C) (ls : L^2 ≤ Nat.log 2 N + 1)
    (low : let P := {m ∈ Icc 1 (N/2) | ∃ p ∈ Icc 1 N, Nat.Prime p ∧ N < Q*p ∧ p ∣ m}
           let R := {m ∈ Icc 1 (N/2) | 9*N < 20*m ∧ ∀ j ∈ Icc 2 (4*Q*Q), ¬ j ∣ m}
           N ≤ C * L * min (#P) (#R)) :
    Q^2 < 2*C*L*#{i ∈ Icc 1 (2*N) | 2 ≤ count a i (a i) ∧ a (i+1) = 1} ∨
    N ≤ ((96*C)^2 + 672*C) * (Nat.log 2 N + 1)^2 *
      (#{v ∈ Icc 1 N | 2 ≤ count a N v} + 1) := by
  by_cases hy : 2*C*L*#{i ∈ Icc 1 (2*N) | 2 ≤ count a i (a i) ∧ a (i+1) = 1} ≤ Q^2
  · right
    have hk : 1 ≤ 96*C*L*(Nat.log 2 N + 1) := Nat.succ_le_of_lt (by positivity)
    exact absorb _ _ _ _ _ _ _ _ hl ls hy (ones_bound ha N)
      (low.trans (Nat.mul_le_mul_left _ (sieve_bound ha N Q _ lq hk)))
  · exact .inl (lt_of_not_ge hy)

/-- Pure arithmetic. One may take Q exponential in the square root of log N.
The first count uses large prime divisors, the second uses rough numbers. -/
def H1 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ T : ℕ, ∃ n₀ : ℕ, ∀ N ≥ n₀, ∃ Q L : ℕ,
    2*C*L*T ≤ Q^2 ∧ 10 ≤ Q ∧ 1 ≤ L ∧ L^2 ≤ Nat.log 2 N + 1 ∧
    let P := {m ∈ Icc 1 (N/2) | ∃ p ∈ Icc 1 N, Nat.Prime p ∧ N < Q*p ∧ p ∣ m}
    let R := {m ∈ Icc 1 (N/2) | 9*N < 20*m ∧ ∀ j ∈ Icc 2 (4*Q*Q), ¬ j ∣ m}
    N ≤ C * L * min (#P) (#R)

/-- Only a square logarithm in the dynamical sparsity hypothesis. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → (∃ M : ℕ, ∀ N : ℕ, count a N 1 ≤ M) →
    ∀ C n₀ : ℕ, ∃ N ≥ n₀, C * (Nat.log 2 N + 1)^2 *
      (#{v ∈ Icc 1 N | 2 ≤ count a N v} + 1) < N

private theorem resets_le_ones (a : ℕ → ℕ) (N : ℕ) :
    (#{i ∈ Icc 1 (2*N) | 2 ≤ count a i (a i) ∧ a (i+1) = 1}) ≤ count a (2*N+1) 1 := by
  unfold count
  apply card_le_card_of_injOn (fun i => i+1)
  · intro i hi
    obtain ⟨h,_,e⟩ := mem_filter.mp hi
    have := (mem_Icc.mp h).2
    have pos : i+1 ∈ Icc 1 (2*N+1) := mem_Icc.mpr ⟨by omega,by omega⟩
    exact mem_filter.mpr ⟨pos,e⟩
  · intro i _ j _ eq
    exact Nat.add_right_cancel eq

/-- The constant is independent of the sequence and of the reset bound.
For each prescribed T, sufficiently long prefixes either exceed T resets
or contain at least a constant times N / (1+log N)^2 repeated labels. -/
theorem square_obstruction (hs : H1) :
    ∃ B : ℕ, ∀ T : ℕ, ∃ n₀ : ℕ, ∀ N ≥ n₀, ∀ a : ℕ → ℕ, IsA377027 a →
      T < #{i ∈ Icc 1 (2*N) | 2 ≤ count a i (a i) ∧ a (i+1) = 1} ∨
      N ≤ B * (Nat.log 2 N + 1)^2 * (#{v ∈ Icc 1 N | 2 ≤ count a N v} + 1) := by
  obtain ⟨C,lc,h⟩ := hs
  refine ⟨(96*C)^2 + 672*C,?_⟩
  intro T
  obtain ⟨n₀,g⟩ := h T
  refine ⟨n₀,?_⟩
  intro N hN a ha
  obtain ⟨Q,L,qt,lq,hl,ls,low⟩ := g N hN
  rcases finite_alternative ha N Q L C lq hl lc ls low with many|rep
  · left
    exact lt_of_not_ge fun hle => many.not_ge ((Nat.mul_le_mul_left _ hle).trans qt)
  · exact .inr rep

theorem main : H1 → H2 → OMA.R_oeis_a377027_R1_H1_R1.H2 := by
  intro hs sparse a ha hb
  obtain ⟨M,hM⟩ := hb
  obtain ⟨B,g⟩ := square_obstruction hs
  obtain ⟨n₀,low⟩ := g M
  obtain ⟨N,hN,small⟩ := sparse a ha ⟨M,hM⟩ B n₀
  rcases low N hN a ha with many|rep
  · exact (many.not_ge ((resets_le_ones a N).trans (hM _))).elim
  · exact (rep.not_gt small).elim

end OMA.R_oeis_a377027_R1_H1_R1_H2_R1
