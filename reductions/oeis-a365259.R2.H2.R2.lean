import OMAReductions.R_oeis_a365259_R2

/-!
# Two exceptional positions in a row of multiples

Credit: @vavo. Based on the four-power argument of @Takagi-Keen
(desk #1669459) and the diagonal density estimate of @Valdemar1703
(#2913220). Here we count the two successors of q directly, including
the case in which one source reaches two powers. See #2986441.

For odd p it suffices, for example, to have pq, p²q and p³q on time
and no late p-free multiples of q in that window for arbitrarily large
primes q. More generally J on-time powers can tolerate J−3 late
p-free terms. The exponents need not be consecutive.
-/
namespace OMA.R_oeis_a365259_R2_H2_R2
open OMA.S_oeis_a365259 Finset

/-- A complete progression cannot run far ahead of the prefix.
For fixed L and d the tested values are d times the positive multiples
of L! below q. This follows from o(n) missing values at time n: otherwise
the last fixed positive fraction of the progression gives ≫ q distinct
values above n already used by n ≤ Lq. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 1 = 1 → a 2 = 2 →
    (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) →
    ∀ L : ℕ, ∃ B : ℕ, ∀ q d n : ℕ, B < q → 0 < d → n ≤ L*q →
      (∀ k : ℕ, 0 < k → k < q → L.factorial ∣ k → ∃ j, 0 < j ∧ j < n ∧ a j = d*k) →
      4*(d*q) ≤ 4*n + q

/-- At arbitrarily large primes q there is a surplus of at least three
on-time p-power multiples over late p-free multiples of q. T and F are
sets of positions. The window multiplier K is fixed before choosing q. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 1 = 1 → a 2 = 2 →
    (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) →
    ∀ p : ℕ, p.Prime → ∃ K : ℕ, ∀ B : ℕ, ∃ q : ℕ, B < q ∧ q.Prime ∧
      ∃ T F : Finset ℕ, F.card + 2 < T.card ∧
        (∀ i ∈ T, 0 < i ∧ ∃ e : ℕ, 0 < e ∧ p^e ≤ K ∧
          a i = p^e*q ∧ 4*i ≤ 4*a i + q) ∧
        (∀ i, 0 < i → 4*i ≤ 4*(K*q) + q → q ∣ a i → ¬p ∣ a i →
          4*a i + q < 4*i → i ∈ F)

lemma close {x y q : ℕ} (hx : q ∣ x) (hy : q ∣ y)
    (h₁ : x < y + q) (h₂ : y < x + q) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hy hx)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hx hy)
    omega

lemma swap_factor {x d q k L : ℕ} (hq : q.Prime) (hk : L.factorial ∣ k)
    (hx : 1 < x.gcd (d*q)) (h : q ∣ x → x ≠ q ∧ x ≤ L*q) (xp : 0 < x) :
    1 < x.gcd (d*k) := by
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (n := x.gcd (d*q)) (by omega)
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hd
  have useFactor (s : ℕ) (hs : 1 < s) (hu : s ∣ x) (hv : s ∣ d*k) :
      1 < x.gcd (d*k) :=
    hs.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ xp) (Nat.dvd_gcd hu hv))
  rcases hr.dvd_mul.mp h₂ with h₃ | h₃
  · exact useFactor r hr.one_lt h₁ (dvd_mul_of_dvd_left h₃ _)
  have er := (Nat.prime_dvd_prime_iff_eq hr hq).mp h₃
  subst r
  obtain ⟨hne,hle⟩ := h h₁
  obtain ⟨s,es⟩ := h₁
  rw [es, mul_comm q s] at hle
  have sl := Nat.le_of_mul_le_mul_right hle hq.pos
  have so : 1 < s := by
    by_contra! he
    interval_cases s <;> simp_all
  exact useFactor s so (es ▸ dvd_mul_left _ _)
    (dvd_mul_of_dvd_right ((Nat.dvd_factorial (by omega) sl).trans hk) _)

lemma separate {p q x y z i j r : ℕ} (hq : 4 < q)
    (hx : p ∣ x) (hy : p ∣ y) (hz : ¬p ∣ z)
    (qx : q ∣ x) (qy : q ∣ y) (qz : q ∣ z)
    (ix : 4*x ≤ 4*i+q) (xi : 4*i ≤ 4*x+q)
    (jy : 4*y ≤ 4*j+q) (yj : 4*j ≤ 4*y+q)
    (hi : r+1 = i) (hj : r+z = j) : False := by
  have eq : x+z = y := close (Nat.dvd_add qx qz) qy (by omega) (by omega)
  exact hz ((Nat.dvd_add_iff_right hx).mpr (eq.symm ▸ hy))

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_oeis_a365259_R2.H2 := by
  classical
  intro hrow htest a h1 h2 ha p hp N
  obtain ⟨K,tests⟩ := htest a h1 h2 ha p hp
  obtain ⟨B,bound⟩ := hrow a h1 h2 ha (K+1)
  let P := ∑ i ∈ range (N+1), a i
  obtain ⟨q,hq₀,hq,T,F,count,targets,late⟩ := tests (B+P+5)
  have hq4 : 4 < q := by omega
  have pos (i : ℕ) (hi : 0 < i) : 0 < a i := by
    by_cases h : 3 ≤ i
    · exact (ha _ h).1.1
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> omega
  have large (i : ℕ) (hi : 0 < i) (hd : q ∣ a i) : N < i ∧ 3 ≤ i := by
    have hh := Nat.le_of_dvd (pos i hi) hd
    constructor
    · by_contra! hle
      have h : a i ≤ P := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : i < N+1))
      omega
    · by_contra! hle
      have : i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl <;> omega
  have inj {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i = j := by
    have asc (x y : ℕ) (hx : 0 < x) (hy : x < y) : a x ≠ a y := by
      by_cases hy3 : 3 ≤ y
      · exact (ha _ hy3).1.2.1 _ hx hy
      have : x = 1 := by omega
      have : y = 2 := by omega
      subst x; subst y; omega
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (asc _ _ hi h' h).elim
    · exact h'
    · exact (asc _ _ hj h' h.symm).elim
  obtain ⟨t,ht⟩ : ∃ t, ∀ i, 0 < i → a i = q → i = t := by
    by_cases h : ∃ j, 0 < j ∧ a j = q
    · obtain ⟨j,hj,hv⟩ := h
      exact ⟨j, fun _ hi he => inj hi hj (he.trans hv.symm)⟩
    exact ⟨0, fun i hi he => (h ⟨i,hi,he⟩).elim⟩
  let M := K*q + q/4
  have mq : M ≤ (K+1)*q := by unfold M; rw [Nat.add_mul, one_mul]; omega
  let U := (Icc 1 M).filter fun i => q ∣ a i ∧ M < a i
  let Z := insert (t+1) (insert (t+q) (U.image (·+1)))
  have source (i r : ℕ) (hi : i ≤ M) (hr : 0 < r) (he : r+1 = i ∨ r+a r = i)
      (hd : q ∣ a r) (hh : a r = q ∨ M < a r) : i ∈ Z := by
    rcases hh with hh | hh
    · have v := ht r hr hh
      rw [hh] at he
      rcases he with he | he <;> simp [Z, ← he, v]
    · have v : r+1 = i := by omega
      have hu : r ∈ U := mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,by omega⟩,hd,hh⟩
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨r,hu,v⟩))
  have early (i : ℕ) (hi : 0 < i) (him : i ≤ M) (hd : q ∣ a i)
      (he : 4*i+q < 4*a i) : i ∈ Z := by
    have h3 := (large i hi hd).2
    by_contra hn
    obtain ⟨d,ed⟩ := hd
    rw [mul_comm] at ed
    have dp : 0 < d := Nat.pos_of_mul_pos_right (ed ▸ pos i hi : 0 < d*q)
    rw [ed] at he
    apply (not_le.mpr he)
    apply bound q d i (by omega) dp (him.trans mq)
    intro k kp kq kf
    by_contra ha'
    have pass (r : ℕ) (hr : 0 < r) (hr' : r+1 = i ∨ r+a r = i)
        (hg : 1 < (a r).gcd (a i)) : 1 < (a r).gcd (d*k) := by
      rw [ed] at hg
      apply swap_factor hq kf hg _ (pos _ hr)
      intro dvd
      exact ⟨fun eq => hn (source _ _ him hr hr' dvd (.inl eq)), le_trans
        (le_of_not_gt (fun gt => hn (source _ _ him hr hr' dvd (.inr gt)))) mq⟩
    have hel : Eligible a i (d*k) :=
      ⟨Nat.mul_pos dp kp, fun j hj hji eq => ha' ⟨j,hj,hji,eq⟩,
       pass _ (by omega) (.inl (by omega)) (ha i h3).1.2.2.1,
       fun j hj hji eq => pass j (by omega) (.inr eq) ((ha i h3).1.2.2.2 j hj hji eq)⟩
    have le := (ha i h3).2 hel
    rw [ed] at le
    exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left kq dp)) le
  have sub : U ⊆ Z := by
    intro i hi
    obtain ⟨hi',hd,hu⟩ := mem_filter.mp hi
    obtain ⟨hl,hm⟩ := mem_Icc.mp hi'
    apply early i hl hm hd
    obtain ⟨d,ed⟩ := hd
    have big : K < d := by
      by_contra! h
      have := Nat.mul_le_mul_right q h
      rw [mul_comm] at ed
      unfold M at hu
      omega
    have := Nat.mul_le_mul_right q big
    rw [Nat.succ_mul] at this
    rw [mul_comm] at ed
    unfold M at hm
    omega

  have few : (Z \ U).card ≤ 2 := by
    have ub : Z.card ≤ U.card + 1 + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)) 1)
    rw [card_sdiff_of_subset sub]
    omega
  let C := (Z \ U) ∪ F
  have small : C.card ≤ 2 + F.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right few _)
  have facts (i : ℕ) (hi : i ∈ T) :
      0 < i ∧ q ∣ a i ∧ p ∣ a i ∧ a i ≤ M ∧ i ≤ M ∧ 4*i ≤ 4*a i + q ∧
      ∀ x, x ∣ a i → ¬p ∣ x → x ∣ q := by
    obtain ⟨ip,e,ep,ek,eq,ub⟩ := targets i hi
    have v : a i ≤ K*q := eq ▸ Nat.mul_le_mul_right q ek
    refine ⟨ip,by rw [eq]; exact dvd_mul_left _ _,
      by rw [eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e ≠ 0)) _,
      by unfold M; omega,by unfold M; omega,ub,?_⟩
    intro x hx hn
    rw [eq] at hx
    exact ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right e).dvd_of_dvd_mul_left hx
  by_contra missing
  have pay (i : ℕ) (hit : i ∈ T) :
      ∃ r ∈ C, r = i ∨ (¬p ∣ a r ∧ q ∣ a r ∧ 4*a i ≤ 4*i+q ∧
        (r+1 = i ∨ r+a r = i)) := by
    obtain ⟨ip,qd,pd,av,im,ub,fac⟩ := facts i hit
    have here (h : i ∈ Z) : i ∈ C :=
      mem_union_left _ (mem_sdiff.mpr ⟨h,fun hu => (Nat.not_lt.mpr av) (mem_filter.mp hu).2.2⟩)
    by_cases lo : 4*a i ≤ 4*i+q
    case neg => exact ⟨i,here (early i ip im qd (by omega)),.inl rfl⟩
    obtain ⟨ni,i3⟩ := large i ip qd
    obtain ⟨r,rp,edge,hg,avoid⟩ : ∃ r, 0 < r ∧ (r+1 = i ∨ r+a r = i) ∧
        1 < (a r).gcd (a i) ∧ ¬p ∣ a r := by
      by_contra nh
      apply missing
      refine ⟨i,ni,i3,?_,?_⟩
      · by_contra h
        exact nh ⟨i-1,by omega,.inl (by omega),(ha i i3).1.2.2.1,h⟩
      intro r hr hr' hv
      by_contra h
      exact nh ⟨r,by omega,.inr hv,(ha i i3).1.2.2.2 r hr hr' hv,h⟩
    have qr : q ∣ a r := by
      have dg := Nat.gcd_dvd_left (a r) (a i)
      have eg := fac _ (Nat.gcd_dvd_right _ _) (fun d => avoid (d.trans dg))
      exact ((hq.eq_one_or_self_of_dvd _ eg).resolve_left (by omega)) ▸ dg
    by_cases out : a r = q ∨ M < a r
    · exact ⟨i,here (source i r im rp edge qr out),.inl rfl⟩
    push Not at out
    have rm : r ≤ M := by omega
    refine ⟨r,?_,.inr ⟨avoid,qr,lo,edge⟩⟩
    by_cases he : 4*r+q < 4*a r
    · exact mem_union_left _ (mem_sdiff.mpr ⟨early r rp rm qr he,fun hu =>
        (Nat.not_lt.mpr out.2) (mem_filter.mp hu).2.2⟩)
    by_cases hl : 4*a r+q < 4*r
    · exact mem_union_right _ (late r rp (by unfold M at rm; omega) qr avoid hl)
    have dv : a r ∣ a i := by
      rcases edge with e | e
      · have u := close qd qr (by omega) (by omega)
        exact u.symm ▸ dvd_refl _
      · have u := close qd (Nat.dvd_add qr qr) (by omega) (by omega)
        rw [u]
        exact Nat.dvd_add (dvd_refl _) (dvd_refl _)
    have bad := (hq.eq_one_or_self_of_dvd _ (fac _ dv avoid)).resolve_right out.1
    have := Nat.le_of_dvd (pos r rp) qr
    omega
  choose! f hf hc using pay
  have unique : Set.InjOn f ↑T := by
    intro i hi j hj eq
    obtain ⟨_,qi,pi,_,_,ui,_⟩ := facts i hi
    obtain ⟨_,qj,pj,_,_,uj,_⟩ := facts j hj
    have ci := hc i hi
    rw [eq] at ci
    rcases ci with a₁ | ⟨b₁,d₁,l₁,e₁⟩ <;>
      rcases hc j hj with a₂ | ⟨b₂,d₂,l₂,e₂⟩
    · exact a₁.symm.trans a₂
    · rw [a₁] at b₂
      exact (b₂ pi).elim
    · rw [a₂] at b₁
      exact (b₁ pj).elim
    · rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
      · omega
      · exact (separate hq4 pi pj b₁ qi qj d₁ l₁ ui l₂ uj e₁ e₂).elim
      · exact (separate hq4 pj pi b₁ qj qi d₁ l₂ uj l₁ ui e₂ e₁).elim
      · omega
  have le : T.card ≤ C.card := card_le_card_of_injOn f (fun i hi => hf i hi) unique
  omega

end OMA.R_oeis_a365259_R2_H2_R2
