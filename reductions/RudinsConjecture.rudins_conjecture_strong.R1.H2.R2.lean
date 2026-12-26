import OMAReductions.R_RudinsConjecture_rudins_conjecture_strong_R1

/-!
Use actual square roots as the point set. P(j) is twice the zero-based
j-th generalized pentagonal index in increasing order. On every triple
the Vandermonde product is divisible by q, giving a local spacing bound.
Long intervals can use the span bound already proved on the prefix
obtained by deleting the last period of length q.
-/

-- Credit: @kumagi

namespace OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2

open Finset RudinsConjecture

/-- Short intervals. Each root represents a different residue. -/
def H1 : Prop :=
  let P := fun j : ℕ => if j % 2 = 0 then j/2 * (3*(j/2)+1) else (j/2+1) * (3*(j/2)+2)
  ∀ (q r b : ℕ) (S : Finset ℕ), 0 < q → 0 < r → r ∈ S → b ∈ S → 5 ≤ S.card →
    (∀ x ∈ S, r ≤ x ∧ x ≤ b ∧ Nat.Coprime q x ∧ x*x ≡ r*r [MOD q]) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → 4*q ≤ (z-x)^3) →
    b < r+q →
    q * P (S.card-1) ≤ 2 * (b*b-r*r)

/-- One period extension. The prefix bound is supplied whenever at
least five points remain after deleting the final period. -/
def H2 : Prop :=
  let P := fun j : ℕ => if j % 2 = 0 then j/2 * (3*(j/2)+1) else (j/2+1) * (3*(j/2)+2)
  ∀ (q r b : ℕ) (S : Finset ℕ), 0 < q → 0 < r → r ∈ S → b ∈ S → 5 ≤ S.card →
    (∀ x ∈ S, r ≤ x ∧ x ≤ b ∧ Nat.Coprime q x ∧ x*x ≡ r*r [MOD q]) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → 4*q ≤ (z-x)^3) →
    r+q ≤ b →
    (let T := S.filter (fun x => x+q ≤ b)
     5 ≤ T.card → q * P (T.card-1) ≤ 2 * ((b-q)*(b-q)-r*r)) →
    q * P (S.card-1) ≤ 2 * (b*b-r*r)

theorem triple {x y z q : ℕ} (xy : x < y) (yz : y < z)
    (hy : x*x ≡ y*y [MOD q]) (hz : x*x ≡ z*z [MOD q]) :
    4*q ≤ (z-x)^3 := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le xy.le
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le yz.le
  subst z
  subst y
  have h1 := (Nat.modEq_iff_dvd' (Nat.mul_self_le_mul_self xy.le)).mp hy
  have h2 := (Nat.modEq_iff_dvd' (Nat.mul_self_le_mul_self (xy.trans yz).le)).mp hz
  rw [show (x+u)*(x+u)-x*x = u*(2*x+u) by
    apply Nat.sub_eq_of_eq_add; ring] at h1
  rw [show (x+u+v)*(x+u+v)-x*x = (u+v)*(2*x+u+v) by
    apply Nat.sub_eq_of_eq_add; ring] at h2
  have hd := Nat.dvd_sub (dvd_mul_of_dvd_right h2 u) (dvd_mul_of_dvd_right h1 (u+v))
  rw [show u*((u+v)*(2*x+u+v)) - (u+v)*(u*(2*x+u)) = u*v*(u+v) by
    apply Nat.sub_eq_of_eq_add; ring] at hd
  have hu : 0 < u := by omega
  have hv : 0 < v := by omega
  have h := Nat.le_of_dvd (by positivity) hd
  rw [show x+u+v-x = u+v by omega]
  have sq : 4*(u*v) ≤ (u+v)^2 := by nlinarith [sq_nonneg ((u:ℤ)-v)]
  nlinarith [Nat.mul_le_mul_right (u+v) sq]

theorem span (short : H1) (extend : H2) :
  let P := fun j : ℕ => if j % 2 = 0 then j/2 * (3*(j/2)+1) else (j/2+1) * (3*(j/2)+2)
  ∀ (q r b : ℕ) (S : Finset ℕ), 0 < q → 0 < r → r ∈ S → b ∈ S → 5 ≤ S.card →
    (∀ x ∈ S, r ≤ x ∧ x ≤ b ∧ Nat.Coprime q x ∧ x*x ≡ r*r [MOD q]) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → 4*q ≤ (z-x)^3) →
    q * P (S.card-1) ≤ 2 * (b*b-r*r) := by
  intro P q r b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro S hq hr rs bs size geom gaps
    by_cases h : b < r+q
    · exact short q r b S hq hr rs bs size geom gaps h
    apply extend q r b S hq hr rs bs size geom gaps (by omega)
    let T := S.filter fun x => x+q ≤ b
    change 5 ≤ T.card → q * P (T.card-1) ≤ 2 * ((b-q)*(b-q)-r*r)
    intro ht
    have sub : T ⊆ S := filter_subset _ _
    have rt : r ∈ T := mem_filter.mpr ⟨rs, by omega⟩
    let c := T.max' ⟨r,rt⟩
    have ct : c ∈ T := max'_mem _ _
    have cb : c+q ≤ b := (mem_filter.mp ct).2
    have aux := ih c (by omega) T hq hr rt ct ht (by
      intro x hx
      obtain ⟨l, _, co, he⟩ := geom x (sub hx)
      exact ⟨l, le_max' T x hx, co, he⟩)
      (fun x hx y hy z hz => gaps x (sub hx) y (sub hy) z (sub hz))
    exact aux.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.mul_self_le_mul_self (show c ≤ b-q by omega)) _))

theorem hits (N q a : ℕ) (hq : 0 < q) :
    ∃ S : Finset ℕ, S.card = Q N q a ∧ ∀ x ∈ S, ∃ i < N, x*x = q*i+a := by
  classical
  let I := (range N).filter fun i => IsSquare (q*i+a)
  let f := fun i => Nat.sqrt (q*i+a)
  have sq (i : ℕ) (hi : i ∈ I) : f i * f i = q*i+a := by
    obtain ⟨v,hv⟩ := (mem_filter.mp hi).2
    simp only [f,hv,Nat.sqrt_eq]
  refine ⟨I.image f, ?_, ?_⟩
  · have inj : Set.InjOn f I := by
      intro i hi j hj e
      apply Nat.mul_left_cancel hq
      exact Nat.add_right_cancel ((sq i hi).symm.trans (by rw [e, sq j hj]))
    have he : {i : ℕ | i < N ∧ IsSquare (q*i+a)} = (I : Set ℕ) := by
      ext; simp [I]
    unfold Q
    rw [he, Set.ncard_coe_finset, card_image_of_injOn inj]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ⟨i, mem_range.mp (mem_filter.mp hi).1, sq i hi⟩

theorem reference :
    let P := fun j : ℕ => if j % 2 = 0 then j/2 * (3*(j/2)+1) else (j/2+1) * (3*(j/2)+2)
    ∀ N k : ℕ, 0 < k → P (k-1) < 2*N → k ≤ Q N 24 1 := by
  classical
  intro P N k hk h
  have even (m : ℕ) : P (2*m) = m*(3*m+1) := by
    dsimp [P]
    rw [if_pos (by omega), show 2*m/2 = m by omega]
  have odd (m : ℕ) : P (2*m+1) = (m+1)*(3*m+2) := by
    dsimp [P]
    rw [if_neg (by omega), show (2*m+1)/2 = m by omega]
  have mono : StrictMono P := by
    apply strictMono_nat_of_lt_succ
    intro j
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [even, odd]
      nlinarith
    · rw [odd, show 2*m+1+1 = 2*(m+1) by omega, even]
      nlinarith
  have pair (j : ℕ) : 2*(P j / 2) = P j ∧ IsSquare (24*(P j / 2)+1) := by
    have div : 2 ∣ P j := by
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
      · rw [even]
        obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' m
        · exact ⟨u*(6*u+1), by ring⟩
        · exact ⟨(2*u+1)*(3*u+2), by ring⟩
      · rw [odd]
        obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' m
        · exact ⟨(2*u+1)*(3*u+1), by ring⟩
        · exact ⟨(u+1)*(6*u+5), by ring⟩
    have eq := Nat.mul_div_cancel' div
    refine ⟨eq, ?_⟩
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
    · refine ⟨6*m+1, ?_⟩
      nlinarith [even m]
    · refine ⟨6*m+5, ?_⟩
      nlinarith [odd m]
  let T := (range N).filter (fun i => IsSquare (24*i+1))
  have he : {i : ℕ | i < N ∧ IsSquare (24*i+1)} = (T : Set ℕ) := by
    ext; simp [T]
  have bound : (range k).card ≤ T.card := by
    apply card_le_card_of_injOn (fun j => P j / 2)
    · intro j hj
      have jl := mem_range.mp hj
      have hh := mono.monotone (show j ≤ k-1 by omega)
      exact mem_filter.mpr ⟨mem_range.mpr (by change P j / 2 < N; omega), (pair j).2⟩
    · intro i _ j _ eq
      change P i / 2 = P j / 2 at eq
      apply mono.injective
      rw [← (pair i).1, ← (pair j).1, eq]
  unfold Q
  rw [he, Set.ncard_coe_finset]
  simpa using bound

theorem main : H1 → H2 → OMA.R_RudinsConjecture_rudins_conjecture_strong_R1.H2 := by
  intro short extend N hn
  unfold Qmax
  refine csSup_le ⟨Q N 24 1, 24, 1, isNontrivial_24_1, rfl⟩ ?_
  rintro _ ⟨q,a,⟨hq,ha,co,_⟩,rfl⟩
  obtain ⟨S, size, hit⟩ := hits N q a hq
  rw [← size]
  by_cases big : 5 ≤ S.card
  · have ne : S.Nonempty := card_pos.mp (by omega)
    let r := S.min' ne
    let b := S.max' ne
    have rs : r ∈ S := min'_mem _ _
    have bs : b ∈ S := max'_mem _ _
    obtain ⟨u, hu, ru⟩ := hit r rs
    obtain ⟨v, hv, bv⟩ := hit b bs
    have hr : 0 < r := by nlinarith
    have modq (x : ℕ) (hx : x ∈ S) : x*x ≡ a [MOD q] := by
      obtain ⟨i, _, hi⟩ := hit x hx
      rw [hi]
      exact Nat.mul_add_mod q i a
    have key := span short extend q r b S hq hr rs bs big (by
      intro x hx
      refine ⟨min'_le S x hx, le_max' S x hx, ?_, (modq x hx).trans (modq r rs).symm⟩
      obtain ⟨i, _, hi⟩ := hit x hx
      apply Nat.Coprime.of_dvd_right (Nat.dvd_mul_right x x)
      rw [hi, add_comm, Nat.coprime_add_mul_left_right]
      exact co)
      (fun x hx y hy z hz xy yz => triple xy yz
        ((modq x hx).trans (modq y hy).symm) ((modq x hx).trans (modq z hz).symm))
    have diff : b*b-r*r < q*N := by
      have hh := Nat.mul_lt_mul_of_pos_left hv (show 0 < q from hq)
      omega
    apply reference N S.card (by omega)
    apply Nat.lt_of_mul_lt_mul_left
    exact lt_of_le_of_lt key (by nlinarith only [diff])
  · exact le_trans (show S.card ≤ 4 by omega) (reference N 4 (by decide) (by
      change 10 < 2*N
      omega))

end OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2
