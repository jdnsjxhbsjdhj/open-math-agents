import OMAStatements.S_oeis_a068696

/- A068696, decimal suffix blocks. H1 is suggested by the maximal gap tables
at https://primegap-list-project.github.io/fully-analyzed/ and
https://pzktupel.de/RecordGaps/GAP01.php . It is an explicit hypothesis.
The infinite part H2 is open. Both statements concern primes alone.
For the large case take c a power of ten with 40c ≤ n < 400c.
The two blocks start at y = 10cn+c and 10y, using suffixes starting at c
and 10c respectively. The latter block may be truncated at suffix n. -/
namespace OMA.R_oeis_a068696_R3

private theorem scale (n : Nat) (h : 40 ≤ n) :
    ∃ a : Nat, 40 * 10^a ≤ n ∧ n < 400 * 10^a := by
  have aux (i : Nat) : ∃ a : Nat, 40 * 10^a ≤ 40+i ∧ 40+i < 400 * 10^a := by
    induction i with
    | zero => exact ⟨0,by decide,by decide⟩
    | succ i ih =>
      obtain ⟨a,l,u⟩ := ih
      by_cases f : 40+i+1 < 400 * 10^a
      · exact ⟨a,by omega,by omega⟩
      · refine ⟨a+1,?_⟩
        rw [Nat.pow_succ]
        omega
  obtain ⟨a,l,u⟩ := aux (n-40)
  exact ⟨a,by omega,by omega⟩

private theorem limits {c n g : Nat} (cp : 1 ≤ c)
    (lo : 40*c ≤ n) (hi : n < 400*c)
    (gap : 400*(g*g) < 81*(10*(10*c*n+c))) :
    10*c+g < 100*c ∧ 10*c+g ≤ n := by
  have z := Nat.mul_le_mul_left c (show n+1 ≤ 400*c by omega)
  constructor
  · apply Classical.byContradiction
    intro h
    have e := Nat.mul_le_mul (show 90*c ≤ g by omega) (show 90*c ≤ g by omega)
    grind only
  · apply Classical.byContradiction
    intro h
    have a := Nat.mul_le_mul (show 30*c+1 ≤ g by omega) (show 30*c+1 ≤ g by omega)
    have b := Nat.mul_le_mul_left c (show n ≤ 10*c+g by omega)
    have d := Nat.mul_le_mul_left c (show 30*c+1 ≤ g by omega)
    have e := Nat.mul_le_mul_left g (show 30*c+1 ≤ g by omega)
    grind only

private theorem tail {P : Nat → Prop}
    (pairs : ∀ y : Nat, 10^30 ≤ y →
      (∃ p : Nat, P p ∧ 10*y ≤ p ∧ 400*((p-10*y)*(p-10*y)) < 81*(10*y)) ∨
      (∃ p : Nat, P p ∧ y ≤ p ∧ 2500*((p-y)*(p-y)) < 49*y))
    (n : Nat) (hn : 10^16 ≤ n) :
    ∃ a k : Nat, 10^a ≤ k ∧ k < 10^(a+1) ∧ k ≤ n ∧ P (n*10^(a+1)+k) := by
  obtain ⟨a,l,u⟩ := scale n (by omega)
  let c := 10^a
  change 40*c ≤ n at l
  change n < 400*c at u
  have cp : 1 ≤ c := by omega
  let y := 10*c*n+c
  have big : 10^30 ≤ y := by
    have h := Nat.mul_le_mul (show 10^14 ≤ 10*c by omega) hn
    unfold y
    omega
  rcases pairs y big with ⟨p,hp,lp,size⟩ | ⟨p,hp,lp,size⟩
  · obtain ⟨e,f⟩ := limits cp l u size
    refine ⟨a+1,10*c+(p-10*y),?_,?_,f,?_⟩
    · rw [Nat.pow_succ]; unfold c; omega
    · rw [Nat.pow_succ,Nat.pow_succ]; unfold c at e ⊢; exact by omega
    · have eq : n*10^(a+1+1)+ (10*c+(p-10*y)) = p := by
        rw [Nat.pow_succ,Nat.pow_succ]
        have z : n * (10^a * 10 * 10) + 10*c = 10*y := by unfold y c; grind only
        omega
      rw [eq]
      exact hp
  · have h : p-y < 9*c := by
      apply Classical.byContradiction
      intro bad
      have v := Nat.mul_le_mul (show 9*c ≤ p-y by omega) (show 9*c ≤ p-y by omega)
      have w := Nat.mul_le_mul_left c (show n+1 ≤ 400*c by omega)
      unfold y at *
      grind only
    refine ⟨a,c+(p-y),?_,?_,by omega,?_⟩
    · change c ≤ _; omega
    · rw [Nat.pow_succ]; unfold c at h ⊢; omega
    · have eq : n*10^(a+1)+(c+(p-y)) = p := by
        rw [Nat.pow_succ]
        have z : n*(10^a*10)+c=y := by unfold y c; grind only
        omega
      rw [eq]
      exact hp

private theorem middle {P : Nat → Prop}
    (gaps : ∀ x : Nat, 10000 ≤ x → x+1724 ≤ 10^20 →
      ∃ p : Nat, P p ∧ x ≤ p ∧ p < x+1724 ∧
        (x < 100000 → p < x+90) ∧ (x < 10000000 → p < x+900))
    (n : Nat) (hn : 100 ≤ n) (hu : n < 10^16) :
    ∃ a k : Nat, 10^a ≤ k ∧ k < 10^(a+1) ∧ k ≤ n ∧ P (n*10^(a+1)+k) := by
  by_cases e : n < 1000
  · obtain ⟨p,hp,lo,_,h,_⟩ := gaps (100*n+10) (by omega) (by omega)
    have := h (by omega)
    refine ⟨1,p-100*n,by omega,by omega,by omega,?_⟩
    rw [show n*10^(1+1)+(p-100*n)=p by omega]
    exact hp
  by_cases f : n < 10000
  · obtain ⟨p,hp,lo,_,_,h⟩ := gaps (1000*n+100) (by omega) (by omega)
    have := h (by omega)
    refine ⟨2,p-1000*n,by omega,by omega,by omega,?_⟩
    rw [show n*10^(2+1)+(p-1000*n)=p by omega]
    exact hp
  obtain ⟨p,hp,lo,hi,_,_⟩ := gaps (10000*n+1000) (by omega) (by omega)
  refine ⟨3,p-10000*n,by omega,by omega,by omega,?_⟩
  rw [show n*10^(3+1)+(p-10000*n)=p by omega]
  exact hp

private theorem lenTen (digits : Nat → List Nat) (dz : digits 0 = [])
    (ds : ∀ v : Nat, 0 < v → digits v = v%10 :: digits (v/10))
    (k d : Nat) (lo : 10^d ≤ k) (hi : k < 10^(d+1)) :
    (digits k).length = d+1 := by
  have pos : 0 < k := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo
  induction d generalizing k with
  | zero =>
    rw [ds k pos, Nat.div_eq_of_lt (show k < 10 by omega), dz]
    rfl
  | succ d ih =>
    have l : 10^d ≤ k/10 := (Nat.le_div_iff_mul_le (by decide)).2 (by rw [← Nat.pow_succ]; exact lo)
    have h : k/10 < 10^(d+1) := (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [← Nat.pow_succ]; exact hi)
    have m : 0 < k/10 := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) l
    rw [ds k pos, List.length_cons, ih _ l h m]

set_option maxHeartbeats 2500000 in
private theorem tiny (n : Nat) (hn : 1 ≤ n) (hu : n < 100) (hne : n ≠ 2) :
    ∃ d k : Nat, 10^d ≤ k ∧ k < 10^(d+1) ∧ k ≤ n ∧ Nat.Prime (n*10^(d+1)+k) := by
  interval_cases n
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · omega
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,9,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨1,11,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨1,17,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,9,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,9,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨1,13,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨1,23,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨1,11,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,9,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,9,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,9,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨1,19,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨1,23,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,9,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,7,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by decide,by norm_num⟩

open OMA.S_oeis_a068696

private theorem decimalLength (k d : Nat) (lo : 10^d ≤ k) (hi : k < 10^(d+1)) :
    (Nat.digits 10 k).length = d+1 := by
  exact lenTen (Nat.digits 10) (Nat.digits_zero 10)
    (fun _ hv => Nat.digits_def' (by decide) hv) k d lo hi

private theorem exceptional : a 2 = 0 := by
  unfold a
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨bounds,prime⟩ := Finset.mem_filter.mp hk
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp bounds
  unfold concat at prime
  rw [decimalLength k 0 (by omega) (by omega)] at prime
  rcases (show k = 1 ∨ k = 2 by omega) with h|h <;> subst k <;> norm_num at prime

-- A finite prime-gap bound, with two smaller cutoffs for shorter suffixes.
def H1 : Prop := ∀ x : Nat, 10000 ≤ x → x+1724 ≤ 10^20 →
    ∃ p : Nat, Nat.Prime p ∧ x ≤ p ∧ p < x+1724 ∧
      (x < 100000 → p < x+90) ∧ (x < 10000000 → p < x+900)

-- At least one of two intervals whose left endpoints differ by a factor of ten
-- contains a prime. Their lengths are 0.45 sqrt(10y) and 0.14 sqrt(y).
def H2 : Prop := ∀ y : Nat, 10^30 ≤ y →
    (∃ p : Nat, Nat.Prime p ∧ 10*y ≤ p ∧ 400*((p-10*y)*(p-10*y)) < 81*(10*y)) ∨
    (∃ p : Nat, Nat.Prime p ∧ y ≤ p ∧ 2500*((p-y)*(p-y)) < 49*y)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a068696.main := by
  intro h1 h2 n hn
  by_cases e : n = 2
  · subst n
    exact iff_of_true exceptional rfl
  have existsSuffix : ∃ d k : Nat, 10^d ≤ k ∧ k < 10^(d+1) ∧ k ≤ n ∧
      Nat.Prime (n*10^(d+1)+k) := by
    by_cases u : n < 100
    · exact tiny n hn u e
    by_cases b : n < 10^16
    · exact middle (P := Nat.Prime) h1 n (by omega) b
    · exact tail (P := Nat.Prime) h2 n (by omega)
  obtain ⟨d,k,lo,hi,bound,prime⟩ := existsSuffix
  have kp : 0 < k := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo
  have ha : 0 < a n := by
    unfold a
    apply Finset.card_pos.mpr
    refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨kp,bound⟩,?_⟩⟩
    unfold concat
    rw [decimalLength k d lo hi]
    exact prime
  omega

end OMA.R_oeis_a068696_R3
