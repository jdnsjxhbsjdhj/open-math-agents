import OMAReductions.R_mo_461569_R2_H1_R1_H3_R1

-- Reduction mo-461569.R2.H1.R1.H3.R1.H4.R1 of step mo-461569.R2.H1.R1.H3.R1.H4
-- Credit: @dchaplinsky

namespace OMA.R_mo_461569_R2_H1_R1_H3_R1_H4_R1

/-!
Let A = 2^m v and B = 5^(m+4) w. Since they differ by one,
(A+B)² = 1 + 2500·10^m vw. A final digit 4 in vw would leave one
higher power of ten. Modulo eleven the corresponding square term
has even exponent. Writing that term as y², the difference between
A+B and y is at most 2^(m+4). But y and B have a common power of
five larger than that bound plus one. This excludes both possible
orders of the two neighbours using 2 ∣ A and 4 ∣ y.

In the remaining cases, multiply the neighbour equation by w to
eliminate v. The resulting constraints on the ordered exponents
and the odd factor w contain no digit functions.
-/

-- The two neighbours have sum x. The larger one is at least 5^(m+4).
-- An ending of 4 and a single other power of ten put x close to y.
private theorem near (m a x : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hx : 5^(m+4) ≤ x)
    (he : x^2 = 1+10^(m+4)+25*10^(m+a+2)) :
    ∃ y j : ℕ, 4 ∣ y ∧ 5^j ∣ y ∧ j ≤ m+4 ∧ y < x ∧ x+1 < y + 5^j := by
  have cycle (j : ℕ) : 10^j ≡ 10^(j%2) [MOD 11] := by
    have h : 10^2 ≡ 1 [MOD 11] := by decide
    have t := (h.pow (j/2)).mul_left (10^(j%2))
    rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at t
    exact t
  have g := ((cycle (m+4)).add_left 1).add ((cycle (m+a+2)).mul_left 25)
  rw [← he] at g
  have tab : ∀ i : Fin 11, ∀ j k : Fin 2,
      i.val^2 ≡ 1 + 10^j.val + 25*10^k.val [MOD 11] → k.val = 0 := by decide
  have heven : (m+a+2)%2 = 0 :=
    tab ⟨x%11, by omega⟩ ⟨(m+4)%2, by omega⟩ ⟨(m+a+2)%2, by omega⟩
      (((Nat.mod_modEq x 11).pow 2).trans g)
  let y := 5 * 10^((m+a+2)/2)
  have heq : x^2 = y^2 + (1 + 10000*10^m) := by
    have ep : 10^(m+a+2) = (10^((m+a+2)/2))^2 := by
      rw [← pow_mul, show (m+a+2)/2*2 = m+a+2 by omega]
    rw [he, ep, pow_add (10 : ℕ) m 4]
    dsimp [y]
    ring
  have hlt : y < x := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    omega

  let j := (m+6)/2
  have h4 : 4 ∣ y := by
    have hh : 4 ∣ 10^((m+a+2)/2) := dvd_trans (by decide : 4 ∣ (10:ℕ)^2)
      (pow_dvd_pow _ (by omega))
    exact dvd_mul_of_dvd_right hh _
  have h5 : 5^j ∣ y := by
    apply dvd_trans (pow_dvd_pow 5 (show j ≤ (m+a+2)/2+1 by unfold j; omega))
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _)
  refine ⟨y,j,h4,h5,by unfold j; omega,hlt,?_⟩
  have hj : 2^(m+5) ≤ 5^j := by
    calc
      _ ≤ 2^(2*j) := Nat.pow_le_pow_right (by decide) (by unfold j; omega)
      _ = 4^j := by rw [pow_mul, show (2:ℕ)^2 = 4 by decide]
      _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  have hmin : 2 ≤ 2^(m+4) :=
    Nat.le_self_pow (by omega : m+4 ≠ 0) 2
  have hmin5 : 2 ≤ 5^(m+4) :=
    le_trans (by decide : 2 ≤ 5) (Nat.le_self_pow (by omega : m+4 ≠ 0) 5)
  have heq' : x^2 = y^2 + (1 + 2^(m+4)*5^(m+4)) := by
    rw [← mul_pow, show (2:ℕ)*5 = 10 by decide, pow_add (10:ℕ) m 4, mul_comm _ (10^4)]
    exact heq
  have hg : x ≤ y + 2^(m+4) := by
    by_contra! h
    have hmul := Nat.mul_le_mul (show 2^(m+4)+1 ≤ x-y by omega)
      (show 5^(m+4) ≤ x+y by omega)
    have hd := congrArg (fun z : ℕ => z * (x+y)) (Nat.sub_add_cancel (le_of_lt hlt))
    nlinarith only [hmin5, heq', hmul, hd]
  rw [show m+5=m+4+1 by omega, pow_succ] at hj
  omega

private theorem noFour (m v w : ℕ) (hm : 1 ≤ m) (hw : 1 ≤ w)
    (h : 2^m*v+1=5^(m+4)*w ∨ 5^(m+4)*w+1=2^m*v) (a : ℕ) (ha : 1 ≤ a)
    (he : v*w = 4 + 10^a) : False := by
  let A := 2^m*v
  let B := 5^(m+4)*w
  have hab : A+1=B ∨ B+1=A := h
  have hb : 5^(m+4) ≤ B := Nat.le_mul_of_pos_right _ hw
  have hprod : A*B = 625*10^m*(4+10^a) := by
    unfold A B
    rw [← he, pow_add, show (10:ℕ) = 2*5 by decide, mul_pow]
    ring
  have heq : (A+B)^2 = 1+10^(m+4)+25*10^(m+a+2) := by
    have hsq : (A+B)^2 = 1+4*(A*B) := by
      rcases hab with hh|hh
      · rw [← hh]
        ring
      · rw [← hh]
        ring
    rw [hsq,hprod]
    simp only [pow_add]
    ring
  obtain ⟨y,j,hy4,hy5,hj,hlt,hs⟩ := near m a (A+B) hm ha (by omega) heq
  have hB : 5^j ∣ B := dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _
  have hA : 2 ∣ A := dvd_mul_of_dvd_left (dvd_pow (dvd_refl 2) (by omega)) _
  rcases hab with hh | hh
  · have hd : 5^j ∣ 2*B - y := Nat.dvd_sub (dvd_mul_of_dvd_right hB _) hy5
    have := Nat.le_of_dvd (show 0 < 2*B-y by omega) hd
    omega
  · have hp : 0 < 2*B - y := by omega
    have hd : 5^j ∣ 2*B - y := Nat.dvd_sub (dvd_mul_of_dvd_right hB _) hy5
    have := Nat.le_of_dvd hp hd
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edb3fa0da8128ded385d549264aa50002e93a249/reductions/OeisA195441.conjecture.R1.H2.R1.H2.R1.lean#L15-L23 (via LTS Wiki)
-- Expand every digit in place, keeping the positions in increasing order.
private theorem powers (ds : List ℕ) :
    ∃ es : List ℕ, es.length = ds.sum ∧ (es.map (10 ^ ·)).sum = Nat.ofDigits 10 ds ∧
      es.Pairwise (· ≤ ·) := by
  induction ds with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons d ds ih =>
    obtain ⟨es, hlen, hsum, hord⟩ := ih
    refine ⟨List.replicate d 0 ++ es.map Nat.succ, by simp [hlen], ?_, ?_⟩
    · simp [List.map_append, List.map_map, Function.comp_def, pow_succ',
        List.sum_map_mul_left, hsum, Nat.ofDigits_cons]
    · refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr le_rfl),
        List.pairwise_map.mpr ?_, ?_⟩
      · simpa using hord
      · intro a ha b _
        rw [(List.mem_replicate.mp ha).2]
        exact Nat.zero_le _

-- Multiplying the neighbouring-number equations by w eliminates v.
-- Repetition in the exponents encodes digits greater than one.
def H1 : Prop := ∀ m w a b c d : ℕ, 1 ≤ m → 1 ≤ w → Odd w →
    a ≤ b → b ≤ c → c ≤ d →
    ¬ (2^m*(1 + 10*(10^a+10^b+10^c+10^d)) + w = 5^(m+4)*w^2 ∨
       2^m*(1 + 10*(10^a+10^b+10^c+10^d)) = 5^(m+4)*w^2 + w)

def H2 : Prop := ∀ m w a b c : ℕ, 1 ≤ m → 1 ≤ w → Odd w →
    a ≤ b → b ≤ c →
    ¬ (2^m*(2 + 10*(10^a+10^b+10^c)) + w = 5^(m+4)*w^2 ∨
       2^m*(2 + 10*(10^a+10^b+10^c)) = 5^(m+4)*w^2 + w)

def H3 : Prop := ∀ m w a b : ℕ, 1 ≤ m → 1 ≤ w → Odd w → a ≤ b →
    ¬ (2^m*(3 + 10*(10^a+10^b)) + w = 5^(m+4)*w^2 ∨
       2^m*(3 + 10*(10^a+10^b)) = 5^(m+4)*w^2 + w)

theorem mixed (h₁ : H1) (h₂ : H2) (h₃ : H3) (m v w : ℕ)
    (noFour : ∀ a : ℕ, 1 ≤ a → v*w ≠ 4+10^a)
    (hm : 1 ≤ m) (hv : 1 ≤ v) (hw : 1 ≤ w) (ht : ¬10 ∣ v*w)
    (he : 2^m*v+1=5^(m+4)*w ∨ 5^(m+4)*w+1=2^m*v) :
    (Nat.digits 10 (v*w)).sum ≠ 5 := by
  intro hs
  have hwodd : Odd w := by
    have hd : 2 ∣ 2^m*v := dvd_mul_of_dvd_left (dvd_pow (dvd_refl 2) (by omega)) _
    have ho : ¬ 2 ∣ w := by
      intro h
      have := dvd_mul_of_dvd_right h (5^(m+4))
      omega
    exact ⟨w/2, by omega⟩
  have htop : 5 < v*w := by
    have hmw := Nat.le_mul_of_pos_right (5^(m+4)) hw
    have hvw := Nat.le_mul_of_pos_right v hw
    have hg : 5*2^m + 1 < 5^(m+4)*w := by
      apply lt_of_lt_of_le _ hmw
      rw [pow_add]
      have hp := Nat.one_le_pow m 2 (by decide)
      have h25 := Nat.pow_le_pow_left (by decide : 2 ≤ 5) m
      omega
    by_contra! h
    have := Nat.mul_le_mul_left (2^m) (show v ≤ 5 by omega)
    omega
  have step (z : ℕ) (hz : v*w = z) :
      2^m*z + w = 5^(m+4)*w^2 ∨ 2^m*z = 5^(m+4)*w^2 + w := by
    rw [← hz, ← mul_assoc, pow_two, ← mul_assoc]
    rcases he with e|e
    · left
      rw [← e]
      ring
    · right
      rw [← e]
      ring
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (Nat.mul_pos hv hw).ne',
    List.sum_cons] at hs
  obtain ⟨es,hl,heq,ho⟩ := powers (Nat.digits 10 (v*w/10))
  rw [Nat.ofDigits_digits] at heq
  have hd : v*w%10 = 1 ∨ v*w%10 = 2 ∨ v*w%10 = 3 ∨ v*w%10 = 4 ∨ v*w%10 = 5 := by omega
  rcases hd with hd|hd|hd|hd|hd
  · obtain ⟨a,b,c,d,he'⟩ := List.length_eq_four.mp (show es.length=4 by omega)
    simp [he',List.pairwise_cons] at heq ho
    exact h₁ m w a b c d hm hw hwodd (by omega) (by omega) (by omega) (step _ (by omega))
  · obtain ⟨a,b,c,he'⟩ := List.length_eq_three.mp (show es.length=3 by omega)
    simp [he',List.pairwise_cons] at heq ho
    exact h₂ m w a b c hm hw hwodd (by omega) (by omega) (step _ (by omega))
  · obtain ⟨a,b,he'⟩ := List.length_eq_two.mp (show es.length=2 by omega)
    simp [he',List.pairwise_cons] at heq ho
    exact h₃ m w a b hm hw hwodd (by omega) (step _ (by omega))
  · obtain ⟨a,he'⟩ := List.length_eq_one_iff.mp (show es.length=1 by omega)
    simp [he'] at heq
    apply noFour (a+1) (by omega)
    rw [pow_succ']
    omega
  · have hn := List.length_eq_zero_iff.mp (show es.length=0 by omega)
    simp [hn] at heq
    omega

theorem main : H1 → H2 → H3 → OMA.R_mo_461569_R2_H1_R1_H3_R1.H4 := by
  intro h₁ h₂ h₃ m v w hm hv hw ht he
  exact mixed h₁ h₂ h₃ m v w (noFour m v w hm hw he) hm hv hw ht he

end OMA.R_mo_461569_R2_H1_R1_H3_R1_H4_R1
