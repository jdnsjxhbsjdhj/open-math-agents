import OMAReductions.R_Erdos1107_erdos_1107_R1

namespace OMA.R_Erdos1107_erdos_1107_R1_H1_R2
open Filter

/-- The primitive range of Legendre's three-square theorem. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 4 ≠ 0 → n % 8 ≠ 7 → ∃ x y z : ℕ, x^2 + y^2 + z^2 = n

/-- On the exceptional odd progression allow one cubic coefficient. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 8 = 7 →
    ∃ x y z d : ℕ, x^2 + y^2 + d^3 * z^2 = n

lemma fullTerm (d z : ℕ) : Nat.Full 2 (d^3 * z^2) := by
  intro p hp
  obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
  rcases h.dvd_mul.mp hd with ha | hb
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd (h.dvd_of_dvd_pow ha) 2).trans
      (pow_dvd_pow d (by decide : 2 ≤ 3))) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (h.dvd_of_dvd_pow hb) 2) _

lemma pack (n x y z d : ℕ) (he : x^2 + y^2 + d^3 * z^2 = n) :
    Erdos1107.SumOfRPowerful 2 n := by
  refine ⟨[x^2, y^2, d^3 * z^2], by simp, ?_, by simpa [add_assoc] using he⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · simpa using fullTerm 1 x
  · simpa using fullTerm 1 y
  · exact fullTerm d z


/-- If two coordinates have matching parity, doubling the form gives
two squares and eight times a square, using the even third coordinate. -/
lemma doubleForm (a b c : ℕ) (hc : c % 2 = 0) :
    (∃ x y z d : ℕ, x^2 + y^2 + d^3 * z^2 = (2 * (a^2 + b^2 + c^2))) := by
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hc
  subst c
  rcases le_total a b with h | h
  · refine ⟨a+b,b-a,t,2,?_⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring
  · refine ⟨a+b,a-b,t,2,?_⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring

lemma fourMul (h : H1) (m : ℕ) (hm : m % 4 ≠ 0) :
    (∃ x y z d : ℕ, x^2 + y^2 + d^3 * z^2 = (4*m)) := by
  by_cases he : m % 8 = 7
  · obtain ⟨a,b,c,habc⟩ := h (2*m) (by omega) (by omega)
    rw [show 4*m = 2*(a^2+b^2+c^2) by omega]
    by_cases hc : c % 2 = 0
    · exact doubleForm a b c hc
    by_cases hb : b % 2 = 0
    · rw [add_right_comm]
      exact doubleForm a c b hb
    have ha : a % 2 = 0 := by
      have heven := congrArg (fun x : ℕ => x % 2) habc
      by_contra hn
      change (a^2+b^2+c^2) % 2 = (2*m) % 2 at heven
      rw [Nat.add_mod, Nat.add_mod (a^2), Nat.pow_mod a, Nat.pow_mod b, Nat.pow_mod c,
        show a % 2 = 1 by omega, show b % 2 = 1 by omega, show c % 2 = 1 by omega,
        Nat.mul_mod_right] at heven
      norm_num at heven
    rw [add_comm (a^2) (b^2), add_right_comm]
    exact doubleForm b c a ha
  obtain ⟨a,b,c,habc⟩ := h m hm he
  refine ⟨2*a,2*b,2*c,1,?_⟩
  rw [← habc]
  ring

lemma multiples (h : H1) (m : ℕ) : (∃ x y z d : ℕ, x^2 + y^2 + d^3 * z^2 = (4*m)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m % 4 = 0
    · by_cases hz : m = 0
      · exact ⟨0,0,0,1,by simp [hz]⟩
      obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero hm
      obtain ⟨x,y,z,d,he⟩ := ih k (by omega)
      refine ⟨2*x,2*y,2*z,d,?_⟩
      calc
        _ = 4*(x^2+y^2+d^3*z^2) := by ring
        _ = _ := by rw [he]
    exact fourMul h m hm

theorem main : H1 → H2 → OMA.R_Erdos1107_erdos_1107_R1.H1 := by
  intro h h2
  unfold OMA.R_Erdos1107_erdos_1107_R1.H1
  unfold H2 at h2
  filter_upwards [h2] with n hn
  suffices (∃ x y z d : ℕ, x^2 + y^2 + d^3 * z^2 = n) by
    obtain ⟨x,y,z,d,he⟩ := this
    exact pack n x y z d he
  by_cases hm : n % 4 = 0
  · obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero hm
    exact multiples h m
  by_cases he : n % 8 = 7
  · exact hn he
  obtain ⟨x,y,z,hz⟩ := h n hm he
  exact ⟨x,y,z,1,by simpa using hz⟩

end OMA.R_Erdos1107_erdos_1107_R1_H1_R2
