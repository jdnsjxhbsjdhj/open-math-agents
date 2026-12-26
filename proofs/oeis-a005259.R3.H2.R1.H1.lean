import OMAReductions.R_oeis_a005259_R3_H2_R1

-- Credit: @TurtlesMaster1

namespace OMA.Sol_oeis_a005259_R3_H2_R1_H1

private def powModF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m, acc => acc % m
  | fuel + 1, b, e, m, acc =>
    if e = 0 then acc % m
    else if e % 2 = 1 then powModF fuel ((b * b) % m) (e / 2) m ((acc * b) % m)
    else powModF fuel ((b * b) % m) (e / 2) m acc

private lemma powModF_spec : ∀ fuel b e m acc, e < 2 ^ fuel →
    powModF fuel b e m acc = (acc * b ^ e) % m
  | 0, b, e, m, acc, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModF]
  | fuel + 1, b, e, m, acc, he => by
    unfold powModF
    split_ifs with h0 hodd
    · subst h0; simp
    · have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powModF_spec fuel ((b * b) % m) (e / 2) m ((acc * b) % m) hhalf]
      have heq : e = 2 * (e / 2) + 1 := by omega
      have h1 : ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m =
          (acc * b * (b * b) ^ (e / 2)) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [h1]
      congr 1
      conv_rhs => rw [heq, pow_add, pow_one, pow_mul]
      ring
    · have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powModF_spec fuel ((b * b) % m) (e / 2) m acc hhalf]
      have heq : e = 2 * (e / 2) := by omega
      have h1 : (acc * ((b * b) % m) ^ (e / 2)) % m =
          (acc * (b * b) ^ (e / 2)) % m := by
        rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [h1]
      congr 1
      conv_rhs => rw [heq, pow_mul]
      ring

private def isPrimeFast (n : ℕ) : Bool :=
  2 ≤ n && ([2, 3, 5, 7, 11, 13, 17].all fun d => d * d > n || n % d != 0)

private lemma isPrimeFast_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 300) :
    isPrimeFast p = true := by
  unfold isPrimeFast
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hp.two_le, ?_⟩
  rw [List.all_eq_true]
  intro d hd
  rw [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  by_contra h
  push_neg at h
  obtain ⟨hsq, hmod⟩ := h
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  have hd2 : 2 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
  · omega
  · subst hself; nlinarith

private abbrev CheckW (p : ℕ) : Prop :=
  isPrimeFast p = false ∨ p < 3 ∨ powModF 10 2 (p - 1) (p * p) 1 ≠ 1

set_option maxRecDepth 4000 in
private lemma check_all : ∀ p < 301, CheckW p := by decide

end OMA.Sol_oeis_a005259_R3_H2_R1_H1

open OMA.Sol_oeis_a005259_R3_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a005259_R3_H2_R1.H1 := by
  intro p hle hp h3 hmod _ _
  exfalso
  have hchk := check_all p (by omega)
  have hpf := isPrimeFast_of_prime hp hle
  rcases hchk with hf | hlt | hne
  · simp [hpf] at hf
  · omega
  · have hspec : powModF 10 2 (p - 1) (p * p) 1 = 2 ^ (p - 1) % (p * p) := by
      have h := powModF_spec 10 2 (p - 1) (p * p) 1 (by omega)
      simpa using h
    have hsq : p ^ 2 = p * p := sq p
    have h1 : 2 ^ (p - 1) % (p * p) = 1 := by
      change 2 ^ (p - 1) % p ^ 2 = 1 % p ^ 2 at hmod
      rw [hsq] at hmod
      rw [hmod, Nat.mod_eq_of_lt (by nlinarith)]
    exact hne (hspec.trans h1)
