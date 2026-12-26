import OMAReductions.R_oeis_a217494_R1_H1_R1_H2_R1
import Mathlib

private def M1171 : ℕ := 32071917236569804359352919638254932097308197515921089652428844601662346518117460644612991320408966715049689484819698310994701324572445193352162111332134748519695370405271632374980822012797100700263803944772214677615735093631298410165854867111962226377306848346701700200726424507392014154786692508454710011474763439495621925019151561344636444814342094847

private lemma M1171_eq : 2 ^ 1171 - 1 = M1171 := by decide +kernel

private def llStep (M x : ℕ) : ℕ := (x * x + M - 2) % M

private def llIter (M : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => llIter M k (llStep M x)

private lemma llIter_eq (M : ℕ) :
    ∀ k x : ℕ, llIter M k x = ((fun x : ℕ => (x ^ 2 + M - 2) % M)^[k]) x := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [llIter, ih, Function.iterate_succ_apply]
    simp only [llStep, sq]

private lemma ll_1171_ne : (llIter M1171 1169 4 != 0) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a217494_R1_H1_R1_H2_R1.H1 := by
  intro p hlo hhi _ hmod3 ⟨y, hy⟩
  have hy_lo : 47 ≤ y := by nlinarith
  have hy_hi : y ≤ 53 := by nlinarith
  have hp_eq : p = 1171 := by
    interval_cases y <;> omega
  subst hp_eq
  rw [M1171_eq, ← llIter_eq M1171 1169 4]
  have h := ll_1171_ne
  simp only [bne_iff_ne, ne_eq] at h
  exact h
