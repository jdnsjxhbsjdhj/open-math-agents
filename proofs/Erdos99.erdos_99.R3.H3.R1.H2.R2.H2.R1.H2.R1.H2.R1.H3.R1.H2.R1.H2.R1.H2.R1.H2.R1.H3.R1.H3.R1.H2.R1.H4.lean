import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib
-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H4)
-- Credit: @Stratkoss
section
open EuclideanGeometry
open scoped InnerProductSpace
namespace Pasy
section obecne
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem posun {p : ℕ → F} {n : F} {k : ℕ} (h : ∀ i < k, √3 / 2 < ⟪p (i + 1) - p i, n⟫_ℝ)
    {i j : ℕ} (hij : i < j) (hj : j ≤ k) : ((j - i : ℕ) : ℝ) * (√3 / 2) < ⟪p j - p i, n⟫_ℝ := by
  induction j, hij using Nat.le_induction with
  | base => simpa using h i (by omega)
  | succ j hij ih =>
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    rw [← sub_add_sub_cancel (p (j + 1)) (p j) (p i), inner_add_left,
      show j + 1 - i = (j - i) + 1 by omega]
    push_cast; linarith
end obecne
structure JePas (p : ℕ → ℝ²) (e n : ℝ²) (k : ℕ) : Prop where
  e1 : ‖e‖ = 1
  n1 : ‖n‖ = 1
  en : ⟪e, n⟫_ℝ = 0
  krok : ∀ i < k, ‖p (i + 1) - p i‖ = 1
  uhel : ∀ i < k, |⟪p (i + 1) - p i, e⟫_ℝ| < 1 / 2
  vpred : ∀ i < k, 0 < ⟪p (i + 1) - p i, n⟫_ℝ
theorem ic (v w : ℝ²) : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
theorem nc (v : ℝ²) : ‖v‖ = 1 ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]; simp
theorem rozklad {e n : ℝ²} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫_ℝ = 0) (v w : ℝ²) :
    ⟪v, w⟫_ℝ = ⟪v, e⟫_ℝ * ⟪w, e⟫_ℝ + ⟪v, n⟫_ℝ * ⟪w, n⟫_ℝ := by
  rw [nc] at he hn
  simp only [ic] at *
  have h0 : n 0 ^ 2 = e 1 ^ 2 := by
    linear_combination (e 0 * n 0 - e 1 * n 1) * hen - (n 0 ^ 2) * he + (e 1 ^ 2) * hn
  have h1 : n 1 ^ 2 = e 0 ^ 2 := by linarith
  have h2 : e 0 * e 1 + n 0 * n 1 = 0 := by
    linear_combination (e 0 * n 1 + e 1 * n 0) * hen - (n 0 * n 1) * he - (e 0 * e 1) * hn
  linear_combination (-(v 0 * w 0)) * (he + h0) - (v 1 * w 1) * (he + h1) - (v 0 * w 1 + v 1 * w 0) * h2
variable {p p' : ℕ → ℝ²} {e n e' n' : ℝ²} {k k' : ℕ}
theorem JePas.slozka (h : JePas p e n k) {i : ℕ} (hi : i < k) :
    √3 / 2 < ⟪p (i + 1) - p i, n⟫_ℝ := by
  have r := rozklad h.e1 h.n1 h.en (p (i + 1) - p i) (p (i + 1) - p i)
  rw [real_inner_self_eq_norm_sq, h.krok i hi] at r
  have hu := sq_lt_sq' (by linarith [(abs_lt.mp (h.uhel i hi)).1]) (abs_lt.mp (h.uhel i hi)).2
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine lt_of_pow_lt_pow_left₀ 2 (h.vpred i hi).le ?_
  rw [div_pow, h3]; nlinarith
theorem JePas.pocet_le (h : JePas p e n k) {D : ℝ} (hD : dist (p k) (p 0) ≤ D) :
    (k : ℝ) ≤ 2 * D / √3 := by
  have h3 : 0 < √3 := by positivity
  rw [le_div_iff₀ h3]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := dist_nonneg.trans hD; norm_num; exact this
  have h1 := posun (fun _ => h.slozka) hk le_rfl
  have h2 := real_inner_le_norm (p k - p 0) n
  rw [h.n1, mul_one, ← dist_eq_norm] at h2
  rw [Nat.sub_zero] at h1
  linarith
structure Spolecny (p : ℕ → ℝ²) (e : ℝ²) (p' : ℕ → ℝ²) (e' : ℝ²) (i i' : ℕ) : Prop where
  s1 : p (i + 1) - p i = e' ∨ p (i + 1) - p i = -e'
  s2 : p' (i' + 1) - p' i' = e ∨ p' (i' + 1) - p' i' = -e
  stred : p i + p (i + 1) + e = p' i' + p' (i' + 1) + e'
end Pasy
end
section
open EuclideanGeometry Set
open scoped InnerProductSpace
namespace Osy
noncomputable def osa (p : ℕ → ℝ²) (e : ℝ²) (i : ℕ) (t : ℝ) : ℝ² :=
  p i + (1 / 2 : ℝ) • e + t • (p (i + 1) - p i)
def Osa (p : ℕ → ℝ²) (e : ℝ²) (k : ℕ) : Set ℝ² := {z | ∃ i < k, ∃ t ∈ Icc (0 : ℝ) 1, z = osa p e i t}
def dt (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0
theorem nsq (v : ℝ²) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Pasy.ic]; ring
def Strana (a e s x f : ℝ²) : Prop :=
  (f = e ∧ (x = a ∨ x = a + s)) ∨ (f = -e ∧ (x = a + e ∨ x = a + e + s)) ∨
    (f = s ∧ (x = a ∨ x = a + e)) ∨ (f = -s ∧ (x = a + s ∨ x = a + e + s))
theorem vahy {α β w D1 D2 D3 D4 : ℝ} (ha : α ∈ Icc (0 : ℝ) 1) (hb : β ∈ Icc (0 : ℝ) 1)
    (hh : α = 1 / 2 ∨ w = 1 / 2) (h1 : w ^ 2 ≤ D1 ∨ (1 - w) ^ 2 ≤ D1)
    (h2 : 1 - w + w ^ 2 ≤ D2) (h3 : 1 - w + w ^ 2 ≤ D3) (h4 : 1 - w + w ^ 2 ≤ D4)
    (h : (1 - α) * (1 - β) * D1 + α * (1 - β) * D2 + (1 - α) * β * D3 + α * β * D4 =
      α * (1 - α) + β * (1 - β)) : False := by
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨b0, b1⟩ := hb
  have k2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg a0 (sub_nonneg.mpr b1))
  have k3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sub_nonneg.mpr a1) b0)
  have k4 := mul_le_mul_of_nonneg_left h4 (mul_nonneg a0 b0)
  have k0 := mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr b1)
  rcases hh with rfl | rfl
  · rcases h1 with h1 | h1 <;> have k1 := mul_le_mul_of_nonneg_left h1 k0
    · nlinarith [sq_nonneg (w + (1 - β) / 4 - 1 / 2), sq_nonneg ((1 - β) / 2 - 1 / 3)]
    · nlinarith [sq_nonneg (1 - w + (1 - β) / 4 - 1 / 2), sq_nonneg ((1 - β) / 2 - 1 / 3)]
  · have k1 : (1 - α) * (1 - β) * (1 / 4) ≤ (1 - α) * (1 - β) * D1 :=
      mul_le_mul_of_nonneg_left (by rcases h1 with h | h <;> linarith) k0
    nlinarith [sq_nonneg (α - β), sq_nonneg (α + β - 2 / 3)]
theorem dt_ne {e s : ℝ²} (he : ‖e‖ = 1) (hs : ‖s‖ = 1) (h : |⟪s, e⟫_ℝ| < 1 / 2) : dt e s ≠ 0 := by
  intro h0
  rw [Pasy.nc] at he hs
  have h1 := sq_lt_sq' (by linarith [(abs_lt.mp h).1]) (abs_lt.mp h).2
  rw [Pasy.ic] at h1
  unfold dt at h0
  nlinarith
theorem nezavisle {e s : ℝ²} (hd : dt e s ≠ 0) {α β : ℝ} (h : α • e + β • s = 0) :
    α = 0 ∧ β = 0 := by
  have h0 := congrArg (fun v : ℝ² => v 0) h
  have h1 := congrArg (fun v : ℝ² => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
  constructor <;> refine (mul_eq_zero.mp ?_).resolve_right hd <;> unfold dt
  · linear_combination s 1 * h0 - s 0 * h1
  · linear_combination e 0 * h1 - e 1 * h0
theorem dt_souradnice {e s : ℝ²} (hd : dt e s ≠ 0) (v : ℝ²) :
    v = (dt v s / dt e s) • e + (dt e v / dt e s) • s := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  fin_cases i <;> simp [dt] <;> ring
theorem tyc {A : Set ℝ²} (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {a e s x f : ℝ²}
    (he : ‖e‖ = 1) (hs : ‖s‖ = 1) (hf : ‖f‖ = 1) (hu : |⟪s, e⟫_ℝ| < 1 / 2)
    (c1 : a ∈ A) (c2 : a + e ∈ A) (c3 : a + s ∈ A) (c4 : a + e + s ∈ A) (hx : x ∈ A)
    (hy : x + f ∈ A) {α β w : ℝ} (ha : α ∈ Icc (0 : ℝ) 1) (hb : β ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Icc (0 : ℝ) 1) (hh : α = 1 / 2 ∨ w = 1 / 2)
    (h : a + α • e + β • s = x + w • f) : Strana a e s x f := by
  have hd := dt_ne he hs hu
  have hf' := (Pasy.nc _).mp hf
  let D : ℝ² → ℝ := fun c => ‖c - (x + w • f)‖ ^ 2
  have blizko : ∀ c ∈ A, (c = x ∨ c = x + f) ∨ 1 - w + w ^ 2 ≤ D c := by
    intro c hc
    by_cases h1 : c = x
    · exact .inl (.inl h1)
    by_cases h2 : c = x + f
    · exact .inl (.inr h2)
    right
    have d1 := one_le_pow₀ (n := 2) (dist_eq_norm c x ▸ sep c hc x hx h1)
    have d2 := one_le_pow₀ (n := 2) (dist_eq_norm c (x + f) ▸ sep c hc _ hy h2)
    have k1 := mul_le_mul_of_nonneg_left d1 (sub_nonneg.mpr hw.2)
    have k2 := mul_le_mul_of_nonneg_left d2 hw.1
    have : D c = (1 - w) * ‖c - x‖ ^ 2 + w * ‖c - (x + f)‖ ^ 2 - w * (1 - w) := by
      simp only [D, nsq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (w ^ 2 - w) * hf'
    linarith
  have dole : ∀ c ∈ A, w ^ 2 ≤ D c ∨ (1 - w) ^ 2 ≤ D c := by
    intro c hc
    rcases blizko c hc with (rfl | rfl) | h
    · left; refine le_of_eq ?_
      simp only [D, nsq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-w ^ 2) * hf'
    · right; refine le_of_eq ?_
      simp only [D, nsq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-(1 - w) ^ 2) * hf'
    · left; linarith [hw.2]
  have soucet : (1 - α) * (1 - β) * D a + α * (1 - β) * D (a + e) + (1 - α) * β * D (a + s) +
      α * β * D (a + e + s) = α * (1 - α) + β * (1 - β) := by
    have e1 := (Pasy.nc _).mp he
    have e2 := (Pasy.nc _).mp hs
    simp only [D, ← h, nsq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination α * (1 - α) * e1 + β * (1 - β) * e2
  have ha' : 1 - α ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : 1 - β ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hh' : 1 - α = 1 / 2 ∨ w = 1 / 2 := hh.imp_left fun h => by linarith
  have ne : ∀ {α β : ℝ}, α • e + β • s = 0 → α = 0 ∧ β = 0 := fun h => nezavisle hd h
  have uh := abs_lt.mp hu
  have n1 : ‖e + s‖ ^ 2 ≠ 1 := by
    rw [norm_add_sq_real, he, hs, real_inner_comm]; intro h; linarith
  have n2 : ‖e - s‖ ^ 2 ≠ 1 := by
    rw [norm_sub_sq_real, he, hs, real_inner_comm]; intro h; linarith
  have dva : ∀ c d : ℝ², c ≠ d → (c = x ∨ c = x + f) → (d = x ∨ d = x + f) →
      (x = c ∧ f = d - c) ∨ (x = d ∧ f = c - d) := by
    rintro c d hne (rfl | rfl) (rfl | rfl)
    · exact (hne rfl).elim
    · exact .inl ⟨rfl, by abel⟩
    · exact .inr ⟨rfl, by abel⟩
    · exact (hne rfl).elim
  have f2 : ‖f‖ ^ 2 = 1 := by rw [hf, one_pow]
  have q12 : a ≠ a + e := fun h => by
    have := (ne (α := 1) (β := 0) (by linear_combination (norm := module) -h)).1; norm_num at this
  have q13 : a ≠ a + s := fun h => by
    have := (ne (α := 0) (β := 1) (by linear_combination (norm := module) -h)).2; norm_num at this
  have q14 : a ≠ a + e + s := fun h => by
    have := (ne (α := 1) (β := 1) (by linear_combination (norm := module) -h)).1; norm_num at this
  have q23 : a + e ≠ a + s := fun h => by
    have := (ne (α := 1) (β := -1) (by linear_combination (norm := module) h)).1; norm_num at this
  have q24 : a + e ≠ a + e + s := fun h => by
    have := (ne (α := 0) (β := 1) (by linear_combination (norm := module) -h)).2; norm_num at this
  have q34 : a + s ≠ a + e + s := fun h => by
    have := (ne (α := 1) (β := 0) (by linear_combination (norm := module) -h)).1; norm_num at this
  have s12 : _ → _ → Strana a e s x f := fun u v => by
    rcases dva _ _ q12 u v with ⟨rfl, r⟩ | ⟨rfl, r⟩
    · exact .inl ⟨by rw [r]; abel, .inl rfl⟩
    · exact .inr (.inl ⟨by rw [r]; abel, .inl rfl⟩)
  have s13 : _ → _ → Strana a e s x f := fun u v => by
    rcases dva _ _ q13 u v with ⟨rfl, r⟩ | ⟨rfl, r⟩
    · exact .inr (.inr (.inl ⟨by rw [r]; abel, .inl rfl⟩))
    · exact .inr (.inr (.inr ⟨by rw [r]; abel, .inl rfl⟩))
  have s24 : _ → _ → Strana a e s x f := fun u v => by
    rcases dva _ _ q24 u v with ⟨rfl, r⟩ | ⟨rfl, r⟩
    · exact .inr (.inr (.inl ⟨by rw [r]; abel, .inr rfl⟩))
    · exact .inr (.inr (.inr ⟨by rw [r]; abel, .inr rfl⟩))
  have s34 : _ → _ → Strana a e s x f := fun u v => by
    rcases dva _ _ q34 u v with ⟨rfl, r⟩ | ⟨rfl, r⟩
    · exact .inl ⟨by rw [r]; abel, .inr rfl⟩
    · exact .inr (.inl ⟨by rw [r]; abel, .inr rfl⟩)
  have s14 : (a = x ∨ a = x + f) → (a + e + s = x ∨ a + e + s = x + f) → Strana a e s x f :=
    fun u v => by
      exfalso
      rcases dva _ _ q14 u v with ⟨_, r⟩ | ⟨_, r⟩
      · exact n1 (by rw [← f2, r]; congr 2; abel)
      · exact n1 (by rw [← f2, r, ← norm_neg]; congr 2; abel)
  have s23 : (a + e = x ∨ a + e = x + f) → (a + s = x ∨ a + s = x + f) → Strana a e s x f :=
    fun u v => by
      exfalso
      rcases dva _ _ q23 u v with ⟨_, r⟩ | ⟨_, r⟩
      · exact n2 (by rw [← f2, r, ← norm_neg]; congr 2; abel)
      · exact n2 (by rw [← f2, r]; congr 2; abel)
  rcases blizko _ c1 with b1 | b1 <;> rcases blizko _ c2 with b2 | b2
  · exact s12 b1 b2
  · rcases blizko _ c3 with b3 | b3
    · exact s13 b1 b3
    rcases blizko _ c4 with b4 | b4
    · exact s14 b1 b4
    exact (vahy ha hb hh (dole _ c1) b2 b3 b4 soucet).elim
  · rcases blizko _ c3 with b3 | b3
    · exact s23 b2 b3
    rcases blizko _ c4 with b4 | b4
    · exact s24 b2 b4
    exact (vahy ha' hb hh' (dole _ c2) b1 b4 b3 (by linarith)).elim
  · rcases blizko _ c3 with b3 | b3 <;> rcases blizko _ c4 with b4 | b4
    · exact s34 b3 b4
    · exact (vahy ha hb' hh (dole _ c3) b4 b1 b2 (by linarith)).elim
    · exact (vahy ha' hb' hh' (dole _ c4) b3 b2 b1 (by linarith)).elim
    · exact (vahy ha hb hh (dole _ c1) b2 b3 b4 soucet).elim
variable {A : Set ℝ²} {p p' : ℕ → ℝ²} {e n e' n' : ℝ²} {k k' : ℕ}
def VA (A : Set ℝ²) (p : ℕ → ℝ²) (e : ℝ²) (k : ℕ) : Prop := ∀ i ≤ k, p i ∈ A ∧ p i + e ∈ A
theorem tyc_pas (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (h : Pasy.JePas p e n k)
    (hA : VA A p e k) {i : ℕ} (hi : i < k) {x f : ℝ²} (hf : ‖f‖ = 1) (hx : x ∈ A)
    (hy : x + f ∈ A) {α β w : ℝ} (ha : α ∈ Icc (0 : ℝ) 1) (hb : β ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Icc (0 : ℝ) 1) (hh : α = 1 / 2 ∨ w = 1 / 2)
    (e1 : p i + α • e + β • (p (i + 1) - p i) = x + w • f) :
    Strana (p i) e (p (i + 1) - p i) x f :=
  tyc sep h.e1 (h.krok i hi) hf (h.uhel i hi) (hA i hi.le).1 (hA i hi.le).2
    (by rw [add_sub_cancel]; exact (hA (i + 1) hi).1)
    (by rw [show p i + e + (p (i + 1) - p i) = p (i + 1) + e by abel]; exact (hA (i + 1) hi).2)
    hx hy ha hb hw hh e1
theorem B7a (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (h : Pasy.JePas p e n k)
    (hA : VA A p e k) {i : ℕ} (hi : i < k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x f : ℝ²}
    (hf : ‖f‖ = 1) (hx : x ∈ A) (hy : x + f ∈ A) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hz : osa p e i t = x + w • f) :
    w = 1 / 2 ∧ ∃ j, (t = 0 ∧ j = i ∨ t = 1 ∧ j = i + 1) ∧
      (f = e ∧ x = p j ∨ f = -e ∧ x = p j + e) := by
  have hd := dt_ne h.e1 (h.krok i hi) (h.uhel i hi)
  have S := tyc_pas sep h hA hi hf hx hy (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1) ht hw
    (.inl rfl) hz
  unfold osa at hz
  set s := p (i + 1) - p i with hs
  have ps : p (i + 1) = p i + s := by rw [hs]; abel
  rcases S with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · obtain ⟨u, v⟩ := nezavisle hd (α := 1 / 2 - w) (β := t) (by
      linear_combination (norm := module) hz)
    exact ⟨by linarith, i, .inl ⟨v, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨u, v⟩ := nezavisle hd (α := 1 / 2 - w) (β := t - 1) (by
      linear_combination (norm := module) hz)
    exact ⟨by linarith, i + 1, .inr ⟨by linarith, rfl⟩, .inl ⟨rfl, ps.symm⟩⟩
  · obtain ⟨u, v⟩ := nezavisle hd (α := w - 1 / 2) (β := t) (by
      linear_combination (norm := module) hz)
    exact ⟨by linarith, i, .inl ⟨v, rfl⟩, .inr ⟨rfl, rfl⟩⟩
  · obtain ⟨u, v⟩ := nezavisle hd (α := w - 1 / 2) (β := t - 1) (by
      linear_combination (norm := module) hz)
    exact ⟨by linarith, i + 1, .inr ⟨by linarith, rfl⟩, .inr ⟨rfl, by rw [ps]; abel⟩⟩
  · have := (nezavisle hd (α := 1 / 2) (β := t - w) (by linear_combination (norm := module) hz)).1
    norm_num at this
  · have := (nezavisle hd (α := -1 / 2) (β := t - w) (by linear_combination (norm := module) hz)).1
    norm_num at this
  · have := (nezavisle hd (α := 1 / 2) (β := t - 1 + w) (by
      linear_combination (norm := module) hz)).1
    norm_num at this
  · have := (nezavisle hd (α := -1 / 2) (β := t - 1 + w) (by
      linear_combination (norm := module) hz)).1
    norm_num at this
def Pricka (p : ℕ → ℝ²) (e : ℝ²) (k : ℕ) (p' : ℕ → ℝ²) (e' : ℝ²) (k' : ℕ) : Prop :=
  ∃ j ≤ k, ∃ j' ≤ k', e' = e ∧ p' j' = p j ∨ e' = -e ∧ p' j' = p j + e
theorem zustane (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (h : Pasy.JePas p e n k)
    (hA : VA A p e k) (h' : Pasy.JePas p' e' n' k') (hA' : VA A p' e' k') {i i' : ℕ} (hi : i < k)
    (hi' : i' < k') {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (hz : osa p e i t = osa p' e' i' t') {q : ℝ} (hq : q = 0 ∨ q = 1) :
    ∃ α ∈ Icc (0 : ℝ) 1, ∃ β ∈ Icc (0 : ℝ) 1,
      p i + α • e + β • (p (i + 1) - p i) = osa p' e' i' q := by
  have hd := dt_ne h.e1 (h.krok i hi) (h.uhel i hi)
  have ns := h.krok i hi
  set s := p (i + 1) - p i with hs
  have ps : p (i + 1) = p i + s := by rw [hs]; abel
  let al : ℝ → ℝ := fun τ => dt (osa p' e' i' τ - p i) s / dt e s
  let be : ℝ → ℝ := fun τ => dt e (osa p' e' i' τ - p i) / dt e s
  have bod : ∀ τ, p i + al τ • e + be τ • s = osa p' e' i' τ := fun τ => by
    have := dt_souradnice hd (osa p' e' i' τ - p i)
    rw [add_assoc, ← this]; abel
  let g : ℝ → ℝ := fun τ => min (min (al τ) (1 - al τ)) (min (be τ) (1 - be τ))
  have hc : Continuous g := by
    simp only [g, al, be, dt, osa, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
    fun_prop
  have start : 0 < g t' := by
    have e1 := (bod t').trans hz.symm
    unfold osa at e1
    obtain ⟨u, v⟩ := nezavisle hd (α := al t' - 1 / 2) (β := be t' - t) (by
      linear_combination (norm := module) e1)
    have u' : al t' = 1 / 2 := by linarith
    have v' : be t' = t := by linarith
    simp only [g, u', v']
    refine lt_min (lt_min ?_ ?_) (lt_min ht.1 ?_) <;> linarith [ht.2]
  have meze : ∀ τ, 0 ≤ g τ → al τ ∈ Icc (0 : ℝ) 1 ∧ be τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
    obtain ⟨u, v⟩ := le_min_iff.mp hτ
    obtain ⟨u1, u2⟩ := le_min_iff.mp u
    obtain ⟨v1, v2⟩ := le_min_iff.mp v
    exact ⟨⟨u1, by linarith⟩, v1, by linarith⟩
  by_cases hg : 0 ≤ g q
  · exact ⟨_, (meze q hg).1, _, (meze q hg).2, bod q⟩
  exfalso
  push Not at hg
  obtain ⟨τ, hτ, h0⟩ := intermediate_value_uIcc (a := t') (b := q) hc.continuousOn
    (show (0 : ℝ) ∈ uIcc (g t') (g q) from mem_uIcc.mpr (.inr ⟨hg.le, start.le⟩))
  have hqI : q ∈ Icc (0 : ℝ) 1 := by rcases hq with rfl | rfl <;> simp
  have hτI : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ⟨ht'.1.le, ht'.2.le⟩ hqI hτ
  have hτq : τ ≠ q := fun h => by rw [h] at h0; linarith
  have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by
    rcases hq with rfl | rfl
    · rw [uIcc_of_ge ht'.1.le] at hτ
      exact ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτq), hτ.2.trans_lt ht'.2⟩
    · rw [uIcc_of_le ht'.2.le] at hτ
      exact ⟨ht'.1.trans_le hτ.1, lt_of_le_of_ne hτ.2 hτq⟩
  obtain ⟨Ia, Ib⟩ := meze τ h0.ge
  have spor : ∀ x f : ℝ², ‖f‖ = 1 → x ∈ A → x + f ∈ A → ∀ w ∈ Icc (0 : ℝ) 1,
      osa p' e' i' τ ≠ x + w • f := fun x f hf hx hy w hw e1 => by
    obtain ⟨_, _, ⟨r, _⟩ | ⟨r, _⟩, _⟩ := B7a sep h' hA' hi' hτI hf hx hy hw e1
    · exact hτ'.1.ne' r
    · exact hτ'.2.ne r
  have a1 := hA i hi.le
  have a2 := hA (i + 1) hi
  rw [ps] at a2
  have b := bod τ
  rcases min_choice (min (al τ) (1 - al τ)) (min (be τ) (1 - be τ)) with r | r <;>
    simp only [g] at h0 <;> rw [r] at h0
  · rcases min_choice (al τ) (1 - al τ) with r | r <;> rw [r] at h0
    · exact spor (p i) s ns a1.1 a2.1 _ Ib (by rw [← b, h0]; module)
    · have h0 : al τ = 1 := by linarith
      exact spor (p i + e) s ns a1.2 (by rw [show p i + e + s = p i + s + e by abel]; exact a2.2)
        _ Ib (by rw [← b, h0]; module)
  · rcases min_choice (be τ) (1 - be τ) with r | r <;> rw [r] at h0
    · exact spor (p i) e h.e1 a1.1 a1.2 _ Ia (by rw [← b, h0]; module)
    · have h0 : be τ = 1 := by linarith
      exact spor (p i + s) e h.e1 a2.1 a2.2 _ Ia (by rw [← b, h0]; module)
theorem B7b (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (h : Pasy.JePas p e n k)
    (hA : VA A p e k) (h' : Pasy.JePas p' e' n' k') (hA' : VA A p' e' k') {z : ℝ²}
    (hz : z ∈ Osa p e k) (hz' : z ∈ Osa p' e' k') :
    (∃ i < k, ∃ i' < k', Pasy.Spolecny p e p' e' i i') ∨ Pricka p e k p' e' k' := by
  obtain ⟨i, hi, t, ht, rfl⟩ := hz
  obtain ⟨i', hi', t', ht', hz⟩ := hz'
  have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have konec' : ∀ j' ≤ k', osa p e i t = p' j' + (1 / 2 : ℝ) • e' → Pricka p e k p' e' k' := by
    intro j' hj' e1
    obtain ⟨_, j, hj, hh⟩ := B7a sep h hA hi ht h'.e1 (hA' j' hj').1 (hA' j' hj').2 half e1
    exact ⟨j, by omega, j', hj', hh⟩
  have konec : ∀ j ≤ k, osa p' e' i' t' = p j + (1 / 2 : ℝ) • e → Pricka p e k p' e' k' := by
    intro j hj e1
    obtain ⟨_, j', hj', hh⟩ := B7a sep h' hA' hi' ht' h.e1 (hA j hj).1 (hA j hj).2 half e1
    refine ⟨j, hj, j', by omega, hh.imp (fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩) fun ⟨a, b⟩ => ⟨?_, ?_⟩⟩
    · rw [a, neg_neg]
    · rw [b, a]; abel
  have osa0 : ∀ (p : ℕ → ℝ²) e i, osa p e i 0 = p i + (1 / 2 : ℝ) • e := fun p e i => by
    unfold osa; module
  have osa1 : ∀ (p : ℕ → ℝ²) e i, osa p e i 1 = p (i + 1) + (1 / 2 : ℝ) • e := fun p e i => by
    unfold osa; module
  rcases ht'.1.eq_or_lt with r | l0'
  · exact .inr (konec' i' hi'.le (by rw [hz, ← r, osa0]))
  rcases ht'.2.eq_or_lt with r | l1'
  · exact .inr (konec' (i' + 1) hi' (by rw [hz, r, osa1]))
  rcases ht.1.eq_or_lt with r | l0
  · exact .inr (konec i hi.le (by rw [← hz, ← r, osa0]))
  rcases ht.2.eq_or_lt with r | l1
  · exact .inr (konec (i + 1) hi (by rw [← hz, r, osa1]))
  obtain ⟨α, ha, β, hb, e0⟩ := zustane sep h hA h' hA' hi hi' ⟨l0, l1⟩ ⟨l0', l1'⟩ hz (.inl rfl)
  obtain ⟨α', ha', β', hb', e1⟩ := zustane sep h hA h' hA' hi hi' ⟨l0, l1⟩ ⟨l0', l1'⟩ hz (.inr rfl)
  rw [osa0] at e0
  rw [osa1] at e1
  have T0 := tyc_pas sep h hA hi h'.e1 (hA' i' hi'.le).1 (hA' i' hi'.le).2 ha hb half (.inr rfl) e0
  have T1 := tyc_pas sep h hA hi h'.e1 (hA' (i' + 1) hi').1 (hA' (i' + 1) hi').2 ha' hb' half
    (.inr rfl) e1
  have ps : p i + (p (i + 1) - p i) = p (i + 1) := by abel
  have ps' : p i + e + (p (i + 1) - p i) = p (i + 1) + e := by abel
  rw [Strana, ps, ps'] at T0 T1
  have hne : p' (i' + 1) ≠ p' i' := fun r => by
    have := h'.krok i' hi'
    rw [r, sub_self, norm_zero] at this; norm_num at this
  have ne0 : e' ≠ 0 := fun r => by have := h'.e1; rw [r, norm_zero] at this; norm_num at this
  rcases T0 with ⟨r, x0⟩ | ⟨r, x0⟩ | ⟨r, x0⟩ | ⟨r, x0⟩
  · rcases x0 with x0 | x0
    · exact .inr ⟨i, hi.le, i', hi'.le, .inl ⟨r, x0⟩⟩
    · exact .inr ⟨i + 1, hi, i', hi'.le, .inl ⟨r, x0⟩⟩
  · rcases x0 with x0 | x0
    · exact .inr ⟨i, hi.le, i', hi'.le, .inr ⟨r, x0⟩⟩
    · exact .inr ⟨i + 1, hi, i', hi'.le, .inr ⟨r, x0⟩⟩
  all_goals
    have hd := dt_ne h.e1 (h.krok i hi) (h.uhel i hi)
    have pr : p (i + 1) = p i + (p (i + 1) - p i) := ps.symm
  · refine .inl ⟨i, hi, i', hi', .inl r.symm, ?_, ?_⟩ <;>
    rcases T1 with ⟨r', x1⟩ | ⟨r', x1⟩ | ⟨r', x1⟩ | ⟨r', x1⟩
    all_goals first
      | (exfalso
         have := (nezavisle hd (α := 1) (β := -1) (by
           rw [← r, r']; module)).1
         norm_num at this)
      | (exfalso
         have := (nezavisle hd (α := 1) (β := 1) (by
           rw [← r, r']; module)).1
         norm_num at this)
      | (exfalso
         have := (nezavisle hd (α := 0) (β := 2) (by
           have := r.symm.trans r'
           linear_combination (norm := module) this)).2
         norm_num at this)
      | (rcases x0 with x0 | x0 <;> rcases x1 with x1 | x1 <;>
          first
          | exact (hne (x1.trans x0.symm)).elim
          | (left; rw [x0, x1]; abel1)
          | (right; rw [x0, x1]; abel1)
          | (rw [x0, x1, r]; abel; done))
  · refine .inl ⟨i, hi, i', hi', .inr (by rw [r, neg_neg]), ?_, ?_⟩ <;>
    rcases T1 with ⟨r', x1⟩ | ⟨r', x1⟩ | ⟨r', x1⟩ | ⟨r', x1⟩
    all_goals first
      | (exfalso
         have := (nezavisle hd (α := 1) (β := 1) (by
           have := r.symm.trans r'
           linear_combination (norm := module) -this)).1
         norm_num at this)
      | (exfalso
         have := (nezavisle hd (α := 1) (β := -1) (by
           have := r.symm.trans r'
           linear_combination (norm := module) this)).1
         norm_num at this)
      | (exfalso
         have := (nezavisle hd (α := 0) (β := 2) (by
           have := r.symm.trans r'
           linear_combination (norm := module) -this)).2
         norm_num at this)
      | (rcases x0 with x0 | x0 <;> rcases x1 with x1 | x1 <;>
          first
          | exact (hne (x1.trans x0.symm)).elim
          | (left; rw [x0, x1]; abel1)
          | (right; rw [x0, x1]; abel1)
          | (rw [x0, x1, r]; abel; done))
theorem znamenko {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {f : X → ℝ}
    (hf : ContinuousOn f S) (h0 : ∀ x ∈ S, f x ≠ 0) : (∀ x ∈ S, f x < 0) ∨ ∀ x ∈ S, 0 < f x := by
  by_contra! h
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := h
  obtain ⟨z, hz, e⟩ := hS.intermediate_value hy hx hf ⟨h2, h1⟩
  exact h0 z hz e
def Kuz (e n v : ℝ²) : Prop := √3 * |⟪v, e⟫_ℝ| ≤ ⟪v, n⟫_ℝ
theorem Kuz.add {v w : ℝ²} (h : Kuz e n v) (h' : Kuz e n w) : Kuz e n (v + w) := by
  unfold Kuz at *
  rw [inner_add_left, inner_add_left]
  nlinarith [abs_add_le ⟪v, e⟫_ℝ ⟪w, e⟫_ℝ, Real.sqrt_nonneg 3]
theorem Kuz.smul {v : ℝ²} (h : Kuz e n v) {t : ℝ} (ht : 0 ≤ t) : Kuz e n (t • v) := by
  unfold Kuz at *
  rw [real_inner_smul_left, real_inner_smul_left, abs_mul, abs_of_nonneg ht]
  nlinarith
theorem kuz_krok (h : Pasy.JePas p e n k) {i : ℕ} (hi : i < k) : Kuz e n (p (i + 1) - p i) := by
  have := mul_le_mul_of_nonneg_left (h.uhel i hi).le (Real.sqrt_nonneg 3)
  unfold Kuz; linarith [h.slozka hi]
theorem kuz_posun (h : Pasy.JePas p e n k) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) :
    Kuz e n (p j - p i) := by
  induction j, hij using Nat.le_induction with
  | base => simp [Kuz]
  | succ j hij ih =>
    rw [← sub_add_sub_cancel (p (j + 1)) (p j) (p i)]
    exact (kuz_krok h hj).add (ih (by omega))
theorem kuz_osa (h : Pasy.JePas p e n k) {i j : ℕ} (hj : j < k) {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (hij : i < j ∨ i = j ∧ t ≤ t') :
    Kuz e n (osa p e j t' - osa p e i t) := by
  rcases hij with hij | ⟨rfl, htt⟩
  · have := (((kuz_krok h (hij.trans hj)).smul (sub_nonneg.mpr ht.2)).add
      (kuz_posun h (Nat.succ_le_of_lt hij) hj.le)).add ((kuz_krok h hj).smul ht'.1)
    convert this using 1
    unfold osa; module
  · convert (kuz_krok h hj).smul (sub_nonneg.mpr htt) using 1
    unfold osa; module
end Osy
end
section
open EuclideanGeometry Set Osy
open scoped InnerProductSpace
namespace Polar
def J (v : ℝ²) : ℝ² := !₂[-v 1, v 0]
structure Rameno (g : ℝ → ℝ²) (n : ℝ²) (c a b : ℝ) : Prop where
  spoj : ContinuousOn g (Icc a b)
  norma : ∀ r ∈ Icc a b, ‖g r‖ = r
  kuzel : ∀ r ∈ Icc a b, c * r ≤ ⟪g r, n⟫_ℝ
variable {p : ℕ → ℝ²} {e n : ℝ²} {k : ℕ} {c : ℝ}
theorem G3 {g h : ℝ → ℝ²} {a b d : ℝ} (hg : Rameno g n c a b) (hh : Rameno h n c b d)
    (hab : a ≤ b) (hbd : b ≤ d) (e0 : g b = h b) :
    ∃ f, Rameno f n c a d ∧ EqOn f g (Icc a b) ∧ EqOn f h (Icc b d) := by
  classical
  let f : ℝ → ℝ² := fun r => if r ≤ b then g r else h r
  have f1 : EqOn f g (Icc a b) := fun r hr => if_pos hr.2
  have f2 : EqOn f h (Icc b d) := fun r hr => by
    rcases hr.1.eq_or_lt with rfl | l
    · exact (if_pos le_rfl).trans e0
    · exact if_neg (not_le.mpr l)
  have dva : ∀ r ∈ Icc a d, r ∈ Icc a b ∨ r ∈ Icc b d := fun r hr =>
    (le_total r b).imp (fun l => ⟨hr.1, l⟩) fun l => ⟨l, hr.2⟩
  refine ⟨f, ⟨?_, fun r hr => ?_, fun r hr => ?_⟩, f1, f2⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbd]
    exact (hg.spoj.congr f1).union_of_isClosed (hh.spoj.congr f2) isClosed_Icc isClosed_Icc
  · rcases dva r hr with l | l
    · rw [f1 l, hg.norma r l]
    · rw [f2 l, hh.norma r l]
  · rcases dva r hr with l | l
    · rw [f1 l]; exact hg.kuzel r l
    · rw [f2 l]; exact hh.kuzel r l
theorem G3_paprsek {a : ℝ²} (ha : a ≠ 0) (hc : c * ‖a‖ ≤ ⟪a, n⟫_ℝ) {u v : ℝ} (hu : 0 ≤ u) :
    Rameno (fun r => (r / ‖a‖) • a) n c u v := by
  have h0 := norm_pos_iff.mpr ha
  refine ⟨by fun_prop, fun r hr => ?_, fun r hr => ?_⟩
  · have := hu.trans hr.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; field_simp
  · have := hu.trans hr.1
    rw [real_inner_smul_left]
    calc c * r = r / ‖a‖ * (c * ‖a‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
theorem kuzel_mezi {x s : ℝ²} (hc : 0 ≤ c) (h0 : c * ‖x‖ ≤ ⟪x, n⟫_ℝ)
    (h1 : c * ‖x + s‖ ≤ ⟪x + s, n⟫_ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    c * ‖x + t • s‖ ≤ ⟪x + t • s, n⟫_ℝ := by
  have e1 : x + t • s = (1 - t) • x + t • (x + s) := by module
  have := norm_add_le ((1 - t) • x) (t • (x + s))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1,
    abs_of_nonneg (sub_nonneg.mpr ht.2)] at this
  rw [e1, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht.2), mul_le_mul_of_nonneg_left h1 ht.1,
    mul_le_mul_of_nonneg_left this hc]
theorem krok_ven (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫_ℝ = 0) (hc : 1 / 2 ≤ c) {x s : ℝ²}
    (hx : c * ‖x‖ ≤ ⟪x, n⟫_ℝ) (hs : √3 / 2 < ⟪s, n⟫_ℝ) (hs' : |⟪s, e⟫_ℝ| < 1 / 2) :
    0 ≤ ⟪x, s⟫_ℝ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have r := Pasy.rozklad he hn hen x x
  rw [real_inner_self_eq_norm_sq] at r
  have nx := norm_nonneg x
  have xn : ‖x‖ / 2 ≤ ⟪x, n⟫_ℝ := by nlinarith
  have xe : |⟪x, e⟫_ℝ| ≤ √3 * ⟪x, n⟫_ℝ := abs_le_of_sq_le_sq (by nlinarith) (by nlinarith)
  rw [Pasy.rozklad he hn hen]
  have a : |⟪x, e⟫_ℝ * ⟪s, e⟫_ℝ| ≤ √3 * ⟪x, n⟫_ℝ * (1 / 2) := by
    rw [abs_mul]; exact mul_le_mul xe hs'.le (abs_nonneg _) (by nlinarith)
  have b := mul_le_mul_of_nonneg_left hs.le (show 0 ≤ ⟪x, n⟫_ℝ by linarith)
  linarith [(abs_le.mp a).1]
theorem usek (hc : 0 ≤ c) {x s : ℝ²} (hs : ‖s‖ = 1) (hxs : 0 ≤ ⟪x, s⟫_ℝ)
    (h0 : c * ‖x‖ ≤ ⟪x, n⟫_ℝ) (h1 : c * ‖x + s‖ ≤ ⟪x + s, n⟫_ℝ) :
    ‖x‖ < ‖x + s‖ ∧ ∃ g, Rameno g n c ‖x‖ ‖x + s‖ ∧
      g '' Icc ‖x‖ ‖x + s‖ = {z | ∃ t ∈ Icc (0 : ℝ) 1, z = x + t • s} := by
  set b := ⟪x, s⟫_ℝ with hb
  have nt : ∀ t : ℝ, ‖x + t • s‖ ^ 2 = ‖x‖ ^ 2 + 2 * b * t + t ^ 2 := fun t => by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hs, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have n1 : ‖x + s‖ ^ 2 = ‖x‖ ^ 2 + 2 * b + 1 := by have := nt 1; rw [one_smul] at this; linarith
  have x0 := norm_nonneg x
  have lt : ‖x‖ < ‖x + s‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  let T : ℝ → ℝ := fun r => -b + √(b ^ 2 + r ^ 2 - ‖x‖ ^ 2)
  have T01 : ∀ r ∈ Icc ‖x‖ ‖x + s‖, T r ∈ Icc (0 : ℝ) 1 ∧ ‖x + T r • s‖ = r := by
    intro r hr
    have r0 := x0.trans hr.1
    have p1 := pow_le_pow_left₀ x0 hr.1 2
    have p2 := pow_le_pow_left₀ r0 hr.2 2
    have q1 : b ≤ √(b ^ 2 + r ^ 2 - ‖x‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have q2 : √(b ^ 2 + r ^ 2 - ‖x‖ ^ 2) ≤ 1 + b := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    refine ⟨⟨by simp only [T]; linarith, by simp only [T]; linarith⟩, ?_⟩
    refine (sq_eq_sq₀ (norm_nonneg _) r0).mp ?_
    have := Real.sq_sqrt (show 0 ≤ b ^ 2 + r ^ 2 - ‖x‖ ^ 2 by nlinarith)
    rw [nt]; simp only [T]; linear_combination this
  refine ⟨lt, fun r => x + T r • s, ⟨?_, fun r hr => (T01 r hr).2, fun r hr => ?_⟩, ?_⟩
  · simp only [T]; fun_prop
  · have := kuzel_mezi hc h0 h1 (T01 r hr).1
    rwa [(T01 r hr).2] at this
  · ext z; constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨_, (T01 r hr).1, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨‖x + t • s‖, ⟨?_, ?_⟩, ?_⟩
      · exact le_of_sq_le_sq (by rw [nt]; nlinarith [ht.1, mul_nonneg hxs ht.1]) (norm_nonneg _)
      · refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [nt, n1]; nlinarith [ht.1, ht.2, mul_le_mul_of_nonneg_left ht.2 hxs]
      · have : T ‖x + t • s‖ = t := by
          simp only [T]
          rw [nt, show b ^ 2 + (‖x‖ ^ 2 + 2 * b * t + t ^ 2) - ‖x‖ ^ 2 = (b + t) ^ 2 by ring,
            Real.sqrt_sq (by linarith [ht.1])]
          ring
        simp only [this]
noncomputable def stred (p : ℕ → ℝ²) (e : ℝ²) (i : ℕ) : ℝ² := p i + (1 / 2 : ℝ) • e
theorem G1 (h : Pasy.JePas p e n k) (hk : 0 < k) (hc : 1 / 2 ≤ c)
    (hK : ∀ i ≤ k, c * ‖stred p e i‖ ≤ ⟪stred p e i, n⟫_ℝ) :
    ‖stred p e 0‖ < ‖stred p e k‖ ∧
      ∃ g, Rameno g n c ‖stred p e 0‖ ‖stred p e k‖ ∧
        g '' Icc ‖stred p e 0‖ ‖stred p e k‖ = Osa p e k := by
  have posl : ∀ i, stred p e (i + 1) = stred p e i + (p (i + 1) - p i) := fun i => by
    unfold stred; abel
  have krok : ∀ i < k, ‖stred p e i‖ < ‖stred p e (i + 1)‖ ∧
      ∃ g, Rameno g n c ‖stred p e i‖ ‖stred p e (i + 1)‖ ∧
        g '' Icc ‖stred p e i‖ ‖stred p e (i + 1)‖ =
          {z | ∃ t ∈ Icc (0 : ℝ) 1, z = osa p e i t} := by
    intro i hi
    have h1 := hK (i + 1) hi
    rw [posl] at h1 ⊢
    exact usek (by linarith) (h.krok i hi)
      (krok_ven h.e1 h.n1 h.en hc (hK i hi.le) (h.slozka hi) (h.uhel i hi)) (hK i hi.le) h1
  suffices H : ∀ m, m < k → ‖stred p e 0‖ < ‖stred p e (m + 1)‖ ∧
      ∃ g, Rameno g n c ‖stred p e 0‖ ‖stred p e (m + 1)‖ ∧
        g '' Icc ‖stred p e 0‖ ‖stred p e (m + 1)‖ = Osa p e (m + 1) by
    have := H (k - 1) (by omega)
    rwa [Nat.sub_add_cancel hk] at this
  intro m hm
  induction m with
  | zero =>
    obtain ⟨a, g, hg, hi⟩ := krok 0 hm
    refine ⟨a, g, hg, hi.trans ?_⟩
    ext z; simp [Osa]
  | succ m ih =>
    obtain ⟨a, g, hg, hi⟩ := ih (by omega)
    obtain ⟨a', g', hg', hi'⟩ := krok (m + 1) hm
    have q : g ‖stred p e (m + 1)‖ = stred p e (m + 1) := by
      have : stred p e (m + 1) ∈ g '' Icc ‖stred p e 0‖ ‖stred p e (m + 1)‖ := by
        rw [hi]; exact ⟨m, by omega, 1, by simp, by unfold stred osa; module⟩
      obtain ⟨r, hr, e1⟩ := this
      have := hg.norma r hr
      rw [e1] at this; rw [this]; exact e1
    have q' : g' ‖stred p e (m + 1)‖ = stred p e (m + 1) := by
      have : stred p e (m + 1) ∈ g' '' Icc ‖stred p e (m + 1)‖ ‖stred p e (m + 1 + 1)‖ := by
        rw [hi']; exact ⟨0, by simp, by unfold stred osa; module⟩
      obtain ⟨r, hr, e1⟩ := this
      have := hg'.norma r hr
      rw [e1] at this; rw [this]; exact e1
    obtain ⟨f, hf, f1, f2⟩ := G3 hg hg' a.le a'.le (q.trans q'.symm)
    refine ⟨a.trans a', f, hf, ?_⟩
    rw [← Icc_union_Icc_eq_Icc a.le a'.le, image_union, f1.image_eq, f2.image_eq, hi, hi']
    ext z; constructor
    · rintro (⟨i, hi, hz⟩ | hz)
      · exact ⟨i, by omega, hz⟩
      · exact ⟨m + 1, by omega, hz⟩
    · rintro ⟨i, hi, hz⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
      · exact .inl ⟨i, l, hz⟩
      · exact .inr hz
theorem kladna {u v x : ℝ²} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : 1 / 2 ≤ ⟪u, v⟫_ℝ) (hx : x ≠ 0)
    (h : 9 / 10 * ‖x‖ ≤ ⟪x, u⟫_ℝ) : 0 < ⟪x, v⟫_ℝ := by
  have x0 := norm_pos_iff.mpr hx
  have n := nsq x
  rw [Pasy.nc] at hu hv
  have e1 : ⟪x, v⟫_ℝ = ⟪x, u⟫_ℝ * ⟪u, v⟫_ℝ + dt u x * dt u v := by
    simp only [Pasy.ic, dt]; linear_combination (-(x 0 * v 0 + x 1 * v 1)) * hu
  have e2 : dt u x ^ 2 = ‖x‖ ^ 2 - ⟪x, u⟫_ℝ ^ 2 := by
    rw [n]; simp only [Pasy.ic, dt]; linear_combination (x 0 ^ 2 + x 1 ^ 2) * hu
  have e3 : dt u v ^ 2 = 1 - ⟪u, v⟫_ℝ ^ 2 := by
    simp only [Pasy.ic, dt]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu + hv
  set X := ⟪x, u⟫_ℝ
  have X0 : 0 < X := by nlinarith
  have b2 : dt u x ^ 2 ≤ 1 / 4 * X ^ 2 := by rw [e2]; nlinarith
  have b3 : dt u v ^ 2 ≤ 3 / 4 := by rw [e3]; nlinarith
  have : (dt u x * dt u v) ^ 2 < (X / 2) ^ 2 := by
    rw [mul_pow]
    nlinarith [mul_le_mul b2 b3 (sq_nonneg _) (by positivity), mul_pos X0 X0]
  have := (abs_lt.mp (abs_lt_of_sq_lt_sq this (by positivity))).1
  rw [e1]; nlinarith
theorem G8 {u v x y : ℝ²} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : 1 / 2 ≤ ⟪u, v⟫_ℝ)
    (hd : 0 < dt u v) (hx : 9 / 10 * ‖x‖ ≤ ⟪x, u⟫_ℝ) (hy : 9 / 10 * ‖y‖ ≤ ⟪y, v⟫_ℝ)
    (hxu : ⟪y, u⟫_ℝ ≤ ⟪x, u⟫_ℝ) (hyv : ⟪x, v⟫_ℝ ≤ ⟪y, v⟫_ℝ) (hne : x ≠ y) : 0 < dt x y := by
  rcases eq_or_ne x 0 with rfl | x0
  · have := kladna hv hu (by rwa [real_inner_comm]) hne.symm hy
    rw [inner_zero_left] at hxu; linarith
  have a1 : 0 < ⟪x, u⟫_ℝ := by have := norm_pos_iff.mpr x0; nlinarith
  have a2 := kladna hu hv huv x0 hx
  have id1 : dt x y * dt u v = (⟪y, v⟫_ℝ - ⟪x, v⟫_ℝ) * ⟪x, u⟫_ℝ +
      (⟪x, u⟫_ℝ - ⟪y, u⟫_ℝ) * ⟪x, v⟫_ℝ := by simp only [Pasy.ic, dt]; ring
  refine pos_of_mul_pos_left (b := dt u v) ?_ hd.le
  rw [id1]
  have p1 := mul_nonneg (sub_nonneg.mpr hyv) a1.le
  have p2 := mul_nonneg (sub_nonneg.mpr hxu) a2.le
  refine lt_of_le_of_ne (add_nonneg p1 p2) fun h => hne ?_
  have z1 := (mul_eq_zero.mp (by linarith : (⟪y, v⟫_ℝ - ⟪x, v⟫_ℝ) * ⟪x, u⟫_ℝ = 0)).resolve_right a1.ne'
  have z2 := (mul_eq_zero.mp (by linarith : (⟪x, u⟫_ℝ - ⟪y, u⟫_ℝ) * ⟪x, v⟫_ℝ = 0)).resolve_right a2.ne'
  simp only [Pasy.ic] at z1 z2
  unfold dt at hd
  ext i
  refine mul_right_cancel₀ hd.ne' ?_
  fin_cases i
  · change x 0 * _ = y 0 * _; linear_combination v 1 * z2 + u 1 * z1
  · change x 1 * _ = y 1 * _; linear_combination (-v 0) * z2 - u 0 * z1
end Polar
end
section
open EuclideanGeometry
open scoped InnerProductSpace
structure IsStar {ι : Type*} [Fintype ι] (d : ι → ℝ²) : Prop where
  unit : ∀ i, ‖d i‖ = 1
  sum : ∑ i, d i = 0
  card : 5 ≤ Fintype.card ι
  gap : ∀ u : ℝ², ‖u‖ = 1 → ∃ i, 1 / 2 ≤ ⟪d i, u⟫_ℝ
end
section
open EuclideanGeometry
open scoped InnerProductSpace
namespace LemmaV
theorem tupy (x y X Y X' Y' : ℝ) (hp : x ^ 2 + y ^ 2 = 1) (hb : X ^ 2 + Y ^ 2 = 1)
    (he : X' ^ 2 + Y' ^ 2 = 1) (hX : 0 < X) (hX' : X' < 0) (hY : Y < 0) (hY' : Y' < 0)
    (h1 : 0 < x + X) (h2 : x + X' < 0) (h3 : 0 < y + Y) (h4 : 0 < y + Y') :
    (x + X) * (x + X') + (y + Y) * (y + Y') < 0 := by
  have id : -2 * ((x + X) * (x + X') + (y + Y) * (y + Y')) *
      ((x + X) * (y + Y') - (y + Y) * (x + X')) =
      ((x + X) ^ 2 + (y + Y) ^ 2) * ((x + X') ^ 2 + (y + Y') ^ 2) * (X' * Y - X * Y') := by
    linear_combination (-X'^3*Y + X'^2*Y'*X - 4*X'^2*X*Y - 2*X'^2*Y*x - X'*Y'^2*Y + 4*X'*Y'*X^2 + 2*X'*Y'*X*x - 2*X'*Y'*Y*y - 2*X'*Y' - X'*X^2*Y - 2*X'*X*Y*x - X'*Y^3 - 2*X'*Y^2*y - X'*Y*x^2 - X'*Y*y^2 + 3*X'*Y + 2*X'*y + Y'^3*X + 2*Y'^2*X*y + Y'*X^3 + 2*Y'*X^2*x + Y'*X*Y^2 + 2*Y'*X*Y*y + Y'*X*x^2 + Y'*X*y^2 - 3*Y'*X - 2*Y'*x + 2*X*Y - 2*X*y + 2*Y*x) * hp +
      (-X'^3*Y + X'^2*Y'*X + 2*X'^2*Y'*x - 2*X'^2*Y*x - X'*Y'^2*Y + 2*X'*Y'*X*x - 2*X'*Y'*Y*y - 4*X'*Y'*y^2 + 2*X'*Y' - X'*Y - 2*X'*y + Y'^3*X + 2*Y'^3*x + 2*Y'^2*X*y + 4*Y'^2*x*y + Y'*X - 2*x*y) * hb +
      (-2*(X'*X*Y*x + X'*Y^2*y + X'*Y - Y'*X*Y*y - Y'*X + Y'*Y^2*x - Y'*x - 2*X*Y*y^2 + X*Y - X*y + 2*Y^2*x*y + Y*x - x*y)) * he
  have hc : 0 < (x + X) * (y + Y') - (y + Y) * (x + X') := by nlinarith [mul_pos h1 h4]
  have hr : 0 < X' * Y - X * Y' := by nlinarith [mul_pos_of_neg_of_neg hX' hY]
  have : 0 < ((x + X) ^ 2 + (y + Y) ^ 2) * ((x + X') ^ 2 + (y + Y') ^ 2) * (X' * Y - X * Y') := by
    have := sq_pos_of_pos h1
    have := sq_pos_of_neg h2
    positivity
  rw [← id] at this
  by_contra h
  nlinarith [mul_nonneg (not_lt.mp h) hc.le]
theorem mezera (x y X Y x' y' X' Y' U V : ℝ) (hp : x ^ 2 + y ^ 2 = 1) (ha : X ^ 2 + Y ^ 2 = 1)
    (hp' : x' ^ 2 + y' ^ 2 = 1) (ha' : X' ^ 2 + Y' ^ 2 = 1) (h : x * X + y * Y < -1 / 2)
    (h1 : x' * X + y' * Y ≤ x * X + y * Y) (h2 : x * X' + y * Y' ≤ x * X + y * Y)
    (hs : 0 < x + X) (ht : 0 < y + Y) (hU : U < 0) (hV : V < 0)
    (gap : ∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → 1 / 2 ≤ x * w + y * z ∨ 1 / 2 ≤ x' * w + y' * z ∨
      1 / 2 ≤ X * w + Y * z ∨ 1 / 2 ≤ X' * w + Y' * z ∨ 1 / 2 ≤ U * w + V * z) : False := by
  obtain ⟨n, hn0, hn⟩ : ∃ n : ℝ, 0 < n ∧ n ^ 2 = (x + X) ^ 2 + (y + Y) ^ 2 :=
    ⟨√((x + X) ^ 2 + (y + Y) ^ 2), by positivity, Real.sq_sqrt (by positivity)⟩
  have hn2 : n ^ 2 = 2 + 2 * (x * X + y * Y) := by linarith
  have hn1 : n ^ 2 < n := by nlinarith
  have key : ∀ q r : ℝ, 1 / 2 ≤ q * ((x + X) / n) + r * ((y + Y) / n) →
      n / 2 ≤ q * (x + X) + r * (y + Y) := by
    intro q r hq
    have e : q * ((x + X) / n) + r * ((y + Y) / n) = (q * (x + X) + r * (y + Y)) / n := by ring
    rw [e, le_div_iff₀ hn0] at hq
    linarith
  rcases gap ((x + X) / n) ((y + Y) / n) (by field_simp; linarith) with g | g | g | g | g <;>
    have g := key _ _ g
  · nlinarith
  · nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y')]
  · nlinarith
  · nlinarith [sq_nonneg (X - X'), sq_nonneg (Y - Y')]
  · nlinarith [mul_neg_of_neg_of_pos hU hs, mul_neg_of_neg_of_pos hV ht]
theorem dal {c q r Q R : ℝ} (h1 : q ^ 2 + r ^ 2 = 1) (h2 : Q ^ 2 + R ^ 2 = 1) (h3 : c ≤ r)
    (h4 : R < 0) (h5 : -c < R) : |q| < |Q| :=
  sq_lt_sq.mp (by nlinarith)
theorem dalP {c q r Q R : ℝ} (h1 : q ^ 2 + r ^ 2 = 1) (h2 : Q ^ 2 + R ^ 2 = 1) (h3 : c ≤ r)
    (h4 : R < 0) (h5 : -c < R) (h6 : 0 < Q) : 0 < q + Q := by
  have := dal h1 h2 h3 h4 h5
  rw [abs_of_pos h6] at this
  linarith [neg_abs_le q]
theorem dalN {c q r Q R : ℝ} (h1 : q ^ 2 + r ^ 2 = 1) (h2 : Q ^ 2 + R ^ 2 = 1) (h3 : c ≤ r)
    (h4 : R < 0) (h5 : -c < R) (h6 : Q < 0) : q + Q < 0 := by
  have := dal h1 h2 h3 h4 h5
  rw [abs_of_neg h6] at this
  linarith [le_abs_self q]
theorem dvoj {q r Q R q1 r1 Q1 R1 U V : ℝ} (h1 : q ^ 2 + r ^ 2 = 1) (h2 : Q ^ 2 + R ^ 2 = 1)
    (h3 : q1 ^ 2 + r1 ^ 2 = 1) (h4 : Q1 ^ 2 + R1 ^ 2 = 1) (he : U ^ 2 + V ^ 2 = 1)
    (h5 : q + Q + q1 + Q1 + U = 0) (h6 : r + R + r1 + R1 + V = 0)
    (h7 : (q1 + Q1) * (q1 + U) + (r1 + R1) * (r1 + V) < 0) : q * Q + r * R < -1 / 2 := by
  have e1 : (q + Q) ^ 2 = (q1 + Q1 + U) ^ 2 := by rw [show q + Q = -(q1 + Q1 + U) by linarith]; ring
  have e2 : (r + R) ^ 2 = (r1 + R1 + V) ^ 2 := by rw [show r + R = -(r1 + R1 + V) by linarith]; ring
  linarith
theorem jadro (c x y x' y' X Y X' Y' U V : ℝ)
    (hp : x ^ 2 + y ^ 2 = 1) (hp' : x' ^ 2 + y' ^ 2 = 1) (ha : X ^ 2 + Y ^ 2 = 1)
    (hb : X' ^ 2 + Y' ^ 2 = 1) (he : U ^ 2 + V ^ 2 = 1)
    (sx : x + x' + X + X' + U = 0) (sy : y + y' + Y + Y' + V = 0)
    (cy : c ≤ y) (cy' : c ≤ y') (hY : Y < 0) (hY' : Y' < 0) (hV : V < 0)
    (cY : -c < Y) (cY' : -c < Y') (cV : -c < V) (hX : 0 < X) (hX' : 0 < X') (hU : U < 0)
    (gap : ∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → 1 / 2 ≤ x * w + y * z ∨ 1 / 2 ≤ x' * w + y' * z ∨
      1 / 2 ≤ X * w + Y * z ∨ 1 / 2 ≤ X' * w + Y' * z ∨ 1 / 2 ≤ U * w + V * z) : False := by
  have t1 := tupy x y X' Y' U V hp hb he hX' hU hY' hV (dalP hp hb cy hY' cY' hX')
    (dalN hp he cy hV cV hU) (by linarith) (by linarith)
  have t2 := tupy x y X Y U V hp ha he hX hU hY hV (dalP hp ha cy hY cY hX)
    (dalN hp he cy hV cV hU) (by linarith) (by linarith)
  have t3 := tupy x' y' X' Y' U V hp' hb he hX' hU hY' hV (dalP hp' hb cy' hY' cY' hX')
    (dalN hp' he cy' hV cV hU) (by linarith) (by linarith)
  have t4 := tupy x' y' X Y U V hp' ha he hX hU hY hV (dalP hp' ha cy' hY cY hX)
    (dalN hp' he cy' hV cV hU) (by linarith) (by linarith)
  have d1 := dvoj hp' ha hp hb he (by linarith) (by linarith) t1
  have d2 := dvoj hp' hb hp ha he (by linarith) (by linarith) t2
  have d3 := dvoj hp ha hp' hb he (by linarith) (by linarith) t3
  have d4 := dvoj hp hb hp' ha he (by linarith) (by linarith) t4
  have g1 : ∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → 1 / 2 ≤ x * w + y * z ∨ 1 / 2 ≤ x' * w + y' * z ∨
      1 / 2 ≤ X' * w + Y' * z ∨ 1 / 2 ≤ X * w + Y * z ∨ 1 / 2 ≤ U * w + V * z :=
    fun w z h => (gap w z h).imp_right (Or.imp_right or_left_comm.mp)
  have m1 : ∀ {q r Q R q' r' Q' R' : ℝ}, q ^ 2 + r ^ 2 = 1 → Q ^ 2 + R ^ 2 = 1 →
      q' ^ 2 + r' ^ 2 = 1 → Q' ^ 2 + R' ^ 2 = 1 → c ≤ r → R < 0 → -c < R → 0 < Q →
      q * Q + r * R < -1 / 2 → (∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → 1 / 2 ≤ q * w + r * z ∨
        1 / 2 ≤ q' * w + r' * z ∨ 1 / 2 ≤ Q * w + R * z ∨ 1 / 2 ≤ Q' * w + R' * z ∨
        1 / 2 ≤ U * w + V * z) →
      ¬(q' * Q + r' * R ≤ q * Q + r * R ∧ q * Q' + r * R' ≤ q * Q + r * R) :=
    fun a1 a2 a3 a4 a5 a6 a7 a8 a9 g m => mezera _ _ _ _ _ _ _ _ U V a1 a2 a3 a4 a9 m.1 m.2
      (dalP a1 a2 a5 a6 a7 a8) (by linarith) hU hV g
  have e1 := m1 hp ha hp' hb cy hY cY hX d3 gap
  have e2 := m1 hp hb hp' ha cy hY' cY' hX' d4 g1
  have e3 := m1 hp' ha hp hb cy' hY cY hX d1 fun w z h => or_left_comm.mp (gap w z h)
  have e4 := m1 hp' hb hp ha cy' hY' cY' hX' d2 fun w z h => or_left_comm.mp (g1 w z h)
  generalize x * X + y * Y = s1 at e1 e2 e3 e4
  generalize x * X' + y * Y' = s2 at e1 e2 e3 e4
  generalize x' * X + y' * Y = s3 at e1 e2 e3 e4
  generalize x' * X' + y' * Y' = s4 at e1 e2 e3 e4
  grind
theorem dva_tri (c x y x' y' X Y X' Y' U V : ℝ)
    (hp : x ^ 2 + y ^ 2 = 1) (hp' : x' ^ 2 + y' ^ 2 = 1) (ha : X ^ 2 + Y ^ 2 = 1)
    (hb : X' ^ 2 + Y' ^ 2 = 1) (he : U ^ 2 + V ^ 2 = 1)
    (sx : x + x' + X + X' + U = 0) (sy : y + y' + Y + Y' + V = 0)
    (cy : c ≤ y) (cy' : c ≤ y') (cY : -c < Y) (cY' : -c < Y') (cV : -c < V)
    (gap : ∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → 1 / 2 ≤ x * w + y * z ∨ 1 / 2 ≤ x' * w + y' * z ∨
      1 / 2 ≤ X * w + Y * z ∨ 1 / 2 ≤ X' * w + Y' * z ∨ 1 / 2 ≤ U * w + V * z) : False := by
  have hY : Y < 0 := by linarith
  have hY' : Y' < 0 := by linarith
  have hV : V < 0 := by linarith
  have gap' : ∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → 1 / 2 ≤ -x * w + y * z ∨ 1 / 2 ≤ -x' * w + y' * z ∨
      1 / 2 ≤ -X * w + Y * z ∨ 1 / 2 ≤ -X' * w + Y' * z ∨ 1 / 2 ≤ -U * w + V * z := by
    intro w z h
    simpa using gap (-w) z (by linarith [neg_sq w])
  have a1 := dal hp ha cy hY cY
  have a2 := dal hp' hb cy' hY' cY'
  have b1 := neg_abs_le x
  have b2 := neg_abs_le x'
  have b3 := le_abs_self x
  have b4 := le_abs_self x'
  have n0 : ∀ {Q R : ℝ}, Q ^ 2 + R ^ 2 = 1 → R < 0 → -c < R → 0 < |Q| := fun h1 h2 h3 =>
    (abs_nonneg x).trans_lt (dal hp h1 cy h2 h3)
  have hp_ : (-x) ^ 2 + y ^ 2 = 1 := by rw [neg_sq]; exact hp
  have hp'_ : (-x') ^ 2 + y' ^ 2 = 1 := by rw [neg_sq]; exact hp'
  have ha_ : (-X) ^ 2 + Y ^ 2 = 1 := by rw [neg_sq]; exact ha
  have hb_ : (-X') ^ 2 + Y' ^ 2 = 1 := by rw [neg_sq]; exact hb
  have he_ : (-U) ^ 2 + V ^ 2 = 1 := by rw [neg_sq]; exact he
  rcases lt_or_gt_of_ne (abs_pos.mp (n0 ha hY cY)) with sX | sX <;>
  rcases lt_or_gt_of_ne (abs_pos.mp (n0 hb hY' cY')) with sX' | sX' <;>
  rcases lt_or_gt_of_ne (abs_pos.mp (n0 he hV cV)) with sU | sU
  · rw [abs_of_neg sX] at a1; rw [abs_of_neg sX'] at a2; linarith
  · exact jadro c (-x) y (-x') y' (-X) Y (-X') Y' (-U) V hp_ hp'_ ha_ hb_ he_ (by linarith) sy
      cy cy' hY hY' hV cY cY' cV (by linarith) (by linarith) (by linarith) gap'
  · exact jadro c (-x) y (-x') y' (-X) Y (-U) V (-X') Y' hp_ hp'_ ha_ he_ hb_ (by linarith)
      (by linarith) cy cy' hY hV hY' cY cV cY' (by linarith) (by linarith) (by linarith)
      fun w z h => by have := gap' w z h; tauto
  · exact jadro c x y x' y' X' Y' U V X Y hp hp' hb he ha (by linarith) (by linarith)
      cy cy' hY' hV hY cY' cV cY sX' sU sX fun w z h => by have := gap w z h; tauto
  · exact jadro c (-x) y (-x') y' (-X') Y' (-U) V (-X) Y hp_ hp'_ hb_ he_ ha_ (by linarith)
      (by linarith) cy cy' hY' hV hY cY' cV cY (by linarith) (by linarith) (by linarith)
      fun w z h => by have := gap' w z h; tauto
  · exact jadro c x y x' y' X Y U V X' Y' hp hp' ha he hb (by linarith) (by linarith)
      cy cy' hY hV hY' cY cV cY' sX sU sX' fun w z h => by have := gap w z h; tauto
  · exact jadro c x y x' y' X Y X' Y' U V hp hp' ha hb he sx sy
      cy cy' hY hY' hV cY cY' cV sX sX' sU gap
  · rw [abs_of_pos sX] at a1; rw [abs_of_pos sX'] at a2; linarith
theorem lemmaV {ι : Type*} [Fintype ι] {d : ι → ℝ²} (h : IsStar d) (u : ℝ²) (hu : ‖u‖ = 1)
    (c : ℝ) (hc : 1 / 2 ≤ c) :
    ((Finset.univ.filter fun i => c ≤ ⟪d i, u⟫_ℝ).card : ℤ) ≤
      (Finset.univ.filter fun i => ⟪d i, u⟫_ℝ ≤ -c).card + Fintype.card ι - 4 := by
  classical
  have ic : ∀ v w : ℝ², ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
    intro v w; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  have nc : ∀ v : ℝ², ‖v‖ = 1 ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := by
    intro v
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]; simp
  have hu2 := (nc u).mp hu
  let y : ι → ℝ := fun i => ⟪d i, u⟫_ℝ
  let x : ι → ℝ := fun i => d i 1 * u 0 - d i 0 * u 1
  have hxy : ∀ i, x i ^ 2 + y i ^ 2 = 1 := by
    intro i
    simp only [x, y, ic]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) * (nc _).mp (h.unit i) + hu2
  have s0 : ∀ k : Fin 2, ∑ i, d i k = 0 := by
    intro k
    have := congrArg (fun v : ℝ² => v k) h.sum
    simpa using this
  have sx : ∑ i, x i = 0 := by
    simp only [x, Finset.sum_sub_distrib, ← Finset.sum_mul, s0]; ring
  have sy : ∑ i, y i = 0 := by
    simp only [y, ic, Finset.sum_add_distrib, ← Finset.sum_mul, s0]; ring
  have gap : ∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → ∃ i, 1 / 2 ≤ x i * w + y i * z := by
    intro w z hwz
    obtain ⟨i, hi⟩ := h.gap !₂[z * u 0 - w * u 1, z * u 1 + w * u 0]
      ((nc _).mpr (by simp; linear_combination (w ^ 2 + z ^ 2) * hu2 + hwz))
    refine ⟨i, hi.trans_eq ?_⟩
    simp only [x, y, ic]; simp; ring
  have y1 : ∀ i, -1 ≤ y i := fun i => by nlinarith [hxy i, sq_nonneg (x i)]
  let K := Finset.univ.filter fun i => c ≤ y i
  let R := Finset.univ.filter fun i => ¬ c ≤ y i
  let J := R.filter fun i => y i ≤ -c
  let O := R.filter fun i => ¬ y i ≤ -c
  have hJ : (Finset.univ.filter fun i => ⟪d i, u⟫_ℝ ≤ -c) = J := by
    ext i
    simp only [J, R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi => ⟨by change ¬ c ≤ ⟪d i, u⟫_ℝ; linarith, hi⟩, fun hi => hi.2⟩
  rw [hJ]
  change (K.card : ℤ) ≤ _
  have cKR : K.card + R.card = Fintype.card ι := Finset.card_filter_add_card_filter_not _
  have cJO : J.card + O.card = R.card := Finset.card_filter_add_card_filter_not _
  have sKR : ∑ i ∈ K, y i + (∑ i ∈ J, y i + ∑ i ∈ O, y i) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not, sy]
  have sxKR : ∑ i ∈ K, x i + (∑ i ∈ J, x i + ∑ i ∈ O, x i) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not, sx]
  have hK : ∀ i ∈ K, c ≤ y i := fun i hi => (Finset.mem_filter.mp hi).2
  have hO : ∀ i ∈ O, -c < y i := fun i hi => not_le.mp (Finset.mem_filter.mp hi).2
  have bK : K.card * c ≤ ∑ i ∈ K, y i := by
    simpa using Finset.card_nsmul_le_sum K y c hK
  have bJ : -(J.card : ℝ) ≤ ∑ i ∈ J, y i := by
    simpa using Finset.card_nsmul_le_sum J y (-1) fun i _ => y1 i
  have bO : -(O.card * c) ≤ ∑ i ∈ O, y i := by
    simpa using Finset.card_nsmul_le_sum O y (-c) fun i hi => (hO i hi).le
  have bO' : 0 < O.card → -(O.card * c) < ∑ i ∈ O, y i := by
    intro h0
    simpa using Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp h0) (f := fun _ => -c) hO
  have h5 := h.card
  by_contra hno
  have hviol : 2 * J.card + O.card ≤ 3 := by omega
  have h203 : K.card = 2 ∧ J.card = 0 ∧ O.card = 3 := by
    by_contra hne
    rcases Nat.eq_zero_or_pos J.card with j0 | j0
    · have hk : (O.card : ℝ) + 1 ≤ K.card ∨ 0 < O.card ∧ (O.card : ℝ) ≤ K.card := by
        have : O.card + 1 ≤ K.card ∨ 0 < O.card ∧ O.card ≤ K.card := by omega
        exact_mod_cast this
      rw [j0] at bJ
      rcases hk with hk | ⟨h0, hk⟩
      · norm_num at bJ; nlinarith
      · have := bO' h0; norm_num at bJ; nlinarith
    · have hj : J.card = 1 := by omega
      rw [hj] at bJ
      rcases Nat.eq_zero_or_pos O.card with o0 | o0
      · have hk : (4 : ℝ) ≤ K.card := by exact_mod_cast (by omega : 4 ≤ K.card)
        rw [o0] at bO; norm_num at bJ bO; nlinarith
      · have ho : O.card = 1 := by omega
        have hk : (3 : ℝ) ≤ K.card := by exact_mod_cast (by omega : 3 ≤ K.card)
        have := bO' o0
        rw [ho] at this; norm_num at bJ this; nlinarith
  obtain ⟨k2, j0, o3⟩ := h203
  obtain ⟨p, q, hpq, eK⟩ := Finset.card_eq_two.mp k2
  obtain ⟨a, b, e, hab, hae, hbe, eO⟩ := Finset.card_eq_three.mp o3
  have eJ := Finset.card_eq_zero.mp j0
  rw [eK, eJ, eO, Finset.sum_pair hpq, Finset.sum_empty,
    Finset.sum_insert (by simp [hab, hae]), Finset.sum_pair hbe] at sKR sxKR
  refine dva_tri c (x p) (y p) (x q) (y q) (x a) (y a) (x b) (y b) (x e) (y e)
    (hxy _) (hxy _) (hxy _) (hxy _) (hxy _) (by linarith) (by linarith)
    (hK p (by simp [eK])) (hK q (by simp [eK])) (hO a (by simp [eO])) (hO b (by simp [eO]))
    (hO e (by simp [eO])) fun w z hwz => ?_
  obtain ⟨i, hi⟩ := gap w z hwz
  have hi' : i ∈ K ∨ i ∈ J ∨ i ∈ O := by
    simp only [K, J, O, R, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [eK, eJ, eO] at hi'
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, false_or] at hi'
  rcases hi' with (rfl | rfl) | rfl | rfl | rfl <;> tauto
end LemmaV
end
section
open EuclideanGeometry Set Osy
open scoped InnerProductSpace
namespace Mezera
theorem dtc (u v : ℝ²) : dt u v = u 0 * v 1 - u 1 * v 0 := rfl
theorem dt_self (u : ℝ²) : dt u u = 0 := by unfold dt; ring
theorem dt_zam (u v : ℝ²) : dt v u = -dt u v := by unfold dt; ring
theorem dt_smul (a b : ℝ) (u v : ℝ²) : dt (a • u) (b • v) = a * b * dt u v := by
  simp only [dt, PiLp.smul_apply, smul_eq_mul]; ring
theorem dt_spoj {X : Type*} [TopologicalSpace X] {S : Set X} {f g : X → ℝ²} (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) : ContinuousOn (fun x => dt (f x) (g x)) S := by
  have c : ∀ i : Fin 2, Continuous fun v : ℝ² => v i := fun i => by fun_prop
  exact (((c 0).comp_continuousOn hf).mul ((c 1).comp_continuousOn hg)).sub
    (((c 1).comp_continuousOn hf).mul ((c 0).comp_continuousOn hg))
theorem lagrange (u v : ℝ²) : ⟪u, v⟫_ℝ ^ 2 + dt u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [nsq, nsq, Pasy.ic, dtc]; ring
theorem jedn {u v : ℝ²} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫_ℝ ^ 2 + dt u v ^ 2 = 1 := by
  rw [lagrange, hu, hv]; norm_num
theorem rovnob {u v : ℝ²} (h : dt u v = 0) (hn : ‖u‖ = ‖v‖) (h0 : 0 ≤ ⟪u, v⟫_ℝ) : u = v := by
  have l := lagrange u v
  rw [h, hn] at l
  have : ⟪u, v⟫_ℝ = ‖v‖ ^ 2 := by
    refine (sq_eq_sq₀ h0 (by positivity)).mp ?_; linarith
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, this, hn]; ring
theorem opacne {u v : ℝ²} (h : dt u v = 0) (hn : ‖u‖ = ‖v‖) (h0 : ⟪u, v⟫_ℝ ≤ 0) : u = -v := by
  refine rovnob ?_ (by rwa [norm_neg]) (by rw [inner_neg_right]; linarith)
  have : dt u (-v) = -dt u v := by simp only [dt, PiLp.neg_apply]; ring
  rw [this, h, neg_zero]
theorem mezi {u w v : ℝ²} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (h : 0 ≤ ⟪u, v⟫_ℝ)
    (huv : 0 < dt u v) (h1 : 0 < dt u w) (h2 : 0 < dt w v) : ⟪u, v⟫_ℝ < ⟪u, w⟫_ℝ := by
  have a := jedn hu hv
  have b := jedn hu hw
  have e : dt w v = ⟪u, w⟫_ℝ * dt u v - dt u w * ⟪u, v⟫_ℝ := by
    rw [Pasy.nc] at hu
    simp only [Pasy.ic, dt]; linear_combination (-(w 0 * v 1 - w 1 * v 0)) * hu
  by_contra! hh
  have : dt u v ≤ dt u w := by
    by_contra! g
    rcases le_or_gt 0 ⟪u, w⟫_ℝ with p | p
    · nlinarith
    · nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hh huv.le, mul_le_mul_of_nonneg_right this h]
theorem mezi' {u w v : ℝ²} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (h : 0 ≤ ⟪u, v⟫_ℝ)
    (huv : 0 < dt u v) (h1 : 0 < dt u w) (h2 : 0 < dt w v) : ⟪u, v⟫_ℝ < ⟪w, v⟫_ℝ := by
  let z : ℝ² → ℝ² := fun x => !₂[x 0, -x 1]
  have n : ∀ x, ‖x‖ = 1 → ‖z x‖ = 1 := fun x hx => by
    rw [Pasy.nc] at hx ⊢; simpa [z] using hx
  have i : ∀ x y, ⟪z x, z y⟫_ℝ = ⟪y, x⟫_ℝ := fun x y => by simp [z, Pasy.ic]; ring
  have d : ∀ x y, dt (z x) (z y) = dt y x := fun x y => by simp [z, dt]; ring
  have := mezi (n v hv) (n w hw) (n u hu) (by rwa [i]) (by rwa [d]) (by rwa [d]) (by rwa [d])
  rwa [i, i] at this
theorem kuzel_n {a x na nx : ℝ²} (h1 : 0 < dt a x) (hp : 0 < ⟪x, na⟫_ℝ) (hx : 0 < ⟪x, nx⟫_ℝ)
    (s1 : ⟪x, na⟫_ℝ ≤ ⟪a, na⟫_ℝ) (s2 : ⟪a, nx⟫_ℝ ≤ ⟪x, nx⟫_ℝ) : 0 ≤ dt na nx := by
  have e : dt a x * dt na nx = ⟪x, na⟫_ℝ * (⟪x, nx⟫_ℝ - ⟪a, nx⟫_ℝ) +
      ⟪x, nx⟫_ℝ * (⟪a, na⟫_ℝ - ⟪x, na⟫_ℝ) := by simp only [Pasy.ic, dt]; ring
  refine nonneg_of_mul_nonneg_right (a := dt a x) ?_ h1
  rw [e]
  exact add_nonneg (mul_nonneg hp.le (by linarith)) (mul_nonneg hx.le (by linarith))
theorem kuzel_n' {b x nb nx : ℝ²} (h1 : 0 < dt x b) (hp : 0 < ⟪x, nb⟫_ℝ) (hx : 0 < ⟪x, nx⟫_ℝ)
    (s1 : ⟪x, nb⟫_ℝ ≤ ⟪b, nb⟫_ℝ) (s2 : ⟪b, nx⟫_ℝ ≤ ⟪x, nx⟫_ℝ) : 0 ≤ dt nx nb := by
  have e : dt x b * dt nx nb = ⟪x, nb⟫_ℝ * (⟪x, nx⟫_ℝ - ⟪b, nx⟫_ℝ) +
      ⟪x, nx⟫_ℝ * (⟪b, nb⟫_ℝ - ⟪x, nb⟫_ℝ) := by simp only [Pasy.ic, dt]; ring
  refine nonneg_of_mul_nonneg_right (a := dt x b) ?_ h1
  rw [e]
  exact add_nonneg (mul_nonneg hp.le (by linarith)) (mul_nonneg hx.le (by linarith))
theorem nasobek {u v : ℝ²} (h : dt u v = 0) (h0 : 0 < ⟪u, v⟫_ℝ) : ∃ t : ℝ, 0 < t ∧ u = t • v := by
  have u0 : 0 < ‖u‖ := norm_pos_iff.mpr fun e => by rw [e, inner_zero_left] at h0; exact lt_irrefl _ h0
  have v0 : 0 < ‖v‖ := norm_pos_iff.mpr fun e => by rw [e, inner_zero_right] at h0; exact lt_irrefl _ h0
  have := rovnob (u := ‖v‖ • u) (v := ‖u‖ • v) (by rw [dt_smul, h, mul_zero])
    (by rw [norm_smul, norm_smul, norm_norm, norm_norm, mul_comm])
    (by rw [real_inner_smul_left, real_inner_smul_right]; positivity)
  refine ⟨‖u‖ / ‖v‖, by positivity, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ v0.ne', one_smul]
theorem v_kuzelu {a b x n : ℝ²} (hab : 0 < dt a b) (h1 : 0 < dt a x) (h2 : 0 < dt x b)
    (ha : 0 < ⟪a, n⟫_ℝ) (hb : 0 < ⟪b, n⟫_ℝ) : 0 < ⟪x, n⟫_ℝ := by
  have e : dt a b * ⟪x, n⟫_ℝ = dt x b * ⟪a, n⟫_ℝ + dt a x * ⟪b, n⟫_ℝ := by
    simp only [Pasy.ic, dt]; ring
  refine pos_of_mul_pos_right (a := dt a b) ?_ hab.le
  rw [e]; positivity
theorem okno {v n : ℝ²} (hv : ‖v‖ = 1) (hn : ‖n‖ = 1) {q : ℝ} (hq : q = 1 ∨ q = -1)
    (h : √3 / 2 < ⟪n, (√3 / 2) • v + (q / 2) • Polar.J v⟫_ℝ) : 1 / 2 < ⟪v, n⟫_ℝ ∧ 0 < q * dt v n := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have j := jedn hv hn
  have e : ⟪n, (√3 / 2) • v + (q / 2) • Polar.J v⟫_ℝ = √3 / 2 * ⟪v, n⟫_ℝ + q / 2 * dt v n := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp [Pasy.ic, dt, Polar.J]; ring
  rw [e] at h
  set X := ⟪v, n⟫_ℝ
  set Y := q * dt v n with hY
  have j' : X ^ 2 + Y ^ 2 = 1 := by
    rw [hY, mul_pow]; rcases hq with rfl | rfl <;> linarith
  have h' : √3 * (1 - X) < Y := by rw [hY]; linarith
  have X1 : X ≤ 1 := by nlinarith [sq_nonneg Y]
  have Y0 : 0 < Y := lt_of_le_of_lt (mul_nonneg h30.le (by linarith)) h'
  refine ⟨?_, Y0⟩
  have := pow_lt_pow_left₀ h' (mul_nonneg h30.le (by linarith)) two_ne_zero
  rw [mul_pow, h3] at this
  by_contra! c
  nlinarith
theorem okno_n {v : ℝ²} (hv : ‖v‖ = 1) {q : ℝ} (hq : q = 1 ∨ q = -1) :
    ‖(√3 / 2) • v + (q / 2) • Polar.J v‖ = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Pasy.nc] at hv ⊢
  have q2 : q ^ 2 = 1 := by rcases hq with rfl | rfl <;> norm_num
  simp [Polar.J]
  linear_combination (3 / 4 + 1 / 4 * q ^ 2) * hv + 1 / 4 * (v 0 ^ 2 + v 1 ^ 2) * h3 + 1 / 4 * q2
theorem blizke {n m y : ℝ²} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hy : y ≠ 0)
    (h1 : 49 / 50 * ‖y‖ ≤ ⟪y, n⟫_ℝ) (h2 : 49 / 50 * ‖y‖ ≤ ⟪y, m⟫_ℝ) : 1 / 2 < ⟪n, m⟫_ℝ := by
  have y0 := norm_pos_iff.mpr hy
  have a := lagrange y n
  have b := lagrange y m
  rw [hn] at a
  rw [hm] at b
  have e : ‖y‖ ^ 2 * ⟪n, m⟫_ℝ = ⟪y, n⟫_ℝ * ⟪y, m⟫_ℝ + dt y n * dt y m := by
    rw [nsq]; simp only [Pasy.ic, dt]; ring
  have p := mul_le_mul h1 h2 (by positivity) (by nlinarith)
  have a2 := pow_le_pow_left₀ (by positivity) h1 2
  have b2 := pow_le_pow_left₀ (by positivity) h2 2
  have s : -(1 / 10 * ‖y‖ ^ 2) ≤ dt y n * dt y m := by
    nlinarith [sq_nonneg (dt y n + dt y m)]
  by_contra! c
  nlinarith [mul_le_mul_of_nonneg_left c (sq_nonneg ‖y‖), mul_pos y0 y0]
theorem ostry {n m x y : ℝ²} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (h1 : 49 / 50 * ‖x‖ ≤ ⟪x, n⟫_ℝ) (h2 : 49 / 50 * ‖y‖ ≤ ⟪y, m⟫_ℝ) (h : 1 / 2 ≤ ⟪n, m⟫_ℝ) :
    0 < ⟪x, y⟫_ℝ := by
  have x0 := norm_pos_iff.mpr hx
  have y0 := norm_pos_iff.mpr hy
  have blok : ∀ {z u : ℝ²}, ‖u‖ = 1 → 49 / 50 * ‖z‖ ≤ ⟪z, u⟫_ℝ → ‖z - ‖z‖ • u‖ ≤ 1 / 5 * ‖z‖ := by
    intro z u hu hz
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hu, norm_norm]
    nlinarith [norm_nonneg z, mul_le_mul_of_nonneg_left hz (norm_nonneg z)]
  have a := blok hn h1
  have b := blok hm h2
  have e : ⟪x, y⟫_ℝ = ⟪x - ‖x‖ • n, y⟫_ℝ + ‖x‖ * ⟪n, y - ‖y‖ • m⟫_ℝ + ‖x‖ * ‖y‖ * ⟪n, m⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]; ring
  have c1 := (abs_le.mp (abs_real_inner_le_norm (x - ‖x‖ • n) y)).1
  have c2 := (abs_le.mp (abs_real_inner_le_norm n (y - ‖y‖ • m))).1
  rw [hn, one_mul] at c2
  rw [e]
  have k1 := mul_le_mul_of_nonneg_right a y0.le
  have k2 := mul_le_mul_of_nonneg_left (c2.trans' (neg_le_neg b)) x0.le
  have k3 := mul_le_mul_of_nonneg_left h (mul_pos x0 y0).le
  nlinarith [mul_pos x0 y0]
def Obl (g h : ℝ → ℝ²) : Set ℝ² := {y | 0 < dt (g ‖y‖) y ∧ 0 < dt y (h ‖y‖)}
structure Zed (g : ℝ → ℝ²) (n : ℝ²) : Prop where
  spoj : ContinuousOn g (Ici 0)
  norma : ∀ r, 0 ≤ r → ‖g r‖ = r
  kuzel : ∀ r, 0 ≤ r → 49 / 50 * r ≤ ⟪g r, n⟫_ℝ
variable {g h k : ℝ → ℝ²} {n m : ℝ²}
theorem Zed.ne (hg : Zed g n) {r : ℝ} (hr : 0 < r) : g r ≠ 0 := by
  rw [← norm_pos_iff, hg.norma r hr.le]; exact hr
theorem poradi (hg : Zed g n) (hh : Zed h m) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hnm : 1 / 2 ≤ ⟪n, m⟫_ℝ)
    (hne : ∀ r, 0 < r → g r ≠ h r) {r₀ : ℝ} (h0 : 0 < r₀) (hd : 0 < dt (g r₀) (h r₀)) {r : ℝ}
    (hr : 0 < r) : 0 < dt (g r) (h r) := by
  have s : Ioi (0 : ℝ) ⊆ Ici 0 := Ioi_subset_Ici_self
  rcases znamenko (S := Ioi (0 : ℝ)) isPreconnected_Ioi (f := fun r => dt (g r) (h r))
    (dt_spoj (hg.spoj.mono s) (hh.spoj.mono s)) (fun r (hr : 0 < r) e => hne r hr
      (rovnob e (by rw [hg.norma r hr.le, hh.norma r hr.le]) (ostry hn hm (hg.ne hr) (hh.ne hr)
        (by rw [hg.norma r hr.le]; exact hg.kuzel r hr.le)
        (by rw [hh.norma r hr.le]; exact hh.kuzel r hr.le) hnm).le)) with a | a
  · exact absurd (a r₀ h0) (not_lt.mpr hd.le)
  · exact a r hr
theorem cela (hg : Zed g n) (hh : Zed h m) (hd : ∀ r, 0 < r → 0 < dt (g r) (h r)) {S : Set ℝ²}
    (hS : IsPreconnected S) (S0 : (0 : ℝ²) ∉ S) (h1 : ∀ y ∈ S, y ≠ g ‖y‖) (h2 : ∀ y ∈ S, y ≠ h ‖y‖)
    {y z : ℝ²} (hy : y ∈ S) (hz : z ∈ S) (hyo : y ∈ Obl g h) : z ∈ Obl g h := by
  have c1 : ContinuousOn (fun y : ℝ² => g ‖y‖) S :=
    hg.spoj.comp continuous_norm.continuousOn fun y _ => norm_nonneg y
  have c2 : ContinuousOn (fun y : ℝ² => h ‖y‖) S :=
    hh.spoj.comp continuous_norm.continuousOn fun y _ => norm_nonneg y
  have key : ∀ y ∈ S, min (dt (g ‖y‖) y) (dt y (h ‖y‖)) ≠ 0 := by
    intro y hy e
    have y0 : 0 < ‖y‖ := norm_pos_iff.mpr fun e => S0 (e ▸ hy)
    have p := hd _ y0
    rcases min_choice (dt (g ‖y‖) y) (dt y (h ‖y‖)) with q | q
    · rw [q] at e
      have p2 : 0 ≤ dt y (h ‖y‖) := by rw [← e, ← q]; exact min_le_right _ _
      have nn : ‖g ‖y‖‖ = ‖y‖ := hg.norma _ y0.le
      rcases le_total 0 ⟪g ‖y‖, y⟫_ℝ with s | s
      · exact h1 y hy (rovnob e nn s).symm
      · have := opacne e nn s
        rw [this] at p
        have w : dt (-y) (h ‖y‖) = -dt y (h ‖y‖) := by simp only [dt, PiLp.neg_apply]; ring
        rw [w] at p; linarith
    · rw [q] at e
      have p2 : 0 ≤ dt (g ‖y‖) y := by rw [← e, ← q]; exact min_le_left _ _
      have nn : ‖y‖ = ‖h ‖y‖‖ := (hh.norma _ y0.le).symm
      rcases le_total 0 ⟪y, h ‖y‖⟫_ℝ with s | s
      · exact h2 y hy (rovnob e nn s)
      · have r : h ‖y‖ = -y := (neg_eq_iff_eq_neg.mpr (opacne e nn s)).symm
        rw [r] at p
        have w : dt (g ‖y‖) (-y) = -dt (g ‖y‖) y := by simp only [dt, PiLp.neg_apply]; ring
        rw [w] at p; linarith
  rcases znamenko hS (f := fun y => min (dt (g ‖y‖) y) (dt y (h ‖y‖)))
    ((dt_spoj c1 continuousOn_id).inf (dt_spoj continuousOn_id c2)) key with a | a
  · exact absurd (a y hy) (not_lt.mpr (lt_min hyo.1 hyo.2).le)
  · exact lt_min_iff.mp (a z hz)
theorem spolecny_bod {a b a' b' y : ℝ²} (hab : 0 < dt a b) (hab' : 0 < dt a' b') (n1 : ‖a‖ = ‖a'‖)
    (hne : a ≠ a') (h1 : 0 < dt a y) (h2 : 0 < dt y b) (h3 : 0 < dt a' y) (h4 : 0 < dt y b') :
    (0 < dt a a' ∧ 0 < dt a' b) ∨ (0 < dt a' a ∧ 0 < dt a b') := by
  rcases lt_trichotomy 0 (dt a a') with s | s | s
  · refine .inl ⟨s, ?_⟩
    have e : dt a y * dt a' b = dt a b * dt a' y + dt a a' * dt y b := by unfold dt; ring
    exact pos_of_mul_pos_right (a := dt a y) (by rw [e]; positivity) h1.le
  · rcases le_total 0 ⟪a, a'⟫_ℝ with p | p
    · exact absurd (rovnob s.symm n1 p) hne
    · rw [opacne s.symm n1 p] at h1
      have w : dt (-a') y = -dt a' y := by simp only [dt, PiLp.neg_apply]; ring
      rw [w] at h1; linarith
  · have s' : 0 < dt a' a := by rw [dt_zam]; linarith
    refine .inr ⟨s', ?_⟩
    have e : dt a' y * dt a b' = dt a' b' * dt a y + dt a' a * dt y b' := by unfold dt; ring
    exact pos_of_mul_pos_right (a := dt a' y) (by rw [e]; positivity) h3.le
structure Soustava {ι : Type*} (g : ι → ℝ → ℝ²) (n : ι → ℝ²) (s : ι → ι) : Prop where
  zed : ∀ d, Zed (g d) (n d)
  n1 : ∀ d, ‖n d‖ = 1
  ruzne : ∀ d e, d ≠ e → ∀ r, 0 < r → g d r ≠ g e r
  blizko : ∀ d, 1 / 2 ≤ ⟪n d, n (s d)⟫_ℝ
  start : ∀ d, ∃ r, 0 < r ∧ 0 < dt (g d r) (g (s d) r)
  soused : ∀ d e, ∃ r, 0 < r ∧ ¬ (0 < dt (g d r) (g e r) ∧ 0 < dt (g e r) (g (s d) r))
variable {ι : Type*} {G : ι → ℝ → ℝ²} {N : ι → ℝ²} {s : ι → ι}
theorem Soustava.dt_pos (H : Soustava G N s) (d : ι) {r : ℝ} (hr : 0 < r) :
    0 < dt (G d r) (G (s d) r) := by
  obtain ⟨r₀, h0, h⟩ := H.start d
  have : d ≠ s d := fun e => by rw [← e, dt_self] at h; exact lt_irrefl _ h
  exact poradi (H.zed _) (H.zed _) (H.n1 _) (H.n1 _) (H.blizko d) (H.ruzne _ _ this) h0 h hr
theorem Soustava.zed_mimo (H : Soustava G N s) (d e : ι) {r : ℝ} (hr : 0 < r) :
    G e r ∉ Obl (G d) (G (s d)) := by
  intro h
  have nr : ∀ {r : ℝ}, 0 < r → ‖G e r‖ = r := fun hr => (H.zed e).norma _ hr.le
  have h' := h
  obtain ⟨a, b⟩ := h'
  rw [nr hr] at a b
  have n1 : e ≠ d := fun q => by rw [q, dt_self] at a; exact lt_irrefl _ a
  have n2 : e ≠ s d := fun q => by rw [q, dt_self] at b; exact lt_irrefl _ b
  obtain ⟨r₀, h0, k⟩ := H.soused d e
  refine k ?_
  have hS : IsPreconnected (G e '' Ioi 0) :=
    isPreconnected_Ioi.image _ ((H.zed e).spoj.mono Ioi_subset_Ici_self)
  have := cela (H.zed d) (H.zed (s d)) (fun r hr => H.dt_pos d hr) hS
    (by rintro ⟨r, hr, q⟩; exact (H.zed e).ne hr q)
    (by rintro _ ⟨r, hr, rfl⟩; rw [nr hr]; exact H.ruzne _ _ n1 r hr)
    (by rintro _ ⟨r, hr, rfl⟩; rw [nr hr]; exact H.ruzne _ _ n2 r hr)
    ⟨r, hr, rfl⟩ ⟨r₀, h0, rfl⟩ h
  unfold Obl at this
  rw [mem_ofPred_eq, nr h0] at this
  exact this
theorem Soustava.disj (H : Soustava G N s) {d e : ι} (hde : d ≠ e) {y : ℝ²}
    (h1 : y ∈ Obl (G d) (G (s d))) (h2 : y ∈ Obl (G e) (G (s e))) : False := by
  have y0 : 0 < ‖y‖ := by
    refine norm_pos_iff.mpr fun q => ?_
    have := h1.1; rw [q] at this; simp [dt] at this
  have nr : ∀ e, ‖G e ‖y‖‖ = ‖y‖ := fun e => (H.zed e).norma _ y0.le
  rcases spolecny_bod (H.dt_pos d y0) (H.dt_pos e y0) (by rw [nr, nr]) (H.ruzne _ _ hde _ y0)
    h1.1 h1.2 h2.1 h2.2 with ⟨a, b⟩ | ⟨a, b⟩
  · refine H.zed_mimo d e y0 ⟨?_, ?_⟩ <;> rwa [nr]
  · refine H.zed_mimo e d y0 ⟨?_, ?_⟩ <;> rwa [nr]
noncomputable def fi (n m v : ℝ²) : ℤ :=
  (if 1 + ⟪n, m⟫_ℝ ≤ ⟪v, n + m⟫_ℝ then 1 else 0) - if ⟪v, n + m⟫_ℝ ≤ -(1 + ⟪n, m⟫_ℝ) then 1 else 0
theorem fi_neg (n m v : ℝ²) : fi n m (-v) = -fi n m v := by
  have e1 : 1 + ⟪n, m⟫_ℝ ≤ -⟪v, n + m⟫_ℝ ↔ ⟪v, n + m⟫_ℝ ≤ -(1 + ⟪n, m⟫_ℝ) :=
    ⟨fun h => by linarith, fun h => by linarith⟩
  have e2 : -⟪v, n + m⟫_ℝ ≤ -(1 + ⟪n, m⟫_ℝ) ↔ 1 + ⟪n, m⟫_ℝ ≤ ⟪v, n + m⟫_ℝ :=
    ⟨fun h => by linarith, fun h => by linarith⟩
  simp only [fi, inner_neg_left, e1, e2]
  ring
theorem fi_jedna {v : ℝ²} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hv : ‖v‖ = 1) (hnm : 1 / 2 ≤ ⟪n, m⟫_ℝ)
    (h1 : 0 ≤ dt n v) (h2 : 0 ≤ dt v m) (h3 : 0 ≤ ⟪n, v⟫_ℝ) (h4 : 0 ≤ ⟪v, m⟫_ℝ) :
    fi n m v = 1 := by
  have a : 1 + ⟪n, m⟫_ℝ ≤ ⟪v, n + m⟫_ℝ := by
    rw [inner_add_right, real_inner_comm n v]
    have ia := jedn hn hv
    have ib := jedn hv hm
    have e : ⟪n, m⟫_ℝ = ⟪n, v⟫_ℝ * ⟪v, m⟫_ℝ - dt n v * dt v m := by
      rw [Pasy.nc] at hv
      simp only [Pasy.ic, dt]; linear_combination (-(n 0 * m 0 + n 1 * m 1)) * hv
    set X := ⟪n, v⟫_ℝ
    set Y := ⟪v, m⟫_ℝ
    have X1 : X ≤ 1 := by nlinarith [sq_nonneg (dt n v)]
    have Y1 : Y ≤ 1 := by nlinarith [sq_nonneg (dt v m)]
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr X1) (sub_nonneg.mpr Y1), mul_nonneg h1 h2]
  have b : ¬ ⟪v, n + m⟫_ℝ ≤ -(1 + ⟪n, m⟫_ℝ) := by linarith
  rw [fi, if_pos a, if_neg b]; rfl
theorem fi_ne {v : ℝ²} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hv : ‖v‖ = 1) (hnm : 1 / 2 ≤ ⟪n, m⟫_ℝ)
    (h : fi n m v ≠ 0) : 1 / 2 ≤ |⟪n, v⟫_ℝ| ∧ 1 / 2 ≤ |⟪m, v⟫_ℝ| := by
  have a1 := abs_real_inner_le_norm n v
  have b1 := abs_real_inner_le_norm m v
  rw [hn, hv, one_mul] at a1
  rw [hm, hv, one_mul] at b1
  have c : 1 + ⟪n, m⟫_ℝ ≤ |⟪n, v⟫_ℝ + ⟪m, v⟫_ℝ| := by
    rw [real_inner_comm v n, real_inner_comm v m, ← inner_add_right]
    by_contra! g
    rw [abs_lt] at g
    exact h (by rw [fi, if_neg (by linarith), if_neg (by linarith)]; rfl)
  have := abs_add_le ⟪n, v⟫_ℝ ⟪m, v⟫_ℝ
  constructor <;> linarith
theorem fi_hvezda {α : Type*} (S : Finset α) (v : α → ℝ²) (hS : IsStar fun i : S => v i)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hnm : 1 / 2 ≤ ⟪n, m⟫_ℝ) :
    ∑ x ∈ S, fi n m (v x) ≤ (S.card : ℤ) - 4 := by
  set κ := ⟪n, m⟫_ℝ with hκ
  have q2 : ‖n + m‖ ^ 2 = 2 * (1 + κ) := by rw [norm_add_sq_real, hn, hm]; ring
  have q0 : 0 < ‖n + m‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun e => ?_
    rw [← e] at q2; linarith
  have key := LemmaV.lemmaV hS ((‖n + m‖)⁻¹ • (n + m))
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ q0.ne'])
    ((1 + κ) / ‖n + m‖) (by rw [div_le_div_iff₀ two_pos q0]; nlinarith)
  have e1 : ∀ x : S, ((1 + κ) / ‖n + m‖ ≤ ⟪v x, (‖n + m‖)⁻¹ • (n + m)⟫_ℝ) =
      (1 + κ ≤ ⟪v x, n + m⟫_ℝ) := fun x => propext <| by
    rw [real_inner_smul_right, div_le_iff₀ q0, mul_assoc, mul_comm, mul_assoc, mul_inv_cancel₀ q0.ne',
      mul_one]
  have e2 : ∀ x : S, (⟪v x, (‖n + m‖)⁻¹ • (n + m)⟫_ℝ ≤ -((1 + κ) / ‖n + m‖)) =
      (⟪v x, n + m⟫_ℝ ≤ -(1 + κ)) := fun x => propext <| by
    rw [real_inner_smul_right, ← neg_div, le_div_iff₀ q0, mul_assoc, mul_comm, mul_assoc,
      mul_inv_cancel₀ q0.ne', mul_one]
  simp only [e1, e2, Fintype.card_coe] at key
  rw [← Finset.sum_coe_sort S fun x => fi n m (v x)]
  simp only [fi, Finset.sum_sub_distrib, Finset.sum_boole]
  linarith
end Mezera
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
lemma inner_coord (x y : ℝ²) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring
lemma coreE_aux (D P1 P2 Q1 Q2 x y : ℝ) (hD : 2 ≤ D)
    (h1 : P1 ^ 2 + P2 ^ 2 = D ^ 2) (h2 : (Q1 - 1) ^ 2 + Q2 ^ 2 = D ^ 2)
    (hP1 : 1 / 2 ≤ P1) (hP1D : P1 ≤ D) (hQ1 : Q1 ≤ 1 / 2) (hQ1D : 1 - Q1 ≤ D)
    (hprod : D ^ 2 - 1 + 2 * Q1 - 2 * P1 * Q1 ≤ 2 * (P2 * Q2))
    (hP2 : P2 < 0) (hQ2 : Q2 < 0) (hy : 0 ≤ y)
    (r1 : 1 ≤ x ^ 2 + y ^ 2) (r2 : 1 ≤ (x - 1) ^ 2 + y ^ 2)
    (r3 : (x - P1) ^ 2 + (y - P2) ^ 2 ≤ D ^ 2) (r4 : (x - Q1) ^ 2 + (y - Q2) ^ 2 ≤ D ^ 2) :
    False := by
  have e1 : 2 * (y * (-P2)) + 1 ≤ 2 * (x * P1) := by nlinarith
  have e2 : 2 * (y * (-Q2)) + 1 ≤ 2 * ((1 - x) * (1 - Q1)) := by nlinarith
  have a0 : 0 ≤ y * (-P2) := mul_nonneg hy (by linarith)
  have g0 : 0 ≤ y * (-Q2) := mul_nonneg hy (by linarith)
  have hx0 : 0 < x := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (by linarith : (0 : ℝ) ≤ P1)]
  have hx1 : x < 1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) (by linarith : (0 : ℝ) ≤ 1 - Q1)]
  have hy2 : 3 / 4 ≤ y ^ 2 := by
    rcases le_total x (1 / 2) with h | h
    · nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x) (sub_nonneg.mpr h)]
  have hxx : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hpq : 0 < P2 * Q2 := mul_pos_of_neg_of_neg hP2 hQ2
  have hprod2 : (y * (-P2)) * (y * (-Q2)) ≤ (x * P1) * ((1 - x) * (1 - Q1)) :=
    mul_le_mul (by linarith) (by linarith) g0 (by linarith)
  have hu : 0 < P1 * (1 - Q1) := mul_pos (by linarith) (by linarith)
  have k1 : 3 / 4 * (P2 * Q2) ≤ y ^ 2 * (P2 * Q2) := mul_le_mul_of_nonneg_right hy2 hpq.le
  have k2 : x * (1 - x) * (P1 * (1 - Q1)) ≤ 1 / 4 * (P1 * (1 - Q1)) :=
    mul_le_mul_of_nonneg_right hxx hu.le
  have k3 : 3 * (P2 * Q2) ≤ P1 * (1 - Q1) := by nlinarith
  have hDD : 0 ≤ (D - 2) * D := mul_nonneg (by linarith) (by linarith)
  rcases le_total 6 (4 * P1) with h | h
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Q1 - 1 / 2)
      (by linarith : (0 : ℝ) ≤ 4 * P1 - 6)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ D - (1 - Q1))
      (by linarith : (0 : ℝ) ≤ 6 - 4 * P1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ P1 - 1 / 2) (by linarith : (0 : ℝ) ≤ 4 * D - 6)]
lemma coreE (D P1 P2 Q1 Q2 x y : ℝ) (hD : 2 ≤ D)
    (h1 : P1 ^ 2 + P2 ^ 2 = D ^ 2) (h2 : (Q1 - 1) ^ 2 + Q2 ^ 2 = D ^ 2)
    (h3 : (P1 - 1) ^ 2 + P2 ^ 2 ≤ D ^ 2) (h4 : Q1 ^ 2 + Q2 ^ 2 ≤ D ^ 2)
    (h5 : (P1 - Q1) ^ 2 + (P2 - Q2) ^ 2 ≤ D ^ 2)
    (r1 : 1 ≤ x ^ 2 + y ^ 2) (r2 : 1 ≤ (x - 1) ^ 2 + y ^ 2)
    (r3 : (x - P1) ^ 2 + (y - P2) ^ 2 ≤ D ^ 2) (r4 : (x - Q1) ^ 2 + (y - Q2) ^ 2 ≤ D ^ 2) :
    0 < y * P2 := by
  have hP1 : 1 / 2 ≤ P1 := by nlinarith
  have hQ1 : Q1 ≤ 1 / 2 := by nlinarith
  have hP1D : P1 ≤ D := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg P2, mul_pos (by linarith : (0 : ℝ) < P1 - D)
      (by linarith : (0 : ℝ) < P1 + D)]
  have hQ1D : 1 - Q1 ≤ D := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg Q2, mul_pos (by linarith : (0 : ℝ) < 1 - Q1 - D)
      (by linarith : (0 : ℝ) < 1 - Q1 + D)]
  have hprod : D ^ 2 - 1 + 2 * Q1 - 2 * P1 * Q1 ≤ 2 * (P2 * Q2) := by nlinarith
  have hpq : 0 < P2 * Q2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - Q1) (by linarith : (0 : ℝ) ≤ P1 - 1 / 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ D - 2) (by linarith : (0 : ℝ) ≤ D)]
  by_contra hn
  push Not at hn
  rcases lt_trichotomy P2 0 with hP2 | hP2 | hP2
  · have hQ2 : Q2 < 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -P2) h]
    have hy : 0 ≤ y := by
      by_contra h
      push Not at h
      nlinarith [mul_pos_of_neg_of_neg h hP2]
    exact coreE_aux D P1 P2 Q1 Q2 x y hD h1 h2 hP1 hP1D hQ1 hQ1D hprod hP2 hQ2 hy r1 r2 r3 r4
  · rw [hP2] at hpq
    simp at hpq
  · have hQ2 : 0 < Q2 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg hP2.le (by linarith : (0 : ℝ) ≤ -Q2)]
    have hy : y ≤ 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_pos h hP2]
    exact coreE_aux D P1 (-P2) Q1 (-Q2) x (-y) hD (by linarith) (by linarith) hP1 hP1D hQ1 hQ1D
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
lemma side (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (p q : ℝ²) (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = 1)
    (hp' : ∃ p' ∈ A, dist p p' = diam (A : Set ℝ²))
    (hq' : ∃ q' ∈ A, dist q q' = diam (A : Set ℝ²))
    (r r' : ℝ²) (hr : r ∈ A) (hr' : r' ∈ A)
    (hrp : r ≠ p) (hrq : r ≠ q) (hr'p : r' ≠ p) (hr'q : r' ≠ q) :
    0 < ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) *
        ((q 0 - p 0) * (r' 1 - p 1) - (q 1 - p 1) * (r' 0 - p 0)) := by
  obtain ⟨p', hp'A, hpp'⟩ := hp'
  obtain ⟨q', hq'A, hqq'⟩ := hq'
  have hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := fun x hx y hy =>
    pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem A.finite_toSet.isBounded hx hy) 2
  have hge : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y ^ 2 := fun x hx y hy hne =>
    one_le_pow₀ (hsep x hx y hy hne)
  have he : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = 1 := by
    have h := dist_sq q p
    rw [dist_comm, hpq] at h
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ² → ℝ, ∀ z, X z =
      (z 0 - p 0) * (q 0 - p 0) + (z 1 - p 1) * (q 1 - p 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ² → ℝ, ∀ z, Y z =
      (q 0 - p 0) * (z 1 - p 1) - (q 1 - p 1) * (z 0 - p 0) := ⟨_, fun _ => rfl⟩
  have hXY : ∀ z w : ℝ², (X z - X w) ^ 2 + (Y z - Y w) ^ 2 = dist z w ^ 2 := by
    intro z w
    rw [dist_sq, hX, hX, hY, hY]
    linear_combination ((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2) * he
  have hXp : X p = 0 := by
    rw [hX]
    ring
  have hYp : Y p = 0 := by
    rw [hY]
    ring
  have hXq : X q = 1 := by
    rw [hX]
    linear_combination he
  have hYq : Y q = 0 := by
    rw [hY]
    ring
  have h1 : X p' ^ 2 + Y p' ^ 2 = diam (A : Set ℝ²) ^ 2 := by
    have h := hXY p' p
    rw [hXp, hYp, sub_zero, sub_zero, dist_comm, hpp'] at h
    exact h
  have h2 : (X q' - 1) ^ 2 + Y q' ^ 2 = diam (A : Set ℝ²) ^ 2 := by
    have h := hXY q' q
    rw [hXq, hYq, sub_zero, dist_comm, hqq'] at h
    exact h
  have h3 : (X p' - 1) ^ 2 + Y p' ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
    have h := hXY p' q
    rw [hXq, hYq, sub_zero] at h
    rw [h]
    exact hle p' hp'A q hq
  have h4 : X q' ^ 2 + Y q' ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
    have h := hXY q' p
    rw [hXp, hYp, sub_zero, sub_zero] at h
    rw [h]
    exact hle q' hq'A p hp
  have h5 : (X p' - X q') ^ 2 + (Y p' - Y q') ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
    rw [hXY]
    exact hle p' hp'A q' hq'A
  have key : ∀ z ∈ A, z ≠ p → z ≠ q → 0 < Y z * Y p' := by
    intro z hz hzp hzq
    have r1 : 1 ≤ X z ^ 2 + Y z ^ 2 := by
      have h := hXY z p
      rw [hXp, hYp, sub_zero, sub_zero] at h
      rw [h]
      exact hge z hz p hp hzp
    have r2 : 1 ≤ (X z - 1) ^ 2 + Y z ^ 2 := by
      have h := hXY z q
      rw [hXq, hYq, sub_zero] at h
      rw [h]
      exact hge z hz q hq hzq
    have r3 : (X z - X p') ^ 2 + (Y z - Y p') ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
      rw [hXY]
      exact hle z hz p' hp'A
    have r4 : (X z - X q') ^ 2 + (Y z - Y q') ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
      rw [hXY]
      exact hle z hz q' hq'A
    exact coreE _ _ _ _ _ _ _ hD h1 h2 h3 h4 h5 r1 r2 r3 r4
  have k1 := key r hr hrp hrq
  have k2 := key r' hr' hr'p hr'q
  rw [← hY r, ← hY r']
  by_contra hn
  push Not at hn
  nlinarith [mul_pos k1 k2, mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg (Y p'))]
lemma diam_ge_two (A : Finset ℝ²) (hcard : 65 ≤ A.card)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) : 2 ≤ diam (A : Set ℝ²) := by
  classical
  by_contra hlt
  push Not at hlt
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  let g : ℝ² → ℤ × ℤ := fun p => (⌊2 * (p 0 - a 0)⌋, ⌊2 * (p 1 - a 1)⌋)
  have hcoord : ∀ p ∈ A, (p 0 - a 0) ^ 2 < 4 ∧ (p 1 - a 1) ^ 2 < 4 := by
    intro p hp
    have hd : dist p a < 2 :=
      (dist_le_diam_of_mem A.finite_toSet.isBounded hp ha).trans_lt hlt
    have h := dist_sq p a
    have h4 : dist p a ^ 2 < 4 := by nlinarith [dist_nonneg (x := p) (y := a)]
    constructor <;> nlinarith [sq_nonneg (p 0 - a 0), sq_nonneg (p 1 - a 1)]
  have hrange : ∀ x : ℝ, x ^ 2 < 4 → (-4 : ℤ) ≤ ⌊2 * x⌋ ∧ ⌊2 * x⌋ ≤ 3 := by
    intro x hx
    have h1 : -2 < x := by nlinarith
    have h2 : x < 2 := by nlinarith
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith)
    · exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith))
  have hmaps : ∀ p ∈ A, g p ∈ Finset.Icc (-4 : ℤ) 3 ×ˢ Finset.Icc (-4 : ℤ) 3 := by
    intro p hp
    obtain ⟨c0, c1⟩ := hcoord p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hrange _ c0), Finset.mem_Icc.mpr (hrange _ c1)⟩
  have hinj : Set.InjOn g (A : Set ℝ²) := by
    intro p hp q hq hg
    by_contra hpq
    have hd := hsep p hp q hq hpq
    have e0 : ⌊2 * (p 0 - a 0)⌋ = ⌊2 * (q 0 - a 0)⌋ := congrArg Prod.fst hg
    have e1 : ⌊2 * (p 1 - a 1)⌋ = ⌊2 * (q 1 - a 1)⌋ := congrArg Prod.snd hg
    have a0 := abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor e0)
    have a1 := abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor e1)
    have h := dist_sq p q
    have hd2 : 1 ≤ dist p q ^ 2 := one_le_pow₀ hd
    nlinarith [a0.1, a0.2, a1.1, a1.2]
  have hc := Finset.card_le_card_of_injOn g hmaps hinj
  simp at hc
  omega
lemma expose (s s' x : ℝ²) (D : ℝ) (h1 : dist s s' = D) (h2 : dist x s' ≤ D) (hx : x ≠ s) :
    (s 0 - s' 0) * (x 0 - s 0) + (s 1 - s' 1) * (x 1 - s 1) < 0 := by
  have a := dist_sq s s'
  have b := dist_sq x s'
  have c := dist_sq x s
  have hpos : 0 < dist x s := dist_pos.mpr hx
  have h3 : dist x s' ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
  rw [h1] at a
  nlinarith [mul_pos hpos hpos]
lemma cone_core (a0 a1 b0 b1 z0 z1 c0 c1 : ℝ)
    (h1 : 0 < (a0 * b1 - a1 * b0) * (a0 * z1 - a1 * z0))
    (h2 : 0 < (b0 * a1 - b1 * a0) * (b0 * z1 - b1 * z0))
    (ha : c0 * a0 + c1 * a1 ≤ 0) (hb : c0 * b0 + c1 * b1 ≤ 0) :
    c0 * z0 + c1 * z1 ≤ 0 := by
  by_contra h
  push Not at h
  have hne : a0 * b1 - a1 * b0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact lt_irrefl _ h1
  have hΔ : 0 < (a0 * b1 - a1 * b0) ^ 2 := by positivity
  have key : (a0 * b1 - a1 * b0) ^ 2 * (c0 * z0 + c1 * z1) =
      ((b0 * a1 - b1 * a0) * (b0 * z1 - b1 * z0)) * (c0 * a0 + c1 * a1) +
      ((a0 * b1 - a1 * b0) * (a0 * z1 - a1 * z0)) * (c0 * b0 + c1 * b1) := by ring
  have hpos := mul_pos hΔ h
  nlinarith [mul_nonneg h2.le (neg_nonneg.mpr ha), mul_nonneg h1.le (neg_nonneg.mpr hb)]
lemma expose_all (A : Finset ℝ²) (s s' : ℝ²) (hs' : s' ∈ A)
    (h : dist s s' = diam (A : Set ℝ²)) :
    ∀ x ∈ A, x ≠ s → (s 0 - s' 0) * x 0 + (s 1 - s' 1) * x 1 <
      (s 0 - s' 0) * s 0 + (s 1 - s' 1) * s 1 := by
  intro x hx hne
  have h2 := expose s s' x _ h (dist_le_diam_of_mem A.finite_toSet.isBounded hx hs') hne
  linarith
lemma left_all (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (p q : ℝ²) (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = 1)
    (hp' : ∃ p' ∈ A, dist p p' = diam (A : Set ℝ²))
    (hq' : ∃ q' ∈ A, dist q q' = diam (A : Set ℝ²))
    (r0 : ℝ²) (hr0 : r0 ∈ A) (h0p : r0 ≠ p) (h0q : r0 ≠ q)
    (h0 : 0 < (q 0 - p 0) * (r0 1 - p 1) - (q 1 - p 1) * (r0 0 - p 0)) :
    ∀ r ∈ A, r ≠ p → r ≠ q →
      0 < (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by
  intro r hr hrp hrq
  have s := side A hsep hD p q hp hq hpq hp' hq' r r0 hr hr0 hrp hrq h0p h0q
  exact (pos_iff_pos_of_mul_pos s).mpr h0
lemma pred_unique (A : Finset ℝ²) (v a b : ℝ²) (ha : a ∈ A) (hb : b ∈ A)
    (hav : a ≠ v) (hbv : b ≠ v)
    (Pa : ∀ r ∈ A, r ≠ a → r ≠ v →
      0 < (v 0 - a 0) * (r 1 - a 1) - (v 1 - a 1) * (r 0 - a 0))
    (Pb : ∀ r ∈ A, r ≠ b → r ≠ v →
      0 < (v 0 - b 0) * (r 1 - b 1) - (v 1 - b 1) * (r 0 - b 0)) : a = b := by
  by_contra hne
  have h1 := Pa b hb (Ne.symm hne) hbv
  have h2 := Pb a ha hne hav
  linarith
lemma closed_all (A O : Finset ℝ²) (hOA : O ⊆ A) (hOne : O.Nonempty)
    (hO : ∀ w ∈ O, ∃ a ∈ O, ∃ b ∈ O, a ≠ w ∧ b ≠ w ∧
      (∀ r ∈ A, r ≠ w → r ≠ a →
        0 < (a 0 - w 0) * (r 1 - w 1) - (a 1 - w 1) * (r 0 - w 0)) ∧
      (∀ r ∈ A, r ≠ b → r ≠ w →
        0 < (w 0 - b 0) * (r 1 - b 1) - (w 1 - b 1) * (r 0 - b 0)))
    (x : ℝ²) (hx : x ∈ A) (c0 c1 : ℝ)
    (hexp : ∀ y ∈ A, y ≠ x → c0 * y 0 + c1 * y 1 < c0 * x 0 + c1 * x 1) : x ∈ O := by
  by_contra hxO
  obtain ⟨w, hwO, hmax⟩ :=
    Finset.exists_max_image O (fun y : ℝ² => c0 * y 0 + c1 * y 1) hOne
  obtain ⟨a, haO, b, hbO, haw, hbw, Pa, Pb⟩ := hO w hwO
  have hxw : x ≠ w := fun h => hxO (h ▸ hwO)
  have hxa : x ≠ a := fun h => hxO (h ▸ haO)
  have hxb : x ≠ b := fun h => hxO (h ▸ hbO)
  have h1 := Pa x hx hxw hxa
  have h2 := Pb x hx hxb hxw
  have la : c0 * a 0 + c1 * a 1 ≤ c0 * w 0 + c1 * w 1 := hmax a haO
  have lb : c0 * b 0 + c1 * b 1 ≤ c0 * w 0 + c1 * w 1 := hmax b hbO
  have lw := hexp w (hOA hwO) (Ne.symm hxw)
  by_cases hab : a = b
  · rw [hab] at h1
    linarith
  · have h3 := Pa b (hOA hbO) hbw (Ne.symm hab)
    have hc := cone_core _ _ _ _ _ _ c0 c1 (mul_pos h3 h1)
      (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith) (by linarith)
    linarith
lemma cycle_enum {α : Type*} (V : Finset α) (f : α → α)
    (hfV : ∀ v ∈ V, f v ∈ V) (hinj : ∀ v ∈ V, ∀ w ∈ V, f v = f w → v = w)
    (v0 : α) (hv0 : v0 ∈ V) :
    ∃ p, 0 < p ∧ (∀ n, f^[n + p] v0 = f^[n] v0) ∧
      ∀ i < p, ∀ j < p, f^[i] v0 = f^[j] v0 → i = j := by
  classical
  have hcV : ∀ n, f^[n] v0 ∈ V := by
    intro n
    induction n with
    | zero => exact hv0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hfV _ ih
  have hcancel : ∀ i k, f^[i + k] v0 = f^[i] v0 → f^[k] v0 = v0 := by
    intro i
    induction i with
    | zero =>
      intro k h
      simpa using h
    | succ i ih =>
      intro k h
      apply ih
      rw [show i + 1 + k = (i + k) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply'] at h
      exact hinj _ (hcV _) _ (hcV _) h
  have hex : ∃ k, 0 < k ∧ f^[k] v0 = v0 := by
    obtain ⟨i, _, j, _, hne, hij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (V.card + 1)) (t := V) (f := fun n => f^[n] v0) (by simp)
      (fun n _ => hcV n)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine ⟨j - i, by omega, hcancel i (j - i) ?_⟩
      rw [show i + (j - i) = j by omega]
      exact hij.symm
    · refine ⟨i - j, by omega, hcancel j (i - j) ?_⟩
      rw [show j + (i - j) = i by omega]
      exact hij
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, ?_⟩
  · intro n
    rw [Function.iterate_add_apply, (Nat.find_spec hex).2]
  · intro i hi j hj h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · refine Nat.find_min hex (m := j - i) (by omega) ⟨by omega, hcancel i (j - i) ?_⟩
      rw [show i + (j - i) = j by omega]
      exact h.symm
    · refine Nat.find_min hex (m := i - j) (by omega) ⟨by omega, hcancel j (i - j) ?_⟩
      rw [show j + (i - j) = i by omega]
      exact h
lemma succ_exists_V (A V : Finset ℝ²)
    (hVA : V ⊆ A)
    (hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (v u1 u2 : ℝ²) (hv : v ∈ V) (hu1 : u1 ∈ V) (hu2 : u2 ∈ V)
    (d1 : dist v u1 = 1) (d2 : dist v u2 = 1) (hne : u1 ≠ u2) :
    ∃ a, (a = u1 ∨ a = u2) ∧ ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0) := by
  have hu1v : u1 ≠ v := by intro h; rw [h, dist_self] at d1; norm_num at d1
  have hu2v : u2 ≠ v := by intro h; rw [h, dist_self] at d2; norm_num at d2
  have s := side A hsep hD v u1 (hVA hv) (hVA hu1) d1 (hWV v hv) (hWV u1 hu1) u2 u2
    (hVA hu2) (hVA hu2) hu2v (Ne.symm hne) hu2v (Ne.symm hne)
  rcases lt_trichotomy ((u1 0 - v 0) * (u2 1 - v 1) - (u1 1 - v 1) * (u2 0 - v 0)) 0 with
    h | h | h
  · exact ⟨u2, Or.inr rfl,
      left_all A hsep hD v u2 (hVA hv) (hVA hu2) d2 (hWV v hv) (hWV u2 hu2) u1 (hVA hu1) hu1v hne
        (by linarith)⟩
  · rw [h] at s; simp at s
  · exact ⟨u1, Or.inl rfl,
      left_all A hsep hD v u1 (hVA hv) (hVA hu1) d1 (hWV v hv) (hWV u1 hu1) u2 (hVA hu2) hu2v
        (Ne.symm hne) h⟩
lemma rim_cycle_V (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (hVne : V.Nonempty)
    (htwo : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card) :
    3 ≤ V.card ∧ ∃ c : ℕ → ℝ², (∀ i, c (i + V.card) = c i) ∧
      (∀ i < V.card, ∀ j < V.card, c i = c j → i = j) ∧
      (Finset.range V.card).image c = V ∧
      ∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
        0 < (c (i + 1) 0 - c i 0) * (r 1 - c i 1) - (c (i + 1) 1 - c i 1) * (r 0 - c i 0) := by
  classical
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  have hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²) := fun v hv => ((hV v).mp hv).2
  have hne1 : ∀ x y : ℝ², dist x y = 1 → x ≠ y := by
    intro x y h e; rw [e, dist_self] at h; norm_num at h
  have hsp : ∀ v ∈ V, ∃ a ∈ V, dist v a = 1 ∧ ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0) := by
    intro v hv
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) (htwo v hv))
    obtain ⟨hu1V, d1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨hu2V, d2⟩ := Finset.mem_filter.mp hu2
    obtain ⟨a, ha, Pa⟩ := succ_exists_V A V hVA hWV hsep hD v u1 u2 hv hu1V hu2V d1 d2 hne
    rcases ha with rfl | rfl
    · exact ⟨a, hu1V, d1, Pa⟩
    · exact ⟨a, hu2V, d2, Pa⟩
  choose! f hfV hf1 hfP using hsp
  have hfinj : ∀ v ∈ V, ∀ w ∈ V, f v = f w → v = w := by
    intro v hv w hw e
    have Pw := hfP w hw; have dw := hf1 w hw
    rw [← e] at Pw dw
    exact pred_unique A (f v) v w (hVA hv) (hVA hw) (hne1 _ _ (hf1 v hv)) (hne1 _ _ dw)
      (hfP v hv) Pw
  obtain ⟨v0, hv0⟩ := hVne
  have hV3 : 3 ≤ V.card := by
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) (htwo v0 hv0))
    obtain ⟨hu1V, d1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨hu2V, d2⟩ := Finset.mem_filter.mp hu2
    have hsub : ({v0, u1, u2} : Finset ℝ²) ⊆ V := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({v0, u1, u2} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [hne1 _ _ d1, hne1 _ _ d2]
    exact hc ▸ Finset.card_le_card hsub
  obtain ⟨p, hp0, hper, hinj⟩ := cycle_enum V f hfV hfinj v0 hv0
  let c : ℕ → ℝ² := fun n => f^[n] v0
  have hcper : ∀ n, c (n + p) = c n := fun n => hper n
  have hcs : ∀ n, c (n + 1) = f (c n) := fun n => Function.iterate_succ_apply' f n v0
  have hcV : ∀ n, c n ∈ V := by
    intro n; induction n with
    | zero => exact hv0
    | succ n ih => rw [hcs]; exact hfV _ ih
  have hcmod : ∀ n, c n = c (n % p) := by
    have key : ∀ t m, c (m + t * p) = c m := by
      intro t; induction t with
      | zero => intro m; simp
      | succ t ih => intro m; rw [show m + (t + 1) * p = (m + t * p) + p by ring, hcper, ih]
    intro n; have h := key (n / p) (n % p); rw [Nat.mod_add_div'] at h; exact h
  have hcO : ∀ n, c n ∈ (Finset.range p).image c := fun n => by
    rw [hcmod n]; exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt _ hp0))
  have hOV : (Finset.range p).image c ⊆ V := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hcV i
  have hprev : ∀ i, f (c (i + (p - 1))) = c i := fun i => by
    rw [← hcs, show i + (p - 1) + 1 = i + p by omega, hcper]
  have hVO : V ⊆ (Finset.range p).image c := by
    intro v hv
    obtain ⟨v', hv'A, hvv'⟩ := hWV v hv
    refine closed_all A _ (hOV.trans hVA) ⟨c 0, hcO 0⟩ ?_ v (hVA hv) _ _
      (expose_all A v v' hv'A hvv')
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨c (i + 1), hcO _, c (i + (p - 1)), hcO _, ?_, ?_, ?_, ?_⟩
    · rw [hcs]; exact Ne.symm (hne1 _ _ (hf1 _ (hcV i)))
    · have h := hf1 _ (hcV (i + (p - 1))); rw [hprev] at h; exact hne1 _ _ h
    · rw [hcs]; exact hfP _ (hcV i)
    · have h := hfP _ (hcV (i + (p - 1))); rw [hprev] at h; exact h
  have hOeq : (Finset.range p).image c = V := Finset.Subset.antisymm hOV hVO
  have hcard : V.card = p := by
    rw [← hOeq, Finset.card_image_of_injOn, Finset.card_range]
    exact fun i hi j hj h => hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  refine ⟨hV3, c, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hcard]; exact hper i
  · intro i hi j hj h; rw [hcard] at hi hj; exact hinj i hi j hj h
  · rw [hcard]; exact hOeq
  · intro i; rw [hcs]; exact ⟨hf1 _ (hcV i), hfP _ (hcV i)⟩
end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds rawStar mem_rawStar sigma_val
  rawStar_wrap_iff det2 asComplex asComplex_norm
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V succ_exists_V diam_ge_two)
namespace Most
abbrev Sep (C : Finset ℝ²) : Prop := ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 1 ≤ dist p q
noncomputable abbrev mapa (C : Finset ℝ²) (h : Sep C) : CombMap C (contactDarts C) :=
  NonCrossing.toCombMap (H1Planar.contactDarts_nonCrossing h)
theorem reach_V (A V I : Finset ℝ²)
    (hI : ∀ x, x ∈ I ↔ x ∈ A ∧ x ∉ V ∧ ∃ q ∈ A, dist x q = 1)
    (s : ℝ² → ℝ² → ℝ) (h0 : ∀ p q, 0 ≤ s p q ∧ s p q = s q p)
    (h1 : ∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0 ↔ dist p q = 1 ∧ (p ∉ V ∨ q ∉ V))
    (h2 : ∀ p ∈ I, ∑ q ∈ A, s p q • (p - q) = 0) (p0 : ℝ²) (hp0 : p0 ∈ I) :
    ∃ v ∈ V, Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p0 v := by
  classical
  by_contra hno
  push Not at hno
  let W := A.filter (Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p0)
  have hWI : ∀ p ∈ W, p ∈ I := by
    intro p hp
    obtain ⟨hpA, hr⟩ := Finset.mem_filter.mp hp
    refine (hI p).mpr ⟨hpA, fun h => hno p h hr, ?_⟩
    rcases Relation.ReflTransGen.cases_tail hr with h | ⟨b, _, hb, _, hd⟩
    · rw [h]; exact ((hI p0).mp hp0).2.2
    · exact ⟨b, hb, by rwa [dist_comm]⟩
  have hcl : ∀ p ∈ W, ∀ q ∈ A, s p q ≠ 0 → q ∈ W := by
    intro p hp q hq hs
    obtain ⟨hpA, hr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hq, hr.tail ⟨hpA, hq, ((h1 p hpA q hq).mp hs).1⟩⟩
  have e1 : ∑ p ∈ W, ∑ q ∈ W, s p q * ⟪p, p - q⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have h := congrArg (fun x => ⟪p, x⟫_ℝ) (h2 p (hWI p hp))
    simp only [inner_sum, inner_smul_right, inner_zero_right] at h
    rw [← h]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hqW => ?_
    have : s p q = 0 := by by_contra hs; exact hqW (hcl p hp q hq hs)
    rw [this, zero_mul]
  have e2 : ∑ p ∈ W, ∑ q ∈ W, s p q * ⟪q, q - p⟫_ℝ = 0 := by
    rw [Finset.sum_comm, ← e1]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [(h0 q p).2]
  have e3 : ∑ p ∈ W, ∑ q ∈ W, s p q * ‖p - q‖ ^ 2 = 0 := by
    rw [← add_zero (0 : ℝ)]
    nth_rw 1 [← e1]
    rw [← e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_add, ← real_inner_self_eq_norm_sq, inner_sub_left]
    congr 1
    rw [← neg_sub p q, inner_neg_right]
    ring
  obtain ⟨hA, hnV, q, hq, hd⟩ := (hI p0).mp hp0
  have hs : s p0 q ≠ 0 := (h1 p0 hA q hq).mpr ⟨hd, Or.inl hnV⟩
  have hW0 : p0 ∈ W := Finset.mem_filter.mpr ⟨hA, .refl⟩
  have hnn : ∀ p q, 0 ≤ s p q * ‖p - q‖ ^ 2 := fun p q => mul_nonneg (h0 p q).1 (sq_nonneg _)
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => Finset.sum_nonneg fun q _ => hnn p q).mp
    e3 p0 hW0
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn p0 q).mp h q (hcl p0 hW0 q hq hs)
  rw [← dist_eq_norm, hd] at h'
  exact hs (by simpa using h')
structure Sit (A V I C : Finset ℝ²) : Prop where
  hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²)
  hI : ∀ x, x ∈ I ↔ x ∈ A ∧ x ∉ V ∧ ∃ q ∈ A, dist x q = 1
  hC : ∀ x, x ∈ C ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = 1
  sep : Sep A
  two_le : 2 ≤ diam (A : Set ℝ²)
  ne : V.Nonempty
  deg : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card
  napeti : ∃ s : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ s p q ∧ s p q = s q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0 ↔ dist p q = 1 ∧ (p ∉ V ∨ q ∉ V)) ∧
    ∀ p ∈ I, ∑ q ∈ A, s p q • (p - q) = 0
variable {A V I C : Finset ℝ²}
theorem Sit.sepC (h : Sit A V I C) : Sep C :=
  fun p hp q hq => h.sep p ((h.hC p).mp hp).1 q ((h.hC q).mp hq).1
theorem Sit.mem_darts (h : Sit A V I C) (z : ℝ² × ℝ²) :
    z ∈ contactDarts C ↔ z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 = 1 := by
  obtain ⟨p, q⟩ := z
  rw [H1Planar.mem_contactDarts, h.hC, h.hC]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a.1, b.1, c⟩,
    fun ⟨a, b, c⟩ => ⟨⟨a, q, b, c⟩, ⟨b, p, a, by rwa [dist_comm]⟩, c⟩⟩
theorem Sit.VC (h : Sit A V I C) (v : ℝ²) (hv : v ∈ V) : v ∈ C := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le two_pos (h.deg v hv))
  obtain ⟨hu, hd⟩ := Finset.mem_filter.mp hu
  exact (h.hC v).mpr ⟨((h.hV v).mp hv).1, u, ((h.hV u).mp hu).1, hd⟩
theorem Sit.connected (h : Sit A V I C) : GraphConnected C (contactDarts C) := by
  obtain ⟨-, c, -, -, himg, hstep⟩ := rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg
  have hcV : ∀ n < V.card, c n ∈ V := fun n hn => by
    have := Finset.mem_image_of_mem c (Finset.mem_range.mpr hn)
    rwa [himg] at this
  have sym : ∀ x y, Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) x y →
      Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hab ih =>
      rw [h.mem_darts] at hab
      exact .head ((h.mem_darts _).mpr ⟨hab.2.1, hab.1, by rw [dist_comm]; exact hab.2.2⟩) ih
  have hcr : ∀ n < V.card, Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) (c 0) (c n) := by
    intro n
    induction n with
    | zero => exact fun _ => .refl
    | succ n ih =>
      intro hn
      refine (ih (by omega)).tail ((h.mem_darts _).mpr ⟨?_, ?_, (hstep n).1⟩)
      · exact ((h.hV _).mp (hcV n (by omega))).1
      · exact ((h.hV _).mp (hcV _ hn)).1
  have hVr : ∀ v ∈ V, Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) (c 0) v := by
    intro v hv
    rw [← himg] at hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    exact hcr n (Finset.mem_range.mp hn)
  have hall : ∀ x ∈ C, Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) x (c 0) := by
    intro x hx
    by_cases hxV : x ∈ V
    · exact sym _ _ (hVr x hxV)
    · obtain ⟨s, h0, h1, h2⟩ := h.napeti
      have hx' := (h.hC x).mp hx
      obtain ⟨v, hv, hr⟩ := reach_V A V I h.hI s h0 h1 h2 x ((h.hI x).mpr ⟨hx'.1, hxV, hx'.2⟩)
      exact (Relation.ReflTransGen.mono (fun a b hab => (h.mem_darts (a, b)).mpr hab) _ _ hr).trans (sym _ _ (hVr v hv))
  exact fun u hu v hv => (hall u hu).trans (sym _ _ (hall v hv))
theorem Sit.card_C (h : Sit A V I C) : C.card = V.card + I.card := by
  classical
  have hd : Disjoint V I := Finset.disjoint_left.mpr fun x hx hi => ((h.hI x).mp hi).2.1 hx
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext x
  rw [Finset.mem_union, h.hI]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · by_cases hxV : x ∈ V
    · exact .inl hxV
    · have := (h.hC x).mp hx
      exact .inr ⟨this.1, hxV, this.2⟩
  · rcases hx with hx | hx
    · exact h.VC x hx
    · exact (h.hC x).mpr ⟨hx.1, hx.2.2⟩
section Uhly
variable {E : Finset (ℝ² × ℝ²)} (hE : NonCrossing C E)
noncomputable def uhel (d : {z // z ∈ E}) : ℝ :=
  dartGap d.1 (CombMap.sigma (NonCrossing.toCombMap hE) d).1
theorem uhel_pos (d : {z // z ∈ E}) : 0 < uhel hE d := (dartGap_bounds _ _).1
end Uhly
theorem souradnice {p q : ℝ²} (h : dist p q = 1) :
    q 0 - p 0 = cos (dartArg (p, q)) ∧ q 1 - p 1 = sin (dartArg (p, q)) := by
  have hn : ‖asComplex (q - p)‖ = 1 := by rw [asComplex_norm, ← dist_eq_norm, dist_comm, h]
  have hc := Complex.norm_mul_cos_arg (asComplex (q - p))
  have hs := Complex.norm_mul_sin_arg (asComplex (q - p))
  rw [hn, one_mul] at hc hs
  exact ⟨hc.symm, hs.symm⟩
theorem cos_gap (a b : ℝ² × ℝ²) : cos (dartGap a b) = cos (dartArg b - dartArg a) ∧
    sin (dartGap a b) = sin (dartArg b - dartArg a) := by
  unfold dartGap
  split_ifs <;> simp
section Sten
variable (hsep : Sep C)
  (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
noncomputable abbrev uh (d : {z // z ∈ contactDarts C}) : ℝ :=
  uhel (H1Planar.contactDarts_nonCrossing hsep) d
end Sten
end Most
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Most
variable {C : Finset ℝ²}
theorem kosoctverec (hsep : Sep C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {a b c d : ℝ²} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C) (h1 : dist a b = 1)
    (h2 : dist b c = 1) (h3 : dist c d = 1) (h4 : dist d a = 1) (hac : a ≠ c) (hbd : b ≠ d) :
    d - c = -(b - a) ∧ |⟪b - a, c - b⟫_ℝ| < 1 / 2 := by
  have far : ∀ {p q r : ℝ²}, p ∈ C → q ∈ C → r ∈ C → dist p q = 1 → dist q r = 1 → p ≠ r →
      1 < dist p r ^ 2 := by
    intro p q r hp hq hr e1 e2 hne
    have := lt_of_le_of_ne (hsep p hp r hr hne) fun h => htri ⟨p, hp, q, hq, r, hr, e1, e2, h.symm⟩
    nlinarith
  have f1 := far ha hb hc h1 h2 hac
  have f2 := far hb hc hd h2 h3 hbd
  have sq : ∀ p q : ℝ², dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    intro p q
    rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have g1 := sq a b; have g2 := sq b c; have g3 := sq c d; have g4 := sq d a
  rw [h1] at g1; rw [h2] at g2; rw [h3] at g3; rw [h4] at g4
  rw [sq] at f1 f2
  have o1 : (b 0 + d 0 - a 0 - c 0) * (c 0 - a 0) + (b 1 + d 1 - a 1 - c 1) * (c 1 - a 1) = 0 := by
    linear_combination -(g1 - g2 - g3 + g4) / 2
  have o2 : (b 0 + d 0 - a 0 - c 0) * (d 0 - b 0) + (b 1 + d 1 - a 1 - c 1) * (d 1 - b 1) = 0 := by
    linear_combination (g1 + g2 - g3 - g4) / 2
  have o3 : (c 0 - a 0) * (d 0 - b 0) + (c 1 - a 1) * (d 1 - b 1) = 0 := by
    linear_combination (g1 - g2 + g3 - g4) / 2
  have D : (c 0 - a 0) * (d 1 - b 1) - (c 1 - a 1) * (d 0 - b 0) ≠ 0 := by
    intro h0
    have : ((a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2) * ((b 0 - d 0) ^ 2 + (b 1 - d 1) ^ 2) = 0 := by
      linear_combination ((c 0 - a 0) * (d 0 - b 0) + (c 1 - a 1) * (d 1 - b 1)) * o3 +
        ((c 0 - a 0) * (d 1 - b 1) - (c 1 - a 1) * (d 0 - b 0)) * h0
    nlinarith
  have w0 : b 0 + d 0 - a 0 - c 0 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right D
    linear_combination (d 1 - b 1) * o1 - (c 1 - a 1) * o2
  have w1 : b 1 + d 1 - a 1 - c 1 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right D
    linear_combination (c 0 - a 0) * o2 - (d 0 - b 0) * o1
  constructor
  · ext i; fin_cases i <;> simp <;> linarith
  · rw [Pasy.ic, abs_lt]
    simp only [PiLp.sub_apply]
    have e0 : d 0 = a 0 + c 0 - b 0 := by linarith
    have e1 : d 1 = a 1 + c 1 - b 1 := by linarith
    rw [e0, e1] at f2
    constructor <;> nlinarith
theorem orbita4 {α : Type*} [Fintype α] (f : Equiv.Perm α) (x : α) (h : (orbitOf f x).card = 4) :
    f (f (f (f x))) = x ∧
      ∀ y, f.SameCycle x y → y = x ∨ y = f x ∨ y = f (f x) ∨ x = f y := by
  classical
  have hx : f x ≠ x := by
    intro hf
    have : orbitOf f x ⊆ {x} := fun y hy => by
      rw [H1Planar.mem_orbitOf_iff] at hy
      exact Finset.mem_singleton.mpr (hy.eq_of_left hf).symm
    have := Finset.card_le_card this
    rw [h, Finset.card_singleton] at this
    omega
  have hs : (f.cycleOf x).support.card = 4 := by
    rw [← h]
    refine congrArg _ (Finset.ext fun y => ?_)
    rw [Equiv.Perm.mem_support_cycleOf_iff' hx, H1Planar.mem_orbitOf_iff]
  have h4 : f (f (f (f x))) = x := by
    have := Equiv.Perm.pow_mod_card_support_cycleOf_self_apply f 4 x
    rw [hs] at this
    exact this.symm
  refine ⟨h4, fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hy.exists_pow_eq_of_mem_support (Equiv.Perm.mem_support.mpr hx)
  rw [hs] at hi
  interval_cases i
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr h4.symm))]
section Mapa
variable (hsep : Sep C)
def vek (d : {z // z ∈ contactDarts C}) : ℝ² := d.1.2 - d.1.1
def A3h (O : Finset {z // z ∈ contactDarts C}) : Prop :=
  ∀ d, CombMap.sigma (mapa C hsep) d ∉ O → uh hsep d ≤ π
def Kosy (O : Finset {z // z ∈ contactDarts C}) (d : {z // z ∈ contactDarts C}) : Prop :=
  d ∉ O ∧ (orbitOf (CombMap.phi (mapa C hsep)) d).card = 4
theorem phi1 (d : {z // z ∈ contactDarts C}) : (CombMap.phi (mapa C hsep) d).1.1 = d.1.2 :=
  CombMap.sigma_fst (mapa C hsep) (CombMap.alpha (mapa C hsep) d)
theorem vek_alpha (d : {z // z ∈ contactDarts C}) :
    vek (CombMap.alpha (mapa C hsep) d) = -vek d := (neg_sub _ _).symm
variable {hsep} {O : Finset {z // z ∈ contactDarts C}}
theorem phi_mem (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (d : {z // z ∈ contactDarts C}) :
    CombMap.phi (mapa C hsep) d ∈ O ↔ d ∈ O := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hO
  rw [H1Planar.mem_orbitOf_iff, H1Planar.mem_orbitOf_iff, Equiv.Perm.sameCycle_apply_right]
theorem phi4 {d : {z // z ∈ contactDarts C}}
    (h : (orbitOf (CombMap.phi (mapa C hsep)) d).card = 4) :
    CombMap.phi (mapa C hsep) (CombMap.phi (mapa C hsep) (CombMap.phi (mapa C hsep)
      (CombMap.phi (mapa C hsep) d))) = d := (orbita4 _ d h).1
theorem sousedni {x y : {z // z ∈ contactDarts C}}
    (h : (orbitOf (CombMap.phi (mapa C hsep)) x).card = 4)
    (hxy : (CombMap.phi (mapa C hsep)).SameCycle x y) :
    y = x ∨ y = CombMap.phi (mapa C hsep) x ∨
      y = CombMap.phi (mapa C hsep) (CombMap.phi (mapa C hsep) x) ∨
      x = CombMap.phi (mapa C hsep) y := (orbita4 _ x h).2 y hxy
theorem A4 (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
    {d : {z // z ∈ contactDarts C}} (hd : Kosy hsep O d) :
    vek (CombMap.phi (mapa C hsep) (CombMap.phi (mapa C hsep) d)) = -vek d ∧
      |⟪vek d, vek (CombMap.phi (mapa C hsep) d)⟫_ℝ| < 1 / 2 ∧
      det2 (vek d) (vek (CombMap.phi (mapa C hsep) d)) < 0 := by
  have roh : ∀ x, x ∉ O → uh hsep (CombMap.alpha (mapa C hsep) x) ≤ π := fun x hx =>
    h3 _ (fun h => hx ((phi_mem hO x).mp h))
  have ruz : ∀ x, x ∉ O → x.1.1 ≠ (CombMap.phi (mapa C hsep) x).1.2 := by
    intro x hx h
    have e : CombMap.phi (mapa C hsep) x = CombMap.alpha (mapa C hsep) x :=
      Subtype.ext (Prod.ext (phi1 hsep x) h.symm)
    have r := roh x hx
    change dartGap (CombMap.alpha (mapa C hsep) x).1 (CombMap.phi (mapa C hsep) x).1 ≤ π at r
    rw [e] at r
    simp only [dartGap, le_refl, if_true, sub_self, zero_add] at r
    linarith [pi_pos]
  have h4 := phi4 hd.2
  have ne1 := ruz d hd.1
  have ne2 := ruz _ (fun h => hd.1 ((phi_mem hO d).mp h))
  have r1 := roh d hd.1
  change dartGap (CombMap.alpha (mapa C hsep) d).1 (CombMap.phi (mapa C hsep) d).1 ≤ π at r1
  have p1 := phi1 hsep d
  set d1 := CombMap.phi (mapa C hsep) d
  have p2 := phi1 hsep d1
  set d2 := CombMap.phi (mapa C hsep) d1
  have p3 := phi1 hsep d2
  set d3 := CombMap.phi (mapa C hsep) d2
  have p4 := phi1 hsep d3
  rw [h4] at p4
  obtain ⟨m0, m1, e0⟩ := H1Planar.mem_contactDarts.mp d.2
  obtain ⟨-, m2, e1⟩ := H1Planar.mem_contactDarts.mp d1.2
  obtain ⟨-, m3, e2⟩ := H1Planar.mem_contactDarts.mp d2.2
  obtain ⟨-, -, e3⟩ := H1Planar.mem_contactDarts.mp d3.2
  rw [p1] at e1 ne2
  rw [p2] at e2
  rw [p3, ← p4] at e3
  obtain ⟨k1, k2⟩ := kosoctverec hsep htri m0 m1 m2 m3 e0 e1 e2 e3 ne1 ne2
  have v1 : vek d1 = d1.1.2 - d.1.2 := by rw [vek, p1]
  have v2 : vek d2 = d2.1.2 - d1.1.2 := by rw [vek, p2]
  refine ⟨by rw [v2]; exact k1, by rw [v1]; exact k2, ?_⟩
  have t1 : (CombMap.alpha (mapa C hsep) d).1 = (d.1.2, d.1.1) := rfl
  have t2 : d1.1 = (d.1.2, d1.1.2) := Prod.ext p1 rfl
  have hs := sin_nonneg_of_nonneg_of_le_pi (dartGap_bounds _ _).1.le r1
  rw [(cos_gap _ _).2, sin_sub, t1, t2] at hs
  obtain ⟨a1, a2⟩ := souradnice ((dist_comm _ _).trans e0)
  obtain ⟨b1, b2⟩ := souradnice e1
  rw [← a1, ← a2, ← b1, ← b2] at hs
  rw [v1]
  have n1 := (Pasy.nc (d.1.2 - d.1.1)).mp (by rw [← dist_eq_norm, dist_comm]; exact e0)
  have n2 := (Pasy.nc (d1.1.2 - d.1.2)).mp (by rw [← dist_eq_norm, dist_comm]; exact e1)
  rw [Pasy.ic] at k2
  have k3 := sq_lt_sq' (abs_lt.mp k2).1 (abs_lt.mp k2).2
  simp only [vek, det2, PiLp.sub_apply] at *
  refine lt_of_le_of_ne (by linarith) fun h0 => ?_
  nlinarith
noncomputable def tau (hsep : Sep C) (d : {z // z ∈ contactDarts C}) : {z // z ∈ contactDarts C} :=
  CombMap.phi (mapa C hsep) (CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) d))
def Pas (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (d : {z // z ∈ contactDarts C})
    (k : ℕ) : Prop :=
  ∀ i < k, Kosy hsep O (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] d))
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
include htri hO h3
theorem krok_tau {t : {z // z ∈ contactDarts C}}
    (h : Kosy hsep O (CombMap.alpha (mapa C hsep) t)) :
    vek (tau hsep t) = vek t ∧ (tau hsep t).1.2 - t.1.2 =
      vek (CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) t)) := by
  have a := (A4 htri hO h3 h).1
  rw [vek_alpha, neg_neg] at a
  refine ⟨a, ?_⟩
  have p1 := phi1 hsep (CombMap.alpha (mapa C hsep) t)
  have p2 := phi1 hsep (CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) t))
  have q1 : (CombMap.alpha (mapa C hsep) t).1.2 = t.1.1 := rfl
  have e : (tau hsep t).1.2 = (tau hsep t).1.1 + vek (tau hsep t) := by simp [vek]
  rw [e]
  unfold tau
  rw [a, p2]
  simp only [vek, p1, q1]
  abel
variable {d d' : {z // z ∈ contactDarts C}} {k k' : ℕ}
theorem vek_tau (h : Pas hsep O d k) {i : ℕ} (hi : i ≤ k) : vek ((tau hsep)^[i] d) = vek d := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', (krok_tau htri hO h3 (h i (by omega))).1, ih (by omega)]
theorem jePas (h : Pas hsep O d k) :
    Pasy.JePas (fun i => ((tau hsep)^[i] d).1.2) (-vek d) !₂[-(vek d 1), vek d 0] k := by
  have n1 : vek d 0 ^ 2 + vek d 1 ^ 2 = 1 := (Pasy.nc _).mp (by
    rw [vek, ← dist_eq_norm, dist_comm]; exact (H1Planar.mem_contactDarts.mp d.2).2.2)
  have key : ∀ i < k, ((tau hsep)^[i + 1] d).1.2 - ((tau hsep)^[i] d).1.2 =
      vek (CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] d))) := by
    intro i hi
    rw [Function.iterate_succ_apply', (krok_tau htri hO h3 (h i hi)).2]
  have a4 : ∀ i < k, _ := fun i hi => (A4 htri hO h3 (h i hi)).2
  refine ⟨?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [norm_neg, Pasy.nc]; exact n1
  · rw [Pasy.nc]; simp; linarith
  · rw [Pasy.ic]; simp; ring
  · rw [key i hi, vek, ← dist_eq_norm, dist_comm]
    exact (H1Planar.mem_contactDarts.mp (Subtype.property _)).2.2
  · have := (a4 i hi).1
    rwa [vek_alpha, vek_tau htri hO h3 h hi.le, real_inner_comm, ← key i hi] at this
  · have := (a4 i hi).2
    rw [vek_alpha, vek_tau htri hO h3 h hi.le, ← key i hi] at this
    rw [Pasy.ic]
    simp [det2] at this ⊢
    linarith
theorem pas_delka (h : Pas hsep O d k) : (k : ℝ) ≤ 2 * diam (C : Set ℝ²) / √3 :=
  (jePas htri hO h3 h).pocet_le (dist_le_diam_of_mem C.finite_toSet.isBounded
    (H1Planar.mem_contactDarts.mp (Subtype.property _)).2.1
    (H1Planar.mem_contactDarts.mp (Subtype.property _)).2.1)
end Mapa
end Most
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha NonCrossing
  NonCrossing.toCombMap contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {C : Finset ℝ²} {hsep : Sep C} {O : Finset {z // z ∈ contactDarts C}}
def Konec (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (d : {z // z ∈ contactDarts C}) :
    Prop := ¬ Kosy hsep O d
theorem Sit.konec_iff {A V I : Finset ℝ²} (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (d : {z // z ∈ contactDarts C}) :
    Konec h.sepC O d ↔ d ∈ O ∨ 5 ≤ (orbitOf (CombMap.phi (mapa C h.sepC)) d).card := by
  have h3 := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have hc := h.card_C
  have h4 := H1Planar.contact_face_card_ge_four (mapa C h.sepC) (by omega) h.connected htri
    ((H1Planar.mem_orbitsOf_iff _).mpr ⟨d, rfl⟩)
  unfold Konec Kosy
  by_cases hd : d ∈ O
  · simp [hd]
  · simp only [hd, not_false_eq_true, true_and, false_or]
    omega
noncomputable def pocetK (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C})
    (d : {z // z ∈ contactDarts C}) : ℕ :=
  sInf {k | Konec hsep O (CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d))}
noncomputable def druhy (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C})
    (d : {z // z ∈ contactDarts C}) : {z // z ∈ contactDarts C} :=
  CombMap.alpha (mapa C hsep) ((tau hsep)^[pocetK hsep O d] d)
theorem pas_pocetK (d : {z // z ∈ contactDarts C}) : Pas hsep O d (pocetK hsep O d) :=
  fun _ hi => not_not.mp (Nat.notMem_of_lt_sInf hi)
theorem druhy_unique {d : {z // z ∈ contactDarts C}} {k : ℕ} (h : Pas hsep O d k)
    (hk : Konec hsep O (CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d))) :
    pocetK hsep O d = k ∧ druhy hsep O d = CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d) := by
  have e : pocetK hsep O d = k := by
    refine le_antisymm (Nat.sInf_le hk) (not_lt.mp fun hlt => ?_)
    exact Nat.sInf_mem (s := {k | Konec hsep O (CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d))})
      ⟨k, hk⟩ (h _ hlt)
  exact ⟨e, by rw [druhy, e]⟩
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
include htri hO h3
theorem druhy_konec (d : {z // z ∈ contactDarts C}) : Konec hsep O (druhy hsep O d) := by
  refine Nat.sInf_mem (s := {k | Konec hsep O (CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d))}) ?_
  by_contra hno
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * diam (C : Set ℝ²) / √3)
  exact absurd (pas_delka htri hO h3 (d := d) (k := k) fun i _ =>
    not_not.mp fun hi => hno ⟨i, hi⟩) (not_le.mpr hk)
theorem vek_druhy (d : {z // z ∈ contactDarts C}) : vek (druhy hsep O d) = -vek d := by
  rw [druhy, vek_alpha, vek_tau htri hO h3 (pas_pocetK d) le_rfl]
theorem druhy_ne (d : {z // z ∈ contactDarts C}) : druhy hsep O d ≠ d := by
  intro h
  have h1 := vek_druhy htri hO h3 d
  rw [h, eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h1
  have h2 := (H1Planar.mem_contactDarts.mp d.2).2.2
  rw [dist_comm, dist_eq_norm, show d.1.2 - d.1.1 = 0 from h1.resolve_left two_ne_zero,
    norm_zero] at h2
  norm_num at h2
omit htri hO h3 in
theorem zpet {d : {z // z ∈ contactDarts C}} {k : ℕ} (h : Pas hsep O d k) {j : ℕ} (hj : j ≤ k) :
    (tau hsep)^[j] (CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d)) =
      CombMap.alpha (mapa C hsep) ((tau hsep)^[k - j] d) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), show k - j = (k - (j + 1)) + 1 by omega,
      Function.iterate_succ_apply']
    exact phi4 (h (k - (j + 1)) (by omega)).2
omit htri h3 in
theorem druhy_druhy {d : {z // z ∈ contactDarts C}} (hd : Konec hsep O d) :
    druhy hsep O (druhy hsep O d) = d ∧ pocetK hsep O (druhy hsep O d) = pocetK hsep O d := by
  have hp := pas_pocetK (hsep := hsep) (O := O) d
  set k := pocetK hsep O d with hk
  have hz := fun {j : ℕ} (hj : j ≤ k) => zpet hp hj
  have e : druhy hsep O d = CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d) := rfl
  have hP : Pas hsep O (druhy hsep O d) k := by
    intro j hj
    rw [e, hz hj.le]
    change Kosy hsep O ((tau hsep)^[k - j] d)
    rw [show k - j = (k - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
    obtain ⟨a, b⟩ := hp (k - (j + 1)) (by omega)
    refine ⟨fun h => a ((phi_mem hO _).mp ((phi_mem hO _).mp h)), ?_⟩
    rw [← b]
    refine congrArg _ ((H1Planar.orbitOf_eq_iff _).mpr ?_)
    exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.sameCycle_apply_left.mpr .rfl)
  have hend : CombMap.alpha (mapa C hsep) ((tau hsep)^[k] (druhy hsep O d)) = d := by
    rw [e, hz le_rfl, Nat.sub_self]; rfl
  obtain ⟨a, b⟩ := druhy_unique hP (by rw [hend]; exact hd)
  exact ⟨b.trans hend, a⟩
end Most
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds dartGap_lt_pi_iff_det dartArg_eq_of_gap_eq
  CombMap.phi_two_ne det2 asComplex asComplex_norm
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²}
def Vnejsi (V : Finset ℝ²) (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) : Prop :=
  O ∈ orbitsOf (CombMap.phi (mapa C hsep)) ∧ O.image (fun d => d.1.1) = V ∧
    ∀ d ∈ O, d.1.2 ∈ V ∧ ∀ x ∈ C, x ≠ d.1.1 → x ≠ d.1.2 → 0 < det2 (d.1.2 - d.1.1) (x - d.1.1)
theorem ne_dart (d : {z // z ∈ contactDarts C}) : d.1.1 ≠ d.1.2 := by
  intro h
  have := (H1Planar.mem_contactDarts.mp d.2).2.2
  rw [h, dist_self] at this
  exact zero_ne_one this
theorem Vnejsi.card (hsep : Sep C) {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V hsep O) :
    O.card = V.card := by
  classical
  obtain ⟨-, hV, hl⟩ := hO
  rw [← hV]
  refine (Finset.card_image_of_injOn fun d hd e he hde => ?_).symm
  have hde : d.1.1 = e.1.1 := hde
  by_contra hne
  have h2 : d.1.2 ≠ e.1.2 := fun h => hne (Subtype.ext (Prod.ext hde h))
  have nd := ne_dart d
  have ne := ne_dart e
  have a := (hl d hd).2 e.1.2 (H1Planar.mem_contactDarts.mp e.2).2.1 (hde ▸ ne.symm) h2.symm
  have b := (hl e he).2 d.1.2 (H1Planar.mem_contactDarts.mp d.2).2.1 (hde ▸ nd.symm) h2
  rw [hde] at a
  rw [H1Planar.det2_skew] at a
  linarith
theorem dartArg_mem (z : ℝ² × ℝ²) : -π < dartArg z ∧ dartArg z ≤ π :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
theorem dist_gap {p q r : ℝ²} (hq : dist p q = 1) (hr : dist p r = 1) :
    dist q r ^ 2 = 2 - 2 * cos (dartGap (p, q) (p, r)) := by
  obtain ⟨a, b⟩ := souradnice hq
  obtain ⟨c, d⟩ := souradnice hr
  have h1 := sin_sq_add_cos_sq (dartArg (p, q))
  have h2 := sin_sq_add_cos_sq (dartArg (p, r))
  rw [(cos_gap _ _).1, cos_sub, EuclideanSpace.dist_eq,
    sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]
  rw [← a, ← b] at *
  rw [← c, ← d] at *
  linear_combination h1 + h2
theorem det_gap {p q r : ℝ²} (hq : dist p q = 1) (hr : dist p r = 1) :
    det2 (q - p) (r - p) = sin (dartGap (p, q) (p, r)) := by
  obtain ⟨a, b⟩ := souradnice hq
  obtain ⟨c, d⟩ := souradnice hr
  rw [(cos_gap _ _).2, sin_sub, ← a, ← b, ← c, ← d]
  simp only [det2, PiLp.sub_apply]
  ring
theorem dart_rep {d : {z // z ∈ contactDarts C}} {p : ℝ²} (h : d.1.1 = p) : d.1 = (p, d.1.2) :=
  Prod.ext h rfl
theorem A3_dolni (hsep : Sep C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (d : {z // z ∈ contactDarts C}) : π / 3 < uh hsep d := by
  by_contra! hle
  let e := CombMap.sigma (mapa C hsep) d
  have he : e.1.1 = d.1.1 := CombMap.sigma_fst _ d
  obtain ⟨d1, d2, dd⟩ := H1Planar.mem_contactDarts.mp d.2
  obtain ⟨-, e2, de⟩ := H1Planar.mem_contactDarts.mp e.2
  rw [he] at de
  have hu : uh hsep d = dartGap (d.1.1, d.1.2) (d.1.1, e.1.2) := by
    change dartGap d.1 e.1 = _
    rw [← dart_rep he]
  have hg := dist_gap dd de
  rw [← hu] at hg
  have hpos : 0 < uh hsep d := uhel_pos _ d
  have hc : 1 / 2 ≤ cos (uh hsep d) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith [pi_pos]) hle
  by_cases hne : d.1.2 = e.1.2
  · have hgap : uh hsep d = 2 * π := by
      rw [hu, ← hne]; simp [dartGap]
    linarith [pi_pos]
  · have h1 := hsep _ d2 _ e2 hne
    have h2 : dist d.1.2 e.1.2 = 1 := by nlinarith
    exact htri ⟨_, d1, _, d2, _, e2, dd, h2, de⟩
end Most
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds dartGap_lt_pi_iff_det dartArg_eq_of_gap_eq
  CombMap.phi_two_ne det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²}
theorem A3_horni_I (h : Sit A V I C) (d : {z // z ∈ contactDarts C}) (hd : d.1.1 ∉ V) :
    uh h.sepC d ≤ π := by
  by_contra! hgt
  obtain ⟨s, h0, h1, h2⟩ := h.napeti
  obtain ⟨hpA, hqA, hpq⟩ := (h.mem_darts _).mp d.2
  have hNC := H1Planar.contactDarts_nonCrossing h.sepC
  have hpI : d.1.1 ∈ I := (h.hI _).mpr ⟨hpA, hd, _, hqA, hpq⟩
  have key : ∀ r ∈ A, dist d.1.1 r = 1 → r ≠ d.1.2 → det2 (d.1.2 - d.1.1) (r - d.1.1) < 0 := by
    intro r hr hpr hne
    have hm := H1Planar.NonCrossing.sigma_minimizes_dartGap hNC d
      ⟨(d.1.1, r), (h.mem_darts _).mpr ⟨hpA, hr, hpr⟩⟩ rfl
    have hm : uh h.sepC d ≤ dartGap (d.1.1, d.1.2) (d.1.1, r) := hm
    have hb := (dartGap_bounds (d.1.1, d.1.2) (d.1.1, r)).2
    have hlt : dartGap (d.1.1, d.1.2) (d.1.1, r) < 2 * π := by
      refine lt_of_le_of_ne hb fun he => hne ?_
      have ha : dartArg (d.1.1, r) = dartArg (d.1.1, d.1.2) := by
        refine dartArg_eq_of_gap_eq (a := (d.1.1, d.1.2)) ?_
        rw [he]; simp [dartGap]
      exact H1Planar.NonCrossing.dartArg_inj hNC ((h.mem_darts _).mpr ⟨hpA, hr, hpr⟩) d.2 ha
    rw [det_gap hpq hpr, ← sin_sub_two_pi]
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have hdet : ∑ r ∈ A, s d.1.1 r * det2 (d.1.2 - d.1.1) (r - d.1.1) = 0 := by
    have h3 := h2 _ hpI
    have e0 := congrArg (fun x : ℝ² => x 0) h3
    have e1 := congrArg (fun x : ℝ² => x 1) h3
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      PiLp.zero_apply] at e0 e1
    have e : ∀ r, s d.1.1 r * det2 (d.1.2 - d.1.1) (r - d.1.1) =
        (d.1.2 1 - d.1.1 1) * (s d.1.1 r * (d.1.1 0 - r 0)) -
          (d.1.2 0 - d.1.1 0) * (s d.1.1 r * (d.1.1 1 - r 1)) := by
      intro r; simp only [det2, PiLp.sub_apply]; ring
    rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, e0, e1]
    ring
  have hle : ∀ r ∈ A, s d.1.1 r * det2 (d.1.2 - d.1.1) (r - d.1.1) ≤ 0 := by
    intro r hr
    by_cases hs : s d.1.1 r = 0
    · simp [hs]
    by_cases hne : r = d.1.2
    · rw [hne, H1Planar.det2_self, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (h0 _ _).1 (key r hr ((h1 _ hpA r hr).mp hs).1 hne).le
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hdet
  have honly : ∀ r ∈ A, r ≠ d.1.2 → s d.1.1 r = 0 := by
    intro r hr hne
    by_contra hs
    rcases mul_eq_zero.mp (hz r hr) with h' | h'
    · exact hs h'
    · exact (key r hr ((h1 _ hpA r hr).mp hs).1 hne).ne h'
  have h3 := h2 _ hpI
  rw [Finset.sum_eq_single_of_mem _ hqA fun r hr hne => by rw [honly r hr hne, zero_smul]] at h3
  rcases smul_eq_zero.mp h3 with h' | h'
  · exact (h1 _ hpA _ hqA).mpr ⟨hpq, Or.inl hd⟩ h'
  · exact ne_dart d (sub_eq_zero.mp h')
theorem A3_horni_V (hsep : Sep C) {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V hsep O)
    (d : {z // z ∈ contactDarts C}) (hd : d.1.1 ∈ V)
    (hσ : CombMap.sigma (mapa C hsep) d ∉ O) : uh hsep d < π := by
  classical
  have hNC := H1Planar.contactDarts_nonCrossing hsep
  rw [← hO.2.1] at hd
  obtain ⟨x, hxO, hx⟩ := Finset.mem_image.mp hd
  have hx : x.1.1 = d.1.1 := hx
  have hl := (hO.2.2 x hxO).2
  let e := CombMap.sigma (mapa C hsep) d
  have he : e.1.1 = d.1.1 := CombMap.sigma_fst _ d
  have hex : e ≠ x := fun h => hσ (show e ∈ O by rw [h]; exact hxO)
  have gap : ∀ y : {z // z ∈ contactDarts C}, y.1.1 = d.1.1 → y ≠ x → dartGap x.1 y.1 < π := by
    intro y hy hyx
    refine (dartGap_lt_pi_iff_det x.1 y.1 (ne_dart x) (ne_dart y)).mpr ?_
    rw [hy, ← hx]
    refine hl _ (H1Planar.mem_contactDarts.mp y.2).2.1 ?_ fun h => hyx ?_
    · rw [hx, ← hy]; exact (ne_dart y).symm
    · exact Subtype.ext (Prod.ext (hy.trans hx.symm) h)
  change dartGap d.1 e.1 < π
  by_cases hdx : d = x
  · rw [hdx]; exact gap e he hex
  have g1 := gap d rfl hdx
  have g2 := gap e he hex
  have g3 : dartGap d.1 e.1 ≤ dartGap d.1 x.1 :=
    H1Planar.NonCrossing.sigma_minimizes_dartGap hNC d x hx
  have b1 := dartGap_bounds x.1 d.1
  have b2 := dartGap_bounds x.1 e.1
  have m1 := dartArg_mem x.1
  have m2 := dartArg_mem d.1
  have m3 := dartArg_mem e.1
  unfold dartGap at *
  split_ifs at * <;> linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, b1.1, b1.2, b2.1, b2.2]
theorem A3 (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (d : {z // z ∈ contactDarts C}) (hσ : CombMap.sigma (mapa C h.sepC) d ∉ O) :
    π / 3 < uh h.sepC d ∧ uh h.sepC d ≤ π := by
  refine ⟨A3_dolni h.sepC htri d, ?_⟩
  by_cases hd : d.1.1 ∈ V
  · exact (A3_horni_V h.sepC hO d hd hσ).le
  · exact A3_horni_I h d hd
end Most
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma NonCrossing
  NonCrossing.toCombMap contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Most
variable {C : Finset ℝ²} {hsep : Sep C} {O : Finset {z // z ∈ contactDarts C}}
theorem Sit.a3h {A V I : Finset ℝ²} (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hO : Vnejsi V h.sepC O) : A3h h.sepC O := fun d hd => (A3 h htri hO d hd).2
def obal (hsep : Sep C) (e : {z // z ∈ contactDarts C}) : Set ℝ² :=
  convexHull ℝ {p | ∃ g, (CombMap.phi (mapa C hsep)).SameCycle e g ∧ g.1.1 = p}
theorem norma_vek (d : {z // z ∈ contactDarts C}) : ‖vek d‖ = 1 := by
  rw [vek, ← dist_eq_norm, dist_comm]; exact (H1Planar.mem_contactDarts.mp d.2).2.2
theorem tau_inj : Function.Injective (tau hsep) := fun _ _ h =>
  (CombMap.alpha (mapa C hsep)).injective ((CombMap.phi (mapa C hsep)).injective
    ((CombMap.phi (mapa C hsep)).injective h))
section
variable (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep)))
include hO
theorem kosy_tau {t : {z // z ∈ contactDarts C}}
    (h : Kosy hsep O (CombMap.alpha (mapa C hsep) t)) : Kosy hsep O (tau hsep t) := by
  refine ⟨fun h' => h.1 ((phi_mem hO _).mp ((phi_mem hO _).mp h')), ?_⟩
  rw [← h.2]
  refine congrArg _ ((H1Planar.orbitOf_eq_iff _).mpr ?_)
  exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.sameCycle_apply_left.mpr .rfl)
theorem stejna_hrana {d d' : {z // z ∈ contactDarts C}} (hd : Konec hsep O d)
    (hd' : Konec hsep O d') {j j' : ℕ} (hj : j ≤ pocetK hsep O d) (hj' : j' ≤ pocetK hsep O d')
    (e : (tau hsep)^[j] d = (tau hsep)^[j'] d') : d = d' := by
  wlog hle : j ≤ j' generalizing d d' j j'
  · exact (this hd' hd hj' hj e.symm (by omega)).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Function.iterate_add_apply] at e
  have e' := tau_inj.iterate j e
  cases m with
  | zero => exact e'
  | succ m =>
    rw [Function.iterate_succ_apply'] at e'
    exact absurd (e' ▸ kosy_tau hO (pas_pocetK d' m (by omega))) hd
end
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
include htri hO h3
theorem opacna_hrana {d d' : {z // z ∈ contactDarts C}} (hd : Konec hsep O d)
    (hd' : Konec hsep O d') {j j' : ℕ} (hj : j ≤ pocetK hsep O d) (hj' : j' ≤ pocetK hsep O d')
    (e : CombMap.alpha (mapa C hsep) ((tau hsep)^[j] d) = (tau hsep)^[j'] d') :
    d' = druhy hsep O d := by
  have z := zpet (pas_pocetK (hsep := hsep) (O := O) d) (Nat.sub_le (pocetK hsep O d) j)
  rw [Nat.sub_sub_self hj, e] at z
  exact (stejna_hrana hO (druhy_konec htri hO h3 d) hd'
    (by rw [(druhy_druhy hO hd).2]; omega) hj' z).symm
end Most
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma NonCrossing
  NonCrossing.toCombMap contactDarts dartArg det2 asComplex asComplex_norm GraphConnected
  CombMap.cornerIndex CombMap.faceTurn CombMap.cornerExcess CombMap.sum_cornerExcess
  NonCrossing.cornerExcess_eq_gap
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²} {hsep : Sep C} {O f : Finset {z // z ∈ contactDarts C}}
def nor (d : {z // z ∈ contactDarts C}) : ℝ² := !₂[-(vek d 1), vek d 0]
theorem inner_nor (d : {z // z ∈ contactDarts C}) (x : ℝ²) : ⟪x, nor d⟫_ℝ = det2 (vek d) x := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [nor, det2]; ring
theorem norma_nor (d : {z // z ∈ contactDarts C}) : ‖nor d‖ = 1 := by
  have h := norma_vek d
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h ⊢
  rw [← h]; simp [nor, add_comm]
theorem Sit.cyklus (h : Sit A V I C) (hO : Vnejsi V h.sepC O) :
    ∃ (m : ℕ) (_ : NeZero m) (d : Fin m → {z // z ∈ contactDarts C}), Function.Injective d ∧
      (∀ i, (d (finRotate m i)).1.1 = (d i).1.2) ∧
      (∀ i, (d i).1.1 ≠ (d (finRotate m i)).1.2) ∧
      (∀ i, ∀ x ∈ C, x ≠ (d i).1.1 → x ≠ (d i).1.2 →
        0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1)) ∧
      (∀ i, d i ∈ O) ∧
      ∀ i, ∀ x ∈ A, x ≠ (d i).1.1 → x ≠ (d i).1.2 → 0 < ⟪x - (d i).1.1, nor (d i)⟫_ℝ := by
  obtain ⟨h3, c, hper, hinj, himg, hstep⟩ := rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg
  have hmod : ∀ n, c (n % V.card) = c n := fun n => Function.Periodic.map_mod_nat hper n
  have hcV : ∀ n, c n ∈ V := fun n => by
    have := Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt n (show 0 < V.card by omega)))
    rwa [himg, hmod] at this
  have hVA : ∀ x ∈ V, x ∈ A := fun x hx => ((h.hV x).mp hx).1
  let d : Fin V.card → {z // z ∈ contactDarts C} := fun i =>
    ⟨(c i, c (i + 1)), (h.mem_darts _).mpr ⟨hVA _ (hcV _), hVA _ (hcV _), (hstep i).1⟩⟩
  have hrot : ∀ i : Fin V.card, ((finRotate V.card i : Fin V.card) : ℕ) = (i + 1) % V.card := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k, V.card = k + 1 := ⟨V.card - 1, by omega⟩
    revert i; rw [hk]; intro i
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hs : ∀ i, ∀ x ∈ C, x ≠ (d i).1.1 → x ≠ (d i).1.2 →
      0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1) := fun i x hx h1 h2 =>
    (hstep i).2 x ((h.hC x).mp hx).1 h1 h2
  refine ⟨V.card, ⟨by omega⟩, d, fun i j e => ?_, fun i => ?_, fun i he => ?_, hs, fun i => ?_,
    fun i x hx h1 h2 => by rw [inner_nor]; exact (hstep i).2 x hx h1 h2⟩
  · exact Fin.ext (hinj _ i.2 _ j.2 (congrArg (fun z => z.1.1) e))
  · change c _ = c _; rw [hrot, hmod]
  · change c i = c (_ + 1) at he
    have hi := i.2
    rw [hrot, ← hmod (_ + 1), Nat.mod_add_mod] at he
    have := hinj _ hi _ (Nat.mod_lt _ (by omega)) he
    rcases lt_or_ge (i.1 + 1 + 1) V.card with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at this; omega
    · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at this; omega
  · have : (d i).1.1 ∈ O.image fun d => d.1.1 := hO.2.1 ▸ hcV i
    obtain ⟨e, he, h1⟩ := Finset.mem_image.mp this
    by_cases h2 : e.1.2 = (d i).1.2
    · rwa [show d i = e from Subtype.ext (Prod.ext h1.symm h2.symm)]
    exfalso
    have me := H1Planar.mem_contactDarts.mp e.2
    have md := H1Planar.mem_contactDarts.mp (d i).2
    have ne : ∀ g : {z // z ∈ contactDarts C}, g.1.2 ≠ g.1.1 := fun g hg => by
      have := (H1Planar.mem_contactDarts.mp g.2).2.2
      rw [hg, dist_self] at this; norm_num at this
    have p1 := hs i e.1.2 me.2.1 (fun hh => ne e (hh.trans h1.symm)) h2
    have p2 := (hO.2.2 e he).2 (d i).1.2 md.2.1 (fun hh => ne (d i) (hh.trans h1))
      (Ne.symm h2)
    rw [h1, H1Planar.det2_skew] at p2
    linarith
theorem Sit.obeh (h : Sit A V I C) (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) :
    CombMap.faceTurn (mapa C h.sepC) f = -1 := by
  obtain ⟨m, _, d, -, h1, h2, h3, h4, -⟩ := h.cyklus hO
  have hc := h.card_C
  have hv := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have := H1Planar.L3Two.turns_of_supporting_cycle (H1Planar.contactDarts_nonCrossing h.sepC)
    (by omega) h.connected d h1 h2 h3 0 f hf
  rw [this, if_neg]
  intro e
  obtain ⟨x, hx⟩ := (H1Planar.mem_orbitsOf_iff _).mp hO.1
  have hd := h4 0
  rw [← hx, H1Planar.mem_orbitOf_iff] at hd
  exact hne (e.trans (((H1Planar.orbitOf_eq_iff _).mpr hd).symm.trans hx))
theorem castecne {T : ℕ → ℝ} {l : ℕ} (hT : Monotone T) (h0 : 0 ≤ T 0) (h1 : T l ≤ 2 * π)
    (hs : ∑ i ∈ Finset.range l, sin (T i) = 0) {j : ℕ} (hj : j ≤ l) :
    0 ≤ ∑ i ∈ Finset.range j, sin (T i) := by
  by_cases h : T j ≤ π
  · exact Finset.sum_nonneg fun i hi => sin_nonneg_of_nonneg_of_le_pi (h0.trans (hT (Nat.zero_le _)))
      ((hT (Finset.mem_range.mp hi).le).trans h)
  · rw [← Finset.sum_range_add_sum_Ico _ hj] at hs
    have : ∑ i ∈ Finset.Ico j l, sin (T i) ≤ 0 := Finset.sum_nonpos fun i hi => by
      obtain ⟨a, b⟩ := Finset.mem_Ico.mp hi
      have h2 := hT a
      have h3 := hT b.le
      have := sin_nonneg_of_nonneg_of_le_pi (x := T i - π) (by linarith) (by linarith)
      rw [sin_sub_pi] at this; linarith
    linarith
theorem vek_arg (d : {z // z ∈ contactDarts C}) :
    vek d 0 = cos (dartArg d.1) ∧ vek d 1 = sin (dartArg d.1) := by
  have n : ‖asComplex (d.1.2 - d.1.1)‖ = 1 := (asComplex_norm _).trans (norma_vek d)
  have a := Complex.norm_mul_cos_arg (asComplex (d.1.2 - d.1.1))
  have b := Complex.norm_mul_sin_arg (asComplex (d.1.2 - d.1.1))
  rw [n, one_mul] at a b
  exact ⟨a.symm, b.symm⟩
theorem det_vek (d e : {z // z ∈ contactDarts C}) :
    det2 (vek d) (vek e) = sin (dartArg e.1 - dartArg d.1) := by
  rw [det2, (vek_arg d).1, (vek_arg d).2, (vek_arg e).1, (vek_arg e).2, sin_sub]; ring
theorem Sit.konvexni (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hO : Vnejsi V h.sepC O) (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O)
    {d e : {z // z ∈ contactDarts C}} (hd : d ∈ f) (he : e ∈ f) :
    det2 (vek d) (e.1.1 - d.1.1) ≤ 0 := by
  classical
  have h3 := h.a3h htri hO
  have ht := h.obeh hO hf hne
  set M := mapa C h.sepC with hM
  obtain ⟨per, vse⟩ := H1Planar.L3Two.face_period hf hd
  let g : ℕ → {z // z ∈ contactDarts C} := fun i => (CombMap.phi M)^[i] d
  have gs : ∀ i, g (i + 1) = CombMap.phi M (g i) := fun i => Function.iterate_succ_apply' ..
  have gl : g f.card = d := by rw [← per]; exact Function.iterate_minimalPeriod
  have hfim : (Finset.range f.card).image g = f := by
    refine (Finset.eq_of_subset_of_card_le (fun b hb => ?_)
      (Finset.card_image_le.trans (Finset.card_range _).le)).symm
    obtain ⟨n, hn, rfl⟩ := vse b hb
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)
  have hgi : Set.InjOn g (Finset.range f.card) :=
    Finset.card_image_iff.mp (by rw [hfim, Finset.card_range])
  have gf : ∀ i, g i ∈ f := by
    intro i
    obtain ⟨x, hx⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
    rw [← hx, H1Planar.mem_orbitOf_iff] at hd ⊢
    exact hd.trans ⟨i, by rw [zpow_natCast]; exact Equiv.Perm.iterate_eq_pow _ i ▸ rfl⟩
  have nO : ∀ i, g i ∉ O := by
    intro i hi
    obtain ⟨x, hx⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
    obtain ⟨y, hy⟩ := (H1Planar.mem_orbitsOf_iff _).mp hO.1
    have a := gf i
    rw [← hx, H1Planar.mem_orbitOf_iff] at a
    rw [← hy, H1Planar.mem_orbitOf_iff] at hi
    exact hne (hx.symm.trans (((H1Planar.orbitOf_eq_iff _).mpr (a.trans hi.symm)).trans hy))
  let X : ℕ → ℝ := fun i => CombMap.cornerExcess M (g i)
  let T : ℕ → ℝ := fun n => -∑ i ∈ Finset.range n, X i
  have hX : ∀ i, X i ≤ 0 := fun i => by
    have a := h3 (CombMap.alpha M (g i)) fun hh => nO i ((phi_mem hO.1 (g i)).mp hh)
    have b := NonCrossing.cornerExcess_eq_gap (H1Planar.contactDarts_nonCrossing h.sepC) (g i)
    change X i = uh h.sepC (CombMap.alpha M (g i)) - π at b
    linarith
  have hTm : Monotone T := monotone_nat_of_le_succ fun n => by
    simp only [T, Finset.sum_range_succ]; linarith [hX n]
  have hTl : T f.card = 2 * π := by
    have s := CombMap.sum_cornerExcess M hf
    rw [ht, ← hfim, Finset.sum_image hgi] at s
    simp only [T, X]; rw [s]; push_cast; ring
  have harg : ∀ i, ∃ n : ℤ, dartArg (g i).1 - dartArg d.1 = -T i + n * (2 * π) := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp [g, T]⟩
    | succ i ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n - CombMap.cornerIndex M (g i), ?_⟩
      have : X i = 2 * π * (CombMap.cornerIndex M (g i) : ℝ) +
        (dartArg (CombMap.phi M (g i)).1 - dartArg (g i).1) := rfl
      rw [← gs] at this
      simp only [T, Finset.sum_range_succ] at hn ⊢
      push_cast; linarith
  have hdet : ∀ i, det2 (vek d) (vek (g i)) = -sin (T i) := by
    intro i
    obtain ⟨n, hn⟩ := harg i
    rw [det_vek, hn, sin_add_int_mul_two_pi, sin_neg]
  have hsum : ∀ j, det2 (vek d) ((g j).1.1 - d.1.1) = -∑ i ∈ Finset.range j, sin (T i) := by
    intro j
    induction j with
    | zero => simp [g, det2]
    | succ j ih =>
      have p : (g (j + 1)).1.1 = (g j).1.2 := by rw [gs]; exact phi1 h.sepC (g j)
      rw [Finset.sum_range_succ, neg_add, ← ih, ← hdet, p]
      simp only [det2, vek, PiLp.sub_apply]; ring
  have h0 : ∑ i ∈ Finset.range f.card, sin (T i) = 0 := by
    have := hsum f.card
    rw [gl, sub_self] at this
    simp only [det2, PiLp.zero_apply, mul_zero, sub_zero] at this
    linarith
  obtain ⟨n, hn, rfl⟩ := vse e he
  have := castecne hTm (by simp [T]) hTl.le h0 hn.le
  have e' := hsum n
  change det2 (vek d) ((g n).1.1 - d.1.1) ≤ 0
  linarith
theorem polorovina (a : ℝ²) (u : ℝ²) : Convex ℝ {x : ℝ² | ⟪x - a, u⟫_ℝ ≤ 0} := by
  have : {x : ℝ² | ⟪x - a, u⟫_ℝ ≤ 0} = {x : ℝ² | ⟪u, x⟫_ℝ ≤ ⟪u, a⟫_ℝ} := by
    ext x; simp [inner_sub_left, real_inner_comm]
  rw [this]
  exact convex_halfSpace_le (innerₛₗ ℝ u).isLinear _
theorem Sit.nor_stena (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hO : Vnejsi V h.sepC O) {d : {z // z ∈ contactDarts C}} (hd : d ∉ O) {x : ℝ²}
    (hx : x ∈ obal h.sepC d) : ⟪x - d.1.1, nor d⟫_ℝ ≤ 0 := by
  refine convexHull_min ?_ (polorovina _ _) hx
  rintro _ ⟨e, he, rfl⟩
  have hdf : d ∈ orbitOf (CombMap.phi (mapa C h.sepC)) d := (H1Planar.mem_orbitOf_iff _).mpr .rfl
  rw [mem_ofPred_eq, inner_nor]
  exact h.konvexni htri hO ((H1Planar.mem_orbitsOf_iff _).mpr ⟨d, rfl⟩)
    (fun e => hd (e ▸ hdf)) hdf ((H1Planar.mem_orbitOf_iff _).mpr he)
theorem Sit.nor_rafek (h : Sit A V I C) (hO : Vnejsi V h.sepC O)
    {d : {z // z ∈ contactDarts C}} (hd : d ∈ O) {x : ℝ²} (hx : x ∈ convexHull ℝ (C : Set ℝ²)) :
    0 ≤ ⟪x - d.1.1, nor d⟫_ℝ := by
  have : x ∈ {x : ℝ² | ⟪x - d.1.1, -nor d⟫_ℝ ≤ 0} := by
    refine convexHull_min (fun y hy => ?_) (polorovina _ _) hx
    rw [mem_ofPred_eq, inner_neg_right, inner_nor, neg_nonpos]
    by_cases h1 : y = d.1.1
    · simp [h1, det2]
    by_cases h2 : y = d.1.2
    · rw [h2]; exact (H1Planar.det2_self (vek d)).ge
    exact ((hO.2.2 d hd).2 y hy h1 h2).le
  rwa [mem_ofPred_eq, inner_neg_right, neg_nonpos] at this
end Most
end
section
open Set Metric EuclideanGeometry Real Filter
open scoped InnerProductSpace Topology
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma NonCrossing
  NonCrossing.toCombMap contactDarts det2 asComplex asComplex_norm GraphConnected
  dartArgument edgeArgument CombMap.cornerExcess NonCrossing.mem_V
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²} {hsep : Sep C} {O f g : Finset {z // z ∈ contactDarts C}}
def St (f : Finset {z // z ∈ contactDarts C}) : Set ℝ² := {x | ∀ d ∈ f, ⟪x - d.1.1, nor d⟫_ℝ < 0}
def Uvnitr (O : Finset {z // z ∈ contactDarts C}) : Set ℝ² :=
  {x | ∀ d ∈ O, 0 < ⟪x - d.1.1, nor d⟫_ℝ}
def Mimo (C : Finset ℝ²) (x : ℝ²) : Prop := ∀ e ∈ contactDarts C, x ∉ segment ℝ e.1 e.2
noncomputable def W (x : ℝ²) (f : Finset {z // z ∈ contactDarts C}) : ℝ :=
  ∑ e ∈ f, dartArgument (asComplex x) e.1
theorem st_open (f : Finset {z // z ∈ contactDarts C}) : IsOpen (St f) := by
  have : St f = ⋂ d ∈ f, {x | ⟪x - d.1.1, nor d⟫_ℝ < 0} := by ext; simp [St]
  rw [this]
  exact isOpen_biInter_finset fun d _ => isOpen_lt (by fun_prop) continuous_const
theorem uvnitr_open (O : Finset {z // z ∈ contactDarts C}) : IsOpen (Uvnitr O) := by
  have : Uvnitr O = ⋂ d ∈ O, {x | 0 < ⟪x - d.1.1, nor d⟫_ℝ} := by ext; simp [Uvnitr]
  rw [this]
  exact isOpen_biInter_finset fun d _ => isOpen_lt continuous_const (by fun_prop)
theorem mimo_open (C : Finset ℝ²) : IsOpen {x | Mimo C x} := by
  have : {x | Mimo C x} = ⋂ e ∈ contactDarts C, (segment ℝ e.1 e.2)ᶜ := by ext; simp [Mimo]
  rw [this]
  exact isOpen_biInter_finset fun e _ => by
    rw [isOpen_compl_iff, ← closure_openSegment]; exact isClosed_closure
theorem ostre {U : Set ℝ²} (hU : IsOpen U) {a n x : ℝ²} (hn : ‖n‖ = 1) (hx : x ∈ U)
    (h : ∀ y ∈ U, ⟪y - a, n⟫_ℝ ≤ 0) : ⟪x - a, n⟫_ℝ < 0 := by
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp hU x hx
  have := h (x + (ε / 2) • n) (hb (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, Real.norm_eq_abs,
      abs_of_pos (by linarith)]; linarith))
  rw [show x + (ε / 2) • n - a = x - a + (ε / 2) • n by abel, inner_add_left, inner_smul_left,
    real_inner_self_eq_norm_sq, hn] at this
  simp only [conj_trivial] at this
  linarith
theorem mimo_primky (L : Finset (ℝ² × ℝ)) (hL : ∀ l ∈ L, l.1 ≠ 0) :
    Dense {x : ℝ² | ∀ l ∈ L, ⟪x, l.1⟫_ℝ ≠ l.2} := by
  have : {x : ℝ² | ∀ l ∈ L, ⟪x, l.1⟫_ℝ ≠ l.2} = ⋂ l ∈ (L : Set (ℝ² × ℝ)), {x | ⟪x, l.1⟫_ℝ ≠ l.2} := by
    ext; simp
  rw [this]
  refine dense_biInter_of_isOpen (fun l _ => isOpen_ne_fun (by fun_prop) continuous_const)
    L.countable_toSet fun l hl => ?_
  have h0 : 0 < ‖l.1‖ := norm_pos_iff.mpr (hL l hl)
  refine Metric.dense_iff.mpr fun x r hr => ?_
  by_cases hx : ⟪x, l.1⟫_ℝ = l.2
  · refine ⟨x + (r / (2 * ‖l.1‖)) • l.1, ?_, fun h => ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      field_simp; linarith
    · have h' : ⟪x + (r / (2 * ‖l.1‖)) • l.1, l.1⟫_ℝ = l.2 := h
      rw [inner_add_left, hx, inner_smul_left, real_inner_self_eq_norm_sq] at h'
      have : 0 < r / (2 * ‖l.1‖) * ‖l.1‖ ^ 2 := by positivity
      simp only [conj_trivial] at h'
      linarith
  · exact ⟨x, mem_ball_self hr, hx⟩
theorem orbita (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}}
    (hd : d ∈ f) : orbitOf (CombMap.phi (mapa C hsep)) d = f := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  exact ((H1Planar.orbitOf_eq_iff _).mpr ((H1Planar.mem_orbitOf_iff _).mp hd)).symm
theorem neprazdna (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) : ∃ d, d ∈ f := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  exact ⟨x, (H1Planar.mem_orbitOf_iff _).mpr .rfl⟩
theorem jina_stena (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep)))
    (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (hne : f ≠ O) {d : {z // z ∈ contactDarts C}}
    (hd : d ∈ f) : d ∉ O := fun h => hne ((orbita hf hd).symm.trans (orbita hO h))
theorem W_lokalne (hsep : Sep C) {x : ℝ²} (hx : Mimo C x) {U : Set ℝ²} (hU : IsOpen U)
    (hxU : x ∈ U) : ∃ ε > 0, ball x ε ⊆ U ∧ ∀ y ∈ ball x ε, Mimo C y ∧
      ∀ f ∈ orbitsOf (CombMap.phi (mapa C hsep)), W y f = W x f := by
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp (hU.inter (mimo_open C)) x ⟨hxU, hx⟩
  refine ⟨ε, he, fun y hy => (hb hy).1, fun y hy => ⟨(hb hy).2, fun f hf => ?_⟩⟩
  exact H1Planar.L3Two.geometric_dartArgument_eq_of_isPreconnected (mapa C hsep) hf
    (convex_ball x ε).isPreconnected (fun p hp a _ => (hb hp).2 _ a.2) hy (mem_ball_self he)
theorem W_obal {d : {z // z ∈ contactDarts C}} {x : ℝ²}
    (h : W x (orbitOf (CombMap.phi (mapa C hsep)) d) ≠ 0) : x ∈ obal hsep d := by
  have lin : IsLinearMap ℝ asComplex :=
    ⟨fun a b => by apply Complex.ext <;> simp [asComplex],
      fun c a => by apply Complex.ext <;> simp [asComplex]⟩
  have inj : Function.Injective asComplex := fun a b e => by
    ext i; fin_cases i
    · exact congrArg Complex.re e
    · exact congrArg Complex.im e
  by_contra hx
  refine h (H1Planar.L3Two.sum_edgeArgument_eq_zero_of_not_mem_convexHull
    (CombMap.phi (mapa C hsep)) (fun a => asComplex a.1.1) (fun a => asComplex a.1.2)
    (fun a => congrArg asComplex (phi1 hsep a)) ((H1Planar.mem_orbitsOf_iff _).mpr ⟨d, rfl⟩)
    fun hh => hx ?_)
  have e : (fun a : {z // z ∈ contactDarts C} => asComplex a.1.1) ''
      (orbitOf (CombMap.phi (mapa C hsep)) d : Set _) =
      asComplex '' {p | ∃ g, (CombMap.phi (mapa C hsep)).SameCycle d g ∧ g.1.1 = p} := by
    ext z; constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, (H1Planar.mem_orbitOf_iff _).mp ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, (H1Planar.mem_orbitOf_iff _).mpr ha, rfl⟩
  rw [e, ← lin.image_convexHull] at hh
  obtain ⟨y, hy, hxy⟩ := hh
  exact inj hxy ▸ hy
theorem W_neg (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {x : ℝ²} (hx : x ∈ St f) :
    W x f < 0 := by
  refine Finset.sum_neg (fun e he => ?_) (neprazdna hf)
  have h := hx e he
  rw [inner_nor] at h
  change edgeArgument (asComplex e.1.1) (asComplex e.1.2) (asComplex x) < 0
  have hn : asComplex e.1.1 ≠ asComplex x := fun hh => by
    have h0 : x 0 = e.1.1 0 := (congrArg Complex.re hh).symm
    have h1 : x 1 = e.1.1 1 := (congrArg Complex.im hh).symm
    simp [det2, h0, h1] at h
  change Complex.arg _ < 0
  rw [Complex.arg_neg_iff, H1Planar.L3Two.dartRatio_im]
  refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.mpr (sub_ne_zero.mpr hn))
  simpa [det2, vek, asComplex] using h
theorem primka_tyce {u v : ℝ²} (h : u ≠ v) {x : ℝ²} (hx : x ∈ segment ℝ u v) :
    !₂[-((v - u) 1), (v - u) 0] ≠ (0 : ℝ²) ∧
      ⟪x, !₂[-((v - u) 1), (v - u) 0]⟫_ℝ = ⟪u, !₂[-((v - u) 1), (v - u) 0]⟫_ℝ := by
  constructor
  · intro e
    have e0 := congrArg (fun z : ℝ² => z 0) e
    have e1 := congrArg (fun z : ℝ² => z 1) e
    simp at e0 e1
    exact h (by ext i; fin_cases i <;> simp <;> linarith)
  · have := H1Planar.L3Two.det_zero_on_segment hx
    simp only [PiLp.inner_apply, Fin.sum_univ_two]
    simp [det2] at this ⊢
    linarith
theorem Sit.jedina (h : Sit A V I C) (hO : Vnejsi V h.sepC O) {x : ℝ²} (hx : x ∈ Uvnitr O)
    (hm : Mimo C x) : ∃ f ∈ orbitsOf (CombMap.phi (mapa C h.sepC)), f ≠ O ∧ W x f = -(2 * π) ∧
      ∀ g ∈ orbitsOf (CombMap.phi (mapa C h.sepC)), g ≠ O → g ≠ f → W x g = 0 := by
  classical
  have hE := H1Planar.contactDarts_nonCrossing h.sepC
  obtain ⟨m, _, d, inj, h1, h2, h3, h4, -⟩ := h.cyklus hO
  obtain ⟨T, hT, hGT, hmax⟩ := H1Planar.NonCrossing.exists_maximal_extension hE
  obtain ⟨ε, he, hU, hloc⟩ := W_lokalne h.sepC hm (uvnitr_open O) hx
  let L : Finset (ℝ² × ℝ) :=
    T.image (fun z => (!₂[-((z.2 - z.1) 1), (z.2 - z.1) 0],
      ⟪z.1, !₂[-((z.2 - z.1) 1), (z.2 - z.1) 0]⟫_ℝ)) ∪
    Finset.univ.image fun i => (!₂[0, 1], (d i).1.1 1)
  have hL : ∀ l ∈ L, l.1 ≠ 0 := by
    intro l hl
    rcases Finset.mem_union.mp hl with hl | hl <;> obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hl
    · exact (primka_tyce (NonCrossing.mem_V hT z hz).2.2 (left_mem_segment ℝ _ _)).1
    · intro e; simpa using congrArg (fun z : ℝ² => z 1) e
  obtain ⟨q, hqL, hq⟩ := (mimo_primky L hL).inter_open_nonempty _ isOpen_ball ⟨x, mem_ball_self he⟩ |>.imp
    fun _ h => And.symm h
  have hqT : ∀ z ∈ T, asComplex q ∉ segment ℝ (asComplex z.1) (asComplex z.2) := fun z hz hh =>
    hqL _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
      (primka_tyce (NonCrossing.mem_V hT z hz).2.2 ((H1Planar.L3Two.asComplex_mem_segments _ _ _).1.mp hh)).2
  have hqg : ∀ i, (d i).1.1 1 ≠ q 1 := fun i hh =>
    hqL _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hh])
  have hin : ∀ i, 0 < det2 ((d i).1.2 - (d i).1.1) (q - (d i).1.1) := fun i => by
    have := hU hq (d i) (h4 i)
    rwa [inner_nor] at this
  have hc := h.card_C
  have hv := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have out := H1Planar.L3Two.exterior_dartArgument_eq_two_pi_of_supporting_cycle hE d inj h1 h2 h3
    q hin hqg 0
  have pos := (H1Planar.L3Two.exterior_orbit_of_supporting_cycle hT
    (fun i => ⟨(d i).1, hGT (d i).2⟩) h1 h2 h3 0).2 0
  obtain ⟨F, ⟨hF, hW, hz⟩, -⟩ := H1Planar.L3Two.existsUnique_negative_orbit_of_maximal_extension hE
    (by omega) h.connected (d 0) (asComplex q) hT hGT hmax hqT pos out
  have ho : orbitOf (CombMap.phi (mapa C h.sepC)) (d 0) = O := orbita hO.1 (h4 0)
  obtain ⟨hne, hF⟩ := Finset.mem_erase.mp hF
  refine ⟨F, hF, fun e => hne (e.trans ho.symm), ?_, fun g hg hgO hgF => ?_⟩
  · rw [← (hloc q hq).2 F hF]; exact hW
  · rw [← (hloc q hq).2 g hg]
    exact hz g (Finset.mem_erase.mpr ⟨fun e => hgO (e.trans ho), hg⟩) hgF
theorem st_obal (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}}
    (hd : d ∈ f) : St f ⊆ obal hsep d := fun x hx =>
  W_obal (by rw [orbita hf hd]; exact (W_neg hf hx).ne)
theorem Sit.st_uvnitr (h : Sit A V I C) (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) : St f ⊆ Uvnitr O := by
  intro x hx d hd
  obtain ⟨e, he⟩ := neprazdna hf
  have := ostre (st_open f) (a := d.1.1) (n := -nor d) (by rw [norm_neg, norma_nor]) hx
    fun y hy => by
      rw [inner_neg_right, neg_nonpos]
      refine h.nor_rafek hO hd (convexHull_mono ?_ (st_obal hf he hy))
      rintro _ ⟨g, _, rfl⟩
      exact (H1Planar.mem_contactDarts.mp g.2).1
  rwa [inner_neg_right, neg_lt_zero] at this
theorem Sit.st_mimo (h : Sit A V I C) (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) {x : ℝ²} (hx : x ∈ St f) :
    Mimo C x := by
  intro e he hxe
  rw [← closure_openSegment] at hxe
  obtain ⟨y, hy, hye⟩ := mem_closure_iff.mp hxe _ (st_open f) hx
  let b : {z // z ∈ contactDarts C} := ⟨e, he⟩
  have hb0 : ⟪y - b.1.1, nor b⟫_ℝ = 0 := by
    rw [inner_nor]; exact H1Planar.L3Two.det_zero_on_segment (openSegment_subset_segment _ _ _ hye)
  have hbO : b ∉ O := fun hh => (h.st_uvnitr hO hf hy b hh).ne' hb0
  obtain ⟨m, _, d, -, h1, h2, h3, h4, -⟩ := h.cyklus hO
  let z : ℝ → ℝ² := fun t => y - t • nor b
  have hz : Continuous z := by fun_prop
  have hz0 : z 0 ∈ openSegment ℝ b.1.1 b.1.2 := by simpa [z] using hye
  have hr : ∀ t : ℝ, 0 < t → det2 (b.1.2 - b.1.1) (z t - b.1.1) < 0 := by
    intro t ht
    have : ⟪z t - b.1.1, nor b⟫_ℝ < 0 := by
      rw [show z t - b.1.1 = (y - b.1.1) - t • nor b by simp only [z]; abel, inner_sub_left, hb0,
        inner_smul_left, real_inner_self_eq_norm_sq, norma_nor]
      simpa using ht
    rwa [inner_nor] at this
  have hE := H1Planar.contactDarts_nonCrossing h.sepC
  have ev1 := H1Planar.L3Two.eventually_clear hE (u := b.1.1) (v := b.1.2) b.2 z hz hz0 hr
  have ev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ St f :=
    ((hz.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      ((st_open f).mem_nhds (by simpa [z] using hy))
  obtain ⟨L, hL, hLs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (ev1.and ev2)
  have hc := h.card_C
  have hv := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have neg := H1Planar.L3Two.right_orbit_negative hE (by omega) h.connected d h1 h2 h3 b
    (fun i hh => hbO (hh ▸ h4 i)) z hz hz0 hr hL fun t ht => (hLs ht).1
  have hzL := hLs (right_mem_Ioc.mpr hL)
  have hB : orbitOf (CombMap.phi (mapa C h.sepC)) b ∈ orbitsOf (CombMap.phi (mapa C h.sepC)) :=
    (H1Planar.mem_orbitsOf_iff _).mpr ⟨b, rfl⟩
  have hbB : b ∈ orbitOf (CombMap.phi (mapa C h.sepC)) b := (H1Planar.mem_orbitOf_iff _).mpr .rfl
  obtain ⟨F, _, _, _, hFz⟩ := h.jedina hO (h.st_uvnitr hO hf hzL.2) hzL.1
  have e1 : f = F := by
    by_contra hh; exact (W_neg hf hzL.2).ne (hFz f hf hne hh)
  have e2 : orbitOf (CombMap.phi (mapa C h.sepC)) b = F := by
    by_contra hh; exact neg.ne (hFz _ hB (fun e => hbO (e ▸ hbB)) hh)
  exact (hy b (e1.trans e2.symm ▸ hbB)).ne hb0
theorem Sit.st_disjunktni (h : Sit A V I C) (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hfO : f ≠ O)
    (hg : g ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hgO : g ≠ O) (hne : f ≠ g) :
    Disjoint (St f) (St g) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨F, _, _, _, hz⟩ := h.jedina hO (h.st_uvnitr hO hf hx) (h.st_mimo hO hf hfO hx)
  have e1 : f = F := by by_contra hh; exact (W_neg hf hx).ne (hz f hf hfO hh)
  have e2 : g = F := by by_contra hh; exact (W_neg hg hy).ne (hz g hg hgO hh)
  exact hne (e1.trans e2.symm)
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
include htri
theorem Sit.st_vnitrek (h : Sit A V I C) (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hfO : f ≠ O)
    {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) : St f = interior (obal h.sepC d) := by
  refine (interior_maximal (st_obal hf hd) (st_open f)).antisymm fun x hx e he => ?_
  refine ostre isOpen_interior (norma_nor e) hx fun y hy =>
    h.nor_stena htri hO (jina_stena hf hO.1 hfO he) ?_
  have hde : (CombMap.phi (mapa C h.sepC)).SameCycle d e := by
    rwa [← orbita hf hd, H1Planar.mem_orbitOf_iff] at he
  refine convexHull_mono ?_ (interior_subset hy)
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, hde.symm.trans hg, rfl⟩
end Most
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha NonCrossing
  NonCrossing.toCombMap contactDarts det2 GraphConnected
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²} {hsep : Sep C} {O f : Finset {z // z ∈ contactDarts C}}
  {d d' : {z // z ∈ contactDarts C}} {k k' : ℕ}
def osaPasu (hsep : Sep C) (d : {z // z ∈ contactDarts C}) (k : ℕ) : Set ℝ² :=
  Osy.Osa (fun i => ((tau hsep)^[i] d).1.2) (-vek d) k
section
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
include htri hO h3
theorem zacatek (h : Pas hsep O d k) {i : ℕ} (hi : i ≤ k) :
    ((tau hsep)^[i] d).1.2 + -vek d = ((tau hsep)^[i] d).1.1 := by
  rw [← vek_tau htri hO h3 h hi, vek]; abel
theorem pricky (h : Pas hsep O d k) :
    Osy.VA (C : Set ℝ²) (fun i => ((tau hsep)^[i] d).1.2) (-vek d) k := fun i hi => by
  have m := H1Planar.mem_contactDarts.mp ((tau hsep)^[i] d).2
  exact ⟨m.2.1, by rw [zacatek htri hO h3 h hi]; exact m.1⟩
theorem B7b (h : Pas hsep O d k) (h' : Pas hsep O d' k')
    (ruzne : ∀ i ≤ k, ∀ i' ≤ k', (tau hsep)^[i'] d' ≠ (tau hsep)^[i] d ∧
      (tau hsep)^[i'] d' ≠ CombMap.alpha (mapa C hsep) ((tau hsep)^[i] d))
    (hz : ¬ Disjoint (osaPasu hsep d k) (osaPasu hsep d' k')) :
    ∃ i < k, ∃ i' < k', Pasy.Spolecny (fun i => ((tau hsep)^[i] d).1.2) (-vek d)
      (fun i => ((tau hsep)^[i] d').1.2) (-vek d') i i' := by
  obtain ⟨z, hz, hz'⟩ := Set.not_disjoint_iff.mp hz
  refine (Osy.B7b (fun p hp q hq => hsep p hp q hq) (jePas htri hO h3 h) (pricky htri hO h3 h)
    (jePas htri hO h3 h') (pricky htri hO h3 h') hz hz').resolve_right ?_
  rintro ⟨j, hj, j', hj', ⟨r, x⟩ | ⟨r, x⟩⟩
  · refine (ruzne j hj j' hj').1 (Subtype.ext (Prod.ext ?_ x))
    rw [← zacatek htri hO h3 h' hj', ← zacatek htri hO h3 h hj, r]
    exact congrArg (· + _) x
  · refine (ruzne j hj j' hj').2 (Subtype.ext (Prod.ext ?_ ?_))
    · change _ = ((tau hsep)^[j] d).1.2
      rw [← zacatek htri hO h3 h' hj', r, neg_neg]
      change ((tau hsep)^[j'] d').1.2 = ((tau hsep)^[j] d).1.2 + -vek d at x
      rw [x]; abel
    · change _ = ((tau hsep)^[j] d).1.1
      rw [← zacatek htri hO h3 h hj]; exact x
theorem osa_st {t : {z // z ∈ contactDarts C}}
    (hk : Kosy hsep O (CombMap.alpha (mapa C hsep) t)) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    t.1.2 + (1 / 2 : ℝ) • (-vek t) + q • ((tau hsep t).1.2 - t.1.2) ∈
      St (orbitOf (CombMap.phi (mapa C hsep)) (CombMap.alpha (mapa C hsep) t)) := by
  obtain ⟨k1, k2⟩ := krok_tau htri hO h3 hk
  have hdet := (A4 htri hO h3 hk).2.2
  rw [vek_alpha] at hdet
  have hz : ∀ g : {z // z ∈ contactDarts C}, g.1.2 = g.1.1 + vek g := fun g => by rw [vek]; abel
  rw [k2]
  set u := vek (CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) t)) with hu
  have p2 : (tau hsep t).1.2 = t.1.2 + u := by rw [← k2]; abel
  have p1 : (tau hsep t).1.1 = t.1.1 + u := by
    have a := hz (tau hsep t)
    rw [p2, k1, hz t] at a
    linear_combination (norm := module) -a
  have p3 := phi1 hsep (tau hsep t)
  have p4 : vek (CombMap.phi (mapa C hsep) (tau hsep t)) = -u := by
    have a := phi1 hsep (CombMap.phi (mapa C hsep) (tau hsep t))
    rw [show CombMap.phi (mapa C hsep) (CombMap.phi (mapa C hsep) (tau hsep t)) =
      CombMap.alpha (mapa C hsep) t from phi4 hk.2] at a
    rw [vek, ← a, p3, p2]
    change t.1.2 - (t.1.2 + u) = -u
    abel
  have p0 := phi1 hsep (CombMap.alpha (mapa C hsep) t)
  change _ = t.1.1 at p0
  have b := hz t
  obtain ⟨q0, q1⟩ := hq
  intro g hg
  rw [inner_nor]
  simp only [det2, PiLp.neg_apply] at hdet
  rcases sousedni hk.2 ((H1Planar.mem_orbitOf_iff _).mp hg) with rfl | rfl | rfl | e
  · rw [vek_alpha]
    change det2 (-vek t) (_ - t.1.2) < 0
    simp only [det2, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · rw [← hu, p0, b]
    simp only [det2, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · change det2 (vek (tau hsep t)) (_ - (tau hsep t).1.1) < 0
    rw [k1, p1, b]
    simp only [det2, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · rw [show g = CombMap.phi (mapa C hsep) (tau hsep t) from
      (CombMap.phi (mapa C hsep)).injective (e.symm.trans (phi4 hk.2).symm), p4, p3, p2, b]
    simp only [det2, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
end
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
include htri
theorem Sit.F1 (h : Sit A V I C) (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) (h4 : f.card ≠ 4)
    (hP : Pas h.sepC O d k) : Disjoint (osaPasu h.sepC d k) (St f) := by
  have h3 := h.a3h htri hO
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨i, hi, q, hq, rfl⟩ hz
  have hm := h.st_mimo hO hf hne hz
  have pr : ∀ j ≤ k, ((tau h.sepC)^[j] d).1.2 + (1 / 2 : ℝ) • -vek d ∈
      segment ℝ ((tau h.sepC)^[j] d).1.1 ((tau h.sepC)^[j] d).1.2 := fun j hj => by
    rw [← zacatek htri hO.1 h3 hP hj]
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  unfold Osy.osa at hz hm
  rcases hq.1.eq_or_lt with rfl | q0
  · refine hm _ ((tau h.sepC)^[i] d).2 ?_
    convert pr i hi.le using 1; module
  rcases hq.2.eq_or_lt with rfl | q1
  · refine hm _ ((tau h.sepC)^[i + 1] d).2 ?_
    convert pr (i + 1) hi using 1; module
  have hk := hP i hi
  have hs := osa_st htri hO.1 h3 hk ⟨q0, q1⟩
  rw [vek_tau htri hO.1 h3 hP hi.le, ← Function.iterate_succ_apply' (tau h.sepC)] at hs
  set b := CombMap.alpha (mapa C h.sepC) ((tau h.sepC)^[i] d)
  have hb : orbitOf (CombMap.phi (mapa C h.sepC)) b ∈ orbitsOf (CombMap.phi (mapa C h.sepC)) :=
    (H1Planar.mem_orbitsOf_iff _).mpr ⟨b, rfl⟩
  have hbb : b ∈ orbitOf (CombMap.phi (mapa C h.sepC)) b := (H1Planar.mem_orbitOf_iff _).mpr .rfl
  exact Set.disjoint_left.mp (h.st_disjunktni hO hf hne hb (fun e => hk.1 (e ▸ hbb))
    fun e => h4 (e ▸ hk.2)) hz hs
end Most
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²}
theorem phi_ve_stene (hsep : Sep C) {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    CombMap.phi (mapa C hsep) d ∈ f := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  rw [H1Planar.mem_orbitOf_iff] at hd ⊢
  exact hd.trans ⟨1, by simp⟩
theorem notMem_O (hsep : Sep C) {f O : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep)))
    (hne : f ≠ O) {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) : d ∉ O := by
  intro hdO
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  obtain ⟨y, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hO
  rw [H1Planar.mem_orbitOf_iff] at hd hdO
  exact hne ((H1Planar.orbitOf_eq_iff _).mpr (hd.trans hdO.symm))
theorem A3_roh (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O)
    {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    π / 3 < uh h.sepC (CombMap.alpha (mapa C h.sepC) d) ∧
      uh h.sepC (CombMap.alpha (mapa C h.sepC) d) ≤ π :=
  A3 h htri hO _ (notMem_O h.sepC hf hO.1 hne (phi_ve_stene h.sepC hf hd))
theorem A5_ctyri (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {f : Finset {z // z ∈ contactDarts C}} (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) :
    4 ≤ f.card := by
  have h3 := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have hc := h.card_C
  exact H1Planar.contact_face_card_ge_four (mapa C h.sepC) (by omega) h.connected htri hf
end Most
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds det2
  CombMap.cornerIndex CombMap.faceTurn CombMap.cornerExcess CombMap.sum_cornerExcess
  NonCrossing.cornerExcess_eq_gap
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²}
theorem phi_fst (hsep : Sep C) (d : {z // z ∈ contactDarts C}) :
    (CombMap.phi (mapa C hsep) d).1.1 = d.1.2 :=
  CombMap.sigma_fst (mapa C hsep) (CombMap.alpha (mapa C hsep) d)
theorem Vnejsi.inj (hsep : Sep C) {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V hsep O)
    {d e : {z // z ∈ contactDarts C}} (hd : d ∈ O) (he : e ∈ O) (h : d.1.1 = e.1.1) : d = e := by
  classical
  have hc : (O.image fun d => d.1.1).card = O.card := by rw [hO.2.1, hO.card]
  exact Finset.card_image_iff.mp hc hd he h
theorem excess (hsep : Sep C) (d : {z // z ∈ contactDarts C}) :
    CombMap.cornerExcess (mapa C hsep) d = uh hsep (CombMap.alpha (mapa C hsep) d) - π :=
  NonCrossing.cornerExcess_eq_gap (H1Planar.contactDarts_nonCrossing hsep) d
theorem soucet_stran (hsep : Sep C) {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) (i : Fin 2) :
    ∑ d ∈ f, (d.1.2 i - d.1.1 i) = 0 := by
  have h : ∑ d ∈ f, (CombMap.phi (mapa C hsep) d).1.1 i = ∑ d ∈ f, d.1.1 i := by
    refine Finset.sum_equiv (CombMap.phi (mapa C hsep)) (fun d => ?_) fun _ _ => rfl
    obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
    simp only [H1Planar.mem_orbitOf_iff]
    exact Equiv.Perm.sameCycle_apply_right.symm
  rw [Finset.sum_sub_distrib, sub_eq_zero, ← h]
  exact Finset.sum_congr rfl fun d _ => by rw [phi_fst]
theorem primy_roh (hsep : Sep C) (d : {z // z ∈ contactDarts C})
    (h : uh hsep (CombMap.alpha (mapa C hsep) d) = π) (i : Fin 2) :
    let e := CombMap.phi (mapa C hsep) d
    e.1.2 i - e.1.1 i = d.1.2 i - d.1.1 i := by
  intro e
  have he : e.1.1 = d.1.2 := phi_fst hsep d
  have h1 := (H1Planar.mem_contactDarts.mp d.2).2.2
  have h2 := (H1Planar.mem_contactDarts.mp e.2).2.2
  rw [he] at h2 ⊢
  have h1' := (dist_comm _ _).trans h1
  have hu : uh hsep (CombMap.alpha (mapa C hsep) d) = dartGap (d.1.2, d.1.1) (d.1.2, e.1.2) := by
    change dartGap (d.1.2, d.1.1) e.1 = _
    rw [← dart_rep he]
  obtain ⟨c0, s0⟩ := souradnice h1'
  obtain ⟨c1, s1⟩ := souradnice h2
  rw [hu] at h
  have hc := (cos_gap (d.1.2, d.1.1) (d.1.2, e.1.2)).1
  have hs := (cos_gap (d.1.2, d.1.1) (d.1.2, e.1.2)).2
  rw [h, cos_pi, cos_sub] at hc
  rw [h, sin_pi, sin_sub] at hs
  have n0 := sin_sq_add_cos_sq (dartArg (d.1.2, d.1.1))
  have n1 := sin_sq_add_cos_sq (dartArg (d.1.2, e.1.2))
  rw [← c0, ← s0] at n0 hc hs
  rw [← c1, ← s1] at n1 hc hs
  fin_cases i
  · change e.1.2 0 - d.1.2 0 = d.1.2 0 - d.1.1 0
    linear_combination (-(d.1.1 0 - d.1.2 0)) * hc + (d.1.1 1 - d.1.2 1) * hs +
      (e.1.2 0 - d.1.2 0) * n0 * (-1)
  · change e.1.2 1 - d.1.2 1 = d.1.2 1 - d.1.1 1
    linear_combination (-(d.1.1 1 - d.1.2 1)) * hc - (d.1.1 0 - d.1.2 0) * hs +
      (e.1.2 1 - d.1.2 1) * n0 * (-1)
theorem turn_vnitrni (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) :
    CombMap.faceTurn (mapa C h.sepC) f ≤ -1 := by
  have hs := CombMap.sum_cornerExcess (mapa C h.sepC) hf
  have hle : ∀ d ∈ f, CombMap.cornerExcess (mapa C h.sepC) d ≤ 0 := fun d hd => by
    rw [excess]; linarith [(A3_roh h htri hO hf hne hd).2]
  have h0 := Finset.sum_nonpos hle
  rw [hs] at h0
  have ht : CombMap.faceTurn (mapa C h.sepC) f ≤ 0 := by
    by_contra! hc
    have : (0 : ℝ) < CombMap.faceTurn (mapa C h.sepC) f := by exact_mod_cast hc
    nlinarith [pi_pos]
  rcases ht.lt_or_eq with ht | ht
  · omega
  exfalso
  rw [ht, Int.cast_zero, mul_zero] at hs
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hs
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  let φ := CombMap.phi (mapa C h.sepC)
  have hconst : ∀ i : Fin 2, ∀ n : ℕ, ((φ ^ n) x).1.2 i - ((φ ^ n) x).1.1 i = x.1.2 i - x.1.1 i := by
    intro i n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
      refine primy_roh h.sepC _ ?_ i
      have := hz ((φ ^ n) x) ((H1Planar.mem_orbitOf_iff _).mpr ⟨n, by simp [φ]⟩)
      rw [excess] at this
      linarith
  have hx : ∀ i : Fin 2, x.1.2 i = x.1.1 i := by
    intro i
    have h1 := soucet_stran h.sepC hf i
    have h2 : ∀ d ∈ orbitOf (CombMap.phi (mapa C h.sepC)) x,
        d.1.2 i - d.1.1 i = x.1.2 i - x.1.1 i := by
      intro d hd
      obtain ⟨n, rfl⟩ := ((H1Planar.mem_orbitOf_iff _).mp hd).exists_nat_pow_eq
      exact hconst i n
    rw [Finset.sum_congr rfl h2] at h1
    rw [Finset.sum_const, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · have := A5_ctyri h htri hf; omega
    · linarith
  exact ne_dart x (by ext i; exact (hx i).symm)
theorem turn_vnejsi (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O) :
    CombMap.faceTurn (mapa C h.sepC) O ≤ 1 := by
  classical
  let M := mapa C h.sepC
  let ix := CombMap.cornerIndex M
  have key : ∀ d ∈ O, ix d ≤ 1 ∧ (1 ≤ ix d → 0 < dartArg d.1 ∧ 0 ≤ d.1.2 1 - d.1.1 1 ∧
      (CombMap.phi M d).1.2 1 - d.1.2 1 < 0 ∧
      ∀ x ∈ C, x ≠ d.1.2 → x ≠ d.1.1 → x 1 < d.1.2 1) := by
    intro d hd
    have hdef : ix d = (if dartArg (CombMap.phi M d).1 ≤ dartArg (CombMap.alpha M d).1 then 1 else 0) +
      (if 0 < dartArg d.1 then 1 else 0) - 1 := rfl
    refine ⟨by rw [hdef]; split_ifs <;> norm_num, fun h1 => ?_⟩
    let e := CombMap.phi M d
    have heO : e ∈ O := phi_ve_stene h.sepC hO.1 hd
    have he : e.1.1 = d.1.2 := CombMap.sigma_fst M (CombMap.alpha M d)
    have hix : ix d = 1 := le_antisymm (by rw [hdef]; split_ifs <;> norm_num) h1
    have hd0 : 0 < dartArg d.1 := by
      by_contra hc
      rw [hdef, if_neg hc] at hix
      split_ifs at hix <;> norm_num at hix
    have m1 := dartArg_mem d.1
    have m2 := dartArg_mem e.1
    have hle : uh h.sepC (CombMap.alpha M d) ≤ 2 * π := (dartGap_bounds _ _).2
    have hex := excess h.sepC d
    have hex2 : CombMap.cornerExcess M d = 2 * π * (ix d : ℝ) + (dartArg e.1 - dartArg d.1) := rfl
    rw [hix, Int.cast_one, mul_one] at hex2
    have n1 := (H1Planar.mem_contactDarts.mp d.2).2.2
    have n2 := (H1Planar.mem_contactDarts.mp e.2).2.2
    rw [he] at n2
    have s1 := (souradnice n1).2
    have s2 := (souradnice n2).2
    rw [← dart_rep he] at s2
    have hltπ : uh h.sepC (CombMap.alpha M d) < 2 * π := by
      refine lt_of_le_of_ne hle fun hh => ?_
      have ha : dartArg e.1 = dartArg (CombMap.alpha M d).1 := by
        have hh : dartGap (CombMap.alpha M d).1 e.1 = 2 * π := hh
        have m3 := dartArg_mem (CombMap.alpha M d).1
        unfold dartGap at hh
        split_ifs at hh <;> linarith [m2.1, m2.2, m3.1, m3.2]
      have hee : e = CombMap.alpha M d := by
        have hNC := H1Planar.contactDarts_nonCrossing h.sepC
        have q1 : (d.1.2, e.1.2) ∈ contactDarts C := by rw [← dart_rep he]; exact e.2
        have := H1Planar.NonCrossing.dartArg_inj hNC q1 (show (d.1.2, d.1.1) ∈ contactDarts C from (CombMap.alpha M d).2)
          (by rw [← dart_rep he]; exact ha)
        exact Subtype.ext (Prod.ext he this)
      have h4 := A5_ctyri h htri hO.1
      have h3 : 2 < V.card := by rw [← hO.card]; omega
      obtain ⟨x, hxV, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (lt_of_le_of_lt (Finset.card_le_two (a := d.1.1) (b := d.1.2)) h3)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have p1 := (hO.2.2 d hd).2 x (h.VC x hxV) hx.1 hx.2
      have p2 := (hO.2.2 e heO).2 x (h.VC x hxV) (by rw [he]; exact hx.2) (by rw [hee]; exact hx.1)
      rw [hee] at p2
      change 0 < det2 (d.1.1 - d.1.2) (x - d.1.2) at p2
      simp only [det2, PiLp.sub_apply] at p1 p2
      linarith
    have harg : dartArg e.1 < dartArg d.1 - π := by linarith
    have y1 : 0 ≤ d.1.2 1 - d.1.1 1 := by
      rw [s1]; exact sin_nonneg_of_nonneg_of_le_pi hd0.le m1.2
    have y2 : e.1.2 1 - d.1.2 1 < 0 := by
      rw [s2]; exact sin_neg_of_neg_of_neg_pi_lt (by linarith) m2.1
    refine ⟨hd0, y1, y2, fun x hx hx2 hx1 => ?_⟩
    by_cases hxe : x = e.1.2
    · rw [hxe]; linarith
    have p1 := (hO.2.2 d hd).2 x hx hx1 hx2
    have p2 := (hO.2.2 e heO).2 x hx (by rw [he]; exact hx2) hxe
    have p3 := (hO.2.2 d hd).2 e.1.2 (H1Planar.mem_contactDarts.mp e.2).2.1
      (fun hh => by
        have t := (hO.2.2 e heO).2 x hx (by rw [he]; exact hx2) hxe
        rw [hh, he] at t
        simp only [det2, PiLp.sub_apply] at t p1
        linarith)
      (fun hh => by rw [hh, dist_self] at n2; exact zero_ne_one n2)
    rw [he] at p2
    simp only [det2, PiLp.sub_apply] at p1 p2 p3
    generalize d.1.1 0 = a0 at *; generalize d.1.1 1 = a1 at *
    generalize d.1.2 0 = b0 at *; generalize d.1.2 1 = b1 at *
    generalize e.1.2 0 = c0 at *; generalize e.1.2 1 = c1 at *
    generalize x 0 = x0 at *; generalize x 1 = x1 at *
    by_contra! hxy
    have id : ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) * (x1 - b1) =
        -((c0 - b0) * (x1 - b1) - (c1 - b1) * (x0 - b0)) * (b1 - a1) +
        ((b0 - a0) * (x1 - a1) - (b1 - a1) * (x0 - a0)) * (c1 - b1) := by ring
    have := mul_nonneg p3.le (sub_nonneg.mpr hxy)
    have t1 := mul_nonneg p2.le y1
    have t2 := mul_pos_of_neg_of_neg (neg_neg_of_pos p1) y2
    linarith
  have hone : (O.filter fun d => 1 ≤ ix d).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun d hd e he => ?_
    obtain ⟨hdO, hd⟩ := Finset.mem_filter.mp hd
    obtain ⟨heO, he⟩ := Finset.mem_filter.mp he
    obtain ⟨ad, yd, -, ld⟩ := (key d hdO).2 hd
    obtain ⟨ae, ye, -, le⟩ := (key e heO).2 he
    have cd := (H1Planar.mem_contactDarts.mp d.2).2.1
    have ce := (H1Planar.mem_contactDarts.mp e.2).2.1
    by_cases hp : d.1.2 = e.1.2
    · refine (CombMap.phi M).injective (hO.inj h.sepC (phi_ve_stene h.sepC hO.1 hdO) (phi_ve_stene h.sepC hO.1 heO) ?_)
      exact (CombMap.sigma_fst M (CombMap.alpha M d)).trans
        (hp.trans (CombMap.sigma_fst M (CombMap.alpha M e)).symm)
    exfalso
    have q1 : e.1.2 = d.1.1 := by
      by_contra hc
      have := ld _ ce (Ne.symm hp) hc
      by_cases hc' : d.1.2 = e.1.1
      · rw [← hc'] at ye; linarith
      · linarith [le _ cd hp hc']
    have q2 : d.1.2 = e.1.1 := by
      by_contra hc
      have := le _ cd hp hc
      rw [q1] at this; linarith
    rw [q1, ← q2] at ye
    have z : ∀ x : {z // z ∈ contactDarts C}, 0 < dartArg x.1 → x.1.2 1 - x.1.1 1 = 0 →
        x.1.2 0 - x.1.1 0 = -1 := by
      intro x hx hx0
      obtain ⟨c, s⟩ := souradnice (H1Planar.mem_contactDarts.mp x.2).2.2
      have m := dartArg_mem x.1
      rw [hx0] at s
      have : dartArg x.1 = π := by
        refine le_antisymm m.2 (not_lt.mp fun hlt => ?_)
        exact (sin_pos_of_pos_of_lt_pi hx hlt).ne s
      rw [c]
      change cos (dartArg x.1) = -1
      rw [this, cos_pi]
    have z1 := z d ad (by linarith)
    have z2 := z e ae (by rw [q1, ← q2]; linarith)
    rw [q1, ← q2] at z2
    linarith
  calc CombMap.faceTurn M O = ∑ d ∈ O, ix d := rfl
    _ ≤ ∑ d ∈ O, (if 1 ≤ ix d then 1 else 0) := Finset.sum_le_sum fun d hd => by
        have := (key d hd).1
        split_ifs <;> omega
    _ = ((O.filter fun d => 1 ≤ ix d).card : ℤ) := by rw [Finset.sum_ite]; simp
    _ ≤ 1 := by exact_mod_cast hone
theorem B6i (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) :
    ∑ d ∈ f, (π - uh h.sepC (CombMap.alpha (mapa C h.sepC) d)) = 2 * π := by
  classical
  let M := mapa C h.sepC
  have h3 := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have hc := h.card_C
  have hEu := H1Planar.contact_euler_input C h.sepC (by omega) h.connected
  dsimp only at hEu
  have hT := H1Planar.NonCrossing.sum_faceTurn (H1Planar.contactDarts_nonCrossing h.sepC)
    (by omega) h.connected
  dsimp only at hT
  change 2 * C.card + 2 * orbitCount (CombMap.phi M) = _ at hEu
  change 2 * (∑ g ∈ orbitsOf (CombMap.phi M), CombMap.faceTurn M g) = _ at hT
  have hO1 : O ∈ orbitsOf (CombMap.phi M) := hO.1
  rw [H1Planar.orbitCount_eq_card_orbitsOf, ← Finset.card_erase_add_one hO1] at hEu
  rw [← Finset.sum_erase_add _ _ hO1] at hT
  have hin : ∀ g ∈ (orbitsOf (CombMap.phi M)).erase O, CombMap.faceTurn M g + 1 ≤ 0 := fun g hg => by
    have := turn_vnitrni h htri hO (Finset.mem_of_mem_erase hg) (Finset.ne_of_mem_erase hg)
    change CombMap.faceTurn M g ≤ -1 at this
    omega
  have hout : CombMap.faceTurn M O ≤ 1 := turn_vnejsi h htri hO
  have hsum : ∑ g ∈ (orbitsOf (CombMap.phi M)).erase O, (CombMap.faceTurn M g + 1) = 0 := by
    refine le_antisymm (Finset.sum_nonpos hin) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    omega
  have h1 := (Finset.sum_eq_zero_iff_of_nonpos hin).mp hsum f (Finset.mem_erase.mpr ⟨hne, hf⟩)
  have h2 := CombMap.sum_cornerExcess M hf
  rw [show CombMap.faceTurn M f = -1 by omega] at h2
  rw [Finset.sum_congr rfl fun d _ => excess h.sepC d] at h2
  push_cast at h2
  rw [Finset.sum_sub_distrib] at h2 ⊢
  linarith
end Most
end
section
open EuclideanGeometry
open private orbitsOf CombMap.phi contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Most
theorem B7b_konce {C : Finset ℝ²} {hsep : Sep C} {O : Finset {z // z ∈ contactDarts C}}
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
    {d d' : {z // z ∈ contactDarts C}} (hd : Konec hsep O d) (hd' : Konec hsep O d')
    (h1 : d' ≠ d) (h2 : d' ≠ druhy hsep O d)
    (hz : ¬ Disjoint (osaPasu hsep d (pocetK hsep O d)) (osaPasu hsep d' (pocetK hsep O d'))) :
    ∃ i < pocetK hsep O d, ∃ i' < pocetK hsep O d',
      Pasy.Spolecny (fun i => ((tau hsep)^[i] d).1.2) (-vek d)
        (fun i => ((tau hsep)^[i] d').1.2) (-vek d') i i' :=
  B7b htri hO h3 (pas_pocetK d) (pas_pocetK d') (fun _ hi _ hi' =>
    ⟨fun e => h1 (stejna_hrana hO hd' hd hi' hi e),
      fun e => h2 (opacna_hrana htri hO h3 hd hd' hi hi' e.symm)⟩) hz
end Most
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts dartArg dartGap det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Most
variable {A V I C : Finset ℝ²}
theorem cyklus (hsep : Sep C) {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) :
    (CombMap.phi (mapa C hsep)).IsCycleOn (f : Set {z // z ∈ contactDarts C}) := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  refine ⟨(CombMap.phi (mapa C hsep)).bijOn fun y => ?_, fun y hy z hz => ?_⟩
  · simp only [Finset.mem_coe, H1Planar.mem_orbitOf_iff]
    exact Equiv.Perm.sameCycle_apply_right
  · rw [Finset.mem_coe, H1Planar.mem_orbitOf_iff] at hy hz
    exact hy.symm.trans hz
theorem soucet_cyklu {α : Type*} [DecidableEq α] {ψ : Equiv.Perm α} {f : Finset α}
    (h : ψ.IsCycleOn (f : Set α)) {a : α} (ha : a ∈ f) (g : α → ℝ) :
    ∑ k ∈ Finset.range f.card, g ((ψ ^ k) a) = ∑ x ∈ f, g x := by
  refine Finset.sum_nbij (fun k => (ψ ^ k) a) (fun k _ => ?_) (fun i hi j hj hij => ?_)
    (fun x hx => ?_) fun _ _ => rfl
  · exact (h.1.perm_pow k).mapsTo ha
  · have := (h.pow_apply_eq_pow_apply ha).mp hij
    exact Nat.ModEq.eq_of_lt_of_lt this (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · obtain ⟨n, hn, hx⟩ := h.exists_pow_eq ha hx
    exact ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), hx⟩
theorem smer (hsep : Sep C) (d : {z // z ∈ contactDarts C}) (t : ℝ)
    (hc : cos t = -((CombMap.phi (mapa C hsep) d).1.2 1 - (CombMap.phi (mapa C hsep) d).1.1 1))
    (hs : sin t = (CombMap.phi (mapa C hsep) d).1.2 0 - (CombMap.phi (mapa C hsep) d).1.1 0) :
    cos (t + (π - uh hsep (CombMap.alpha (mapa C hsep) d))) = -(d.1.2 1 - d.1.1 1) ∧
      sin (t + (π - uh hsep (CombMap.alpha (mapa C hsep) d))) = d.1.2 0 - d.1.1 0 := by
  let e := CombMap.phi (mapa C hsep) d
  have he : e.1.1 = d.1.2 := phi_fst hsep d
  have h1 := (H1Planar.mem_contactDarts.mp d.2).2.2
  have h2 := (H1Planar.mem_contactDarts.mp e.2).2.2
  rw [he] at h2
  have h1' := (dist_comm _ _).trans h1
  have hu : uh hsep (CombMap.alpha (mapa C hsep) d) = dartGap (d.1.2, d.1.1) (d.1.2, e.1.2) := by
    change dartGap (d.1.2, d.1.1) e.1 = _
    rw [← dart_rep he]
  change cos t = -(e.1.2 1 - e.1.1 1) at hc
  change sin t = e.1.2 0 - e.1.1 0 at hs
  rw [he] at hc hs
  obtain ⟨c0, s0⟩ := souradnice h1'
  obtain ⟨c1, s1⟩ := souradnice h2
  have gc := (cos_gap (d.1.2, d.1.1) (d.1.2, e.1.2)).1
  have gs := (cos_gap (d.1.2, d.1.1) (d.1.2, e.1.2)).2
  rw [cos_sub] at gc
  rw [sin_sub] at gs
  have n1 := sin_sq_add_cos_sq (dartArg (d.1.2, e.1.2))
  rw [← hu] at gc gs
  rw [cos_add, sin_add, cos_pi_sub, sin_pi_sub, gc, gs, hc, hs]
  rw [← c0, ← s0, ← c1, ← s1]
  rw [← c1, ← s1] at n1
  constructor
  · linear_combination (d.1.1 1 - d.1.2 1) * n1
  · linear_combination (-(d.1.1 0 - d.1.2 0)) * n1
theorem A6_od (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O)
    {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    ∃ (e : ℕ → {z // z ∈ contactDarts C}) (θ : ℕ → ℝ),
      e 0 = d ∧ ((∀ n, e n ∈ f) ∧ e f.card = e 0) ∧ Set.InjOn e (Finset.range f.card) ∧ (∀ x ∈ f, ∃ n < f.card, e n = x) ∧
      (∀ n, CombMap.phi (mapa C h.sepC) (e (n + 1)) = e n) ∧
      (∀ n, cos (θ n) = -((e n).1.2 1 - (e n).1.1 1) ∧ sin (θ n) = (e n).1.2 0 - (e n).1.1 0) ∧
      (∀ n, θ n ≤ θ (n + 1) ∧ θ (n + 1) - θ n < 2 * π / 3) ∧
      θ f.card = θ 0 + 2 * π ∧
      ∑ n ∈ Finset.range f.card, cos (θ n) = 0 ∧ ∑ n ∈ Finset.range f.card, sin (θ n) = 0 := by
  classical
  let φ := CombMap.phi (mapa C h.sepC)
  have hcyc : (φ⁻¹).IsCycleOn (f : Set {z // z ∈ contactDarts C}) := (cyklus h.sepC hf).inv
  let e : ℕ → {z // z ∈ contactDarts C} := fun n => (φ⁻¹ ^ n) d
  let g : {z // z ∈ contactDarts C} → ℝ := fun x =>
    π - uh h.sepC (CombMap.alpha (mapa C h.sepC) x)
  let θ : ℕ → ℝ := fun n => dartArg d.1 + π / 2 + ∑ k ∈ Finset.range n, g (e (k + 1))
  have hef : ∀ n, e n ∈ f := fun n => (hcyc.1.perm_pow n).mapsTo hd
  have hφ : ∀ n, φ (e (n + 1)) = e n := by
    intro n
    change φ ((φ⁻¹ ^ (n + 1)) d) = _
    rw [pow_succ', Equiv.Perm.mul_apply]; exact Equiv.apply_symm_apply φ _
  have hθ : ∀ n, θ (n + 1) = θ n + g (e (n + 1)) := fun n => by
    change _ + ∑ k ∈ Finset.range (n + 1), _ = _
    rw [Finset.sum_range_succ, ← add_assoc]
  have hdir : ∀ n, cos (θ n) = -((e n).1.2 1 - (e n).1.1 1) ∧ sin (θ n) = (e n).1.2 0 - (e n).1.1 0 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨c, s⟩ := souradnice (H1Planar.mem_contactDarts.mp d.2).2.2
      change cos (dartArg d.1 + π / 2 + ∑ k ∈ Finset.range 0, _) = -(d.1.2 1 - d.1.1 1) ∧
        sin (dartArg d.1 + π / 2 + ∑ k ∈ Finset.range 0, _) = d.1.2 0 - d.1.1 0
      rw [Finset.sum_range_zero, add_zero, cos_add_pi_div_two, sin_add_pi_div_two, c, s]
      exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [hθ]
      refine smer h.sepC (e (n + 1)) (θ n) ?_ ?_
      · rw [show CombMap.phi (mapa C h.sepC) (e (n + 1)) = e n from hφ n]; exact ih.1
      · rw [show CombMap.phi (mapa C h.sepC) (e (n + 1)) = e n from hφ n]; exact ih.2
  refine ⟨e, θ, rfl, ⟨hef, hcyc.pow_card_apply hd⟩, ?_, ?_, hφ, hdir, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    exact Nat.ModEq.eq_of_lt_of_lt ((hcyc.pow_apply_eq_pow_apply hd).mp hij)
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · intro x hx
    exact hcyc.exists_pow_eq hd hx
  · intro n
    have := A3_roh h htri hO hf hne (hef (n + 1))
    have hg : θ (n + 1) = θ n + (π - uh h.sepC (CombMap.alpha (mapa C h.sepC) (e (n + 1)))) := hθ n
    constructor <;> linarith [this.1, this.2]
  · have h1 := soucet_cyklu hcyc (hef 1) g
    have h2 : ∑ x ∈ f, g x = 2 * π := B6i h htri hO hf hne
    have h3 : ∀ k, (φ⁻¹ ^ k) (e 1) = e (k + 1) := fun k => by
      change (φ⁻¹ ^ k) ((φ⁻¹ ^ 1) d) = (φ⁻¹ ^ (k + 1)) d
      rw [pow_add, Equiv.Perm.mul_apply]
    simp only [h3] at h1
    change dartArg d.1 + π / 2 + ∑ k ∈ Finset.range f.card, g (e (k + 1)) =
      dartArg d.1 + π / 2 + ∑ k ∈ Finset.range 0, g (e (k + 1)) + 2 * π
    rw [h1, h2, Finset.sum_range_zero, add_zero]
  · rw [Finset.sum_congr rfl fun n _ => (hdir n).1, Finset.sum_neg_distrib, neg_eq_zero]
    exact (soucet_cyklu hcyc hd fun x => x.1.2 1 - x.1.1 1).trans (soucet_stran h.sepC hf 1)
  · rw [Finset.sum_congr rfl fun n _ => (hdir n).2]
    exact (soucet_cyklu hcyc hd fun x => x.1.2 0 - x.1.1 0).trans (soucet_stran h.sepC hf 0)
theorem A6 (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) :
    ∃ (e : ℕ → {z // z ∈ contactDarts C}) (θ : ℕ → ℝ),
      (∀ n, e n ∈ f) ∧ Set.InjOn e (Finset.range f.card) ∧ (∀ x ∈ f, ∃ n < f.card, e n = x) ∧
      (∀ n, cos (θ n) = -((e n).1.2 1 - (e n).1.1 1) ∧ sin (θ n) = (e n).1.2 0 - (e n).1.1 0) ∧
      (∀ n, θ n ≤ θ (n + 1) ∧ θ (n + 1) - θ n < 2 * π / 3) ∧
      θ f.card = θ 0 + 2 * π ∧
      ∑ n ∈ Finset.range f.card, cos (θ n) = 0 ∧ ∑ n ∈ Finset.range f.card, sin (θ n) = 0 := by
  obtain ⟨d, hd⟩ : f.Nonempty := Finset.card_pos.mp (by have := A5_ctyri h htri hf; omega)
  obtain ⟨e, θ, -, h1, h2, h3, -, h4⟩ := A6_od h htri hO hf hne hd
  exact ⟨e, θ, h1.1, h2, h3, h4⟩
theorem A6_hvezda (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) (h5 : 5 ≤ f.card) :
    IsStar (fun d : f => (!₂[-(d.1.1.2 1 - d.1.1.1 1), d.1.1.2 0 - d.1.1.1 0] : ℝ²)) := by
  obtain ⟨e, θ, h1, -, -, h4, hstep, h6, -, -⟩ := A6 h htri hO hf hne
  refine ⟨fun d => ?_, ?_, by simpa using h5, fun u hu => ?_⟩
  · have := (H1Planar.mem_contactDarts.mp d.1.2).2.2
    obtain ⟨c, s⟩ := souradnice this
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (-(d.1.1.2 1 - d.1.1.1 1)) ^ 2 + (d.1.1.2 0 - d.1.1.1 0) ^ 2 = 1
    rw [c, s, neg_sq]; exact sin_sq_add_cos_sq _
  · rw [Finset.sum_coe_sort f (fun d => (!₂[-(d.1.2 1 - d.1.1 1), d.1.2 0 - d.1.1 0] : ℝ²))]
    have s0 := soucet_stran h.sepC hf 0
    have s1 := soucet_stran h.sepC hf 1
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    fin_cases i
    · change ∑ d ∈ f, -(d.1.2 1 - d.1.1 1) = 0
      rw [Finset.sum_neg_distrib, s1, neg_zero]
    · exact s0
  · have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at hu
      simpa using hu
    let z : ℂ := ⟨u 0, u 1⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]; linarith
    let t := toIcoMod two_pi_pos (θ 0) z.arg
    have ht := toIcoMod_mem_Ico two_pi_pos (θ 0) z.arg
    have htz : t = z.arg - toIcoDiv two_pi_pos (θ 0) z.arg • (2 * π) := rfl
    have hct : cos t = u 0 := by
      have := Complex.norm_mul_cos_arg z
      rw [hz, one_mul] at this
      rw [htz, zsmul_eq_mul, cos_sub_int_mul_two_pi]; exact this
    have hst : sin t = u 1 := by
      have := Complex.norm_mul_sin_arg z
      rw [hz, one_mul] at this
      rw [htz, zsmul_eq_mul, sin_sub_int_mul_two_pi]; exact this
    have hin : ∀ n, ⟪(!₂[-((e n).1.2 1 - (e n).1.1 1), (e n).1.2 0 - (e n).1.1 0] : ℝ²), u⟫_ℝ =
        cos (θ n - t) := by
      intro n
      rw [cos_sub, (h4 n).1, (h4 n).2, hct, hst]
      simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    have hex : ∃ n, t < θ n := ⟨f.card, by rw [h6]; exact ht.2⟩
    have hsp := Nat.find_spec hex
    have hmin := fun k => Nat.find_min hex (m := k)
    set N := Nat.find hex
    have hN : N ≠ 0 := by intro h0; rw [h0] at hsp; exact not_lt.mpr ht.1 hsp
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have hlo : θ n ≤ t := not_lt.mp (hmin n (by omega))
    rw [hn] at hsp
    have hgap := (hstep n).2
    have hthird : ∀ k, |θ k - t| ≤ π / 3 → 1 / 2 ≤ cos (θ k - t) := by
      intro k hk
      rw [← cos_abs, ← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hk
    rcases le_or_gt (t - θ n) (π / 3) with hc | hc
    · refine ⟨⟨e n, h1 n⟩, ?_⟩
      change 1 / 2 ≤ ⟪(!₂[-((e n).1.2 1 - (e n).1.1 1), (e n).1.2 0 - (e n).1.1 0] : ℝ²), u⟫_ℝ
      rw [hin]
      exact hthird n (abs_le.mpr ⟨by linarith, by linarith [pi_pos]⟩)
    · refine ⟨⟨e (n + 1), h1 _⟩, ?_⟩
      change 1 / 2 ≤ ⟪(!₂[-((e (n + 1)).1.2 1 - (e (n + 1)).1.1 1),
        (e (n + 1)).1.2 0 - (e (n + 1)).1.1 0] : ℝ²), u⟫_ℝ
      rw [hin]
      have hsp : t < θ (n + 1) := hsp
      exact hthird (n + 1) (abs_le.mpr ⟨by linarith [pi_pos], by linarith⟩)
end Most
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
structure Vst (A V I C : Finset ℝ²) (h : Sit A V I C) (O : Finset {z // z ∈ contactDarts C}) : Prop where
  hust : diam (A : Set ℝ²) < √(2 * √3 / π * A.card) - 43 / 1250
  obvod : π * diam (A : Set ℝ²) - 1 < V.card
  tri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
  ne : I.Nonempty
  vne : Vnejsi V h.sepC O
section Pojmy
variable {C : Finset ℝ²} (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C})
noncomputable def exc : ℤ := ∑ f ∈ (orbitsOf (CombMap.phi (mapa C hsep))).erase O, ((f.card : ℤ) - 4)
noncomputable def hvezdy : Finset (Finset {z // z ∈ contactDarts C}) :=
  ((orbitsOf (CombMap.phi (mapa C hsep))).erase O).filter fun f => 5 ≤ f.card
def telo (f : Finset {z // z ∈ contactDarts C}) : Set ℝ² := convexHull ℝ (f.image fun d => d.1.1 : Finset ℝ²)
noncomputable def stred (d : {z // z ∈ contactDarts C}) : ℝ² := midpoint ℝ d.1.1 d.1.2
end Pojmy
def Blizko (V : Finset ℝ²) (D δ : ℝ) (c : ℝ²) : Prop := ∀ v ∈ V, |dist v c - D / 2| ≤ δ * D
def D6 : Prop := ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O → let D := diam (A : Set ℝ²)
  100 ≤ D → ∀ c, ∀ f ∈ hvezdy h.sepC O, ball c ((1 / 2 - 1 / 200) * D) ⊆ telo f →
  (V.card : ℤ) - exc h.sepC O ≤ 4
end Kostra
end
section
open Set Metric EuclideanGeometry MeasureTheory
open scoped InnerProductSpace
namespace D7
variable {C : Set ℝ²} {c u v : ℝ²} {r N : ℝ}
theorem hranice {t s : Set ℝ²} (ht : IsPreconnected t) (h1 : (t ∩ s).Nonempty) (h2 : (t ∩ sᶜ).Nonempty) :
    (t ∩ frontier s).Nonempty := by
  by_contra h
  have hf : ∀ x ∈ t, x ∉ frontier s := fun x hx hxf => h ⟨x, hx, hxf⟩
  obtain ⟨p, hp, hps⟩ := h1
  obtain ⟨q, hq, hqs⟩ := h2
  have hin : ∀ x ∈ t, x ∈ s → x ∈ interior s := fun x hx hxs => by
    by_contra hi; exact hf x hx ⟨subset_closure hxs, hi⟩
  have hout : ∀ x ∈ t, x ∉ s → x ∈ (closure s)ᶜ := fun x hx hxs hc =>
    hf x hx ⟨hc, fun hi => hxs (interior_subset hi)⟩
  obtain ⟨x, -, hx1, hx2⟩ := ht _ _ isOpen_interior isClosed_closure.isOpen_compl
    (fun x hx => (em (x ∈ s)).imp (hin x hx) (hout x hx)) ⟨p, hp, hin p hp hps⟩ ⟨q, hq, hout q hq hqs⟩
  exact hx2 (subset_closure (interior_subset hx1))
theorem prumet {ι : Type*} (S : Finset ι) (a b : ι → ℝ²) (hab : ∀ i ∈ S, dist (a i) (b i) ≤ 1)
    (hu : ‖u‖ = 1) (T : Set ℝ) (hT : ∀ t ∈ T, ∃ i ∈ S, ∃ z ∈ segment ℝ (a i) (b i), ⟪z - c, u⟫_ℝ = t) :
    volume T ≤ ENNReal.ofReal S.card := by
  have h1 : T ⊆ ⋃ i ∈ S, uIcc ⟪a i - c, u⟫_ℝ ⟪b i - c, u⟫_ℝ := by
    intro t ht
    obtain ⟨i, hi, z, ⟨p, q, hp, hq, hpq, rfl⟩, rfl⟩ := hT t ht
    refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
    rw [← segment_eq_uIcc]
    refine ⟨p, q, hp, hq, hpq, ?_⟩
    have : p • a i + q • b i - c = p • (a i - c) + q • (b i - c) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hpq, one_smul]
    rw [this, inner_add_left, inner_smul_left, inner_smul_left]; simp
  calc volume T ≤ ∑ i ∈ S, volume (uIcc ⟪a i - c, u⟫_ℝ ⟪b i - c, u⟫_ℝ) :=
        (measure_mono h1).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _i ∈ S, 1 := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Real.volume_interval, ← inner_sub_left, sub_sub_sub_cancel_right]
        refine ENNReal.ofReal_le_one.mpr ((abs_real_inner_le_norm _ _).trans ?_)
        rw [hu, mul_one, ← dist_eq_norm, dist_comm]; exact hab i hi
    _ = ENNReal.ofReal S.card := by simp
end D7
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
theorem telo_obal {C : Finset ℝ²} {hsep : Sep C} {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    telo f = obal hsep d := by
  unfold telo obal
  congr 1
  ext p
  simp only [Finset.coe_image, mem_image, Finset.mem_coe, mem_ofPred_eq]
  refine exists_congr fun e => and_congr_left fun _ => ?_
  rw [← Most.orbita hf hd]; exact H1Planar.mem_orbitOf_iff _
theorem hranice_hvezdy {A V I C : Finset ℝ²} {h : Sit A V I C} {O : Finset {z // z ∈ contactDarts C}}
    (hv : Vst A V I C h O) {f : Finset {z // z ∈ contactDarts C}} (hf : f ∈ hvezdy h.sepC O) :
    frontier (telo f) ⊆ ⋃ d ∈ f, segment ℝ d.1.1 d.1.2 ∧ (interior (telo f)).Nonempty := by
  obtain ⟨h1, h5⟩ := Finset.mem_filter.mp hf
  obtain ⟨hne, ho⟩ := Finset.mem_erase.mp h1
  obtain ⟨d, hd⟩ := neprazdna ho
  have hT := telo_obal ho hd
  have hcv : Convex ℝ (telo f) := convex_convexHull ℝ _
  have hcl : IsClosed (telo f) := (Finset.finite_toSet _).isClosed_convexHull ℝ
  have hin : ∀ e ∈ f, e.1.1 ∈ telo f := fun e he =>
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he))
  have hin2 : ∀ e ∈ f, e.1.2 ∈ telo f := fun e he => by
    have h2 : CombMap.phi (mapa C h.sepC) e ∈ f := by
      rw [← Most.orbita ho he]
      exact (H1Planar.mem_orbitOf_iff _).mpr (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
    rw [← phi1 h.sepC e]; exact hin _ h2
  have hint : (interior (telo f)).Nonempty := by
    rw [hcv.interior_nonempty_iff_affineSpan_eq_top]
    by_contra hS
    have hS' : (affineSpan ℝ (telo f)).direction ≠ ⊤ := fun e => hS
      ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨_, subset_affineSpan ℝ _ (hin d hd)⟩).mp e)
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp (mt Submodule.orthogonal_eq_bot_iff.mp hS')
    have hv0 : ∀ e ∈ f, ⟪e.1.2 - e.1.1, w⟫_ℝ = 0 := fun e he =>
      (Submodule.mem_orthogonal _ _).mp hw _ (AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (hin2 e he)) (subset_affineSpan ℝ _ (hin e he)))
    have hu : ‖(!₂[-(w 1), w 0] : ℝ²)‖ = ‖w‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [add_comm]
    have hw1 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    obtain ⟨e, he⟩ := (A6_hvezda h hv.tri hv.vne ho hne h5).gap (‖w‖⁻¹ • !₂[-(w 1), w 0])
      (by rw [norm_smul, hu, norm_inv, norm_norm, inv_mul_cancel₀ hw1.ne'])
    have h0 := hv0 e.1 e.2
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
    rw [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two] at he
    simp at h0 he
    have : (e.1.1.2 1 - e.1.1.1 1) * w 1 + (e.1.1.2 0 - e.1.1.1 0) * w 0 = 0 := by linarith
    have := mul_eq_zero_of_right ‖w‖⁻¹ this
    linarith
  refine ⟨fun x hx => ?_, hint⟩
  by_contra hxs
  have hcs : IsClosed (⋃ e ∈ f, segment ℝ e.1.1 e.1.2) :=
    isClosed_biUnion_finset fun e _ => by rw [← closure_openSegment]; exact isClosed_closure
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp hcs.isOpen_compl x hxs
  have hW : ∀ y ∈ ball x ε, W y f = W x f := fun y hy =>
    H1Planar.L3Two.geometric_dartArgument_eq_of_isPreconnected (mapa C h.sepC) ho
      (convex_ball x ε).isPreconnected
      (fun p hp a ha hpa => hb hp (mem_iUnion₂.mpr ⟨a, ha, hpa⟩)) hy (mem_ball_self he)
  have hxi : x ∈ closure (interior (telo f)) := by
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hint]; exact frontier_subset_closure hx
  obtain ⟨y, hy, hyi⟩ := mem_closure_iff.mp hxi _ isOpen_ball (mem_ball_self he)
  have hxo : x ∈ closure (telo f)ᶜ := by
    rw [← frontier_compl] at hx; exact frontier_subset_closure hx
  obtain ⟨z, hz, hzo⟩ := mem_closure_iff.mp hxo _ isOpen_ball (mem_ball_self he)
  rw [hT, ← h.st_vnitrek hv.tri hv.vne ho hne hd] at hyi
  have hyn := W_neg ho hyi
  refine hzo ?_
  rw [hT]
  refine W_obal ?_
  rw [Most.orbita ho hd, hW z hz, ← hW y hy]
  exact hyn.ne
theorem orbita {C : Finset ℝ²} {hsep : Sep C} {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    orbitOf (CombMap.phi (mapa C hsep)) d = f := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  exact (H1Planar.orbitOf_eq_iff _).mpr ((H1Planar.mem_orbitOf_iff _).mp hd).symm
theorem strana_konec {C : Finset ℝ²} {hsep : Sep C} {O f : Finset {z // z ∈ contactDarts C}}
    (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (hf : f ∈ hvezdy hsep O)
    {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) : Konec hsep O d ∧ d ∉ O := by
  obtain ⟨h1, h5⟩ := Finset.mem_filter.mp hf
  obtain ⟨hne, ho⟩ := Finset.mem_erase.mp h1
  have e := orbita ho hd
  refine ⟨fun hk => ?_, fun hdO => hne (e.symm.trans (orbita hO hdO))⟩
  have := hk.2
  rw [e] at this; omega
end Kostra
end
section
open Set Metric EuclideanGeometry Osy
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Mezera
open Most Kostra
variable {A V I C : Finset ℝ²} {hsep : Sep C} {O f : Finset {z // z ∈ contactDarts C}}
  {d x y : {z // z ∈ contactDarts C}} {k : ℕ}
theorem stred_tvar (x : {z // z ∈ contactDarts C}) : stred x = x.1.1 + (1 / 2 : ℝ) • vek x := by
  rw [stred, vek, midpoint_eq_smul_add, invOf_eq_inv]; module
theorem stred_usecka (x : {z // z ∈ contactDarts C}) : stred x ∈ segment ℝ x.1.1 x.1.2 :=
  midpoint_mem_segment _ _
theorem stred_alpha (x : {z // z ∈ contactDarts C}) :
    stred (CombMap.alpha (mapa C hsep) x) = stred x := by
  change midpoint ℝ x.1.2 x.1.1 = midpoint ℝ x.1.1 x.1.2
  exact midpoint_comm _ _
theorem nor_vek (x y : {z // z ∈ contactDarts C}) : ⟪Most.nor x, Most.nor y⟫_ℝ = ⟪vek x, vek y⟫_ℝ := by
  simp [Most.nor, Pasy.ic]; ring
theorem stejny_stred (e : stred x = stred y) : x = y ∨ x = CombMap.alpha (mapa C hsep) y := by
  obtain ⟨x1, x2, x3⟩ := H1Planar.mem_contactDarts.mp x.2
  obtain ⟨y1, y2, y3⟩ := H1Planar.mem_contactDarts.mp y.2
  have s : x.1.1 + x.1.2 = y.1.1 + y.1.2 := by
    simp only [stred, midpoint_eq_smul_add] at e
    exact smul_right_injective _ (by simp) e
  by_cases h1 : x.1.1 = y.1.1
  · exact .inl (Subtype.ext (Prod.ext h1 (by rw [h1] at s; exact add_left_cancel s)))
  by_cases h2 : x.1.1 = y.1.2
  · refine .inr (Subtype.ext (Prod.ext h2 ?_))
    change x.1.2 = y.1.1
    rw [h2, add_comm] at s; exact add_right_cancel s
  exfalso
  have a := hsep _ x1 _ y1 h1
  have b := hsep _ x1 _ y2 h2
  rw [dist_eq_norm] at a b x3 y3
  have a2 := pow_le_pow_left₀ zero_le_one a 2
  have b2 := pow_le_pow_left₀ zero_le_one b 2
  have x4 : ‖x.1.1 - x.1.2‖ ^ 2 = 1 := by rw [x3]; norm_num
  have y4 : ‖y.1.1 - y.1.2‖ ^ 2 = 1 := by rw [y3]; norm_num
  have s0 := congrArg (fun v : ℝ² => v 0) s
  have s1 := congrArg (fun v : ℝ² => v 1) s
  simp only [PiLp.add_apply] at s0 s1
  rw [nsq] at a2 b2 x4 y4
  simp only [PiLp.sub_apply] at a2 b2 x4 y4
  have e0 : x.1.2 0 = y.1.1 0 + y.1.2 0 - x.1.1 0 := by linarith
  have e1 : x.1.2 1 = y.1.1 1 + y.1.2 1 - x.1.1 1 := by linarith
  rw [e0, e1] at x4
  nlinarith
def Ax (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (d : {z // z ∈ contactDarts C}) : Set ℝ² :=
  insert (stred d) (osaPasu hsep d (pocetK hsep O d))
theorem osa0 (p : ℕ → ℝ²) (e : ℝ²) (i : ℕ) : osa p e i 0 = Polar.stred p e i := by
  unfold osa Polar.stred; module
theorem osa1 (p : ℕ → ℝ²) (e : ℝ²) (i : ℕ) : osa p e i 1 = Polar.stred p e (i + 1) := by
  unfold osa Polar.stred; module
section
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
include htri hO h3
theorem stred_pas (h : Pas hsep O d k) {j : ℕ} (hj : j ≤ k) : stred ((tau hsep)^[j] d) =
    Polar.stred (fun i => ((tau hsep)^[i] d).1.2) (-vek d) j := by
  have z := zacatek htri hO h3 h hj
  rw [stred_tvar, vek_tau htri hO h3 h hj, ← z, Polar.stred]; module
theorem stred_druhy (d : {z // z ∈ contactDarts C}) : stred (druhy hsep O d) =
    Polar.stred (fun i => ((tau hsep)^[i] d).1.2) (-vek d) (pocetK hsep O d) := by
  rw [druhy, stred_alpha, stred_pas htri hO h3 (pas_pocetK d) le_rfl]
theorem ax_osa (hk : 0 < pocetK hsep O d) : Ax hsep O d = osaPasu hsep d (pocetK hsep O d) := by
  refine insert_eq_of_mem ⟨0, hk, 0, by simp, ?_⟩
  have s := stred_pas htri hO h3 (pas_pocetK (hsep := hsep) (O := O) d) (Nat.zero_le _)
  rw [Function.iterate_zero, id] at s
  rw [osa0]; exact s
theorem ax_druhy (d : {z // z ∈ contactDarts C}) : stred (druhy hsep O d) ∈ Ax hsep O d := by
  rcases Nat.eq_zero_or_pos (pocetK hsep O d) with e | hk
  · left; rw [druhy, e, stred_alpha]; rfl
  · right
    refine ⟨pocetK hsep O d - 1, by omega, 1, by simp, ?_⟩
    rw [osa1, Nat.sub_add_cancel hk]; exact stred_druhy htri hO h3 d
theorem ax_konv {T : Set ℝ²} (hT : Convex ℝ T)
    (h : ∀ j ≤ pocetK hsep O d, stred ((tau hsep)^[j] d) ∈ T) : Ax hsep O d ⊆ T := by
  rintro z (rfl | ⟨i, hi, t, ht, rfl⟩)
  · exact h 0 (Nat.zero_le _)
  · have a := h i hi.le
    have b := h (i + 1) hi
    rw [stred_pas htri hO h3 (pas_pocetK d) hi.le] at a
    rw [stred_pas htri hO h3 (pas_pocetK d) hi] at b
    have := hT a b (sub_nonneg.mpr ht.2) ht.1 (by ring)
    convert this using 1
    unfold osa Polar.stred; module
theorem ax_souvisla (d : {z // z ∈ contactDarts C}) : IsPreconnected (Ax hsep O d) := by
  rcases Nat.eq_zero_or_pos (pocetK hsep O d) with e | hk
  · have : Ax hsep O d = {stred d} := by
      ext z; simp [Ax, osaPasu, Osa, e]
    rw [this]; exact isPreconnected_singleton
  rw [ax_osa htri hO h3 hk]
  set p := fun i => ((tau hsep)^[i] d).1.2
  have : osaPasu hsep d (pocetK hsep O d) =
      ⋃ i ∈ Iio (pocetK hsep O d), osa p (-vek d) i '' Icc (0 : ℝ) 1 := by
    ext z; simp only [osaPasu, Osa, mem_iUnion, mem_image, exists_prop, mem_Iio]
    exact exists_congr fun i => and_congr_right fun _ => exists_congr fun t =>
      and_congr_right fun _ => eq_comm
  rw [this]
  refine IsPreconnected.biUnion_of_chain ordConnected_Iio (fun i _ => ?_) fun i _ _ => ?_
  · refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
    unfold osa; fun_prop
  · refine ⟨osa p (-vek d) i 1, ⟨1, by simp, rfl⟩, 0, by simp, ?_⟩
    rw [osa0, osa1]; rfl
theorem ax_vyska {z : ℝ²} (hz : z ∈ Ax hsep O d) : 0 ≤ ⟪z - stred d, Most.nor d⟫_ℝ := by
  rcases hz with rfl | ⟨i, hi, t, ht, rfl⟩
  · simp
  have hp := jePas htri hO h3 (pas_pocetK (hsep := hsep) (O := O) d)
  have := kuz_osa hp (i := 0) (t := 0) hi (by simp) ht
    ((Nat.eq_zero_or_pos i).elim (fun e => .inr ⟨e.symm, ht.1⟩) .inl)
  rw [osa0, ← stred_pas htri hO h3 (pas_pocetK d) (Nat.zero_le _)] at this
  exact le_trans (by positivity) this
theorem stred_na_ose (hx : Konec hsep O x) (hy : Konec hsep O y) (h : stred y ∈ Ax hsep O x) :
    y = x ∨ y = druhy hsep O x := by
  rcases Nat.eq_zero_or_pos (pocetK hsep O x) with e | hk
  · have h : stred y = stred x := by
      rcases h with h | ⟨i, hi, _⟩
      · exact h
      · omega
    refine (stejny_stred (hsep := hsep) h).imp id fun g => ?_
    rw [druhy, e]; exact g
  rw [ax_osa htri hO h3 hk] at h
  obtain ⟨i, hi, t, ht, hz⟩ := h
  have P := pas_pocetK (hsep := hsep) (O := O) x
  obtain ⟨y1, y2, -⟩ := H1Planar.mem_contactDarts.mp y.2
  rw [stred_tvar] at hz
  obtain ⟨-, j, hj, r⟩ := Osy.B7a (A := (C : Set ℝ²)) (fun p hp q hq => hsep p hp q hq)
    (jePas htri hO h3 P) (pricky htri hO h3 P) hi ht (norma_vek y) y1
    (by rw [vek, add_sub_cancel]; exact y2) (w := 1 / 2) (by norm_num) hz.symm
  have hj' : j ≤ pocetK hsep O x := by rcases hj with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  have z := zacatek htri hO h3 P hj'
  have y3 : y.1.2 = y.1.1 + vek y := by rw [vek, add_sub_cancel]
  rcases r with ⟨r1, r2⟩ | ⟨r1, r2⟩
  · right
    refine opacna_hrana htri hO h3 hx hy hj' (Nat.zero_le _) (j' := 0) ?_
    refine Subtype.ext (Prod.ext r2.symm ?_)
    change ((tau hsep)^[j] x).1.1 = y.1.2
    rw [y3, r1, r2]; exact z.symm
  · left
    refine (stejna_hrana hO hx hy hj' (Nat.zero_le _) (j' := 0) ?_).symm
    refine Subtype.ext (Prod.ext (z.symm.trans r2.symm) ?_)
    change ((tau hsep)^[j] x).1.2 = y.1.2
    rw [y3, r1, r2]; abel
theorem osy_spolu (hx : Konec hsep O x) (hy : Konec hsep O y) (h1 : y ≠ x)
    (h2 : y ≠ druhy hsep O x) {z : ℝ²} (hz : z ∈ Ax hsep O x) (hz' : z ∈ Ax hsep O y) :
    |⟪Most.nor x, Most.nor y⟫_ℝ| < 1 / 2 := by
  rw [nor_vek]
  rcases hz with rfl | hz
  · rcases stred_na_ose htri hO h3 hy hx hz' with e | e
    · exact absurd e.symm h1
    · have q := (druhy_druhy hO hy).1
      rw [← e] at q; exact (h2 q.symm).elim
  rcases hz' with rfl | hz'
  · rcases stred_na_ose htri hO h3 hx hy (.inr hz) with e | e
    · exact absurd e h1
    · exact absurd e h2
  obtain ⟨i, hi, i', hi', s⟩ := B7b_konce htri hO h3 hx hy h1 h2
    (Set.not_disjoint_iff.mpr ⟨z, hz, hz'⟩)
  have u := (jePas htri hO h3 (pas_pocetK (hsep := hsep) (O := O) x)).uhel i hi
  rw [real_inner_comm] at u
  rcases s.s1 with s | s <;> rw [s] at u <;> simpa using u
theorem zed (d : {z // z ∈ contactDarts C}) {c : ℝ²} (h0 : stred d ≠ c)
    (hc : ∀ z ∈ Ax hsep O d, 49 / 50 * ‖z - c‖ ≤ ⟪z - c, Most.nor d⟫_ℝ) :
    ∃ G : ℝ → ℝ², Zed G (Most.nor d) ∧
      (∀ r, 0 ≤ r → r ≤ ‖stred d - c‖ → G r = (r / ‖stred d - c‖) • (stred d - c)) ∧
      (∀ r, ‖stred (druhy hsep O d) - c‖ ≤ r →
        G r = (r / ‖stred (druhy hsep O d) - c‖) • (stred (druhy hsep O d) - c)) ∧
      ‖stred d - c‖ ≤ ‖stred (druhy hsep O d) - c‖ ∧
      ∀ r ∈ Icc ‖stred d - c‖ ‖stred (druhy hsep O d) - c‖, c + G r ∈ Ax hsep O d := by
  set K := pocetK hsep O d with hK
  set a := stred d - c with ha
  set b := stred (druhy hsep O d) - c with hb
  have a0 : a ≠ 0 := sub_ne_zero.mpr h0
  have na := norm_pos_iff.mpr a0
  have ca := hc _ (.inl rfl)
  have cb := hc _ (ax_druhy htri hO h3 d)
  obtain ⟨hab, g, hg, g1⟩ : ‖a‖ ≤ ‖b‖ ∧ ∃ g, Polar.Rameno g (Most.nor d) (49 / 50) ‖a‖ ‖b‖ ∧
      ∀ z, (∃ r ∈ Icc ‖a‖ ‖b‖, g r = z) ↔ c + z ∈ Ax hsep O d := by
    rcases Nat.eq_zero_or_pos K with e | hk
    · have e' : b = a := by rw [hb, druhy, ← hK, e, stred_alpha]; rfl
      refine ⟨by rw [e'], fun r => (r / ‖a‖) • a, by rw [e']; exact Polar.G3_paprsek a0 ca na.le, ?_⟩
      intro z
      have : Ax hsep O d = {stred d} := by
        ext z; simp [Ax, osaPasu, Osa, ← hK, e]
      rw [this, e', Icc_self]
      simp only [mem_singleton_iff, exists_eq_left, div_self na.ne', one_smul]
      constructor
      · rintro rfl; rw [ha]; abel
      · intro h; rw [ha, ← h]; abel
    · have P := pas_pocetK (hsep := hsep) (O := O) d
      set p : ℕ → ℝ² := fun i => ((tau hsep)^[i] d).1.2 with hp
      have J : Pasy.JePas p (-vek d) (Most.nor d) K := jePas htri hO h3 P
      let q : ℕ → ℝ² := fun i => p i - c
      have qk : ∀ i, q (i + 1) - q i = p (i + 1) - p i := fun i => by simp only [q]; abel
      have J' : Pasy.JePas q (-vek d) (Most.nor d) K :=
        ⟨J.e1, J.n1, J.en, fun i hi => by rw [qk]; exact J.krok i hi,
          fun i hi => by rw [qk]; exact J.uhel i hi, fun i hi => by rw [qk]; exact J.vpred i hi⟩
      have sq : ∀ i ≤ K, Polar.stred q (-vek d) i = stred ((tau hsep)^[i] d) - c := fun i hi => by
        rw [stred_pas htri hO h3 P hi]; simp only [Polar.stred, q, hp]; abel
      have oq : ∀ i t, c + osa q (-vek d) i t = osa p (-vek d) i t := fun i t => by
        simp only [osa, q]; module
      have mem : ∀ i ≤ K, stred ((tau hsep)^[i] d) ∈ Ax hsep O d := by
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact .inl rfl
        · refine .inr ⟨i - 1, by omega, 1, by simp, ?_⟩
          rw [osa1, Nat.sub_add_cancel hi0]; exact stred_pas htri hO h3 P hi
      obtain ⟨l, g, hg, him⟩ := Polar.G1 J' hk (c := 49 / 50) (by norm_num) fun i hi => by
        rw [sq i hi]; exact hc _ (mem i hi)
      have sa : Polar.stred q (-vek d) 0 = a := sq 0 (Nat.zero_le _)
      have sb : Polar.stred q (-vek d) K = b := by
        rw [sq K le_rfl, hb, druhy, stred_alpha]
      rw [sa, sb] at l hg him
      refine ⟨l.le, g, hg, fun z => ?_⟩
      change z ∈ g '' Icc ‖a‖ ‖b‖ ↔ _
      rw [him, ax_osa htri hO h3 hk]
      refine exists_congr fun i => and_congr_right fun _ => exists_congr fun t =>
        and_congr_right fun _ => ?_
      change z = osa q (-vek d) i t ↔ c + z = osa p (-vek d) i t
      rw [← oq, add_right_inj]
  have nb : 0 < ‖b‖ := na.trans_le hab
  have b0 : b ≠ 0 := norm_pos_iff.mp nb
  have kraj : ∀ v, c + v ∈ Ax hsep O d → ‖v‖ ∈ Icc ‖a‖ ‖b‖ → g ‖v‖ = v := by
    intro v hv _
    obtain ⟨r, hr, e⟩ := (g1 v).mpr hv
    have := hg.norma r hr
    rw [e] at this; rw [this]; exact e
  have ga : g ‖a‖ = a := kraj a (by rw [ha, add_sub_cancel]; exact .inl rfl) ⟨le_rfl, hab⟩
  have gb : g ‖b‖ = b := kraj b (by rw [hb, add_sub_cancel]; exact ax_druhy htri hO h3 d) ⟨hab, le_rfl⟩
  obtain ⟨f, hf, f1, f2⟩ := Polar.G3 (Polar.G3_paprsek a0 ca (v := ‖a‖) le_rfl) hg na.le hab
    (by simp only [div_self na.ne', one_smul, ga])
  have hr : ∀ v, Polar.Rameno (fun r => (r / ‖b‖) • b) (Most.nor d) (49 / 50) ‖b‖ v := fun v =>
    Polar.G3_paprsek b0 cb nb.le
  have fb : f ‖b‖ = b := (f2 ⟨hab, le_rfl⟩).trans gb
  let G : ℝ → ℝ² := fun r => if r ≤ ‖b‖ then f r else (r / ‖b‖) • b
  have G1 : EqOn G f (Icc 0 ‖b‖) := fun r hr => if_pos hr.2
  have G2 : EqOn G (fun r => (r / ‖b‖) • b) (Ici ‖b‖) := fun r hr => by
    rcases (mem_Ici.mp hr).eq_or_lt with rfl | l
    · simp only [G, le_refl, if_true, fb, div_self nb.ne', one_smul]
    · exact if_neg (not_le.mpr l)
  have dva : ∀ r, 0 ≤ r → r ∈ Icc 0 ‖b‖ ∨ r ∈ Ici ‖b‖ := fun r hr =>
    (le_total r ‖b‖).imp (fun l => ⟨hr, l⟩) id
  refine ⟨G, ⟨?_, fun r r0 => ?_, fun r r0 => ?_⟩, fun r r0 h => ?_, fun r h => G2 h, hab,
    fun r h => ?_⟩
  · rw [← Icc_union_Ici_eq_Ici nb.le]
    refine (hf.spoj.congr G1).union_of_isClosed (ContinuousOn.congr ?_ G2) isClosed_Icc isClosed_Ici
    fun_prop
  · rcases dva r r0 with l | l
    · rw [G1 l, hf.norma r l]
    · rw [G2 l]; exact (hr r).norma r ⟨l, le_rfl⟩
  · rcases dva r r0 with l | l
    · rw [G1 l]; exact hf.kuzel r l
    · rw [G2 l]; exact (hr r).kuzel r ⟨l, le_rfl⟩
  · rw [G1 ⟨r0, h.trans hab⟩, f1 ⟨r0, h⟩]
  · rw [G1 ⟨na.le.trans h.1, h.2⟩, f2 h]
    exact (g1 _).mp ⟨r, h, rfl⟩
end
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
include htri
theorem ax_st (h : Sit A V I C) (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) (h4 : f.card ≠ 4) {z : ℝ²}
    (hz : z ∈ Ax h.sepC O d) : z ∉ St f := by
  intro hs
  rcases hz with rfl | hz
  · exact h.st_mimo hO hf hne hs _ d.2 (stred_usecka d)
  · exact Set.disjoint_left.mp (h.F1 htri hO hf hne h4 (pas_pocetK d)) hz hs
theorem ax_obal (h : Sit A V I C) (hO : Vnejsi V h.sepC O) :
    Ax h.sepC O d ⊆ convexHull ℝ (C : Set ℝ²) :=
  ax_konv htri hO.1 (h.a3h htri hO) (convex_convexHull ℝ _) fun j _ => by
    obtain ⟨a, b, _⟩ := H1Planar.mem_contactDarts.mp ((tau h.sepC)^[j] d).2
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ a)
      (subset_convexHull ℝ _ b) (stred_usecka _)
end Mezera
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Most
variable {A V I C : Finset ℝ²}
def norm (d : {z // z ∈ contactDarts C}) : ℝ² := !₂[-(vek d 1), vek d 0]
end Most
end
section
namespace Rafek
open Real MeasureTheory intervalIntegral Set
open scoped NNReal
variable {h : ℝ → ℝ} {K : ℝ≥0}
noncomputable def har (a b x : ℝ) : ℝ := a * cos x + b * sin x
theorem har_deriv (a b x : ℝ) : HasDerivAt (har a b) (har b (-a) x) x := by
  have := ((hasDerivAt_cos x).const_mul a).add ((hasDerivAt_sin x).const_mul b)
  have e : har b (-a) x = a * -sin x + b * cos x := by unfold har; ring
  rw [e]; exact this
end Rafek
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V side diam_ge_two inner_coord dist_sq)
namespace LemmaS
def kriz (x y r : ℝ²) : ℝ := (y 0 - x 0) * (r 1 - x 1) - (y 1 - x 1) * (r 0 - x 0)
theorem v_trojuhelniku (S : Set ℝ²) (a b c p : ℝ²) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h1 : 0 ≤ kriz a b p) (h2 : 0 < kriz b c p) (h3 : 0 ≤ kriz c a p) :
    p ∈ convexHull ℝ S := by
  set s := kriz b c p + kriz c a p + kriz a b p with hs
  have hs0 : 0 < s := by linarith
  have hp : p = (kriz b c p / s) • a + (kriz c a p / s) • b + (kriz a b p / s) • c := by
    have e : ∀ i : Fin 2, s * p i = kriz b c p * a i + kriz c a p * b i + kriz a b p * c i := by
      intro i; rw [hs]; unfold kriz; fin_cases i <;> simp <;> ring
    ext i
    have := e i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linarith
  rw [hp]
  have hC := convex_convexHull ℝ S
  have key := hC.sum_mem (t := Finset.univ) (w := ![kriz b c p / s, kriz c a p / s, kriz a b p / s])
    (z := ![a, b, c]) (by intro i _; fin_cases i <;> simp <;> positivity)
    (by simp [Fin.sum_univ_three]; field_simp; linarith)
    (by intro i _; fin_cases i <;> simp <;> exact subset_convexHull ℝ S ‹_›)
  simpa [Fin.sum_univ_three] using key
theorem v_obalu (S : Set ℝ²) (m : ℕ) (hm : 3 ≤ m) (c : ℕ → ℝ²) (hS : ∀ i, c i ∈ S)
    (hper : c m = c 0) (p : ℝ²) (h : ∀ i, 0 < kriz (c i) (c (i + 1)) p) :
    p ∈ convexHull ℝ S := by
  have hex : ∃ j, 1 ≤ j ∧ kriz (c 0) (c (j + 1)) p ≤ 0 := by
    refine ⟨m - 2, by omega, ?_⟩
    have h1 := h (m - 1)
    rw [show m - 1 + 1 = m by omega, hper] at h1
    rw [show m - 2 + 1 = m - 1 by omega]
    unfold kriz at *; linarith
  classical
  obtain ⟨hj1, hj⟩ := Nat.find_spec hex
  have hmin := fun k => Nat.find_min hex (m := k)
  set j := Nat.find hex
  have hj0 : 0 < kriz (c 0) (c j) p := by
    rcases Nat.lt_or_ge 1 j with h1 | h1
    · have := hmin (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      by_contra h'
      exact this ⟨by omega, not_lt.mp h'⟩
    · rw [show j = 0 + 1 by omega]; exact h 0
  refine v_trojuhelniku S (c 0) (c j) (c (j + 1)) p (hS _) (hS _) (hS _) hj0.le (h j) ?_
  unfold kriz at *; linarith
theorem krajni (A : Finset ℝ²) (v q : ℝ²) (hD : 0 < diam (A : Set ℝ²)) (hq : q ∈ A)
    (hvq : dist v q = diam (A : Set ℝ²)) : v ∉ convexHull ℝ ((A : Set ℝ²) \ {v}) := by
  have hsub : (A : Set ℝ²) \ {v} ⊆ closedBall q (diam (A : Set ℝ²)) \ {v} := fun x hx =>
    ⟨mem_closedBall.mpr (dist_le_diam_of_mem A.finite_toSet.isBounded hx.1 hq), hx.2⟩
  have hconv : Convex ℝ (closedBall q (diam (A : Set ℝ²)) \ {v}) := by
    intro x hx y hy a b ha hb hab
    refine ⟨convex_closedBall q _ hx.1 hy.1 ha hb hab, fun he => ?_⟩
    rw [mem_singleton_iff] at he
    rcases eq_or_ne x y with rfl | hxy
    · rw [← add_smul, hab, one_smul] at he; exact hx.2 he
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab; subst hab; simp at he; exact hy.2 he
    rcases hb.eq_or_lt with rfl | hb
    · rw [add_zero] at hab; subst hab; simp at he; exact hx.2 he
    have := strictConvex_closedBall ℝ q (diam (A : Set ℝ²)) hx.1 hy.1 hxy ha hb hab
    rw [he, interior_closedBall q hD.ne', mem_ball, hvq] at this
    exact lt_irrefl _ this
  exact fun h => (convexHull_min hsub hconv h).2 rfl
theorem polorovina (A : Finset ℝ²) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hD : 2 ≤ diam (A : Set ℝ²)) (a b : ℝ²) (ha : a ∈ A) (hb : b ∈ A) (hab : dist a b = 1)
    (ha' : ∃ q ∈ A, dist a q = diam (A : Set ℝ²)) (hb' : ∃ q ∈ A, dist b q = diam (A : Set ℝ²)) :
    ∃ w : ℝ², ‖w‖ = 1 ∧ ⟪b - a, w⟫_ℝ = 0 ∧ ∀ r ∈ A, r ≠ a → r ≠ b → 0 < ⟪r - a, w⟫_ℝ := by
  have he : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = 1 := by
    have h := dist_sq b a
    rw [dist_comm, hab] at h; linarith
  let n : ℝ² := !₂[-(b 1 - a 1), b 0 - a 0]
  have hn : ‖n‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [n, Fin.sum_univ_two]; linarith
  have h0 : ⟪b - a, n⟫_ℝ = 0 := by rw [inner_coord]; simp [n]; ring
  have hk : ∀ r : ℝ², ⟪r - a, n⟫_ℝ = kriz a b r := by
    intro r; rw [inner_coord]; simp [n, kriz]; ring
  have hs := side A hsep hD a b ha hb hab ha' hb'
  by_cases hall : ∀ r ∈ A, r ≠ a → r ≠ b → 0 < kriz a b r
  · exact ⟨n, hn, h0, fun r hr h1 h2 => by rw [hk]; exact hall r hr h1 h2⟩
  · push Not at hall
    obtain ⟨z, hz, za, zb, hz0⟩ := hall
    refine ⟨-n, by rw [norm_neg, hn], by rw [inner_neg_right, h0, neg_zero], fun r hr h1 h2 => ?_⟩
    have := hs z r hz hr za zb h1 h2
    rw [inner_neg_right, hk]
    unfold kriz at *
    nlinarith
theorem na_primce (A : Finset ℝ²) (a b w : ℝ²) (h0 : ⟪b - a, w⟫_ℝ = 0)
    (h : ∀ r ∈ A, r ≠ a → r ≠ b → 0 < ⟪r - a, w⟫_ℝ) (r : ℝ²) (hr : r ∈ A)
    (hl : r ∈ line[ℝ, a, b]) : r = a ∨ r = b := by
  by_contra hne
  push Not at hne
  have := h r hr hne.1 hne.2
  obtain ⟨t, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hl
  rw [AffineMap.lineMap_apply] at this
  simp [inner_smul_left, h0] at this
theorem lemmaS (A : Finset ℝ²) (hcard : 65 ≤ A.card) :
    let D := diam (A : Set ℝ²)
    let V := A.filter (∃ q ∈ A, dist · q=D)
    (∀ p∈A, ∀ q∈A, p≠q→1 ≤ dist p q)→
    (∀ v∈V, 2 ≤ (V.filter (dist v ·=1)).card)→
    (∀ v∈V, (V.filter (dist v ·=1)).card = 2) ∧
    (∀ a∈V, ∀ b∈V, dist a b=1→
      (∃ w : ℝ², ‖w‖ = 1 ∧ ⟪b-a,w⟫_ℝ=0 ∧ ∀ r∈A, r ≠ a → r ≠ b → 0 < ⟪r-a,w⟫_ℝ) ∧
      ∀ r∈A, r ∈ line[ℝ, a, b]→ r = a ∨ r = b) ∧
    (A : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²) ∧
    ConvexIndependent ℝ (Subtype.val : ↥(V : Set ℝ²) → ℝ²) ∧
    3 ≤ V.card ∧ ∃ c : ℕ → ℝ², (∀ i, c (i + V.card) = c i) ∧
      (∀ i < V.card, ∀ j < V.card, c i = c j → i = j) ∧
      (∀ x, x ∈ V ↔ ∃ i < V.card, c i = x) ∧
      ∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
        0 < kriz (c i) (c (i + 1)) r := by
  intro D V hsep hdeg
  have hD : 2 ≤ diam (A : Set ℝ²) := diam_ge_two A hcard hsep
  have hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²) := fun x =>
    Finset.mem_filter
  have hne : V.Nonempty := by
    have hA : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hz, hmax⟩ := (A ×ˢ A).exists_max_image (fun z => dist z.1 z.2) (hA.product hA)
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz
    refine ⟨z.1, (hV _).mpr ⟨h1, z.2, h2, le_antisymm
      (dist_le_diam_of_mem A.finite_toSet.isBounded h1 h2) ?_⟩⟩
    exact diam_le_of_forall_dist_le dist_nonneg fun x hx y hy =>
      hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  obtain ⟨h3, c, hper, hinj, himg, hc⟩ := rim_cycle_V A V hV hsep hD hne
    (fun v hv => by convert hdeg v hv)
  have hmem : ∀ x, x ∈ V ↔ ∃ i < V.card, c i = x := by
    intro x; conv_lhs => rw [← himg]
    simp
  have hcV : ∀ i, c i ∈ V := by
    intro i
    have hp : ∀ k, c (i % V.card + k * V.card) = c (i % V.card) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
    have := hp (i / V.card)
    rw [Nat.mod_add_div'] at this
    rw [this]
    exact (hmem _).mpr ⟨_, Nat.mod_lt _ (by omega), rfl⟩
  refine ⟨?_, ?_, ?_, ?_, h3, c, hper, hinj, hmem, hc⟩
  · intro v hv
    refine le_antisymm ?_ (hdeg v hv)
    obtain ⟨i, hi, rfl⟩ := (hmem v).mp hv
    obtain ⟨k, hk⟩ : ∃ k, c (k + 1) = c i := ⟨i + V.card - 1, by
      rw [show i + V.card - 1 + 1 = i + V.card by omega, hper]⟩
    rw [← hk]
    refine (Finset.card_le_card (t := {c k, c (k + 2)}) fun u hu => ?_).trans Finset.card_le_two
    obtain ⟨huV, hu1⟩ := Finset.mem_filter.mp hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hno
    push Not at hno
    have hA := fun x hx => ((hV x).mp hx).1
    have hne1 : ∀ x y : ℝ², dist x y = 1 → x ≠ y := by
      rintro x _ h rfl; simp at h
    have huv := (hne1 _ _ hu1).symm
    have d1 := (hc k).1
    have d2 := (hc (k + 1)).1
    have p1 := (hc k).2 u (hA u huV) hno.1 huv
    have p2 := (hc (k + 1)).2 u (hA u huV) huv hno.2
    have hs := side A hsep hD (c (k + 1)) u (hA _ (hcV _)) (hA u huV) hu1
      ((hV _).mp (hcV _)).2 ((hV u).mp huV).2 (c k) (c (k + 2)) (hA _ (hcV _)) (hA _ (hcV _))
      (hne1 _ _ d1) hno.1.symm (hne1 _ _ d2).symm hno.2.symm
    rw [show k + 1 + 1 = k + 2 by ring] at p2
    nlinarith
  · intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := (hV a).mp ha
    obtain ⟨hb1, hb2⟩ := (hV b).mp hb
    obtain ⟨w, hw, h0, h⟩ := polorovina A hsep hD a b ha1 hb1 hab ha2 hb2
    exact ⟨⟨w, hw, h0, h⟩, na_primce A a b w h0 h⟩
  · intro p hp
    by_cases hpV : p ∈ V
    · exact subset_convexHull ℝ _ hpV
    · refine v_obalu _ V.card h3 c hcV (by simpa using hper 0) p fun i => (hc i).2 p hp ?_ ?_
      · rintro rfl; exact hpV (hcV _)
      · rintro rfl; exact hpV (hcV _)
  · rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
    intro v hv h
    obtain ⟨_, q, hq, hvq⟩ := (hV v).mp hv
    exact krajni A v q (by linarith) hq hvq
      (convexHull_mono (sdiff_subset_sdiff_left fun x hx => ((hV x).mp hx).1) h)
end LemmaS
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (inner_coord dist_sq)
open LemmaS (kriz)
namespace Sirka
noncomputable def pr (θ : ℝ) (p : ℝ²) : ℝ := p 0 * cos θ + p 1 * sin θ
theorem pr_eq_inner (θ : ℝ) (p : ℝ²) : pr θ p = ⟪p, !₂[cos θ, sin θ]⟫_ℝ := by
  rw [inner_coord]; simp [pr]
noncomputable def sirka (A : Finset ℝ²) (hA : A.Nonempty) (θ : ℝ) : ℝ := A.sup' hA (pr θ) - A.inf' hA (pr θ)
theorem bez_krizeni (a b x y : ℝ²) (u0 u1 t : ℝ)
    (h1 : 0 < kriz a b x) (h2 : 0 ≤ kriz a b y) (h3 : 0 < kriz x y a) (h4 : 0 ≤ kriz x y b)
    (ha : a 0 * u0 + a 1 * u1 < t) (hb : t < b 0 * u0 + b 1 * u1)
    (hx : x 0 * u0 + x 1 * u1 < t) (hy : t < y 0 * u0 + y 1 * u1) : False := by
  have key : (y 0 * u0 + y 1 * u1 - t) * kriz a b x + (t - (x 0 * u0 + x 1 * u1)) * kriz a b y
      + (b 0 * u0 + b 1 * u1 - t) * kriz x y a + (t - (a 0 * u0 + a 1 * u1)) * kriz x y b = 0 := by
    unfold kriz; ring
  have := mul_pos (sub_pos.mpr hy) h1
  have := mul_nonneg (sub_pos.mpr hx).le h2
  have := mul_pos (sub_pos.mpr hb) h3
  have := mul_nonneg (sub_pos.mpr ha).le h4
  linarith
theorem var_le (f : ℕ → ℝ) (m : ℕ) (mn mx : ℝ) (hb : ∀ i, mn ≤ f i ∧ f i ≤ mx)
    (hd : ∀ i < m, ∀ j < m, i ≠ j → ∀ t, f i < t → t < f (i + 1) → f j < t → t < f (j + 1) →
      False) :
    ∑ i ∈ Finset.range m, max (f (i + 1) - f i) 0 ≤ mx - mn := by
  have hmm : 0 ≤ mx - mn := sub_nonneg.mpr ((hb 0).1.trans (hb 0).2)
  have h1 : volume (⋃ i ∈ Finset.range m, Ioo (f i) (f (i + 1)))
      = ∑ i ∈ Finset.range m, volume (Ioo (f i) (f (i + 1))) :=
    measure_biUnion_finset (fun i hi j hj hij => Set.disjoint_left.mpr fun t h1 h2 =>
      hd i (Finset.mem_range.mp (Finset.mem_coe.mp hi)) j (Finset.mem_range.mp (Finset.mem_coe.mp hj))
        hij t h1.1 h1.2 h2.1 h2.2)
      (fun _ _ => measurableSet_Ioo)
  have h2 : volume (⋃ i ∈ Finset.range m, Ioo (f i) (f (i + 1))) ≤ volume (Icc mn mx) :=
    measure_mono (Set.iUnion₂_subset fun i _ x hx =>
      ⟨(hb i).1.trans hx.1.le, hx.2.le.trans (hb (i + 1)).2⟩)
  have h3 : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x => by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  have h4 : ∑ i ∈ Finset.range m, volume (Ioo (f i) (f (i + 1)))
      = ENNReal.ofReal (∑ i ∈ Finset.range m, max (f (i + 1) - f i) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _)]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.volume_Ioo, h3]
  rw [h1, h4, Real.volume_Icc] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hmm).mp h2
theorem var_abs_le (f : ℕ → ℝ) (m : ℕ) (mn mx : ℝ) (hb : ∀ i, mn ≤ f i ∧ f i ≤ mx)
    (hu : ∀ i < m, ∀ j < m, i ≠ j → ∀ t, f i < t → t < f (i + 1) → f j < t → t < f (j + 1) →
      False)
    (hdn : ∀ i < m, ∀ j < m, i ≠ j → ∀ t, f (i + 1) < t → t < f i → f (j + 1) < t → t < f j →
      False) :
    ∑ i ∈ Finset.range m, |f (i + 1) - f i| ≤ 2 * (mx - mn) := by
  have h1 := var_le f m mn mx hb hu
  have h2 : ∑ i ∈ Finset.range m, max (-f (i + 1) - -f i) 0 ≤ -mn - -mx :=
    var_le (fun i => -f i) m (-mx) (-mn)
      (fun i => ⟨neg_le_neg (hb i).2, neg_le_neg (hb i).1⟩)
      (fun i hi j hj hij t a b c d => hdn i hi j hj hij (-t) (by linarith) (by linarith)
        (by linarith) (by linarith))
  have h3 : ∀ x y : ℝ, |x - y| = max (x - y) 0 + max (-x - -y) 0 := fun x y => by
    rcases le_total (x - y) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  calc ∑ i ∈ Finset.range m, |f (i + 1) - f i|
      = ∑ i ∈ Finset.range m, max (f (i + 1) - f i) 0
        + ∑ i ∈ Finset.range m, max (-f (i + 1) - -f i) 0 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => h3 _ _
    _ ≤ 2 * (mx - mn) := by linarith
theorem var_abs_ge (f : ℕ → ℝ) (m a b : ℕ) (hper : f m = f 0) (hab : a ≤ b) (hbm : b ≤ m) :
    2 * |f b - f a| ≤ ∑ i ∈ Finset.range m, |f (i + 1) - f i| := by
  have t : ∀ n, ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := Finset.sum_range_sub f
  have s1 : ∑ i ∈ Finset.Ico a b, |f (i + 1) - f i| = ∑ i ∈ Finset.range b, |f (i + 1) - f i|
      - ∑ i ∈ Finset.range a, |f (i + 1) - f i| := Finset.sum_Ico_eq_sub _ hab
  have s2 : ∑ i ∈ Finset.Ico b m, |f (i + 1) - f i| = ∑ i ∈ Finset.range m, |f (i + 1) - f i|
      - ∑ i ∈ Finset.range b, |f (i + 1) - f i| := Finset.sum_Ico_eq_sub _ hbm
  have t1 : ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
    rw [Finset.sum_Ico_eq_sub _ hab, t, t]; ring
  have t2 : ∑ i ∈ Finset.Ico b m, (f (i + 1) - f i) = f 0 - f b := by
    rw [Finset.sum_Ico_eq_sub _ hbm, t, t, hper]; ring
  have a0 : |∑ i ∈ Finset.range a, (f (i + 1) - f i)| ≤ ∑ i ∈ Finset.range a, |f (i + 1) - f i| :=
    Finset.abs_sum_le_sum_abs _ _
  have a1 : |∑ i ∈ Finset.Ico a b, (f (i + 1) - f i)| ≤ ∑ i ∈ Finset.Ico a b, |f (i + 1) - f i| :=
    Finset.abs_sum_le_sum_abs _ _
  have a2 : |∑ i ∈ Finset.Ico b m, (f (i + 1) - f i)| ≤ ∑ i ∈ Finset.Ico b m, |f (i + 1) - f i| :=
    Finset.abs_sum_le_sum_abs _ _
  rw [t] at a0
  rw [t1] at a1
  rw [t2] at a2
  have e : |f b - f a| ≤ |f a - f 0| + |f 0 - f b| := by
    rw [abs_sub_comm (f b) (f a)]
    calc |f a - f b| = |(f a - f 0) + (f 0 - f b)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  linarith
theorem int_abs_cos : ∫ θ in (0:ℝ)..π, |cos θ| = 2 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ => |cos θ|) volume a b := fun a b =>
    (continuous_abs.comp continuous_cos).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π / 2)) (hi (π / 2) π)]
  have h1 : ∫ θ in (0:ℝ)..π / 2, |cos θ| = ∫ θ in (0:ℝ)..π / 2, cos θ :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by positivity)] at hx
      exact abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩)
  have h2 : ∫ θ in π / 2..π, |cos θ| = ∫ θ in π / 2..π, -cos θ :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by linarith [pi_pos])] at hx
      exact abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2, pi_pos]))
  rw [h1, h2, intervalIntegral.integral_neg, integral_cos, integral_cos]
  simp; norm_num
theorem int_abs_lin (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ∫ θ in (0:ℝ)..π, |a * cos θ + b * sin θ| = 2 := by
  obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff ⟨a, b⟩).mp (by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    show √(a ^ 2 + b ^ 2) = 1
    rw [h, Real.sqrt_one])
  have ha : a = cos φ := by
    have := congrArg Complex.re hφ
    rw [Complex.exp_ofReal_mul_I_re] at this; exact this.symm
  have hb : b = sin φ := by
    have := congrArg Complex.im hφ
    rw [Complex.exp_ofReal_mul_I_im] at this; exact this.symm
  have e : ∀ θ, |a * cos θ + b * sin θ| = (fun x => |cos x|) (θ - φ) := fun θ => by
    rw [ha, hb]; show _ = |cos (θ - φ)|; rw [cos_sub]; congr 1; ring
  have hp : Function.Periodic (fun x => |cos x|) π := fun x => by simp [cos_add_pi]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_sub_right (fun x => |cos x|) φ]
  have := hp.intervalIntegral_add_eq (0 - φ) 0
  rw [show (0:ℝ) - φ + π = π - φ by ring, zero_add] at this
  rw [this]; exact int_abs_cos
theorem int_strana (a b : ℝ²) (h : dist a b = 1) : ∫ θ in (0:ℝ)..π, |pr θ b - pr θ a| = 2 := by
  have h2 := dist_sq a b
  rw [h] at h2
  have e : ∀ θ, |pr θ b - pr θ a| = |(b 0 - a 0) * cos θ + (b 1 - a 1) * sin θ| := fun θ => by
    unfold pr; congr 1; ring
  simp_rw [e]
  exact int_abs_lin _ _ (by nlinarith)
theorem sirka_le (A : Finset ℝ²) (hA : A.Nonempty) (θ : ℝ) :
    sirka A hA θ ≤ diam (A : Set ℝ²) := by
  obtain ⟨p, hp, h1⟩ := Finset.exists_mem_eq_sup' hA (pr θ)
  obtain ⟨q, hq, h2⟩ := Finset.exists_mem_eq_inf' hA (pr θ)
  unfold sirka
  rw [h1, h2]
  refine le_trans ?_ (dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
  have h3 := dist_sq p q
  have key : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 - (pr θ p - pr θ q) ^ 2
      = ((p 0 - q 0) * sin θ - (p 1 - q 1) * cos θ) ^ 2 := by
    unfold pr
    linear_combination (-((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)) * sin_sq_add_cos_sq θ
  by_contra hlt
  push Not at hlt
  nlinarith [dist_nonneg (x := p) (y := q),
    sq_nonneg ((p 0 - q 0) * sin θ - (p 1 - q 1) * cos θ)]
theorem sirka_spojita (A : Finset ℝ²) (hA : A.Nonempty) : Continuous (sirka A hA) := by
  unfold sirka
  exact (Continuous.finset_sup'_apply hA fun p _ => by unfold pr; fun_prop).sub
    (Continuous.finset_inf'_apply hA fun p _ => by unfold pr; fun_prop)
theorem c_mem (A V : Finset ℝ²) (m : ℕ) (hm : 0 < m) (c : ℕ → ℝ²) (hper : ∀ i, c (i + m) = c i)
    (hV : ∀ x, x ∈ V ↔ ∃ i < m, c i = x) (hVA : V ⊆ A) (i : ℕ) : c i ∈ A := by
  have hp : ∀ k, c (i % m + k * m) = c (i % m) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
  have := hp (i / m)
  rw [Nat.mod_add_div'] at this
  rw [this]
  exact hVA ((hV _).mpr ⟨_, Nat.mod_lt _ hm, rfl⟩)
theorem kriz_nonneg (A : Finset ℝ²) (a b r : ℝ²) (hr : r ∈ A)
    (h : ∀ r ∈ A, r ≠ a → r ≠ b → 0 < kriz a b r) : 0 ≤ kriz a b r := by
  by_cases h1 : r = a
  · rw [h1]; unfold kriz; nlinarith
  by_cases h2 : r = b
  · rw [h2]; unfold kriz; nlinarith
  exact (h r hr h1 h2).le
theorem dve_sirky (A V : Finset ℝ²) (hA : A.Nonempty) (m : ℕ) (hm : 0 < m) (c : ℕ → ℝ²)
    (hper : ∀ i, c (i + m) = c i) (hinj : ∀ i < m, ∀ j < m, c i = c j → i = j)
    (hV : ∀ x, x ∈ V ↔ ∃ i < m, c i = x) (hVA : V ⊆ A)
    (hull : (A : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²))
    (hc : ∀ i, ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) → 0 < kriz (c i) (c (i + 1)) r) (θ : ℝ) :
    ∑ i ∈ Finset.range m, |pr θ (c (i + 1)) - pr θ (c i)| = 2 * sirka A hA θ := by
  have hcA := c_mem A V m hm c hper hV hVA
  set f : ℕ → ℝ := fun i => pr θ (c i) with hf
  have hkn : ∀ i j, 0 ≤ kriz (c i) (c (i + 1)) (c j) := fun i j =>
    kriz_nonneg A _ _ _ (hcA j) (hc i)
  refine le_antisymm ?_ ?_
  ·
    refine var_abs_le f m _ _ (fun i => ⟨Finset.inf'_le (pr θ) (hcA i), Finset.le_sup' (pr θ) (hcA i)⟩) ?_ ?_
    · intro i hi j hj hij t a1 a2 b1 b2
      refine bez_krizeni (c i) (c (i + 1)) (c j) (c (j + 1)) (cos θ) (sin θ) t
        (hc i _ (hcA j) (fun h => hij (hinj j hj i hi h).symm) fun h => ?_) (hkn i (j + 1))
        (hc j _ (hcA i) (fun h => hij (hinj i hi j hj h)) fun h => ?_) (hkn j (i + 1))
        a1 a2 b1 b2
      · simp only [hf] at a2 b1; rw [h] at b1; linarith
      · simp only [hf] at a1 b2; rw [h] at a1; linarith
    · intro i hi j hj hij t a1 a2 b1 b2
      simp only [hf, pr] at a1 a2 b1 b2
      refine bez_krizeni (c i) (c (i + 1)) (c j) (c (j + 1)) (-cos θ) (-sin θ) (-t)
        (hc i _ (hcA j) (fun h => hij (hinj j hj i hi h).symm) fun h => ?_) (hkn i (j + 1))
        (hc j _ (hcA i) (fun h => hij (hinj i hi j hj h)) fun h => ?_) (hkn j (i + 1))
        (by linarith) (by linarith) (by linarith) (by linarith)
      · rw [h] at b2; linarith
      · rw [h] at a2; linarith
  ·
    have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
    obtain ⟨ia, hia, hia'⟩ := Finset.exists_mem_eq_sup' hne f
    obtain ⟨ib, hib, hib'⟩ := Finset.exists_mem_eq_inf' hne f
    have hlin : IsLinearMap ℝ (pr θ) :=
      ⟨fun x y => by simp [pr]; ring, fun k x => by simp [pr]; ring⟩
    have hsup : A.sup' hA (pr θ) ≤ f ia := Finset.sup'_le _ _ fun p hp => by
      have hs : (V : Set ℝ²) ⊆ {x | pr θ x ≤ f ia} := fun x hx => by
        obtain ⟨i, hi, rfl⟩ := (hV x).mp hx
        rw [← hia']; exact Finset.le_sup' f (Finset.mem_range.mpr hi)
      exact convexHull_min hs (convex_halfSpace_le hlin _) (hull hp)
    have hinf : f ib ≤ A.inf' hA (pr θ) := Finset.le_inf' _ _ fun p hp => by
      have hs : (V : Set ℝ²) ⊆ {x | f ib ≤ pr θ x} := fun x hx => by
        obtain ⟨i, hi, rfl⟩ := (hV x).mp hx
        rw [← hib']; exact Finset.inf'_le f (Finset.mem_range.mpr hi)
      exact convexHull_min hs (convex_halfSpace_ge hlin _) (hull hp)
    have hper0 : f m = f 0 := by
      have := hper 0
      rw [zero_add] at this
      simp only [hf, this]
    have hia2 := (Finset.mem_range.mp hia).le
    have hib2 := (Finset.mem_range.mp hib).le
    have hv : 2 * |f ia - f ib| ≤ ∑ i ∈ Finset.range m, |f (i + 1) - f i| := by
      rcases le_total ia ib with h | h
      · rw [abs_sub_comm]; exact var_abs_ge f m ia ib hper0 h hib2
      · exact var_abs_ge f m ib ia hper0 h hia2
    have := le_abs_self (f ia - f ib)
    unfold sirka
    linarith
theorem int_sirka (A V : Finset ℝ²) (hA : A.Nonempty) (m : ℕ) (hm : 0 < m) (c : ℕ → ℝ²)
    (hper : ∀ i, c (i + m) = c i) (hinj : ∀ i < m, ∀ j < m, c i = c j → i = j)
    (hV : ∀ x, x ∈ V ↔ ∃ i < m, c i = x) (hVA : V ⊆ A)
    (hull : (A : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²))
    (hc : ∀ i, ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) → 0 < kriz (c i) (c (i + 1)) r)
    (hd : ∀ i, dist (c i) (c (i + 1)) = 1) :
    ∫ θ in (0:ℝ)..π, sirka A hA θ = m := by
  have e : ∀ θ, sirka A hA θ
      = (1 / 2) * ∑ i ∈ Finset.range m, |pr θ (c (i + 1)) - pr θ (c i)| := fun θ => by
    rw [dve_sirky A V hA m hm c hper hinj hV hVA hull hc θ]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [int_strana _ _ (hd _)]
    simp
    ring
  · intro i _
    exact Continuous.intervalIntegrable (by unfold pr; fun_prop) _ _
theorem sirka_schodek (A : Finset ℝ²) (hcard : 65 ≤ A.card) (hA : A.Nonempty) :
    let D := diam (A : Set ℝ²)
    let V := A.filter (∃ q ∈ A, dist · q=D)
    (∀ p∈A, ∀ q∈A, p≠q→1 ≤ dist p q)→
    (∀ v∈V, 2 ≤ (V.filter (dist v ·=1)).card)→
    (∀ θ, sirka A hA θ ≤ D) ∧ ∫ θ in (0:ℝ)..π, sirka A hA θ = V.card ∧
      (π * D - 1 < V.card → ∫ θ in (0:ℝ)..π, (D - sirka A hA θ) < 1) := by
  intro D V hsep hdeg
  obtain ⟨-, -, hull, -, h3, c, hper, hinj, hmem, hc⟩ := LemmaS.lemmaS A hcard hsep hdeg
  have hint := int_sirka A V hA V.card (lt_of_lt_of_le (by norm_num) h3) c hper hinj hmem (Finset.filter_subset _ _)
    hull (fun i => (hc i).2) (fun i => (hc i).1)
  refine ⟨sirka_le A hA, hint, fun h => ?_⟩
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((sirka_spojita A hA).intervalIntegrable _ _), hint, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  linarith
end Sirka
end
section
namespace Rafek
open Real EuclideanGeometry Set
open scoped NNReal
open LemmaS (kriz)
open Sirka (pr)
variable {A : Finset ℝ²} {m : ℕ} {c : ℕ → ℝ²}
variable (hA : A.Nonempty)
theorem pr_le_norm (x : ℝ) (p : ℝ²) : |pr x p| ≤ ‖p‖ := by
  rw [Sirka.pr_eq_inner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [EuclideanSpace.norm_eq !₂[cos x, sin x]]; simp
theorem pr_diff (p : ℝ²) (x y : ℝ) : |pr x p - pr y p| ≤ ‖p‖ * |x - y| := by
  have hd : ∀ z, HasDerivAt (fun x => pr x p) (har (p 1) (-p 0) z) z := fun z => har_deriv _ _ z
  have hb : ∀ z ∈ univ, ‖deriv (fun x => pr x p) z‖ ≤ ‖p‖ := fun z _ => by
    rw [(hd z).deriv, Real.norm_eq_abs]
    have := pr_le_norm (z + π / 2) p
    rwa [show pr (z + π / 2) p = har (p 1) (-p 0) z by
      unfold pr har; rw [cos_add_pi_div_two, sin_add_pi_div_two]; ring] at this
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => (hd z).differentiableAt) hb
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using this
end Rafek
end
section
namespace Rafek
open Real Set MeasureTheory InnerProductGeometry
open scoped NNReal InnerProductSpace EuclideanGeometry
open LemmaS (kriz)
open Sirka (pr)
variable {A : Finset ℝ²} {m : ℕ} {c : ℕ → ℝ²} (hA : A.Nonempty)
theorem pr_sub (x : ℝ) (p z : ℝ²) : pr x (p - z) = pr x p - pr x z := by
  unfold pr; simp; ring
end Rafek
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace VetaL
open Most Kostra
open scoped Classical
variable {A V I C : Finset ℝ²}
theorem male_int {g : ℝ → ℝ} {D : ℝ} (hD : 0 < D) (hc : Continuous g) (h0 : ∀ x, 0 ≤ g x)
    (h1 : ∀ x, g x ≤ D) (hl : ∀ x y, g x ≤ g y + D * |x - y|) (hi : ∫ x in (0:ℝ)..π, g x < 1)
    {t : ℝ} (ht : t ∈ Icc 0 π) : g t < 2 * √D := by
  by_contra! hG
  have hs := sqrt_pos.mpr hD
  have hs2 := sq_sqrt hD.le
  set G := g t with hGd
  have hG0 : 0 < G := by linarith
  set L := G / (2 * D) with hL
  have hLD : L * (2 * D) = G := by rw [hL]; field_simp
  have hL0 : 0 < L := by positivity
  have hL1 : L ≤ 1 / 2 := by have := h1 t; nlinarith
  have hp := pi_gt_three
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a, 0 ≤ a ∧ a + L ≤ π ∧ ∀ x ∈ Icc a (a + L), |t - x| ≤ L := by
    rcases le_total t (π / 2) with h | h
    · exact ⟨t, ht.1, by linarith, fun x hx => abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
    · exact ⟨t - L, by linarith, by linarith [ht.2],
        fun x hx => abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  have i1 : ∫ x in a..(a + L), G / 2 ≤ ∫ x in a..(a + L), g x := by
    refine intervalIntegral.integral_mono_on (by linarith) (by simp) (hc.intervalIntegrable _ _)
      fun x hx => ?_
    have := hl t x
    have := mul_le_mul_of_nonneg_left (ha x hx) hD.le
    linarith
  have i2 : ∫ x in a..(a + L), g x ≤ ∫ x in (0:ℝ)..π, g x :=
    intervalIntegral.integral_mono_interval ha0 (by linarith) ha1
      (Filter.Eventually.of_forall h0) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at i1
  nlinarith
theorem sirka_lip (A : Finset ℝ²) (hA : A.Nonempty) (x y : ℝ) :
    Sirka.sirka A hA y ≤ Sirka.sirka A hA x + diam (A : Set ℝ²) * |x - y| := by
  obtain ⟨p, hp, h1⟩ := Finset.exists_mem_eq_sup' hA (Sirka.pr y)
  obtain ⟨q, hq, h2⟩ := Finset.exists_mem_eq_inf' hA (Sirka.pr y)
  have h3 := Finset.le_sup' (Sirka.pr x) hp
  have h4 := Finset.inf'_le (Sirka.pr x) hq
  have h5 := Rafek.pr_diff (p - q) y x
  have h6 : ‖p - q‖ ≤ diam (A : Set ℝ²) := by
    rw [← dist_eq_norm]; exact dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  have h7 := mul_le_mul_of_nonneg_right h6 (abs_nonneg (y - x))
  rw [Rafek.pr_sub, Rafek.pr_sub] at h5
  rw [abs_sub_comm x y]
  unfold Sirka.sirka
  rw [h1, h2]
  linarith [(abs_le.mp h5).2]
theorem uhel_pul {n : ℝ²} (hn : ‖n‖ = 1) : ∃ θ ∈ Icc 0 π,
    (∀ x, Sirka.pr θ x = ⟪x, n⟫_ℝ) ∨ ∀ x, Sirka.pr θ x = -⟪x, n⟫_ℝ := by
  have h1 := (Pasy.nc n).mp hn
  have h2 : |n 0| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg (n 1)])
  obtain ⟨h2, h3⟩ := abs_le.mp h2
  rcases le_total 0 (n 1) with h | h
  · refine ⟨arccos (n 0), ⟨arccos_nonneg _, arccos_le_pi _⟩, .inl fun x => ?_⟩
    rw [Sirka.pr, cos_arccos h2 h3, sin_arccos, show 1 - n 0 ^ 2 = n 1 ^ 2 by linarith, sqrt_sq h,
      Pasy.ic]
  · refine ⟨arccos (-n 0), ⟨arccos_nonneg _, arccos_le_pi _⟩, .inr fun x => ?_⟩
    rw [Sirka.pr, cos_arccos (by linarith) (by linarith), sin_arccos,
      show 1 - (-n 0) ^ 2 = (-n 1) ^ 2 by linarith, sqrt_sq (by linarith), Pasy.ic]
    ring
theorem rafek (h : Sit A V I C) {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (h65 : 65 ≤ A.card) (hm : π * diam (A : Set ℝ²) - 1 < V.card) :
    (V.card : ℝ) ≤ π * diam (A : Set ℝ²) ∧ (A : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²) ∧
    ∀ {c : ℝ²} {δ : ℝ}, Blizko V (diam (A : Set ℝ²)) δ c → ∀ d ∈ O,
      (1 / 2 - δ) * diam (A : Set ℝ²) - 2 * √(diam (A : Set ℝ²)) ≤ ⟪c - d.1.1, norm d⟫_ℝ := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hD : 0 < diam (A : Set ℝ²) := by linarith [h.two_le]
  have s := Sirka.sirka_schodek A h65 hA
  have l := LemmaS.lemmaS A h65
  dsimp only at s l
  generalize hW : A.filter (fun x => ∃ q ∈ A, dist x q = diam (A : Set ℝ²)) = W at s l
  obtain rfl : W = V := by ext x; rw [← hW, Finset.mem_filter, h.hV]
  obtain ⟨s1, s2, s3⟩ := s h.sep h.deg
  have s3 := s3 hm
  have hull := (l h.sep h.deg).2.2.1
  refine ⟨?_, hull, fun {c δ} hc d hd => ?_⟩
  · have ic : IntervalIntegrable (fun _ => diam (A : Set ℝ²)) MeasureTheory.volume 0 π :=
      intervalIntegrable_const
    have := intervalIntegral.integral_mono_on pi_pos.le
      ((Sirka.sirka_spojita A hA).intervalIntegrable 0 π) ic fun x _ => s1 x
    rw [s2, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    exact this
  · have hn : ‖norm d‖ = 1 := norma_nor d
    obtain ⟨θ, hθ, hpr⟩ := uhel_pul hn
    have key := male_int (g := fun x => diam (A : Set ℝ²) - Sirka.sirka A hA x) hD
      (continuous_const.sub (Sirka.sirka_spojita A hA)) (fun x => sub_nonneg.mpr (s1 x))
      (fun x => by
        have : 0 ≤ Sirka.sirka A hA x := sub_nonneg.mpr
          ((Finset.inf'_le _ hA.choose_spec).trans (Finset.le_sup' _ hA.choose_spec))
        linarith)
      (fun x y => by have := sirka_lip A hA x y; linarith) s3 hθ
    have lo : ∀ x ∈ A, ⟪d.1.1, norm d⟫_ℝ ≤ ⟪x, norm d⟫_ℝ := fun x hx => by
      have := h.nor_rafek hO hd (convexHull_mono (fun v hv => h.VC v hv) (hull hx))
      rw [inner_sub_left] at this
      exact sub_nonneg.mp this
    have hi : ∀ x ∈ A, ⟪x, norm d⟫_ℝ ≤ ⟪c, norm d⟫_ℝ + (1 / 2 + δ) * diam (A : Set ℝ²) := by
      intro x hx
      have cv : Convex ℝ {x : ℝ² | ⟪x, norm d⟫_ℝ ≤ ⟪c, norm d⟫_ℝ + (1 / 2 + δ) * diam (A : Set ℝ²)} :=
        convex_halfSpace_le ⟨fun x y => inner_add_left x y _, fun r x => by
          rw [real_inner_smul_left]; rfl⟩ _
      refine convexHull_min (fun v hv => ?_) cv (hull hx)
      have h1 := real_inner_le_norm (v - c) (norm d)
      rw [hn, mul_one, ← dist_eq_norm, inner_sub_left] at h1
      have h2 := (abs_le.mp (hc v hv)).2
      show ⟪v, norm d⟫_ℝ ≤ _
      linarith
    have w : Sirka.sirka A hA θ ≤
        ⟪c, norm d⟫_ℝ + (1 / 2 + δ) * diam (A : Set ℝ²) - ⟪d.1.1, norm d⟫_ℝ := by
      unfold Sirka.sirka
      rcases hpr with hpr | hpr
      · have a := Finset.sup'_le hA (Sirka.pr θ) fun x hx => (hpr x).trans_le (hi x hx)
        have b := Finset.le_inf' hA (Sirka.pr θ) fun x hx => (lo x hx).trans_eq (hpr x).symm
        linarith
      · have a := Finset.sup'_le hA (Sirka.pr θ) fun x hx =>
          (hpr x).trans_le (neg_le_neg (lo x hx))
        have b := Finset.le_inf' hA (Sirka.pr θ) fun x hx =>
          (neg_le_neg (hi x hx)).trans_eq (hpr x).symm
        linarith
    rw [inner_sub_left]
    linarith
end VetaL
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace VetaL
open Most Kostra
open scoped Classical
variable {A V I C : Finset ℝ²}
noncomputable def kon {C : Finset ℝ²} (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) :
    Finset {z // z ∈ contactDarts C} :=
  Finset.univ.filter fun d => Konec hsep O d ∧ d ∉ O
theorem mem_kon {hsep : Sep C} {O : Finset {z // z ∈ contactDarts C}} {d : {z // z ∈ contactDarts C}} :
    d ∈ kon hsep O ↔ Konec hsep O d ∧ d ∉ O := by simp [kon]
theorem orb_eq {hsep : Sep C} {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    orbitOf (CombMap.phi (mapa C hsep)) d = f := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  exact (H1Planar.orbitOf_eq_iff _).mpr ((H1Planar.mem_orbitOf_iff _).mp hd).symm
theorem self_orb (hsep : Sep C) (d : {z // z ∈ contactDarts C}) :
    d ∈ orbitOf (CombMap.phi (mapa C hsep)) d := (H1Planar.mem_orbitOf_iff _).mpr .rfl
section
variable (h : Sit A V I C)
  (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
include htri hO
theorem mem_hvezdy {f : Finset {z // z ∈ contactDarts C}} : f ∈ hvezdy h.sepC O ↔
    f ∈ orbitsOf (CombMap.phi (mapa C h.sepC)) ∧ f ≠ O ∧ 5 ≤ f.card := by
  simp only [hvezdy, Finset.mem_filter, Finset.mem_erase]; tauto
theorem kon_hvezda {d : {z // z ∈ contactDarts C}} :
    d ∈ kon h.sepC O ↔ orbitOf (CombMap.phi (mapa C h.sepC)) d ∈ hvezdy h.sepC O := by
  have e : d ∈ O ↔ orbitOf (CombMap.phi (mapa C h.sepC)) d = O :=
    ⟨orb_eq hO.1, fun e => e ▸ self_orb h.sepC d⟩
  rw [mem_kon, h.konec_iff htri, mem_hvezdy h htri hO, e]
  have : orbitOf (CombMap.phi (mapa C h.sepC)) d ∈ orbitsOf (CombMap.phi (mapa C h.sepC)) :=
    (H1Planar.mem_orbitsOf_iff _).mpr ⟨d, rfl⟩
  tauto
theorem soucet_kon (g : {z // z ∈ contactDarts C} → ℝ) :
    ∑ d ∈ kon h.sepC O, g d = ∑ f ∈ hvezdy h.sepC O, ∑ d ∈ f, g d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun d => orbitOf (CombMap.phi (mapa C h.sepC)) d)
    fun d hd => (kon_hvezda h htri hO).mp hd]
  refine Finset.sum_congr rfl fun f hf => Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, rfl⟩; exact self_orb h.sepC d
  · intro hd
    have e := orb_eq ((mem_hvezdy h htri hO).mp hf).1 hd
    exact ⟨(kon_hvezda h htri hO).mpr (e ▸ hf), e⟩
theorem exc_eq : (exc h.sepC O : ℝ) = ∑ f ∈ hvezdy h.sepC O, ((f.card : ℝ) - 4) := by
  unfold exc hvezdy
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun f hf => ?_
  split_ifs with h5
  · rfl
  · have := A5_ctyri h htri (Finset.mem_erase.mp hf).2
    have e : f.card = 4 := by omega
    rw [e]; norm_num
end
end VetaL
end
section
open Set Metric EuclideanGeometry MeasureTheory Real
open scoped InnerProductSpace BigOperators ENNReal
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
variable {A V I C : Finset ℝ²}
section Sit
variable {h : Sit A V I C} {O : Finset {z // z ∈ contactDarts C}}
theorem hustota (hv : Vst A V I C h O) : π * diam (A : Set ℝ²) ^ 2 / 4 ≤ A.card * (√3 / 2) := by
  have h1 : diam (A : Set ℝ²) ≤ √(2 * √3 / π * A.card) := by linarith [hv.hust]
  have h2 := pow_le_pow_left₀ diam_nonneg h1 2
  rw [sq_sqrt (by positivity)] at h2
  calc π * diam (A : Set ℝ²) ^ 2 / 4 ≤ π * (2 * √3 / π * A.card) / 4 := by gcongr
    _ = A.card * (√3 / 2) := by field_simp; ring
end Sit
end Kostra
end
section
open Set Metric EuclideanGeometry MeasureTheory Real
open scoped InnerProductSpace BigOperators ENNReal
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
variable {A V I C : Finset ℝ²} {h : Sit A V I C} {O : Finset {z // z ∈ contactDarts C}}
theorem velke_n (hv : Vst A V I C h O) (hD : 10 ≤ diam (A : Set ℝ²)) : 65 ≤ A.card := by
  have h1 := hustota hv
  have h2 : √3 ≤ 2 := by rw [sqrt_le_left two_pos.le]; norm_num
  have h3 : (65 : ℝ) ≤ A.card := by
    have := pi_gt_three
    have h4 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h2 h4, mul_self_nonneg (diam (A : Set ℝ²) - 10)]
  exact_mod_cast h3
end Kostra
end
section
open Set Metric EuclideanGeometry Osy MeasureTheory Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Mezera
open Most Kostra
open scoped Classical
theorem kruh_pol {T : Set ℝ²} {c n : ℝ²} {ρ H : ℝ} (hρ : 0 < ρ) (hB : ball c ρ ⊆ T) (hn : ‖n‖ = 1)
    (h : ∀ y ∈ T, ⟪y - c, n⟫_ℝ ≤ H) : ρ ≤ H := by
  have H0 : 0 ≤ H := by simpa using h c (hB (mem_ball_self hρ))
  by_contra! g
  have := h (c + ((H + ρ) / 2) • n) (hB (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]; linarith))
  rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at this
  linarith
theorem kruh_dal {T : Set ℝ²} (hT : Bornology.IsBounded T) {c x : ℝ²} {ρ : ℝ} (hρ : 0 < ρ)
    (hB : ball c ρ ⊆ T) (hx : x ∈ T) : ‖x - c‖ ≤ diam T - ρ := by
  rcases eq_or_ne (x - c) 0 with e | e
  · have := kruh_pol (n := !₂[1, 0]) (H := diam T) hρ hB (by rw [Pasy.nc]; simp) fun y hy => by
      refine (real_inner_le_norm _ _).trans ?_
      rw [show ‖(!₂[1, 0] : ℝ²)‖ = 1 by rw [Pasy.nc]; simp, mul_one, ← dist_eq_norm]
      exact dist_le_diam_of_mem hT hy (hB (mem_ball_self hρ))
    rw [e, norm_zero]; linarith
  have n0 := norm_pos_iff.mpr e
  have := kruh_pol (n := -((‖x - c‖)⁻¹ • (x - c))) (H := diam T - ‖x - c‖) hρ hB
    (by rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']) fun y hy => by
      have a := dist_le_diam_of_mem hT hx hy
      have b := real_inner_le_norm (x - y) ((‖x - c‖)⁻¹ • (x - c))
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne', mul_one] at b
      rw [dist_eq_norm] at a
      have d : ⟪x - y, (‖x - c‖)⁻¹ • (x - c)⟫_ℝ =
          ‖x - c‖ + ⟪y - c, -((‖x - c‖)⁻¹ • (x - c))⟫_ℝ := by
        rw [show x - y = (x - c) - (y - c) by abel, inner_sub_left, inner_neg_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp; ring
      linarith
  linarith
theorem okno_bod {n m w : ℝ²} {D : ℝ} (hD : 0 < D) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (h1 : ‖w‖ ≤ 505 / 1000 * D) (h2 : 495 / 1000 * D ≤ ⟪w, n⟫_ℝ) (h3 : 0 ≤ ⟪w, m⟫_ℝ)
    (h4 : |⟪w, Polar.J m⟫_ℝ| ≤ D / 10) : √3 / 2 < ⟪n, m⟫_ℝ := by
  have s3 : √3 < 1.74 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have a := lagrange w n
  have b := lagrange w m
  rw [hn] at a
  rw [hm] at b
  have e : ‖w‖ ^ 2 * ⟪n, m⟫_ℝ = ⟪w, n⟫_ℝ * ⟪w, m⟫_ℝ + dt w n * dt w m := by
    rw [nsq]; simp only [Pasy.ic, dt]; ring
  have j : dt w m = -⟪w, Polar.J m⟫_ℝ := by simp [Pasy.ic, dt, Polar.J]; ring
  have w1 := pow_le_pow_left₀ (norm_nonneg w) h1 2
  have w2 := pow_le_pow_left₀ (by positivity) h2 2
  have t2 : dt w m ^ 2 ≤ (D / 10) ^ 2 := by rw [j, neg_sq]; exact sq_le_sq' (abs_le.mp h4).1 (abs_le.mp h4).2
  have m1 : 48 / 100 * D ≤ ⟪w, m⟫_ℝ := by
    refine le_of_sq_le_sq ?_ h3
    nlinarith [sq_nonneg (dt w n)]
  have p := mul_le_mul h2 m1 (by positivity) (by nlinarith)
  have q : -(D ^ 2 / 100) ≤ dt w n * dt w m := by nlinarith [sq_nonneg (dt w n + dt w m)]
  have w0 : 0 < ‖w‖ ^ 2 := by nlinarith [sq_nonneg (dt w n)]
  by_contra! g
  have g' : ⟪n, m⟫_ℝ ≤ 87 / 100 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left g' w0.le, mul_pos hD hD]
variable {A V I C : Finset ℝ²} {h : Sit A V I C} {O F : Finset {z // z ∈ contactDarts C}}
  {x : {z // z ∈ contactDarts C}} {c : ℝ²}
theorem nor_stred (x : {z // z ∈ contactDarts C}) {z : ℝ²} (hz : z ∈ segment ℝ x.1.1 x.1.2) (c : ℝ²) :
    ⟪z - c, Most.nor x⟫_ℝ = ⟪x.1.1 - c, Most.nor x⟫_ℝ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have e : a • x.1.1 + b • x.1.2 - c = (x.1.1 - c) + b • vek x := by
    rw [vek, show a = 1 - b by linarith]; module
  rw [e, inner_add_left, real_inner_smul_left]
  have : ⟪vek x, Most.nor x⟫_ℝ = 0 := by simp [Most.nor, Pasy.ic]; ring
  rw [this, mul_zero, add_zero]
theorem sirka_steny (F : Finset {z // z ∈ contactDarts C}) (hsep : Sep C)
    (hf : F ∈ orbitsOf (CombMap.phi (mapa C hsep))) {ρ : ℝ} (hρ : 0 < ρ) (hB : ball c ρ ⊆ telo F)
    (θ : ℝ) : 4 * ρ ≤ ∑ x ∈ F, |Sirka.pr θ x.1.2 - Sirka.pr θ x.1.1| := by
  obtain ⟨a, ha⟩ := neprazdna hf
  have hc := Most.cyklus hsep hf
  have n1 : ‖(!₂[cos θ, sin θ] : ℝ²)‖ = 1 := by rw [Pasy.nc]; simp
  have horni : ∀ n : ℝ², ‖n‖ = 1 → ∀ M : ℝ, (∀ x ∈ F, ⟪x.1.1, n⟫_ℝ ≤ M) → ρ ≤ M - ⟪c, n⟫_ℝ := by
    intro n hn M hM
    refine kruh_pol hρ hB hn fun y hy => ?_
    have cv : Convex ℝ {y : ℝ² | ⟪y, n⟫_ℝ ≤ M} := by
      have : {y : ℝ² | ⟪y, n⟫_ℝ ≤ M} = {y | ⟪n, y⟫_ℝ ≤ M} := by ext y; simp [real_inner_comm]
      rw [this]; exact convex_halfSpace_le (innerSL ℝ n).isLinear M
    have : y ∈ {y : ℝ² | ⟪y, n⟫_ℝ ≤ M} := convexHull_min (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact hM x hx) cv hy
    rw [inner_sub_left]; exact sub_le_sub_right this _
  obtain ⟨p, hp, hpm⟩ := F.exists_max_image (fun x => Sirka.pr θ x.1.1) ⟨a, ha⟩
  obtain ⟨q, hq, hqm⟩ := F.exists_min_image (fun x => Sirka.pr θ x.1.1) ⟨a, ha⟩
  have b1 := horni _ n1 (Sirka.pr θ p.1.1) fun x hx => by
    rw [← Sirka.pr_eq_inner]; exact hpm x hx
  have b2 := horni (-!₂[cos θ, sin θ]) (by rw [norm_neg, n1]) (-Sirka.pr θ q.1.1) fun x hx => by
    rw [inner_neg_right, ← Sirka.pr_eq_inner]; exact neg_le_neg (hqm x hx)
  rw [inner_neg_right] at b2
  let f : ℕ → ℝ := fun n => Sirka.pr θ ((CombMap.phi (mapa C hsep) ^ n) a).1.1
  have f1 : ∀ n, f (n + 1) = Sirka.pr θ ((CombMap.phi (mapa C hsep) ^ n) a).1.2 := fun n => by
    simp only [f]; rw [pow_succ', Equiv.Perm.mul_apply, phi1]
  have per : f F.card = f 0 := by simp only [f]; rw [hc.pow_card_apply ha]; rfl
  obtain ⟨i, hi, ip⟩ := hc.exists_pow_eq ha hp
  obtain ⟨j, hj, jq⟩ := hc.exists_pow_eq ha hq
  have key : 2 * |f i - f j| ≤ ∑ n ∈ Finset.range F.card, |f (n + 1) - f n| := by
    rcases le_total i j with l | l
    · rw [abs_sub_comm]; exact Sirka.var_abs_ge f F.card i j per l hj.le
    · exact Sirka.var_abs_ge f F.card j i per l hi.le
  have e : ∑ n ∈ Finset.range F.card, |f (n + 1) - f n| =
      ∑ x ∈ F, |Sirka.pr θ x.1.2 - Sirka.pr θ x.1.1| := by
    rw [← Most.soucet_cyklu hc ha fun x => |Sirka.pr θ x.1.2 - Sirka.pr θ x.1.1|]
    exact Finset.sum_congr rfl fun n _ => by rw [f1]
  rw [← e]
  refine le_trans ?_ key
  have : f i - f j = Sirka.pr θ p.1.1 - Sirka.pr θ q.1.1 := by simp only [f]; rw [ip, jq]
  rw [this]
  linarith [le_abs_self (Sirka.pr θ p.1.1 - Sirka.pr θ q.1.1)]
theorem stran_aspon (hsep : Sep C) (hf : F ∈ orbitsOf (CombMap.phi (mapa C hsep))) {ρ : ℝ}
    (hρ : 0 < ρ) (hB : ball c ρ ⊆ telo F) : 2 * π * ρ ≤ F.card := by
  have ci : ∀ x : {z // z ∈ contactDarts C},
      Continuous fun θ => |Sirka.pr θ x.1.2 - Sirka.pr θ x.1.1| := fun x => by
    unfold Sirka.pr; fun_prop
  have a : ∫ θ in (0:ℝ)..π, (4 * ρ) ≤
      ∫ θ in (0:ℝ)..π, ∑ x ∈ F, |Sirka.pr θ x.1.2 - Sirka.pr θ x.1.1| :=
    intervalIntegral.integral_mono_on pi_pos.le intervalIntegrable_const
      ((continuous_finsetSum _ fun x _ => ci x).intervalIntegrable _ _)
      fun θ _ => sirka_steny F hsep hf hρ hB θ
  rw [intervalIntegral.integral_finsetSum fun x _ => (ci x).intervalIntegrable _ _,
    Finset.sum_congr rfl fun x _ => Sirka.int_strana x.1.1 x.1.2 (H1Planar.mem_contactDarts.mp x.2).2.2,
    intervalIntegral.integral_const, Finset.sum_const, smul_eq_mul, nsmul_eq_mul] at a
  linarith
structure Velka (h : Sit A V I C) (O F : Finset {z // z ∈ contactDarts C}) (c : ℝ²) : Prop where
  hv : Vst A V I C h O
  hF : F ∈ hvezdy h.sepC O
  hD : 100 ≤ diam (A : Set ℝ²)
  hB : ball c (495 / 1000 * diam (A : Set ℝ²)) ⊆ telo F
namespace Velka
variable (H : Velka h O F c)
include H
theorem F1 : F ∈ orbitsOf (CombMap.phi (mapa C h.sepC)) ∧ F ≠ O ∧ 5 ≤ F.card :=
  (VetaL.mem_hvezdy h H.hv.tri H.hv.vne).mp H.hF
theorem D0 : 0 < 495 / 1000 * diam (A : Set ℝ²) := by linarith [H.hD]
theorem F_C : telo F ⊆ convexHull ℝ (C : Set ℝ²) := by
  refine convexHull_mono fun p hp => ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  exact (H1Planar.mem_contactDarts.mp x.2).1
theorem dal {z : ℝ²} (hz : z ∈ convexHull ℝ (C : Set ℝ²)) : ‖z - c‖ ≤ 505 / 1000 * diam (A : Set ℝ²) := by
  have m : (C : Set ℝ²) ⊆ A := fun p hp => ((h.hC p).mp hp).1
  have hb : Bornology.IsBounded (convexHull ℝ (A : Set ℝ²)) :=
    isBounded_convexHull.mpr A.finite_toSet.isBounded
  have := kruh_dal hb H.D0 ((H.hB.trans H.F_C).trans (convexHull_mono m)) (convexHull_mono m hz)
  rw [convexHull_diam] at this
  linarith
theorem F_opora (hx : x ∈ F) {z : ℝ²} (hz : z ∈ telo F) :
    ⟪z - c, Most.nor x⟫_ℝ ≤ ⟪stred x - c, Most.nor x⟫_ℝ := by
  obtain ⟨f1, f2, -⟩ := H.F1
  rw [telo_obal f1 hx] at hz
  have := h.nor_stena H.hv.tri H.hv.vne (jina_stena f1 H.hv.vne.1 f2 hx) hz
  rw [nor_stred x (stred_usecka x), show z - c = (z - x.1.1) + (x.1.1 - c) by abel, inner_add_left]
  linarith
theorem F_vys (hx : x ∈ F) : 495 / 1000 * diam (A : Set ℝ²) ≤ ⟪stred x - c, Most.nor x⟫_ℝ :=
  kruh_pol H.D0 H.hB (norma_nor x) fun _ hy => H.F_opora hx hy
theorem O_opora (hx : x ∈ O) {z : ℝ²} (hz : z ∈ convexHull ℝ (C : Set ℝ²)) :
    ⟪z - c, -Most.nor x⟫_ℝ ≤ ⟪stred x - c, -Most.nor x⟫_ℝ := by
  have := h.nor_rafek H.hv.vne hx hz
  rw [inner_neg_right, inner_neg_right, nor_stred x (stred_usecka x),
    show z - c = (z - x.1.1) + (x.1.1 - c) by abel, inner_add_left]
  linarith
theorem O_vys (hx : x ∈ O) : 495 / 1000 * diam (A : Set ℝ²) ≤ ⟪stred x - c, -Most.nor x⟫_ℝ :=
  kruh_pol H.D0 (H.hB.trans H.F_C) (by rw [norm_neg, norma_nor]) fun _ hy => H.O_opora hx hy
theorem h3 : A3h h.sepC O := h.a3h H.hv.tri H.hv.vne
theorem konecF (hx : x ∈ F) : Konec h.sepC O x :=
  (strana_konec H.hv.vne.1 H.hF hx).1
theorem nor_druhy (x : {z // z ∈ contactDarts C}) : Most.nor (druhy h.sepC O x) = -Most.nor x := by
  have := vek_druhy H.hv.tri H.hv.vne.1 H.h3 x
  ext i; fin_cases i <;> simp [Most.nor, this]
theorem druhy_F (hx : x ∈ F) : druhy h.sepC O x ∉ F := by
  intro hy
  have a := H.F_vys hx
  have b := H.F_vys hy
  have d := ax_vyska H.hv.tri H.hv.vne.1 H.h3 (ax_druhy H.hv.tri H.hv.vne.1 H.h3 x)
  rw [H.nor_druhy, inner_neg_right] at b
  rw [show stred (druhy h.sepC O x) - stred x = (stred (druhy h.sepC O x) - c) - (stred x - c) by abel,
    inner_sub_left] at d
  linarith [H.D0]
theorem m_le : (V.card : ℝ) ≤ π * diam (A : Set ℝ²) :=
  (VetaL.rafek h H.hv.vne (velke_n H.hv (by linarith [H.hD])) H.hv.obvod).1
theorem neprimych : ((F.filter fun x => druhy h.sepC O x ∉ O).card : ℝ) ≤
    5 * (exc h.sepC O - (F.card - 4)) := by
  have tri := H.hv.tri
  have hO := H.hv.vne
  have s1 := VetaL.soucet_kon h tri hO fun _ => 1
  have s2 := VetaL.exc_eq h tri hO
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at s1
  rw [← Finset.add_sum_erase _ _ H.hF] at s1 s2
  have Fk : F ⊆ VetaL.kon h.sepC O := fun x hx =>
    VetaL.mem_kon.mpr (strana_konec hO.1 H.hF hx)
  have c1 : (F.filter fun x => druhy h.sepC O x ∉ O).card ≤ (VetaL.kon h.sepC O \ F).card := by
    refine Finset.card_le_card_of_injOn (druhy h.sepC O) (fun x hx => ?_) fun x hx y hy e => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
        ⟨VetaL.mem_kon.mpr ⟨druhy_konec tri hO.1 H.h3 x, h2⟩, H.druhy_F h1⟩)
    · have hx := H.konecF (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
      have hy := H.konecF (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
      rw [← (druhy_druhy hO.1 hx).1, e, (druhy_druhy hO.1 hy).1]
  have c2 := Finset.card_sdiff_add_card_eq_card Fk
  have c1' : ((F.filter fun x => druhy h.sepC O x ∉ O).card : ℝ) ≤
      (VetaL.kon h.sepC O \ F).card := by exact_mod_cast c1
  have c2' : ((VetaL.kon h.sepC O \ F).card : ℝ) + F.card = (VetaL.kon h.sepC O).card := by
    exact_mod_cast c2
  have s3 : ∑ f ∈ (hvezdy h.sepC O).erase F, (f.card : ℝ) ≤
      5 * ∑ f ∈ (hvezdy h.sepC O).erase F, ((f.card : ℝ) - 4) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f hf => ?_
    have : (5 : ℝ) ≤ f.card := by
      exact_mod_cast ((VetaL.mem_hvezdy h tri hO).mp (Finset.mem_erase.mp hf).2).2.2
    linarith
  linarith
theorem zasah {m : ℝ²} (hm : ‖m‖ = 1) {t : ℝ} (ht : |t| ≤ diam (A : Set ℝ²) / 10) :
    ∃ x ∈ F, √3 / 2 < ⟪Most.nor x, m⟫_ℝ ∧
      ∃ z ∈ segment ℝ x.1.1 x.1.2, ⟪z - c, Polar.J m⟫_ℝ = t := by
  have hD := H.hD
  have m2 := (Pasy.nc m).mp hm
  have nJ : ‖Polar.J m‖ = 1 := by rw [Pasy.nc]; simp [Polar.J]; linarith
  have oJ : ⟪m, Polar.J m⟫_ℝ = 0 := by simp [Pasy.ic, Polar.J]; ring
  let g : ℝ → ℝ² := fun s => c + (t • Polar.J m + s • m)
  have gs : ∀ s, g s - c = t • Polar.J m + s • m := fun s => add_sub_cancel_left _ _
  have g1 : ∀ s, ⟪g s - c, m⟫_ℝ = s := fun s => by
    rw [gs, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm, oJ,
      real_inner_self_eq_norm_sq, hm]; ring
  have g2 : ∀ s, ⟪g s - c, Polar.J m⟫_ℝ = t := fun s => by
    rw [gs, inner_add_left, real_inner_smul_left, real_inner_smul_left, oJ,
      real_inner_self_eq_norm_sq, nJ]; ring
  have hS : IsPreconnected (g '' Ici 0) := isPreconnected_Ici.image _ (by fun_prop)
  obtain ⟨z, ⟨s, hs, rfl⟩, hz⟩ := D7.hranice hS
    ⟨g 0, ⟨0, by simp, rfl⟩, H.hB (by
      rw [mem_ball, dist_eq_norm, gs, zero_smul, add_zero, norm_smul, nJ, mul_one,
        Real.norm_eq_abs]; linarith)⟩
    ⟨g (diam (A : Set ℝ²)), ⟨_, mem_Ici.mpr (by linarith), rfl⟩, fun hh => by
      have a := H.dal (H.F_C hh)
      have b := real_inner_le_norm (g (diam (A : Set ℝ²)) - c) m
      rw [g1, hm] at b; linarith⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp ((hranice_hvezdy H.hv H.hF).1 hz)
  have cl : IsClosed (telo F) := (Finset.finite_toSet _).isClosed_convexHull ℝ
  have zT : g s ∈ telo F := cl.closure_eq ▸ hz.1
  refine ⟨x, hx, okno_bod (w := g s - c) (by linarith) (norma_nor x) hm (H.dal (H.F_C zT)) ?_
    (by rw [g1]; exact hs) (by rw [g2]; exact ht), g s, hzx, g2 s⟩
  rw [nor_stred x hzx, ← nor_stred x (stred_usecka x)]; exact H.F_vys hx
theorem okno_ex (hX : exc h.sepC O + 5 ≤ (V.card : ℤ)) {m : ℝ²} (hm : ‖m‖ = 1) :
    ∃ x ∈ F, druhy h.sepC O x ∈ O ∧ √3 / 2 < ⟪Most.nor x, m⟫_ℝ := by
  by_contra! hno
  have hD := H.hD
  have m2 := (Pasy.nc m).mp hm
  have nJ : ‖Polar.J m‖ = 1 := by rw [Pasy.nc]; simp [Polar.J]; linarith
  set S := F.filter fun x => √3 / 2 < ⟪Most.nor x, m⟫_ℝ
  have a := D7.prumet (c := c) S (fun x => x.1.1) (fun x => x.1.2)
    (fun x _ => (H1Planar.mem_contactDarts.mp x.2).2.2.le) nJ
    (Icc (-(diam (A : Set ℝ²) / 10)) (diam (A : Set ℝ²) / 10)) fun t ht => by
      obtain ⟨x, hx, hw, z, hz, e⟩ := H.zasah hm (abs_le.mpr ht)
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hw⟩, z, hz, e⟩
  rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at a
  have b : S.card ≤ (F.filter fun x => druhy h.sepC O x ∉ O).card :=
    Finset.card_le_card fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨h1, fun g => absurd h2 (not_lt.mpr (hno x h1 g))⟩
  have b' : (S.card : ℝ) ≤ (F.filter fun x => druhy h.sepC O x ∉ O).card := by exact_mod_cast b
  have e := H.neprimych
  have m1 := H.m_le
  have l := stran_aspon h.sepC H.F1.1 H.D0 H.hB
  have X' : (exc h.sepC O : ℝ) + 5 ≤ V.card := by exact_mod_cast hX
  nlinarith [Real.pi_lt_d2]
end Velka
end Mezera
end
section
open Set Metric EuclideanGeometry Osy Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Mezera
open Most Kostra
open scoped Classical
variable {A V I C : Finset ℝ²} {h : Sit A V I C} {O F : Finset {z // z ∈ contactDarts C}}
  {x y : {z // z ∈ contactDarts C}} {c : ℝ²}
abbrev Prima (hsep : Sep C) (O F : Finset {z // z ∈ contactDarts C}) :=
  {x : {z // z ∈ contactDarts C} // x ∈ F ∧ druhy hsep O x ∈ O}
noncomputable def pol (c : ℝ²) (x : {z // z ∈ contactDarts C}) : ℝ² := stred x - c
theorem c_pol (c : ℝ²) (x : {z // z ∈ contactDarts C}) : c + pol c x = stred x := add_sub_cancel _ _
structure Zed2 (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (c : ℝ²)
    (d : {z // z ∈ contactDarts C}) (G : ℝ → ℝ²) : Prop where
  zed : Zed G (Most.nor d)
  uvnitr : ∀ r, 0 ≤ r → r ≤ ‖pol c d‖ → G r = (r / ‖pol c d‖) • pol c d
  venku : ∀ r, ‖pol c (druhy hsep O d)‖ ≤ r →
    G r = (r / ‖pol c (druhy hsep O d)‖) • pol c (druhy hsep O d)
  le : ‖pol c d‖ ≤ ‖pol c (druhy hsep O d)‖
  osa : ∀ r ∈ Icc ‖pol c d‖ ‖pol c (druhy hsep O d)‖, c + G r ∈ Ax hsep O d
theorem nor_vek_eq (e : Most.nor x = Most.nor y) : vek x = vek y := by
  have e0 := congrArg (fun v : ℝ² => v 0) e
  have e1 := congrArg (fun v : ℝ² => v 1) e
  simp only [Most.nor] at e0 e1
  ext i; fin_cases i
  · exact e1
  · simpa using e0
namespace Velka
variable (H : Velka h O F c)
include H
theorem stred_F (hx : x ∈ F) : stred x ∈ telo F := by
  have a : ∀ y ∈ F, y.1.1 ∈ telo F := fun y hy =>
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
  have b := a _ ((phi_mem H.F1.1 x).mpr hx)
  rw [phi1] at b
  exact (convex_convexHull ℝ _).segment_subset (a x hx) b (stred_usecka x)
omit H in
theorem stred_C (h : Sit A V I C) (x : {z // z ∈ contactDarts C}) :
    stred x ∈ convexHull ℝ (C : Set ℝ²) := by
  obtain ⟨a, b, _⟩ := H1Planar.mem_contactDarts.mp x.2
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ a)
    (subset_convexHull ℝ _ b) (stred_usecka x)
theorem kuz_F (hx : x ∈ F) : 49 / 50 * ‖pol c x‖ ≤ ⟪pol c x, Most.nor x⟫_ℝ := by
  have a := H.dal (stred_C h x)
  have b := H.F_vys hx
  have := H.hD
  unfold pol; linarith
theorem kuz_O (hx : x ∈ O) : 49 / 50 * ‖pol c x‖ ≤ ⟪pol c x, -Most.nor x⟫_ℝ := by
  have a := H.dal (stred_C h x)
  have b := H.O_vys hx
  have := H.hD
  unfold pol; linarith
theorem kladF (hx : x ∈ F) : 0 < ⟪pol c x, Most.nor x⟫_ℝ := H.D0.trans_le (H.F_vys hx)
theorem kladO (hx : x ∈ O) : 0 < ⟪pol c x, -Most.nor x⟫_ℝ := H.D0.trans_le (H.O_vys hx)
omit H in
theorem ne_z {v n : ℝ²} (h : 0 < ⟪v, n⟫_ℝ) : v ≠ 0 := fun e => by
  rw [e, inner_zero_left] at h; exact lt_irrefl _ h
theorem v_St {z : ℝ²} (hz : z ∈ telo F) {t : ℝ} (t0 : 0 ≤ t) (t1 : t < 1) :
    c + t • (z - c) ∈ St F := by
  intro x hx
  have a := H.F_opora hx hz
  have b := H.kladF hx
  have e : c + t • (z - c) - x.1.1 = t • (z - c) - (x.1.1 - c) := by abel
  rw [e, inner_sub_left, real_inner_smul_left, ← nor_stred x (stred_usecka x)]
  unfold pol at b
  nlinarith [mul_le_mul_of_nonneg_left a t0]
theorem ven (hx : x ∈ O) {t : ℝ} (t1 : 1 < t) : c + t • pol c x ∉ convexHull ℝ (C : Set ℝ²) := by
  intro hh
  have a := H.O_opora hx hh
  have b := H.kladO hx
  rw [add_sub_cancel_left, real_inner_smul_left] at a
  unfold pol at a b
  nlinarith
theorem st_C : St F ⊆ convexHull ℝ (C : Set ℝ²) := fun z hz => by
  obtain ⟨d, hd⟩ := neprazdna H.F1.1
  have := st_obal H.F1.1 hd hz
  rw [← telo_obal H.F1.1 hd] at this
  exact H.F_C this
theorem stred_mimo (x : {z // z ∈ contactDarts C}) : stred x ∉ St F := fun hh =>
  h.st_mimo H.hv.vne H.F1.1 H.F1.2.1 hh _ x.2 (stred_usecka x)
theorem c_St : c ∈ St F := by
  obtain ⟨d, hd⟩ := neprazdna H.F1.1
  simpa using H.v_St (H.stred_F hd) le_rfl one_pos
theorem rovne_F (hx : x ∈ F) (hy : y ∈ F) {t : ℝ} (t0 : 0 < t) (e : pol c x = t • pol c y) : x = y := by
  have t1 : t = 1 := by
    rcases lt_trichotomy t 1 with l | l | l
    · refine absurd (H.v_St (H.stred_F hy) t0.le l) ?_
      change c + t • pol c y ∉ _
      rw [← e, c_pol]; exact H.stred_mimo x
    · exact l
    · refine absurd (H.v_St (H.stred_F hx) (inv_nonneg.mpr t0.le) (inv_lt_one_of_one_lt₀ l)) ?_
      change c + t⁻¹ • pol c x ∉ _
      rw [e, smul_smul, inv_mul_cancel₀ t0.ne', one_smul, c_pol]; exact H.stred_mimo y
  rw [t1, one_smul] at e
  have s : stred x = stred y := by rw [← c_pol c x, e, c_pol]
  refine (stejny_stred (hsep := h.sepC) s).resolve_right fun g => ?_
  have a := H.kladF hx
  have b := H.kladF hy
  have n : Most.nor x = -Most.nor y := by
    rw [g]; ext i; fin_cases i <;> simp [Most.nor, vek_alpha]
  rw [n, e, inner_neg_right] at a; linarith
theorem rovne_O (hx : x ∈ O) (hy : y ∈ O) {t : ℝ} (t0 : 0 < t) (e : pol c x = t • pol c y) : x = y := by
  have t1 : t = 1 := by
    rcases lt_trichotomy t 1 with l | l | l
    · refine absurd (stred_C h y) ?_
      have := H.ven hx ((one_lt_inv₀ t0).mpr l)
      rwa [e, smul_smul, inv_mul_cancel₀ t0.ne', one_smul, c_pol] at this
    · exact l
    · refine absurd (stred_C h x) ?_
      have := H.ven hy l
      rwa [← e, c_pol] at this
  rw [t1, one_smul] at e
  have s : stred x = stred y := by rw [← c_pol c x, e, c_pol]
  refine (stejny_stred (hsep := h.sepC) s).resolve_right fun g => ?_
  have a := H.kladO hx
  have b := H.kladO hy
  have n : Most.nor x = -Most.nor y := by
    rw [g]; ext i; fin_cases i <;> simp [Most.nor, vek_alpha]
  rw [n, e, neg_neg] at a; rw [inner_neg_right] at b; linarith
theorem nor_O (hx : x ∈ O) (hy : y ∈ O) (e : Most.nor x = Most.nor y) : x = y := by
  have ev := nor_vek_eq e
  have kon : ∀ z : {z // z ∈ contactDarts C}, z.1.2 = z.1.1 + vek z := fun z => by rw [vek]; abel
  have me : ∀ z : {z // z ∈ contactDarts C}, z.1.1 ∈ convexHull ℝ (C : Set ℝ²) := fun z =>
    subset_convexHull ℝ _ (H1Planar.mem_contactDarts.mp z.2).1
  have a := h.nor_rafek H.hv.vne hx (me y)
  have b := h.nor_rafek H.hv.vne hy (me x)
  rw [← e, ← neg_sub, inner_neg_left] at b
  have z0 : ⟪y.1.1 - x.1.1, Most.nor x⟫_ℝ = 0 := by linarith
  have ostre := (H.hv.vne.2.2 x hx).2
  have prim : ∀ p ∈ C, ⟪p - x.1.1, Most.nor x⟫_ℝ = 0 → p = x.1.1 ∨ p = x.1.2 := by
    intro p hp h0
    by_contra! g
    have := ostre p hp g.1 g.2
    rw [inner_nor] at h0
    change 0 < det2 (vek x) _ at this
    linarith
  obtain ⟨y1, y2, -⟩ := H1Planar.mem_contactDarts.mp y.2
  rcases prim _ y1 z0 with p | p
  · exact Subtype.ext (Prod.ext p.symm (by rw [kon x, kon y, p, ev]))
  exfalso
  have vn : ⟪vek y, Most.nor x⟫_ℝ = 0 := by rw [← ev]; simp [Most.nor, Pasy.ic]; ring
  have nv := norma_vek x
  rcases prim _ y2 (by rw [kon y, add_sub_right_comm, inner_add_left, z0, vn, add_zero]) with q | q
  · rw [kon y, p, kon x, ← ev, add_assoc, add_eq_left, ← two_smul ℝ] at q
    rw [(smul_eq_zero.mp q).resolve_left two_ne_zero, norm_zero] at nv
    exact zero_ne_one nv
  · rw [kon y, p, add_eq_left, ← ev] at q
    rw [q, norm_zero] at nv; exact zero_ne_one nv
theorem nor_Q {d e : Prima h.sepC O F} (g : Most.nor d.1 = Most.nor e.1) : d = e := by
  have := H.nor_O d.2.2 e.2.2 (by rw [H.nor_druhy, H.nor_druhy, g])
  refine Subtype.ext ?_
  rw [← (druhy_druhy H.hv.vne.1 (H.konecF d.2.1)).1, this, (druhy_druhy H.hv.vne.1 (H.konecF e.2.1)).1]
theorem poradi_F (hx : x ∈ F) (hy : y ∈ F) (h1 : 1 / 2 ≤ ⟪Most.nor x, Most.nor y⟫_ℝ)
    (h2 : 0 < dt (Most.nor x) (Most.nor y)) : 0 < dt (pol c x) (pol c y) := by
  refine Polar.G8 (norma_nor x) (norma_nor y) h1 h2 ?_ ?_ (H.F_opora hx (H.stred_F hy))
    (H.F_opora hy (H.stred_F hx)) fun e => ?_
  · have := H.kuz_F hx; have := norm_nonneg (pol c x); linarith
  · have := H.kuz_F hy; have := norm_nonneg (pol c y); linarith
  · have := H.rovne_F hx hy one_pos (by rw [one_smul, e])
    rw [this, dt_self] at h2; exact lt_irrefl _ h2
theorem poradi_O (hx : x ∈ O) (hy : y ∈ O) (h1 : 1 / 2 ≤ ⟪-Most.nor x, -Most.nor y⟫_ℝ)
    (h2 : 0 < dt (-Most.nor x) (-Most.nor y)) : 0 < dt (pol c x) (pol c y) := by
  refine Polar.G8 (by rw [norm_neg, norma_nor]) (by rw [norm_neg, norma_nor]) h1 h2 ?_ ?_
    (H.O_opora hx (stred_C h y)) (H.O_opora hy (stred_C h x)) fun e => ?_
  · have := H.kuz_O hx; have := norm_nonneg (pol c x); linarith
  · have := H.kuz_O hy; have := norm_nonneg (pol c y); linarith
  · have := H.rovne_O hx hy one_pos (by rw [one_smul, e])
    rw [this, dt_self] at h2; exact lt_irrefl _ h2
theorem zed2 (hx : x ∈ F) : ∃ G, Zed2 h.sepC O c x G := by
  have tri := H.hv.tri
  have hO := H.hv.vne
  obtain ⟨G, a, b, c', d, e⟩ := zed tri hO.1 H.h3 x (c := c)
    (sub_ne_zero.mp (ne_z (H.kladF hx))) fun z hz => by
      have a := H.dal (ax_obal tri h hO hz)
      have b := ax_vyska tri hO.1 H.h3 hz
      have b' := H.F_vys hx
      rw [show z - stred x = (z - c) - (stred x - c) by abel, inner_sub_left] at b
      have := H.hD
      linarith
  exact ⟨G, a, b, c', d, e⟩
noncomputable def G (d : Prima h.sepC O F) : ℝ → ℝ² := (H.zed2 d.2.1).choose
theorem Gs (d : Prima h.sepC O F) : Zed2 h.sepC O c d.1 (H.G d) := (H.zed2 d.2.1).choose_spec
theorem G_a (d : Prima h.sepC O F) : H.G d ‖pol c d.1‖ = pol c d.1 := by
  have := norm_pos_iff.mpr (ne_z (H.kladF d.2.1))
  rw [(H.Gs d).uvnitr _ this.le le_rfl, div_self this.ne', one_smul]
theorem G_b (d : Prima h.sepC O F) :
    H.G d ‖pol c (druhy h.sepC O d.1)‖ = pol c (druhy h.sepC O d.1) := by
  have := norm_pos_iff.mpr (ne_z (H.kladO d.2.2))
  rw [(H.Gs d).venku _ le_rfl, div_self this.ne', one_smul]
theorem trida (d : Prima h.sepC O F) {r : ℝ} (r0 : 0 < r) :
    (r < ‖pol c d.1‖ ∧ c + H.G d r ∈ St F) ∨ c + H.G d r ∈ Ax h.sepC O d.1 ∨
      (‖pol c (druhy h.sepC O d.1)‖ < r ∧ c + H.G d r ∉ convexHull ℝ (C : Set ℝ²)) := by
  have na := norm_pos_iff.mpr (ne_z (H.kladF d.2.1))
  have nb := norm_pos_iff.mpr (ne_z (H.kladO d.2.2))
  rcases lt_or_ge r ‖pol c d.1‖ with l | l
  · left
    rw [(H.Gs d).uvnitr r r0.le l.le]
    exact ⟨l, H.v_St (H.stred_F d.2.1) (by positivity) ((div_lt_one na).mpr l)⟩
  rcases le_or_gt r ‖pol c (druhy h.sepC O d.1)‖ with l' | l'
  · exact .inr (.inl ((H.Gs d).osa r ⟨l, l'⟩))
  · right; right
    rw [(H.Gs d).venku r l'.le]
    exact ⟨l', H.ven d.2.2 ((one_lt_div nb).mpr l')⟩
theorem mimo_zed (d : Prima h.sepC O F) {v : ℝ²} (v0 : v ≠ 0) (h1 : c + v ∉ St F)
    (h2 : c + v ∉ Ax h.sepC O d.1) (h3 : c + v ∈ convexHull ℝ (C : Set ℝ²)) :
    v ≠ H.G d ‖v‖ := by
  intro e
  rcases H.trida d (norm_pos_iff.mpr v0) with t | t | t <;> rw [← e] at t
  · exact h1 t.2
  · exact h2 t
  · exact t.2 h3
theorem ax_St (d : {z // z ∈ contactDarts C}) {z : ℝ²} (hz : z ∈ Ax h.sepC O d) : z ∉ St F :=
  ax_st H.hv.tri h H.hv.vne H.F1.1 H.F1.2.1 (by have := H.F1.2.2; omega) hz
theorem ruzne {d e : Prima h.sepC O F} (hde : d ≠ e) {r : ℝ} (r0 : 0 < r) : H.G d r ≠ H.G e r := by
  intro g
  have ad := norm_pos_iff.mpr (ne_z (H.kladF d.2.1))
  have ae := norm_pos_iff.mpr (ne_z (H.kladF e.2.1))
  have bd := norm_pos_iff.mpr (ne_z (H.kladO d.2.2))
  have be := norm_pos_iff.mpr (ne_z (H.kladO e.2.2))
  have ob : ∀ d, Ax h.sepC O d ⊆ convexHull ℝ (C : Set ℝ²) := fun d => ax_obal H.hv.tri h H.hv.vne
  have z1 := H.trida d r0
  have z2 := H.trida e r0
  rw [← g] at z2
  rcases z1 with ⟨t, s⟩ | s | ⟨t, s⟩
  · rcases z2 with ⟨t', s'⟩ | s' | ⟨t', s'⟩
    · rw [(H.Gs d).uvnitr r r0.le t.le, (H.Gs e).uvnitr r r0.le t'.le] at g
      refine hde (Subtype.ext (H.rovne_F d.2.1 e.2.1
        (t := (r / ‖pol c d.1‖)⁻¹ * (r / ‖pol c e.1‖)) (by positivity) ?_))
      rw [mul_smul, ← g, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    · exact H.ax_St _ s' s
    · exact s' (H.st_C s)
  · rcases z2 with ⟨t', s'⟩ | s' | ⟨t', s'⟩
    · exact H.ax_St _ s s'
    · have a := osy_spolu H.hv.tri H.hv.vne.1 H.h3 (H.konecF d.2.1) (H.konecF e.2.1)
        (fun q => hde (Subtype.ext q.symm)) (fun q => H.druhy_F d.2.1 (q ▸ e.2.1)) s s'
      have k1 := (H.Gs d).zed.kuzel r r0.le
      have k2 := (H.Gs e).zed.kuzel r r0.le
      have n1 := (H.Gs d).zed.norma r r0.le
      rw [← g] at k2
      have := blizke (norma_nor d.1) (norma_nor e.1) ((H.Gs d).zed.ne r0) (by rwa [n1]) (by rwa [n1])
      linarith [(abs_lt.mp a).2]
    · exact s' (ob _ s)
  · rcases z2 with ⟨t', s'⟩ | s' | ⟨t', s'⟩
    · exact s (H.st_C s')
    · exact s (ob _ s')
    · rw [(H.Gs d).venku r t.le, (H.Gs e).venku r t'.le] at g
      have := H.rovne_O d.2.2 e.2.2
        (t := (r / ‖pol c (druhy h.sepC O d.1)‖)⁻¹ * (r / ‖pol c (druhy h.sepC O e.1)‖))
        (by positivity) (by
          rw [mul_smul, ← g, smul_smul, inv_mul_cancel₀ (by positivity), one_smul])
      refine hde (Subtype.ext ?_)
      rw [← (druhy_druhy H.hv.vne.1 (H.konecF d.2.1)).1, this,
        (druhy_druhy H.hv.vne.1 (H.konecF e.2.1)).1]
theorem male_r (d e : Prima h.sepC O F) {r : ℝ} (r0 : 0 < r) (h1 : r ≤ ‖pol c d.1‖)
    (h2 : r ≤ ‖pol c e.1‖) : 0 < dt (H.G d r) (H.G e r) ↔ 0 < dt (pol c d.1) (pol c e.1) := by
  have ad := r0.trans_le h1
  have ae := r0.trans_le h2
  rw [(H.Gs d).uvnitr r r0.le h1, (H.Gs e).uvnitr r r0.le h2, dt_smul]
  exact mul_pos_iff_of_pos_left (by positivity)
theorem naslednik (hX : exc h.sepC O + 5 ≤ (V.card : ℤ)) (d : Prima h.sepC O F) :
    ∃ e : Prima h.sepC O F, 0 < dt (Most.nor d.1) (Most.nor e.1) ∧
      1 / 2 ≤ ⟪Most.nor d.1, Most.nor e.1⟫_ℝ ∧ ∀ f : Prima h.sepC O F,
        0 < dt (Most.nor d.1) (Most.nor f.1) → 1 / 2 ≤ ⟪Most.nor d.1, Most.nor f.1⟫_ℝ →
        ⟪Most.nor d.1, Most.nor f.1⟫_ℝ ≤ ⟪Most.nor d.1, Most.nor e.1⟫_ℝ := by
  set S := (Finset.univ : Finset (Prima h.sepC O F)).filter fun e =>
    0 < dt (Most.nor d.1) (Most.nor e.1) ∧ 1 / 2 ≤ ⟪Most.nor d.1, Most.nor e.1⟫_ℝ
  have hS : S.Nonempty := by
    obtain ⟨x, h1, h2, h3⟩ := H.okno_ex hX (okno_n (norma_nor d.1) (.inl rfl))
    obtain ⟨a, b⟩ := okno (norma_nor d.1) (norma_nor x) (.inl rfl) h3
    exact ⟨⟨x, h1, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using b, a.le⟩⟩
  obtain ⟨e, he, hm⟩ := S.exists_max_image (fun e => ⟪Most.nor d.1, Most.nor e.1⟫_ℝ) hS
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp he
  exact ⟨e, h1, h2, fun f a b => hm f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b⟩)⟩
noncomputable def s (hX : exc h.sepC O + 5 ≤ (V.card : ℤ)) (d : Prima h.sepC O F) :
    Prima h.sepC O F := (H.naslednik hX d).choose
variable (hX : exc h.sepC O + 5 ≤ (V.card : ℤ))
theorem ss (d : Prima h.sepC O F) : 0 < dt (Most.nor d.1) (Most.nor (H.s hX d).1) ∧
    1 / 2 ≤ ⟪Most.nor d.1, Most.nor (H.s hX d).1⟫_ℝ ∧ ∀ f : Prima h.sepC O F,
      0 < dt (Most.nor d.1) (Most.nor f.1) → 1 / 2 ≤ ⟪Most.nor d.1, Most.nor f.1⟫_ℝ →
      ⟪Most.nor d.1, Most.nor f.1⟫_ℝ ≤ ⟪Most.nor d.1, Most.nor (H.s hX d).1⟫_ℝ :=
  (H.naslednik hX d).choose_spec
theorem soustava : Soustava H.G (fun d => Most.nor d.1) (H.s hX) := by
  have mn : ∀ d e : Prima h.sepC O F, ∃ r, 0 < r ∧ r ≤ ‖pol c d.1‖ ∧ r ≤ ‖pol c e.1‖ := fun d e =>
    ⟨min ‖pol c d.1‖ ‖pol c e.1‖, lt_min (norm_pos_iff.mpr (ne_z (H.kladF d.2.1)))
      (norm_pos_iff.mpr (ne_z (H.kladF e.2.1))), min_le_left _ _, min_le_right _ _⟩
  refine ⟨fun d => (H.Gs d).zed, fun d => norma_nor _, fun d e hde r r0 => H.ruzne hde r0,
    fun d => (H.ss hX d).2.1, fun d => ?_, fun d e => ?_⟩
  · obtain ⟨h1, h2, -⟩ := H.ss hX d
    obtain ⟨r, r0, a, b⟩ := mn d (H.s hX d)
    exact ⟨r, r0, (H.male_r _ _ r0 a b).mpr (H.poradi_F d.2.1 (H.s hX d).2.1 h2 h1)⟩
  · obtain ⟨h1, h2, h3⟩ := H.ss hX d
    set f := H.s hX d with hf
    obtain ⟨r₁, r1, a1, b1⟩ := mn d e
    obtain ⟨r₂, r2, a2, b2⟩ := mn f f
    refine ⟨min r₁ r₂, lt_min r1 r2, ?_⟩
    have m1 := min_le_left r₁ r₂
    have m2 := min_le_right r₁ r₂
    rw [H.male_r d e (lt_min r1 r2) (m1.trans a1) (m1.trans b1),
      H.male_r e f (lt_min r1 r2) (m1.trans b1) (m2.trans a2)]
    rintro ⟨p, q⟩
    have o : ∀ x y : Prima h.sepC O F,
        ⟪pol c x.1, Most.nor y.1⟫_ℝ ≤ ⟪pol c y.1, Most.nor y.1⟫_ℝ := fun x y =>
      H.F_opora y.2.1 (H.stred_F x.2.1)
    have nd := norma_nor d.1
    have ne := norma_nor e.1
    have nf := norma_nor f.1
    have oc : ∀ x : Prima h.sepC O F, 9 / 10 * ‖pol c x.1‖ ≤ ⟪pol c x.1, Most.nor x.1⟫_ℝ := fun x => by
      have := H.kuz_F x.2.1; have := norm_nonneg (pol c x.1); linarith
    have df := H.poradi_F d.2.1 f.2.1 h2 h1
    have fd : 0 < ⟪pol c f.1, Most.nor d.1⟫_ℝ :=
      Polar.kladna nf nd (by rwa [real_inner_comm]) (ne_z (H.kladF f.2.1)) (oc f)
    have dfk : 0 < ⟪pol c d.1, Most.nor f.1⟫_ℝ := Polar.kladna nd nf h2 (ne_z (H.kladF d.2.1)) (oc d)
    have e1 := v_kuzelu df p q (H.kladF d.2.1) fd
    have e2 := v_kuzelu df p q dfk (H.kladF f.2.1)
    have k1 := kuzel_n p e1 (H.kladF e.2.1) (o _ _) (o _ _)
    have k2 := kuzel_n' q e2 (H.kladF e.2.1) (o _ _) (o _ _)
    have rov : ∀ u : Prima h.sepC O F, 0 < ⟪pol c e.1, Most.nor u.1⟫_ℝ →
        dt (Most.nor u.1) (Most.nor e.1) = 0 → u = e := by
      intro u hu h0
      refine H.nor_Q ?_
      have ee := H.kladF e.2.1
      rcases le_total 0 ⟪Most.nor u.1, Most.nor e.1⟫_ℝ with l | l
      · exact rovnob h0 (by rw [norma_nor, norma_nor]) l
      · rw [opacne h0 (by rw [norma_nor, norma_nor]) l, inner_neg_right] at hu; linarith
    have k1' : 0 < dt (Most.nor d.1) (Most.nor e.1) := lt_of_le_of_ne k1 fun g => by
      rw [rov d e1 g.symm, dt_self] at p; exact lt_irrefl _ p
    have k2' : 0 < dt (Most.nor e.1) (Most.nor f.1) := lt_of_le_of_ne k2 fun g => by
      rw [rov f e2 (by rw [dt_zam, ← g, neg_zero]), dt_self] at q; exact lt_irrefl _ q
    have := mezi nd ne nf (by linarith) h1 k1' k2'
    exact absurd (h3 e k1' (by linarith)) (not_le.mpr this)
theorem najdi {v : ℝ²} (hv : ‖v‖ = 1) : ∃ d : Prima h.sepC O F, 0 < dt (Most.nor d.1) v ∧
    1 / 2 ≤ ⟪Most.nor d.1, v⟫_ℝ ∧ (v = Most.nor (H.s hX d).1 ∨
      0 < dt v (Most.nor (H.s hX d).1) ∧ 1 / 2 ≤ ⟪v, Most.nor (H.s hX d).1⟫_ℝ) := by
  set S := (Finset.univ : Finset (Prima h.sepC O F)).filter fun e =>
    0 < dt (Most.nor e.1) v ∧ 1 / 2 ≤ ⟪Most.nor e.1, v⟫_ℝ
  have hS : S.Nonempty := by
    obtain ⟨x, h1, h2, h3⟩ := H.okno_ex hX (okno_n hv (.inr rfl))
    obtain ⟨a, b⟩ := okno hv (norma_nor x) (.inr rfl) h3
    refine ⟨⟨x, h1, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · change 0 < dt (Most.nor x) v
      rw [dt_zam]; linarith
    · change _ ≤ ⟪Most.nor x, v⟫_ℝ
      rw [real_inner_comm]; exact a.le
  obtain ⟨d, he, hm⟩ := S.exists_max_image (fun e => ⟪Most.nor e.1, v⟫_ℝ) hS
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp he
  obtain ⟨s1, s2, -⟩ := H.ss hX d
  set e := H.s hX d
  have nd := norma_nor d.1
  have ne := norma_nor e.1
  refine ⟨d, h1, h2, ?_⟩
  rcases lt_trichotomy (dt v (Most.nor e.1)) 0 with l | l | l
  · exfalso
    have l' : 0 < dt (Most.nor e.1) v := by rw [dt_zam]; linarith
    have := mezi' nd ne hv (by linarith) h1 s1 l'
    exact absurd (hm e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', by linarith⟩))
      (not_le.mpr this)
  · left
    rcases le_total 0 ⟪v, Most.nor e.1⟫_ℝ with g | g
    · exact rovnob l (by rw [hv, ne]) g
    · exfalso
      rw [opacne l (by rw [hv, ne]) g] at h1
      have : dt (Most.nor d.1) (-Most.nor e.1) = -dt (Most.nor d.1) (Most.nor e.1) := by
        simp only [dt, PiLp.neg_apply]; ring
      rw [this] at h1; linarith
  · exact .inr ⟨l, by linarith [mezi' nd hv ne (by linarith) s1 h1 l]⟩
def Ob (d : Prima h.sepC O F) : Set ℝ² := Obl (H.G d) (H.G (H.s hX d))
theorem obl_F (d : Prima h.sepC O F) (hx : x ∈ F) (hn : druhy h.sepC O x ∉ O)
    (h1 : 0 < dt (pol c d.1) (pol c x)) (h2 : 0 < dt (pol c x) (pol c (H.s hX d).1)) :
    pol c x ∈ H.Ob hX d := by
  have ax := norm_pos_iff.mpr (ne_z (H.kladF hx))
  have ad := norm_pos_iff.mpr (ne_z (H.kladF d.2.1))
  have ae := norm_pos_iff.mpr (ne_z (H.kladF (H.s hX d).2.1))
  set S : Set ℝ² := (fun t : ℝ => t • pol c x) '' Ioc 0 1
  have nS : ∀ t : ℝ, 0 < t → ‖t • pol c x‖ = t * ‖pol c x‖ := fun t ht => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have mimo : ∀ e : Prima h.sepC O F, ∀ v ∈ S, v ≠ H.G e ‖v‖ := by
    rintro e _ ⟨t, ⟨t0, t1⟩, rfl⟩ g
    have xe : x ≠ e.1 := fun q => hn (q ▸ e.2.2)
    have ae := norm_pos_iff.mpr (ne_z (H.kladF e.2.1))
    have r0 : 0 < ‖t • pol c x‖ := by rw [nS t t0]; positivity
    simp only at g
    rcases lt_or_ge ‖t • pol c x‖ ‖pol c e.1‖ with l | l
    · rw [(H.Gs e).uvnitr _ r0.le l.le] at g
      refine xe (H.rovne_F hx e.2.1 (t := t⁻¹ * (‖t • pol c x‖ / ‖pol c e.1‖)) (by positivity) ?_)
      rw [mul_smul, ← g, smul_smul, inv_mul_cancel₀ t0.ne', one_smul]
    · have T := (H.trida e r0).resolve_left fun q => absurd q.1 (not_lt.mpr l)
      rw [← g] at T
      rcases t1.eq_or_lt with rfl | t1
      · rw [one_smul, c_pol] at T
        rcases T with T | T
        · rcases stred_na_ose H.hv.tri H.hv.vne.1 H.h3 (H.konecF e.2.1) (H.konecF hx) T with q | q
          · exact xe q
          · exact H.druhy_F e.2.1 (q ▸ hx)
        · exact T.2 (stred_C h x)
      · have i := H.v_St (H.stred_F hx) t0.le t1
        rcases T with T | T
        · exact H.ax_St _ T i
        · exact T.2 (H.st_C i)
  have hS : IsPreconnected S := isPreconnected_Ioc.image _ (by fun_prop)
  set t := min 1 (min ‖pol c d.1‖ ‖pol c (H.s hX d).1‖ / ‖pol c x‖)
  have mm : 0 < min ‖pol c d.1‖ ‖pol c (H.s hX d).1‖ := lt_min ad ae
  have t0 : 0 < t := lt_min one_pos (by positivity)
  have tr : t * ‖pol c x‖ ≤ min ‖pol c d.1‖ ‖pol c (H.s hX d).1‖ :=
    (le_div_iff₀ ax).mp (min_le_right _ _)
  have r0 : 0 < t * ‖pol c x‖ := by positivity
  refine cela (H.Gs _).zed (H.Gs _).zed (fun r hr => (H.soustava hX).dt_pos d hr) hS ?_ (mimo d) (mimo (H.s hX d))
    (y := t • pol c x) ⟨t, ⟨t0, min_le_left _ _⟩, rfl⟩ ⟨1, by simp, one_smul _ _⟩ ⟨?_, ?_⟩
  · rintro ⟨u, ⟨u0, -⟩, q⟩
    have := nS u u0
    simp only at q
    rw [q, norm_zero] at this
    have : 0 < u * ‖pol c x‖ := by positivity
    linarith
  · rw [nS t t0, (H.Gs d).uvnitr _ r0.le (tr.trans (min_le_left _ _)), dt_smul]; positivity
  · rw [nS t t0, (H.Gs _).uvnitr _ r0.le (tr.trans (min_le_right _ _)), dt_smul]; positivity
theorem obl_O (d : Prima h.sepC O F) (hx : x ∈ O) (hn : druhy h.sepC O x ∉ F)
    (h1 : 0 < dt (pol c (druhy h.sepC O d.1)) (pol c x))
    (h2 : 0 < dt (pol c x) (pol c (druhy h.sepC O (H.s hX d).1))) : pol c x ∈ H.Ob hX d := by
  have ax := norm_pos_iff.mpr (ne_z (H.kladO hx))
  have ad := norm_pos_iff.mpr (ne_z (H.kladO d.2.2))
  have ae := norm_pos_iff.mpr (ne_z (H.kladO (H.s hX d).2.2))
  have kx : Konec h.sepC O x := (h.konec_iff H.hv.tri x).mpr (.inl hx)
  set S : Set ℝ² := (fun t : ℝ => t • pol c x) '' Ici 1
  have nS : ∀ t : ℝ, 0 < t → ‖t • pol c x‖ = t * ‖pol c x‖ := fun t ht => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have mimo : ∀ e : Prima h.sepC O F, ∀ v ∈ S, v ≠ H.G e ‖v‖ := by
    rintro e _ ⟨t, t1, rfl⟩ g
    have t1 : 1 ≤ t := t1
    have t0 : 0 < t := by linarith
    have xe : x ≠ druhy h.sepC O e.1 := fun q => hn (by
      rw [q, (druhy_druhy H.hv.vne.1 (H.konecF e.2.1)).1]; exact e.2.1)
    have ae := norm_pos_iff.mpr (ne_z (H.kladO e.2.2))
    have r0 : 0 < ‖t • pol c x‖ := by rw [nS t t0]; positivity
    simp only at g
    rcases lt_or_ge ‖pol c (druhy h.sepC O e.1)‖ ‖t • pol c x‖ with l | l
    · rw [(H.Gs e).venku _ l.le] at g
      refine xe (H.rovne_O hx e.2.2
        (t := t⁻¹ * (‖t • pol c x‖ / ‖pol c (druhy h.sepC O e.1)‖)) (by positivity) ?_)
      rw [mul_smul, ← g, smul_smul, inv_mul_cancel₀ t0.ne', one_smul]
    · have T := H.trida e r0
      rw [← g] at T
      have T : c + t • pol c x ∈ St F ∨ c + t • pol c x ∈ Ax h.sepC O e.1 := by
        rcases T with T | T | T
        · exact .inl T.2
        · exact .inr T
        · exact absurd T.1 (not_lt.mpr l)
      rcases t1.eq_or_lt with rfl | t1
      · rw [one_smul, c_pol] at T
        rcases T with T | T
        · exact H.stred_mimo x T
        · rcases stred_na_ose H.hv.tri H.hv.vne.1 H.h3 (H.konecF e.2.1) kx T with q | q
          · exact jina_stena H.F1.1 H.hv.vne.1 H.F1.2.1 e.2.1 (q ▸ hx)
          · exact xe q
      · refine H.ven hx t1 ?_
        rcases T with T | T
        · exact H.st_C T
        · exact ax_obal H.hv.tri h H.hv.vne T
  have hS : IsPreconnected S := isPreconnected_Ici.image _ (by fun_prop)
  set M := max ‖pol c (druhy h.sepC O d.1)‖ ‖pol c (druhy h.sepC O (H.s hX d).1)‖
  set t := max 1 (M / ‖pol c x‖)
  have t0 : 0 < t := one_pos.trans_le (le_max_left _ _)
  have tr : M ≤ t * ‖pol c x‖ := (div_le_iff₀ ax).mp (le_max_right _ _)
  have r0 : 0 < t * ‖pol c x‖ := by positivity
  refine cela (H.Gs _).zed (H.Gs _).zed (fun r hr => (H.soustava hX).dt_pos d hr) hS ?_ (mimo d) (mimo (H.s hX d))
    (y := t • pol c x) ⟨t, mem_Ici.mpr (le_max_left _ _), rfl⟩ ⟨1, by simp, one_smul _ _⟩ ⟨?_, ?_⟩
  · rintro ⟨u, u1, q⟩
    have u0 : 0 < u := one_pos.trans_le u1
    have := nS u u0
    simp only at q
    rw [q, norm_zero] at this
    have : 0 < u * ‖pol c x‖ := by positivity
    linarith
  · rw [nS t t0, (H.Gs d).venku _ ((le_max_left _ _).trans tr), dt_smul]; positivity
  · rw [nS t t0, (H.Gs _).venku _ ((le_max_right _ _).trans tr), dt_smul]; positivity
noncomputable def fd (d : Prima h.sepC O F) (x : {z // z ∈ contactDarts C}) : ℤ :=
  fi (Most.nor d.1) (Most.nor (H.s hX d).1) (Most.nor x)
theorem umisti_F (hx : x ∈ F) (hn : druhy h.sepC O x ∉ O) :
    ∃ d, pol c x ∈ H.Ob hX d ∧ H.fd hX d x = 1 := by
  obtain ⟨d, h1, h2, h3⟩ := H.najdi hX (norma_nor x)
  have s := fun d => H.ss hX d
  have dx := H.poradi_F d.2.1 hx h2 h1
  rcases h3 with h3 | ⟨h3, h4⟩
  · set e := H.s hX d with he
    rcases lt_trichotomy (dt (pol c x) (pol c e.1)) 0 with l | l | l
    · refine ⟨e, H.obl_F hX e hx hn (by rw [dt_zam]; linarith)
        (H.poradi_F hx (H.s hX e).2.1 (by rw [h3]; exact (s e).2.1) (by rw [h3]; exact (s e).1)), ?_⟩
      refine fi_jedna (norma_nor _) (norma_nor _) (norma_nor _) (s e).2.1 ?_ ?_ ?_ ?_
      · rw [h3, dt_self]
      · rw [h3]; exact (s e).1.le
      · rw [h3, real_inner_self_eq_norm_sq]; positivity
      · rw [h3]; exact le_trans (by norm_num) (s e).2.1
    · exfalso
      have a := H.kladF hx
      obtain ⟨t, t0, g⟩ := nasobek l (ostry (norma_nor x) (norma_nor e.1) (ne_z a)
        (ne_z (H.kladF e.2.1)) (H.kuz_F hx) (H.kuz_F e.2.1)
        (by rw [h3, real_inner_self_eq_norm_sq, norma_nor]; norm_num))
      exact hn (H.rovne_F hx e.2.1 t0 g ▸ e.2.2)
    · refine ⟨d, H.obl_F hX d hx hn dx l, ?_⟩
      refine fi_jedna (norma_nor _) (norma_nor _) (norma_nor _) (s d).2.1 h1.le ?_ (by linarith) ?_
      · change 0 ≤ dt _ (Most.nor e.1); rw [h3, dt_self]
      · change 0 ≤ ⟪_, Most.nor e.1⟫_ℝ; rw [h3, real_inner_self_eq_norm_sq]; positivity
  · exact ⟨d, H.obl_F hX d hx hn dx (H.poradi_F hx (H.s hX d).2.1 h4 h3),
      fi_jedna (norma_nor _) (norma_nor _) (norma_nor _) (s d).2.1 h1.le h3.le (by linarith)
        (by linarith)⟩
theorem umisti_O (hx : x ∈ O) (hn : druhy h.sepC O x ∉ F) :
    ∃ d, pol c x ∈ H.Ob hX d ∧ H.fd hX d x = -1 := by
  have nv : ‖-Most.nor x‖ = 1 := by rw [norm_neg, norma_nor]
  obtain ⟨d, h1, h2, h3⟩ := H.najdi hX nv
  have k : ∀ e : Prima h.sepC O F, Most.nor e.1 = -Most.nor (druhy h.sepC O e.1) := fun e => by
    rw [H.nor_druhy, neg_neg]
  rcases h3 with h3 | ⟨h3, h4⟩
  · exfalso
    rw [k, neg_inj] at h3
    have := H.nor_O hx (H.s hX d).2.2 h3
    refine hn ?_
    rw [this, (druhy_druhy H.hv.vne.1 (H.konecF (H.s hX d).2.1)).1]; exact (H.s hX d).2.1
  refine ⟨d, H.obl_O hX d hx hn (H.poradi_O d.2.2 hx (by rwa [← k]) (by rwa [← k]))
    (H.poradi_O hx (H.s hX d).2.2 (by rwa [← k]) (by rwa [← k])), ?_⟩
  have := fi_jedna (norma_nor d.1) (norma_nor (H.s hX d).1) nv (H.ss hX d).2.1 h1.le h3.le
    (by linarith) (by linarith)
  rw [fi_neg] at this
  unfold fd; omega
end Velka
end Mezera
end
section
open Set Metric EuclideanGeometry Osy Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Mezera
open Most Kostra
open scoped Classical
variable {A V I C : Finset ℝ²} {h : Sit A V I C} {O F f : Finset {z // z ∈ contactDarts C}}
  {x y : {z // z ∈ contactDarts C}} {c : ℝ²}
theorem soucet_if {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] (a : ℤ) :
    ∑ x ∈ S, (if P x then 0 else a) = a * (S.card - (S.filter P).card) := by
  have e : (S.card : ℤ) = (S.filter P).card + (S.filter fun x => ¬ P x).card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) P).symm
  rw [Finset.sum_ite (p := P) (fun _ => 0) (fun _ => a), Finset.sum_const_zero, Finset.sum_const, e,
    nsmul_eq_mul]
  ring
namespace Velka
variable (H : Velka h O F c) (hX : exc h.sepC O + 5 ≤ (V.card : ℤ))
include H
theorem celaO (d : Prima h.sepC O F) {S : Set ℝ²} (hS : IsPreconnected S) (hc : c ∉ S)
    (h1 : ∀ e, e = d ∨ e = H.s hX d → ∀ z ∈ S, z ∉ Ax h.sepC O e.1) (h2 : ∀ z ∈ S, z ∉ St F)
    (h3 : S ⊆ convexHull ℝ (C : Set ℝ²)) {z z' : ℝ²} (hz : z ∈ S) (hz' : z' ∈ S)
    (ho : z - c ∈ H.Ob hX d) : z' - c ∈ H.Ob hX d := by
  have m : ∀ e, e = d ∨ e = H.s hX d → ∀ v ∈ (fun z => z - c) '' S, v ≠ H.G e ‖v‖ := by
    rintro e he _ ⟨z, hz, rfl⟩
    have a : c + (z - c) = z := add_sub_cancel _ _
    exact H.mimo_zed e (sub_ne_zero.mpr fun q => hc (q ▸ hz)) (by rw [a]; exact h2 z hz)
      (by rw [a]; exact h1 e he z hz) (by rw [a]; exact h3 hz)
  exact cela (H.Gs _).zed (H.Gs _).zed (fun r hr => (H.soustava hX).dt_pos d hr)
    (hS.image _ (by fun_prop)) (by rintro ⟨z, hz, q⟩; exact hc (sub_eq_zero.mp q ▸ hz))
    (m d (.inl rfl)) (m _ (.inr rfl)) ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩ ho
theorem prime_mimo (d e : Prima h.sepC O F) :
    pol c e.1 ∉ H.Ob hX d ∧ pol c (druhy h.sepC O e.1) ∉ H.Ob hX d := by
  constructor
  · rw [← H.G_a e]
    exact (H.soustava hX).zed_mimo d e (norm_pos_iff.mpr (ne_z (H.kladF e.2.1)))
  · rw [← H.G_b e]
    exact (H.soustava hX).zed_mimo d e (norm_pos_iff.mpr (ne_z (H.kladO e.2.2)))
noncomputable def wd (d : Prima h.sepC O F) (x : {z // z ∈ contactDarts C}) : ℤ :=
  if pol c x ∈ H.Ob hX d then H.fd hX d x else 0
noncomputable def w (x : {z // z ∈ contactDarts C}) : ℤ := ∑ d, H.wd hX d x
theorem fd_druhy (d : Prima h.sepC O F) (x : {z // z ∈ contactDarts C}) :
    H.fd hX d (druhy h.sepC O x) = -H.fd hX d x := by
  unfold fd; rw [H.nor_druhy, fi_neg]
theorem oba (d : Prima h.sepC O F) (hx : Konec h.sepC O x)
    (hq : ∀ e : Prima h.sepC O F, x ≠ e.1 ∧ x ≠ druhy h.sepC O e.1) (h0 : H.fd hX d x ≠ 0) :
    pol c x ∈ H.Ob hX d ↔ pol c (druhy h.sepC O x) ∈ H.Ob hX d := by
  have tri := H.hv.tri
  have hO := H.hv.vne.1
  obtain ⟨n1, n2⟩ := fi_ne (norma_nor _) (norma_nor _) (norma_nor _) (H.ss hX d).2.1 h0
  have m : ∀ e, e = d ∨ e = H.s hX d → ∀ z ∈ Ax h.sepC O x, z ∉ Ax h.sepC O e.1 := by
    intro e he z hz hz'
    have := osy_spolu tri hO H.h3 (H.konecF e.2.1) hx (hq e).1 (hq e).2 hz' hz
    rcases he with rfl | rfl <;> linarith
  have k := fun {z z' : ℝ²} => H.celaO hX d (ax_souvisla tri hO H.h3 x)
    (fun q => H.ax_St x q H.c_St) m (fun z hz => H.ax_St x hz) (ax_obal tri h H.hv.vne)
    (z := z) (z' := z')
  exact ⟨k (.inl rfl) (ax_druhy tri hO H.h3 x), k (ax_druhy tri hO H.h3 x) (.inl rfl)⟩
theorem soucet_w : ∑ x ∈ Finset.univ.filter (Konec h.sepC O), H.w hX x = 0 := by
  have hO := H.hv.vne.1
  unfold w
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d _ => ?_
  have kon : ∀ {x}, x ∈ Finset.univ.filter (Konec h.sepC O) ↔ Konec h.sepC O x := by simp
  refine Finset.sum_involution (fun x _ => druhy h.sepC O x) (fun x hx => ?_)
    (fun x _ _ => druhy_ne H.hv.tri hO H.h3 x) (fun x _ => kon.mpr (druhy_konec H.hv.tri hO H.h3 x))
    fun x hx => (druhy_druhy hO (kon.mp hx)).1
  have hx := kon.mp hx
  by_cases hq : ∀ e : Prima h.sepC O F, x ≠ e.1 ∧ x ≠ druhy h.sepC O e.1
  · by_cases h0 : H.fd hX d x = 0
    · simp [wd, H.fd_druhy, h0]
    · simp only [wd, H.fd_druhy, ← H.oba hX d hx hq h0]
      split_ifs <;> simp
  · push Not at hq
    obtain ⟨e, he⟩ := hq
    obtain ⟨p1, p2⟩ := H.prime_mimo hX d e
    by_cases g : x = e.1
    · rw [g]; simp [wd, p1, p2]
    · have g := he g
      rw [g, (druhy_druhy hO (H.konecF e.2.1)).1]; simp [wd, p1, p2]
theorem w_jedna {d : Prima h.sepC O F} (hd : pol c x ∈ H.Ob hX d) : H.w hX x = H.fd hX d x := by
  unfold w
  rw [Finset.sum_eq_single d]
  · exact if_pos hd
  · intro e _ hne
    exact if_neg fun he => (H.soustava hX).disj hne he hd
  · exact fun q => absurd (Finset.mem_univ _) q
theorem w_nula (hd : ∀ d, pol c x ∉ H.Ob hX d) : H.w hX x = 0 :=
  Finset.sum_eq_zero fun d _ => if_neg (hd d)
theorem w_F (hx : x ∈ F) : H.w hX x = if druhy h.sepC O x ∈ O then 0 else 1 := by
  split_ifs with g
  · exact H.w_nula hX fun d => (H.prime_mimo hX d ⟨x, hx, g⟩).1
  · obtain ⟨d, a, b⟩ := H.umisti_F hX hx g
    rw [H.w_jedna hX a, b]
theorem w_O (hx : x ∈ O) : H.w hX x = if druhy h.sepC O x ∈ F then 0 else -1 := by
  have kx : Konec h.sepC O x := (h.konec_iff H.hv.tri x).mpr (.inl hx)
  have dd := (druhy_druhy H.hv.vne.1 kx).1
  split_ifs with g
  · have := fun d => (H.prime_mimo hX d ⟨druhy h.sepC O x, g, by rw [dd]; exact hx⟩).2
    simp only [dd] at this
    exact H.w_nula hX this
  · obtain ⟨d, a, b⟩ := H.umisti_O hX hx g
    rw [H.w_jedna hX a, b]
theorem w_hvezda (hf : f ∈ hvezdy h.sepC O) (hne : f ≠ F) :
    ∑ x ∈ f, H.w hX x ≤ (f.card : ℤ) - 4 := by
  have tri := H.hv.tri
  have hO := H.hv.vne
  obtain ⟨f1, f2, f3⟩ := (VetaL.mem_hvezdy h tri hO).mp hf
  by_cases g : ∃ d, ∃ x ∈ f, pol c x ∈ H.Ob hX d
  swap
  · push Not at g
    rw [Finset.sum_eq_zero fun x hx => H.w_nula hX fun d => g d x hx]; omega
  obtain ⟨d, x, hx, hd⟩ := g
  have vse : ∀ y ∈ f, pol c y ∈ H.Ob hX d := by
    intro y hy
    set S : Set ℝ² := St f ∪ stred '' (f : Set {z // z ∈ contactDarts C})
    have ob := telo_obal f1 hx
    have hst : St f = interior (telo f) := by rw [ob]; exact h.st_vnitrek tri hO f1 f2 hx
    have cl : closure (St f) = telo f := by
      have cv : Convex ℝ (telo f) := convex_convexHull ℝ _
      rw [hst, cv.closure_interior_eq_closure_of_nonempty_interior (hranice_hvezdy H.hv hf).2]
      exact ((Finset.finite_toSet _).isClosed_convexHull ℝ).closure_eq
    have sT : ∀ z ∈ f, stred z ∈ telo f := fun z hz => by
      have a : ∀ y ∈ f, y.1.1 ∈ telo f := fun y hy =>
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      have b := a _ ((phi_mem f1 z).mpr hz)
      rw [phi1] at b
      exact (convex_convexHull ℝ _).segment_subset (a z hz) b (stred_usecka z)
    have cvS : Convex ℝ (St f) := by rw [hst]; exact (convex_convexHull ℝ _).interior
    have hS : IsPreconnected S := by
      refine cvS.isPreconnected.subset_closure subset_union_left (union_subset subset_closure ?_)
      rintro _ ⟨z, hz, rfl⟩
      rw [cl]; exact sT z hz
    have dis := h.st_disjunktni hO f1 f2 H.F1.1 H.F1.2.1 hne
    have ruz : ∀ z ∈ f, z ∉ F := fun z hz hz' =>
      hne ((Most.orbita f1 hz).symm.trans (Most.orbita H.F1.1 hz'))
    refine H.celaO hX d hS ?_ ?_ ?_ ?_ (.inr ⟨x, hx, rfl⟩) (.inr ⟨y, hy, rfl⟩) hd
    · rintro (q | ⟨z, -, q⟩)
      · exact Set.disjoint_left.mp dis q H.c_St
      · exact H.stred_mimo z (q ▸ H.c_St)
    · rintro e - z (q | ⟨z, hz, rfl⟩) hz'
      · exact ax_st tri h hO f1 f2 (by omega) hz' q
      · obtain ⟨k, kO⟩ := strana_konec hO.1 hf hz
        rcases stred_na_ose tri hO.1 H.h3 (H.konecF e.2.1) k hz' with r | r
        · exact ruz z hz (r ▸ e.2.1)
        · exact kO (r ▸ e.2.2)
    · rintro z (q | ⟨z, -, rfl⟩)
      · exact Set.disjoint_left.mp dis q
      · exact H.stred_mimo z
    · rintro z (q | ⟨z, -, rfl⟩)
      · have q := interior_subset (hst ▸ q)
        refine convexHull_mono (fun p hp => ?_) q
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
        exact (H1Planar.mem_contactDarts.mp u.2).1
      · exact stred_C h z
  rw [Finset.sum_congr rfl fun y hy => H.w_jedna hX (vse y hy)]
  exact fi_hvezda f (fun y => Most.nor y) (A6_hvezda h tri hO f1 f2 f3) (norma_nor _) (norma_nor _)
    (H.ss hX d).2.1
include hX in
theorem spor : False := by
  have tri := H.hv.tri
  have hO := H.hv.vne
  have s0 := H.soucet_w hX
  have ro : Finset.univ.filter (Konec h.sepC O) = O ∪ VetaL.kon h.sepC O := by
    ext x
    rw [Finset.mem_filter, Finset.mem_union, VetaL.mem_kon]
    have : x ∈ O → Konec h.sepC O x := fun k => (h.konec_iff tri x).mpr (.inl k)
    constructor
    · rintro ⟨-, k⟩; by_cases g : x ∈ O
      · exact .inl g
      · exact .inr ⟨k, g⟩
    · rintro (k | k)
      · exact ⟨Finset.mem_univ _, this k⟩
      · exact ⟨Finset.mem_univ _, k.1⟩
  have dj : Disjoint O (VetaL.kon h.sepC O) :=
    Finset.disjoint_left.mpr fun x hx k => (VetaL.mem_kon.mp k).2 hx
  rw [ro, Finset.sum_union dj] at s0
  have sk := VetaL.soucet_kon h tri hO fun x => (H.w hX x : ℝ)
  have sk : ∑ x ∈ VetaL.kon h.sepC O, H.w hX x = ∑ f ∈ hvezdy h.sepC O, ∑ x ∈ f, H.w hX x := by
    exact_mod_cast sk
  have ex : exc h.sepC O = ∑ f ∈ hvezdy h.sepC O, ((f.card : ℤ) - 4) := by
    exact_mod_cast VetaL.exc_eq h tri hO
  rw [← Finset.add_sum_erase _ _ H.hF] at sk ex
  have s1 : ∑ f ∈ (hvezdy h.sepC O).erase F, ∑ x ∈ f, H.w hX x ≤
      ∑ f ∈ (hvezdy h.sepC O).erase F, ((f.card : ℤ) - 4) :=
    Finset.sum_le_sum fun f hf => H.w_hvezda hX (Finset.mem_erase.mp hf).2 (Finset.mem_erase.mp hf).1
  have p : (F.filter fun x => druhy h.sepC O x ∈ O).card = (O.filter fun x => druhy h.sepC O x ∈ F).card := by
    have kO : ∀ x ∈ O, Konec h.sepC O x := fun x hx => (h.konec_iff tri x).mpr (.inl hx)
    refine Finset.card_nbij' (druhy h.sepC O) (druhy h.sepC O) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨a, b⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨b, by rw [(druhy_druhy hO.1 (H.konecF a)).1]; exact a⟩)
    · intro x hx
      obtain ⟨a, b⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨b, by rw [(druhy_druhy hO.1 (kO x a)).1]; exact a⟩)
    · exact fun x hx => (druhy_druhy hO.1 (H.konecF (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)).1
    · exact fun x hx => (druhy_druhy hO.1 (kO x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)).1
  have sF : ∑ x ∈ F, H.w hX x = F.card - (F.filter fun x => druhy h.sepC O x ∈ O).card := by
    rw [Finset.sum_congr rfl fun x hx => H.w_F hX hx]
    convert (soucet_if F (fun x => druhy h.sepC O x ∈ O) 1).trans (one_mul _)
  have sO : ∑ x ∈ O, H.w hX x = (O.filter fun x => druhy h.sepC O x ∈ F).card - O.card := by
    rw [Finset.sum_congr rfl fun x hx => H.w_O hX hx]
    convert (soucet_if O (fun x => druhy h.sepC O x ∈ F) (-1)).trans
      ((neg_one_mul _).trans (neg_sub _ _))
  have m := Vnejsi.card h.sepC hO
  rw [sk, sF, sO, ← p, m] at s0
  linarith
end Velka
theorem D6_plati : D6 := by
  intro A V I C h O hv D hD c f hf hB
  by_contra! hh
  have H : Velka h O f c := ⟨hv, hf, hD, by
    rwa [show (495 / 1000 : ℝ) = 1 / 2 - 1 / 200 by norm_num]⟩
  exact H.spor (by linarith)
end Mezera
end
theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro A V I C h O hv
  have hD := Mezera.D6_plati
  have h0 : Most.Sit A V I C := by obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; exact ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
  have hv0 : Kostra.Vst A V I C h0 O := by obtain ⟨c1, c2, c3, c4, c5⟩ := hv; exact ⟨c1, c2, c3, c4, c5⟩
  exact hD A V I C h0 O hv0
