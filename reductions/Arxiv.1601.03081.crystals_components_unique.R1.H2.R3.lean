import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1
import Mathlib

/-! Crystal collisions through recurrence rows and quotient square classes. -/
-- Credit: @bigdegenenergy

-- The recurrence gives adjacent pairs from Theorem 5 of arXiv 1601.03081.
-- The square class of the parameter determines it uniquely at a fixed product.

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3

open Arxiv.«1601.03081»
private def row (r i : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
    (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i

private theorem row_zero (r : ℕ) : row r 0 = (r+4, r^2+5*r+5) := rfl

private theorem row_succ (r i : ℕ) :
    row r (i+1) = ((row r i).1 + (row r i).2,
      (row r i).2 + r*((row r i).1 + (row r i).2) + 2) := by
  unfold row
  rfl

private def small (r i : ℕ) : ℕ := 2*(row r i).1 - 1

private def large (r i : ℕ) : ℕ := 2*((row r i).1 + (row r i).2) - 1

private def value (r i : ℕ) : ℕ := small r i * large r i

theorem row_bounds (r i : ℕ) : 4 ≤ (row r i).1 ∧ 0 < (row r i).2 := by
  induction i with
  | zero => simp [row_zero]
  | succ i ih => simp only [row_succ]; omega

theorem row_param_lt {r s : ℕ} (h : r < s) (i : ℕ) :
    (row r i).1 < (row s i).1 ∧ (row r i).2 ≤ (row s i).2 := by
  induction i with
  | zero =>
    simp only [row_zero, row_succ]
    constructor
    · omega
    · gcongr
  | succ i ih =>
    obtain ⟨hu, hd⟩ := ih
    simp only [row_succ]
    constructor
    · omega
    · gcongr

theorem value_lt {r s i j : ℕ}
    (hu : (row r i).1 < (row s j).1)
    (hv : (row r i).1 + (row r i).2 ≤ (row s j).1 + (row s j).2) :
    value r i < value s j := by
  obtain ⟨hlo, hgap⟩ := row_bounds r i
  have hpos : 0 < large r i := by unfold large; omega
  have hs : small r i < small s j := by unfold small; omega
  have hl : large r i ≤ large s j := by unfold large; omega
  unfold value
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hs hpos) (Nat.mul_le_mul_left _ hl)

theorem value_param_lt (i : ℕ) : StrictMono (fun r => value r i) := by
  intro r s h
  obtain ⟨hu, hg⟩ := row_param_lt h i
  exact value_lt hu (by omega)

theorem value_index_lt (r : ℕ) : StrictMono (value r) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hgap := (row_bounds r i).2
  apply value_lt
  · simp only [row_succ]; omega
  · simp only [row_succ]; omega

theorem exceptional {a b q : ℕ} (ha : 1 < a) (hab : a ≤ b) (hq : q < 4)
    (eq : (a+b)^2 = q*((a+1)*(b+1))) : a = 5 ∧ b = 7 := by
  have eqZ : ((a : ℤ)+b)^2 = q*((a+1)*(b+1)) := by exact_mod_cast eq
  have qZ : (q : ℤ) ≤ 3 := by exact_mod_cast (show q ≤ 3 by omega)
  have mulZ := mul_le_mul_of_nonneg_right qZ (show 0 ≤ ((a : ℤ)+1)*(b+1) by positivity)
  have hb : b ≤ 7 := by
    by_contra! h
    have hbZ : (7 : ℤ) < b := by exact_mod_cast h
    have pos : 0 < ((b : ℤ)-7)*(b+1) := mul_pos (sub_pos.mpr hbZ) (by positivity)
    nlinarith only [eqZ, mulZ, sq_nonneg (2*(a : ℤ)-b-3), pos]
  have ha' : a ≤ 7 := hab.trans hb
  interval_cases a <;> interval_cases b <;> interval_cases q <;> norm_num at *

private theorem row_equation (r i : ℕ) :
    let u := (row r i).1
    let v := u + (row r i).2
    ((u : ℤ) + v - 1)^2 = (r+4 : ℤ)*u*v := by
  induction i with
  | zero =>
    simp only [row_zero, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    ring
  | succ i ih =>
    cases h : row r i with
    | mk u gap =>
      simp only [row_succ, h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at ih ⊢
      linear_combination ih

private theorem row_sum_factor (r i : ℕ) :
    ∃ k : ℤ, ((row r i).1 : ℤ) + ((row r i).1 + (row r i).2 : ℕ) - 1 = (r+4 : ℤ)*k := by
  induction i with
  | zero =>
    refine ⟨(r : ℤ)+3, ?_⟩
    simp only [row_zero, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    ring
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih
    cases h : row r i with
    | mk u gap =>
      refine ⟨(u : ℤ)+gap-k, ?_⟩
      simp only [row_succ, h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hk ⊢
      linear_combination -hk

private theorem value_as_product (r i : ℕ) :
    ∃ t : ℤ, 0 < t ∧ (value r i : ℤ)+1 = (r+4 : ℤ)*t*(t+1) := by
  let u := (row r i).1
  let v := u + (row r i).2
  have fst_ge : 4 ≤ u := (row_bounds r i).1
  have snd_ge : u ≤ v := Nat.le_add_right _ _
  have sum_ge : (4 : ℤ) ≤ u := by exact_mod_cast fst_ge
  obtain ⟨k, hk⟩ := row_sum_factor r i
  change (u : ℤ) + v - 1 = (r+4 : ℤ)*k at hk
  have eq := row_equation r i
  change ((u : ℤ) + v - 1)^2 = (r+4 : ℤ)*u*v at eq
  have kpos : 0 < k := by
    by_contra! h
    have hz := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ r+4 by positivity) h
    have hv : (u : ℤ) ≤ v := by exact_mod_cast snd_ge
    omega
  have rel : (r+4 : ℤ) * (((r+4 : ℤ)*k^2) - (u : ℤ)*v) = 0 := by
    calc
      _ = ((r+4 : ℤ)*k)^2 - ((r+4 : ℤ)*u*v) := by ring
      _ = 0 := by rw [← hk, eq]; ring
  have rec_prod : (r+4 : ℤ)*k^2 = (u : ℤ)*v :=
    sub_eq_zero.mp ((mul_eq_zero.mp rel).resolve_left (by positivity))
  have hsmall : (small r i : ℤ) = 2*(u : ℤ)-1 := by
    change ((2*u-1 : ℕ) : ℤ) = _
    rw [Nat.cast_sub (by omega : 1 ≤ 2*u)]
    push_cast
    rfl
  have hlarge : (large r i : ℤ) = 2*(v : ℤ)-1 := by
    change ((2*v-1 : ℕ) : ℤ) = _
    rw [Nat.cast_sub (by omega : 1 ≤ 2*v)]
    push_cast
    rfl
  refine ⟨2*k-1, by omega, ?_⟩
  unfold value
  rw [Nat.cast_mul, hsmall, hlarge]
  linear_combination -4*rec_prod - 2*hk

private theorem value_cube (r i : ℕ) : (r+4 : ℤ)^3 ≤ value r i := by
  have hs : small r 0 = 2*r+7 := by simp only [small, row_zero]; omega
  have hl : large r 0 = 2*r^2+12*r+17 := by
    simp only [large, row_zero]
    have h : 2*(r+4+(r^2+5*r+5)) = 2*r^2+12*r+18 := by ring
    omega
  have hbase : (r+4 : ℤ)^3 ≤ value r 0 := by
    unfold value
    rw [hs, hl]
    push_cast
    nlinarith only [show (0 : ℤ) ≤ r by positivity,
      show (0 : ℤ) ≤ (r : ℤ)^2 by positivity, show (0 : ℤ) ≤ (r : ℤ)^3 by positivity]
  exact hbase.trans (by exact_mod_cast (value_index_lt r).monotone (Nat.zero_le i))

private def SameSquareClass (r s : ℕ) : Prop :=
  ∃ D m l : ℕ, 0 < D ∧ r+4 = D*m^2 ∧ s+4 = D*l^2

private theorem parameter_square_interval {r i D m : ℕ} (hD : 0 < D)
    (param : r+4 = D*m^2) :
    ∃ M : ℤ, 0 < M ∧
      (D : ℤ)*(M-1)^2 < 4*((value r i : ℤ)+2) ∧
      4*((value r i : ℤ)+2) + ((r : ℤ)+4) - 4 = (D : ℤ)*M^2 := by
  obtain ⟨t, ht, htEq⟩ := value_as_product r i
  have hq : (0 : ℤ) < r+4 := by positivity
  have big_t : (r+4 : ℤ) ≤ t := by
    by_contra! h
    have ht' : t+1 ≤ (r+4 : ℤ) := by omega
    have hprod : t*(t+1) < (r+4 : ℤ)*(r+4) :=
      (mul_lt_mul_of_pos_right h (by omega)).trans_le
        (mul_le_mul_of_nonneg_left ht' hq.le)
    have hmul := mul_lt_mul_of_pos_left hprod hq
    nlinarith only [hmul, htEq, value_cube r i]
  have hDpos : (0 : ℤ) < D := by exact_mod_cast hD
  have paramZ : (r+4 : ℤ) = (D : ℤ)*(m : ℤ)^2 := by exact_mod_cast param
  have mpos : (0 : ℤ) < m := by
    by_contra! h
    have hz : (m : ℤ) = 0 := le_antisymm h (by positivity)
    rw [hz] at paramZ
    norm_num at paramZ
    omega
  let M : ℤ := m*(2*t+1)
  have hMpos : 0 < M := mul_pos mpos (by omega)
  have hMsq : (m : ℤ)^2 < M := by
    have hsq_le : (m : ℤ)^2 ≤ (r+4 : ℤ) := by
      calc
        (m : ℤ)^2 = 1*(m : ℤ)^2 := by ring
        _ ≤ (D : ℤ)*(m : ℤ)^2 := mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
        _ = (r+4 : ℤ) := paramZ.symm
    have hm_le : (m : ℤ) ≤ (m : ℤ)^2 := by
      nlinarith only [mul_nonneg mpos.le (show (0 : ℤ) ≤ m-1 by omega)]
    have hstrict : (m : ℤ) < 2*t+1 := by omega
    simpa [M, pow_two] using mul_lt_mul_of_pos_left hstrict mpos
  have heq : 4*((value r i : ℤ)+2)+(r+4)-4 = (D : ℤ)*M^2 := by
    dsimp [M]
    linear_combination 4*htEq + (2*t+1)^2*paramZ
  have hgap : (r+4 : ℤ)-4 < (D : ℤ)*(2*M-1) := by
    have hgap' : (m : ℤ)^2 < 2*M-1 := by omega
    have h := mul_lt_mul_of_pos_left hgap' hDpos
    linarith only [paramZ, h]
  have hlo : (D : ℤ)*(M-1)^2 < 4*((value r i : ℤ)+2) := by
    nlinarith only [heq, hgap]
  exact ⟨M,hMpos,hlo,heq⟩

theorem same_class_eq {r s i j : ℕ} (same : SameSquareClass r s)
    (eq : value r i = value s j) : r = s := by
  obtain ⟨D, m, l, hD, hr, hs⟩ := same
  obtain ⟨M, hM, hlo, heq⟩ := parameter_square_interval (i := i) hD hr
  obtain ⟨L, hL, hlo', heq'⟩ := parameter_square_interval (i := j) hD hs
  rw [← eq] at hlo' heq'
  have hDnonneg : (0 : ℤ) ≤ D := by positivity
  have hhi : 4*((value r i : ℤ)+2) ≤ (D : ℤ)*M^2 := by
    linarith only [heq, show (0 : ℤ) ≤ r by positivity]
  have hhi' : 4*((value r i : ℤ)+2) ≤ (D : ℤ)*L^2 := by
    linarith only [heq', show (0 : ℤ) ≤ s by positivity]
  have LM : M = L := by
    have exclude {x y : ℤ} (hx : 0 < x) (lt : x < y)
        (lower : (D : ℤ)*(y-1)^2 < 4*((value r i : ℤ)+2))
        (upper : 4*((value r i : ℤ)+2) ≤ (D : ℤ)*x^2) : False := by
      have hle : x ≤ y-1 := by omega
      have hsquares := pow_le_pow_left₀ hx.le hle 2
      have hmul := mul_le_mul_of_nonneg_left hsquares hDnonneg
      exact (not_lt_of_ge (upper.trans hmul)) lower
    rcases lt_trichotomy M L with h | h | h
    · exact (exclude hM h hlo' hhi).elim
    · exact h
    · exact (exclude hL h hlo hhi').elim
  rw [LM] at heq
  omega
def H1 : Prop :=
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  ∀ r u v : ℕ, 2 ≤ u → u ≤ v →
    ((u : ℤ) + v - 1)^2 = (r + 4 : ℤ)*u*v →
    ∃ i : ℕ, u = (row r i).1 ∧ v = (row r i).1 + (row r i).2

def H2 : Prop :=
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let value := fun r i =>
    (2*(row r i).1-1)*(2*((row r i).1+(row r i).2)-1)
  ∀ r s i j : ℕ, value r i ≤ 1000000 → value r i = value s j → r = s ∧ i = j

def H3 : Prop :=
  let row := fun (r i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
      (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i
  let small := fun r i => 2*(row r i).1-1
  let value := fun r i => (small r i)*(2*((row r i).1+(row r i).2)-1)
  ∀ r s i j : ℕ, r < s → j < i → 1000000 < value r i →
    (¬ ∃ D m l : ℕ, 0 < D ∧ r+4 = D*m^2 ∧ s+4 = D*l^2) →
    value r i = value s j → Nat.Coprime (small r i) (small s j)
theorem crystal_row (classify : H1) {n a b : ℕ}
    (crystal : IsCrystalWithComponents n a b) (sort : a ≤ b) :
    (a = 5 ∧ b = 7) ∨ ∃ r i : ℕ, a = small r i ∧ b = large r i := by
  obtain ⟨odd_n, ha, hb, prod, q, eq⟩ :=
    (isCrystalWithComponents_iff_sum_sq_dvd n a b).mp crystal
  rw [mul_comm ((a+1)*(b+1)) q] at eq
  by_cases hq : q < 4
  · exact .inl (exceptional ha sort hq eq)
  have odd_prod : Odd (a*b) := prod ▸ odd_n
  obtain ⟨⟨x,hx⟩, ⟨y,hy⟩⟩ := Nat.odd_mul.mp odd_prod
  let r := q-4
  have qr : q = r+4 := by dsimp [r]; omega
  have ax : (a : ℤ) = 2*(x+1)-1 := by
    have h : (a : ℤ) = 2*x+1 := by exact_mod_cast hx
    omega
  have by' : (b : ℤ) = 2*(y+1)-1 := by
    have h : (b : ℤ) = 2*y+1 := by exact_mod_cast hy
    omega
  have eqZ : ((a : ℤ)+b)^2 = q*((a+1)*(b+1)) := by exact_mod_cast eq
  have half_eq : (((x+1 : ℕ) : ℤ) + (y+1 : ℕ) - 1)^2 =
      (r + 4 : ℤ)*(x+1 : ℕ)*(y+1 : ℕ) := by
    rw [ax, by', qr] at eqZ
    push_cast at eqZ ⊢
    nlinarith only [eqZ]
  obtain ⟨i, hi, hj⟩ := classify r (x+1) (y+1) (by omega) (by omega) half_eq
  change x+1 = (row r i).1 at hi
  change y+1 = (row r i).1 + (row r i).2 at hj
  exact .inr ⟨r,i, by unfold small; omega, by unfold large; omega⟩

private theorem rows_equal (bounded : H2) (cross : H3) {r s i j : ℕ}
    (equal : value r i = value s j)
    (shared : ¬ Nat.Coprime (small r i) (small s j)) : r = s ∧ i = j := by
  have exclude {r s i j : ℕ} (hrs : r < s) (heq : value r i = value s j)
      (hcop : ¬ Nat.Coprime (small r i) (small s j)) : False := by
    by_cases hb : value r i ≤ 1000000
    · exact hrs.ne (bounded r s i j hb heq).1
    have hij : j < i := by
      by_contra! h
      exact (ne_of_lt ((value_param_lt i hrs).trans_le ((value_index_lt s).monotone h))) heq
    have distinct : ¬ SameSquareClass r s := fun h => hrs.ne (same_class_eq h heq)
    exact hcop (cross r s i j hrs hij (lt_of_not_ge hb) distinct heq)
  rcases lt_trichotomy r s with h | rfl | h
  · exact (exclude h equal shared).elim
  · exact ⟨rfl, (value_index_lt r).injective equal⟩
  · exact (exclude h equal.symm (fun hcop => shared hcop.symm)).elim

private theorem card_bound {r i : ℕ} : 49 ≤ value r i := by
  have hlo := (row_bounds r i).1
  have hsmall : 7 ≤ small r i := by unfold small; omega
  have hlarge : 7 ≤ large r i := by unfold large; omega
  exact Nat.mul_le_mul hsmall hlarge

theorem row_main (classify : H1) (bounded : H2) (cross : H3)
    (n a b c d : ℕ)
    (hab : IsCrystalWithComponents n a b) (hcd : IsCrystalWithComponents n c d)
    (ab : a ≤ b) (cd : c ≤ d) (shared : ¬ a.Coprime c) : a = c ∧ b = d := by
  have p := ((isCrystalWithComponents_iff_sum_sq_dvd n a b).mp hab).2.2.2.1
  have q := ((isCrystalWithComponents_iff_sum_sq_dvd n c d).mp hcd).2.2.2.1
  rcases crystal_row classify hab ab with ⟨rfl,rfl⟩ | ⟨r,i,rfl,rfl⟩
  · rcases crystal_row classify hcd cd with ⟨rfl,rfl⟩ | ⟨s,j,rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · change n = value s j at q
      have h := card_bound (r := s) (i := j)
      norm_num at p
      omega
  · change n = value r i at p
    rcases crystal_row classify hcd cd with ⟨rfl,rfl⟩ | ⟨s,j,rfl,rfl⟩
    · have h := card_bound (r := r) (i := i)
      norm_num at q
      omega
    · change n = value s j at q
      obtain ⟨rfl,rfl⟩ := rows_equal bounded cross (p.symm.trans q) shared
      exact ⟨rfl,rfl⟩

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1.H2 := by
  intro classify bounded cross n a b c d hab hcd ab cd shared
  obtain ⟨rfl, rfl⟩ := row_main classify bounded cross n a b c d hab hcd ab cd shared
  rfl

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3
