import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Probabilistic Existence of a Cover-Down Shell of Size `n / L^60`

Proves `OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1.H2`:
for sufficiently large `n ≡ 1, 5 (mod 6)`, using independent Bernoulli weights with parameter
`p = v / (4 * n)` (`v = n / L^60`, `k = n / L^200`), the upper tail on each part size and the
lower tail on each of the `4 * n` cover-down degrees sum to strictly less than `1`, yielding
subsets of cardinality at most `v` with all cover-down degrees at least `12 * k`, which are
then padded to exact cardinality `v`.
-/

namespace OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H2

open Filter Topology Finset Green97
open scoped BigOperators

private def toZ {n : ℕ} (i : Fin n) : ZMod n := (i.val : ZMod n)

private def ofZ {n : ℕ} [NeZero n] (x : ZMod n) : Fin n := ⟨x.val, ZMod.val_lt x⟩

private lemma toZ_ofZ {n : ℕ} [NeZero n] (x : ZMod n) : toZ (ofZ x) = x :=
  ZMod.natCast_zmod_val x

private lemma ofZ_toZ {n : ℕ} [NeZero n] (i : Fin n) : ofZ (toZ i) = i :=
  Fin.ext (ZMod.val_natCast_of_lt i.isLt)

private def equivFinZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun := toZ
  invFun := ofZ
  left_inv := ofZ_toZ
  right_inv := toZ_ofZ

private def w {n : ℕ} (p : ℝ) (f : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if f i then p else 1 - p

private lemma w_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Fin n → Bool) :
    0 ≤ w p f := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  cases f i <;> simp <;> linarith

private lemma sum_prod_bool {n : ℕ} (g : Fin n → Bool → ℝ) :
    (∑ f : Fin n → Bool, ∏ i : Fin n, g i (f i)) = ∏ i : Fin n, (g i true + g i false) := by
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]

private lemma sum_w_eq_one {n : ℕ} (p : ℝ) : ∑ f : Fin n → Bool, w p f = 1 := by
  unfold w
  rw [sum_prod_bool (fun _ b ↦ if b then p else 1 - p)]
  simp

private def equivComp {n : ℕ} (π : Fin n ≃ Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun f := f ∘ π
  invFun f := f ∘ π.symm
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp

private lemma w_comp {n : ℕ} (p : ℝ) (π : Fin n ≃ Fin n) (f : Fin n → Bool) :
    w p (f ∘ π) = w p f :=
  Equiv.prod_comp π (fun i ↦ if f i then p else 1 - p)

private def cardTrue {n : ℕ} (f : Fin n → Bool) : ℕ :=
  (univ.filter fun i : Fin n ↦ f i = true).card

private lemma prod_ite_const_one {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (c : ℝ) :
    (∏ i : α, if P i then c else (1 : ℝ)) = c ^ (univ.filter P).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma sum_w_mul_two_pow {n : ℕ} (p : ℝ) :
    (∑ f : Fin n → Bool, w p f * (2 : ℝ) ^ cardTrue f) = (1 + p) ^ n := by
  have hterm : ∀ f : Fin n → Bool,
      w p f * (2 : ℝ) ^ cardTrue f = ∏ i : Fin n, if f i then 2 * p else 1 - p := by
    intro f
    unfold w cardTrue
    rw [← prod_ite_const_one (fun i : Fin n ↦ f i = true) (2 : ℝ)]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases f i <;> simp <;> ring
  simp_rw [hterm]
  rw [sum_prod_bool (fun _ b ↦ if b then 2 * p else 1 - p)]
  simp only [↓reduceIte, Bool.false_eq_true]
  have h1 : 2 * p + (1 - p) = 1 + p := by ring
  simp [h1]

private lemma upper_tail_one {n v : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ f : Fin n → Bool, if v < cardTrue f then w p f else 0) ≤
      (1 + p) ^ n / (2 : ℝ) ^ v := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
  rw [le_div_iff₀ h2pos, Finset.sum_mul]
  calc (∑ f : Fin n → Bool, (if v < cardTrue f then w p f else 0) * (2 : ℝ) ^ v)
      ≤ ∑ f : Fin n → Bool, w p f * (2 : ℝ) ^ cardTrue f := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        split_ifs with h
        · refine mul_le_mul_of_nonneg_left ?_ (w_nonneg hp0 hp1 f)
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_of_lt h)
        · rw [zero_mul]
          exact mul_nonneg (w_nonneg hp0 hp1 f) (by positivity)
    _ = (1 + p) ^ n := sum_w_mul_two_pow p

private def equivTriple (n : ℕ) :
    ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool × Bool) where
  toFun t i := (t.1 i, t.2.1 i, t.2.2 i)
  invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2.1, fun i ↦ (f i).2.2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun _ ↦ rfl

private def countTriples {n : ℕ} (π₁ π₂ π₃ : Fin n ≃ Fin n)
    (f₁ f₂ f₃ : Fin n → Bool) : ℕ :=
  (univ.filter fun i : Fin n ↦ f₁ (π₁ i) = true ∧ f₂ (π₂ i) = true ∧ f₃ (π₃ i) = true).card

private lemma sum_w3_half_pow_id {n : ℕ} (p : ℝ) :
    (∑ t : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      w p t.1 * w p t.2.1 * w p t.2.2 *
        (1 / 2 : ℝ) ^ countTriples (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) t.1 t.2.1 t.2.2) =
      (1 - p ^ 3 / 2) ^ n := by
  let G : Bool × Bool × Bool → ℝ := fun b ↦
    (if b.1 then p else 1 - p) * (if b.2.1 then p else 1 - p) * (if b.2.2 then p else 1 - p) *
      (if b.1 = true ∧ b.2.1 = true ∧ b.2.2 = true then (1 / 2 : ℝ) else 1)
  have hterm : ∀ t : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      w p t.1 * w p t.2.1 * w p t.2.2 *
        (1 / 2 : ℝ) ^ countTriples (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) t.1 t.2.1 t.2.2 =
      ∏ i : Fin n, G (equivTriple n t i) := by
    intro t
    have hcard : countTriples (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) t.1 t.2.1 t.2.2 =
        (univ.filter fun i : Fin n ↦ t.1 i = true ∧ t.2.1 i = true ∧ t.2.2 i = true).card := rfl
    rw [hcard, ← prod_ite_const_one
      (fun i : Fin n ↦ t.1 i = true ∧ t.2.1 i = true ∧ t.2.2 i = true) (1 / 2 : ℝ)]
    unfold w
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hterm]
  rw [Equiv.sum_comp (equivTriple n) (fun F : Fin n → Bool × Bool × Bool ↦ ∏ i : Fin n, G (F i))]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool × Bool × Bool) ↦ G b)]
  have hG : (∑ b : Bool × Bool × Bool, G b) = 1 - p ^ 3 / 2 := by
    simp [G, Fintype.sum_prod_type]
    ring
  simp_rw [hG]
  simp

private lemma sum_w3_half_pow {n : ℕ} (p : ℝ) (π₁ π₂ π₃ : Fin n ≃ Fin n) :
    (∑ t : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      w p t.1 * w p t.2.1 * w p t.2.2 *
        (1 / 2 : ℝ) ^ countTriples π₁ π₂ π₃ t.1 t.2.1 t.2.2) =
      (1 - p ^ 3 / 2) ^ n := by
  let e : ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ≃
      ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :=
    Equiv.prodCongr (equivComp π₁) (Equiv.prodCongr (equivComp π₂) (equivComp π₃))
  have hrew : ∀ t : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      w p t.1 * w p t.2.1 * w p t.2.2 * (1 / 2 : ℝ) ^ countTriples π₁ π₂ π₃ t.1 t.2.1 t.2.2 =
      w p (e t).1 * w p (e t).2.1 * w p (e t).2.2 *
        (1 / 2 : ℝ) ^ countTriples (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
          (e t).1 (e t).2.1 (e t).2.2 := by
    intro t
    have h1 : w p (e t).1 = w p t.1 := w_comp p π₁ t.1
    have h2 : w p (e t).2.1 = w p t.2.1 := w_comp p π₂ t.2.1
    have h3 : w p (e t).2.2 = w p t.2.2 := w_comp p π₃ t.2.2
    rw [h1, h2, h3]
    rfl
  simp_rw [hrew]
  rw [Equiv.sum_comp e (fun t ↦ w p t.1 * w p t.2.1 * w p t.2.2 *
    (1 / 2 : ℝ) ^ countTriples (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) t.1 t.2.1 t.2.2)]
  exact sum_w3_half_pow_id p

private lemma lower_tail_triple {n M : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π₁ π₂ π₃ : Fin n ≃ Fin n) :
    (∑ t : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      if countTriples π₁ π₂ π₃ t.1 t.2.1 t.2.2 < M
      then w p t.1 * w p t.2.1 * w p t.2.2 else 0) ≤
      (2 : ℝ) ^ M * (1 - p ^ 3 / 2) ^ n := by
  rw [← sum_w3_half_pow p π₁ π₂ π₃, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hw : 0 ≤ w p t.1 * w p t.2.1 * w p t.2.2 :=
    mul_nonneg (mul_nonneg (w_nonneg hp0 hp1 t.1) (w_nonneg hp0 hp1 t.2.1))
      (w_nonneg hp0 hp1 t.2.2)
  split_ifs with h
  · set c := countTriples π₁ π₂ π₃ t.1 t.2.1 t.2.2
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ c := by
      have hle : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ c :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt h)
      have h1 : (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M = 1 := by
        rw [← mul_pow]; norm_num
      linarith [mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ M)]
    calc w p t.1 * w p t.2.1 * w p t.2.2
        = (w p t.1 * w p t.2.1 * w p t.2.2) * 1 := (mul_one _).symm
      _ ≤ (w p t.1 * w p t.2.1 * w p t.2.2) * ((2 : ℝ) ^ M * (1 / 2 : ℝ) ^ c) :=
          mul_le_mul_of_nonneg_left hpow hw
      _ = (2 : ℝ) ^ M * (w p t.1 * w p t.2.1 * w p t.2.2 * (1 / 2 : ℝ) ^ c) := by ring
  · exact mul_nonneg (by positivity) (mul_nonneg hw (by positivity))

private lemma exp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlt : (Real.exp (1 / 4 : ℝ)) ^ 4 < (3 / 2 : ℝ) ^ 4 := by
    rw [hpow]; linarith [show (3 : ℝ) < (3 / 2 : ℝ) ^ 4 by norm_num]
  by_contra hgt
  push Not at hgt
  have hge : (3 / 2 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (le_of_lt hgt) 4
  linarith

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  linarith

private lemma eventually_scale_bound :
    ∀ᶠ n : ℕ in atTop,
      12 ≤ Nat.log 2 n ∧ 4096 * (Nat.log 2 n) ^ 180 * (Nat.log 2 n + 1) ≤ n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 181 (by norm_num : (1 : ℝ) < 2)
  have hev : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ 181 / (2 : ℝ) ^ m < 1 / 10000 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  refine Filter.eventually_atTop.mpr ⟨2 ^ max M 12, fun n hn ↦ ?_⟩
  have hL_ge : max M 12 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn
  have hL12 : 12 ≤ Nat.log 2 n := le_trans (le_max_right M 12) hL_ge
  have hLM : M ≤ Nat.log 2 n := le_trans (le_max_left M 12) hL_ge
  refine ⟨hL12, ?_⟩
  set L := Nat.log 2 n
  have hratio := hM L hLM
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hL181 : (L : ℝ) ^ 181 * 10000 < (2 : ℝ) ^ L := by
    have h1 := (div_lt_iff₀ h2L_pos).mp hratio
    linarith
  have hL1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    linarith
  have h2Ln : (2 : ℝ) ^ L ≤ (n : ℝ) := by
    have hpos : n ≠ 0 := by
      have : 1 ≤ 2 ^ max M 12 := Nat.one_le_pow _ _ (by norm_num)
      omega
    exact_mod_cast Nat.pow_log_le_self 2 hpos
  have hreal : (4096 : ℝ) * (L : ℝ) ^ 180 * ((L : ℝ) + 1) ≤ (n : ℝ) := by
    have hstep1 : (4096 : ℝ) * (L : ℝ) ^ 180 * ((L : ℝ) + 1) ≤ (8192 : ℝ) * (L : ℝ) ^ 181 := by
      have hpow_nn : (0 : ℝ) ≤ (L : ℝ) ^ 180 := by positivity
      calc (4096 : ℝ) * (L : ℝ) ^ 180 * ((L : ℝ) + 1)
          ≤ (4096 : ℝ) * (L : ℝ) ^ 180 * (2 * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ = (8192 : ℝ) * (L : ℝ) ^ 181 := by ring
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) ^ 181 := by positivity
    linarith
  exact_mod_cast hreal

private lemma exists_shell_of_bounds {n : ℕ} (hodd : Odd n)
    (hL12 : 12 ≤ Nat.log 2 n)
    (hscale : 4096 * (Nat.log 2 n) ^ 180 * (Nat.log 2 n + 1) ≤ n) :
    let L := Nat.log 2 n
    let v := n / L ^ 60
    let k := n / L ^ 200
    let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
    ∃ (VR VC : Finset (Fin n)) (VM VP : Finset (ZMod n)),
      VR.card = v ∧ VC.card = v ∧ VM.card = v ∧ VP.card = v ∧
      (∀ r : Fin n, 12 * k ≤ (univ.filter fun c ↦ c ∈ VC ∧ dm (r, c) ∈ VM ∧ dp (r, c) ∈ VP).card) ∧
      (∀ c : Fin n, 12 * k ≤ (univ.filter fun r ↦ r ∈ VR ∧ dm (r, c) ∈ VM ∧ dp (r, c) ∈ VP).card) ∧
      (∀ m : ZMod n, 12 * k ≤ (univ.filter fun p ↦ dm p = m ∧ p.1 ∈ VR ∧ p.2 ∈ VC ∧ dp p ∈ VP).card) ∧
      (∀ u : ZMod n, 12 * k ≤ (univ.filter fun p ↦ dp p = u ∧ p.1 ∈ VR ∧ p.2 ∈ VC ∧ dm p ∈ VM).card) := by
  dsimp only
  set L := Nat.log 2 n
  set v := n / L ^ 60
  set k := n / L ^ 200
  have hn_pos : 0 < n := by rcases hodd with ⟨m, rfl⟩; omega
  have : NeZero n := ⟨by omega⟩
  have h2u : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hodd)
  rcases h2u with ⟨u2, hu2⟩
  let inv2 : ZMod n := ((u2⁻¹ : (ZMod n)ˣ) : ZMod n)
  have h2inv : (2 : ZMod n) * inv2 = 1 := by
    change (2 : ZMod n) * ((u2⁻¹ : (ZMod n)ˣ) : ZMod n) = 1
    rw [← hu2]
    exact Units.mul_inv u2
  have hL60_pos : 0 < L ^ 60 := by positivity
  have hL180_pos : 0 < L ^ 180 := by positivity
  have hL200_pos : 0 < L ^ 200 := by positivity
  have hL60_le_L180 : L ^ 60 ≤ L ^ 180 := Nat.pow_le_pow_right (by omega) (by omega)
  have hv_le_n : v ≤ n := Nat.div_le_self n _
  have hv_ge : 2048 * L ^ 120 * (L + 1) ≤ v := by
    refine (Nat.le_div_iff_mul_le hL60_pos).mpr ?_
    have hmul : 2048 * L ^ 120 * (L + 1) * L ^ 60 = 2048 * L ^ 180 * (L + 1) := by ring
    rw [hmul]
    exact le_trans (by nlinarith) hscale
  have hv16 : 16 ≤ v := by
    have h1 : 1 ≤ L ^ 120 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hv_half : (n : ℝ) / (2 * (L : ℝ) ^ 60) ≤ (v : ℝ) := by
    have hdiv : n < (v + 1) * L ^ 60 := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ n hL60_pos
    have hL60_le : 2 * L ^ 60 ≤ n := by nlinarith
    have h2v : n ≤ 2 * v * L ^ 60 := by
      have : 1 ≤ v := by omega
      have : (v + 1) * L ^ 60 ≤ 2 * v * L ^ 60 := by nlinarith
      omega
    have h2v_r : (n : ℝ) ≤ (v : ℝ) * (2 * (L : ℝ) ^ 60) := by
      have : (n : ℝ) ≤ ((2 * v * L ^ 60 : ℕ) : ℝ) := by exact_mod_cast h2v
      push_cast at this
      linarith
    exact (div_le_iff₀ (by positivity)).mpr h2v_r
  let p : ℝ := (v : ℝ) / (4 * (n : ℝ))
  have hp0 : 0 ≤ p := by positivity
  have hp14 : p ≤ 1 / 4 := by
    have hvn : (v : ℝ) ≤ (n : ℝ) := by exact_mod_cast hv_le_n
    have hn_r : (0 : ℝ) < (n : ℝ) := by positivity
    rw [show p = (v : ℝ) / (4 * (n : ℝ)) from rfl, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp1 : p ≤ 1 := by linarith
  have hp_lo : 1 / (8 * (L : ℝ) ^ 60) ≤ p := by
    have hn_r : (0 : ℝ) < (n : ℝ) := by positivity
    calc 1 / (8 * (L : ℝ) ^ 60)
        = ((n : ℝ) / (2 * (L : ℝ) ^ 60)) / (4 * (n : ℝ)) := by field_simp [hn_r.ne']; ring
      _ ≤ (v : ℝ) / (4 * (n : ℝ)) := div_le_div_of_nonneg_right hv_half (by positivity)
  -- Bijections for each of the 4 cover-down directions
  let eFZ := equivFinZMod n
  let πR_C (r : Fin n) : Fin n ≃ Fin n := Equiv.refl (Fin n)
  let πR_M (r : Fin n) : Fin n ≃ Fin n :=
    eFZ.trans ((Equiv.subRight (toZ r)).trans eFZ.symm)
  let πR_P (r : Fin n) : Fin n ≃ Fin n :=
    eFZ.trans ((Equiv.addRight (toZ r)).trans eFZ.symm)
  let πC_R (c : Fin n) : Fin n ≃ Fin n := Equiv.refl (Fin n)
  let πC_M (c : Fin n) : Fin n ≃ Fin n :=
    eFZ.trans ((Equiv.subLeft (toZ c)).trans eFZ.symm)
  let πC_P (c : Fin n) : Fin n ≃ Fin n :=
    eFZ.trans ((Equiv.addLeft (toZ c)).trans eFZ.symm)
  let mul2 : ZMod n ≃ ZMod n := {
    toFun := fun x ↦ 2 * x
    invFun := fun x ↦ inv2 * x
    left_inv := fun x ↦ by
      calc inv2 * (2 * x) = ((2 : ZMod n) * inv2) * x := by ring
        _ = 1 * x := by rw [h2inv]
        _ = x := one_mul x
    right_inv := fun x ↦ by
      calc 2 * (inv2 * x) = ((2 : ZMod n) * inv2) * x := by ring
        _ = 1 * x := by rw [h2inv]
        _ = x := one_mul x
  }
  let πM_R (m : ZMod n) : Fin n ≃ Fin n := Equiv.refl (Fin n)
  let πM_C (m : ZMod n) : Fin n ≃ Fin n :=
    eFZ.trans ((Equiv.addLeft m).trans eFZ.symm)
  let πM_P (m : ZMod n) : Fin n ≃ Fin n :=
    eFZ.trans (mul2.trans ((Equiv.addLeft m).trans eFZ.symm))
  let πP_R (u : ZMod n) : Fin n ≃ Fin n := Equiv.refl (Fin n)
  let πP_C (u : ZMod n) : Fin n ≃ Fin n :=
    eFZ.trans ((Equiv.subLeft u).trans eFZ.symm)
  let πP_M (u : ZMod n) : Fin n ≃ Fin n :=
    eFZ.trans (mul2.trans ((Equiv.subLeft u).trans eFZ.symm))
  -- Product space Ω = (Fin n → Bool)^4
  let Ω := (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)
  let W : Ω → ℝ := fun ω ↦ w p ω.1 * w p ω.2.1 * w p ω.2.2.1 * w p ω.2.2.2
  have hW_nn : ∀ ω : Ω, 0 ≤ W ω := fun ω ↦
    mul_nonneg (mul_nonneg (mul_nonneg (w_nonneg hp0 hp1 ω.1) (w_nonneg hp0 hp1 ω.2.1))
      (w_nonneg hp0 hp1 ω.2.2.1)) (w_nonneg hp0 hp1 ω.2.2.2)
  have hW_sum : ∑ ω : Ω, W ω = 1 := by
    simp only [Ω, W, Fintype.sum_prod_type, ← Finset.mul_sum, sum_w_eq_one, mul_one]
  -- Upper tail numeric bound: (1 + p)^n / 2^v < 1 / 16
  have hupper_num : (1 + p) ^ n / (2 : ℝ) ^ v < 1 / 16 := by
    have h1 : (1 + p) ^ n ≤ Real.exp ((v : ℝ) / 4) := by
      have hle : 1 + p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
      calc (1 + p) ^ n
          ≤ (Real.exp p) ^ n := pow_le_pow_left₀ (by linarith) hle n
        _ = Real.exp ((n : ℝ) * p) := (Real.exp_nat_mul p n).symm
        _ = Real.exp ((v : ℝ) / 4) := by
            congr 1
            have hn_r : (0 : ℝ) < (n : ℝ) := by positivity
            simp only [p]; field_simp [hn_r.ne']
    have h2 : Real.exp ((v : ℝ) / 4) / (2 : ℝ) ^ v ≤ (3 / 4 : ℝ) ^ v := by
      have hexp : Real.exp ((v : ℝ) / 4) = (Real.exp (1 / 4 : ℝ)) ^ v := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp, ← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ v
      linarith [exp_quarter_le]
    have h3 : (3 / 4 : ℝ) ^ v ≤ (3 / 4 : ℝ) ^ 16 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hv16
    have h4 : (3 / 4 : ℝ) ^ 16 < (1 / 16 : ℝ) := by norm_num
    calc (1 + p) ^ n / (2 : ℝ) ^ v
        ≤ Real.exp ((v : ℝ) / 4) / (2 : ℝ) ^ v := div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ (3 / 4 : ℝ) ^ v := h2
      _ ≤ (3 / 4 : ℝ) ^ 16 := h3
      _ < 1 / 16 := h4
  -- Lower tail numeric bound: 4 * n * (2^(12*k) * (1 - p^3/2)^n) < 1 / 2
  have h1sub_nn : 0 ≤ 1 - p ^ 3 / 2 := by
    have : p ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hp0 hp14 3
    linarith [show (1 / 4 : ℝ) ^ 3 / 2 ≤ 1 by norm_num]
  have hlower_one : (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n ≤
      Real.exp (-(2 * ((L : ℝ) + 1))) := by
    have h2pow : (2 : ℝ) ^ (12 * k) ≤ Real.exp ((12 * k : ℕ) : ℝ) := by
      calc (2 : ℝ) ^ (12 * k)
          ≤ (Real.exp 1) ^ (12 * k) := pow_le_pow_left₀ (by norm_num) two_le_exp_one _
        _ = Real.exp (((12 * k : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
        _ = Real.exp ((12 * k : ℕ) : ℝ) := by rw [mul_one]
    have h1sub : (1 - p ^ 3 / 2) ^ n ≤ Real.exp (-((n : ℝ) * (p ^ 3 / 2))) := by
      have hle : 1 - p ^ 3 / 2 ≤ Real.exp (-(p ^ 3 / 2)) := by
        linarith [Real.add_one_le_exp (-(p ^ 3 / 2))]
      calc (1 - p ^ 3 / 2) ^ n
          ≤ (Real.exp (-(p ^ 3 / 2))) ^ n := pow_le_pow_left₀ h1sub_nn hle n
        _ = Real.exp ((n : ℝ) * (-(p ^ 3 / 2))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (-((n : ℝ) * (p ^ 3 / 2))) := by congr 1; ring
    have hexp_mul : Real.exp ((12 * k : ℕ) : ℝ) * Real.exp (-((n : ℝ) * (p ^ 3 / 2))) =
        Real.exp (((12 * k : ℕ) : ℝ) - (n : ℝ) * (p ^ 3 / 2)) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    have hnp3 : (n : ℝ) / (1024 * (L : ℝ) ^ 180) ≤ (n : ℝ) * (p ^ 3 / 2) := by
      have hp3 : (1 / (8 * (L : ℝ) ^ 60)) ^ 3 ≤ p ^ 3 :=
        pow_le_pow_left₀ (by positivity) hp_lo 3
      have hsimp : (1 / (8 * (L : ℝ) ^ 60)) ^ 3 / 2 = 1 / (1024 * (L : ℝ) ^ 180) := by
        ring
      calc (n : ℝ) / (1024 * (L : ℝ) ^ 180)
          = (n : ℝ) * (1 / (1024 * (L : ℝ) ^ 180)) := by ring
        _ = (n : ℝ) * ((1 / (8 * (L : ℝ) ^ 60)) ^ 3 / 2) := by rw [hsimp]
        _ ≤ (n : ℝ) * (p ^ 3 / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp3 (by norm_num)) (by positivity)
    have h12k : ((12 * k : ℕ) : ℝ) ≤ (n : ℝ) / (2048 * (L : ℝ) ^ 180) := by
      have hL20 : 24576 ≤ L ^ 20 := by
        have h1 : 12 ^ 20 ≤ L ^ 20 := Nat.pow_le_pow_left hL12 20
        have h2 : 24576 ≤ 12 ^ 20 := by norm_num
        omega
      have hk_mul : k * L ^ 200 ≤ n := Nat.div_mul_le_self n _
      have hnat : 12 * k * (2048 * L ^ 180) ≤ n := by
        have h1 : 12 * k * (2048 * L ^ 180) = k * (24576 * L ^ 180) := by ring
        have h2 : 24576 * L ^ 180 ≤ L ^ 20 * L ^ 180 := Nat.mul_le_mul_right _ hL20
        have h3 : L ^ 20 * L ^ 180 = L ^ 200 := by ring
        rw [h1]
        exact le_trans (Nat.mul_le_mul_left k (h3 ▸ h2)) hk_mul
      have hreal : ((12 * k : ℕ) : ℝ) * (2048 * (L : ℝ) ^ 180) ≤ (n : ℝ) := by
        have : ((12 * k * (2048 * L ^ 180) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        push_cast at this ⊢
        linarith
      exact (le_div_iff₀ (by positivity)).mpr hreal
    have hgap : 2 * ((L : ℝ) + 1) ≤ (n : ℝ) / (2048 * (L : ℝ) ^ 180) := by
      have hreal : (4096 : ℝ) * (L : ℝ) ^ 180 * ((L : ℝ) + 1) ≤ (n : ℝ) := by
        have : ((4096 * L ^ 180 * (L + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hscale
        push_cast at this
        linarith
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hdiff : ((12 * k : ℕ) : ℝ) - (n : ℝ) * (p ^ 3 / 2) ≤ -(2 * ((L : ℝ) + 1)) := by
      have : (n : ℝ) / (1024 * (L : ℝ) ^ 180) = 2 * ((n : ℝ) / (2048 * (L : ℝ) ^ 180)) := by ring
      linarith
    calc (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n
        ≤ Real.exp ((12 * k : ℕ) : ℝ) * Real.exp (-((n : ℝ) * (p ^ 3 / 2))) :=
          mul_le_mul h2pow h1sub (by positivity) (by positivity)
      _ = Real.exp (((12 * k : ℕ) : ℝ) - (n : ℝ) * (p ^ 3 / 2)) := hexp_mul
      _ ≤ Real.exp (-(2 * ((L : ℝ) + 1))) := Real.exp_le_exp.mpr hdiff
  have hlower_sum : 4 * (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) < 1 / 2 := by
    have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n)
    have h2_le : (2 : ℝ) ^ (L + 1) ≤ Real.exp ((L : ℝ) + 1) := by
      calc (2 : ℝ) ^ (L + 1)
          ≤ (Real.exp 1) ^ (L + 1) := pow_le_pow_left₀ (by norm_num) two_le_exp_one _
        _ = Real.exp (((L + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
        _ = Real.exp ((L : ℝ) + 1) := by push_cast; rw [mul_one]
    have hexp_prod : Real.exp ((L : ℝ) + 1) * Real.exp (-(2 * ((L : ℝ) + 1))) =
        Real.exp (-((L : ℝ) + 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_small : Real.exp (-((L : ℝ) + 1)) ≤ 1 / 1024 := by
      have h10 : (10 : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (show 10 ≤ L + 1 by omega)
      have h1 : Real.exp (-((L : ℝ) + 1)) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
      have h2 : (1024 : ℝ) ≤ Real.exp 10 := by
        calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) two_le_exp_one 10
          _ = Real.exp ((10 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 10).symm
          _ = Real.exp 10 := by norm_num
      have h3 : Real.exp (-10) = (Real.exp 10)⁻¹ := Real.exp_neg 10
      calc Real.exp (-((L : ℝ) + 1))
          ≤ Real.exp (-10) := h1
        _ = (Real.exp 10)⁻¹ := h3
        _ ≤ (1024 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
        _ = 1 / 1024 := by norm_num
    calc 4 * (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n)
        ≤ 4 * Real.exp ((L : ℝ) + 1) * Real.exp (-(2 * ((L : ℝ) + 1))) := by
          have h1 : (n : ℝ) ≤ Real.exp ((L : ℝ) + 1) := le_trans hn_lt h2_le
          have h2 : 4 * (n : ℝ) ≤ 4 * Real.exp ((L : ℝ) + 1) := by linarith
          have hnn : 0 ≤ (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n :=
            mul_nonneg (by positivity) (pow_nonneg h1sub_nn n)
          exact mul_le_mul h2 hlower_one hnn (by positivity)
      _ = 4 * (Real.exp ((L : ℝ) + 1) * Real.exp (-(2 * ((L : ℝ) + 1)))) := by ring
      _ = 4 * Real.exp (-((L : ℝ) + 1)) := by rw [hexp_prod]
      _ ≤ 4 * (1 / 1024) := by linarith
      _ < 1 / 2 := by norm_num
  -- Union bound over all 4 size events and 4*n degree events on Ω
  let badW : Ω → ℝ := fun ω ↦
    (if v < cardTrue ω.1 then W ω else 0) +
    (if v < cardTrue ω.2.1 then W ω else 0) +
    (if v < cardTrue ω.2.2.1 then W ω else 0) +
    (if v < cardTrue ω.2.2.2 then W ω else 0) +
    (∑ r : Fin n, if countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0) +
    (∑ c : Fin n, if countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0) +
    (∑ m : ZMod n, if countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2 < 12 * k then W ω else 0) +
    (∑ u : ZMod n, if countTriples (πP_R u) (πP_C u) (πP_M u) ω.1 ω.2.1 ω.2.2.1 < 12 * k then W ω else 0)
  have hsum_bad1 : (∑ ω : Ω, if v < cardTrue ω.1 then W ω else 0) ≤ (1 + p) ^ n / (2 : ℝ) ^ v := by
    simp only [Ω, W, Fintype.sum_prod_type]
    have hrew : ∀ f1 : Fin n → Bool,
        (∑ f2 : Fin n → Bool, ∑ f3 : Fin n → Bool, ∑ f4 : Fin n → Bool,
          if v < cardTrue f1 then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        if v < cardTrue f1 then w p f1 else 0 := by
      intro f1
      split_ifs
      · simp only [← Finset.mul_sum, sum_w_eq_one, mul_one]
      · simp
    simp_rw [hrew]
    exact upper_tail_one hp0 hp1
  have hsum_bad2 : (∑ ω : Ω, if v < cardTrue ω.2.1 then W ω else 0) ≤ (1 + p) ^ n / (2 : ℝ) ^ v := by
    simp only [Ω, W, Fintype.sum_prod_type]
    have hrew : ∀ f1 f2 : Fin n → Bool,
        (∑ f3 : Fin n → Bool, ∑ f4 : Fin n → Bool,
          if v < cardTrue f2 then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        w p f1 * (if v < cardTrue f2 then w p f2 else 0) := by
      intro f1 f2
      split_ifs
      · simp only [← Finset.mul_sum, sum_w_eq_one, mul_one]
      · simp
    simp only [hrew, ← Finset.mul_sum, ← Finset.sum_mul, sum_w_eq_one, one_mul]
    exact upper_tail_one hp0 hp1
  have hsum_bad3 : (∑ ω : Ω, if v < cardTrue ω.2.2.1 then W ω else 0) ≤ (1 + p) ^ n / (2 : ℝ) ^ v := by
    simp only [Ω, W, Fintype.sum_prod_type]
    have hrew : ∀ f1 f2 f3 : Fin n → Bool,
        (∑ f4 : Fin n → Bool,
          if v < cardTrue f3 then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        (w p f1 * w p f2) * (if v < cardTrue f3 then w p f3 else 0) := by
      intro f1 f2 f3
      split_ifs
      · simp only [← Finset.mul_sum, sum_w_eq_one, mul_one]
      · simp
    simp only [hrew, ← Finset.mul_sum, ← Finset.sum_mul, sum_w_eq_one, mul_one, one_mul]
    exact upper_tail_one hp0 hp1
  have hsum_bad4 : (∑ ω : Ω, if v < cardTrue ω.2.2.2 then W ω else 0) ≤ (1 + p) ^ n / (2 : ℝ) ^ v := by
    simp only [Ω, W, Fintype.sum_prod_type]
    have hrew : ∀ f1 f2 f3 f4 : Fin n → Bool,
        (if v < cardTrue f4 then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        (w p f1 * w p f2 * w p f3) * (if v < cardTrue f4 then w p f4 else 0) := by
      intro f1 f2 f3 f4; split_ifs <;> ring
    simp only [hrew, ← Finset.mul_sum, ← Finset.sum_mul, sum_w_eq_one, mul_one, one_mul]
    exact upper_tail_one hp0 hp1
  have hsum_degR : ∀ r : Fin n,
      (∑ ω : Ω, if countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k
        then W ω else 0) ≤ (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n := by
    intro r
    have hlt := lower_tail_triple (M := 12 * k) hp0 hp1 (πR_C r) (πR_M r) (πR_P r)
    simp only [Ω, W, Fintype.sum_prod_type] at hlt ⊢
    have hrew : ∀ f1 f2 f3 f4 : Fin n → Bool,
        (if countTriples (πR_C r) (πR_M r) (πR_P r) f2 f3 f4 < 12 * k
          then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        w p f1 * (if countTriples (πR_C r) (πR_M r) (πR_P r) f2 f3 f4 < 12 * k
          then w p f2 * w p f3 * w p f4 else 0) := by
      intro f1 f2 f3 f4; split_ifs <;> ring
    simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, sum_w_eq_one, one_mul]
    exact hlt
  have hsum_degC : ∀ c : Fin n,
      (∑ ω : Ω, if countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2 < 12 * k
        then W ω else 0) ≤ (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n := by
    intro c
    have hlt := lower_tail_triple (M := 12 * k) hp0 hp1 (πC_R c) (πC_M c) (πC_P c)
    simp only [Ω, W, Fintype.sum_prod_type] at hlt ⊢
    have hrew : ∀ f1 f2 f3 f4 : Fin n → Bool,
        (if countTriples (πC_R c) (πC_M c) (πC_P c) f1 f3 f4 < 12 * k
          then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        w p f2 * (if countTriples (πC_R c) (πC_M c) (πC_P c) f1 f3 f4 < 12 * k
          then w p f1 * w p f3 * w p f4 else 0) := by
      intro f1 f2 f3 f4; split_ifs <;> ring
    simp_rw [hrew]
    have hswap : ∀ f1 : Fin n → Bool,
        (∑ f2 : Fin n → Bool, ∑ f3 : Fin n → Bool, ∑ f4 : Fin n → Bool,
          w p f2 * (if countTriples (πC_R c) (πC_M c) (πC_P c) f1 f3 f4 < 12 * k
            then w p f1 * w p f3 * w p f4 else 0)) =
        ∑ f3 : Fin n → Bool, ∑ f4 : Fin n → Bool,
          if countTriples (πC_R c) (πC_M c) (πC_P c) f1 f3 f4 < 12 * k
            then w p f1 * w p f3 * w p f4 else 0 := by
      intro f1
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_w_eq_one, one_mul]
    simp_rw [hswap]
    exact hlt
  have hsum_degM : ∀ m : ZMod n,
      (∑ ω : Ω, if countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2 < 12 * k
        then W ω else 0) ≤ (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n := by
    intro m
    have hlt := lower_tail_triple (M := 12 * k) hp0 hp1 (πM_R m) (πM_C m) (πM_P m)
    simp only [Ω, W, Fintype.sum_prod_type] at hlt ⊢
    have hrew : ∀ f1 f2 f3 f4 : Fin n → Bool,
        (if countTriples (πM_R m) (πM_C m) (πM_P m) f1 f2 f4 < 12 * k
          then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        w p f3 * (if countTriples (πM_R m) (πM_C m) (πM_P m) f1 f2 f4 < 12 * k
          then w p f1 * w p f2 * w p f4 else 0) := by
      intro f1 f2 f3 f4; split_ifs <;> ring
    simp_rw [hrew]
    have hswap : ∀ f1 f2 : Fin n → Bool,
        (∑ f3 : Fin n → Bool, ∑ f4 : Fin n → Bool,
          w p f3 * (if countTriples (πM_R m) (πM_C m) (πM_P m) f1 f2 f4 < 12 * k
            then w p f1 * w p f2 * w p f4 else 0)) =
        ∑ f4 : Fin n → Bool,
          if countTriples (πM_R m) (πM_C m) (πM_P m) f1 f2 f4 < 12 * k
            then w p f1 * w p f2 * w p f4 else 0 := by
      intro f1 f2
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_w_eq_one, one_mul]
    simp_rw [hswap]
    exact hlt
  have hsum_degP : ∀ u : ZMod n,
      (∑ ω : Ω, if countTriples (πP_R u) (πP_C u) (πP_M u) ω.1 ω.2.1 ω.2.2.1 < 12 * k
        then W ω else 0) ≤ (2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n := by
    intro u
    have hlt := lower_tail_triple (M := 12 * k) hp0 hp1 (πP_R u) (πP_C u) (πP_M u)
    simp only [Ω, W, Fintype.sum_prod_type] at hlt ⊢
    have hrew : ∀ f1 f2 f3 : Fin n → Bool,
        (∑ f4 : Fin n → Bool,
          if countTriples (πP_R u) (πP_C u) (πP_M u) f1 f2 f3 < 12 * k
            then w p f1 * w p f2 * w p f3 * w p f4 else 0) =
        if countTriples (πP_R u) (πP_C u) (πP_M u) f1 f2 f3 < 12 * k
          then w p f1 * w p f2 * w p f3 else 0 := by
      intro f1 f2 f3
      split_ifs
      · simp_rw [← Finset.mul_sum, sum_w_eq_one, mul_one]
      · simp
    simp_rw [hrew]
    exact hlt
  have hbad_lt_one : ∑ ω : Ω, badW ω < 1 := by
    simp only [badW, Finset.sum_add_distrib]
    have hR : (∑ ω : Ω, ∑ r : Fin n,
        if countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0) ≤
        (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by
      rw [Finset.sum_comm]
      calc (∑ r : Fin n, ∑ ω : Ω,
            if countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0)
          ≤ ∑ _r : Fin n, ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) :=
            Finset.sum_le_sum fun r _ ↦ hsum_degR r
        _ = (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by simp
    have hC : (∑ ω : Ω, ∑ c : Fin n,
        if countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0) ≤
        (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by
      rw [Finset.sum_comm]
      calc (∑ c : Fin n, ∑ ω : Ω,
            if countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0)
          ≤ ∑ _c : Fin n, ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) :=
            Finset.sum_le_sum fun c _ ↦ hsum_degC c
        _ = (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by simp
    have hM : (∑ ω : Ω, ∑ m : ZMod n,
        if countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2 < 12 * k then W ω else 0) ≤
        (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by
      rw [Finset.sum_comm]
      calc (∑ m : ZMod n, ∑ ω : Ω,
            if countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2 < 12 * k then W ω else 0)
          ≤ ∑ _m : ZMod n, ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) :=
            Finset.sum_le_sum fun m _ ↦ hsum_degM m
        _ = (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by simp [ZMod.card]
    have hP : (∑ ω : Ω, ∑ u : ZMod n,
        if countTriples (πP_R u) (πP_C u) (πP_M u) ω.1 ω.2.1 ω.2.2.1 < 12 * k then W ω else 0) ≤
        (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by
      rw [Finset.sum_comm]
      calc (∑ u : ZMod n, ∑ ω : Ω,
            if countTriples (πP_R u) (πP_C u) (πP_M u) ω.1 ω.2.1 ω.2.2.1 < 12 * k then W ω else 0)
          ≤ ∑ _u : ZMod n, ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) :=
            Finset.sum_le_sum fun u _ ↦ hsum_degP u
        _ = (n : ℝ) * ((2 : ℝ) ^ (12 * k) * (1 - p ^ 3 / 2) ^ n) := by simp [ZMod.card]
    linarith
  have hexists : ∃ ω : Ω,
      cardTrue ω.1 ≤ v ∧ cardTrue ω.2.1 ≤ v ∧ cardTrue ω.2.2.1 ≤ v ∧ cardTrue ω.2.2.2 ≤ v ∧
      (∀ r : Fin n, 12 * k ≤ countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2) ∧
      (∀ c : Fin n, 12 * k ≤ countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2) ∧
      (∀ m : ZMod n, 12 * k ≤ countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2) ∧
      (∀ u : ZMod n, 12 * k ≤ countTriples (πP_R u) (πP_C u) (πP_M u) ω.1 ω.2.1 ω.2.2.1) := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ ω : Ω, W ω ≤ ∑ ω : Ω, badW ω := by
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      have hw0 := hW_nn ω
      have hterm_nn : ∀ P : Prop, [Decidable P] → (0 : ℝ) ≤ if P then W ω else 0 := by
        intro P _; split_ifs <;> linarith
      have hsR_nn : 0 ≤ ∑ r : Fin n,
          if countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0 :=
        Finset.sum_nonneg fun r _ ↦ hterm_nn _
      have hsC_nn : 0 ≤ ∑ c : Fin n,
          if countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0 :=
        Finset.sum_nonneg fun c _ ↦ hterm_nn _
      have hsM_nn : 0 ≤ ∑ m : ZMod n,
          if countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2 < 12 * k then W ω else 0 :=
        Finset.sum_nonneg fun m _ ↦ hterm_nn _
      have hsP_nn : 0 ≤ ∑ u : ZMod n,
          if countTriples (πP_R u) (πP_C u) (πP_M u) ω.1 ω.2.1 ω.2.2.1 < 12 * k then W ω else 0 :=
        Finset.sum_nonneg fun u _ ↦ hterm_nn _
      have h1_nn := hterm_nn (v < cardTrue ω.1)
      have h2_nn := hterm_nn (v < cardTrue ω.2.1)
      have h3_nn := hterm_nn (v < cardTrue ω.2.2.1)
      have h4_nn := hterm_nn (v < cardTrue ω.2.2.2)
      by_cases h1 : cardTrue ω.1 ≤ v
      · by_cases h2 : cardTrue ω.2.1 ≤ v
        · by_cases h3 : cardTrue ω.2.2.1 ≤ v
          · by_cases h4 : cardTrue ω.2.2.2 ≤ v
            · by_cases hR : ∀ r : Fin n, 12 * k ≤ countTriples (πR_C r) (πR_M r) (πR_P r) ω.2.1 ω.2.2.1 ω.2.2.2
              · by_cases hC : ∀ c : Fin n, 12 * k ≤ countTriples (πC_R c) (πC_M c) (πC_P c) ω.1 ω.2.2.1 ω.2.2.2
                · by_cases hM : ∀ m : ZMod n, 12 * k ≤ countTriples (πM_R m) (πM_C m) (πM_P m) ω.1 ω.2.1 ω.2.2.2
                  · rcases hnone ω h1 h2 h3 h4 hR hC hM with ⟨u, hu⟩
                    have hleP : W ω ≤ ∑ u' : ZMod n,
                        if countTriples (πP_R u') (πP_C u') (πP_M u') ω.1 ω.2.1 ω.2.2.1 < 12 * k then W ω else 0 := by
                      have hmem := Finset.single_le_sum (f := fun u' : ZMod n ↦
                        if countTriples (πP_R u') (πP_C u') (πP_M u') ω.1 ω.2.1 ω.2.2.1 < 12 * k then W ω else 0)
                        (fun u' _ ↦ hterm_nn _) (Finset.mem_univ u)
                      rwa [if_pos hu] at hmem
                    dsimp only [badW]; linarith
                  · push Not at hM; rcases hM with ⟨m, hm⟩
                    have hleM : W ω ≤ ∑ m' : ZMod n,
                        if countTriples (πM_R m') (πM_C m') (πM_P m') ω.1 ω.2.1 ω.2.2.2 < 12 * k then W ω else 0 := by
                      have hmem := Finset.single_le_sum (f := fun m' : ZMod n ↦
                        if countTriples (πM_R m') (πM_C m') (πM_P m') ω.1 ω.2.1 ω.2.2.2 < 12 * k then W ω else 0)
                        (fun m' _ ↦ hterm_nn _) (Finset.mem_univ m)
                      rwa [if_pos hm] at hmem
                    dsimp only [badW]; linarith
                · push Not at hC; rcases hC with ⟨c, hc⟩
                  have hleC : W ω ≤ ∑ c' : Fin n,
                      if countTriples (πC_R c') (πC_M c') (πC_P c') ω.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0 := by
                    have hmem := Finset.single_le_sum (f := fun c' : Fin n ↦
                      if countTriples (πC_R c') (πC_M c') (πC_P c') ω.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0)
                      (fun c' _ ↦ hterm_nn _) (Finset.mem_univ c)
                    rwa [if_pos hc] at hmem
                  dsimp only [badW]; linarith
              · push Not at hR; rcases hR with ⟨r, hr⟩
                have hleR : W ω ≤ ∑ r' : Fin n,
                    if countTriples (πR_C r') (πR_M r') (πR_P r') ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0 := by
                  have hmem := Finset.single_le_sum (f := fun r' : Fin n ↦
                    if countTriples (πR_C r') (πR_M r') (πR_P r') ω.2.1 ω.2.2.1 ω.2.2.2 < 12 * k then W ω else 0)
                    (fun r' _ ↦ hterm_nn _) (Finset.mem_univ r)
                  rwa [if_pos hr] at hmem
                dsimp only [badW]; linarith
            · have hlt : v < cardTrue ω.2.2.2 := by omega
              dsimp only [badW]; rw [if_pos hlt]; linarith
          · have hlt : v < cardTrue ω.2.2.1 := by omega
            dsimp only [badW]; rw [if_pos hlt]; linarith
        · have hlt : v < cardTrue ω.2.1 := by omega
          dsimp only [badW]; rw [if_pos hlt]; linarith
      · have hlt : v < cardTrue ω.1 := by omega
        dsimp only [badW]; rw [if_pos hlt]; linarith
    linarith [hW_sum, hbad_lt_one]
  rcases hexists with ⟨⟨fR, fC, fM, fP⟩, hfR, hfC, hfM, hfP, hdegR, hdegC, hdegM, hdegP⟩
  let VR0 : Finset (Fin n) := univ.filter fun i : Fin n ↦ fR i = true
  let VC0 : Finset (Fin n) := univ.filter fun i : Fin n ↦ fC i = true
  let VM0 : Finset (ZMod n) := univ.filter fun x : ZMod n ↦ fM (ofZ x) = true
  let VP0 : Finset (ZMod n) := univ.filter fun x : ZMod n ↦ fP (ofZ x) = true
  have hVM0_card : VM0.card = cardTrue fM := by
    refine Finset.card_bij (fun x _ ↦ ofZ x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, VM0] at hx ⊢
      exact hx
    · intro x _ y _ hxy
      have := congrArg toZ hxy
      rwa [toZ_ofZ, toZ_ofZ] at this
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, VM0] at hi ⊢
      exact ⟨toZ i, by rwa [ofZ_toZ], ofZ_toZ i⟩
  have hVP0_card : VP0.card = cardTrue fP := by
    refine Finset.card_bij (fun x _ ↦ ofZ x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, VP0] at hx ⊢
      exact hx
    · intro x _ y _ hxy
      have := congrArg toZ hxy
      rwa [toZ_ofZ, toZ_ofZ] at this
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, VP0] at hi ⊢
      exact ⟨toZ i, by rwa [ofZ_toZ], ofZ_toZ i⟩
  rcases Finset.exists_subsuperset_card_eq (Finset.subset_univ VR0) hfR
      (by simpa [Finset.card_univ, Fintype.card_fin] using hv_le_n) with
    ⟨VR, hVR0, _, hVRc⟩
  rcases Finset.exists_subsuperset_card_eq (Finset.subset_univ VC0) hfC
      (by simpa [Finset.card_univ, Fintype.card_fin] using hv_le_n) with
    ⟨VC, hVC0, _, hVCc⟩
  rcases Finset.exists_subsuperset_card_eq (Finset.subset_univ VM0) (hVM0_card.symm ▸ hfM)
      (by simpa [Finset.card_univ, ZMod.card] using hv_le_n) with ⟨VM, hVM0, _, hVMc⟩
  rcases Finset.exists_subsuperset_card_eq (Finset.subset_univ VP0) (hVP0_card.symm ▸ hfP)
      (by simpa [Finset.card_univ, ZMod.card] using hv_le_n) with ⟨VP, hVP0, _, hVPc⟩
  refine ⟨VR, VC, VM, VP, hVRc, hVCc, hVMc, hVPc, ?_, ?_, ?_, ?_⟩
  · intro r
    refine le_trans (hdegR r) ?_
    refine Finset.card_le_card fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, πR_C, πR_M, πR_P, eFZ,
      Equiv.refl_apply, Equiv.trans_apply, Equiv.subRight_apply, Equiv.addRight,
      equivFinZMod, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hc ⊢
    exact ⟨hVC0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1⟩),
      hVM0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2.1⟩),
      hVP0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2.2⟩)⟩
  · intro c
    refine le_trans (hdegC c) ?_
    refine Finset.card_le_card fun r hr ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, πC_R, πC_M, πC_P, eFZ,
      Equiv.refl_apply, Equiv.trans_apply, Equiv.subLeft_apply, Equiv.addLeft,
      equivFinZMod, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hr ⊢
    exact ⟨hVR0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1⟩),
      hVM0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.1⟩),
      hVP0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2⟩)⟩
  · intro m
    refine le_trans (hdegM m) ?_
    refine Finset.card_le_card_of_injOn (fun r ↦ (r, ofZ (m + toZ r))) ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, πM_R, πM_C, πM_P,
        eFZ, mul2, Equiv.refl_apply, Equiv.trans_apply, Equiv.addLeft,
        equivFinZMod, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hr ⊢
      have hdm : toZ (ofZ (m + toZ r)) - toZ r = m := by rw [toZ_ofZ]; ring
      have hdp : toZ (ofZ (m + toZ r)) + toZ r = m + 2 * toZ r := by rw [toZ_ofZ]; ring
      refine ⟨hdm, hVR0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1⟩),
        hVC0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.1⟩), ?_⟩
      change toZ (ofZ (m + toZ r)) + toZ r ∈ VP
      rw [hdp]
      exact hVP0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2⟩)
    · intro r1 _ r2 _ hEq
      exact congrArg Prod.fst hEq
  · intro u
    refine le_trans (hdegP u) ?_
    refine Finset.card_le_card_of_injOn (fun r ↦ (r, ofZ (u - toZ r))) ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, πP_R, πP_C, πP_M,
        eFZ, mul2, Equiv.refl_apply, Equiv.trans_apply, Equiv.subLeft_apply,
        equivFinZMod, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hr ⊢
      have hdp : toZ (ofZ (u - toZ r)) + toZ r = u := by rw [toZ_ofZ]; ring
      have hdm : toZ (ofZ (u - toZ r)) - toZ r = u - 2 * toZ r := by rw [toZ_ofZ]; ring
      refine ⟨hdp, hVR0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1⟩),
        hVC0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.1⟩), ?_⟩
      change toZ (ofZ (u - toZ r)) - toZ r ∈ VM
      rw [hdm]
      exact hVM0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2⟩)
    · intro r1 _ r2 _ hEq
      exact congrArg Prod.fst hEq

theorem prove_H2 :
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1.H2 := by
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h ↦ h)
  have hsc : ∀ᶠ n : ℕ in toroidalDegrees,
      12 ≤ Nat.log 2 n ∧ 4096 * (Nat.log 2 n) ^ 180 * (Nat.log 2 n + 1) ≤ n :=
    Filter.Eventually.filter_mono inf_le_left eventually_scale_bound
  filter_upwards [hmod, hsc] with n hmodn ⟨hL12, hscale⟩
  have hodd : Odd n := by
    rcases hmodn with h | h <;> exact ⟨n / 2, by omega⟩
  exact exists_shell_of_bounds hodd hL12 hscale

end OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H2.prove_H2
