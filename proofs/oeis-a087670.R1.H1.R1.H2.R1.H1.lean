import OMAReductions.R_oeis_a087670_R1_H1_R1_H2_R1
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

namespace OMA.A087670Composite

/-- Numerator evolution as long as the denominator `d` is retained. -/
def step (d u : ℕ) : ℕ := u * (u / d)

/-- Each of the first `k+1` numerators is coprime to `d`. -/
def Alive (d : ℕ) : ℕ → ℕ → Prop
  | 0, u => Nat.Coprime d u
  | k + 1, u => Nat.Coprime d u ∧ Alive d k (step d u)

instance aliveDecidable (d k u : ℕ) : Decidable (Alive d k u) := by
  induction k generalizing u with
  | zero => unfold Alive; infer_instance
  | succ k ih =>
    change Decidable (Nat.Coprime d u ∧ Alive d k (step d u))
    exact instDecidableAnd

theorem step_modEq {d k a b : ℕ} (h : a ≡ b [MOD d ^ (k + 1)]) :
    step d a ≡ step d b [MOD d ^ k] := by
  have ha := h.of_dvd (Nat.pow_dvd_pow d (Nat.le_succ k))
  have hdiv : a / d ≡ b / d [MOD d ^ k] := by
    change a % (d ^ (k + 1)) = b % (d ^ (k + 1)) at h
    rw [pow_succ] at h
    have h' := congrArg (· / d) h
    change (a / d) % (d ^ k) = (b / d) % (d ^ k)
    simpa only [Nat.mod_mul_left_div_self] using h'
  exact ha.mul hdiv

private theorem coprime_modEq {d a b : ℕ} (h : a ≡ b [MOD d]) :
    Nat.Coprime d a ↔ Nat.Coprime d b := by
  change a % d = b % d at h
  change Nat.gcd d a = 1 ↔ Nat.gcd d b = 1
  rw [Nat.gcd_rec d a, Nat.gcd_rec d b, h]

theorem alive_modEq {d k a b : ℕ} (h : a ≡ b [MOD d ^ (k + 1)]) :
    Alive d k a ↔ Alive d k b := by
  induction k generalizing a b with
  | zero =>
    apply coprime_modEq
    simpa only [Nat.zero_add, pow_one] using h
  | succ k ih =>
    have he := h.of_dvd (show d ∣ d ^ (k + 1 + 1) from dvd_pow_self d (by omega))
    change (Nat.Coprime d a ∧ Alive d k (step d a)) ↔
      (Nat.Coprime d b ∧ Alive d k (step d b))
    rw [coprime_modEq he, ih (step_modEq h)]

theorem alive_mod (d k u : ℕ) : Alive d k (u % d ^ (k + 1)) ↔ Alive d k u := by
  apply alive_modEq
  exact Nat.mod_mod _ _

theorem alive_iff_iterates (d k u : ℕ) :
    Alive d k u ↔ ∀ i ≤ k, Nat.Coprime d ((step d)^[i] u) := by
  induction k generalizing u with
  | zero =>
    simp only [Alive, Nat.le_zero, forall_eq, Function.iterate_zero_apply]
  | succ k ih =>
    change (Nat.Coprime d u ∧ Alive d k (step d u)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h0, hs⟩ (i | i) hi
      · exact h0
      · rw [Function.iterate_succ_apply]
        exact hs i (by omega)
    · intro h
      refine ⟨h 0 (Nat.zero_le _), fun i hi => ?_⟩
      simpa only [Function.iterate_succ_apply] using h (i + 1) (by omega)

private def branch (d k : ℕ) (hd : 0 < d) (r : Fin d) (q : Fin (d^k)) : Fin (d^k) :=
  ⟨((r.val + d*q.val)*q.val) % d^k, Nat.mod_lt _ (pow_pos hd _)⟩

private theorem branch_injective (d k : ℕ) (hd : 0 < d) (r : Fin d)
    (hr : Nat.Coprime d r.val) : Function.Injective (branch d k hd r) := by
  intro a b hab
  have hmod : (r.val+d*a.val)*a.val ≡ (r.val+d*b.val)*b.val [MOD d^k] :=
    congrArg Fin.val hab
  let c := r.val + d*(a.val+b.val)
  have hc : Nat.Coprime d c :=
    (Nat.coprime_add_mul_left_right d r.val (a.val+b.val)).2 hr
  have hfactor : c*a.val ≡ c*b.val [MOD d^k] := by
    rw [show c*a.val = (r.val+d*a.val)*a.val + d*a.val*b.val by dsimp [c]; ring,
      show c*b.val = (r.val+d*b.val)*b.val + d*a.val*b.val by dsimp [c]; ring]
    exact hmod.add_right _
  exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime (hc.pow_left k) hfactor).eq_of_lt_of_lt
    a.isLt b.isLt)

/-- A branch whose first digit is a unit permutes the residues at every depth. -/
noncomputable def branchEquiv (d k : ℕ) (hd : 0 < d) (r : Fin d) (hr : Nat.Coprime d r.val) :
    Fin (d^k) ≃ Fin (d^k) :=
  Equiv.ofBijective (branch d k hd r)
    ⟨branch_injective d k hd r hr, Finite.surjective_of_injective (branch_injective d k hd r hr)⟩

@[simp] theorem branchEquiv_apply_val (d k : ℕ) (hd : 0 < d) (r : Fin d)
    (hr : Nat.Coprime d r.val) (q : Fin (d^k)) :
    (branchEquiv d k hd r hr q).val = ((r.val + d*q.val)*q.val) % d^k := rfl

private abbrev UnitDigit (d : ℕ) := {r : Fin d // Nat.Coprime d r.val}

private abbrev Survivors (d k : ℕ) := {x : Fin (d ^ (k + 1)) // Alive d k x.val}

private def merge (d k : ℕ) : Fin (d ^ k) × Fin d ≃ Fin (d ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ d k).symm)

private theorem alive_merge {d : ℕ} (hd : 0 < d) (k : ℕ) (q : Fin (d ^ (k + 1))) (r : Fin d) :
    Alive d (k + 1) (merge d (k + 1) (q, r)).val ↔
      Nat.Coprime d r.val ∧ Alive d k (((r.val + d * q.val) * q.val) % d ^ (k + 1)) := by
  change (Nat.Coprime d (r.val + d*q.val) ∧ Alive d k (step d (r.val + d*q.val))) ↔ _
  rw [Nat.coprime_add_mul_left_right, step, Nat.add_mul_div_left _ _ hd,
    Nat.div_eq_of_lt r.isLt, zero_add, alive_mod]

private noncomputable def successorEquiv {d : ℕ} (hd : 0 < d) (k : ℕ) :
    Survivors d (k + 1) ≃ UnitDigit d × Survivors d k where
  toFun u := by
    let b := (merge d (k + 1)).symm u.val
    have hb : merge d (k + 1) (b.1, b.2) = u.val := by
      rw [Prod.eta]
      exact (merge d (k + 1)).apply_symm_apply u.val
    have h := (alive_merge hd k b.1 b.2).1 (by rw [hb]; exact u.property)
    refine (⟨b.2, h.1⟩, ⟨branchEquiv d (k + 1) hd b.2 h.1 b.1, ?_⟩)
    rw [branchEquiv_apply_val]
    exact h.2
  invFun v := by
    let q := (branchEquiv d (k + 1) hd v.1.val v.1.property).symm v.2.val
    refine ⟨merge d (k + 1) (q, v.1.val), (alive_merge hd k q v.1.val).2 ⟨v.1.property, ?_⟩⟩
    have hq := (branchEquiv d (k + 1) hd v.1.val v.1.property).apply_symm_apply v.2.val
    rw [← branchEquiv_apply_val d (k + 1) hd v.1.val v.1.property q, hq]
    exact v.2.property
  left_inv u := by
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply, Prod.eta, Equiv.apply_symm_apply]
  right_inv v := by
    apply Prod.ext <;> apply Subtype.ext <;> simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem digit_card (d : ℕ) : Nat.card (UnitDigit d) = d.totient := by
  let e : UnitDigit d ≃ {u : ℕ // u < d ∧ Nat.Coprime d u} :=
    { toFun := fun r => ⟨r.val.val, r.val.isLt, r.property⟩
      invFun := fun u => ⟨⟨u.val, u.property.1⟩, u.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.totient_eq_card_lt_and_coprime d).symm

/-- Exactly `φ(d)^(k+1)` classes modulo `d^(k+1)` have coprime numerators
before and after each of the first `k` updates. -/
theorem survivor_card {d : ℕ} (hd : 0 < d) (k : ℕ) :
    Nat.card {u : Fin (d ^ (k + 1)) // Alive d k u.val} = d.totient ^ (k + 1) := by
  induction k with
  | zero =>
    let e := (finCongr (pow_one d)).subtypeEquiv (p := fun u => Alive d 0 u.val)
      (q := fun u => Nat.Coprime d u.val) (fun _ => Iff.rfl)
    exact (Nat.card_congr e).trans (by rw [digit_card d, pow_one])
  | succ k ih =>
    rw [Nat.card_congr (successorEquiv hd k), Nat.card_prod, digit_card d, ih]
    exact (pow_succ' _ _).symm

end OMA.A087670Composite

namespace OMA.A087670Composite

open Filter
open scoped Topology

private noncomputable def intervalCount (bad : ℕ → Prop) (a b : ℕ) : ℕ :=
  open Classical in ((Finset.Ico a b).filter bad).card

private theorem intervalCount_eq_card (bad : ℕ → Prop) (a b : ℕ) :
    intervalCount bad a b = Nat.card {i : ℕ // i ∈ Set.Ico a b ∧ bad i} := by
  classical
  let e : ↥((Finset.Ico a b).filter bad) ≃ {i : ℕ // i ∈ Set.Ico a b ∧ bad i} :=
    Equiv.subtypeEquivRight (by intro i; simp only [Finset.mem_filter, Finset.mem_Ico, Set.mem_Ico])
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

private theorem initialCount_eq_card (bad : ℕ → Prop) (N : ℕ) :
    intervalCount bad 0 N = Nat.card {i : Fin N // bad i.val} := by
  rw [intervalCount_eq_card]
  exact Nat.card_congr
    { toFun := fun i => ⟨⟨i.val, i.property.1.2⟩, i.property.2⟩
      invFun := fun i => ⟨i.val.val, ⟨Nat.zero_le _, i.val.isLt⟩, i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem intervalCount_split (bad : ℕ → Prop) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalCount bad a c = intervalCount bad a b + intervalCount bad b c := by
  classical
  have hI : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  unfold intervalCount
  rw [hI, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun i hi hj =>
    (not_lt_of_ge (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2

private theorem intervalCount_le_width (bad : ℕ → Prop) (a b : ℕ) :
    intervalCount bad a b ≤ b - a := by
  classical
  simpa only [intervalCount, Nat.card_Ico] using Finset.card_filter_le (Finset.Ico a b) bad

private theorem initialCount_mono (bad : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) :
    intervalCount bad 0 a ≤ intervalCount bad 0 b := by
  rw [intervalCount_split bad (Nat.zero_le a) hab]
  omega

private theorem intervalCount_blocks (bad : ℕ → Prop) (a T B q : ℕ)
    (h : ∀ i < q, intervalCount bad (a + i * T) (a + i * T + T) ≤ B) :
    intervalCount bad a (a + q * T) ≤ q * B := by
  induction q with
  | zero =>
    simpa using intervalCount_le_width bad a a
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, intervalCount_split bad (Nat.le_add_right ..)
      (Nat.le_add_right ..), Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h q (by omega))

private theorem intervalCount_slab (bad : ℕ → Prop) (T B shift k : ℕ) (hT : 0 < T)
    (hk : shift ≤ 2 ^ k) (hW : T * T ≤ 2 ^ k)
    (h : ∀ base, (2 : ℕ) ^ k ≤ base + shift → base + T + shift ≤ 2 ^ (k + 1) →
      intervalCount bad base (base + T) ≤ B) :
    T * intervalCount bad (2 ^ k - shift) (2 ^ (k + 1) - shift) ≤ (B + 1) * 2 ^ k := by
  let W : ℕ := 2 ^ k
  let a := W - shift
  let q := W / T
  have hWs : shift ≤ W := hk
  have hnext : a + W = 2 ^ (k + 1) - shift := by
    rw [pow_succ]
    change (W - shift) + W = W * 2 - shift
    omega
  have hq : q * T ≤ W := Nat.div_mul_le_self W T
  have hs : ∀ i < q, intervalCount bad (a + i * T) (a + i * T + T) ≤ B := by
    intro i hi
    have hiq := Nat.mul_le_mul_right T (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hiq
    apply h
    · change W ≤ a + i * T + shift
      dsimp [a]
      omega
    · rw [pow_succ]
      change a + i * T + T + shift ≤ W * 2
      dsimp [a]
      omega
  have hremainder : W - q * T < T := by
    have hm := Nat.mod_add_div W T
    have hlt := Nat.mod_lt W hT
    change W % T + T * q = W at hm
    rw [Nat.mul_comm T q] at hm
    omega
  have hbound : intervalCount bad a (a + W) ≤ q * B + T := by
    rw [intervalCount_split bad (Nat.le_add_right ..) (Nat.add_le_add_left hq a)]
    have htail := intervalCount_le_width bad (a + q * T) (a + W)
    have hdiff : a + W - (a + q * T) = W - q * T := by omega
    rw [hdiff] at htail
    exact Nat.add_le_add (intervalCount_blocks bad a T B q hs) (by omega)
  rw [← hnext]
  calc
    _ ≤ T * (q * B + T) := Nat.mul_le_mul_left _ hbound
    _ = q * T * B + T * T := by ring
    _ ≤ W * B + W := Nat.add_le_add (Nat.mul_le_mul_right _ hq) hW
    _ = (B + 1) * W := by ring

private theorem initialCount_dyadic (bad : ℕ → Prop) (T B shift K : ℕ) (hT : 0 < T)
    (hK : shift ≤ 2 ^ K) (hW : T * T ≤ 2 ^ K)
    (h : ∀ k base, (2 : ℕ) ^ k ≤ base + shift → base + T + shift ≤ 2 ^ (k + 1) →
      intervalCount bad base (base + T) ≤ B) :
    ∀ k ≥ K, T * intervalCount bad 0 (2 ^ k - shift) ≤
      T * intervalCount bad 0 (2 ^ K - shift) + (B + 1) * 2 ^ k := by
  have step (k : ℕ) (hk : K ≤ k) :
      T * intervalCount bad (2 ^ k - shift) (2 ^ (k + 1) - shift) ≤ (B + 1) * 2 ^ k :=
    intervalCount_slab bad T B shift k hT (hK.trans (Nat.pow_le_pow_right (by decide) hk))
      (hW.trans (Nat.pow_le_pow_right (by decide) hk)) (h k)
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact Nat.le_add_right ..
  | succ k hk ih =>
    have hends : (2 : ℕ) ^ k - shift ≤ 2 ^ (k + 1) - shift :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) _
    rw [intervalCount_split bad (Nat.zero_le _) hends, Nat.mul_add]
    calc
      _ ≤ (T * intervalCount bad 0 (2 ^ K - shift) + (B + 1) * 2 ^ k) +
          (B + 1) * 2 ^ k := Nat.add_le_add ih (step k hk)
      _ = _ := by rw [pow_succ]; ring

/-- Uniform bounds on fixed-length blocks at each dyadic scale give
density zero when the ratio of the bound to the block length can tend to zero. -/
theorem dyadic_density_zero_of_blocks (bad : ℕ → Prop) (shift : ℕ)
    (h : ∀ η : ℝ, 0 < η →
      ∃ T B : ℕ, 0 < T ∧ ((B : ℝ) + 1)/T < η ∧
        ∀ k base, (2 : ℕ) ^ k ≤ base + shift →
          base + T + shift ≤ 2 ^ (k + 1) →
          Nat.card {a : ℕ // a ∈ Set.Ico base (base+T) ∧ bad a} ≤ B) :
    Tendsto (fun N => (Nat.card {a : Fin N // bad a.val} : ℝ) / N) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r hr
    exact Eventually.of_forall fun _ => hr.trans_le (by positivity)
  intro ε hε
  obtain ⟨T, B, hT, hsmall, hblocks⟩ := h (ε/8) (by positivity)
  let K := T*T + shift + 1
  let C := intervalCount bad 0 (2^K - shift)
  let R : ℝ := ((B : ℝ)+1)/T
  have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hsh : shift ≤ 2 ^ K := by
    exact (show shift ≤ K by dsimp [K]; omega).trans Nat.lt_two_pow_self.le
  have htail := tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)
  filter_upwards [(tendsto_order.1 htail).2 (ε/2) (by positivity),
    eventually_ge_atTop (2 ^ K : ℕ)] with N hN hNK
  have hN1 : 1 ≤ N := (Nat.one_le_pow _ _ (by decide)).trans hNK
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN1
  let k := (N + shift).log2 + 1
  have hk : K ≤ k := by
    have hKN : (2 : ℕ) ^ K ≤ N + shift := by omega
    have := (Nat.le_log2 (by omega : N + shift ≠ 0)).2 hKN
    omega
  have hend : N ≤ 2 ^ k - shift := by
    have := Nat.lt_log2_self (n := N + shift)
    dsimp [k]
    omega
  have hfactor : (2 : ℕ)^k ≤ 4*N := by
    dsimp [k]
    rw [pow_succ]
    have := Nat.log2_self_le (by omega : N + shift ≠ 0)
    omega
  have hKpow : T*T ≤ 2^K := by
    exact (show T*T ≤ K by dsimp [K]; omega).trans Nat.lt_two_pow_self.le
  have hcount := initialCount_dyadic bad T B shift K hT hsh hKpow
    (fun j base hlo hhi => (intervalCount_eq_card ..).trans_le (hblocks j base hlo hhi)) k hk
  have hscaled : T * Nat.card {a : Fin N // bad a.val} ≤ T*C + (B+1)*2^k := by
    rw [← initialCount_eq_card]
    exact (Nat.mul_le_mul_left _ (initialCount_mono bad hend)).trans hcount
  have hcountR : (Nat.card {a : Fin N // bad a.val} : ℝ) ≤ C + R * ((2 : ℕ)^k : ℕ) := by
    calc
      _ ≤ ((T : ℝ)*C + ((B : ℝ)+1)*((2 : ℕ)^k : ℕ))/T := by
        apply (le_div_iff₀ hTr).2
        rw [mul_comm _ (T : ℝ)]
        exact_mod_cast hscaled
      _ = _ := by dsimp [R]; field_simp
  have hfactorR : (((2 : ℕ)^k : ℕ) : ℝ) ≤ 4*(N : ℝ) := by exact_mod_cast hfactor
  calc
    _ ≤ ((C : ℝ) + R*((2 : ℕ)^k : ℕ))/N := div_le_div_of_nonneg_right hcountR hNr.le
    _ ≤ ((C : ℝ) + R*(4*(N : ℝ)))/N := by gcongr
    _ = (C : ℝ)/N + 4*R := by field_simp
    _ < ε := by linarith

end OMA.A087670Composite

namespace OMA.A087670Composite

/-- The first exponent at which the order of `2` begins to grow by factors of `p`. -/
noncomputable def twoOrderThreshold (p : ℕ) : ℕ :=
  ((2 : ℕ) ^ orderOf (2 : ZMod p) - 1).factorization p

/-- At an odd prime the order of `2` is constant up to the threshold, then
gains a factor of `p` at every successive prime power. -/
theorem orderOf_two_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    1 ≤ twoOrderThreshold p ∧ ∀ n : ℕ, 0 < n →
      orderOf (2 : ZMod (p^n)) = orderOf (2 : ZMod p) * p^(n-twoOrderThreshold p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let a := orderOf (2 : ZMod p)
  let D := (2 : ℕ)^a - 1
  let c := twoOrderThreshold p
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact hp2.not_ge (Nat.le_of_dvd (by decide) hdiv)
  have ha : 0 < a := by
    apply orderOf_pos_iff.mpr
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨p-1, by omega, ZMod.pow_card_sub_one_eq_one h2⟩
  have power_gt : 1 < (2 : ℕ)^a := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (show 0 < a from ha)
  have hD : 0 < D := by
    dsimp [D]
    omega
  have hpD : p ∣ D := by
    have hm : (1 : ℕ) ≡ 2^a [MOD p] := (ZMod.natCast_eq_natCast_iff 1 (2^a) p).1
      (by simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
        (pow_orderOf_eq_one (2 : ZMod p)).symm)
    exact (Nat.modEq_iff_dvd' power_gt.le).1 hm
  have hc : 1 ≤ c := (hp.dvd_iff_one_le_factorization hD.ne').1 hpD
  have hpow : p^c ∣ D := (hp.pow_dvd_iff_le_factorization hD.ne').2 le_rfl
  obtain ⟨u, hu⟩ := hpow
  have hup : ¬ p ∣ u := by
    intro he
    have hstrong : p^(c+1) ∣ D := by
      rw [hu, pow_succ]
      exact Nat.mul_dvd_mul_left _ he
    have hbad : c+1 ≤ c := (hp.pow_dvd_iff_le_factorization hD.ne').1 hstrong
    omega
  have huZ : ¬ (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast hup
  have hrep : (2 : ℕ)^a = 1+p^c*u := calc
    (2 : ℕ)^a = 1+D := by
      rw [add_comm]
      exact (Nat.sub_add_cancel power_gt.le).symm
    _ = _ := by rw [hu]
  have rep (n : ℕ) : (2 : ZMod (p^n))^a =
      1 + (p : ZMod (p^n))^c * ((u : ℤ) : ZMod (p^n)) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Int.cast_natCast] using congrArg (fun z : ℕ => (z : ZMod (p^n))) hrep
  have divides (n : ℕ) (hn : 0 < n) : a ∣ orderOf (2 : ZMod (p^n)) := by
    let reduction := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
    have h := orderOf_map_dvd reduction.toMonoidHom (2 : ZMod (p^n))
    change orderOf (reduction (2 : ZMod (p^n))) ∣ orderOf (2 : ZMod (p^n)) at h
    rwa [map_ofNat] at h
  refine ⟨hc, fun n hn => ?_⟩
  change orderOf (2 : ZMod (p^n)) = a*p^(n-c)
  by_cases hs : n ≤ c
  · have hcast : ((p^c : ℕ) : ZMod (p^n)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (Nat.pow_dvd_pow p hs)
    have hEq : (2 : ZMod (p^n))^a = 1 := by
      rw [rep, ← Nat.cast_pow, hcast, zero_mul, add_zero]
    have horder := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hEq) (divides n hn)
    rw [horder, Nat.sub_eq_zero_of_le hs, pow_zero, mul_one]
  · obtain ⟨t, hnt⟩ := Nat.exists_eq_add_of_le (le_of_lt (lt_of_not_ge hs))
    have hnt' : n = t+c := hnt.trans (Nat.add_comm c t)
    clear hnt
    subst n
    have hpc : c+2 ≤ p*c := by
      calc
        c+2 ≤ 3*c := by omega
        _ ≤ p*c := Nat.mul_le_mul_right c (by omega)
    have ht : orderOf ((2 : ZMod (p^(t+c)))^a) = p^t := by
      rw [rep]
      exact ZMod.orderOf_one_add_mul_prime_pow hp c (by omega) hpc (u : ℤ) huZ t
    have he := divides (t+c) hn
    have hquot := (orderOf_pow_of_dvd ha.ne' he).symm.trans ht
    rw [show t+c-c=t by omega, ← hquot, Nat.mul_div_cancel' he]

/-- In particular, the `p`-power part of the order grows without bound. -/
theorem exists_pow_dvd_orderOf_two_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ L : ℕ, p^(L+1-c) ∣ orderOf (2 : ZMod (p^(L+1))) := by
  obtain ⟨hc, horder⟩ := orderOf_two_prime_pow p hp hp2
  refine ⟨twoOrderThreshold p, hc, fun L => ?_⟩
  rw [horder (L+1) (by omega)]
  exact dvd_mul_left _ _

end OMA.A087670Composite

namespace OMA.A087670Composite

open OMA.S_oeis_a087670

def NeverInteger (n : ℕ) : Prop := ∀ j m : ℕ, b n j ≠ (m : ℚ)

private def entry (p k a : ℕ) : ℕ :=
  p * 2 ^ (2 ^ (k+1)) + 2 ^ (2 ^ (k+1) - (a+1))

private theorem entry_value {p k a shift : ℕ} (hp : 0 < p) (hshift : 0 < shift)
    (hc : 2^shift < 2*p) (hlo : (2 : ℕ)^k ≤ a+shift)
    (hhi : a+shift ≤ (2 : ℕ)^(k+1)) :
    b (p * 2^a) (k+1) = (entry p k a : ℚ)/p := by
  have hpos : 0 < (2 : ℕ)^a := pow_pos (by decide) _
  have hn : 0 < p*(2 : ℕ)^a := Nat.mul_pos hp hpos
  have small : ∀ i < k+1, (2^(2^i) : ℕ) < 2*(p*2^a) := by
    intro i hi
    have he : (2 : ℕ)^i ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ 2^(a+shift) := Nat.pow_le_pow_right (by decide) (he.trans hlo)
      _ = 2^a * 2^shift := by rw [pow_add]
      _ < 2^a * (2*p) := Nat.mul_lt_mul_of_pos_left hc hpos
      _ = 2*(p*2^a) := by ac_rfl
  rw [OMA.R_oeis_a087670_R1.prefix_value (p*2^a) hn (k+1) small]
  have he : (2 : ℕ)^(k+1) = (a+1) + ((2 : ℕ)^(k+1)-(a+1)) := by omega
  have hpow : (2 : ℕ)^(2^(k+1)) =
      (2*2^a)*2^(2^(k+1)-(a+1)) := by
    conv_lhs => rw [he, pow_add, pow_succ']
  unfold entry
  rw [hpow]
  push_cast
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hp2 : (0 : ℚ) < (2 : ℚ)^a := by positivity
  field_simp [hpQ.ne', hp2.ne']

private theorem entry_alive {p k a shift L : ℕ} (hp : p.Prime) (hshift : 0 < shift)
    (hc : 2^shift < 2*p) (hlo : (2 : ℕ)^k ≤ a+shift)
    (hhi : a+shift ≤ (2 : ℕ)^(k+1)) (hnever : NeverInteger (p*2^a)) :
    Alive p L (entry p k a) := by
  rw [alive_iff_iterates]
  intro i _
  rw [hp.coprime_iff_not_dvd]
  rintro ⟨m, hm⟩
  apply hnever (i+(k+1)) m
  rw [OMA.R_oeis_a087670_R1.advance, entry_value hp.pos hshift hc hlo hhi,
    OMA.R_oeis_a087670_R1.iter_fraction]
  change (((step p)^[i] (entry p k a) : ℕ) : ℚ)/p = m
  rw [hm, Nat.cast_mul]
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  field_simp [hpQ.ne']

private theorem two_pow_injOn {p L T base : ℕ}
    (ho : T ∣ orderOf (2 : ZMod (p^(L+1))))
    (hfinite : IsOfFinOrder (2 : ZMod (p^(L+1)))) :
    Set.InjOn (fun a : ℕ => 2^a % p^(L+1)) (Set.Ico base (base+T)) := by
  have same {a b : ℕ} (h : a ≡ b [MOD T]) (hab : a ≤ b)
      (hla : base ≤ a) (hub : b < base+T) : a = b := by
    have hz := Nat.eq_zero_of_dvd_of_lt h.dvd' (show b-a < T by omega)
    omega
  intro a ha b hb heq
  have hcast : (↑((2 : ℕ)^a) : ZMod (p^(L+1))) = (↑((2 : ℕ)^b) : ZMod (p^(L+1))) :=
    (ZMod.natCast_eq_natCast_iff' (2^a) (2^b) (p^(L+1))).2 heq
  push_cast at hcast
  have he := (hfinite.pow_eq_pow_iff_modEq.mp hcast).of_dvd ho
  rcases le_total a b with hab | hba
  · exact same he hab ha.1 hb.2
  · exact (same he.symm hba hb.1 ha.2).symm

theorem prime_slab_block {p L T k base shift : ℕ} (hp : p.Prime)
    (ho : T ∣ orderOf (2 : ZMod (p^(L+1))))
    (hfinite : IsOfFinOrder (2 : ZMod (p^(L+1))))
    (hshift : 0 < shift) (hc : 2^shift < 2*p)
    (hlo : (2 : ℕ)^k ≤ base+shift) (hhi : base+T+shift ≤ (2 : ℕ)^(k+1)) :
    Nat.card {a : ℕ // a ∈ Set.Ico base (base+T) ∧ NeverInteger (p*2^a)} ≤
      (p-1)^(L+1) := by
  let E := (2 : ℕ)^(k+1)
  let M := p^(L+1)
  let B := E-(base+T)
  have hM : 0 < M := pow_pos hp.pos _
  let f (a : {a : ℕ // a ∈ Set.Ico base (base+T) ∧ NeverInteger (p*2^a)}) :
      {u : Fin M // Alive p L u.val} :=
    ⟨⟨entry p k a.val % M, Nat.mod_lt _ hM⟩, (alive_mod p L _).2
      (entry_alive hp hshift hc (by have := a.property.1.1; omega)
        (by have := a.property.1.2; omega) a.property.2)⟩
  have hf : Function.Injective f := by
    intro a b hab
    have ha_lt : a.val < base+T := a.property.1.2
    have hb_lt : b.val < base+T := b.property.1.2
    have hE : base+T ≤ E := by dsimp [E]; omega
    have h := congrArg (fun x : {u : Fin M // Alive p L u.val} => x.val.val) hab
    have h' : (p*2^E + 2^(E-(a.val+1))) ≡ (p*2^E + 2^(E-(b.val+1))) [MOD M] := h
    have he := Nat.ModEq.add_left_cancel' (p*2^E) h'
    have hh : E-(a.val+1) = E-(b.val+1) := by
      apply two_pow_injOn ho hfinite (base := B) _ _ he
      · rcases a.property.1 with ⟨ha, ha'⟩
        change E-(base+T) ≤ E-(a.val+1) ∧ E-(a.val+1) < E-(base+T)+T
        omega
      · rcases b.property.1 with ⟨hb, hb'⟩
        change E-(base+T) ≤ E-(b.val+1) ∧ E-(b.val+1) < E-(base+T)+T
        omega
    apply Subtype.ext
    have ha := Nat.sub_add_cancel (show a.val+1 ≤ E by omega)
    have hb := Nat.sub_add_cancel (show b.val+1 ≤ E by omega)
    rw [hh] at ha
    omega
  have hcnt := Nat.card_le_card_of_injective f hf
  rw [survivor_card hp.pos, Nat.totient_prime hp] at hcnt
  exact hcnt

end OMA.A087670Composite

namespace OMA.A087670Composite

open OMA.S_oeis_a087670 (b)
open OMA.R_oeis_a087670_R1 (advance iter_fraction)

private theorem iterate_intCast (m : ℤ) (t : ℕ) :
    ∃ v : ℤ, OMA.S_oeis_a087670.step^[t] (m : ℚ) = (v : ℚ) := by
  induction t with
  | zero => exact ⟨m, rfl⟩
  | succ t ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨v*v, ?_⟩
    rw [Function.iterate_succ_apply', hv]
    simp [OMA.S_oeis_a087670.step, Int.cast_mul]

/-- If an orbit represented by a fraction with prime denominator ever hits an
integer, some numerator update uses a quotient divisible by that prime. -/
theorem quotient_dvd_of_hits_integer {n k p u : ℕ} (hp : p.Prime)
    (hk : b n k = (u : ℚ)/p) (hu : ¬ p ∣ u) (hhit : ∃ j : ℕ, ∃ m : ℤ, b n j = (m : ℚ)) :
    ∃ t : ℕ, (((step p)^[t] u) / p) % p = 0 := by
  obtain ⟨j,m,hj⟩ := hhit
  obtain ⟨v,hv⟩ := iterate_intCast m k
  have hint : b n (j+k) = (v : ℚ) := by
    rw [Nat.add_comm j k, advance, hj]
    exact hv
  have hfrac : b n (j+k) = (((step p)^[j] u : ℕ) : ℚ)/p := by
    rw [advance, hk]
    exact iter_fraction p u j
  have hq : (((step p)^[j] u : ℕ) : ℚ) = (v : ℚ) * (p : ℚ) :=
    (div_eq_iff (by exact_mod_cast hp.ne_zero)).mp (hfrac.symm.trans hint)
  have hz : (((step p)^[j] u : ℕ) : ℤ) = v * (p : ℤ) := by exact_mod_cast hq
  have hdvd : p ∣ (step p)^[j] u :=
    Int.natCast_dvd_natCast.mp ⟨v, hz.trans (mul_comm _ _)⟩
  by_contra! hnone
  have none (t : ℕ) : ¬ p ∣ (step p)^[t] u := by
    induction t with
    | zero => exact hu
    | succ t ih =>
      rw [Function.iterate_succ_apply', step]
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · exact ih h
      · exact hnone t (Nat.mod_eq_zero_of_dvd h)
  exact none j hdvd

theorem quotient_dvd_of_hits_nat {n k p u : ℕ} (hp : p.Prime)
    (hk : b n k = (u : ℚ)/p) (hu : ¬ p ∣ u) (hhit : ∃ j m : ℕ, b n j = (m : ℚ)) :
    ∃ t : ℕ, (((step p)^[t] u) / p) % p = 0 := by
  obtain ⟨j,m,hj⟩ := hhit
  exact quotient_dvd_of_hits_integer hp hk hu ⟨j, (m : ℤ), by simpa using hj⟩

end OMA.A087670Composite

namespace OMA.A087670Composite

open Filter Topology

set_option maxHeartbeats 1800000 in
/-- For each odd prime p, almost every exponent a gives an original
trajectory started at n = p*2^a that reaches an integer. -/
theorem prime_dyadic_density_zero (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    Tendsto (fun N => (Nat.card {a : Fin N // NeverInteger (p*2^a.val)} : ℝ)/N)
      atTop (𝓝 0) := by
  let shift := (2*p-1).log2
  have harg : 2*p-1 ≠ 0 := by omega
  have hshift : 0 < shift := (Nat.le_log2 harg).2 (by omega : 2^1 ≤ 2*p-1)
  have hc : 2^shift < 2*p := (Nat.log2_self_le harg).trans_lt (by omega)
  refine dyadic_density_zero_of_blocks (fun a => NeverInteger (p*2^a)) shift ?_
  intro η hη
  let c := twoOrderThreshold p
  obtain ⟨_, horder⟩ := orderOf_two_prime_pow p hp hp2
  have a_pos : 0 < orderOf (2 : ZMod p) := by
    letI : Fact p.Prime := ⟨hp⟩
    apply orderOf_pos_iff.mpr
    have hne : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdiv := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
      exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide : 0 < 2) hdiv)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨p-1, by omega, ZMod.pow_card_sub_one_eq_one hne⟩
  let ρ : ℝ := ((p : ℝ)-1)/(p : ℝ)
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hρ0 : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr hp1) hp0.le
  have hρ1 : ρ < 1 := (div_lt_iff₀ hp0).mpr (by linarith)
  let D : ℝ := ((p-1)^c : ℕ)
  have hlim0 : Tendsto (fun J : ℕ => ρ^(J+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const ρ
  have hlim : Tendsto (fun J : ℕ => D*ρ^(J+1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim0.const_mul D
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (η/2) (by positivity))
  let L := J+c
  let T := p^(J+1)
  let B := (p-1)^(L+1)
  have hT : 0 < T := pow_pos hp.pos _
  have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by have := hp.two_le; omega)
  have hratio : (B : ℝ)/T = D*ρ^(J+1) := by
    dsimp [B, L, T, D, ρ]
    rw [show J+c+1=c+(J+1) by omega, pow_add, Nat.cast_mul, Nat.cast_pow (p-1) (J+1),
      Nat.cast_pow p, Nat.cast_sub hp.one_le, Nat.cast_one, div_pow]
    ring
  have hsmall : ((B : ℝ)+1)/T < η := by
    have hBr : 1 ≤ (B : ℝ) := by exact_mod_cast hB
    calc
      _ ≤ (2*(B : ℝ))/T := div_le_div_of_nonneg_right (by linarith) hTr.le
      _ = 2*(D*ρ^(J+1)) := by rw [← hratio]; ring
      _ < η := by linarith [hJ J le_rfl]
  have horder' : orderOf (2 : ZMod (p^(L+1))) = orderOf (2 : ZMod p)*T := by
    rw [horder (L+1) (by omega)]
    change orderOf (2 : ZMod p)*p^(L+1-c) = orderOf (2 : ZMod p)*p^(J+1)
    rw [show L+1-c=J+1 by dsimp [L]; omega]
  have hTd : T ∣ orderOf (2 : ZMod (p^(L+1))) := by
    rw [horder']
    exact dvd_mul_left T (orderOf (2 : ZMod p))
  have hf : IsOfFinOrder (2 : ZMod (p^(L+1))) := by
    apply orderOf_pos_iff.mp
    rw [horder']
    exact Nat.mul_pos a_pos hT
  refine ⟨T, B, hT, hsmall, ?_⟩
  intro k base hlo hhi
  exact prime_slab_block (L := L) hp hTd hf hshift hc hlo hhi

end OMA.A087670Composite

theorem OMA.solution : OMA.R_oeis_a087670_R1_H1_R1_H2_R1.H1 := by
  refine ⟨?_, OMA.A087670Composite.prime_dyadic_density_zero⟩
  rintro p u hp hu ⟨a, k, j, m, hk, hj⟩
  exact OMA.A087670Composite.quotient_dvd_of_hits_nat hp hk hu ⟨j, m, hj⟩
