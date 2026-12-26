import OMAStatements.S_mo_151848
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_151848

namespace OMA.P_mo_151848

theorem avg_eq {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℚ) :
    unifAvg (fun a => f (e a)) = unifAvg f := by
  unfold unifAvg
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ _ (fun _ => rfl)]

theorem avg_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℚ) :
    unifAvg f = unifAvg (fun a => unifAvg (fun b => f (a, b))) := by
  simp only [unifAvg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, div_eq_mul_inv,
    Finset.sum_mul, mul_inv_rev, mul_assoc]

@[simp] theorem avg_const {A : Type} [Fintype A] [Nonempty A] (q : ℚ) :
    unifAvg (fun _ : A => q) = q := by
  have h : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [unifAvg, nsmul_eq_mul, h]

theorem avg_swap {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    unifAvg (fun a => unifAvg (f a)) = unifAvg (fun b => unifAvg (fun a => f a b)) := by
  rw [← avg_prod (fun p => f p.1 p.2), ← avg_prod (fun p => f p.2 p.1)]
  exact avg_eq (Equiv.prodComm A B) (fun p => f p.2 p.1)

def Law {A B X : Type} [Fintype A] [Fintype B] (f : A → X) (g : B → X) : Prop :=
  ∀ h : X → ℚ, unifAvg (fun a => h (f a)) = unifAvg (fun b => h (g b))

theorem law_prod {A B E F X Y Z : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    {f : A → X} {g : B → X} {u : E → Y} {v : F → Y}
    (h : Law f g) (j : Law u v) (r : X → Y → Z) :
    Law (fun p : A × E => r (f p.1) (u p.2)) (fun p : B × F => r (g p.1) (v p.2)) := by
  intro c
  rw [avg_prod, avg_prod, h (fun x => unifAvg (fun e => c (r x (u e))))]
  congr 1
  funext b
  exact j (fun y => c (r (g b) y))

abbrev N (d : ℕ) := 2 ^ d - 1
abbrev S (k : ℕ) := Fin (k + 1) → Bool
abbrev A (k d : ℕ) := Fin (N d) → S k × S k
abbrev U (k d : ℕ) := S k × A k d
abbrev F (d : ℕ) := (Fin d → Bool) → Bool

variable {k : ℕ} (G : S k → S k × S k)

theorem count (d : ℕ) : N (d + 1) = N d + N d + 1 := by
  have h : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  unfold N
  rw [Nat.pow_succ, Nat.mul_two]
  omega

def splitAux (d : ℕ) : A k (d + 1) ≃ (S k × S k) × (A k d × A k d) where
  toFun a := (auxRoot a, auxLeft a, auxRight a)
  invFun p j := if h0 : j.val = 0 then p.1 else
    if h : j.val < 2 ^ d then p.2.1 ⟨j.val - 1, by unfold N; omega⟩
    else p.2.2 ⟨j.val - 2 ^ d, by
      have hj : j.val < 2 ^ (d + 1) - 1 := j.isLt
      have hc := count d
      unfold N at hc ⊢
      omega⟩
  left_inv a := by
    funext j
    have hd : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    dsimp only
    split <;> rename_i h0
    · exact congrArg a (Fin.ext h0.symm)
    · split
      · exact congrArg a (Fin.ext (show j.val - 1 + 1 = j.val by omega))
      · exact congrArg a (Fin.ext (show j.val - 2 ^ d + 2 ^ d = j.val by omega))
  right_inv p := by
    apply Prod.ext
    · simp [auxRoot]
    apply Prod.ext <;> funext j
    all_goals
      have hj := j.isLt
      have hd : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      unfold N at hj
      simp [auxLeft, auxRight, show j.val + 1 < 2 ^ d by omega,
        show ¬ j.val + 2 ^ d < 2 ^ d by omega, show j.val + 2 ^ d ≠ 0 by omega]

def fork (d : ℕ) : A k (d + 1) ≃ U k d × U k d :=
  (splitAux d).trans (Equiv.prodProdProdComm _ _ _ _)

def joinF {d : ℕ} (f g : F d) : F (d + 1) :=
  fun x => if x 0 = false then f (fun j => x j.succ) else g (fun j => x j.succ)

def joinEquiv (d : ℕ) : F d × F d ≃ F (d + 1) where
  toFun p := joinF p.1 p.2
  invFun f := (fun x => f (Fin.cons false x), fun x => f (Fin.cons true x))
  left_inv p := by ext x <;> simp [joinF]
  right_inv f := by
    funext x
    have h (b : Bool) (hb : x 0 = b) : Fin.cons b (fun j => x j.succ) = x := by
      subst b
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    cases he : x 0 <;> simp [joinF, he, h _ he]

abbrev H (d i : ℕ) (u : U k d) : F d := hybridFunc G d i u.1 u.2
abbrev P {T : Type} (Z : T → S k × S k) (d i : ℕ) (u : T × A k d) : F d :=
  plugFunc G d i (Z u.1) u.2

theorem zeroH (d : ℕ) (u : U k d) : H G d 0 u = ggmFunc G d u.1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext x
    have hl := congrFun (ih ((G u.1).1, auxLeft u.2)) (fun j => x j.succ)
    have hr := congrFun (ih ((G u.1).2, auxRight u.2)) (fun j => x j.succ)
    simp only [H, hybridFunc, ggmFunc, ggmTree, ggmEval] at hl hr ⊢
    split <;> assumption

theorem avg_fork {T : Type} [Fintype T] (d : ℕ) (f : T × A k (d + 1) → ℚ) :
    unifAvg f = unifAvg (fun p : T × (U k d × U k d) => f (p.1, (fork d).symm p.2)) :=
  (avg_eq ((Equiv.refl T).prodCongr (fork d).symm) f).symm

theorem stepH (d c : ℕ) :
    Law (H G (d + 1) (c + 1)) (fun p : U k d × U k d =>
      joinF (H G d (min c (N d)) p.1) (H G d (c - N d) p.2)) := by
  have eq (u : U k (d + 1)) : H G (d + 1) (c + 1) u =
      joinF (H G d (min c (N d)) (fork d u.2).1) (H G d (c - N d) (fork d u.2).2) := by
    funext x
    simp only [H, hybridFunc, ggmTree, joinF]
    first | rfl | (split <;> rfl)
  intro q
  rw [avg_fork d]
  simp only [eq, Equiv.apply_symm_apply, avg_prod, avg_const]

theorem rootP {T : Type} [Fintype T] (Z : T → S k × S k) (d : ℕ) :
    Law (P G Z (d + 1) 0) (fun t =>
      joinF (ggmFunc G d (Z t).1) (ggmFunc G d (Z t).2)) := by
  have eq (u : T × A k (d + 1)) : P G Z (d + 1) 0 u =
      joinF (ggmFunc G d (Z u.1).1) (ggmFunc G d (Z u.1).2) := by
    funext x
    simp only [P, plugFunc, joinF, ggmFunc, ggmPlug]
    split <;> rfl
  intro q
  simp only [eq, avg_prod, avg_const]

theorem rootH1 (d : ℕ) :
    Law (H G (d + 1) 1) (fun z : S k × S k =>
      joinF (ggmFunc G d z.1) (ggmFunc G d z.2)) := by
  intro q
  rw [stepH G d 0 q]
  simp only [Nat.zero_min, Nat.zero_sub, zeroH, avg_prod, avg_const]

theorem stepPL {T : Type} [Fintype T] (Z : T → S k × S k) (d c : ℕ) (hc : c < N d) :
    Law (P G Z (d + 1) (c + 1)) (fun p : (T × A k d) × U k d =>
      joinF (P G Z d c p.1) (H G d 0 p.2)) := by
  have eq (u : T × A k (d + 1)) : P G Z (d + 1) (c + 1) u =
      joinF (P G Z d c (u.1, (fork d u.2).1.2)) (H G d 0 (fork d u.2).2) := by
    rw [zeroH]
    funext x
    simp only [P, plugFunc, ggmPlug, hc, if_true, joinF, ggmFunc]
    first | rfl | (split <;> rfl)
  intro q
  rw [avg_fork d]
  simp only [eq, Equiv.apply_symm_apply, avg_prod, avg_const]

theorem stepPR {T : Type} [Fintype T] (Z : T → S k × S k) (d c : ℕ) (hc : N d ≤ c) :
    Law (P G Z (d + 1) (c + 1)) (fun p : U k d × (T × A k d) =>
      joinF (H G d (N d) p.1) (P G Z d (c - N d) p.2)) := by
  have eq (u : T × A k (d + 1)) : P G Z (d + 1) (c + 1) u =
      joinF (H G d (N d) (fork d u.2).1) (P G Z d (c - N d) (u.1, (fork d u.2).2.2)) := by
    funext x
    simp only [P, plugFunc, ggmPlug, Nat.not_lt.mpr hc, if_false, joinF, H, hybridFunc]
    first | rfl | (split <;> rfl)
  intro q
  rw [avg_fork d]
  simp only [eq, Equiv.apply_symm_apply, avg_prod, avg_const]
  rw [avg_swap (fun t (s : S k) => _)]
  congr 1
  funext s
  exact avg_swap _

theorem laws (d i : ℕ) (hi : i < N d) :
    Law (P G G d i) (H G d i) ∧ Law (P G id d i) (H G d (i + 1)) := by
  induction d generalizing i with
  | zero => simp [N] at hi
  | succ d ih =>
    cases i with
    | zero =>
      constructor
      · intro q
        rw [rootP G G d q]
        simp only [zeroH, avg_prod, avg_const]
        congr 1
        funext s
        congr 1
        funext x
        simp only [joinF, ggmFunc, ggmEval]
        split <;> rfl
      · intro q
        exact (rootP G id d q).trans (rootH1 G d q).symm
    | succ i =>
      rw [count] at hi
      by_cases h : i < N d
      · have h0 : i - N d = 0 := by omega
        have h1 : (i + 1) - N d = 0 := by omega
        constructor <;> intro q <;> rw [stepPL G _ d i h q, stepH G d _ q]
        · rw [min_eq_left h.le, h0]
          exact law_prod (ih i h).1 (fun _ => rfl) joinF q
        · rw [min_eq_left (by omega : i + 1 ≤ N d), h1]
          exact law_prod (ih i h).2 (fun _ => rfl) joinF q
      · have hn : N d ≤ i := by omega
        have hh : i - N d < N d := by omega
        have he : i + 1 - N d = i - N d + 1 := by omega
        constructor <;> intro q <;> rw [stepPR G _ d i hn q, stepH G d _ q]
        · rw [min_eq_right hn]
          exact law_prod (fun _ => rfl) (ih _ hh).1 joinF q
        · rw [min_eq_right (by omega : N d ≤ i + 1), he]
          exact law_prod (fun _ => rfl) (ih _ hh).2 joinF q

theorem fullH (d : ℕ) : Law (H G d (N d)) (id : F d → F d) := by
  induction d with
  | zero =>
    let e : S k ≃ Bool × (Fin k → Bool) :=
      { toFun := fun s => (s 0, fun j => s j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := by intro s; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := by intro p; ext <;> simp }
    let b : F 0 ≃ Bool :=
      { toFun := fun f => f default
        invFun := fun b _ => b
        left_inv := fun f => funext (fun x => congrArg f (Subsingleton.elim _ x))
        right_inv := fun _ => rfl }
    intro q
    change unifAvg (fun p : U k 0 => q (fun _ => p.1 0)) = unifAvg q
    rw [avg_prod]
    simp only [avg_const]
    rw [← avg_eq e.symm, ← avg_eq b.symm]
    simp [e, b, avg_prod]
  | succ d ih =>
    intro q
    rw [congrArg (H G (d + 1)) (count d), stepH G d _ q,
      min_eq_right (by omega : N d ≤ N d + N d)]
    rw [show N d + N d - N d = N d by omega]
    exact (law_prod ih ih joinF q).trans (avg_eq (joinEquiv d) q)

theorem avg_bound {T : Type} [Fintype T] [Nonempty T] (f : T → ℚ) (a : ℚ)
    (h : ∀ t, f t < a) : unifAvg f < a := by
  have hc : (0 : ℚ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  apply (div_lt_iff₀ hc).2
  simpa [nsmul_eq_mul, mul_comm] using
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => h t) :
      ∑ t : T, f t < ∑ _ : T, a)

theorem avg_abs_le {T : Type} [Fintype T] (f : T → ℚ) :
    |unifAvg f| ≤ unifAvg (fun t => |f t|) := by
  unfold unifAvg
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ Fintype.card T)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem avg_sub {T : Type} [Fintype T] (f g : T → ℚ) :
    unifAvg (fun t => f t - g t) = unifAvg f - unifAvg g := by
  simp [unifAvg, Finset.sum_sub_distrib, sub_div]

end OMA.P_mo_151848

open OMA.P_mo_151848

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_151848.main := by
  intro k m hm G C
  let q : F m → ℚ := fun f => if C f then 1 else 0
  let a : ℕ → ℚ := fun i => unifAvg (fun p => q (H G m i p))
  let diff : ℕ → A k m → ℚ := fun i w =>
    boolProb (fun z => C (plugFunc G m i z w)) -
      boolProb (fun s => C (plugFunc G m i (G s) w))
  have h0 : a 0 = boolProb (fun s => C (ggmFunc G m s)) := by
    simp [a, boolProb, q, zeroH, avg_prod]
  have hN : a (N m) = boolProb C := fullH G m q
  have hstep (i : ℕ) (hi : i < N m) :
      (unifAvg (fun w : A k m => boolProb (fun s => C (plugFunc G m i (G s) w))) = a i) ∧
      (unifAvg (fun w : A k m => boolProb (fun z => C (plugFunc G m i z w))) = a (i + 1)) := by
    have hp := laws G m i hi
    constructor
    · exact (avg_swap (fun w s => q (plugFunc G m i (G s) w))).trans (by
        rw [← avg_prod (fun p => q (P G G m i p))]
        exact hp.1 q)
    · exact (avg_swap (fun w z => q (plugFunc G m i z w))).trans
        ((avg_prod (fun p : (S k × S k) × A k m => q (plugFunc G m i p.1 p.2))).symm.trans
          (hp.2 q))
  have hn : 0 < N m := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have hw : ∃ (i : Fin (N m)) (w : A k m),
      |a (N m) - a 0| / (N m : ℚ) ≤ |diff i w| := by
    classical
    by_contra! h
    let b := |a (N m) - a 0| / (N m : ℚ)
    have ht (i : ℕ) (hi : i ∈ Finset.range (N m)) : |a (i + 1) - a i| < b := by
      have h' := hstep i (Finset.mem_range.mp hi)
      have ha : unifAvg (diff i) = a (i + 1) - a i := by
        simp only [diff, avg_sub, h'.1, h'.2]
      rw [← ha]
      exact (avg_abs_le _).trans_lt (avg_bound _ _ (h ⟨i, Finset.mem_range.mp hi⟩))
    have hs := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega : N m ≠ 0)) ht
    have htel : ∑ i ∈ Finset.range (N m), (a (i + 1) - a i) = a (N m) - a 0 :=
      Finset.sum_range_sub a (N m)
    have hz := (Finset.abs_sum_le_sum_abs (fun i => a (i + 1) - a i) (Finset.range (N m))).trans_lt hs
    rw [htel] at hz
    have hc : (N m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hb : (N m : ℚ) * b = |a (N m) - a 0| := mul_div_cancel₀ _ hc
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hb] at hz
    exact (lt_irrefl _ hz)
  rw [hN, h0] at hw
  refine ⟨h0, hN, hstep, hw, ?_⟩
  intro δ hC hδ
  obtain ⟨i, w, hi⟩ := hw
  have hzero : boolProb (fun s => C (ggmFunc G m s)) = 0 := by simp [boolProb, unifAvg, hC]
  refine ⟨i, w, le_trans ?_ hi⟩
  rw [hzero, sub_zero]
  exact div_le_div_of_nonneg_right (hδ.trans (le_abs_self _)) (by positivity)
