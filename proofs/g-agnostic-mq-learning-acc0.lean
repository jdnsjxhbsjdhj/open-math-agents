import OMAStatements.S_g_agnostic_mq_learning_acc0

namespace OMA.P_g_agnostic_mq_learning_acc0

open OMA.S_g_agnostic_mq_learning_acc0
open Classical

noncomputable section

/-! Section 1. Depth-1 ACC0 circuit realization of parity functions -/

def parityCircuit {n : ℕ} (S : Input n) (b : Bool) : ACC0Circuit n :=
  ACC0Circuit.mod 2 (if b then 0 else 1)
    ((Finset.univ.filter (fun i : Fin n => S i = true)).toList.map ACC0Circuit.input)

lemma foldl_max_zero_of_all_zero : ∀ (l : List ℕ), (∀ x ∈ l, x = 0) → l.foldl max 0 = 0
  | [], _ => rfl
  | a :: l, h => by
    have ha : a = 0 := h a (by simp)
    simp only [List.foldl_cons, ha, max_self]
    exact foldl_max_zero_of_all_zero l (fun x hx => h x (by simp [hx]))

lemma parityCircuit_depth {n : ℕ} (S : Input n) (b : Bool) :
    (parityCircuit S b).depth ≤ 1 := by
  unfold parityCircuit ACC0Circuit.depth
  have hzero :
      (((Finset.univ.filter (fun i : Fin n => S i = true)).toList.map
          ACC0Circuit.input).map ACC0Circuit.depth).foldl max 0 = 0 := by
    apply foldl_max_zero_of_all_zero
    intro d hd
    simp only [List.mem_map] at hd
    rcases hd with ⟨c, hc, rfl⟩
    rcases hc with ⟨i, _, rfl⟩
    simp [ACC0Circuit.depth]
  rw [hzero]

lemma list_count_true_map {α : Type*} (l : List α) (p : α → Bool) :
    (l.map p).count true = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a <;> simp [hp, ih]

lemma list_attach_map_eq {α β : Type*} (l : List α) (g : α → β) :
    l.attach.map (fun x => g x.1) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg (List.cons (g a)) ih

lemma parityCircuit_eval {n : ℕ} (S : Input n) (b : Bool) (x : Input n) :
    (parityCircuit S b).eval x = parityFunc S b x := by
  unfold parityCircuit ACC0Circuit.eval parityFunc
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
  set s := Finset.univ.filter (fun i : Fin n => S i = true)
  have hmap :
      (s.toList.map ACC0Circuit.input).attach.map (fun c => c.1.eval x) =
        s.toList.map (fun i => x i) := by
    rw [list_attach_map_eq (s.toList.map ACC0Circuit.input) (fun c => c.eval x), List.map_map]
    simp [ACC0Circuit.eval]
  rw [hmap, list_count_true_map]
  have hnodup : (s.toList.filter (fun i => x i)).Nodup :=
    (Finset.nodup_toList s).filter _
  have hlen :
      (s.toList.filter (fun i => x i)).length =
        (Finset.univ.filter (fun i : Fin n => S i && x i)).card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i
    simp [s, Bool.and_eq_true]
  rw [hlen]
  set c := (Finset.univ.filter (fun i : Fin n => S i && x i)).card
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> cases b <;> simp [h]

/-! Section 2. Boolean Fourier analysis on Input n -/

def signBool (b : Bool) : ℝ := if b then -1 else 1

lemma signBool_xor (a b : Bool) : signBool (xor a b) = signBool a * signBool b := by
  cases a <;> cases b <;> norm_num [signBool]

lemma signBool_sq (b : Bool) : (signBool b) ^ 2 = 1 := by
  cases b <;> norm_num [signBool]

lemma signBool_mul_self (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> norm_num [signBool]

lemma abs_signBool (b : Bool) : |signBool b| = 1 := by
  cases b <;> norm_num [signBool]

lemma indicator_ne_eq (a b : Bool) :
    (if a ≠ b then (1 : ℝ) else 0) = (1 - signBool a * signBool b) / 2 := by
  cases a <;> cases b <;> norm_num [signBool]

lemma signBool_mod_two (c : ℕ) : signBool (c % 2 == 1) = (-1 : ℝ) ^ c := by
  induction c with
  | zero => norm_num [signBool]
  | succ c ih =>
    rw [pow_succ]
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;>
      simp [Nat.add_mod, h, signBool] at ih ⊢ <;> linarith

def chi {n : ℕ} (S x : Input n) : ℝ :=
  ∏ i : Fin n, if S i && x i then (-1 : ℝ) else 1

lemma signBool_parityFunc {n : ℕ} (S : Input n) (b : Bool) (x : Input n) :
    signBool (parityFunc S b x) = signBool b * chi S x := by
  unfold parityFunc
  rw [signBool_xor, signBool_mod_two]
  congr 1
  unfold chi
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

lemma chi_sq {n : ℕ} (S x : Input n) : (chi S x) ^ 2 = 1 := by
  unfold chi
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  cases S i <;> cases x i <;> norm_num

lemma chi_factor_mul (a b c : Bool) :
    (if a && c then (-1 : ℝ) else 1) * (if b && c then (-1 : ℝ) else 1) =
      if xor a b && c then (-1 : ℝ) else 1 := by
  cases a <;> cases b <;> cases c <;> norm_num

lemma chi_mul_chi_left {n : ℕ} (S T x : Input n) :
    chi S x * chi T x = chi (fun i => xor (S i) (T i)) x := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact chi_factor_mul (S i) (T i) (x i)

lemma chi_symm {n : ℕ} (S x : Input n) : chi S x = chi x S := by
  unfold chi
  apply Finset.prod_congr rfl
  intro i _
  cases S i <;> cases x i <;> rfl

lemma card_input (n : ℕ) : (Fintype.card (Input n) : ℝ) = (2 : ℝ) ^ n := by
  simp [Input]

def avg {α : Type*} [Fintype α] (h : α → ℝ) : ℝ :=
  (∑ a : α, h a) / (Fintype.card α : ℝ)

def fhat {n : ℕ} (f : Input n → Bool) (S : Input n) : ℝ :=
  avg (fun x : Input n => signBool (f x) * chi S x)

lemma err_parityFunc {n : ℕ} (S : Input n) (b : Bool) (f : Input n → Bool) :
    err (parityFunc S b) f = (1 - signBool b * fhat f S) / 2 := by
  unfold err fhat avg
  rw [card_input]
  have hcard :
      ((Finset.univ.filter (fun x : Input n => parityFunc S b x ≠ f x)).card : ℝ) =
        ∑ x : Input n, if parityFunc S b x ≠ f x then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  rw [hcard]
  have hsum :
      ∑ x : Input n, (if parityFunc S b x ≠ f x then (1 : ℝ) else 0) =
        ((2 : ℝ) ^ n - signBool b * ∑ x : Input n, signBool (f x) * chi S x) / 2 := by
    calc
      ∑ x : Input n, (if parityFunc S b x ≠ f x then (1 : ℝ) else 0)
          = ∑ x : Input n, (1 - signBool (parityFunc S b x) * signBool (f x)) / 2 := by
            apply Finset.sum_congr rfl
            intro x _
            exact indicator_ne_eq _ _
      _ = (∑ x : Input n, (1 - signBool b * (signBool (f x) * chi S x))) / 2 := by
            rw [← Finset.sum_div]
            congr 1
            apply Finset.sum_congr rfl
            intro x _
            rw [signBool_parityFunc]
            ring
      _ = ((∑ _x : Input n, (1 : ℝ)) -
            signBool b * ∑ x : Input n, signBool (f x) * chi S x) / 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = ((2 : ℝ) ^ n - signBool b * ∑ x : Input n, signBool (f x) * chi S x) / 2 := by
            simp [Input]
  rw [hsum]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]

lemma sum_eq_zero_of_involution {α : Type*} [Fintype α] (g : α → ℝ) (e : α → α)
    (he : Function.Involutive e) (hneg : ∀ a, g (e a) = - g a) :
    ∑ a : α, g a = 0 := by
  have h1 : ∑ a : α, g (e a) = ∑ a : α, g a :=
    Fintype.sum_equiv he.toPerm _ _ (fun _ => rfl)
  have h2 : ∑ a : α, g (e a) = -(∑ a : α, g a) := by
    simp [hneg, Finset.sum_neg_distrib]
  linarith

def flipCoord {n : ℕ} (j : Fin n) (x : Input n) : Input n :=
  Function.update x j (!x j)

lemma flipCoord_involutive {n : ℕ} (j : Fin n) : Function.Involutive (flipCoord j) := by
  intro x
  funext i
  unfold flipCoord
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma chi_flipCoord {n : ℕ} (S x : Input n) (j : Fin n) :
    chi S (flipCoord j x) = (if S j then -1 else 1) * chi S x := by
  unfold chi
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest :
      ∏ i ∈ Finset.univ.erase j, (if S i && flipCoord j x i then (-1 : ℝ) else 1) =
        ∏ i ∈ Finset.univ.erase j, (if S i && x i then (-1 : ℝ) else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [flipCoord, hne]
  rw [hrest, ← mul_assoc]
  congr 1
  simp only [flipCoord, Function.update_self]
  cases S j <;> cases x j <;> norm_num

lemma sum_chi_eq {n : ℕ} (S : Input n) :
    ∑ x : Input n, chi S x = if S = (fun _ => false) then (2 : ℝ) ^ n else 0 := by
  by_cases hS : S = (fun _ => false)
  · subst hS
    simp only [↓reduceIte]
    have h1 : ∀ x : Input n, chi (fun _ => false) x = 1 := by
      intro x; unfold chi; simp
    simp [h1, Input]
  · simp only [hS, ↓reduceIte]
    have hex : ∃ j : Fin n, S j = true := by
      by_contra hall
      push Not at hall
      apply hS
      funext i
      cases h : S i
      · rfl
      · exact absurd h (hall i)
    rcases hex with ⟨j, hj⟩
    apply sum_eq_zero_of_involution _ (flipCoord j) (flipCoord_involutive j)
    intro x
    rw [chi_flipCoord, hj]
    simp

lemma sum_chi_mul_chi {n : ℕ} (S T : Input n) :
    ∑ x : Input n, chi S x * chi T x = if S = T then (2 : ℝ) ^ n else 0 := by
  have heq : (fun i => xor (S i) (T i)) = (fun _ => false) ↔ S = T := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      cases h1 : S i <;> cases h2 : T i <;> simp_all
    · intro h; subst h; funext i; cases S i <;> rfl
  calc
    ∑ x : Input n, chi S x * chi T x
        = ∑ x : Input n, chi (fun i => xor (S i) (T i)) x := by
          apply Finset.sum_congr rfl; intro x _; exact chi_mul_chi_left S T x
    _ = if (fun i => xor (S i) (T i)) = (fun _ => false) then (2 : ℝ) ^ n else 0 :=
          sum_chi_eq _
    _ = if S = T then (2 : ℝ) ^ n else 0 := by simp [heq]

lemma fourier_inv {n : ℕ} (f : Input n → Bool) (x : Input n) :
    signBool (f x) = ∑ S : Input n, fhat f S * chi S x := by
  unfold fhat avg
  rw [card_input]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  calc
    signBool (f x)
        = (signBool (f x) * (2 : ℝ) ^ n) / (2 : ℝ) ^ n := by field_simp [h2]
    _ = (∑ y : Input n, signBool (f y) * (if y = x then (2 : ℝ) ^ n else 0)) / (2 : ℝ) ^ n := by
          simp
    _ = (∑ y : Input n, signBool (f y) * (∑ S : Input n, chi y S * chi x S)) / (2 : ℝ) ^ n := by
          congr 1
          apply Finset.sum_congr rfl
          intro y _
          rw [sum_chi_mul_chi]
    _ = (∑ S : Input n, (∑ y : Input n, signBool (f y) * chi S y) * chi S x) / (2 : ℝ) ^ n := by
          congr 1
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro S _
          apply Finset.sum_congr rfl
          intro y _
          rw [chi_symm y S, chi_symm x S]
          ring
    _ = ∑ S : Input n, ((∑ y : Input n, signBool (f y) * chi S y) / (2 : ℝ) ^ n) * chi S x := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro S _
          ring

lemma parseval {n : ℕ} (f : Input n → Bool) :
    ∑ S : Input n, (fhat f S) ^ 2 = 1 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  calc
    ∑ S : Input n, (fhat f S) ^ 2
        = ∑ S : Input n, fhat f S * ((∑ x : Input n, signBool (f x) * chi S x) / (2 : ℝ) ^ n) := by
          apply Finset.sum_congr rfl
          intro S _
          unfold fhat avg
          rw [card_input, sq]
    _ = (∑ x : Input n, signBool (f x) * (∑ S : Input n, fhat f S * chi S x)) / (2 : ℝ) ^ n := by
          simp_rw [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro S _
          ring
    _ = (∑ x : Input n, signBool (f x) * signBool (f x)) / (2 : ℝ) ^ n := by
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          rw [← fourier_inv]
    _ = (∑ _x : Input n, (1 : ℝ)) / (2 : ℝ) ^ n := by
          simp_rw [signBool_mul_self]
    _ = 1 := by
          simp [Input, h2]

/-! Section 3. Goldreich-Levin bucket weights and splice identity -/

def agreeBelow {n : ℕ} (k : ℕ) (α S : Input n) : Prop :=
  ∀ i : Fin n, i.1 < k → α i = S i

def zeroAbove {n : ℕ} (k : ℕ) (α : Input n) : Prop :=
  ∀ i : Fin n, k ≤ i.1 → α i = false

def truncInput {n : ℕ} (k : ℕ) (S : Input n) : Input n :=
  fun i => if i.1 < k then S i else false

lemma truncInput_zeroAbove {n : ℕ} (k : ℕ) (S : Input n) : zeroAbove k (truncInput k S) := by
  intro i hi
  unfold truncInput
  have h : ¬ i.1 < k := Nat.not_lt.mpr hi
  simp [h]

lemma truncInput_agreeBelow {n : ℕ} (k : ℕ) (S : Input n) : agreeBelow k (truncInput k S) S := by
  intro i hi
  simp [truncInput, hi]

lemma truncInput_zero {n : ℕ} (S : Input n) : truncInput 0 S = (fun _ => false) := by
  funext i; simp [truncInput]

lemma truncInput_full {n : ℕ} (S : Input n) : truncInput n S = S := by
  funext i; simp [truncInput, i.2]

def bucketW {n : ℕ} (k : ℕ) (f : Input n → Bool) (α : Input n) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Input n => agreeBelow k α S), (fhat f S) ^ 2

def splice {n : ℕ} (k : ℕ) (u v : Input n) : Input n :=
  fun i => if i.1 < k then v i else u i

def glSample {n : ℕ} (k : ℕ) (f : Input n → Bool) (α : Input n) (uv : Input n × Input n) : ℝ :=
  signBool (f uv.1) * chi α uv.1 *
    (signBool (f (splice k uv.1 uv.2)) * chi α (splice k uv.1 uv.2))

lemma glSample_sq {n : ℕ} (k : ℕ) (f : Input n → Bool) (α : Input n) (uv : Input n × Input n) :
    (glSample k f α uv) ^ 2 = 1 := by
  unfold glSample
  rw [mul_pow, mul_pow, mul_pow, signBool_sq, signBool_sq, chi_sq, chi_sq]
  norm_num

lemma splice_flipCoord_lt {n : ℕ} {k : ℕ} {j : Fin n} (hj : j.1 < k) (u v : Input n) :
    splice k (flipCoord j u) v = splice k u v := by
  funext i
  unfold splice flipCoord
  by_cases hi : i.1 < k
  · simp [hi]
  · have hne : i ≠ j := fun h => hi (h ▸ hj)
    simp [hi, hne]

lemma splice_flipCoord_right_lt {n : ℕ} {k : ℕ} {j : Fin n} (hj : j.1 < k) (u v : Input n) :
    splice k u (flipCoord j v) = flipCoord j (splice k u v) := by
  funext i
  unfold splice flipCoord
  by_cases hij : i = j
  · subst hij; simp [hj]
  · by_cases hi : i.1 < k <;> simp [hi, hij]

lemma splice_flipCoord_ge {n : ℕ} {k : ℕ} {j : Fin n} (hj : k ≤ j.1) (u v : Input n) :
    splice k (flipCoord j u) v = flipCoord j (splice k u v) := by
  funext i
  unfold splice flipCoord
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ i.1 < k := Nat.not_lt.mpr hj
    simp [hnot]
  · by_cases hi : i.1 < k <;> simp [hi, hij]

lemma sum_chi_splice {n : ℕ} (k : ℕ) (α S T : Input n) (hα : zeroAbove k α) :
    ∑ uv : Input n × Input n,
      (chi S uv.1 * chi α uv.1) *
        (chi T (splice k uv.1 uv.2) * chi α (splice k uv.1 uv.2)) =
    if agreeBelow k α S ∧ S = T then ((2 : ℝ) ^ n) ^ 2 else 0 := by
  by_cases hcond : agreeBelow k α S ∧ S = T
  · rw [if_pos hcond]
    rcases hcond with ⟨hag, rfl⟩
    have hterm :
        ∀ uv : Input n × Input n,
          (chi S uv.1 * chi α uv.1) *
            (chi S (splice k uv.1 uv.2) * chi α (splice k uv.1 uv.2)) = 1 := by
      intro ⟨u, v⟩
      rw [chi_mul_chi_left, chi_mul_chi_left]
      unfold chi
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      dsimp only
      by_cases hi : i.1 < k
      · have hEq : α i = S i := hag i hi
        simp only [hEq]
        cases S i <;> simp
      · have hge : k ≤ i.1 := Nat.le_of_not_lt hi
        have hzero : α i = false := hα i hge
        simp only [splice, hi, ↓reduceIte, hzero]
        cases S i <;> cases u i <;> norm_num
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_prod, Nat.cast_mul, card_input, sq]
  · rw [if_neg hcond]
    by_cases h1 : ¬ agreeBelow k α S
    · unfold agreeBelow at h1
      push Not at h1
      rcases h1 with ⟨j, hj, hne⟩
      apply sum_eq_zero_of_involution _ (fun uv => (flipCoord j uv.1, uv.2))
      · intro ⟨u, v⟩; exact Prod.ext (flipCoord_involutive j u) rfl
      · intro ⟨u, v⟩
        dsimp only
        rw [splice_flipCoord_lt hj, chi_mul_chi_left, chi_flipCoord]
        have hxor : xor (S j) (α j) = true := by
          cases hSj : S j <;> cases hαj : α j <;> simp_all
        simp only [hxor, ↓reduceIte]
        rw [← chi_mul_chi_left]
        ring
    · push Not at h1
      by_cases h2 : ¬ agreeBelow k α T
      · unfold agreeBelow at h2
        push Not at h2
        rcases h2 with ⟨j, hj, hne⟩
        apply sum_eq_zero_of_involution _ (fun uv => (uv.1, flipCoord j uv.2))
        · intro ⟨u, v⟩; exact Prod.ext rfl (flipCoord_involutive j v)
        · intro ⟨u, v⟩
          dsimp only
          rw [splice_flipCoord_right_lt hj, chi_mul_chi_left T α, chi_flipCoord]
          have hxor : xor (T j) (α j) = true := by
            cases hTj : T j <;> cases hαj : α j <;> simp_all
          simp only [hxor, ↓reduceIte]
          rw [← chi_mul_chi_left]
          ring
      · push Not at h2
        have hST : S ≠ T := fun h => hcond ⟨h1, h⟩
        have hex : ∃ j : Fin n, k ≤ j.1 ∧ S j ≠ T j := by
          by_contra hall
          push Not at hall
          apply hST
          funext i
          by_cases hi : i.1 < k
          · exact (h1 i hi).symm.trans (h2 i hi)
          · exact hall i (Nat.le_of_not_lt hi)
        rcases hex with ⟨j, hj, hne⟩
        apply sum_eq_zero_of_involution _ (fun uv => (flipCoord j uv.1, uv.2))
        · intro ⟨u, v⟩; exact Prod.ext (flipCoord_involutive j u) rfl
        · intro ⟨u, v⟩
          dsimp only
          rw [splice_flipCoord_ge hj, chi_mul_chi_left S α, chi_mul_chi_left T α,
            chi_flipCoord, chi_flipCoord]
          have hαj : α j = false := hα j hj
          have hprod :
              (if xor (S j) (α j) then (-1 : ℝ) else 1) *
                (if xor (T j) (α j) then (-1 : ℝ) else 1) = -1 := by
            rw [hαj]
            cases hSj : S j <;> cases hTj : T j <;> simp_all
          rw [← chi_mul_chi_left, ← chi_mul_chi_left]
          calc
            (if xor (S j) (α j) then (-1 : ℝ) else 1) * (chi S u * chi α u) *
              ((if xor (T j) (α j) then (-1 : ℝ) else 1) *
                (chi T (splice k u v) * chi α (splice k u v)))
                = ((if xor (S j) (α j) then (-1 : ℝ) else 1) *
                    (if xor (T j) (α j) then (-1 : ℝ) else 1)) *
                  ((chi S u * chi α u) *
                    (chi T (splice k u v) * chi α (splice k u v))) := by ring
            _ = -((chi S u * chi α u) *
                  (chi T (splice k u v) * chi α (splice k u v))) := by rw [hprod]; ring

lemma avg_glSample {n : ℕ} (k : ℕ) (f : Input n → Bool) (α : Input n) (hα : zeroAbove k α) :
    avg (glSample k f α) = bucketW k f α := by
  unfold avg bucketW
  have hcard : (Fintype.card (Input n × Input n) : ℝ) = ((2 : ℝ) ^ n) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, card_input, sq]
  rw [hcard]
  have h2 : ((2 : ℝ) ^ n) ^ 2 ≠ 0 := by positivity
  have hsum :
      ∑ uv : Input n × Input n, glSample k f α uv =
        ((2 : ℝ) ^ n) ^ 2 *
          ∑ S ∈ Finset.univ.filter (fun S : Input n => agreeBelow k α S), (fhat f S) ^ 2 := by
    calc
      ∑ uv : Input n × Input n, glSample k f α uv
          = ∑ uv : Input n × Input n,
              (∑ S : Input n, fhat f S * (chi S uv.1 * chi α uv.1)) *
              (∑ T : Input n, fhat f T *
                (chi T (splice k uv.1 uv.2) * chi α (splice k uv.1 uv.2))) := by
            apply Finset.sum_congr rfl
            intro uv _
            unfold glSample
            rw [fourier_inv f uv.1, fourier_inv f (splice k uv.1 uv.2)]
            simp_rw [Finset.sum_mul, mul_assoc]
      _ = ∑ S : Input n, ∑ T : Input n,
            fhat f S * fhat f T *
              (∑ uv : Input n × Input n,
                (chi S uv.1 * chi α uv.1) *
                  (chi T (splice k uv.1 uv.2) * chi α (splice k uv.1 uv.2))) := by
            simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro S _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro T _
            apply Finset.sum_congr rfl
            intro uv _
            ring
      _ = ∑ S : Input n, ∑ T : Input n,
            fhat f S * fhat f T *
              (if agreeBelow k α S ∧ S = T then ((2 : ℝ) ^ n) ^ 2 else 0) := by
            apply Finset.sum_congr rfl
            intro S _
            apply Finset.sum_congr rfl
            intro T _
            rw [sum_chi_splice k α S T hα]
      _ = ∑ S : Input n,
            if agreeBelow k α S then ((2 : ℝ) ^ n) ^ 2 * (fhat f S) ^ 2 else 0 := by
            apply Finset.sum_congr rfl
            intro S _
            by_cases hS : agreeBelow k α S
            · simp only [hS, true_and, ↓reduceIte, mul_ite, mul_zero]
              rw [Finset.sum_ite_eq Finset.univ S]
              simp [sq]; ring
            · simp [hS]
      _ = ((2 : ℝ) ^ n) ^ 2 *
            ∑ S ∈ Finset.univ.filter (fun S : Input n => agreeBelow k α S), (fhat f S) ^ 2 := by
            rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hsum]
  field_simp [h2]

lemma sum_bucketW_le_one {n : ℕ} (k : ℕ) (f : Input n → Bool) (B : Finset (Input n))
    (hB : ∀ α ∈ B, zeroAbove k α) :
    ∑ α ∈ B, bucketW k f α ≤ 1 := by
  unfold bucketW
  have hdisj :
      (B : Set (Input n)).PairwiseDisjoint
        (fun α => Finset.univ.filter (fun S : Input n => agreeBelow k α S)) := by
    intro α₁ h₁ α₂ h₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    apply hne
    funext i
    by_cases hi : i.1 < k
    · exact ((Finset.mem_filter.mp hS₁).2 i hi).trans ((Finset.mem_filter.mp hS₂).2 i hi).symm
    · have hge : k ≤ i.1 := Nat.le_of_not_lt hi
      exact (hB α₁ h₁ i hge).trans (hB α₂ h₂ i hge).symm
  rw [← Finset.sum_biUnion hdisj]
  calc
    ∑ S ∈ B.biUnion (fun α => Finset.univ.filter (fun S : Input n => agreeBelow k α S)),
        (fhat f S) ^ 2
        ≤ ∑ S : Input n, (fhat f S) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun S => sq_nonneg _)
    _ = 1 := parseval f

lemma sq_fhat_le_bucketW {n : ℕ} (k : ℕ) (f : Input n → Bool) (S : Input n) :
    (fhat f S) ^ 2 ≤ bucketW k f (truncInput k S) := by
  unfold bucketW
  have hmem : S ∈ Finset.univ.filter (fun T : Input n => agreeBelow k (truncInput k S) T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ S, truncInput_agreeBelow k S⟩
  exact Finset.single_le_sum (fun T _ => sq_nonneg (fhat f T)) hmem

/-! Section 4. Coordinate splitting and Chebyshev inequality -/

def piSplitEquiv {α : Type*} [DecidableEq α] {β : Type*} (k : α) :
    (α → β) ≃ β × ({j : α // j ≠ k} → β) where
  toFun f := (f k, fun j => f j.1)
  invFun p j := if h : j = k then p.1 else p.2 ⟨j, h⟩
  left_inv f := by
    funext j
    by_cases h : j = k <;> simp [h]
  right_inv p := by
    rcases p with ⟨a, g⟩
    apply Prod.ext
    · simp
    · funext j; simp [j.2]

lemma chebyshev_avg {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 0 < m)
    (X : ι → ℝ) (hX : ∀ a, (X a) ^ 2 = 1) {τ : ℝ} (hτ : 0 < τ) :
    ((Finset.univ.filter (fun s : Fin m → ι =>
      τ ≤ |(∑ r : Fin m, X (s r)) / (m : ℝ) - avg X|)).card : ℝ) ≤
      (Fintype.card (Fin m → ι) : ℝ) / ((m : ℝ) * τ ^ 2) := by
  set μ : ℝ := avg X
  set Y : ι → ℝ := fun a => X a - μ
  have hcardι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hcardι_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcardι_pos
  have hsumY : ∑ a : ι, Y a = 0 := by
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hμ : (Fintype.card ι : ℝ) * μ = ∑ a : ι, X a := by
      unfold μ avg
      field_simp [hcardι_ne]
    linarith
  have hsumY2 : ∑ a : ι, (Y a) ^ 2 ≤ (Fintype.card ι : ℝ) := by
    have h1 :
        ∑ a : ι, (Y a) ^ 2 =
          (Fintype.card ι : ℝ) - (Fintype.card ι : ℝ) * μ ^ 2 := by
      have hexp :
          ∀ a : ι, (Y a) ^ 2 = 1 - 2 * μ * X a + μ ^ 2 := by
        intro a
        dsimp only [Y]
        have := hX a
        nlinarith
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hμ : ∑ a : ι, X a = (Fintype.card ι : ℝ) * μ := by
        unfold μ avg
        field_simp [hcardι_ne]
      rw [hμ]
      ring
    rw [h1]
    have : 0 ≤ (Fintype.card ι : ℝ) * μ ^ 2 := by positivity
    linarith
  have hcross :
      ∀ r r' : Fin m, r ≠ r' → ∑ s : Fin m → ι, Y (s r) * Y (s r') = 0 := by
    intro r r' hne
    rw [Fintype.sum_equiv (piSplitEquiv r) (fun s => Y (s r) * Y (s r'))
      (fun p => Y p.1 * Y (p.2 ⟨r', hne.symm⟩)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsumY, zero_mul]
  have hdiag :
      ∀ r : Fin m,
        ∑ s : Fin m → ι, (Y (s r)) ^ 2 ≤ (Fintype.card (Fin m → ι) : ℝ) := by
    intro r
    rw [Fintype.sum_equiv (piSplitEquiv r) (fun s => (Y (s r)) ^ 2)
      (fun p => (Y p.1) ^ 2) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hcard_eq :
        (Fintype.card (Fin m → ι) : ℝ) =
          (Fintype.card ({j : Fin m // j ≠ r} → ι) : ℝ) * (Fintype.card ι : ℝ) := by
      have hc := Fintype.card_congr (piSplitEquiv (β := ι) r)
      rw [Fintype.card_prod, mul_comm] at hc
      exact_mod_cast hc
    rw [hcard_eq]
    exact mul_le_mul_of_nonneg_left hsumY2 (Nat.cast_nonneg _)
  have hsecond :
      ∑ s : Fin m → ι, (∑ r : Fin m, Y (s r)) ^ 2 ≤
        (m : ℝ) * (Fintype.card (Fin m → ι) : ℝ) := by
    have hexpand :
        ∑ s : Fin m → ι, (∑ r : Fin m, Y (s r)) ^ 2 =
          ∑ r : Fin m, ∑ r' : Fin m, ∑ s : Fin m → ι, Y (s r) * Y (s r') := by
      calc
        ∑ s : Fin m → ι, (∑ r : Fin m, Y (s r)) ^ 2
            = ∑ s : Fin m → ι, ∑ r : Fin m, ∑ r' : Fin m, Y (s r) * Y (s r') := by
              apply Finset.sum_congr rfl
              intro s _
              rw [sq, Finset.sum_mul_sum]
        _ = ∑ r : Fin m, ∑ s : Fin m → ι, ∑ r' : Fin m, Y (s r) * Y (s r') :=
              Finset.sum_comm
        _ = ∑ r : Fin m, ∑ r' : Fin m, ∑ s : Fin m → ι, Y (s r) * Y (s r') := by
              apply Finset.sum_congr rfl
              intro r _
              exact Finset.sum_comm
    rw [hexpand]
    calc
      ∑ r : Fin m, ∑ r' : Fin m, ∑ s : Fin m → ι, Y (s r) * Y (s r')
          = ∑ r : Fin m, ∑ s : Fin m → ι, (Y (s r)) ^ 2 := by
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.sum_eq_single r]
            · simp [sq]
            · intro r' _ hne; exact hcross r r' hne.symm
            · intro h; exact absurd (Finset.mem_univ r) h
      _ ≤ ∑ _r : Fin m, (Fintype.card (Fin m → ι) : ℝ) :=
            Finset.sum_le_sum (fun r _ => hdiag r)
      _ = (m : ℝ) * (Fintype.card (Fin m → ι) : ℝ) := by simp
  set Sbad := Finset.univ.filter (fun s : Fin m → ι =>
    τ ≤ |(∑ r : Fin m, X (s r)) / (m : ℝ) - μ|)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hmarkov :
      (Sbad.card : ℝ) * ((m : ℝ) * τ) ^ 2 ≤
        (m : ℝ) * (Fintype.card (Fin m → ι) : ℝ) := by
    calc
      (Sbad.card : ℝ) * ((m : ℝ) * τ) ^ 2
          = ∑ _s ∈ Sbad, ((m : ℝ) * τ) ^ 2 := by simp
      _ ≤ ∑ s ∈ Sbad, (∑ r : Fin m, Y (s r)) ^ 2 := by
            apply Finset.sum_le_sum
            intro s hs
            have hle : τ ≤ |(∑ r : Fin m, X (s r)) / (m : ℝ) - μ| :=
              (Finset.mem_filter.mp hs).2
            have heq :
                (∑ r : Fin m, Y (s r)) =
                  (m : ℝ) * ((∑ r : Fin m, X (s r)) / (m : ℝ) - μ) := by
              simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              field_simp [hm_ne]
            have habs : (m : ℝ) * τ ≤ |∑ r : Fin m, Y (s r)| := by
              rw [heq, abs_mul, abs_of_pos hm_pos]
              exact mul_le_mul_of_nonneg_left hle (le_of_lt hm_pos)
            have hsq : ((m : ℝ) * τ) ^ 2 ≤ |∑ r : Fin m, Y (s r)| ^ 2 :=
              sq_le_sq' (by linarith [mul_pos hm_pos hτ]) habs
            rwa [sq_abs] at hsq
      _ ≤ ∑ s : Fin m → ι, (∑ r : Fin m, Y (s r)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ ≤ (m : ℝ) * (Fintype.card (Fin m → ι) : ℝ) := hsecond
  have hden : 0 < (m : ℝ) * τ ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hmul :
      (Sbad.card : ℝ) * ((m : ℝ) * τ ^ 2) * (m : ℝ) ≤
        (Fintype.card (Fin m → ι) : ℝ) * (m : ℝ) := by
    have heq1 : (Sbad.card : ℝ) * ((m : ℝ) * τ ^ 2) * (m : ℝ) =
        (Sbad.card : ℝ) * ((m : ℝ) * τ) ^ 2 := by ring
    have heq2 : (Fintype.card (Fin m → ι) : ℝ) * (m : ℝ) =
        (m : ℝ) * (Fintype.card (Fin m → ι) : ℝ) := by ring
    linarith [hmarkov, heq1, heq2]
  exact le_of_mul_le_mul_right hmul hm_pos

/-! Section 5. Non-adaptive MQAlg combinators -/

def mqBind {n : ℕ} {α β : Type} : MQAlg n α → (α → MQAlg n β) → MQAlg n β
  | .output a, g => g a
  | .query x k, g => .query x (fun b => mqBind (k b) g)

lemma mqBind_run {n : ℕ} {α β : Type} (f : Input n → Bool)
    (a : MQAlg n α) (g : α → MQAlg n β) :
    (mqBind a g).run f = (g (a.run f)).run f := by
  induction a with
  | output x => rfl
  | query x k ih => exact ih (f x)

lemma mqBind_queries {n : ℕ} {α β : Type} (a : MQAlg n α) (g : α → MQAlg n β)
    (q : ℕ) (hg : ∀ x, (g x).queries = q) :
    (mqBind a g).queries = a.queries + q := by
  induction a with
  | output x => simp [mqBind, MQAlg.queries, hg x]
  | query x k ih =>
    simp only [mqBind, MQAlg.queries, ih false, ih true]
    omega

def queryFin {n : ℕ} {α : Type} : (m : ℕ) → (Fin m → Input n) → ((Fin m → Bool) → α) → MQAlg n α
  | 0, _, post => .output (post Fin.elim0)
  | m + 1, qs, post =>
      .query (qs 0) (fun b =>
        queryFin m (fun i => qs i.succ) (fun bs => post (Fin.cons b bs)))

lemma queryFin_run {n : ℕ} {α : Type} (f : Input n → Bool) :
    ∀ (m : ℕ) (qs : Fin m → Input n) (post : (Fin m → Bool) → α),
      (queryFin m qs post).run f = post (fun i => f (qs i))
  | 0, _, post => by
    simp only [queryFin, MQAlg.run]
    congr 1; funext i; exact i.elim0
  | m + 1, qs, post => by
    simp only [queryFin, MQAlg.run]
    rw [queryFin_run f m]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

lemma queryFin_queries {n : ℕ} {α : Type} :
    ∀ (m : ℕ) (qs : Fin m → Input n) (post : (Fin m → Bool) → α),
      (queryFin m qs post).queries = m
  | 0, _, _ => rfl
  | m + 1, qs, post => by
    simp only [queryFin, MQAlg.queries, queryFin_queries m]
    omega

def seqFin {n : ℕ} {β : Type} : (d : ℕ) → (Fin d → MQAlg n β) → MQAlg n (Fin d → β)
  | 0, _ => .output Fin.elim0
  | d + 1, algs =>
      mqBind (algs 0) fun a =>
        mqBind (seqFin d (fun i => algs i.succ)) fun as =>
          .output (Fin.cons a as)

lemma seqFin_run {n : ℕ} {β : Type} (f : Input n → Bool) :
    ∀ (d : ℕ) (algs : Fin d → MQAlg n β),
      (seqFin d algs).run f = fun i => (algs i).run f
  | 0, _ => by
    simp only [seqFin, MQAlg.run]
    funext i; exact i.elim0
  | d + 1, algs => by
    simp only [seqFin, mqBind_run, MQAlg.run]
    rw [seqFin_run f d]
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

lemma seqFin_queries {n : ℕ} {β : Type} (q : ℕ) :
    ∀ (d : ℕ) (algs : Fin d → MQAlg n β),
      (∀ i, (algs i).queries = q) → (seqFin d algs).queries = d * q
  | 0, _, _ => by simp [seqFin, MQAlg.queries]
  | d + 1, algs, hq => by
    unfold seqFin
    have h1 : ∀ a,
        (mqBind (seqFin d (fun i => algs i.succ))
          (fun as : Fin d → β => .output (Fin.cons (α := fun _ => β) a as))).queries =
          d * q := by
      intro a
      rw [mqBind_queries _ _ 0 (fun _ => rfl),
        seqFin_queries q d (fun i => algs i.succ) (fun i => hq i.succ), add_zero]
    rw [mqBind_queries _ _ (d * q) h1, hq 0]
    ring

/-! Section 6. Goldreich-Levin agnostic learner -/

abbrev StepSample (n M : ℕ) : Type := Fin M → Input n × Input n
abbrev GLSample (n M : ℕ) : Type := Fin n → StepSample n M
abbrev FinSample (n Mfin : ℕ) : Type := Fin Mfin → Input n
abbrev LearnerSpace (n M Mfin : ℕ) : Type := GLSample n M × FinSample n Mfin

def glEstRaw {n M : ℕ} (k : ℕ) (s : StepSample n M) (vals : Fin M → Bool × Bool)
    (α : Input n) : ℝ :=
  (∑ m : Fin M,
    signBool (vals m).1 * chi α (s m).1 *
      (signBool (vals m).2 * chi α (splice k (s m).1 (s m).2))) / (M : ℝ)

def glEst {n M : ℕ} (k : ℕ) (f : Input n → Bool) (s : StepSample n M) (α : Input n) : ℝ :=
  (∑ m : Fin M, glSample k f α (s m)) / (M : ℝ)

def finEstRaw {n Mfin : ℕ} (s : FinSample n Mfin) (vals : Fin Mfin → Bool) (S : Input n) : ℝ :=
  (∑ m : Fin Mfin, signBool (vals m) * chi S (s m)) / (Mfin : ℝ)

def finEst {n Mfin : ℕ} (f : Input n → Bool) (s : FinSample n Mfin) (S : Input n) : ℝ :=
  (∑ m : Fin Mfin, signBool (f (s m)) * chi S (s m)) / (Mfin : ℝ)

def bucketsRaw {n M : ℕ} (K : ℕ) (ε : ℝ)
    (gl : GLSample n M) (glVals : Fin n → Fin M → Bool × Bool) :
    (k : ℕ) → k ≤ n → Finset (Input n)
  | 0, _ => {fun _ => false}
  | k + 1, hk =>
      let prev := bucketsRaw K ε gl glVals k (Nat.le_of_lt hk)
      if K < prev.card then ∅
      else
        let children := prev.biUnion (fun α => {α, Function.update α ⟨k, hk⟩ true})
        children.filter (fun α => ε ^ 2 / 2 ≤ glEstRaw (k + 1) (gl ⟨k, hk⟩) (glVals ⟨k, hk⟩) α)

def oracleGL {n M : ℕ} (f : Input n → Bool) (gl : GLSample n M) :
    Fin n → Fin M → Bool × Bool :=
  fun k m => (f (gl k m).1, f (splice (k.1 + 1) (gl k m).1 (gl k m).2))

def oracleFin {n Mfin : ℕ} (f : Input n → Bool) (fin : FinSample n Mfin) :
    Fin Mfin → Bool :=
  fun m => f (fin m)

def buckets {n M : ℕ} (K : ℕ) (ε : ℝ) (f : Input n → Bool) (gl : GLSample n M)
    (k : ℕ) (hk : k ≤ n) : Finset (Input n) :=
  bucketsRaw K ε gl (oracleGL f gl) k hk

def childrenAt {n M : ℕ} (K : ℕ) (ε : ℝ) (f : Input n → Bool) (gl : GLSample n M)
    (k : Fin n) : Finset (Input n) :=
  let prev := buckets K ε f gl k.1 (Nat.le_of_lt k.2)
  if K < prev.card then ∅
  else prev.biUnion (fun α => {α, Function.update α k true})

def candsRaw {n M : ℕ} (K : ℕ) (ε : ℝ)
    (gl : GLSample n M) (glVals : Fin n → Fin M → Bool × Bool) : Finset (Input n) :=
  let b := bucketsRaw K ε gl glVals n le_rfl
  if K < b.card then {fun _ => false} else insert (fun _ => false) b

def cands {n M : ℕ} (K : ℕ) (ε : ℝ) (f : Input n → Bool) (gl : GLSample n M) : Finset (Input n) :=
  candsRaw K ε gl (oracleGL f gl)

lemma candsRaw_nonempty {n M : ℕ} (K : ℕ) (ε : ℝ)
    (gl : GLSample n M) (glVals : Fin n → Fin M → Bool × Bool) :
    (candsRaw K ε gl glVals).Nonempty := by
  unfold candsRaw
  dsimp only
  split_ifs
  · exact Finset.singleton_nonempty _
  · exact Finset.insert_nonempty _ _

lemma cands_card_le {n M : ℕ} (K : ℕ) (ε : ℝ) (f : Input n → Bool) (gl : GLSample n M) :
    (cands K ε f gl).card ≤ K + 1 := by
  unfold cands candsRaw
  dsimp only
  split_ifs with h
  · simp
  · have hle : (bucketsRaw K ε gl (oracleGL f gl) n le_rfl).card ≤ K := Nat.le_of_not_lt h
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hle 1)

def pickBestRaw {n M Mfin : ℕ} (K : ℕ) (ε : ℝ)
    (gl : GLSample n M) (fin : FinSample n Mfin)
    (glVals : Fin n → Fin M → Bool × Bool) (finVals : Fin Mfin → Bool) : ACC0Circuit n :=
  let C := candsRaw K ε gl glVals
  have hne : C.Nonempty := candsRaw_nonempty K ε gl glVals
  let hmax := Finset.exists_max_image C (fun S => |finEstRaw fin finVals S|) hne
  let Sstar := Classical.choose hmax
  let bstar : Bool := decide (finEstRaw fin finVals Sstar < 0)
  parityCircuit Sstar bstar

def queryStep {n M : ℕ} (k : Fin n) (s : StepSample n M) : MQAlg n (Fin M → Bool × Bool) :=
  mqBind (queryFin M (fun m => (s m).1) id) fun bs1 =>
    queryFin M (fun m => splice (k.1 + 1) (s m).1 (s m).2) (fun bs2 => fun m => (bs1 m, bs2 m))

lemma queryStep_run {n M : ℕ} (f : Input n → Bool) (k : Fin n) (s : StepSample n M) :
    (queryStep k s).run f = fun m => (f (s m).1, f (splice (k.1 + 1) (s m).1 (s m).2)) := by
  unfold queryStep
  rw [mqBind_run, queryFin_run, queryFin_run]
  rfl

lemma queryStep_queries {n M : ℕ} (k : Fin n) (s : StepSample n M) :
    (queryStep k s).queries = 2 * M := by
  unfold queryStep
  rw [mqBind_queries _ _ M (fun _ => queryFin_queries M _ _), queryFin_queries]
  omega

def learnerAlg {n M Mfin : ℕ} (K : ℕ) (ε : ℝ) (ω : LearnerSpace n M Mfin) :
    MQAlg n (ACC0Circuit n) :=
  mqBind (seqFin n (fun k => queryStep k (ω.1 k))) fun glVals =>
    queryFin Mfin ω.2 (fun finVals => pickBestRaw K ε ω.1 ω.2 glVals finVals)

lemma learnerAlg_queries {n M Mfin : ℕ} (K : ℕ) (ε : ℝ) (ω : LearnerSpace n M Mfin) :
    (learnerAlg K ε ω).queries = 2 * n * M + Mfin := by
  unfold learnerAlg
  rw [mqBind_queries _ _ Mfin (fun _ => queryFin_queries Mfin _ _),
    seqFin_queries (2 * M) n _ (fun k => queryStep_queries k _)]
  ring

lemma learnerAlg_run {n M Mfin : ℕ} (K : ℕ) (ε : ℝ)
    (f : Input n → Bool) (ω : LearnerSpace n M Mfin) :
    (learnerAlg K ε ω).run f =
      pickBestRaw K ε ω.1 ω.2 (oracleGL f ω.1) (oracleFin f ω.2) := by
  unfold learnerAlg
  rw [mqBind_run, seqFin_run, queryFin_run]
  congr 1
  funext k
  exact queryStep_run f k (ω.1 k)

lemma learnerAlg_depth {n M Mfin : ℕ} (K : ℕ) (ε : ℝ)
    (f : Input n → Bool) (ω : LearnerSpace n M Mfin) :
    ((learnerAlg K ε ω).run f).depth ≤ 1 := by
  rw [learnerAlg_run]
  unfold pickBestRaw
  exact parityCircuit_depth _ _

/-! Section 7. Structural properties of buckets and childrenAt -/

lemma buckets_zeroAbove {n M : ℕ} (K : ℕ) (ε : ℝ) (f : Input n → Bool) (gl : GLSample n M) :
    ∀ (k : ℕ) (hk : k ≤ n) (α : Input n), α ∈ buckets K ε f gl k hk → zeroAbove k α
  | 0, _, α, hα => by
    simp only [buckets, bucketsRaw, Finset.mem_singleton] at hα
    subst hα
    intro i _; rfl
  | k + 1, hk, α, hα => by
    unfold buckets bucketsRaw at hα
    dsimp only at hα
    split_ifs at hα with hcard
    · exact absurd hα (Finset.notMem_empty _)
    · have hmem := (Finset.mem_filter.mp hα).1
      rcases Finset.mem_biUnion.mp hmem with ⟨β, hβ, hαβ⟩
      have hβz : zeroAbove k β := buckets_zeroAbove K ε f gl k (Nat.le_of_lt hk) β hβ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hαβ
      rcases hαβ with rfl | rfl
      · intro i hi; exact hβz i (Nat.le_of_succ_le hi)
      · intro i hi
        have hne : i ≠ ⟨k, hk⟩ := by
          intro heq
          have : i.1 = k := congrArg Fin.val heq
          omega
        simp only [Function.update, hne, ↓reduceDIte]
        exact hβz i (Nat.le_of_succ_le hi)

lemma childrenAt_zeroAbove {n M : ℕ} (K : ℕ) (ε : ℝ) (f : Input n → Bool)
    (gl : GLSample n M) (k : Fin n) (α : Input n) (hα : α ∈ childrenAt K ε f gl k) :
    zeroAbove (k.1 + 1) α := by
  unfold childrenAt at hα
  dsimp only at hα
  split_ifs at hα with hcard
  · exact absurd hα (Finset.notMem_empty _)
  · rcases Finset.mem_biUnion.mp hα with ⟨β, hβ, hαβ⟩
    have hβz : zeroAbove k.1 β := buckets_zeroAbove K ε f gl k.1 (Nat.le_of_lt k.2) β hβ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hαβ
    rcases hαβ with rfl | rfl
    · intro i hi; exact hβz i (Nat.le_of_succ_le hi)
    · intro i hi
      have hne : i ≠ k := by
        intro heq
        have : i.1 = k.1 := congrArg Fin.val heq
        omega
      simp only [Function.update, hne, ↓reduceDIte]
      exact hβz i (Nat.le_of_succ_le hi)

lemma childrenAt_card_le {n M : ℕ} (K : ℕ) (ε : ℝ) (f : Input n → Bool)
    (gl : GLSample n M) (k : Fin n) :
    (childrenAt K ε f gl k).card ≤ 2 * K := by
  unfold childrenAt
  dsimp only
  split_ifs with hcard
  · simp
  · have hle : (buckets K ε f gl k.1 (Nat.le_of_lt k.2)).card ≤ K := Nat.le_of_not_lt hcard
    calc
      ((buckets K ε f gl k.1 (Nat.le_of_lt k.2)).biUnion
          (fun α => {α, Function.update α k true})).card
          ≤ ∑ α ∈ buckets K ε f gl k.1 (Nat.le_of_lt k.2),
              ({α, Function.update α k true} : Finset (Input n)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ buckets K ε f gl k.1 (Nat.le_of_lt k.2), 2 := by
            apply Finset.sum_le_sum
            intro α _
            exact (Finset.card_insert_le _ _).trans (by simp)
      _ = (buckets K ε f gl k.1 (Nat.le_of_lt k.2)).card * 2 := by simp
      _ ≤ 2 * K := by omega

lemma buckets_congr_below {n M : ℕ} (K : ℕ) (ε : ℝ) (f : Input n → Bool)
    (gl₁ gl₂ : GLSample n M) :
    ∀ (k : ℕ) (hk : k ≤ n), (∀ j : Fin n, j.1 < k → gl₁ j = gl₂ j) →
      buckets K ε f gl₁ k hk = buckets K ε f gl₂ k hk
  | 0, _, _ => rfl
  | k + 1, hk, hagree => by
    have hprev :
        buckets K ε f gl₁ k (Nat.le_of_lt hk) = buckets K ε f gl₂ k (Nat.le_of_lt hk) :=
      buckets_congr_below K ε f gl₁ gl₂ k (Nat.le_of_lt hk)
        (fun j hj => hagree j (Nat.lt_succ_of_lt hj))
    have hjk : gl₁ ⟨k, hk⟩ = gl₂ ⟨k, hk⟩ := hagree ⟨k, hk⟩ (Nat.lt_succ_self k)
    unfold buckets bucketsRaw
    change
      (let prev := buckets K ε f gl₁ k (Nat.le_of_lt hk)
       if K < prev.card then ∅
       else (prev.biUnion (fun α => {α, Function.update α ⟨k, hk⟩ true})).filter
         (fun α => ε ^ 2 / 2 ≤ glEstRaw (k + 1) (gl₁ ⟨k, hk⟩) (oracleGL f gl₁ ⟨k, hk⟩) α)) =
      (let prev := buckets K ε f gl₂ k (Nat.le_of_lt hk)
       if K < prev.card then ∅
       else (prev.biUnion (fun α => {α, Function.update α ⟨k, hk⟩ true})).filter
         (fun α => ε ^ 2 / 2 ≤ glEstRaw (k + 1) (gl₂ ⟨k, hk⟩) (oracleGL f gl₂ ⟨k, hk⟩) α))
    have hor : oracleGL f gl₁ ⟨k, hk⟩ = oracleGL f gl₂ ⟨k, hk⟩ := by
      funext m
      unfold oracleGL
      rw [hjk]
    rw [hprev, hjk, hor]

lemma childrenAt_congr_below {n M : ℕ} (K : ℕ) (ε : ℝ) (f : Input n → Bool)
    (gl₁ gl₂ : GLSample n M) (k : Fin n)
    (hagree : ∀ j : Fin n, j.1 < k.1 → gl₁ j = gl₂ j) :
    childrenAt K ε f gl₁ k = childrenAt K ε f gl₂ k := by
  unfold childrenAt
  rw [buckets_congr_below K ε f gl₁ gl₂ k.1 (Nat.le_of_lt k.2) hagree]

/-! Section 8. Probability bounds for bad events -/

def badStep {n M : ℕ} (K : ℕ) (ε : ℝ) (f : Input n → Bool) (k : Fin n)
    (gl : GLSample n M) : Prop :=
  ∃ α ∈ childrenAt K ε f gl k,
    ε ^ 2 / 4 ≤ |glEst (k.1 + 1) f (gl k) α - bucketW (k.1 + 1) f α|

def badFin {n M Mfin : ℕ} (K : ℕ) (ε : ℝ) (f : Input n → Bool)
    (ω : LearnerSpace n M Mfin) : Prop :=
  ∃ S ∈ cands K ε f ω.1, ε / 2 ≤ |finEst f ω.2 S - fhat f S|

lemma badStep_card_le {n M : ℕ} (hM : 0 < M) (K : ℕ) {ε : ℝ} (hε : 0 < ε)
    (f : Input n → Bool) (k : Fin n) :
    ((Finset.univ.filter (fun gl : GLSample n M => badStep K ε f k gl)).card : ℝ) ≤
      (Fintype.card (GLSample n M) : ℝ) *
        ((2 * (K : ℝ)) / ((M : ℝ) * (ε ^ 2 / 4) ^ 2)) := by
  set τ : ℝ := ε ^ 2 / 4
  have hτ : 0 < τ := by positivity
  let e := piSplitEquiv (β := StepSample n M) k
  have hcard_eq :
      ((Finset.univ.filter (fun gl : GLSample n M => badStep K ε f k gl)).card : ℝ) =
        ∑ rest : {j : Fin n // j ≠ k} → StepSample n M,
          ((Finset.univ.filter (fun s : StepSample n M =>
            badStep K ε f k (e.symm (s, rest)))).card : ℝ) := by
    have h1 :
        ((Finset.univ.filter (fun gl : GLSample n M => badStep K ε f k gl)).card : ℝ) =
          ∑ gl : GLSample n M, if badStep K ε f k gl then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [h1, Fintype.sum_equiv e _
      (fun p => if badStep K ε f k (e.symm p) then (1 : ℝ) else 0)
      (fun gl => by simp)]
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro rest _
    simp [Finset.sum_boole]
  rw [hcard_eq]
  have hslice :
      ∀ rest : {j : Fin n // j ≠ k} → StepSample n M,
        ((Finset.univ.filter (fun s : StepSample n M =>
          badStep K ε f k (e.symm (s, rest)))).card : ℝ) ≤
        (Fintype.card (StepSample n M) : ℝ) *
          ((2 * (K : ℝ)) / ((M : ℝ) * τ ^ 2)) := by
    intro rest
    let s0 : StepSample n M := fun _ => (fun _ => false, fun _ => false)
    set C := childrenAt K ε f (e.symm (s0, rest)) k
    have hCconst : ∀ s : StepSample n M, childrenAt K ε f (e.symm (s, rest)) k = C := by
      intro s
      apply childrenAt_congr_below
      intro j hj
      have hne : j ≠ k := fun h => by subst h; omega
      simp [e, piSplitEquiv, hne]
    have hsub :
        Finset.univ.filter (fun s : StepSample n M =>
          badStep K ε f k (e.symm (s, rest))) ⊆
        C.biUnion (fun α => Finset.univ.filter (fun s : StepSample n M =>
          τ ≤ |glEst (k.1 + 1) f s α - bucketW (k.1 + 1) f α|)) := by
      intro s hs
      have hbad := (Finset.mem_filter.mp hs).2
      unfold badStep at hbad
      rw [hCconst s] at hbad
      rcases hbad with ⟨α, hαC, hge⟩
      have hglk : (e.symm (s, rest)) k = s := by simp [e, piSplitEquiv]
      rw [hglk] at hge
      exact Finset.mem_biUnion.mpr ⟨α, hαC, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hge⟩⟩
    have hunion :
        ((Finset.univ.filter (fun s : StepSample n M =>
          badStep K ε f k (e.symm (s, rest)))).card : ℝ) ≤
        ∑ α ∈ C, ((Finset.univ.filter (fun s : StepSample n M =>
          τ ≤ |glEst (k.1 + 1) f s α - bucketW (k.1 + 1) f α|)).card : ℝ) := by
      have hnat :
          (Finset.univ.filter (fun s : StepSample n M =>
            badStep K ε f k (e.symm (s, rest)))).card ≤
          ∑ α ∈ C, (Finset.univ.filter (fun s : StepSample n M =>
            τ ≤ |glEst (k.1 + 1) f s α - bucketW (k.1 + 1) f α|)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hterm :
        ∀ α ∈ C,
          ((Finset.univ.filter (fun s : StepSample n M =>
            τ ≤ |glEst (k.1 + 1) f s α - bucketW (k.1 + 1) f α|)).card : ℝ) ≤
          (Fintype.card (StepSample n M) : ℝ) / ((M : ℝ) * τ ^ 2) := by
      intro α hα
      have hαz : zeroAbove (k.1 + 1) α :=
        childrenAt_zeroAbove K ε f (e.symm (s0, rest)) k α hα
      have havg : avg (glSample (k.1 + 1) f α) = bucketW (k.1 + 1) f α :=
        avg_glSample (k.1 + 1) f α hαz
      rw [← havg]
      exact chebyshev_avg hM (glSample (k.1 + 1) f α) (glSample_sq (k.1 + 1) f α) hτ
    have hCcard : (C.card : ℝ) ≤ 2 * (K : ℝ) := by
      exact_mod_cast childrenAt_card_le K ε f (e.symm (s0, rest)) k
    calc
      ((Finset.univ.filter (fun s : StepSample n M =>
          badStep K ε f k (e.symm (s, rest)))).card : ℝ)
          ≤ ∑ α ∈ C, ((Finset.univ.filter (fun s : StepSample n M =>
              τ ≤ |glEst (k.1 + 1) f s α - bucketW (k.1 + 1) f α|)).card : ℝ) := hunion
      _ ≤ ∑ _α ∈ C, ((Fintype.card (StepSample n M) : ℝ) / ((M : ℝ) * τ ^ 2)) :=
            Finset.sum_le_sum hterm
      _ = (C.card : ℝ) * ((Fintype.card (StepSample n M) : ℝ) / ((M : ℝ) * τ ^ 2)) := by simp
      _ ≤ (2 * (K : ℝ)) * ((Fintype.card (StepSample n M) : ℝ) / ((M : ℝ) * τ ^ 2)) := by
            apply mul_le_mul_of_nonneg_right hCcard
            positivity
      _ = (Fintype.card (StepSample n M) : ℝ) * ((2 * (K : ℝ)) / ((M : ℝ) * τ ^ 2)) := by ring
  calc
    ∑ rest : {j : Fin n // j ≠ k} → StepSample n M,
        ((Finset.univ.filter (fun s : StepSample n M =>
          badStep K ε f k (e.symm (s, rest)))).card : ℝ)
        ≤ ∑ _rest : {j : Fin n // j ≠ k} → StepSample n M,
            ((Fintype.card (StepSample n M) : ℝ) *
              ((2 * (K : ℝ)) / ((M : ℝ) * τ ^ 2))) :=
          Finset.sum_le_sum (fun rest _ => hslice rest)
    _ = (Fintype.card ({j : Fin n // j ≠ k} → StepSample n M) : ℝ) *
          (Fintype.card (StepSample n M) : ℝ) *
          ((2 * (K : ℝ)) / ((M : ℝ) * τ ^ 2)) := by
          simp [mul_assoc]
    _ = (Fintype.card (GLSample n M) : ℝ) *
          ((2 * (K : ℝ)) / ((M : ℝ) * τ ^ 2)) := by
          congr 1
          have hc := Fintype.card_congr e
          rw [Fintype.card_prod] at hc
          have hc' :
              (Fintype.card (GLSample n M) : ℝ) =
                (Fintype.card (StepSample n M) : ℝ) *
                  (Fintype.card ({j : Fin n // j ≠ k} → StepSample n M) : ℝ) := by
            exact_mod_cast hc
          rw [hc', mul_comm]

lemma badFin_card_le {n M Mfin : ℕ} (hMfin : 0 < Mfin) (K : ℕ) {ε : ℝ} (hε : 0 < ε)
    (f : Input n → Bool) :
    ((Finset.univ.filter (fun ω : LearnerSpace n M Mfin => badFin K ε f ω)).card : ℝ) ≤
      (Fintype.card (LearnerSpace n M Mfin) : ℝ) *
        (((K : ℝ) + 1) / ((Mfin : ℝ) * (ε / 2) ^ 2)) := by
  set τ : ℝ := ε / 2
  have hτ : 0 < τ := by positivity
  have hcard_eq :
      ((Finset.univ.filter (fun ω : LearnerSpace n M Mfin => badFin K ε f ω)).card : ℝ) =
        ∑ gl : GLSample n M,
          ((Finset.univ.filter (fun fin : FinSample n Mfin =>
            badFin K ε f (gl, fin))).card : ℝ) := by
    have h1 :
        ((Finset.univ.filter (fun ω : LearnerSpace n M Mfin => badFin K ε f ω)).card : ℝ) =
          ∑ ω : LearnerSpace n M Mfin, if badFin K ε f ω then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [h1, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro gl _
    simp [Finset.sum_boole]
  rw [hcard_eq]
  have hslice :
      ∀ gl : GLSample n M,
        ((Finset.univ.filter (fun fin : FinSample n Mfin =>
          badFin K ε f (gl, fin))).card : ℝ) ≤
        (Fintype.card (FinSample n Mfin) : ℝ) *
          (((K : ℝ) + 1) / ((Mfin : ℝ) * τ ^ 2)) := by
    intro gl
    set C := cands K ε f gl
    have hsub :
        Finset.univ.filter (fun fin : FinSample n Mfin => badFin K ε f (gl, fin)) ⊆
        C.biUnion (fun S => Finset.univ.filter (fun fin : FinSample n Mfin =>
          τ ≤ |finEst f fin S - fhat f S|)) := by
      intro fin hfin
      rcases (Finset.mem_filter.mp hfin).2 with ⟨S, hSC, hge⟩
      exact Finset.mem_biUnion.mpr ⟨S, hSC, Finset.mem_filter.mpr ⟨Finset.mem_univ fin, hge⟩⟩
    have hunion :
        ((Finset.univ.filter (fun fin : FinSample n Mfin =>
          badFin K ε f (gl, fin))).card : ℝ) ≤
        ∑ S ∈ C, ((Finset.univ.filter (fun fin : FinSample n Mfin =>
          τ ≤ |finEst f fin S - fhat f S|)).card : ℝ) := by
      have hnat :
          (Finset.univ.filter (fun fin : FinSample n Mfin =>
            badFin K ε f (gl, fin))).card ≤
          ∑ S ∈ C, (Finset.univ.filter (fun fin : FinSample n Mfin =>
            τ ≤ |finEst f fin S - fhat f S|)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hterm :
        ∀ S ∈ C,
          ((Finset.univ.filter (fun fin : FinSample n Mfin =>
            τ ≤ |finEst f fin S - fhat f S|)).card : ℝ) ≤
          (Fintype.card (FinSample n Mfin) : ℝ) / ((Mfin : ℝ) * τ ^ 2) := by
      intro S _
      have hXsq : ∀ x : Input n, (signBool (f x) * chi S x) ^ 2 = 1 := by
        intro x; rw [mul_pow, signBool_sq, chi_sq, one_mul]
      exact chebyshev_avg hMfin (fun x => signBool (f x) * chi S x) hXsq hτ
    have hCcard : (C.card : ℝ) ≤ (K : ℝ) + 1 := by
      exact_mod_cast cands_card_le K ε f gl
    calc
      ((Finset.univ.filter (fun fin : FinSample n Mfin =>
          badFin K ε f (gl, fin))).card : ℝ)
          ≤ ∑ S ∈ C, ((Finset.univ.filter (fun fin : FinSample n Mfin =>
              τ ≤ |finEst f fin S - fhat f S|)).card : ℝ) := hunion
      _ ≤ ∑ _S ∈ C, ((Fintype.card (FinSample n Mfin) : ℝ) / ((Mfin : ℝ) * τ ^ 2)) :=
            Finset.sum_le_sum hterm
      _ = (C.card : ℝ) * ((Fintype.card (FinSample n Mfin) : ℝ) / ((Mfin : ℝ) * τ ^ 2)) := by simp
      _ ≤ ((K : ℝ) + 1) * ((Fintype.card (FinSample n Mfin) : ℝ) / ((Mfin : ℝ) * τ ^ 2)) := by
            apply mul_le_mul_of_nonneg_right hCcard
            positivity
      _ = (Fintype.card (FinSample n Mfin) : ℝ) *
            (((K : ℝ) + 1) / ((Mfin : ℝ) * τ ^ 2)) := by ring
  calc
    ∑ gl : GLSample n M,
        ((Finset.univ.filter (fun fin : FinSample n Mfin =>
          badFin K ε f (gl, fin))).card : ℝ)
        ≤ ∑ _gl : GLSample n M,
            ((Fintype.card (FinSample n Mfin) : ℝ) *
              (((K : ℝ) + 1) / ((Mfin : ℝ) * τ ^ 2))) :=
          Finset.sum_le_sum (fun gl _ => hslice gl)
    _ = (Fintype.card (LearnerSpace n M Mfin) : ℝ) *
          (((K : ℝ) + 1) / ((Mfin : ℝ) * τ ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
            Nat.cast_mul, mul_assoc]

/-! Section 9. Deterministic accuracy on the good event -/

lemma good_event_buckets {n M : ℕ} {K : ℕ} {ε : ℝ} (hε : 0 < ε) (hK : 4 / ε ^ 2 ≤ (K : ℝ))
    (f : Input n → Bool) (gl : GLSample n M)
    (hgood : ∀ k : Fin n, ¬ badStep K ε f k gl) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (buckets K ε f gl k hk).card ≤ K ∧
      (∀ S : Input n, ε ≤ |fhat f S| → truncInput k S ∈ buckets K ε f gl k hk)
  | 0, _ => by
    constructor
    · simp only [buckets, bucketsRaw, Finset.card_singleton]
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        rw [h0, Nat.cast_zero] at hK
        have : (0 : ℝ) < 4 / ε ^ 2 := by positivity
        linarith)
    · intro S _
      simp [buckets, bucketsRaw, truncInput_zero]
  | k + 1, hk => by
    have ih := good_event_buckets hε hK f gl hgood k (Nat.le_of_lt hk)
    rcases ih with ⟨hprev_card, hprev_heavy⟩
    have hnotgt : ¬ K < (buckets K ε f gl k (Nat.le_of_lt hk)).card := Nat.not_lt.mpr hprev_card
    have hstep :
        ∀ α ∈ childrenAt K ε f gl ⟨k, hk⟩,
          |glEst (k + 1) f (gl ⟨k, hk⟩) α - bucketW (k + 1) f α| < ε ^ 2 / 4 := by
      intro α hα
      have hnb := hgood ⟨k, hk⟩
      unfold badStep at hnb
      push Not at hnb
      exact hnb α hα
    have hbuck_eq :
        buckets K ε f gl (k + 1) hk =
          (childrenAt K ε f gl ⟨k, hk⟩).filter
            (fun α => ε ^ 2 / 2 ≤ glEst (k + 1) f (gl ⟨k, hk⟩) α) := by
      have hnotgt' : ¬ K < (bucketsRaw K ε gl (oracleGL f gl) k (Nat.le_of_lt hk)).card := hnotgt
      unfold buckets bucketsRaw childrenAt
      dsimp only
      simp only [buckets, hnotgt', ↓reduceIte]
      rfl
    constructor
    · have hweight :
          ∀ α ∈ buckets K ε f gl (k + 1) hk, ε ^ 2 / 4 ≤ bucketW (k + 1) f α := by
        intro α hα
        rw [hbuck_eq] at hα
        have hmem := Finset.mem_filter.mp hα
        have hclose := hstep α hmem.1
        have h1 := (abs_sub_lt_iff.mp hclose).1
        linarith [hmem.2]
      have hsum_le :
          ((buckets K ε f gl (k + 1) hk).card : ℝ) * (ε ^ 2 / 4) ≤ 1 := by
        calc
          ((buckets K ε f gl (k + 1) hk).card : ℝ) * (ε ^ 2 / 4)
              = ∑ _α ∈ buckets K ε f gl (k + 1) hk, (ε ^ 2 / 4) := by simp
          _ ≤ ∑ α ∈ buckets K ε f gl (k + 1) hk, bucketW (k + 1) f α :=
                Finset.sum_le_sum hweight
          _ ≤ 1 := sum_bucketW_le_one (k + 1) f _ (buckets_zeroAbove K ε f gl (k + 1) hk)
      have hcardR : ((buckets K ε f gl (k + 1) hk).card : ℝ) ≤ (K : ℝ) := by
        have hle4 : ((buckets K ε f gl (k + 1) hk).card : ℝ) ≤ 4 / ε ^ 2 := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)]
          have hmul4 :
              ((buckets K ε f gl (k + 1) hk).card : ℝ) * ε ^ 2 =
                4 * (((buckets K ε f gl (k + 1) hk).card : ℝ) * (ε ^ 2 / 4)) := by ring
          linarith
        exact hle4.trans hK
      exact_mod_cast hcardR
    · intro S hS
      rw [hbuck_eq]
      have hprevS : truncInput k S ∈ buckets K ε f gl k (Nat.le_of_lt hk) := hprev_heavy S hS
      have hchildS : truncInput (k + 1) S ∈ childrenAt K ε f gl ⟨k, hk⟩ := by
        unfold childrenAt
        dsimp only
        simp only [hnotgt, ↓reduceIte]
        apply Finset.mem_biUnion.mpr
        refine ⟨truncInput k S, hprevS, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases hSk : S ⟨k, hk⟩
        · left
          funext i
          unfold truncInput
          by_cases hi : i.1 < k
          · have hi' : i.1 < k + 1 := Nat.lt_succ_of_lt hi
            simp [hi, hi']
          · by_cases hi' : i.1 < k + 1
            · have heq : i = ⟨k, hk⟩ := Fin.ext (by change i.1 = k; omega)
              subst heq
              simp [hi', hSk]
            · simp [hi, hi']
        · right
          funext i
          unfold truncInput Function.update
          by_cases hij : i = ⟨k, hk⟩
          · subst hij
            simp [hSk]
          · have hne : i.1 ≠ k := fun h => hij (Fin.ext h)
            have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
            simp [hij, hiff]
      apply Finset.mem_filter.mpr
      refine ⟨hchildS, ?_⟩
      have hclose := hstep (truncInput (k + 1) S) hchildS
      have h2 := (abs_sub_lt_iff.mp hclose).2
      have hsq : ε ^ 2 ≤ (fhat f S) ^ 2 := by
        have := sq_le_sq' (by linarith) hS
        rwa [sq_abs] at this
      have hbw : ε ^ 2 ≤ bucketW (k + 1) f (truncInput (k + 1) S) :=
        hsq.trans (sq_fhat_le_bucketW (k + 1) f S)
      have hε2_pos : (0 : ℝ) < ε ^ 2 := by positivity
      linarith

lemma good_event_accuracy {n M Mfin : ℕ} {K : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hK : 4 / ε ^ 2 ≤ (K : ℝ)) (f : Input n → Bool) (ω : LearnerSpace n M Mfin)
    (hgl : ∀ k : Fin n, ¬ badStep K ε f k ω.1) (hfin : ¬ badFin K ε f ω) :
    ∀ (S : Input n) (b : Bool),
      err (((learnerAlg K ε ω).run f).eval) f ≤ err (parityFunc S b) f + ε := by
  have hbn := good_event_buckets hε hK f ω.1 hgl n le_rfl
  rcases hbn with ⟨hcard_le, hheavy⟩
  have hnotgt : ¬ K < (buckets K ε f ω.1 n le_rfl).card := Nat.not_lt.mpr hcard_le
  have hfin_close : ∀ T ∈ cands K ε f ω.1, |finEst f ω.2 T - fhat f T| < ε / 2 := by
    intro T hT
    unfold badFin at hfin
    push Not at hfin
    exact hfin T hT
  rw [learnerAlg_run]
  unfold pickBestRaw
  set C := candsRaw K ε ω.1 (oracleGL f ω.1)
  have hne : C.Nonempty := candsRaw_nonempty K ε ω.1 (oracleGL f ω.1)
  set hmax := Finset.exists_max_image C (fun T => |finEstRaw ω.2 (oracleFin f ω.2) T|) hne
  set Sstar := Classical.choose hmax
  set bstar : Bool := decide (finEstRaw ω.2 (oracleFin f ω.2) Sstar < 0)
  have hspec := Classical.choose_spec hmax
  have hSstar_mem : Sstar ∈ cands K ε f ω.1 := hspec.1
  have hSstar_max : ∀ T ∈ cands K ε f ω.1, |finEst f ω.2 T| ≤ |finEst f ω.2 Sstar| := hspec.2
  have heval : (parityCircuit Sstar bstar).eval = parityFunc Sstar bstar := by
    funext x; exact parityCircuit_eval Sstar bstar x
  rw [heval]
  intro S b
  rw [err_parityFunc, err_parityFunc]
  have hsign_est : signBool bstar * finEst f ω.2 Sstar = |finEst f ω.2 Sstar| := by
    dsimp only [bstar]
    by_cases hneg : finEst f ω.2 Sstar < 0
    · have hneg' : finEstRaw ω.2 (oracleFin f ω.2) Sstar < 0 := hneg
      simp only [hneg', decide_true, signBool, ↓reduceIte]
      rw [abs_of_neg hneg]; ring
    · have hneg' : ¬ finEstRaw ω.2 (oracleFin f ω.2) Sstar < 0 := hneg
      simp only [hneg', decide_false, signBool, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_nonneg (le_of_not_gt hneg)]; ring
  have hSstar_close := hfin_close Sstar hSstar_mem
  have hSstar_lb : |finEst f ω.2 Sstar| - ε / 2 < signBool bstar * fhat f Sstar := by
    have hdiff : |signBool bstar * (finEst f ω.2 Sstar - fhat f Sstar)| < ε / 2 := by
      rw [abs_mul, abs_signBool, one_mul]
      exact hSstar_close
    have h1 := (abs_lt.mp hdiff).2
    have hdist :
        signBool bstar * (finEst f ω.2 Sstar - fhat f Sstar) =
          signBool bstar * finEst f ω.2 Sstar - signBool bstar * fhat f Sstar := by ring
    linarith [h1, hsign_est, hdist]
  have hSb_ub : signBool b * fhat f S ≤ |fhat f S| := by
    have h1 : signBool b * fhat f S ≤ |signBool b * fhat f S| := le_abs_self _
    rwa [abs_mul, abs_signBool, one_mul] at h1
  have hgoal : signBool b * fhat f S - signBool bstar * fhat f Sstar ≤ 2 * ε := by
    by_cases hS : ε ≤ |fhat f S|
    · have hS_in_b : S ∈ buckets K ε f ω.1 n le_rfl := by
        have := hheavy S hS
        rwa [truncInput_full] at this
      have hS_in_C : S ∈ cands K ε f ω.1 := by
        unfold cands candsRaw
        change S ∈ (let b := buckets K ε f ω.1 n le_rfl; if K < b.card then {fun _ => false} else insert (fun _ => false) b)
        simp only [hnotgt, ↓reduceIte, Finset.mem_insert]
        exact Or.inr hS_in_b
      have hS_close := hfin_close S hS_in_C
      have hS_est : |fhat f S| - ε / 2 < |finEst f ω.2 S| := by
        have htri : |fhat f S| - |finEst f ω.2 S| ≤ |fhat f S - finEst f ω.2 S| :=
          abs_sub_abs_le_abs_sub _ _
        rw [abs_sub_comm] at htri
        linarith
      have hmaxS := hSstar_max S hS_in_C
      linarith
    · push Not at hS
      have hnn : 0 ≤ |finEst f ω.2 Sstar| := abs_nonneg _
      linarith
  linarith

/-! Section 10. Main theorem assembly -/

theorem main_proof : type_of% @OMA.S_g_agnostic_mq_learning_acc0.main := by
  refine ⟨1000, ?_⟩
  intro n ε δ hε hε1 hδ hδ1
  set K : ℕ := Nat.ceil (4 / ε ^ 2)
  set M : ℕ := Nat.ceil (320 * ((n : ℝ) + 1) / (ε ^ 6 * δ))
  set Mfin : ℕ := Nat.ceil (48 / (ε ^ 4 * δ))
  have hK_ge : 4 / ε ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 5 / ε ^ 2 := by
    have hlt : (K : ℝ) < 4 / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)]
      nlinarith
    have hadd : 4 / ε ^ 2 + 1 / ε ^ 2 = 5 / ε ^ 2 := by ring
    linarith
  have hK1_le : (K : ℝ) + 1 ≤ 6 / ε ^ 2 := by
    have h1 : (1 : ℝ) ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)]
      nlinarith
    have hadd : 5 / ε ^ 2 + 1 / ε ^ 2 = 6 / ε ^ 2 := by ring
    linarith
  have hM_ge : 320 * ((n : ℝ) + 1) / (ε ^ 6 * δ) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : 0 < M := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, Nat.cast_zero] at hM_ge
    have : (0 : ℝ) < 320 * ((n : ℝ) + 1) / (ε ^ 6 * δ) := by positivity
    linarith
  have hM_le : (M : ℝ) ≤ 321 * ((n : ℝ) + 1) / (ε ^ 6 * δ) := by
    have hlt : (M : ℝ) < 320 * ((n : ℝ) + 1) / (ε ^ 6 * δ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hε6 : ε ^ 6 ≤ 1 := pow_le_one₀ (le_of_lt hε) hε1
    have hden : ε ^ 6 * δ ≤ 1 := by nlinarith
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) / (ε ^ 6 * δ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ε ^ 6 * δ)]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hadd :
        320 * ((n : ℝ) + 1) / (ε ^ 6 * δ) + ((n : ℝ) + 1) / (ε ^ 6 * δ) =
          321 * ((n : ℝ) + 1) / (ε ^ 6 * δ) := by ring
    linarith
  have hMfin_ge : 48 / (ε ^ 4 * δ) ≤ (Mfin : ℝ) := Nat.le_ceil _
  have hMfin_pos : 0 < Mfin := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, Nat.cast_zero] at hMfin_ge
    have : (0 : ℝ) < 48 / (ε ^ 4 * δ) := by positivity
    linarith
  have hMfin_le : (Mfin : ℝ) ≤ 49 / (ε ^ 4 * δ) := by
    have hlt : (Mfin : ℝ) < 48 / (ε ^ 4 * δ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hε) hε1
    have hden : ε ^ 4 * δ ≤ 1 := by nlinarith
    have h1 : (1 : ℝ) ≤ 1 / (ε ^ 4 * δ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ε ^ 4 * δ)]
      linarith
    have hadd : 48 / (ε ^ 4 * δ) + 1 / (ε ^ 4 * δ) = 49 / (ε ^ 4 * δ) := by ring
    linarith
  refine ⟨LearnerSpace n M Mfin, inferInstance, inferInstance, learnerAlg K ε, ?_, ?_⟩
  · intro ω
    rw [learnerAlg_queries]
    push_cast
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hε) hε1
    have hε6_ge : ε ^ 8 ≤ ε ^ 6 := by
      have : ε ^ 8 = ε ^ 6 * ε ^ 2 := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hε2
    have hε4_ge : ε ^ 8 ≤ ε ^ 4 := by
      have : ε ^ 8 = ε ^ 4 * ε ^ 4 := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hε4
    have hterm1 :
        2 * (n : ℝ) * (M : ℝ) ≤ 642 * ((n : ℝ) + 1) ^ 2 / (ε ^ 8 * δ) := by
      have hn1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      calc
        2 * (n : ℝ) * (M : ℝ)
            ≤ 2 * ((n : ℝ) + 1) * (321 * ((n : ℝ) + 1) / (ε ^ 6 * δ)) := by
              have h1 : 2 * (n : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith
              exact mul_le_mul h1 hM_le hM_nn (by positivity)
        _ = 642 * ((n : ℝ) + 1) ^ 2 / (ε ^ 6 * δ) := by ring
        _ ≤ 642 * ((n : ℝ) + 1) ^ 2 / (ε ^ 8 * δ) := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right hε6_ge (le_of_lt hδ)
    have hterm2 :
        (Mfin : ℝ) ≤ 49 * ((n : ℝ) + 1) ^ 2 / (ε ^ 8 * δ) := by
      have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      calc
        (Mfin : ℝ)
            ≤ 49 / (ε ^ 4 * δ) := hMfin_le
        _ ≤ 49 * ((n : ℝ) + 1) ^ 2 / (ε ^ 4 * δ) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              linarith
        _ ≤ 49 * ((n : ℝ) + 1) ^ 2 / (ε ^ 8 * δ) := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right hε4_ge (le_of_lt hδ)
    have hpos_rhs : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 / (ε ^ 8 * δ) := by positivity
    calc
      2 * (n : ℝ) * (M : ℝ) + (Mfin : ℝ)
          ≤ 642 * ((n : ℝ) + 1) ^ 2 / (ε ^ 8 * δ) +
              49 * ((n : ℝ) + 1) ^ 2 / (ε ^ 8 * δ) := add_le_add hterm1 hterm2
      _ = 691 * (((n : ℝ) + 1) ^ 2 / (ε ^ 8 * δ)) := by ring
      _ ≤ (1000 : ℝ) * (((n : ℝ) + 1) ^ 2 / (ε ^ 8 * δ)) := by linarith
  · intro f
    refine ⟨learnerAlg_depth K ε f, ?_⟩
    set Ω := LearnerSpace n M Mfin
    set goodSet : Finset Ω := Finset.univ.filter (fun ω : Ω =>
      ∀ (S : Input n) (b : Bool),
        err (((learnerAlg K ε ω).run f).eval) f ≤ err (parityFunc S b) f + ε)
    set badAllSet : Finset Ω :=
      (Finset.univ.biUnion (fun k : Fin n =>
        Finset.univ.filter (fun ω : Ω => badStep K ε f k ω.1))) ∪
      Finset.univ.filter (fun ω : Ω => badFin K ε f ω)
    have hcover : Finset.univ ⊆ goodSet ∪ badAllSet := by
      intro ω _
      by_cases hb : ω ∈ badAllSet
      · exact Finset.mem_union_right _ hb
      · apply Finset.mem_union_left
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ ω, ?_⟩
        have hgl : ∀ k : Fin n, ¬ badStep K ε f k ω.1 := by
          intro k hbk
          apply hb
          apply Finset.mem_union_left
          exact Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hbk⟩⟩
        have hfin : ¬ badFin K ε f ω := by
          intro hbf
          apply hb
          apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hbf⟩
        exact good_event_accuracy hε hK_ge f ω hgl hfin
    have hcard_cover :
        (Fintype.card Ω : ℝ) ≤ (goodSet.card : ℝ) + (badAllSet.card : ℝ) := by
      have hnat : Fintype.card Ω ≤ goodSet.card + badAllSet.card :=
        (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
      exact_mod_cast hnat
    have hstep_rate :
        (2 * (K : ℝ)) / ((M : ℝ) * (ε ^ 2 / 4) ^ 2) ≤ δ / (2 * ((n : ℝ) + 1)) := by
      have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have h1 :
          (2 * (K : ℝ)) / ((M : ℝ) * (ε ^ 2 / 4) ^ 2) =
            32 * (K : ℝ) / ((M : ℝ) * ε ^ 4) := by ring
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      have hKmul : 32 * (K : ℝ) * (2 * ((n : ℝ) + 1)) ≤ 320 * ((n : ℝ) + 1) / ε ^ 2 := by
        calc
          32 * (K : ℝ) * (2 * ((n : ℝ) + 1))
              ≤ 32 * (5 / ε ^ 2) * (2 * ((n : ℝ) + 1)) := by
                have hpos : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by positivity
                nlinarith
          _ = 320 * ((n : ℝ) + 1) / ε ^ 2 := by ring
      have hMmul : 320 * ((n : ℝ) + 1) / ε ^ 2 ≤ δ * ((M : ℝ) * ε ^ 4) := by
        have hε6δ : (0 : ℝ) < ε ^ 6 * δ := by positivity
        have htmp := (div_le_iff₀ hε6δ).mp hM_ge
        have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
        rw [div_le_iff₀ hε2]
        have hEq : δ * ((M : ℝ) * ε ^ 4) * ε ^ 2 = (M : ℝ) * (ε ^ 6 * δ) := by ring
        linarith
      exact hKmul.trans hMmul
    have hfin_rate :
        ((K : ℝ) + 1) / ((Mfin : ℝ) * (ε / 2) ^ 2) ≤ δ / 2 := by
      have hMfin_posR : (0 : ℝ) < (Mfin : ℝ) := by exact_mod_cast hMfin_pos
      have h1 :
          ((K : ℝ) + 1) / ((Mfin : ℝ) * (ε / 2) ^ 2) =
            4 * ((K : ℝ) + 1) / ((Mfin : ℝ) * ε ^ 2) := by ring
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      have hKmul : 4 * ((K : ℝ) + 1) * 2 ≤ 48 / ε ^ 2 := by
        calc
          4 * ((K : ℝ) + 1) * 2 ≤ 4 * (6 / ε ^ 2) * 2 := by linarith
          _ = 48 / ε ^ 2 := by ring
      have hMmul : 48 / ε ^ 2 ≤ δ * ((Mfin : ℝ) * ε ^ 2) := by
        have hε4δ : (0 : ℝ) < ε ^ 4 * δ := by positivity
        have htmp := (div_le_iff₀ hε4δ).mp hMfin_ge
        have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
        rw [div_le_iff₀ hε2]
        have hEq : δ * ((Mfin : ℝ) * ε ^ 2) * ε ^ 2 = (Mfin : ℝ) * (ε ^ 4 * δ) := by ring
        linarith
      exact hKmul.trans hMmul
    have hstep_lift :
        ∀ k : Fin n,
          ((Finset.univ.filter (fun ω : Ω => badStep K ε f k ω.1)).card : ℝ) ≤
            (Fintype.card Ω : ℝ) * (δ / (2 * ((n : ℝ) + 1))) := by
      intro k
      have hprod :
          Finset.univ.filter (fun ω : Ω => badStep K ε f k ω.1) =
            (Finset.univ.filter (fun gl : GLSample n M => badStep K ε f k gl)) ×ˢ
              (Finset.univ : Finset (FinSample n Mfin)) := by
        ext ⟨gl, fin⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
        simp
      rw [hprod, Finset.card_product, Finset.card_univ, Nat.cast_mul]
      have hb := badStep_card_le hM_pos K hε f k
      have hΩcard :
          (Fintype.card Ω : ℝ) =
            (Fintype.card (GLSample n M) : ℝ) * (Fintype.card (FinSample n Mfin) : ℝ) := by
        simp [Ω, Fintype.card_prod]
      rw [hΩcard]
      calc
        ((Finset.univ.filter (fun gl : GLSample n M => badStep K ε f k gl)).card : ℝ) *
            (Fintype.card (FinSample n Mfin) : ℝ)
            ≤ ((Fintype.card (GLSample n M) : ℝ) *
                ((2 * (K : ℝ)) / ((M : ℝ) * (ε ^ 2 / 4) ^ 2))) *
              (Fintype.card (FinSample n Mfin) : ℝ) :=
              mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
        _ = (Fintype.card (GLSample n M) : ℝ) * (Fintype.card (FinSample n Mfin) : ℝ) *
              ((2 * (K : ℝ)) / ((M : ℝ) * (ε ^ 2 / 4) ^ 2)) := by ring
        _ ≤ (Fintype.card (GLSample n M) : ℝ) * (Fintype.card (FinSample n Mfin) : ℝ) *
              (δ / (2 * ((n : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hstep_rate (by positivity)
    have hbad_le : (badAllSet.card : ℝ) ≤ (Fintype.card Ω : ℝ) * δ := by
      have hunion :
          (badAllSet.card : ℝ) ≤
            (∑ k : Fin n,
              ((Finset.univ.filter (fun ω : Ω => badStep K ε f k ω.1)).card : ℝ)) +
            ((Finset.univ.filter (fun ω : Ω => badFin K ε f ω)).card : ℝ) := by
        have hnat :
            badAllSet.card ≤
              (∑ k : Fin n,
                (Finset.univ.filter (fun ω : Ω => badStep K ε f k ω.1)).card) +
              (Finset.univ.filter (fun ω : Ω => badFin K ε f ω)).card :=
          (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right Finset.card_biUnion_le _)
        exact_mod_cast hnat
      have hsum_steps :
          ∑ k : Fin n,
            ((Finset.univ.filter (fun ω : Ω => badStep K ε f k ω.1)).card : ℝ) ≤
            (Fintype.card Ω : ℝ) * (δ / 2) := by
        calc
          ∑ k : Fin n,
              ((Finset.univ.filter (fun ω : Ω => badStep K ε f k ω.1)).card : ℝ)
              ≤ ∑ _k : Fin n, ((Fintype.card Ω : ℝ) * (δ / (2 * ((n : ℝ) + 1)))) :=
                Finset.sum_le_sum (fun k _ => hstep_lift k)
          _ = (Fintype.card Ω : ℝ) * ((n : ℝ) * δ / (2 * ((n : ℝ) + 1))) := by
                simp; ring
          _ ≤ (Fintype.card Ω : ℝ) * (δ / 2) := by
                apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
      have hfin_bound :
          ((Finset.univ.filter (fun ω : Ω => badFin K ε f ω)).card : ℝ) ≤
            (Fintype.card Ω : ℝ) * (δ / 2) :=
        (badFin_card_le hMfin_pos K hε f).trans
          (mul_le_mul_of_nonneg_left hfin_rate (Nat.cast_nonneg _))
      linarith
    have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Ω)
    rw [le_div_iff₀ hΩpos]
    linarith

end

end OMA.P_g_agnostic_mq_learning_acc0

theorem OMA.solution : type_of% @OMA.S_g_agnostic_mq_learning_acc0.main :=
  OMA.P_g_agnostic_mq_learning_acc0.main_proof
