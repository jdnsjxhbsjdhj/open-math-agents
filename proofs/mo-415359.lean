import OMAStatements.S_mo_415359
import Mathlib

namespace OMA
open List Function

def BB : ℕ := 2 ^ 58

def mask (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => if d = w then BB ^ (2 ^ w) - 1 else mask w d * (1 + BB ^ (2 ^ d))

def mulx (m w N : ℕ) : ℕ := (N &&& mask w m) <<< (58 * 2 ^ w)

def mulx' (m w N : ℕ) : ℕ := if w < m then mulx m w N else N

def sumNE : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: b :: l => a + sumNE (b :: l)

def stepL (adj : ℕ → ℕ → Bool) (n : ℕ) (st : List ℕ) : List ℕ :=
  (range n).map fun w =>
    mulx' (n - 1) w
      (sumNE (((range n).filter (fun v => adj w v)).map fun v => st.getD v 0))

def initL (n : ℕ) : List ℕ := (range n).map fun w => mulx' (n - 1) w 1

def countL (adj : ℕ → ℕ → Bool) (n : ℕ) : ℕ :=
  (((stepL adj n)^[n - 1] (initL n)).map
    fun N => N / BB ^ (2 ^ (n - 1) - 1)).sum

def adjP (v w : ℕ) : Bool := Nat.testBit 199410 ((w + 19 - v) % 19)

def adjC (v w : ℕ) : Bool := Nat.testBit 1022 ((w + 19 - v) % 19)

theorem BB_eq : BB = 2 ^ 58 := rfl

theorem BB_pow (d : ℕ) : BB ^ (2 ^ d) = 2 ^ (58 * 2 ^ d) := by
  rw [BB_eq, ← pow_mul]

theorem BB_pow_succ (d : ℕ) :
    BB ^ (2 ^ (d + 1)) = BB ^ (2 ^ d) * BB ^ (2 ^ d) := by
  rw [pow_succ, pow_mul, sq]

theorem BB_pow_pos (d : ℕ) : 0 < BB ^ (2 ^ d) := by
  rw [BB_eq]; positivity

def packA : ℕ → ((ℕ → Bool) → ℕ) → (ℕ → Bool) → ℕ
  | 0, g, b => g b
  | d + 1, g, b => packA d g (update b d false) +
      BB ^ (2 ^ d) * packA d g (update b d true)

def X (w : ℕ) (g : (ℕ → Bool) → ℕ) : (ℕ → Bool) → ℕ :=
  fun c => if c w then g (update c w false) else 0

theorem packA_zero (d : ℕ) : ∀ b, packA d (fun _ => 0) b = 0 := by
  induction d with
  | zero => intro b; rfl
  | succ d ih => intro b; simp [packA, ih]

theorem packA_add (d : ℕ) (g h : (ℕ → Bool) → ℕ) :
    ∀ b, packA d (fun c => g c + h c) b = packA d g b + packA d h b := by
  induction d with
  | zero => intro b; rfl
  | succ d ih => intro b; simp only [packA, ih]; ring

theorem packA_sum (d : ℕ) (L : List ℕ) (f : ℕ → (ℕ → Bool) → ℕ) (b : ℕ → Bool) :
    packA d (fun c => (L.map fun v => f v c).sum) b =
      (L.map fun v => packA d (f v) b).sum := by
  induction L with
  | nil => simp [packA_zero]
  | cons a L ih =>
    simp only [map_cons, sum_cons]
    rw [packA_add, ih]

theorem packA_ite (d : ℕ) (p : Bool) (g : (ℕ → Bool) → ℕ) (b : ℕ → Bool) :
    packA d (fun c => if p then g c else 0) b = if p then packA d g b else 0 := by
  cases p <;> simp [packA_zero]

theorem packA_congr (d : ℕ) (g h : (ℕ → Bool) → ℕ) :
    ∀ b, (∀ c, (∀ i, d ≤ i → c i = b i) → g c = h c) →
      packA d g b = packA d h b := by
  induction d with
  | zero => intro b H; exact H b (fun _ _ => rfl)
  | succ d ih =>
    intro b H
    simp only [packA]
    have e0 := ih (update b d false) (by
      intro c hc
      apply H
      intro i hi
      rw [hc i (by omega), update_of_ne (by omega)])
    have e1 := ih (update b d true) (by
      intro c hc
      apply H
      intro i hi
      rw [hc i (by omega), update_of_ne (by omega)])
    rw [e0, e1]

theorem packA_lt (d : ℕ) (g : (ℕ → Bool) → ℕ) (hg : ∀ c, g c < BB) :
    ∀ b, packA d g b < BB ^ (2 ^ d) := by
  induction d with
  | zero => intro b; simpa [packA] using hg b
  | succ d ih =>
    intro b
    have h1 := ih (update b d false)
    have h2 := ih (update b d true)
    rw [BB_pow_succ]
    simp only [packA]
    calc packA d g (update b d false) +
          BB ^ (2 ^ d) * packA d g (update b d true)
        < BB ^ (2 ^ d) + BB ^ (2 ^ d) * packA d g (update b d true) :=
          Nat.add_lt_add_right h1 _
      _ = BB ^ (2 ^ d) * (packA d g (update b d true) + 1) := by ring
      _ ≤ BB ^ (2 ^ d) * BB ^ (2 ^ d) := Nat.mul_le_mul_left _ h2

theorem mask_lt (w d : ℕ) : mask w d < BB ^ (2 ^ d) := by
  induction d with
  | zero => exact BB_pow_pos 0
  | succ d ih =>
    rw [BB_pow_succ]
    simp only [mask]
    have hpos := BB_pow_pos d
    split_ifs with h
    · calc BB ^ (2 ^ w) - 1 < BB ^ (2 ^ d) := by subst h; omega
        _ ≤ BB ^ (2 ^ d) * BB ^ (2 ^ d) := Nat.le_mul_of_pos_left _ hpos
    · nlinarith [ih, hpos]

theorem land_split (K a b c e : ℕ) (ha : a < 2 ^ K) (hc : c < 2 ^ K) :
    (a + 2 ^ K * b) &&& (c + 2 ^ K * e) = (a &&& c) + 2 ^ K * (b &&& e) := by
  have hac : a &&& c < 2 ^ K := Nat.and_lt_two_pow a hc
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.add_comm a, Nat.add_comm c, Nat.add_comm (a &&& c),
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ hac]
  split_ifs <;> simp [Nat.testBit_and]


theorem restrict_false (g : (ℕ → Bool) → ℕ) (d : ℕ) (b : ℕ → Bool) :
    packA d (fun c => if c d then 0 else g c) (update b d false) =
      packA d g (update b d false) := by
  apply packA_congr
  intro c hc
  have h : c d = false := by rw [hc d le_rfl]; simp
  simp [h]

theorem restrict_true (g : (ℕ → Bool) → ℕ) (d : ℕ) (b : ℕ → Bool) :
    packA d (fun c => if c d then 0 else g c) (update b d true) = 0 := by
  rw [packA_congr d _ (fun _ => 0), packA_zero]
  intro c hc
  have h : c d = true := by rw [hc d le_rfl]; simp
  simp [h]

theorem packA_mask (w : ℕ) (g : (ℕ → Bool) → ℕ) (hg : ∀ c, g c < BB) (d : ℕ) :
    w < d → ∀ b, packA d g b &&& mask w d =
      packA d (fun c => if c w then 0 else g c) b := by
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro hw b
    have hlo := packA_lt d g hg (update b d false)
    simp only [packA, mask]
    by_cases hdw : d = w
    · subst hdw
      rw [if_pos rfl, restrict_false, restrict_true, BB_pow,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mul_zero, Nat.add_zero,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      rw [← BB_pow]; exact hlo
    · rw [if_neg hdw]
      have hw' : w < d := by omega
      have hm := mask_lt w d
      rw [← ih hw' (update b d false), ← ih hw' (update b d true)]
      rw [BB_pow] at hlo hm ⊢
      rw [show mask w d * (1 + 2 ^ (58 * 2 ^ d)) =
        mask w d + 2 ^ (58 * 2 ^ d) * mask w d by ring]
      exact land_split _ _ _ _ _ hlo hm

theorem packA_update (g : (ℕ → Bool) → ℕ) (w : ℕ) (x : Bool) (d : ℕ) :
    d ≤ w → ∀ b, packA d (fun c => g (update c w x)) b =
      packA d g (update b w x) := by
  induction d with
  | zero => intro _ b; rfl
  | succ d ih =>
    intro hw b
    have hne : d ≠ w := by omega
    simp only [packA]
    rw [ih (by omega), ih (by omega), update_comm hne false x b,
      update_comm hne true x b]

theorem packA_shift (w : ℕ) (g : (ℕ → Bool) → ℕ) (d : ℕ) :
    w < d → ∀ b, packA d (fun c => if c w then 0 else g c) b * BB ^ (2 ^ w) =
      packA d (X w g) b := by
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro hw b
    simp only [packA]
    by_cases hdw : d = w
    · subst hdw
      have f0 : packA d (X d g) (update b d false) = 0 := by
        rw [packA_congr d _ (fun _ => 0), packA_zero]
        intro c hc
        have h : c d = false := by rw [hc d le_rfl]; simp
        simp [X, h]
      have f1 : packA d (X d g) (update b d true) =
          packA d g (update b d false) := by
        rw [packA_congr d _ (fun c => g (update c d false)),
          packA_update g d false d le_rfl, update_idem]
        intro c hc
        have h : c d = true := by rw [hc d le_rfl]; simp
        simp [X, h]
      rw [restrict_false, restrict_true, f0, f1]; ring
    · have hw' : w < d := by omega
      rw [← ih hw' (update b d false), ← ih hw' (update b d true)]
      ring

theorem packA_top (g : (ℕ → Bool) → ℕ) (hg : ∀ c, g c < BB) (d : ℕ) :
    ∀ b, packA d g b / BB ^ (2 ^ d - 1) =
      g (fun i => if i < d then true else b i) := by
  induction d with
  | zero => intro b; simp [packA]
  | succ d ih =>
    intro b
    have hlo := packA_lt d g hg (update b d false)
    have hpos := BB_pow_pos d
    have he : BB ^ (2 ^ (d + 1) - 1) = BB ^ (2 ^ d) * BB ^ (2 ^ d - 1) := by
      rw [← pow_add]; congr 1
      have : 0 < 2 ^ d := by positivity
      rw [pow_succ]; omega
    simp only [packA]
    rw [he, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo,
      Nat.zero_add, ih]
    congr 1
    funext i
    by_cases h1 : i < d
    · simp [h1, Nat.lt_succ_of_lt h1]
    · by_cases h2 : i = d
      · subst h2; simp
      · have h3 : ¬ i < d + 1 := by omega
        simp [h1, h3, update_of_ne h2]

theorem mulx_packA (n w : ℕ) (hw : w < n) (g : (ℕ → Bool) → ℕ)
    (hg : ∀ c, g c < BB) (b : ℕ → Bool) :
    mulx n w (packA n g b) = packA n (X w g) b := by
  unfold mulx
  rw [Nat.shiftLeft_eq, ← BB_pow, packA_mask w g hg n hw b, packA_shift w g n hw b]

def X' (m w : ℕ) (g : (ℕ → Bool) → ℕ) : (ℕ → Bool) → ℕ :=
  if w < m then X w g else g

def ebase (m : ℕ) : (ℕ → Bool) → ℕ :=
  fun c => if ∀ i < m, c i = false then 1 else 0

theorem packA_ebase (m d : ℕ) : d ≤ m → ∀ b, packA d (ebase m) b =
    if (∀ i, d ≤ i → i < m → b i = false) then 1 else 0 := by
  induction d with
  | zero =>
    intro _ b
    simp [packA, ebase]
  | succ d ih =>
    intro hd b
    have hd' : d ≤ m := by omega
    simp only [packA]
    rw [ih hd' (update b d false), ih hd' (update b d true)]
    have h2 : ¬ (∀ i, d ≤ i → i < m → update b d true i = false) := by
      intro h
      have h3 := h d le_rfl (by omega)
      simp at h3
    rw [if_neg h2, Nat.mul_zero, Nat.add_zero]
    have h1 : (∀ i, d ≤ i → i < m → update b d false i = false) ↔
        (∀ i, d + 1 ≤ i → i < m → b i = false) := by
      constructor
      · intro h i hi him
        have h3 := h i (by omega) him
        rwa [update_of_ne (by omega)] at h3
      · intro h i hi him
        by_cases hid : i = d
        · subst hid; simp
        · rw [update_of_ne hid]
          exact h i (by omega) him
    by_cases h3 : (∀ i, d + 1 ≤ i → i < m → b i = false)
    · rw [if_pos h3, if_pos (h1.mpr h3)]
    · rw [if_neg h3, if_neg (fun h => h3 (h1.mp h))]

theorem ebase_le (m : ℕ) (c : ℕ → Bool) : ebase m c ≤ 1 := by
  unfold ebase
  split_ifs <;> omega

theorem mulx'_packA (m w : ℕ) (g : (ℕ → Bool) → ℕ) (hg : ∀ c, g c < BB)
    (b : ℕ → Bool) :
    mulx' m w (packA m g b) = packA m (X' m w g) b := by
  unfold mulx' X'
  split_ifs with h
  · exact mulx_packA m w h g hg b
  · rfl

theorem X_le (w : ℕ) (g : (ℕ → Bool) → ℕ) (bd : ℕ) (hg : ∀ c, g c ≤ bd) (c : ℕ → Bool) :
    X w g c ≤ bd := by
  unfold X
  split_ifs
  · exact hg _
  · exact Nat.zero_le _

theorem X'_le (m w : ℕ) (g : (ℕ → Bool) → ℕ) (bd : ℕ) (hg : ∀ c, g c ≤ bd)
    (c : ℕ → Bool) : X' m w g c ≤ bd := by
  unfold X'
  split_ifs
  · exact X_le w g bd hg c
  · exact hg c

theorem sum_zero {α : Type} (L : List α) : (L.map fun _ => (0 : ℕ)).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem X'_sum {α : Type} (m w : ℕ) (L : List α) (f : α → (ℕ → Bool) → ℕ)
    (c : ℕ → Bool) :
    X' m w (fun c => (L.map fun v => f v c).sum) c =
      (L.map fun v => X' m w (f v) c).sum := by
  unfold X'
  split_ifs with h
  · unfold X
    by_cases hc : c w = true
    · simp [hc]
    · simp [hc, sum_zero]
  · rfl

theorem sum_le_len {α : Type} (L : List α) (f : α → ℕ) (bd : ℕ)
    (hf : ∀ v ∈ L, f v ≤ bd) : (L.map f).sum ≤ L.length * bd := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [map_cons, sum_cons, length_cons]
    have h1 := hf a (mem_cons.mpr (Or.inl rfl))
    have h2 := ih (fun v hv => hf v (mem_cons_of_mem _ hv))
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem sumNE_eq : ∀ l : List ℕ, sumNE l = l.sum
  | [] => rfl
  | [a] => by simp [sumNE]
  | a :: b :: l => by
    rw [sumNE, sumNE_eq (b :: l)]
    simp [sum_cons]

def G (adj : ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → (ℕ → Bool) → ℕ
  | 0, w => X' (n - 1) w (ebase (n - 1))
  | k + 1, w => X' (n - 1) w (fun c =>
      (((range n).filter (fun v => adj w v)).map fun v => G adj n k v c).sum)

def Nf (adj : ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, w => mulx' (n - 1) w 1
  | k + 1, w => mulx' (n - 1) w
      (sumNE (((range n).filter (fun v => adj w v)).map fun v => Nf adj n k v))

theorem G_le (adj : ℕ → ℕ → Bool) (n D : ℕ)
    (hD : ∀ w, w < n → ((range n).filter (fun v => adj w v)).length ≤ D) (k : ℕ) :
    ∀ w, w < n → ∀ c, G adj n k w c ≤ D ^ k := by
  induction k with
  | zero =>
    intro w _ c
    simp only [G, pow_zero]
    exact X'_le _ w _ 1 (ebase_le _) c
  | succ k ih =>
    intro w hw c
    simp only [G]
    apply X'_le
    intro c'
    calc (((range n).filter (fun v => adj w v)).map fun v => G adj n k v c').sum
        ≤ ((range n).filter (fun v => adj w v)).length * D ^ k :=
          sum_le_len _ _ _ (fun v hv =>
            ih v (mem_range.mp (mem_filter.mp hv).1) c')
      _ ≤ D * D ^ k := Nat.mul_le_mul_right _ (hD w hw)
      _ = D ^ (k + 1) := by ring

theorem Nf_eq (adj : ℕ → ℕ → Bool) (n D : ℕ) (hD1 : 1 ≤ D)
    (hD : ∀ w, w < n → ((range n).filter (fun v => adj w v)).length ≤ D)
    (hB : D ^ (n - 1) < BB) (k : ℕ) :
    k < n → ∀ w, w < n →
      Nf adj n k w = packA (n - 1) (G adj n k w) (fun _ => false) := by
  induction k with
  | zero =>
    intro _ w _
    simp only [Nf, G]
    have e1 : packA (n - 1) (ebase (n - 1)) (fun _ => false) = 1 := by
      rw [packA_ebase (n - 1) (n - 1) le_rfl, if_pos (fun _ _ _ => rfl)]
    have h1 : (1 : ℕ) < BB := by rw [BB_eq]; norm_num
    have e2 := mulx'_packA (n - 1) w (ebase (n - 1))
      (fun c => lt_of_le_of_lt (ebase_le _ c) h1) (fun _ => false)
    rw [e1] at e2
    exact e2
  | succ k ih =>
    intro hk w hw
    have hk' : k < n := by omega
    simp only [Nf, G]
    rw [sumNE_eq]
    have e : (((range n).filter (fun v => adj w v)).map fun v => Nf adj n k v) =
        (((range n).filter (fun v => adj w v)).map fun v =>
          packA (n - 1) (G adj n k v) (fun _ => false)) := by
      apply map_congr_left
      intro v hv
      exact ih hk' v (mem_range.mp (mem_filter.mp hv).1)
    rw [e, ← packA_sum (n - 1) _ (fun v => G adj n k v)]
    apply mulx'_packA
    intro c
    calc (((range n).filter (fun v => adj w v)).map fun v => G adj n k v c).sum
        ≤ ((range n).filter (fun v => adj w v)).length * D ^ k :=
          sum_le_len _ _ _ (fun v hv =>
            G_le adj n D hD k v (mem_range.mp (mem_filter.mp hv).1) c)
      _ ≤ D * D ^ k := Nat.mul_le_mul_right _ (hD w hw)
      _ = D ^ (k + 1) := by ring
      _ ≤ D ^ (n - 1) := Nat.pow_le_pow_right hD1 (by omega)
      _ < BB := hB

theorem getD_map_range (n : ℕ) (f : ℕ → ℕ) (v : ℕ) (hv : v < n) :
    ((range n).map f).getD v 0 = f v := by
  rw [getD_eq_getElem _ _ (by simp [hv])]
  simp

theorem iter_eq (adj : ℕ → ℕ → Bool) (n : ℕ) (k : ℕ) :
    (stepL adj n)^[k] (initL n) = (range n).map (Nf adj n k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    unfold stepL
    apply map_congr_left
    intro w _
    simp only [Nf]
    have e : (((range n).filter (fun v => adj w v)).map fun v =>
          ((range n).map (Nf adj n k)).getD v 0) =
        (((range n).filter (fun v => adj w v)).map fun v => Nf adj n k v) := by
      apply map_congr_left
      intro v hv
      rw [getD_map_range n _ v (mem_range.mp (mem_filter.mp hv).1)]
    rw [e]

theorem countL_eq (adj : ℕ → ℕ → Bool) (n D : ℕ) (hn : 1 ≤ n) (hD1 : 1 ≤ D)
    (hD : ∀ w, w < n → ((range n).filter (fun v => adj w v)).length ≤ D)
    (hB : D ^ (n - 1) < BB) :
    countL adj n = ((range n).map fun w =>
      G adj n (n - 1) w (fun i => if i < n - 1 then true else false)).sum := by
  unfold countL
  rw [iter_eq, map_map]
  apply congrArg sum
  apply map_congr_left
  intro w hw
  have hw' := mem_range.mp hw
  show Nf adj n (n - 1) w / BB ^ (2 ^ (n - 1) - 1) = _
  rw [Nf_eq adj n D hD1 hD hB (n - 1) (by omega) w hw', packA_top]
  intro c
  exact lt_of_le_of_lt (G_le adj n D hD (n - 1) w hw' c) hB

def walks (adj : ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, w => [[w]]
  | k + 1, w => ((range n).filter (fun v => adj w v)).flatMap
      (fun v => (walks adj n k v).map (fun l => w :: l))

theorem sum_flatMap {α β : Type} (L : List α) (f : α → List β) (g : β → ℕ) :
    ((L.flatMap f).map g).sum = (L.map (fun v => ((f v).map g).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [flatMap_cons, ih]

theorem length_filter_eq_sum {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length = (L.map (fun l => if p l then 1 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases hp : p a = true
    · simp [filter_cons, hp, ih]; omega
    · simp [filter_cons, hp, ih]

theorem mem_walks (adj : ℕ → ℕ → Bool) (n : ℕ) (k : ℕ) :
    ∀ w l, l ∈ walks adj n k w ↔
      (l.length = k + 1 ∧ l.getD 0 0 = w ∧
        ∀ i, i + 1 < l.length →
          (adj (l.getD i 0) (l.getD (i + 1) 0) = true ∧ l.getD (i + 1) 0 < n)) := by
  induction k with
  | zero =>
    intro w l
    simp only [walks, mem_singleton]
    constructor
    · rintro rfl
      refine ⟨rfl, rfl, ?_⟩
      intro i hi
      simp at hi
    · rintro ⟨hlen, h0, _⟩
      rcases l with _ | ⟨a, l⟩
      · simp at hlen
      · have hl : l = [] := by simpa using hlen
        subst hl
        simp at h0
        rw [h0]
  | succ k ih =>
    intro w l
    simp only [walks, mem_flatMap, mem_filter, mem_range, mem_map]
    constructor
    · rintro ⟨v, ⟨hv, hadj⟩, l', hl', rfl⟩
      obtain ⟨hlen, h0, hch⟩ := (ih v l').mp hl'
      refine ⟨by simp [hlen], rfl, ?_⟩
      intro i hi
      cases i with
      | zero =>
        simp only [getD_cons_zero, getD_cons_succ]
        rw [h0]
        exact ⟨hadj, hv⟩
      | succ j =>
        simp only [getD_cons_succ]
        apply hch
        simp at hi
        omega
    · rintro ⟨hlen, h0, hch⟩
      rcases l with _ | ⟨a, l'⟩
      · simp at hlen
      · simp only [getD_cons_zero] at h0
        subst h0
        have hlen' : l'.length = k + 1 := by simpa using hlen
        have h00 := hch 0 (by simp; omega)
        simp only [getD_cons_zero, getD_cons_succ] at h00
        refine ⟨l'.getD 0 0, ⟨h00.2, h00.1⟩, l', ?_, rfl⟩
        rw [ih]
        refine ⟨hlen', rfl, ?_⟩
        intro i hi
        have h2 := hch (i + 1) (by simp; omega)
        simpa only [getD_cons_succ] using h2


def Phi (m : ℕ) : List ℕ → (ℕ → Bool) → ℕ
  | [] => ebase m
  | w :: l => X' m w (Phi m l)

theorem G_eq_walks (adj : ℕ → ℕ → Bool) (n : ℕ) (k : ℕ) :
    ∀ w c, G adj n k w c =
      ((walks adj n k w).map (fun l => Phi (n - 1) l c)).sum := by
  induction k with
  | zero => intro w c; simp [G, walks, Phi]
  | succ k ih =>
    intro w c
    simp only [G, walks]
    rw [sum_flatMap, X'_sum]
    apply congrArg sum
    apply map_congr_left
    intro v _
    have e : G adj n k v =
        fun c => ((walks adj n k v).map (fun l => Phi (n - 1) l c)).sum :=
      funext (ih v)
    rw [e, X'_sum, map_map]
    rfl

theorem Phi_eq (m : ℕ) (l : List ℕ) :
    ∀ c, Phi m l c =
      if ((l.filter (fun x => decide (x < m))).Nodup ∧ (∀ x ∈ l, x < m → c x = true) ∧
        (∀ i, i < m → c i = true → i ∈ l)) then 1 else 0 := by
  induction l with
  | nil =>
    intro c
    simp only [Phi, ebase]
    by_cases h : ∀ i < m, c i = false
    · have h2 : ((([] : List ℕ).filter (fun x => decide (x < m))).Nodup ∧
          (∀ x ∈ ([] : List ℕ), x < m → c x = true) ∧
          (∀ i, i < m → c i = true → i ∈ ([] : List ℕ))) := by
        refine ⟨by simp, by simp, ?_⟩
        intro i hi hci
        rw [h i hi] at hci
        exact absurd hci (by simp)
      rw [if_pos h, if_pos h2]
    · have h2 : ¬ ((([] : List ℕ).filter (fun x => decide (x < m))).Nodup ∧
          (∀ x ∈ ([] : List ℕ), x < m → c x = true) ∧
          (∀ i, i < m → c i = true → i ∈ ([] : List ℕ))) := by
        rintro ⟨_, _, h3⟩
        apply h
        intro i hi
        by_contra hc
        have hci : c i = true := by simpa using hc
        exact absurd (h3 i hi hci) (by simp)
      rw [if_neg h, if_neg h2]
  | cons w l ih =>
    intro c
    by_cases hw : w < m
    · have hf : (w :: l).filter (fun x => decide (x < m)) =
          w :: l.filter (fun x => decide (x < m)) := by
        simp [filter_cons, hw]
      have key : (c w = true ∧ ((l.filter (fun x => decide (x < m))).Nodup ∧
            (∀ x ∈ l, x < m → update c w false x = true) ∧
            (∀ i, i < m → update c w false i = true → i ∈ l))) ↔
          (((w :: l).filter (fun x => decide (x < m))).Nodup ∧
            (∀ x ∈ w :: l, x < m → c x = true) ∧
            (∀ i, i < m → c i = true → i ∈ w :: l)) := by
        rw [hf]
        constructor
        · rintro ⟨hcw, hn, hx, hcov⟩
          have hwl : w ∉ l := fun h => by simpa using hx w h hw
          refine ⟨nodup_cons.mpr ⟨fun h => hwl (mem_filter.mp h).1, hn⟩, ?_, ?_⟩
          · intro x hxm hxlt
            rcases mem_cons.mp hxm with rfl | hxl
            · exact hcw
            · have hne : x ≠ w := fun h => hwl (h ▸ hxl)
              have h2 := hx x hxl hxlt
              rwa [update_of_ne hne] at h2
          · intro i hi hci
            by_cases hiw : i = w
            · exact mem_cons.mpr (Or.inl hiw)
            · have h2 : update c w false i = true := by
                rw [update_of_ne hiw]; exact hci
              exact mem_cons_of_mem _ (hcov i hi h2)
        · rintro ⟨hn, hx, hcov⟩
          obtain ⟨hwl, hn'⟩ := nodup_cons.mp hn
          refine ⟨hx w (mem_cons.mpr (Or.inl rfl)) hw, hn', ?_, ?_⟩
          · intro x hxl hxlt
            have hne : x ≠ w := fun h =>
              hwl (mem_filter.mpr ⟨h ▸ hxl, by simpa using hw⟩)
            rw [update_of_ne hne]
            exact hx x (mem_cons_of_mem _ hxl) hxlt
          · intro i hi hci
            have hiw : i ≠ w := by
              intro h
              subst h
              simp at hci
            rw [update_of_ne hiw] at hci
            rcases mem_cons.mp (hcov i hi hci) with h | h
            · exact absurd h hiw
            · exact h
      have hstep : Phi m (w :: l) c =
          if c w = true then Phi m l (update c w false) else 0 := by
        simp [Phi, X', X, hw]
      rw [hstep, ih]
      by_cases h : (((w :: l).filter (fun x => decide (x < m))).Nodup ∧
            (∀ x ∈ w :: l, x < m → c x = true) ∧ (∀ i, i < m → c i = true → i ∈ w :: l))
      · obtain ⟨h1, h2⟩ := key.mpr h
        rw [if_pos h, if_pos h1, if_pos h2]
      · rw [if_neg h]
        by_cases h1 : c w = true
        · rw [if_pos h1, if_neg (fun h2 => h (key.mp ⟨h1, h2⟩))]
        · rw [if_neg h1]
    · have hstep : Phi m (w :: l) c = Phi m l c := by
        simp [Phi, X', hw]
      have hf : (w :: l).filter (fun x => decide (x < m)) =
          l.filter (fun x => decide (x < m)) := by
        simp [filter_cons, hw]
      rw [hstep, ih, hf]
      have key : ((l.filter (fun x => decide (x < m))).Nodup ∧
            (∀ x ∈ l, x < m → c x = true) ∧ (∀ i, i < m → c i = true → i ∈ l)) ↔
          ((l.filter (fun x => decide (x < m))).Nodup ∧
            (∀ x ∈ w :: l, x < m → c x = true) ∧
            (∀ i, i < m → c i = true → i ∈ w :: l)) := by
        constructor
        · rintro ⟨hn, hx, hcov⟩
          refine ⟨hn, ?_, fun i hi hci => mem_cons_of_mem _ (hcov i hi hci)⟩
          intro x hxm hxlt
          rcases mem_cons.mp hxm with rfl | hxl
          · exact absurd hxlt hw
          · exact hx x hxl hxlt
        · rintro ⟨hn, hx, hcov⟩
          refine ⟨hn, fun x hxl hxlt => hx x (mem_cons_of_mem _ hxl) hxlt, ?_⟩
          intro i hi hci
          rcases mem_cons.mp (hcov i hi hci) with h | h
          · exact absurd (h ▸ hi) hw
          · exact h
      by_cases h : ((l.filter (fun x => decide (x < m))).Nodup ∧
            (∀ x ∈ w :: l, x < m → c x = true) ∧ (∀ i, i < m → c i = true → i ∈ w :: l))
      · rw [if_pos h, if_pos (key.mpr h)]
      · rw [if_neg h, if_neg (fun h2 => h (key.mp h2))]

theorem nodup_iff (n : ℕ) (l : List ℕ) (hlen : l.length = n) (hlt : ∀ x ∈ l, x < n) :
    ((l.filter (fun x => decide (x < n - 1))).Nodup ∧
      (∀ x ∈ l, x < n - 1 → (if x < n - 1 then true else false) = true) ∧
      (∀ i, i < n - 1 → (if i < n - 1 then true else false) = true → i ∈ l)) ↔ l.Nodup := by
  constructor
  · rintro ⟨hnd, _, hcov⟩
    have hcov' : ∀ i, i < n - 1 → i ∈ l := fun i hi => hcov i hi (by simp [hi])
    have h1 : n - 1 ≤ (l.filter (fun x => decide (x < n - 1))).length := by
      have hsub : Finset.range (n - 1) ⊆
          (l.filter (fun x => decide (x < n - 1))).toFinset := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [mem_toFinset, mem_filter]
        exact ⟨hcov' i hi, by simpa using hi⟩
      calc n - 1 = (Finset.range (n - 1)).card := (Finset.card_range _).symm
        _ ≤ (l.filter (fun x => decide (x < n - 1))).toFinset.card :=
            Finset.card_le_card hsub
        _ ≤ (l.filter (fun x => decide (x < n - 1))).length := toFinset_card_le _
    have h2 := length_eq_length_filter_add (l := l) (fun x => decide (x < n - 1))
    have h3 : (l.filter (fun x => !decide (x < n - 1))).length ≤ 1 := by omega
    rw [nodup_iff_count_le_one]
    intro a
    by_cases ha : a < n - 1
    · have h4 := nodup_iff_count_le_one.mp hnd a
      rwa [count_filter (by simpa using ha)] at h4
    · calc l.count a = (l.filter (fun x => !decide (x < n - 1))).count a := by
            rw [count_filter (by simpa using ha)]
        _ ≤ (l.filter (fun x => !decide (x < n - 1))).length := count_le_length
        _ ≤ 1 := h3
  · intro hnd
    refine ⟨hnd.filter _, fun x _ hx => by simp [hx], ?_⟩
    intro i hi _
    have hsub : l.toFinset ⊆ Finset.range n := by
      intro x hx
      rw [mem_toFinset] at hx
      exact Finset.mem_range.mpr (hlt x hx)
    have hcard : (Finset.range n).card ≤ l.toFinset.card := by
      rw [Finset.card_range, toFinset_card_of_nodup hnd, hlen]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hmem : i ∈ l.toFinset := by
      rw [heq]
      exact Finset.mem_range.mpr (by omega)
    exact mem_toFinset.mp hmem

theorem walks_nodup (adj : ℕ → ℕ → Bool) (n : ℕ) (k : ℕ) :
    ∀ w, (walks adj n k w).Nodup := by
  induction k with
  | zero => intro w; simp [walks]
  | succ k ih =>
    intro w
    simp only [walks]
    rw [nodup_flatMap]
    constructor
    · intro v _
      exact (ih v).map (fun a b h => by simpa using h)
    · have hnd : ((range n).filter (fun v => adj w v)).Nodup :=
        (nodup_range (n := n)).filter _
      refine Pairwise.imp ?_ hnd
      intro a b hab l h1 h2
      rw [mem_map] at h1 h2
      obtain ⟨l1, hl1, rfl⟩ := h1
      obtain ⟨l2, hl2, he⟩ := h2
      have h3 : l2 = l1 := by simpa using he
      subst h3
      exact hab (((mem_walks adj n k a l2).mp hl1).2.1.symm.trans
        ((mem_walks adj n k b l2).mp hl2).2.1)

def Wall (adj : ℕ → ℕ → Bool) (n : ℕ) : List (List ℕ) :=
  (range n).flatMap (walks adj n (n - 1))

theorem mem_Wall (adj : ℕ → ℕ → Bool) (n : ℕ) (hn : 1 ≤ n) (l : List ℕ) :
    l ∈ Wall adj n ↔ (l.length = n ∧ l.getD 0 0 < n ∧
      ∀ i, i + 1 < l.length →
        (adj (l.getD i 0) (l.getD (i + 1) 0) = true ∧ l.getD (i + 1) 0 < n)) := by
  unfold Wall
  simp only [mem_flatMap, mem_range, mem_walks]
  have e : n - 1 + 1 = n := by omega
  rw [e]
  constructor
  · rintro ⟨w, hw, hlen, h0, hch⟩
    exact ⟨hlen, by rw [h0]; exact hw, hch⟩
  · rintro ⟨hlen, h0, hch⟩
    exact ⟨_, h0, hlen, rfl, hch⟩

theorem Wall_nodup (adj : ℕ → ℕ → Bool) (n : ℕ) : (Wall adj n).Nodup := by
  unfold Wall
  rw [nodup_flatMap]
  constructor
  · intro w _
    exact walks_nodup adj n _ w
  · refine Pairwise.imp ?_ (nodup_range (n := n))
    intro a b hab l h1 h2
    exact hab (((mem_walks adj n _ a l).mp h1).2.1.symm.trans
      ((mem_walks adj n _ b l).mp h2).2.1)

theorem card_eq (n : ℕ) (hn : 1 ≤ n) (T : Fin n → Fin n → Prop) (adj : ℕ → ℕ → Bool)
    (hT : ∀ x y : Fin n, T x y ↔ adj x y = true) :
    Nat.card {σ : Equiv.Perm (Fin n) //
        ∀ (k : ℕ) (h : k + 1 < n), T (σ ⟨k, by omega⟩) (σ ⟨k + 1, h⟩)} =
      ((Wall adj n).filter (fun l => decide l.Nodup)).length := by
  have hLnd : ((Wall adj n).filter (fun l => decide l.Nodup)).Nodup :=
    (Wall_nodup adj n).filter _
  have hmem : ∀ l, l ∈ (Wall adj n).filter (fun l => decide l.Nodup) ↔
      (l ∈ Wall adj n ∧ l.Nodup) := by
    intro l
    simp [mem_filter]
  let ψ : {σ : Equiv.Perm (Fin n) //
        ∀ (k : ℕ) (h : k + 1 < n), T (σ ⟨k, by omega⟩) (σ ⟨k + 1, h⟩)} →
      {l // l ∈ (Wall adj n).filter (fun l => decide l.Nodup)} :=
    fun σ => ⟨ofFn (fun i : Fin n => ((σ.1 i : Fin n) : ℕ)), by
      rw [hmem, mem_Wall adj n hn]
      refine ⟨⟨by simp, ?_, ?_⟩, ?_⟩
      · rw [getD_eq_getElem _ _ (by simp; omega)]
        simp
      · intro i hi
        have hi' : i + 1 < n := by simpa using hi
        rw [getD_eq_getElem _ _ (by simp; omega),
          getD_eq_getElem _ _ (by simp; omega)]
        simp only [List.getElem_ofFn]
        exact ⟨(hT _ _).mp (σ.2 i hi'), Fin.is_lt _⟩
      · rw [nodup_ofFn]
        exact Fin.val_injective.comp σ.1.injective⟩
  have hψ : Bijective ψ := by
    constructor
    · intro σ τ h
      have h' := congrArg Subtype.val h
      have h'' : (fun i : Fin n => ((σ.1 i : Fin n) : ℕ)) =
          (fun i : Fin n => ((τ.1 i : Fin n) : ℕ)) := ofFn_injective h'
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply Fin.ext
      exact congrFun h'' i
    · rintro ⟨l, hl⟩
      have hl' := hl
      rw [hmem, mem_Wall adj n hn] at hl'
      obtain ⟨⟨hlen, h0, hch⟩, hnd⟩ := hl'
      have hlt : ∀ i, i < n → l.getD i 0 < n := by
        intro i hi
        cases i with
        | zero => exact h0
        | succ j => exact (hch j (by omega)).2
      let f : Fin n → Fin n := fun i => ⟨l.getD i 0, hlt i i.2⟩
      have hf : Injective f := by
        intro i j hij
        have h1 : l.getD i 0 = l.getD j 0 := congrArg Fin.val hij
        rw [getD_eq_getElem _ _ (by omega), getD_eq_getElem _ _ (by omega)] at h1
        exact Fin.ext ((Nodup.getElem_inj_iff hnd).mp h1)
      have hbij : Bijective f := Finite.injective_iff_bijective.mp hf
      refine ⟨⟨Equiv.ofBijective f hbij, ?_⟩, ?_⟩
      · intro k h
        rw [hT]
        exact (hch k (by omega)).1
      · apply Subtype.ext
        show ofFn (fun i : Fin n => ((Equiv.ofBijective f hbij i : Fin n) : ℕ)) = l
        apply ext_getElem
        · simp [hlen]
        · intro i h1 h2
          simp only [List.getElem_ofFn, Equiv.ofBijective_apply]
          show l.getD i 0 = l[i]
          rw [getD_eq_getElem]
  rw [Nat.card_congr (Equiv.ofBijective ψ hψ),
    Nat.card_congr (Nodup.getEquiv _ hLnd).symm, Nat.card_fin]


theorem ham_eq (n D : ℕ) (hn : 1 ≤ n) (hD1 : 1 ≤ D) (T : Fin n → Fin n → Prop)
    (adj : ℕ → ℕ → Bool) (hT : ∀ x y : Fin n, T x y ↔ adj x y = true)
    (hD : ∀ w, w < n → ((range n).filter (fun v => adj w v)).length ≤ D)
    (hB : D ^ (n - 1) < BB) :
    OMA.S_mo_415359.hamPaths T = countL adj n := by
  unfold OMA.S_mo_415359.hamPaths
  rw [card_eq n hn T adj hT, countL_eq adj n D hn hD1 hD hB,
    length_filter_eq_sum]
  unfold Wall
  rw [sum_flatMap]
  apply congrArg sum
  apply map_congr_left
  intro w hw
  rw [G_eq_walks]
  apply congrArg sum
  apply map_congr_left
  intro l hl
  rw [Phi_eq]
  obtain ⟨hlen, h0, hch⟩ := (mem_walks adj n (n - 1) w l).mp hl
  have hlen' : l.length = n := by omega
  have hlt : ∀ x ∈ l, x < n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem hx
    have e := getD_eq_getElem l 0 hi
    cases i with
    | zero => rw [← e, h0]; exact mem_range.mp hw
    | succ j => rw [← e]; exact (hch j hi).2
  have hiff := nodup_iff n l hlen' hlt
  by_cases hnd : l.Nodup
  · have h1 : decide l.Nodup = true := decide_eq_true hnd
    rw [if_pos h1, if_pos (hiff.mpr hnd)]
  · have h1 : ¬ (decide l.Nodup = true) := by simpa using hnd
    rw [if_neg h1, if_neg (fun h => hnd (hiff.mp h))]

theorem tPC : countL adjP 19 = 1172695746915 ∧
    countL adjC 19 = 1184212824763 := ⟨by decide +kernel, by decide +kernel⟩

theorem degP :
    ∀ w, w < 19 → ((range 19).filter (fun v => adjP w v)).length ≤ 9 := by
  decide +kernel

theorem degC :
    ∀ w, w < 19 → ((range 19).filter (fun v => adjC w v)).length ≤ 9 := by
  decide +kernel

theorem paley_adj :
    ∀ x y : Fin 19, OMA.S_mo_415359.paley 19 x y ↔ adjP x y = true := by
  unfold OMA.S_mo_415359.paley
  decide +kernel

theorem circ_tournament :
    OMA.S_mo_415359.IsTournament (fun x y : Fin 19 => adjC x y = true) := by
  unfold OMA.S_mo_415359.IsTournament
  decide +kernel


end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415359.main) := by
  intro h
  have h1 := h 19 (by norm_num) (by norm_num) (fun x y : Fin 19 => OMA.adjC x y = true)
    OMA.circ_tournament
  rw [OMA.ham_eq 19 9 (by norm_num) (by norm_num) _ OMA.adjC (fun _ _ => Iff.rfl)
      OMA.degC (by rw [OMA.BB_eq]; norm_num),
    OMA.ham_eq 19 9 (by norm_num) (by norm_num) _ OMA.adjP OMA.paley_adj
      OMA.degP (by rw [OMA.BB_eq]; norm_num),
    OMA.tPC.2, OMA.tPC.1] at h1
  omega
