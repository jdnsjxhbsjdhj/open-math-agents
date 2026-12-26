import OMAReductions.R_oeis_a352813_R2_H2_R1

/-!
The finite slice n = 38 of the reduction R2.H2.R1 of oeis-a352813: the product of an optimal subset
of {1, ..., 2n} is also the product of a subset with exactly n elements.

-- Credit: @Pampasgras
-- Source: OEIS A352813 and A038667 (the conjecture was checked there for n <= 70 by M. Alekseyev).

For each n the file gives a subset `W` with n elements and product P, where P * Q = (2n)! and P <= Q.
An optimal subset has a product p with P <= p <= Q, and p divides (2n)!.  So it is enough that no
subset product lies strictly between P and Q.  The kernel checks this for all divisors of (2n)!.

The prime 2 is left out of the search.  Write (2n)! = 2^E * A * B * C with A, B, C odd.  An odd
divisor d is stored as its representative, the number d * 2^s in a fixed octave [T, 2T).  `buildD`
lists the representatives for A, and for c * B with c a divisor of C, in descending order: scaling by
a prime q rotates such a list (`rotD`) and `mergeD` merges two lists.  If a * a' = A, then the
representatives of a and a' have the fixed product PI (`rep_pair`), so a product p in the window gives
a representative u for A and one, b, for c * B with V * u < PI * b < V2 * u, where V = P * 2^v and
V2 = Q * 2^v (`partner`).  `scanD` runs through the two lists with two pointers and finds all such
pairs.  By the symmetry p -> (2n)! / p only u with u^2 >= PI are needed.  A few pairs exist that do
not come from subset products; for these a complete search (`subsetProd`) shows that.
-/

namespace OctaveSplit

/-- Lists of naturals, monomorphic to keep the kernel terms small. -/
inductive NatList where
  | nil : NatList
  | cons : ℕ → NatList → NatList

namespace NatList

def toL : NatList → List ℕ
  | nil => []
  | cons x xs => x :: toL xs

/-- The merge of two descending lists. -/
noncomputable def mergeD (l : NatList) : NatList → NatList :=
  NatList.rec (fun m => m) (fun x xs ih m => NatList.rec (cons x xs)
    (fun y ys ih2 => Bool.rec (cons y ih2) (cons x (ih (cons y ys))) (Nat.ble y x)) m) l

noncomputable def selL (b : Bool) (t e : NatList) : NatList := Bool.rec e t b

/-- The scaled values `q * y / R` that stay below T2, followed by `tail`. -/
noncomputable def passN (q R T2 : ℕ) (tail : NatList) (m : NatList) : NatList :=
  NatList.rec tail (fun y _ ih => selL (Nat.ble T2 (Nat.div (Nat.mul q y) R)) ih
    (cons (Nat.div (Nat.mul q y) R) ih)) m

/-- The halves of the scaled values `q * y / R` that reach T2, followed by `tail`. -/
noncomputable def passW (q R T2 : ℕ) (tail : NatList) (m : NatList) : NatList :=
  NatList.rec tail (fun y _ ih => selL (Nat.ble T2 (Nat.div (Nat.mul q y) R))
    (cons (Nat.div (Nat.div (Nat.mul q y) R) 2) ih) ih) m

/-- Multiplication by q modulo powers of two, on a descending list in one octave. -/
noncomputable def rotD (q R T2 : ℕ) (m : NatList) : NatList := passN q R T2 (passW q R T2 nil m) m

noncomputable def powD (T2 q R e : ℕ) (l : NatList) : NatList :=
  Nat.rec l (fun _ ih => mergeD l (rotD q R T2 ih)) e

/-- The representatives in one octave of all d * x, with x in `l` and d a divisor of the product of
the prime powers in `F`. -/
noncomputable def buildD (T2 : ℕ) (F : List (ℕ × ℕ × ℕ)) : NatList → NatList :=
  List.rec (fun l => l) (fun t _ ih l => ih (powD T2 t.1 t.2.1 t.2.2 l)) F

noncomputable def sel (b t e : Bool) : Bool := Bool.rec e t b

noncomputable def isEx (ex : List ℕ) (u m : ℕ) : Bool :=
  List.rec false (fun e _ ih => sel (Nat.beq (Nat.mul e u) m) true ih) ex

noncomputable def headLe (PI V u : ℕ) (l : NatList) : Bool :=
  NatList.rec true (fun b _ _ => Nat.ble (Nat.mul PI b) (Nat.mul V u)) l

noncomputable def flagged (ex : List ℕ) (PI V u b : ℕ) (bs : NatList) (r : Bool) : Bool :=
  sel (isEx ex u (Nat.mul PI b)) (sel (headLe PI V u bs) r false) false

/-- Two pointers through two descending lists (`la` is used down to XU): no PI * b lies strictly
between V * u and V2 * u, except for the members e of `ex` with e * u = PI * b. -/
noncomputable def scanD (PI V V2 XU : ℕ) (ex : List ℕ) (la : NatList) : NatList → Bool :=
  NatList.rec (fun _ => true) (fun u _ ihu lb => Bool.rec true (NatList.rec true
    (fun b bs ihb => sel (Nat.ble (Nat.mul V2 u) (Nat.mul PI b)) ihb
      (sel (Nat.ble (Nat.mul PI b) (Nat.mul V u)) (ihu (cons b bs))
        (flagged ex PI V u b bs (ihu (cons b bs))))) lb) (Nat.ble XU u)) la

/-- The kernel check for one divisor of the third part, given by its representative `uc`. -/
noncomputable def check (PI V V2 XU T2A T2B : ℕ) (ex : List ℕ) (FA FB : List (ℕ × ℕ × ℕ))
    (uA uc : ℕ) : Bool :=
  scanD PI V V2 XU ex (buildD T2A FA (cons uA nil)) (buildD T2B FB (cons uc nil))

lemma le_of_ble {x y : ℕ} (h : Nat.ble x y = true) : x ≤ y := Nat.ble_eq.mp h

lemma lt_of_ble_false {x y : ℕ} (h : Nat.ble x y = false) : y < x := by
  by_contra h1
  rw [Nat.ble_eq.mpr (by omega : x ≤ y)] at h
  exact absurd h (by simp)

/-! ### Merging -/

lemma mergeD_cons (x y : ℕ) (xs ys : NatList) :
    mergeD (cons x xs) (cons y ys) = if y ≤ x then cons x (mergeD xs (cons y ys))
      else cons y (mergeD (cons x xs) ys) := by
  have h : mergeD (cons x xs) (cons y ys) =
      Bool.rec (cons y (mergeD (cons x xs) ys)) (cons x (mergeD xs (cons y ys))) (Nat.ble y x) := rfl
  rw [h]
  cases h1 : Nat.ble y x with
  | true => rw [if_pos (le_of_ble h1)]
  | false => rw [if_neg (by have := lt_of_ble_false h1; omega)]

lemma mem_mergeD (z : ℕ) (l m : NatList) : z ∈ toL (mergeD l m) ↔ z ∈ toL l ∨ z ∈ toL m := by
  induction l generalizing m with
  | nil =>
    have h : mergeD nil m = m := rfl
    rw [h]
    simp [toL]
  | cons x xs ihx =>
    induction m with
    | nil =>
      have h : mergeD (cons x xs) nil = cons x xs := rfl
      rw [h]
      simp [toL]
    | cons y ys ihy =>
      rw [mergeD_cons]
      split_ifs
      · simp only [toL, List.mem_cons, ihx, or_assoc]
      · simp only [toL, List.mem_cons, ihy]
        tauto

def SortedD (l : NatList) : Prop := (toL l).Pairwise fun x y => y ≤ x

lemma sorted_mergeD {l m : NatList} (hl : SortedD l) (hm : SortedD m) : SortedD (mergeD l m) := by
  induction l generalizing m with
  | nil => exact hm
  | cons x xs ihx =>
    have hl' := List.pairwise_cons.mp hl
    induction m with
    | nil => exact hl
    | cons y ys ihy =>
      have hm' := List.pairwise_cons.mp hm
      rw [mergeD_cons]
      split_ifs with h
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ihx hl'.2 hm⟩
        rcases (mem_mergeD z xs _).mp hz with hz | hz
        · exact hl'.1 z hz
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact h
          · exact (hm'.1 z hz).trans h
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ihy hm'.2⟩
        rcases (mem_mergeD z _ ys).mp hz with hz | hz
        · rcases List.mem_cons.mp hz with rfl | hz
          · omega
          · have := hl'.1 z hz
            omega
        · exact hm'.1 z hz

/-! ### Scaling inside one octave -/

lemma passN_cons (q R T2 y : ℕ) (tail ys : NatList) :
    passN q R T2 tail (cons y ys) = if T2 ≤ q * y / R then passN q R T2 tail ys
      else cons (q * y / R) (passN q R T2 tail ys) := by
  have h : passN q R T2 tail (cons y ys) = Bool.rec (cons (q * y / R) (passN q R T2 tail ys))
      (passN q R T2 tail ys) (Nat.ble T2 (q * y / R)) := rfl
  rw [h]
  cases h1 : Nat.ble T2 (q * y / R) with
  | true => rw [if_pos (le_of_ble h1)]
  | false => rw [if_neg (by have := lt_of_ble_false h1; omega)]

lemma passW_cons (q R T2 y : ℕ) (tail ys : NatList) :
    passW q R T2 tail (cons y ys) = if T2 ≤ q * y / R
      then cons (q * y / R / 2) (passW q R T2 tail ys) else passW q R T2 tail ys := by
  have h : passW q R T2 tail (cons y ys) = Bool.rec (passW q R T2 tail ys)
      (cons (q * y / R / 2) (passW q R T2 tail ys)) (Nat.ble T2 (q * y / R)) := rfl
  rw [h]
  cases h1 : Nat.ble T2 (q * y / R) with
  | true => rw [if_pos (le_of_ble h1)]
  | false => rw [if_neg (by have := lt_of_ble_false h1; omega)]

lemma mem_passN (q R T2 z : ℕ) (tail m : NatList) : z ∈ toL (passN q R T2 tail m) ↔
    (∃ y ∈ toL m, q * y / R < T2 ∧ q * y / R = z) ∨ z ∈ toL tail := by
  induction m with
  | nil =>
    have h : passN q R T2 tail nil = tail := rfl
    rw [h]
    simp [toL]
  | cons y ys ih =>
    rw [passN_cons]
    split_ifs with h
    · rw [ih]
      simp only [toL, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      · rintro ((h1 | h1) | h1)
        · omega
        · exact Or.inl h1
        · exact Or.inr h1
    · simp only [toL, List.mem_cons, ih, exists_eq_or_imp]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inl ⟨by omega, h1.symm⟩)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      · rintro ((h1 | h1) | h1)
        · exact Or.inl h1.2.symm
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)

lemma mem_passW (q R T2 z : ℕ) (tail m : NatList) : z ∈ toL (passW q R T2 tail m) ↔
    (∃ y ∈ toL m, T2 ≤ q * y / R ∧ q * y / R / 2 = z) ∨ z ∈ toL tail := by
  induction m with
  | nil =>
    have h : passW q R T2 tail nil = tail := rfl
    rw [h]
    simp [toL]
  | cons y ys ih =>
    rw [passW_cons]
    split_ifs with h
    · simp only [toL, List.mem_cons, ih, exists_eq_or_imp]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inl ⟨h, h1.symm⟩)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      · rintro ((h1 | h1) | h1)
        · exact Or.inl h1.2.symm
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
    · rw [ih]
      simp only [toL, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      · rintro ((h1 | h1) | h1)
        · omega
        · exact Or.inl h1
        · exact Or.inr h1

lemma scale_mono (q R : ℕ) {x y : ℕ} (h : y ≤ x) : q * y / R ≤ q * x / R :=
  Nat.div_le_div_right (Nat.mul_le_mul_left q h)

lemma sorted_passN (q R T2 : ℕ) {tail m : NatList} (ht : SortedD tail) (hm : SortedD m)
    (hc : ∀ z ∈ toL tail, ∀ y ∈ toL m, z ≤ q * y / R) : SortedD (passN q R T2 tail m) := by
  induction m with
  | nil => exact ht
  | cons y ys ih =>
    have hm' := List.pairwise_cons.mp hm
    have h1 := ih hm'.2 (fun z hz w hw => hc z hz w (List.mem_cons_of_mem _ hw))
    rw [passN_cons]
    split_ifs with h
    · exact h1
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h1⟩
      rcases (mem_passN q R T2 z tail ys).mp hz with ⟨w, hw, -, rfl⟩ | hz
      · exact scale_mono q R (hm'.1 w hw)
      · exact hc z hz y List.mem_cons_self

lemma sorted_passW (q R T2 : ℕ) {m : NatList} (hm : SortedD m) :
    SortedD (passW q R T2 nil m) := by
  induction m with
  | nil => exact List.Pairwise.nil
  | cons y ys ih =>
    have hm' := List.pairwise_cons.mp hm
    rw [passW_cons]
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hm'.2⟩
      rcases (mem_passW q R T2 z nil ys).mp hz with ⟨w, hw, -, rfl⟩ | hz
      · exact Nat.div_le_div_right (scale_mono q R (hm'.1 w hw))
      · simp [toL] at hz
    · exact ih hm'.2

/-- All members lie in the octave [T, 2T). -/
def InOct (T : ℕ) (l : NatList) : Prop := ∀ y ∈ toL l, T ≤ y ∧ y < 2 * T

/-- `R` is the power of two with R ≤ q < 2R. -/
def Lead (q R : ℕ) : Prop := R ≤ q ∧ q < 2 * R ∧ ∃ r, R = 2 ^ r

lemma le_scale {q R : ℕ} (h : Lead q R) (y : ℕ) : y ≤ q * y / R := by
  have hR : 0 < R := by have := h.2.1; have := h.1; omega
  rw [Nat.le_div_iff_mul_le hR, mul_comm y R]
  exact Nat.mul_le_mul_right y h.1

lemma scale_lt {q R : ℕ} (h : Lead q R) {y : ℕ} (hy : 0 < y) : q * y / R < 2 * y := by
  have hR : 0 < R := by have := h.2.1; have := h.1; omega
  rw [Nat.div_lt_iff_lt_mul hR]
  calc q * y < 2 * R * y := Nat.mul_lt_mul_of_pos_right h.2.1 hy
    _ = 2 * y * R := by ring

lemma inOct_rotD {q R T : ℕ} (h : Lead q R) {m : NatList} (hm : InOct T m) :
    InOct T (rotD q R (2 * T) m) := by
  intro z hz
  rcases (mem_passN q R (2 * T) z _ m).mp hz with ⟨y, hy, h1, rfl⟩ | hz
  · exact ⟨(hm y hy).1.trans (le_scale h y), h1⟩
  · rcases (mem_passW q R (2 * T) z nil m).mp hz with ⟨y, hy, h1, rfl⟩ | hz
    · have h2 := hm y hy
      have h3 := scale_lt h (by omega : 0 < y)
      omega
    · simp [toL] at hz

lemma sorted_rotD {q R T : ℕ} {m : NatList} (hm : InOct T m) (hs : SortedD m) :
    SortedD (rotD q R (2 * T) m) := by
  refine sorted_passN q R _ (sorted_passW q R _ hs) hs fun z hz y hy => ?_
  rcases (mem_passW q R (2 * T) z nil m).mp hz with ⟨w, hw, h1, rfl⟩ | hz
  · have h2 := (hm w hw).2
    have h3 := (hm y hy).1
    have h4 : q * w ≤ 2 * (q * y) := by
      calc q * w ≤ q * (2 * y) := Nat.mul_le_mul_left q (by omega)
        _ = 2 * (q * y) := by ring
    rw [Nat.div_div_eq_div_mul, mul_comm R 2, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right (by omega)
  · simp [toL] at hz

lemma powD_succ (T2 q R e : ℕ) (l : NatList) :
    powD T2 q R (e + 1) l = mergeD l (rotD q R T2 (powD T2 q R e l)) := rfl

lemma inv_powD {q R T : ℕ} (h : Lead q R) (e : ℕ) {l : NatList} (hl : InOct T l)
    (hs : SortedD l) : InOct T (powD (2 * T) q R e l) ∧ SortedD (powD (2 * T) q R e l) := by
  induction e with
  | zero => exact ⟨hl, hs⟩
  | succ e ih =>
    rw [powD_succ]
    refine ⟨fun z hz => ?_, sorted_mergeD hs (sorted_rotD ih.1 ih.2)⟩
    rcases (mem_mergeD z _ _).mp hz with hz | hz
    · exact hl z hz
    · exact inOct_rotD h ih.1 z hz

lemma sorted_buildD {T : ℕ} (F : List (ℕ × ℕ × ℕ)) (hF : ∀ t ∈ F, Lead t.1 t.2.1) {l : NatList}
    (hl : InOct T l) (hs : SortedD l) : SortedD (buildD (2 * T) F l) := by
  induction F generalizing l with
  | nil => exact hs
  | cons t F ih =>
    have h := inv_powD (hF t List.mem_cons_self) t.2.2 hl hs
    exact ih (fun s hs => hF s (List.mem_cons_of_mem _ hs)) h.1 h.2

/-! ### Representatives -/

/-- `y` represents `d` in the octave [T, 2T): it is d times a power of two. -/
def Rep (T d y : ℕ) : Prop := (T ≤ y ∧ y < 2 * T) ∧ ∃ s, y = d * 2 ^ s

lemma rep_unique {T d y z : ℕ} (hy : Rep T d y) (hz : Rep T d z) : y = z := by
  obtain ⟨⟨h1, h2⟩, s, rfl⟩ := hy
  obtain ⟨⟨h3, h4⟩, t, rfl⟩ := hz
  have key : ∀ i j : ℕ, i < j → 2 * (d * 2 ^ i) ≤ d * 2 ^ j := by
    intro i j hij
    calc 2 * (d * 2 ^ i) = d * 2 ^ (i + 1) := by ring
      _ ≤ d * 2 ^ j := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by norm_num) hij)
  rcases lt_trichotomy s t with h | h | h
  · have := key s t h
    omega
  · rw [h]
  · have := key t s h
    omega

lemma rep_rotD {q R T d y : ℕ} (h : Lead q R) {m : NatList} (hy : y ∈ toL m) (hr : Rep T d y)
    (hT : 2 * (d * q) ≤ T) : ∃ z ∈ toL (rotD q R (2 * T) m), Rep T (q * d) z := by
  obtain ⟨⟨h1, h2⟩, s, hs⟩ := hr
  have h3 := le_scale h y
  have h4 := scale_lt h (y := y) (by omega)
  obtain ⟨hR1, hR2, r, hR⟩ := h
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, zero_mul] at hs
      omega
    · exact h0
  have h5 : 2 ^ (r + 1) ≤ 2 ^ s := by
    have h6 : d * (2 * q) ≤ d * 2 ^ s := by
      calc d * (2 * q) = 2 * (d * q) := by ring
        _ ≤ d * 2 ^ s := by omega
    have h7 := Nat.le_of_mul_le_mul_left h6 hd
    rw [pow_succ, ← hR]
    omega
  have h6 : r + 1 ≤ s := (Nat.pow_le_pow_iff_right (by norm_num)).mp h5
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h6
  have h7 : q * y / R = q * d * 2 ^ k * 2 := by
    rw [hs, hR]
    apply Nat.div_eq_of_eq_mul_left (by positivity)
    ring
  by_cases h8 : 2 * T ≤ q * y / R
  · refine ⟨q * y / R / 2, (mem_passN _ _ _ _ _ _).mpr (Or.inr
      ((mem_passW _ _ _ _ _ _).mpr (Or.inl ⟨y, hy, h8, rfl⟩))), ⟨by omega, by omega⟩, k, ?_⟩
    rw [h7]
    omega
  · refine ⟨q * y / R, (mem_passN _ _ _ _ _ _).mpr (Or.inl ⟨y, hy, by omega, rfl⟩),
      ⟨by omega, by omega⟩, k + 1, ?_⟩
    rw [h7]
    ring

lemma rep_powD {q R T d x : ℕ} (h : Lead q R) (e j : ℕ) {l : NatList} (hx : x ∈ toL l)
    (hr : Rep T d x) (hT : 2 * (d * q ^ e) ≤ T) (hj : j ≤ e) :
    ∃ z ∈ toL (powD (2 * T) q R e l), Rep T (q ^ j * d) z := by
  have hq : 0 < q := by have := h.2.1; have := h.1; omega
  induction e generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact ⟨x, hx, by rwa [pow_zero, one_mul]⟩
  | succ e ih =>
    rw [powD_succ]
    rcases j with _ | j
    · exact ⟨x, (mem_mergeD _ _ _).mpr (Or.inl hx), by rwa [pow_zero, one_mul]⟩
    · have h1 : d * q ^ e ≤ d * q ^ (e + 1) :=
        Nat.mul_le_mul_left d (Nat.pow_le_pow_right hq (by omega))
      obtain ⟨y, hy, hyr⟩ := ih j (by omega) (by omega)
      have h2 : q ^ j * d * q ≤ d * q ^ (e + 1) := by
        calc q ^ j * d * q = d * q ^ (j + 1) := by ring
          _ ≤ d * q ^ (e + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right hq hj)
      obtain ⟨z, hz, hzr⟩ := rep_rotD h hy hyr (by omega)
      refine ⟨z, (mem_mergeD _ _ _).mpr (Or.inr hz), ?_⟩
      have h3 : q ^ (j + 1) * d = q * (q ^ j * d) := by ring
      rwa [h3]

/-- The product of the prime powers in `F`. -/
def value (F : List (ℕ × ℕ × ℕ)) : ℕ := (F.map fun t => t.1 ^ t.2.2).prod

lemma value_pos (F : List (ℕ × ℕ × ℕ)) (hF : ∀ t ∈ F, t.1.Prime) : 0 < value F := by
  apply List.prod_pos
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact pow_pos (hF t ht).pos _

lemma rep_buildD {T : ℕ} (F : List (ℕ × ℕ × ℕ)) (hF : ∀ t ∈ F, t.1.Prime ∧ Lead t.1 t.2.1)
    (d d0 x : ℕ) (l : NatList) (hd : d ∣ value F) (hx : x ∈ toL l) (hr : Rep T d0 x)
    (hT : 2 * (d0 * value F) ≤ T) : ∃ z ∈ toL (buildD (2 * T) F l), Rep T (d * d0) z := by
  induction F generalizing d d0 x l with
  | nil =>
    obtain rfl : d = 1 := by simpa [value] using hd
    exact ⟨x, hx, by rwa [one_mul]⟩
  | cons t F ih =>
    have hF' : ∀ s ∈ F, s.1.Prime ∧ Lead s.1 s.2.1 := fun s hs => hF s (List.mem_cons_of_mem _ hs)
    have ht := hF t List.mem_cons_self
    have hv : value (t :: F) = t.1 ^ t.2.2 * value F := by simp [value]
    rw [hv] at hd hT
    have hv0 : 0 < value F := value_pos F fun s hs => (hF' s hs).1
    obtain ⟨d1, d2, h1, h2, rfl⟩ := (Nat.dvd_mul).mp hd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow ht.1).mp h1
    have h3 : d0 * t.1 ^ t.2.2 ≤ d0 * (t.1 ^ t.2.2 * value F) :=
      Nat.mul_le_mul_left d0 (Nat.le_mul_of_pos_right _ hv0)
    obtain ⟨y, hy, hyr⟩ := rep_powD ht.2 t.2.2 j hx hr (by omega) hj
    have h4 : t.1 ^ j * d0 * value F ≤ d0 * (t.1 ^ t.2.2 * value F) := by
      calc t.1 ^ j * d0 * value F = t.1 ^ j * (d0 * value F) := by ring
        _ ≤ t.1 ^ t.2.2 * (d0 * value F) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht.1.pos hj)
        _ = d0 * (t.1 ^ t.2.2 * value F) := by ring
    obtain ⟨z, hz, hzr⟩ := ih hF' d2 (t.1 ^ j * d0) y (powD (2 * T) t.1 t.2.1 t.2.2 l) h2 hy hyr
      (by omega)
    refine ⟨z, hz, ?_⟩
    have h5 : t.1 ^ j * d2 * d0 = d2 * (t.1 ^ j * d0) := by ring
    rwa [h5]

/-! ### The scan -/

lemma sel_eq_true {b t e : Bool} :
    sel b t e = true ↔ (b = true ∧ t = true) ∨ (b = false ∧ e = true) := by
  cases b <;> simp [sel]

lemma isEx_sound (ex : List ℕ) (u m : ℕ) (h : isEx ex u m = true) : ∃ e ∈ ex, e * u = m := by
  induction ex with
  | nil => simp [isEx] at h
  | cons e ex ih =>
    have h1 : isEx (e :: ex) u m = sel (Nat.beq (e * u) m) true (isEx ex u m) := rfl
    rw [h1] at h
    rcases sel_eq_true.mp h with ⟨h2, -⟩ | ⟨-, h2⟩
    · exact ⟨e, List.mem_cons_self, Nat.eq_of_beq_eq_true h2⟩
    · obtain ⟨e', h3, h4⟩ := ih h2
      exact ⟨e', List.mem_cons_of_mem _ h3, h4⟩

lemma scanD_cons (PI V V2 XU u b : ℕ) (ex : List ℕ) (as bs : NatList) (hu : XU ≤ u) :
    scanD PI V V2 XU ex (cons u as) (cons b bs) =
      sel (Nat.ble (V2 * u) (PI * b)) (scanD PI V V2 XU ex (cons u as) bs)
        (sel (Nat.ble (PI * b) (V * u)) (scanD PI V V2 XU ex as (cons b bs))
          (flagged ex PI V u b bs (scanD PI V V2 XU ex as (cons b bs)))) := by
  have h0 : Nat.ble XU u = true := Nat.ble_eq.mpr hu
  let g : NatList → Bool := fun lb => NatList.rec true
    (fun b bs ihb => sel (Nat.ble (Nat.mul V2 u) (Nat.mul PI b)) ihb
      (sel (Nat.ble (Nat.mul PI b) (Nat.mul V u)) (scanD PI V V2 XU ex as (cons b bs))
        (flagged ex PI V u b bs (scanD PI V V2 XU ex as (cons b bs))))) lb
  have h1 : ∀ lb, scanD PI V V2 XU ex (cons u as) lb = g lb := by
    intro lb
    have h2 : scanD PI V V2 XU ex (cons u as) lb = Bool.rec true (g lb) (Nat.ble XU u) := rfl
    rw [h2, h0]
  rw [h1, h1]
  rfl

lemma scanD_sound (PI V V2 XU : ℕ) (ex : List ℕ) (la lb : NatList) (ha : SortedD la)
    (hb : SortedD lb) (h : scanD PI V V2 XU ex la lb = true) (u : ℕ) (hua : u ∈ toL la)
    (huX : XU ≤ u) (b : ℕ) (hbb : b ∈ toL lb) :
    PI * b ≤ V * u ∨ V2 * u ≤ PI * b ∨ ∃ e ∈ ex, e * u = PI * b := by
  induction la generalizing lb u b with
  | nil => simp [toL] at hua
  | cons u0 as iha =>
    have ha' := List.pairwise_cons.mp ha
    have hle : u ≤ u0 := by
      rcases List.mem_cons.mp hua with rfl | h1
      · exact le_rfl
      · exact ha'.1 u h1
    induction lb with
    | nil => simp [toL] at hbb
    | cons b0 bs ihb =>
      have hb' := List.pairwise_cons.mp hb
      have hbl : b ≤ b0 := by
        rcases List.mem_cons.mp hbb with rfl | h1
        · exact le_rfl
        · exact hb'.1 b h1
      rw [scanD_cons PI V V2 XU u0 b0 ex as bs (huX.trans hle)] at h
      rcases sel_eq_true.mp h with ⟨h1, h2⟩ | ⟨-, h2⟩
      · -- b0 is finished
        rcases List.mem_cons.mp hbb with rfl | h3
        · exact Or.inr (Or.inl ((Nat.mul_le_mul_left _ hle).trans (le_of_ble h1)))
        · exact ihb hb'.2 h2 h3
      rcases sel_eq_true.mp h2 with ⟨h3, h4⟩ | ⟨-, h4⟩
      · -- u0 is finished
        rcases List.mem_cons.mp hua with rfl | h5
        · exact Or.inl ((Nat.mul_le_mul_left _ hbl).trans (le_of_ble h3))
        · exact iha _ ha'.2 hb h4 u h5 huX b hbb
      · -- an exceptional pair
        rcases sel_eq_true.mp h4 with ⟨h5, h6⟩ | ⟨-, h6⟩
        · rcases sel_eq_true.mp h6 with ⟨h7, h8⟩ | ⟨-, h8⟩
          · rcases List.mem_cons.mp hua with rfl | h9
            · rcases List.mem_cons.mp hbb with rfl | h10
              · exact Or.inr (Or.inr (isEx_sound _ _ _ h5))
              · left
                cases bs with
                | nil => simp [toL] at h10
                | cons b1 bs =>
                  have h11 : PI * b1 ≤ V * u := le_of_ble h7
                  have hb1 := List.pairwise_cons.mp hb'.2
                  have h12 : b ≤ b1 := by
                    rcases List.mem_cons.mp h10 with rfl | h12
                    · exact le_rfl
                    · exact hb1.1 b h12
                  exact (Nat.mul_le_mul_left _ h12).trans h11
            · exact iha _ ha'.2 hb h8 u h9 huX b hbb
          · exact absurd h8 (by simp)
        · exact absurd h6 (by simp)

/-! ### The arithmetic of representatives -/

/-- Representatives of complementary divisors of A have a fixed product. -/
lemma rep_pair {A TA s0 a a2 y u : ℕ} (hA : a * a2 = A) (h1 : TA * TA < A * 2 ^ s0)
    (h2 : A * 2 ^ s0 < TA * TA + TA) (hy : Rep TA a y) (hu : Rep TA a2 u) :
    y * u = 2 * (A * 2 ^ s0) := by
  obtain ⟨⟨hy1, hy2⟩, s, hs⟩ := hy
  obtain ⟨⟨hu1, hu2⟩, t, ht⟩ := hu
  have h3 : y * u = A * 2 ^ (s + t) := by
    rw [hs, ht, ← hA]
    ring
  have h4 : TA * TA ≤ y * u := Nat.mul_le_mul hy1 hu1
  have h5 : y * u < 4 * (TA * TA) := by
    calc y * u < 2 * TA * (2 * TA) := Nat.mul_lt_mul'' hy2 hu2
      _ = 4 * (TA * TA) := by ring
  have h6 : TA ≤ TA * TA := Nat.le_mul_of_pos_left TA (by omega)
  have mono : ∀ i j : ℕ, i ≤ j → A * 2 ^ i ≤ A * 2 ^ j := fun i j hij =>
    Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) hij)
  have dbl : ∀ i : ℕ, A * 2 ^ (i + 1) = 2 * (A * 2 ^ i) := fun i => by ring
  rcases lt_trichotomy (s + t) s0 with h | h | h
  · have h7 := mono _ _ h
    have h8 := dbl (s + t)
    rw [Nat.succ_eq_add_one] at h7
    omega
  · rw [h] at h3
    exfalso
    rcases Nat.lt_or_ge TA y with h7 | h7
    · have h8 : (TA + 1) * TA ≤ y * u := Nat.mul_le_mul h7 hu1
      have h9 : (TA + 1) * TA = TA * TA + TA := by ring
      omega
    · obtain rfl : y = TA := by omega
      rcases Nat.lt_or_ge y u with h8 | h8
      · have h9 : y * (y + 1) ≤ y * u := Nat.mul_le_mul_left y h8
        have h10 : y * (y + 1) = y * y + y := by ring
        omega
      · obtain rfl : u = y := by omega
        omega
  · rcases Nat.lt_or_ge (s0 + 1) (s + t) with h7 | h7
    · have h8 := mono _ _ h7
      have h9 := dbl (s0 + 1)
      have h10 := dbl s0
      rw [Nat.succ_eq_add_one] at h8
      omega
    · obtain h8 : s + t = s0 + 1 := by omega
      rw [h3, h8, dbl]

/-- The partner of `u` is the representative of the remaining odd part d of X = 2 ^ k * (d * a). -/
lemma partner {PI V V2 TA TB a d k y u X : ℕ} (hyu : y * u = PI) (hy : ∃ s, y = a * 2 ^ s)
    (hPu : PI ≤ u * u) (hu : 0 < u) (hu2 : u < 2 * TA) (hV : TB * TB * PI ≤ V * V)
    (hV2 : V2 * TA ≤ TB * PI) (hd : 2 * d ≤ TB) (hX : X = 2 ^ k * (d * a)) (h1 : V < X)
    (h2 : X < V2) : ∃ b, Rep TB d b ∧ PI * b = X * u := by
  obtain ⟨s, hs⟩ := hy
  have h3 : TB * PI ≤ V * u := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc TB * PI * (TB * PI) = TB * TB * PI * PI := by ring
      _ ≤ V * V * (u * u) := Nat.mul_le_mul hV hPu
      _ = V * u * (V * u) := by ring
  have h4 : V * u < X * u := Nat.mul_lt_mul_of_pos_right h1 hu
  have hsk : s ≤ k := by
    by_contra h
    have h5 : 2 ^ (k + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : 2 * (X * u) ≤ d * PI := by
      calc 2 * (X * u) = 2 ^ (k + 1) * (d * a * u) := by rw [hX]; ring
        _ ≤ 2 ^ s * (d * a * u) := Nat.mul_le_mul_right _ h5
        _ = d * PI := by rw [← hyu, hs]; ring
    have h7 : d * PI ≤ TB * PI := Nat.mul_le_mul_right PI (by omega)
    omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hsk
  have h5 : PI * (d * 2 ^ i) = X * u := by
    rw [← hyu, hs, hX]
    ring
  refine ⟨d * 2 ^ i, ⟨⟨?_, ?_⟩, i, rfl⟩, h5⟩
  · by_contra h
    have h6 : PI * (d * 2 ^ i) ≤ PI * TB := Nat.mul_le_mul_left PI (by omega)
    rw [mul_comm PI TB] at h6
    omega
  · by_contra h
    have h6 : PI * (2 * TB) ≤ PI * (d * 2 ^ i) := Nat.mul_le_mul_left PI (by omega)
    have h7 : X * u ≤ V2 * (2 * TA) := Nat.mul_le_mul h2.le hu2.le
    have h8 : X * u < V2 * u := Nat.mul_lt_mul_of_pos_right h2 hu
    have h9 : V2 * u ≤ V2 * (2 * TA) := Nat.mul_le_mul_left V2 hu2.le
    have h10 : V2 * (2 * TA) = 2 * (V2 * TA) := by ring
    have h11 : PI * (2 * TB) = 2 * (TB * PI) := by ring
    omega

lemma inOct_single {T d x : ℕ} (h : Rep T d x) : InOct T (cons x nil) := by
  intro y hy
  obtain rfl : y = x := by simpa [toL] using hy
  exact h.1

lemma sorted_single (x : ℕ) : SortedD (cons x nil) := List.pairwise_singleton _ _

/-- The divisors of M = P * Q strictly between P and Q are exceptional, or their codivisor is.
The exceptions are given multiplied by 2 ^ v. -/
lemma window (P Q E v s0 TA TB XU uA uB : ℕ) (ex : List ℕ) (FA FB FC : List (ℕ × ℕ × ℕ))
    (hA : ∀ t ∈ FA, t.1.Prime ∧ Lead t.1 t.2.1) (hB : ∀ t ∈ FB, t.1.Prime ∧ Lead t.1 t.2.1)
    (hC : ∀ t ∈ FC, t.1.Prime ∧ Lead t.1 t.2.1)
    (hM : 2 ^ E * (value FC * (value FA * value FB)) = P * Q) (hpos : 0 < P * Q)
    (hTA1 : TA * TA < value FA * 2 ^ s0) (hTA2 : value FA * 2 ^ s0 < TA * TA + TA)
    (hXU : (XU - 1) * (XU - 1) < 2 * (value FA * 2 ^ s0))
    (hV : TB * TB * (2 * (value FA * 2 ^ s0)) ≤ P * 2 ^ v * (P * 2 ^ v))
    (hV2 : Q * 2 ^ v * TA ≤ TB * (2 * (value FA * 2 ^ s0)))
    (hA2 : 2 * value FA ≤ TA) (hB2 : 2 * (value FC * value FB) ≤ TB)
    (huA : Rep TA 1 uA) (huB : Rep TB 1 uB)
    (hchk : ∀ uc ∈ toL (buildD (2 * TB) FC (cons uB nil)), check (2 * (value FA * 2 ^ s0))
      (P * 2 ^ v) (Q * 2 ^ v) XU (2 * TA) (2 * TB) ex FA FB uA uc = true)
    (p q : ℕ) (hpq : p * q = P * Q) (h1 : P < p) (h2 : p < Q) :
    p * 2 ^ v ∈ ex ∨ q * 2 ^ v ∈ ex := by
  have hvB : 0 < value FB := value_pos FB fun t ht => (hB t ht).1
  have hvC : 0 < value FC := value_pos FC fun t ht => (hC t ht).1
  have repA : ∀ a, a ∣ value FA → ∃ y ∈ toL (buildD (2 * TA) FA (cons uA nil)), Rep TA a y := by
    intro a ha
    have h := rep_buildD FA hA a 1 uA (cons uA nil) ha (by simp [toL]) huA (by omega)
    rwa [mul_one] at h
  -- one half: the representative u of the codivisor of the FA part is large
  have key : ∀ j c a b a2 y u : ℕ, c ∣ value FC → b ∣ value FB → a * a2 = value FA →
      Rep TA a y → Rep TA a2 u → u ∈ toL (buildD (2 * TA) FA (cons uA nil)) →
      2 * (value FA * 2 ^ s0) ≤ u * u → P < 2 ^ j * (c * (a * b)) → 2 ^ j * (c * (a * b)) < Q →
      2 ^ j * (c * (a * b)) * 2 ^ v ∈ ex := by
    intro j c a b a2 y u hc hb haa hy hu huL hPu h3 h4
    have hu0 : 0 < u := by have := hu.1; omega
    have hv0 : 0 < 2 ^ v := by positivity
    have hcb : c * b ≤ value FC * value FB :=
      Nat.mul_le_mul (Nat.le_of_dvd hvC hc) (Nat.le_of_dvd hvB hb)
    obtain ⟨b1, hb1, hb2⟩ := partner (X := 2 ^ j * (c * (a * b)) * 2 ^ v) (k := j + v) (d := c * b)
      (rep_pair haa hTA1 hTA2 hy hu) hy.2 hPu hu0 hu.1.2 hV hV2 (by omega) (by ring)
      (Nat.mul_lt_mul_of_pos_right h3 hv0) (Nat.mul_lt_mul_of_pos_right h4 hv0)
    have hc1 : value FC ≤ value FC * value FB := Nat.le_mul_of_pos_right _ hvB
    obtain ⟨uc, huc, hucr⟩ := rep_buildD FC hC c 1 uB (cons uB nil) hc (by simp [toL]) huB (by omega)
    rw [mul_one] at hucr
    have hcB : c * value FB ≤ value FC * value FB :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd hvC hc)
    obtain ⟨z, hz, hzr⟩ := rep_buildD FB hB b c uc (cons uc nil) hb (by simp [toL]) hucr (by omega)
    rw [mul_comm b c] at hzr
    obtain rfl := rep_unique hzr hb1
    have hXu : XU ≤ u := by
      by_contra h
      have h5 : u * u ≤ (XU - 1) * (XU - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h5 := scanD_sound _ _ _ XU ex _ _
      (sorted_buildD FA (fun t ht => (hA t ht).2) (inOct_single huA) (sorted_single _))
      (sorted_buildD FB (fun t ht => (hB t ht).2) (inOct_single hucr) (sorted_single _))
      (hchk uc huc) u huL hXu z hz
    have h6 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h3 hv0) hu0
    have h7 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h4 hv0) hu0
    rw [hb2] at h5
    rcases h5 with h5 | h5 | ⟨e, he, h5⟩
    · omega
    · omega
    · rwa [← Nat.eq_of_mul_eq_mul_right hu0 h5]
  have hdvd : p ∣ 2 ^ E * (value FC * (value FA * value FB)) := by
    rw [hM]
    exact ⟨q, hpq.symm⟩
  obtain ⟨j', cab, hj', hcab, rfl⟩ := (Nat.dvd_mul).mp hdvd
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hj'
  obtain ⟨c, ab, hc, hab, rfl⟩ := (Nat.dvd_mul).mp hcab
  obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).mp hab
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨y, hyL, hy⟩ := repA a ⟨a', ha'⟩
  obtain ⟨u, huL, hu⟩ := repA a' ⟨a, by rw [ha']; ring⟩
  have hyu := rep_pair ha'.symm hTA1 hTA2 hy hu
  by_cases hbig : 2 * (value FA * 2 ^ s0) ≤ u * u
  · exact Or.inl (key j c a b a' y u hc hb ha'.symm hy hu huL hbig h1 h2)
  · right
    have hbig' : 2 * (value FA * 2 ^ s0) ≤ y * y := by
      rw [← hyu] at hbig ⊢
      have h3 : u < y := by
        by_contra h
        exact hbig (Nat.mul_le_mul_right u (by omega))
      exact Nat.mul_le_mul_left y h3.le
    obtain ⟨c', hc'⟩ := hc
    obtain ⟨b', hb'⟩ := hb
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hp0 : 0 < 2 ^ j * (c * (a * b)) := by omega
    have hq : q = 2 ^ i * (c' * (a' * b')) := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      rw [hpq, ← hM, hc', ha', hb']
      ring
    have h3 : P < q := by
      by_contra h
      have h4 : 2 ^ j * (c * (a * b)) * q < Q * P :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : q ≤ P))
          (Nat.mul_lt_mul_of_pos_right h2 (Nat.pos_of_mul_pos_right hpos))
      rw [hpq, mul_comm Q P] at h4
      exact lt_irrefl _ h4
    have h4 : q < Q := by
      by_contra h
      have h5 : P * Q < 2 ^ j * (c * (a * b)) * q :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (Nat.pos_of_mul_pos_left hpos))
          (Nat.mul_le_mul_left _ (by omega : Q ≤ q))
      rw [hpq] at h5
      exact lt_irrefl _ h5
    rw [hq] at h3 h4 ⊢
    exact key i c' a' b' a u y ⟨c, by rw [hc']; ring⟩ ⟨b, by rw [hb']; ring⟩ (by rw [ha']; ring)
      hu hy hyL hbig' h3 h4

end NatList

/-- Can `r` be the product of a sublist of `l`, where `s` is the product of `l`?  (Complete search.) -/
noncomputable def subsetProd (l : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (fun _ r => Nat.beq r 1) (fun x _ ih s r =>
    (Nat.beq (r % x) 0 && (Nat.beq ((s / x) % (r / x)) 0 && ih (s / x) (r / x))) ||
      (Nat.beq ((s / x) % r) 0 && ih (s / x) r)) l

lemma subsetProd_complete (l : List ℕ) (hl : l.Nodup) (hpos : ∀ x ∈ l, 0 < x) (S : Finset ℕ)
    (hS : S ⊆ l.toFinset) : subsetProd l l.prod (∏ x ∈ S, x) = true := by
  induction l generalizing S with
  | nil =>
    obtain rfl : S = ∅ := by simpa using hS
    rfl
  | cons x xs ih =>
    have hx : 0 < x := hpos x List.mem_cons_self
    have hl' := List.nodup_cons.mp hl
    have hdvd : ∀ T : Finset ℕ, T ⊆ xs.toFinset → ∏ y ∈ T, y ∣ xs.prod := by
      intro T hT
      have h1 : ∏ y ∈ xs.toFinset, y = xs.prod := by
        simpa using List.prod_toFinset (fun y : ℕ => y) hl'.2
      rw [← h1]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hT
    have hs : (x :: xs).prod / x = xs.prod := by
      rw [List.prod_cons, Nat.mul_div_cancel_left _ hx]
    have hstep : ∀ s r, subsetProd (x :: xs) s r =
        ((Nat.beq (r % x) 0 && (Nat.beq ((s / x) % (r / x)) 0 && subsetProd xs (s / x) (r / x))) ||
          (Nat.beq ((s / x) % r) 0 && subsetProd xs (s / x) r)) := fun _ _ => rfl
    have hb0 : ∀ m : ℕ, m = 0 → Nat.beq m 0 = true := fun m hm => by rw [hm]; rfl
    rw [hstep, hs]
    by_cases hxS : x ∈ S
    · have hT : S.erase x ⊆ xs.toFinset := by
        intro y hy
        have h1 := Finset.mem_erase.mp hy
        have h2 := hS h1.2
        simp only [List.toFinset_cons, Finset.mem_insert] at h2
        exact h2.resolve_left h1.1
      have hp : ∏ y ∈ S, y = x * ∏ y ∈ S.erase x, y := (Finset.mul_prod_erase S _ hxS).symm
      rw [hp, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hx,
        hb0 _ (Nat.mod_eq_zero_of_dvd (hdvd _ hT)),
        ih hl'.2 (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) _ hT]
      rfl
    · have hT : S ⊆ xs.toFinset := by
        intro y hy
        have h2 := hS hy
        simp only [List.toFinset_cons, Finset.mem_insert] at h2
        exact h2.resolve_left (fun h => hxS (h ▸ hy))
      rw [hb0 _ (Nat.mod_eq_zero_of_dvd (hdvd _ hT)),
        ih hl'.2 (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) _ hT]
      simp

/-- The odd primes below 76 with their leading powers of two. -/
def oddPrimes : List (ℕ × ℕ) := [(3, 2), (5, 4), (7, 4), (11, 8), (13, 8), (17, 16), (19, 16),
  (23, 16), (29, 16), (31, 16), (37, 32), (41, 32), (43, 32), (47, 32), (53, 32), (59, 32), (61, 32),
  (67, 64), (71, 64), (73, 64)]

lemma oddPrimes_spec (t : ℕ × ℕ × ℕ) (h : (t.1, t.2.1) ∈ oddPrimes) :
    t.1.Prime ∧ NatList.Lead t.1 t.2.1 := by
  have key : ∀ s ∈ oddPrimes, s.1.Prime ∧ s.2 ≤ s.1 ∧ s.1 < 2 * s.2 ∧ s.2 = 2 ^ Nat.log 2 s.2 := by
    unfold oddPrimes
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    norm_num
  obtain ⟨h1, h2, h3, h4⟩ := key _ h
  exact ⟨h1, h2, h3, _, h4⟩

/-- The elementary side conditions for one value of n, all checked by evaluation. -/
def SideOk (n P Q E v s0 TA TB PI V V2 XU T2A T2B sA sB : ℕ) (uA uB : ℕ) (W ord ex : List ℕ)
    (FA FB FC : List (ℕ × ℕ × ℕ)) : Prop :=
  (W.length = n ∧ W.Nodup ∧ (∀ x ∈ W, 1 ≤ x ∧ x ≤ 2 * n) ∧ W.prod = P) ∧
  (P * Q = (2 * n).factorial ∧ P ≤ Q) ∧
  (2 ^ E * (NatList.value FC * (NatList.value FA * NatList.value FB)) = P * Q ∧
    ∀ t ∈ FC ++ (FA ++ FB), (t.1, t.2.1) ∈ oddPrimes) ∧
  (PI = 2 * (NatList.value FA * 2 ^ s0) ∧ V = P * 2 ^ v ∧ V2 = Q * 2 ^ v ∧ T2A = 2 * TA ∧
    T2B = 2 * TB) ∧
  (TA * TA < NatList.value FA * 2 ^ s0 ∧ NatList.value FA * 2 ^ s0 < TA * TA + TA ∧
    (XU - 1) * (XU - 1) < PI ∧ TB * TB * PI ≤ V * V ∧ V2 * TA ≤ TB * PI) ∧
  (2 * NatList.value FA ≤ TA ∧ 2 * (NatList.value FC * NatList.value FB) ≤ TB) ∧
  ((TA ≤ uA ∧ uA < 2 * TA ∧ uA = 1 * 2 ^ sA) ∧ (TB ≤ uB ∧ uB < 2 * TB ∧ uB = 1 * 2 ^ sB)) ∧
  (ex = [] ∨ (ord.Nodup ∧ (∀ x ∈ List.range (2 * n + 1), x ≤ 1 ∨ x ∈ ord) ∧ (∀ x ∈ ord, 0 < x) ∧
    ∀ e ∈ ex, e % 2 ^ v ≠ 0 ∨ subsetProd ord ord.prod (e / 2 ^ v) = false))

noncomputable instance (n P Q E v s0 TA TB PI V V2 XU T2A T2B sA sB : ℕ) (uA uB : ℕ)
    (W ord ex : List ℕ) (FA FB FC : List (ℕ × ℕ × ℕ)) :
    Decidable (SideOk n P Q E v s0 TA TB PI V V2 XU T2A T2B sA sB uA uB W ord ex FA FB FC) := by
  unfold SideOk
  infer_instance

lemma balanced (n P Q E v s0 TA TB PI V V2 XU T2A T2B sA sB : ℕ) (uA uB : ℕ) (W ord ex : List ℕ)
    (FA FB FC : List (ℕ × ℕ × ℕ))
    (hside : SideOk n P Q E v s0 TA TB PI V V2 XU T2A T2B sA sB uA uB W ord ex FA FB FC)
    (hchk : ∀ uc ∈ NatList.toL (NatList.buildD T2B FC (NatList.cons uB NatList.nil)),
      NatList.check PI V V2 XU T2A T2B ex FA FB uA uc = true)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * n))
    (hopt : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) S ≤ OMA.S_oeis_a352813.diff (2 * n) T) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) ∧ T.card = n ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  obtain ⟨⟨hWl, hWn, hWr, hWp⟩, ⟨hPQ, hle⟩, ⟨hval, hprime⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hTA1, hTA2, hXU, hV, hV2⟩, ⟨hA2, hB2⟩, ⟨⟨huA1, huA2, huA3⟩, huB1, huB2, huB3⟩, hex⟩ := hside
  have hpr : ∀ t ∈ FC ++ (FA ++ FB), t.1.Prime ∧ NatList.Lead t.1 t.2.1 :=
    fun t ht => oddPrimes_spec t (hprime t ht)
  have hWs : W.toFinset ⊆ Finset.Icc 1 (2 * n) := by
    intro x hx
    exact Finset.mem_Icc.mpr (hWr x (List.mem_toFinset.mp hx))
  have hWc : W.toFinset.card = n := by rw [List.toFinset_card_of_nodup hWn, hWl]
  have hWpr : ∏ x ∈ W.toFinset, x = P := by
    rw [← hWp]
    simpa using List.prod_toFinset (fun y : ℕ => y) hWn
  have hfac : ∏ x ∈ Finset.Icc 1 (2 * n), x = (2 * n).factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    rfl
  have hpos : 0 < P * Q := by rw [hPQ]; exact Nat.factorial_pos _
  have hprodS : (∏ x ∈ S, x) * ∏ x ∈ Finset.Icc 1 (2 * n) \ S, x = P * Q := by
    rw [hPQ, ← hfac, mul_comm]
    exact Finset.prod_sdiff hS
  have hprodW : P * ∏ x ∈ Finset.Icc 1 (2 * n) \ W.toFinset, x = P * Q := by
    rw [hPQ, ← hfac, mul_comm, ← hWpr]
    exact Finset.prod_sdiff hWs
  have hWQ : ∏ x ∈ Finset.Icc 1 (2 * n) \ W.toFinset, x = Q :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right hpos) hprodW
  have hdiff : ∀ T : Finset ℕ, OMA.S_oeis_a352813.diff (2 * n) T =
      Int.natAbs (((∏ x ∈ T, x : ℕ) : ℤ) - ((∏ x ∈ Finset.Icc 1 (2 * n) \ T, x : ℕ) : ℤ)) := by
    intro T
    unfold OMA.S_oeis_a352813.diff
    push_cast
    rfl
  have hoptW := hopt _ hWs
  rw [hdiff, hdiff, hWpr, hWQ] at hoptW
  -- exceptional numbers are not subset products
  have hnot : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) → (∏ x ∈ T, x) * 2 ^ v ∉ ex := by
    intro T hT hmem
    rcases hex with rfl | ⟨hon, hor, hop, hoe⟩
    · simp at hmem
    · have h1 : T.erase 1 ⊆ ord.toFinset := by
        intro y hy
        have h2 := Finset.mem_erase.mp hy
        have h3 := Finset.mem_Icc.mp (hT h2.2)
        rcases hor y (List.mem_range.mpr (by omega)) with h4 | h4
        · omega
        · exact List.mem_toFinset.mpr h4
      have h2 : ∏ x ∈ T.erase 1, x = ∏ x ∈ T, x := Finset.prod_erase T rfl
      have h3 := subsetProd_complete ord hon hop _ h1
      rcases hoe _ hmem with h4 | h4
      · exact h4 (Nat.mul_mod_left _ _)
      · rw [Nat.mul_div_cancel _ (by positivity), ← h2, h3] at h4
        exact absurd h4 (by simp)
  generalize hp : ∏ x ∈ S, x = p at *
  generalize hq : ∏ x ∈ Finset.Icc 1 (2 * n) \ S, x = q at *
  by_cases h1 : p = P
  · exact ⟨W.toFinset, hWs, hWc, by rw [hWpr, h1]⟩
  by_cases h2 : p = Q
  · refine ⟨Finset.Icc 1 (2 * n) \ W.toFinset, Finset.sdiff_subset, ?_, by rw [hWQ, h2]⟩
    rw [Finset.card_sdiff_of_subset hWs, Nat.card_Icc, hWc]
    omega
  exfalso
  have hP0 : 0 < P := Nat.pos_of_mul_pos_right hpos
  have hQ0 : 0 < Q := Nat.pos_of_mul_pos_left hpos
  have h3 : P < p := by
    by_contra h
    have h4 : p < P := by omega
    have h5 : Q < q := by
      by_contra h5
      have h6 : p * q < P * Q :=
        lt_of_le_of_lt (Nat.mul_le_mul_left p (by omega : q ≤ Q)) (Nat.mul_lt_mul_of_pos_right h4 hQ0)
      omega
    omega
  have h4 : p < Q := by
    by_contra h
    have h4 : Q < p := by omega
    have h5 : q < P := by
      by_contra h5
      have h6 : P * Q < p * q :=
        lt_of_lt_of_le (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right h4 hP0)
          (Nat.mul_le_mul_left p (by omega : P ≤ q))
      omega
    omega
  rcases NatList.window P Q E v s0 TA TB XU uA uB ex FA FB FC
      (fun t ht => hpr t (List.mem_append_right _ (List.mem_append_left _ ht)))
      (fun t ht => hpr t (List.mem_append_right _ (List.mem_append_right _ ht)))
      (fun t ht => hpr t (List.mem_append_left _ ht)) hval hpos hTA1 hTA2 hXU hV hV2 hA2 hB2
      ⟨⟨huA1, huA2⟩, sA, huA3⟩ ⟨⟨huB1, huB2⟩, sB, huB3⟩ hchk p q hprodS h3 h4 with h5 | h5
  · exact hnot S hS (by rw [hp]; exact h5)
  · exact hnot _ Finset.sdiff_subset (by rw [hq]; exact h5)

set_option maxHeartbeats 0 in
def window_38_0 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    2359529823056816990928706792094162873944285118464 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_1 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    2336103412899476161880003399792142785378225487872 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_2 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    2307145895259184147730719269615108887962709917696 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_3 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    2231501767545768274034630113234285645734424346624 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_4 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    2226598565419813216791878240426886092313621168128 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_5 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    2126900122192060386189256826676428506090623205376 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_6 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1936044769596735680688208765769535666232066310144 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_7 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1849356197823747515881274044914183322967943938048 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_8 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1845292671021888695655948979874088681877438201856 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_9 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1784791271971990705634442455943790692307686129664 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_10 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1762667626050759351074339324058830979703821565952 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_11 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1745167116256212444564019169144370178012003434496 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_12 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1704875244868767241203049510155262750861073317888 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_13 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1701129181098303641307827965821425503605763342336 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_14 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1697354318550562788548566589167812090943181422592 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_15 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1667025305080561141076078012317010319295048056832 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_16 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1663362407681702486225080770590727825917690773504 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_17 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1624959217765543776771656564366734809414460506112 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_18 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1621353378913970424882212861294626474930800164864 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_19 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1617790834868505157835352530300570899180219793408 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_20 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1608825935298695847332455171554966257854815666176 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_21 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1603287074822296735569922884152896723598429913088 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_22 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1588883493904909837588136855489650460578092679168 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_23 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1564748512413800070693209824389076771338245373952 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_24 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1545352439277378061215859133421440858918418907136 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_25 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1536788953121142301929509417604743888100122427392 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_26 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1533412219581569479488746335388327214517871181824 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_27 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1531498101322790911589180068444558064332828573696 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_28 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1530009526580788992494482559249858786202304380928 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_29 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1528132993190001576090082748958229689679753510912 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_30 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1494685146186316485438289981505983781576831401984 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_31 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1491400925894403192379465613870838797681765122048 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_32 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1478030272101804803103522658828451667067302576128 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_33 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1464751970943588756526563663654521518345429188608 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_34 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1461501637330902918203684832716283019655932542976 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_35 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1459709127823285087608437252736219405067227234304 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_36 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1458290330022314508471303689285021655599071363072 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_37 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1445216518149675930654578374447681553666190344192 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_38 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1424621779958832900183370138622890791815417430016 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_39 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1411849812156947871621275375597326965556826341376 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_40 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1410477532316664852455851109308463568530249351168 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_41 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1408747603097032702958045034195867995173522767872 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_42 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1405621545049684809266781706654594387812322115584 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_43 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1392993748081016843912887106182707253109560705024 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_44 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1380505330769839694953627103950024170666211672064 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_45 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1377471993861409871405145013145446480838087671808 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_46 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1347321821914426127719021955160323408745312813056 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_47 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1345669352212090940139028092366202264046350106624 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_48 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1344361397989321187496983088559629338755393912832 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_49 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1342683266913131758105582525759612549552068886528 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_50 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1339733035125480833832401314155160275883619516416 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_51 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1332308977669232498572189438943956432286019223552 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_52 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1315794143390003459252675833452366787666232999936 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_53 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1295807361842678183542814385822204201264484450304 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_54 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1284166111512187402982192801012183248960376274944 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_55 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1279744988776578706944383344864630711291815657472 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_56 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1272653351803445968785374986453928532332913885184 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_57 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1269856994340987225201618058993458474522612072448 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_58 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1267039139199715884409493369378789307323783315456 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_59 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1237786136685543339503583890934642819118313504768 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_60 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1235066391756302643689244961486788379330211741696 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_61 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1212997725937659438998560533963900632379808546816 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_62 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1210306043414653979137426502093171875652569137152 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_38_63 : PLift (NatList.check
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13,
    8, 5), (29, 16, 2)] [(7, 4, 11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32,
    2), (41, 32, 1), (43, 32, 1), (47, 32, 1)] 182687704666362864775460604089535377456991567872
    1207646679549729202327798367689158558542980972544 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_38 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 38)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 38) → OMA.S_oeis_a352813.diff (2 * 38) S ≤ OMA.S_oeis_a352813.diff (2 * 38) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 38) ∧ T.card = 38 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 38 43422283468843104403796316275621666332560563952943104000
    43422283469245780397246591832963592474656000000000000000 73 132 166
    99374754981616023702131764059184319596965202606
    1189504308112085068941131487072391950311781553497
    19750683855312437438570089293438151219404606530951622636974493297955634675712000000000000000000
    236413398334237917874820646372795064558177013666858731617960690504553838465937237782543990784000
    236413398336430294517276647663770488041723376971953336715043655791018914061746176000000000000000
    140537126252504670455590079064061712323449190678
    198749509963232047404263528118368639193930405212
    2379008616224170137882262974144783900623563106994 157 160
    182687704666362864775460604089535377456991567872
    1461501637330902918203684832716283019655932542976 [2, 4, 6, 8, 12, 13, 14, 16, 17, 19, 20,
    23, 24, 29, 31, 32, 33, 34, 36, 39, 40, 43, 44, 46, 47, 48, 49, 51, 52, 53, 60, 61, 64, 66,
    67, 68, 72, 73] [] [] [(3, 2, 35), (5, 4, 18), (11, 8, 6), (13, 8, 5), (29, 16, 2)] [(7, 4,
    11), (17, 16, 4), (19, 16, 4), (23, 16, 3), (31, 16, 2), (37, 32, 2), (41, 32, 1), (43, 32,
    1), (47, 32, 1)] [(53, 32, 1), (59, 32, 1), (61, 32, 1), (67, 64, 1), (71, 64, 1), (73, 64,
    1)] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.buildD 2379008616224170137882262974144783900623563106994 [(53, 32,
    1), (59, 32, 1), (61, 32, 1), (67, 64, 1), (71, 64, 1), (73, 64, 1)] (NatList.cons
    1461501637330902918203684832716283019655932542976 NatList.nil)) =
    [2359529823056816990928706792094162873944285118464,
    2336103412899476161880003399792142785378225487872,
    2307145895259184147730719269615108887962709917696,
    2231501767545768274034630113234285645734424346624,
    2226598565419813216791878240426886092313621168128,
    2126900122192060386189256826676428506090623205376,
    1936044769596735680688208765769535666232066310144,
    1849356197823747515881274044914183322967943938048,
    1845292671021888695655948979874088681877438201856,
    1784791271971990705634442455943790692307686129664,
    1762667626050759351074339324058830979703821565952,
    1745167116256212444564019169144370178012003434496,
    1704875244868767241203049510155262750861073317888,
    1701129181098303641307827965821425503605763342336,
    1697354318550562788548566589167812090943181422592,
    1667025305080561141076078012317010319295048056832,
    1663362407681702486225080770590727825917690773504,
    1624959217765543776771656564366734809414460506112,
    1621353378913970424882212861294626474930800164864,
    1617790834868505157835352530300570899180219793408,
    1608825935298695847332455171554966257854815666176,
    1603287074822296735569922884152896723598429913088,
    1588883493904909837588136855489650460578092679168,
    1564748512413800070693209824389076771338245373952,
    1545352439277378061215859133421440858918418907136,
    1536788953121142301929509417604743888100122427392,
    1533412219581569479488746335388327214517871181824,
    1531498101322790911589180068444558064332828573696,
    1530009526580788992494482559249858786202304380928,
    1528132993190001576090082748958229689679753510912,
    1494685146186316485438289981505983781576831401984,
    1491400925894403192379465613870838797681765122048,
    1478030272101804803103522658828451667067302576128,
    1464751970943588756526563663654521518345429188608,
    1461501637330902918203684832716283019655932542976,
    1459709127823285087608437252736219405067227234304,
    1458290330022314508471303689285021655599071363072,
    1445216518149675930654578374447681553666190344192,
    1424621779958832900183370138622890791815417430016,
    1411849812156947871621275375597326965556826341376,
    1410477532316664852455851109308463568530249351168,
    1408747603097032702958045034195867995173522767872,
    1405621545049684809266781706654594387812322115584,
    1392993748081016843912887106182707253109560705024,
    1380505330769839694953627103950024170666211672064,
    1377471993861409871405145013145446480838087671808,
    1347321821914426127719021955160323408745312813056,
    1345669352212090940139028092366202264046350106624,
    1344361397989321187496983088559629338755393912832,
    1342683266913131758105582525759612549552068886528,
    1339733035125480833832401314155160275883619516416,
    1332308977669232498572189438943956432286019223552,
    1315794143390003459252675833452366787666232999936,
    1295807361842678183542814385822204201264484450304,
    1284166111512187402982192801012183248960376274944,
    1279744988776578706944383344864630711291815657472,
    1272653351803445968785374986453928532332913885184,
    1269856994340987225201618058993458474522612072448,
    1267039139199715884409493369378789307323783315456,
    1237786136685543339503583890934642819118313504768,
    1235066391756302643689244961486788379330211741696,
    1212997725937659438998560533963900632379808546816,
    1210306043414653979137426502093171875652569137152,
    1207646679549729202327798367689158558542980972544] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨window_38_0.down, window_38_1.down, window_38_2.down, window_38_3.down, window_38_4.down,
    window_38_5.down, window_38_6.down, window_38_7.down, window_38_8.down, window_38_9.down,
    window_38_10.down, window_38_11.down, window_38_12.down, window_38_13.down,
    window_38_14.down, window_38_15.down, window_38_16.down, window_38_17.down,
    window_38_18.down, window_38_19.down, window_38_20.down, window_38_21.down,
    window_38_22.down, window_38_23.down, window_38_24.down, window_38_25.down,
    window_38_26.down, window_38_27.down, window_38_28.down, window_38_29.down,
    window_38_30.down, window_38_31.down, window_38_32.down, window_38_33.down,
    window_38_34.down, window_38_35.down, window_38_36.down, window_38_37.down,
    window_38_38.down, window_38_39.down, window_38_40.down, window_38_41.down,
    window_38_42.down, window_38_43.down, window_38_44.down, window_38_45.down,
    window_38_46.down, window_38_47.down, window_38_48.down, window_38_49.down,
    window_38_50.down, window_38_51.down, window_38_52.down, window_38_53.down,
    window_38_54.down, window_38_55.down, window_38_56.down, window_38_57.down,
    window_38_58.down, window_38_59.down, window_38_60.down, window_38_61.down,
    window_38_62.down, window_38_63.down⟩

end OctaveSplit

theorem OMA.solution : OMA.R_oeis_a352813_R2_H2_R1.H3 := by
  intro n hn hn2 S hS hopt _
  obtain rfl : n = 38 := by omega
  exact OctaveSplit.balanced_38 S hS hopt
