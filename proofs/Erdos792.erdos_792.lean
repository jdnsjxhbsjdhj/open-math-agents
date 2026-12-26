import FormalConjectures.ErdosProblems.«792»

/-!
# The Schur-free excess by two sign layers and sparse triangular systems

We separate zero, which cannot lie in a sum-free subset. A host of size n+1 can
then be treated using n nonzero labels. Sort the
distinct absolute values. Only equations i+j=k on the positive magnitudes with
i ≤ j < k are needed. Here the equation refers to the values at the indicated indices.

The fraction-free integer pivot method and separating projection adapt our solution
of Erdős 787. Background for finite linear encoding there includes Choi (1971)
and the finite box observation of @mariebks. For the present problem we need
diagonal summands and only forbid triples internal to the selected subset.

In addition to the finite formula, we prove two tests on one layer that rule out
or guarantee a requested selection size. They coincide at both extremes of the
number of paired magnitudes. The intermediate case uses support contraction
on the two sign layers. This yields the exact excess for every n. The evaluation
is costly and does not identify an elementary asymptotic scale.
-/

/-
## Encoding additive incidences by short certificates

An input to the decoder is an unordered set of at most n triples.
Sweep the n columns, pivoting on the first nonzero residual in each column and using
fraction-free elimination. The pivots suffice to reconstruct the entire incidence pattern.
Conversely, a finite separation argument realizes every decoded pattern on the integer line.
-/

open Finset

namespace SchurSweep

abbrev Row (n : ℕ) := Fin n ×ₗ Fin n ×ₗ Fin n
abbrev Table (n : ℕ) := Fin n → Fin n → ℤ
variable {n : ℕ}

def row (i j k : Fin n) : Row n := toLex (i, toLex (j, k))

def resid {G : Type*} [Add G] [Sub G] (x : Fin n → G) (r : Row n) : G :=
  x (ofLex r).1 + x (ofLex (ofLex r).2).1 - x (ofLex (ofLex r).2).2

def active (S : Finset (Row n)) (P : Table n) (t : Fin n) : Finset (Row n) :=
  S.filter fun r => resid P r t ≠ 0

def cache (P : Table n) : Table n :=
  let z := Vector.ofFn fun i => Vector.ofFn (P i)
  fun i j => (z.get i).get j

lemma cache_eq (P : Table n) : cache P = P := by
  funext i j
  simp [cache]

def cancel (P : Table n) (t : Fin n) (v : Fin n → ℤ) : Table n :=
  cache fun i j => v t * P i j - P i t * v j

def step (S : Finset (Row n)) (P : Table n) (t : Fin n) : Table n :=
  if h : (active S P t).Nonempty then cancel P t (resid P ((active S P t).min' h))
  else P

def sweep (S : Finset (Row n)) (P : Table n) (L : List (Fin n)) : Table n :=
  L.foldl (step S) P

def decode (S : Finset (Row n)) : Table n :=
  sweep S (fun i j => if i = j then 1 else 0) (List.finRange n)

/-- Only one input row per column needs to be retained, even for exact reproduction
of the integer output, independently of the linear dependencies among the rows. -/
lemma compress_step (S : Finset (Row n)) (P : Table n) (t : Fin n) :
    ∃ U ⊆ S, U.card ≤ 1 ∧ (U.card = 1 → ∀ i, step S P t i t = 0) ∧
      ∀ V, U ⊆ V → V ⊆ S → step V P t = step S P t := by
  have mono : ∀ V ⊆ S, active V P t ⊆ active S P t :=
    fun _ h => filter_subset_filter _ h
  unfold step
  by_cases h : (active S P t).Nonempty
  · let a := (active S P t).min' h
    have ha : a ∈ active S P t := min'_mem _ h
    refine ⟨{a}, singleton_subset_iff.mpr (mem_filter.mp ha).1, by simp, ?_, ?_⟩
    · intro _ i
      rw [dif_pos h, cancel, cache_eq]
      ring
    intro V hV hVS
    have hv : a ∈ active V P t :=
      mem_filter.mpr ⟨singleton_subset_iff.mp hV, (mem_filter.mp ha).2⟩
    have hne : (active V P t).Nonempty := ⟨a, hv⟩
    have he : (active V P t).min' hne = (active S P t).min' h :=
      le_antisymm (min'_le _ a hv) (min'_subset hne (mono V hVS))
    rw [dif_pos hne, dif_pos h, he]
  · refine ⟨∅, empty_subset _, by simp, by simp, ?_⟩
    intro V _ hVS
    have hv : ¬ (active V P t).Nonempty := fun hv => h (hv.mono (mono V hVS))
    rw [dif_neg hv, dif_neg h]

lemma keep_blank (S : Finset (Row n)) (P : Table n) (L : List (Fin n)) (j : Fin n)
    (h : ∀ i, P i j = 0) : ∀ i, sweep S P L i j = 0 := by
  induction L generalizing P with
  | nil => exact h
  | cons t L ih =>
    apply ih (step S P t)
    intro i
    unfold step
    split
    · simp [cancel, cache_eq, resid, h]
    · exact h i

lemma compress (S : Finset (Row n)) (P : Table n) (L : List (Fin n)) :
    ∃ U ⊆ S, U.card ≤ L.length ∧
      (U.card = L.length → ∀ j ∈ L, ∀ i, sweep S P L i j = 0) ∧
      ∀ V, U ⊆ V → V ⊆ S → sweep V P L = sweep S P L := by
  induction L generalizing P with
  | nil => exact ⟨∅, empty_subset _, by simp, by simp, fun _ _ _ => rfl⟩
  | cons t L ih =>
    obtain ⟨A, hA, ha, za, ea⟩ := compress_step S P t
    obtain ⟨B, hB, hb, zb, eb⟩ := ih (step S P t)
    refine ⟨A ∪ B, union_subset hA hB, ?_, ?_, ?_⟩
    · have := card_union_le A B
      simp only [List.length_cons]
      omega
    · intro he j hj
      have := card_union_le A B
      simp only [List.length_cons] at he
      rcases List.mem_cons.mp hj with rfl|hj
      · exact keep_blank S _ L _ (za (by omega))
      · exact zb (by omega) j hj
    · intro V hV hv
      change sweep V (step V P t) L = sweep S (step S P t) L
      rw [ea V (union_subset_iff.mp hV).1 hv, eb V (union_subset_iff.mp hV).2 hv]

lemma resid_cancel (P : Table n) (t : Fin n) (v : Fin n → ℤ) (r : Row n) (j : Fin n) :
    resid (cancel P t v) r j = v t * resid P r j - resid P r t * v j := by
  simp only [resid, Pi.sub_apply, Pi.add_apply, cancel, cache_eq]
  ring

lemma step_zero (S : Finset (Row n)) (P : Table n) (t : Fin n) :
    ∀ r ∈ S, resid (step S P t) r t = 0 := by
  intro r hr
  unfold step
  split
  · rw [resid_cancel, mul_comm, sub_self]
  · by_contra hn
    exact (by assumption : ¬ (active S P t).Nonempty) ⟨r, mem_filter.mpr ⟨hr,hn⟩⟩

lemma step_keeps (S : Finset (Row n)) (P : Table n) (t j : Fin n)
    (h : ∀ r ∈ S, resid P r j = 0) :
    ∀ r ∈ S, resid (step S P t) r j = 0 := by
  intro r hr
  unfold step
  split
  next hv =>
    have hm := (mem_filter.mp (min'_mem (active S P t) hv)).1
    rw [resid_cancel, h r hr, h _ hm, mul_zero, mul_zero, sub_zero]
  · exact h r hr

lemma sweep_zero (S : Finset (Row n)) (P : Table n) (L : List (Fin n)) (j : Fin n)
    (h : j ∈ L ∨ ∀ r ∈ S, resid P r j = 0) :
    ∀ r ∈ S, resid (sweep S P L) r j = 0 := by
  induction L generalizing P with
  | nil => exact h.resolve_left (by simp)
  | cons t L ih =>
    apply ih (step S P t)
    rcases h with h|h
    · rcases List.mem_cons.mp h with rfl|h
      · exact Or.inr (step_zero _ _ _)
      · exact Or.inl h
    · exact Or.inr (step_keeps S P t j h)

lemma decode_zero (S : Finset (Row n)) (r : Row n) (hr : r ∈ S) : resid (decode S) r = 0 := by
  funext j
  exact sweep_zero S _ _ j (Or.inl (List.mem_finRange j)) r hr

def dot (x : Fin n → ℝ) (u : Fin n → ℤ) := ∑ j, (u j : ℝ) * x j

lemma dot_resid (x : Fin n → ℝ) (P : Table n) (r : Row n) :
    dot x (resid P r) = resid (fun i => dot x (P i)) r := by
  simp only [dot, resid, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, sub_mul,
    add_mul, sum_sub_distrib, sum_add_distrib]

lemma dot_cancel (x : Fin n → ℝ) (P : Table n) (t : Fin n) (v : Fin n → ℤ) (i : Fin n) :
    dot x (cancel P t v i) = (v t : ℝ) * dot x (P i) - (P i t : ℝ) * dot x v := by
  simp only [dot, cancel, cache_eq, Int.cast_sub, Int.cast_mul, sub_mul, mul_assoc, sum_sub_distrib,
    mul_sum]

def Models (x : Fin n → ℝ) (P : Table n) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∀ i, dot x (P i) = c * x i

lemma models_step {x : Fin n → ℝ} {S : Finset (Row n)} {P : Table n} (t : Fin n)
    (hS : ∀ r ∈ S, resid x r = 0) (hP : Models x P) : Models x (step S P t) := by
  unfold step
  split
  next h =>
    let r := (active S P t).min' h
    obtain ⟨hr, hn⟩ : r ∈ S ∧ resid P r t ≠ 0 := mem_filter.mp (min'_mem _ h)
    obtain ⟨c, hc, he⟩ := hP
    have hv : dot x (resid P r) = 0 := by
      rw [dot_resid]
      simp only [resid, he, ← mul_add, ← mul_sub]
      rw [show x (ofLex r).1 + x (ofLex (ofLex r).2).1 - x (ofLex (ofLex r).2).2 = 0
        from hS r hr, mul_zero]
    refine ⟨(resid P r t : ℝ) * c, mul_ne_zero (by exact_mod_cast hn) hc, fun i => ?_⟩
    rw [dot_cancel, he i, hv, mul_zero, sub_zero, mul_assoc]
  · exact hP

lemma models_sweep {x : Fin n → ℝ} {S : Finset (Row n)} {P : Table n} (L : List (Fin n))
    (hS : ∀ r ∈ S, resid x r = 0) (hP : Models x P) : Models x (sweep S P L) := by
  induction L generalizing P with
  | nil => exact hP
  | cons t L ih => exact ih (models_step t hS hP)

lemma model_decode {x : Fin n → ℝ} {S : Finset (Row n)} (hS : ∀ r ∈ S, resid x r = 0) :
    Models x (decode S) := by
  apply models_sweep _ hS
  exact ⟨1, one_ne_zero, fun i => by simp [dot, ite_mul]⟩

end SchurSweep

/- Exact characterization of incidence tables. -/
open Finset

namespace SchurSweep

variable {n : ℕ}

def idot (w v : Fin n → ℤ) : ℤ := ∑ j, w j * v j

/-- Choose one of m+1 distinct integers away from at most m forbidden values. -/
lemma slope (S : Finset (Fin n → ℤ)) (w : Fin n → ℤ) (t : Fin n) :
    ∃ k : ℕ, k ≤ S.card ∧ ∀ v ∈ S, v t ≠ 0 → idot w v + (k : ℤ) * v t ≠ 0 := by
  by_contra! h
  have hh (k : Fin (S.card + 1)) := h k.val (by omega)
  choose v hv hn he using hh
  let f : Fin (S.card + 1) → S := fun k => ⟨v k, hv k⟩
  obtain ⟨a,b,hab,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hva : v a = v b := congrArg Subtype.val eq
  have e := he a
  rw [hva] at e
  have em : (a.val : ℤ) * v b t = (b.val : ℤ) * v b t :=
    add_left_cancel (e.trans (he b).symm)
  exact hab (Fin.ext (by exact_mod_cast mul_right_cancel₀ (hn b) em))

/-- In particular, there is no denominator or genericity assumption on an integer
specialization. The coefficients may all be chosen between zero and the number of tests. -/
lemma avoid (S : Finset (Fin n → ℤ)) (T : Finset (Fin n)) :
    ∃ w : Fin n → ℤ, (∀ i, 0 ≤ w i ∧ w i ≤ S.card) ∧ (∀ i ∉ T, w i = 0) ∧
      ∀ v ∈ S, (∃ i ∈ T, v i ≠ 0) → idot w v ≠ 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert t T ht ih =>
    obtain ⟨w,hb,hz,ha⟩ := ih
    obtain ⟨k,hk,hv⟩ := slope S w t
    refine ⟨fun i => w i + if i = t then (k : ℤ) else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = t
      · simp [hi, hz t ht, hk]
      · simpa [hi] using hb i
    · intro i hi
      simp only [mem_insert, not_or] at hi
      simp [hi.1, hz i hi.2]
    · intro v hmem he
      simp only [idot, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
        mem_univ, if_true]
      by_cases hh : v t = 0
      · rw [hh, mul_zero, add_zero]
        apply ha v hmem
        obtain ⟨j,hj,hne⟩ := he
        rcases mem_insert.mp hj with rfl|hj
        · exact (hne hh).elim
        · exact ⟨j,hj,hne⟩
      · exact hv v hmem hh

def diagram {G : Type*} [Add G] [Sub G] [Zero G] [DecidableEq G]
    (x : Fin n → G) : Finset (Row n) :=
  univ.filter fun r => resid x r = 0

lemma mem_diagram {G : Type*} [Add G] [Sub G] [Zero G] [DecidableEq G]
    {x : Fin n → G} {r : Row n} : r ∈ diagram x ↔ resid x r = 0 := by
  simp [diagram]

lemma mem_row {G : Type*} [AddGroup G] [DecidableEq G] {x : Fin n → G}
    {i j k : Fin n} : row i j k ∈ diagram x ↔ x i + x j = x k := by
  rw [mem_diagram, resid, sub_eq_zero]
  rfl

lemma diagram_cast (x : Fin n → ℤ) : diagram (fun i => (x i : ℝ)) = diagram x := by
  ext r
  simp only [mem_diagram, resid, ← Int.cast_add, ← Int.cast_sub, Int.cast_eq_zero]

end SchurSweep

namespace SchurSweep
abbrev Block (n : ℕ) := Vector (Vector ℤ n) n

variable {n : ℕ}

def pack (P : Table n) : Block n := Vector.ofFn fun i => Vector.ofFn (P i)
def read (M : Block n) : Table n := fun i j => (M.get i).get j

lemma read_pack (P : Table n) : read (pack P) = P := cache_eq P

def update (S : Finset (Row n)) (M : Block n) (t : Fin n) : Block n :=
  let P := read M
  let A := active S P t
  if h : A.Nonempty then
    let v := resid P (A.min' h)
    pack fun i j => v t * P i j - P i t * v j
  else M

lemma read_update (S : Finset (Row n)) (M : Block n) (t : Fin n) :
    read (update S M t) = step S (read M) t := by
  unfold step update
  dsimp only
  split
  · rw [read_pack, cancel, cache_eq]
  · rfl

lemma read_iter (S : Finset (Row n)) (M : Block n) (L : List (Fin n)) :
    read (L.foldl (update S) M) = sweep S (read M) L := by
  induction L generalizing M with
  | nil => rfl
  | cons t L ih =>
    rw [List.foldl_cons, ih, read_update]
    rfl

def matrix (S : Finset (Row n)) : Block n :=
  (List.finRange n).foldl (update S) (pack (fun i j => if i = j then 1 else 0))

lemma read_matrix (S : Finset (Row n)) : read (matrix S) = decode S := by
  rw [matrix,read_iter,read_pack,decode]

end SchurSweep


/- Degree coefficients for arbitrary systems of forbidden supports, allowing singletons. -/

open Finset

namespace SignedSchur
variable {V : Type*} [LinearOrder V]

def Safe (C : Finset (Finset V)) (B : Finset V) : Prop := ∀ E ∈ C, ¬ E ⊆ B

def contract (C : Finset (Finset V)) (i : V) : Finset (Finset V) :=
  C.image fun E => E.erase i

lemma safe_contract (C : Finset (Finset V)) (B : Finset V) (i : V) :
    Safe (contract C i) B ↔ Safe C (insert i B) := by
  simp [Safe, contract, subset_insert_iff]

def coeff : ℕ → Finset (Finset V) → Finset V → ℕ
  | 0, C, _ => if ∅ ∈ C then 0 else 1
  | k+1, C, W => ∑ i ∈ W, coeff k (contract C i) (W.filter (i < ·))

lemma coeff_pos (k : ℕ) (C : Finset (Finset V)) (W : Finset V) :
    0 < coeff k C W ↔ ∃ B ⊆ W, k ≤ B.card ∧ Safe C B := by
  induction k generalizing C W with
  | zero =>
    by_cases h : ∅ ∈ C
    · rw [coeff,if_pos h]
      exact iff_of_false (lt_irrefl 0) (fun ⟨B,_,_,hee⟩ => hee ∅ h (empty_subset B))
    · rw [coeff,if_neg h]
      refine iff_of_true zero_lt_one ⟨∅,empty_subset _,le_rfl,?_⟩
      intro E he hE
      exact h ((Subset.antisymm hE (empty_subset _)) ▸ he)
  | succ k ih =>
    rw [coeff, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    constructor
    · rintro ⟨i,hi,hc⟩
      obtain ⟨B,hB,hk,hg⟩ := (ih _ _).mp hc
      have hn : i ∉ B := fun hh => lt_irrefl i (mem_filter.mp (hB hh)).2
      refine ⟨insert i B, insert_subset hi (hB.trans (filter_subset _ _)), ?_,
        (safe_contract _ _ _).mp hg⟩
      rw [card_insert_of_notMem hn]
      exact Nat.succ_le_succ hk
    · rintro ⟨B,hB,hk,hg⟩
      have hn : B.Nonempty := card_pos.mp (by omega)
      let i := B.min' hn
      have hi : i ∈ B := min'_mem _ _
      refine ⟨i,hB hi,(ih _ _).mpr ⟨B.erase i, ?_, ?_, ?_⟩⟩
      · intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact mem_filter.mpr ⟨hB hj, lt_of_le_of_ne (min'_le _ j hj) hne.symm⟩
      · rw [card_erase_of_mem hi]
        omega
      · rwa [safe_contract, insert_erase hi]

variable [Fintype V] {G : Type*} [Add G]

def Clean (x : V → G) (B : Finset V) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B, x i + x j ≠ x k

def edges [DecidableEq G] (x : V → G) : Finset (Finset V) :=
  (univ.filter (fun p : V × V × V => x p.1 + x p.2.1 = x p.2.2)).image fun p =>
    {p.1, p.2.1, p.2.2}

lemma safe_edges [DecidableEq G] (x : V → G) (B : Finset V) :
    Safe (edges x) B ↔ Clean x B := by
  constructor
  · intro h i hi j hj k hk he
    exact h {i,j,k} (mem_image.mpr ⟨(i,j,k),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩)
      (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)))
  · intro h E he hE
    obtain ⟨⟨i,j,k⟩,hp,rfl⟩ := mem_image.mp he
    exact h i (hE (by simp)) j (hE (by simp)) k (hE (by simp)) (mem_filter.mp hp).2

lemma on_line {V : Type*} (x : V → ℤ) (B : Finset V) :
    IsSumFree (B.image x : Set ℤ) ↔ Clean x B := by
  rw [isSumFree_iff]
  constructor
  · intro h i hi j hj k hk he
    exact h (x i) (mem_image_of_mem _ hi) (x j) (mem_image_of_mem _ hj)
      (mem_image.mpr ⟨k,hk,he.symm⟩)
  · intro h a ha b hb hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨k,hk,he⟩ := mem_image.mp hc
    exact h i hi j hj k hk he.symm

end SignedSchur
/- One triangular incidence table suffices for both sign layers. -/

open Finset SchurSweep

namespace SignedSchur
variable {m n : ℕ}

abbrev Slot (m : ℕ) := Fin m ×ₗ Bool

def sign {G : Type*} [Neg G] (x : Fin m → G) (u : Slot m) : G :=
  if (ofLex u).2 then x (ofLex u).1 else -x (ofLex u).1

lemma sign_inj {x : Fin m → ℤ} (hx : StrictMono x) (hp : ∀ i, 0 < x i) :
    Function.Injective (sign x) := by
  intro u v
  obtain ⟨i,b,rfl⟩ : ∃ i b, u = toLex (i,b) := ⟨(ofLex u).1,(ofLex u).2,rfl⟩
  obtain ⟨j,c,rfl⟩ : ∃ j c, v = toLex (j,c) := ⟨(ofLex v).1,(ofLex v).2,rfl⟩
  have hi := hp i
  have hj := hp j
  cases b <;> cases c <;> simp [sign, hx.injective.eq_iff] <;> omega

lemma transfer_sign {G : Type*} [AddCommGroup G] {x : Fin m → ℤ} {y : Fin m → G}
    (hp : ∀ i, 0 < x i) (h : ∀ i j k, x i + x j = x k → y i + y j = y k)
    (u v w : Slot m) (e : sign x u + sign x v = sign x w) :
    sign y u + sign y v = sign y w := by
  obtain ⟨i,b,rfl⟩ : ∃ i b, u = toLex (i,b) := ⟨(ofLex u).1,(ofLex u).2,rfl⟩
  obtain ⟨j,c,rfl⟩ : ∃ j c, v = toLex (j,c) := ⟨(ofLex v).1,(ofLex v).2,rfl⟩
  obtain ⟨k,d,rfl⟩ : ∃ k d, w = toLex (k,d) := ⟨(ofLex w).1,(ofLex w).2,rfl⟩
  have hi := hp i
  have hj := hp j
  have hk := hp k
  cases b <;> cases c <;> cases d <;> simp only [sign,ofLex_toLex, Bool.false_eq_true,
    if_false,if_true] at e ⊢
  · rw [← h i j k (by omega)]
    abel
  · omega
  · rw [← h j k i (by omega)]
    abel
  · rw [← h i k j (by omega)]
    abel
  · rw [← h i k j (by omega)]
    abel
  · rw [← h j k i (by omega)]
    abel
  · omega
  · exact h i j k e

lemma label {A : Finset ℤ} (hc : A.card = n) (hz : 0 ∉ A) :
    ∃ m ≤ n, ∃ x : Fin m → ℤ, StrictMono x ∧ (∀ i, 0 < x i) ∧ univ.image x = A.image abs ∧
      ∃ U : Finset (Slot m), U.card = n ∧ U.image (sign x) = A := by
  let W := A.image (fun a => |a|)
  let m := W.card
  let x := W.orderEmbOfFin (show W.card = m from rfl)
  have hp (i) : 0 < x i := by
    have hi : x i ∈ W := orderEmbOfFin_mem W _ i
    obtain ⟨a, ha, h⟩ := mem_image.mp hi
    rw [← h]
    exact abs_pos.mpr (fun he => hz (he ▸ ha))
  let U := univ.filter fun i => sign x i ∈ A
  have hu : U.image (sign x) = A := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro ha
      have hm : |a| ∈ W := mem_image_of_mem _ ha
      rw [← image_orderEmbOfFin_univ W (show W.card = m from rfl)] at hm
      obtain ⟨i,_,hi⟩ := mem_image.mp hm
      have he : |a| = x i := hi.symm
      have hpre : ∃ u, sign x u = a := by
        rcases (abs_eq (hp i).le).mp he with h|h
        · exact ⟨toLex (i,true),h.symm⟩
        · exact ⟨toLex (i,false),h.symm⟩
      obtain ⟨u,he⟩ := hpre
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,he ▸ ha⟩,he⟩
  refine ⟨m, card_image_le.trans_eq hc, x, x.strictMono, hp, image_orderEmbOfFin_univ W rfl, U, ?_, hu⟩
  rw [← card_image_of_injective U (sign_inj x.strictMono hp), hu, hc]

def triangular (m : ℕ) : Finset (Row m) :=
  univ.filter fun r => (ofLex r).1 ≤ (ofLex (ofLex r).2).1 ∧
    (ofLex (ofLex r).2).1 < (ofLex (ofLex r).2).2

lemma compress_pos {x : Fin m → ℤ} (hx : StrictMono x) (hp : ∀ i, 0 < x i) :
    ∃ S ⊆ triangular m, S.card < max 1 m ∧ Function.Injective (sign (decode S)) ∧
      ∀ u v w, sign x u + sign x v = sign x w →
        sign (decode S) u + sign (decode S) v = sign (decode S) w := by
  let T := diagram x ∩ triangular m
  let X : Fin m → ℝ := fun i => x i
  have hm : Models X (decode T) := by
    apply model_decode
    intro r hr
    apply mem_diagram.mp
    rw [show diagram X = diagram x from diagram_cast x]
    exact (mem_inter.mp hr).1
  obtain ⟨c,hc,he⟩ := hm
  have hs (u : Slot m) : dot X (sign (decode T) u) = c * ((sign x u : ℤ) : ℝ) := by
    unfold sign
    split
    · exact he _
    · rw [Int.cast_neg,mul_neg,← show dot X (decode T (ofLex u).1) =
        c * (x (ofLex u).1 : ℝ) from he _]
      simp [dot]
  have hi : Function.Injective (sign (decode T)) := by
    intro i j e
    apply sign_inj hx hp
    apply Int.cast_injective (α := ℝ)
    apply mul_left_cancel₀ hc
    rw [← hs, ← hs, e]
  obtain ⟨S,hS,hcS,hz,ee⟩ := compress T (fun i j => if i = j then 1 else 0) (List.finRange m)
  have ed : decode S = decode T := ee S (Subset.refl _) hS
  refine ⟨S,hS.trans inter_subset_right,?_,ed.symm ▸ hi,?_⟩
  · have hl : S.card ≤ m := by simpa using hcS
    by_contra! hh
    have heq : S.card = (List.finRange m).length := by simp only [List.length_finRange]; omega
    let i : Fin m := ⟨0,by omega⟩
    have hz' : decode T i = 0 := funext fun j => hz heq j (List.mem_finRange _) i
    have hne : (x i : ℝ) ≠ 0 := by exact_mod_cast (hp i).ne'
    have hb := he i
    rw [hz'] at hb
    exact mul_ne_zero hc hne (by simpa [dot,X] using hb.symm)
  · rw [ed]
    apply transfer_sign hp
    have hpos (i j k : Fin m) (ho : i ≤ j) (e : x i + x j = x k) :
        decode T i + decode T j = decode T k := by
      have hj : j < k := hx.lt_iff_lt.mp (by have := hp i; omega)
      have hr : row i j k ∈ T := mem_inter.mpr ⟨mem_row.mpr e,
        mem_filter.mpr ⟨mem_univ _,ho,hj⟩⟩
      exact mem_row.mp (mem_diagram.mpr (decode_zero T _ hr))
    intro i j k e
    rcases le_total i j with h|h
    · exact hpos _ _ _ h e
    · rw [add_comm]
      exact hpos _ _ _ h ((add_comm _ _).trans e)

end SignedSchur
/- Exact reflection at the fully paired endpoint and a bound valid for every orientation. -/
open Finset

namespace SignedSchur
def reflect (A : Finset ℤ) := A ∪ A.image Neg.neg

lemma reflect_mem (A : Finset ℤ) (z : ℤ) : z ∈ reflect A ↔ z ∈ A ∨ -z ∈ A := by
  rw [reflect,mem_union]
  refine or_congr_right ?_
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    simpa using hi
  · intro h
    exact mem_image.mpr ⟨-z,h,neg_neg _⟩

lemma reflect_card {A : Finset ℤ} (hp : ∀ a ∈ A, 0 < a) :
    (reflect A).card = 2 * A.card := by
  have hd : Disjoint A (A.image Neg.neg) := by
    apply disjoint_left.mpr
    intro a ha hm
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
    exact (hp _ ha).not_ge (neg_nonpos.mpr (hp b hb).le)
  rw [reflect,card_union_of_disjoint hd,card_image_of_injective _ neg_injective,two_mul]

lemma minus_free {A : Finset ℤ} (h : IsSumFree (A : Set ℤ)) :
    IsSumFree (A.image Neg.neg : Set ℤ) := by
  rw [isSumFree_iff] at *
  intro x hx y hy he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc,he⟩ := mem_image.mp he
  rw [← neg_add,neg_inj] at he
  exact h _ ha _ hb (he ▸ hc : a+b ∈ A)

lemma free_sub {A B : Finset ℤ} (h : IsSumFree (A : Set ℤ)) (hb : B ⊆ A) :
    IsSumFree (B : Set ℤ) := by
  rw [isSumFree_iff] at *
  exact fun _ hi _ hj hk => h _ (hb hi) _ (hb hj) (hb hk)

/-- Any sum-free subset of a signed union gives a sum-free subset of at least half
its cardinality on the original layer, even if that layer itself has mixed signs. -/
lemma choose_half {A B : Finset ℤ} (hb : B ⊆ reflect A) (h : IsSumFree (B : Set ℤ)) :
    ∃ T ⊆ A, IsSumFree (T : Set ℤ) ∧ B.card ≤ 2 * T.card := by
  let X := A ∩ B
  let Y := A ∩ B.image Neg.neg
  have hsub : B ⊆ X ∪ Y.image Neg.neg := by
    intro b hmem
    rcases (reflect_mem A b).mp (hb hmem) with hp|hm
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,hmem⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨-b,mem_inter.mpr
        ⟨hm,mem_image_of_mem _ hmem⟩,neg_neg b⟩)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ neg_injective] at hle
  rcases le_total X.card Y.card with hl|hl
  · exact ⟨Y,inter_subset_left,free_sub (minus_free h) inter_subset_right,by omega⟩
  · exact ⟨X,inter_subset_left,free_sub h inter_subset_right,by omega⟩

lemma reflect_free {A : Finset ℤ} (hp : ∀ a ∈ A, 0 < a) (h : IsSumFree (A : Set ℤ)) :
    IsSumFree (reflect A : Set ℤ) := by
  rw [isSumFree_iff] at *
  have avoid (a b c : ℤ) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (he : a + b = c) :
      False := h _ ha _ hb (show a+b ∈ A by rwa [he])
  intro a ha b hb hab
  simp only [mem_coe,reflect_mem] at ha hb hab
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hab with hab|hab
  · exact h a ha b hb hab
  · have := hp _ ha; have := hp _ hb; have := hp _ hab; omega
  · exact avoid _ _ _ hb hab ha (by omega)
  · exact avoid _ _ _ ha hab hb (by omega)
  · exact avoid _ _ _ ha hab hb (by omega)
  · exact avoid _ _ _ hb hab ha (by omega)
  · have := hp _ ha; have := hp _ hb; have := hp _ hab; omega
  · exact avoid _ _ _ ha hb hab (by omega)

/-- For a set of m positive magnitudes, a selection of b sum-free magnitudes
gives at least max(b, 2b+n−2m) elements in every n-point signed host using
these magnitudes. This doubles b when both signs of every magnitude occur. -/
lemma lift_abs {A B : Finset ℤ} (hz : 0 ∉ A) (hB : B ⊆ A.image abs)
    (h : IsSumFree (B : Set ℤ)) :
    ∃ T ⊆ A, IsSumFree (T : Set ℤ) ∧ B.card ≤ T.card ∧
      2 * B.card + A.card ≤ T.card + 2 * (A.image abs).card := by
  have hp : ∀ a ∈ A.image abs, 0 < a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact abs_pos.mpr (fun e => hz (e ▸ hi))
  have hpB : ∀ b ∈ B, 0 < b := fun b hb => hp _ (hB hb)
  let T := A ∩ reflect B
  have hi : B ⊆ T.image abs := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hB hb)
    refine mem_image.mpr ⟨a,mem_inter.mpr ⟨ha,(reflect_mem B _).mpr ?_⟩,rfl⟩
    rcases le_total 0 a with h|h
    · exact Or.inl ((abs_eq_self.mpr h) ▸ hb)
    · exact Or.inr ((abs_eq_neg_self.mpr h) ▸ hb)
  refine ⟨T,inter_subset_left,free_sub (reflect_free hpB h) inter_subset_right,
    (card_le_card hi).trans card_image_le,?_⟩
  have he : A ∪ reflect B ⊆ reflect (A.image abs) := by
    intro a ha
    apply (reflect_mem _ _).mpr
    rcases mem_union.mp ha with h|h
    · have hm : |a| ∈ A.image abs := mem_image_of_mem _ h
      rcases le_total 0 a with he|he
      · exact Or.inl ((abs_eq_self.mpr he) ▸ hm)
      · exact Or.inr ((abs_eq_neg_self.mpr he) ▸ hm)
    · exact Or.imp (fun h => hB h) (fun h => hB h) ((reflect_mem _ _).mp h)
  have hl := card_le_card he
  rw [reflect_card hp] at hl
  have hu := card_union_add_card_inter A (reflect B)
  rw [reflect_card hpB] at hu
  dsimp only [T]
  omega

end SignedSchur

/- Arithmetic evaluation of the exact guarantee on n nonzero points. -/
open Finset SchurSweep
namespace SignedSchur
variable {m n : ℕ}

/-- Every signed vector system passing the distinctness test embeds in the integers
by a small linear functional, without losing any of its Schur triples. -/
lemma realize {P : Table m} (hi : Function.Injective (sign P)) :
    ∃ y : Slot m → ℤ, Function.Injective y ∧ (∀ i, y i ≠ 0) ∧
      (∀ i, y (toLex (i,false)) = -y (toLex (i,true))) ∧
      ∀ i j k, sign P i + sign P j = sign P k → y i + y j = y k := by
  let S := univ.image (fun p : Slot m × Slot m => sign P p.1 - sign P p.2)
  obtain ⟨w,_,_,ha⟩ := avoid S univ
  let y := fun i => idot w (sign P i)
  have hy : Function.Injective y := by
    intro i j he
    apply hi
    apply sub_eq_zero.mp
    funext t
    by_contra hn
    apply ha _ (show sign P i - sign P j ∈ S from mem_image.mpr
      ⟨(i,j),mem_univ _,rfl⟩) ⟨t,mem_univ _,hn⟩
    simpa only [y,idot,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_eq_zero] using he
  refine ⟨y,hy,?_,?_,?_⟩
  · intro i h0
    obtain ⟨a,b,rfl⟩ : ∃ a b, i = toLex (a,b) := ⟨(ofLex i).1,(ofLex i).2,rfl⟩
    have he : y (toLex (a,!b)) = -y (toLex (a,b)) := by
      cases b <;> simp [y,idot,sign]
    rw [h0,neg_zero,← h0] at he
    have hh := hy he
    cases b <;> simp at hh
  · intro i
    simp [y,idot,sign]
  · intro i j k he
    unfold y
    rw [← he]
    simp [idot,mul_add,sum_add_distrib]

def Valid (n k : ℕ) : Prop :=
  ∀ A : Finset ℤ, A.card = n → 0 ∉ A → ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ k ≤ B.card

def Raw (n : ℕ) : Set ℕ :=
  {k | ∀ A : Finset ℤ, A.card = n → ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ k ≤ B.card}

lemma bound {k : ℕ} (h : k ∈ Raw n) : k ≤ n := by
  obtain ⟨A,ha⟩ := Infinite.exists_subset_card_eq ℤ n
  obtain ⟨B,hB,_,hk⟩ := h A ha
  exact hk.trans ((card_le_card hB).trans_eq ha)

lemma raw_iff (k n : ℕ) : k ≤ Erdos792.f n ↔ k ∈ Raw n := by
  have b : BddAbove (Raw n) := ⟨n,fun _ h => bound h⟩
  have h0 : (Raw n).Nonempty :=
    ⟨0,fun A _ => ⟨∅,empty_subset _,by simp [isSumFree_iff],le_rfl⟩⟩
  change k ≤ sSup (Raw n) ↔ _
  refine ⟨?_,le_csSup b⟩
  intro h A ha
  obtain ⟨B,hb,hg,hk⟩ := Nat.sSup_mem h0 b A ha
  exact ⟨B,hb,hg,h.trans hk⟩

/-- Zero is free to insert in a worst host. -/
lemma drop_zero (n k : ℕ) : k ≤ Erdos792.f (n+1) ↔ Valid n k := by
  rw [raw_iff]
  constructor
  · intro h A ha hz
    obtain ⟨B,hb,hg,hk⟩ := h (insert 0 A) (by rw [card_insert_of_notMem hz,ha])
    have h0 : 0 ∉ B := by
      intro he
      exact isSumFree_iff.mp hg _ he _ he (by simpa using he)
    exact ⟨B,fun i hi => (mem_insert.mp (hb hi)).resolve_left (fun e => h0 (e ▸ hi)),hg,hk⟩
  · intro h A ha
    have hl : n ≤ (A.erase 0).card := by
      by_cases hz : 0 ∈ A
      · rw [card_erase_of_mem hz,ha]; omega
      · rw [erase_eq_of_notMem hz, ha]; omega
    obtain ⟨U,hu,he⟩ := exists_subset_card_eq hl
    obtain ⟨B,hb,hg,hk⟩ := h U he (subset_erase.mp hu).2
    exact ⟨B,hb.trans (subset_erase.mp hu).1,hg,hk⟩

def weight (n k : ℕ) (M : Block m) : ℕ :=
  let z := sign (read M)
  if Function.Injective z then
    let C := edges z
    ∏ U ∈ powersetCard n univ, min 1 (coeff k C U)
  else 1

lemma weight_ok {k : ℕ} (h : Valid n k) (M : Block m) : weight n k M ≠ 0 := by
  unfold weight
  dsimp only
  split
  next hi =>
    obtain ⟨y,hy,hz,_,he⟩ := realize hi
    apply prod_ne_zero_iff.mpr
    intro U hU
    have hu := (mem_powersetCard.mp hU).2
    have h0 : 0 ∉ U.image y := fun hh => by
      obtain ⟨i,_,h⟩ := mem_image.mp hh
      exact hz i h
    obtain ⟨B,hB,hg,hk⟩ := h _ ((card_image_of_injective U hy).trans hu) h0
    obtain ⟨T,hT,rfl⟩ := subset_image_iff.mp hB
    have hd := (on_line y T).mp hg
    apply (lt_min zero_lt_one _).ne'
    refine (coeff_pos _ _ _).mpr ⟨T,hT,hk.trans card_image_le,(safe_edges _ _).mpr ?_⟩
    exact fun i hi j hj k hk h => hd i hi j hj k hk (he i j k h)
  · exact one_ne_zero


/-- Test at two one-layer degrees. A vanishing lower test or a positive upper test
decides the result without looping through the sign masks. For feasible degrees they coincide
both for all singleton signs and for all paired signs. -/
def left (n m k : ℕ) := max ((k+1)/2) (k+m-n)

def right (n m k : ℕ) := min k ((k+2*m+1-n)/2)

lemma endpoints (m k : ℕ) :
    (k ≤ m → left m m k = right m m k) ∧ (k ≤ 2*m → left (2*m) m k = right (2*m) m k) := by
  unfold left right
  omega

def factor (n k : ℕ) (M : Block m) : ℕ :=
  if n ≤ 2*m ∧ Function.Injective (sign (read M)) then
    let C := edges (read M)
    if coeff (left n m k) C univ = 0 then 0
    else if 0 < coeff (right n m k) C univ then 1 else weight n k M
  else 1

lemma lower_test {P : Table m} {k : ℕ} (h : Valid n k) (hm : m ≤ n) (hn : n ≤ 2*m)
    (hi : Function.Injective (sign P)) :
    0 < coeff (left n m k) (edges P) univ := by
  obtain ⟨y,hy,hz,ho,he⟩ := realize hi
  let z : Fin m → ℤ := fun i => y (toLex (i,true))
  have hz' : Function.Injective z := by
    intro i j h
    simpa using hy (show y (toLex (i,true)) = y (toLex (j,true)) from h)
  let Y := univ.image z
  have hY : Y.card = m := by simp [Y,card_image_of_injective _ hz']
  have hYY : Y ⊆ univ.image y := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_univ _)
  have hrr : univ.image y ⊆ reflect Y := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨i,b,rfl⟩ : ∃ i b, u = toLex (i,b) := ⟨(ofLex u).1,(ofLex u).2,rfl⟩
    rw [reflect_mem]
    have hz0 : z i ∈ Y := mem_image_of_mem _ (mem_univ _)
    cases b
    · exact Or.inr (by rw [ho,neg_neg]; exact hz0)
    · exact Or.inl hz0
  have heq : (univ.image y).card = 2*m := by
    simp [card_image_of_injective _ hy,Slot,Nat.mul_comm]
  obtain ⟨A,hYA,hA,ha⟩ := exists_subsuperset_card_eq hYY (hY.le.trans hm) (hn.trans_eq heq.symm)
  have h0 : 0 ∉ A := by
    intro hm
    obtain ⟨i,_,h0⟩ := mem_image.mp (hA hm)
    exact hz i h0
  obtain ⟨B,hb,hg,hk⟩ := h A ha h0
  obtain ⟨T,ht,hf,htc⟩ := choose_half (hb.trans (hA.trans hrr)) hg
  have hc := card_union_add_card_inter B Y
  have hle := card_le_card (union_subset hb hYA)
  have hh : ∃ C ⊆ Y, IsSumFree (C : Set ℤ) ∧ left n m k ≤ C.card := by
    unfold left
    rcases le_total ((k+1)/2) (k+m-n) with hl|hl
    · exact ⟨B ∩ Y, inter_subset_right,free_sub hg inter_subset_left,by omega⟩
    · exact ⟨T,ht,hf,by omega⟩
  obtain ⟨C,hc,hfree,hsize⟩ := hh
  obtain ⟨W,hw,rfl⟩ := subset_image_iff.mp hc
  have hd := (on_line z W).mp hfree
  refine (coeff_pos _ _ _).mpr ⟨W,hw,hsize.trans card_image_le,(safe_edges _ _).mpr ?_⟩
  intro i hi j hj l hl e
  exact hd _ hi _ hj _ hl (he (toLex (i,true)) (toLex (j,true)) (toLex (l,true)) e)

lemma factor_ok {k : ℕ} (h : Valid n k) (hm : m ≤ n) (M : Block m) :
    factor n k M ≠ 0 := by
  unfold factor
  dsimp only
  split
  next hc =>
    rw [if_neg (lower_test h hm hc.1 hc.2).ne']
    split
    · exact one_ne_zero
    · exact weight_ok h _
  · exact one_ne_zero

lemma upper_test {k : ℕ} {P : Table m} {x : Fin m → ℤ} {A : Finset ℤ} (ha : A.card = n)
    (hz : 0 ∉ A) (hx : StrictMono x) (hxA : univ.image x = A.image abs)
    (he : ∀ u v w, sign x u + sign x v = sign x w → sign P u + sign P v = sign P w)
    (hc : 0 < coeff (right n m k) (edges P) univ) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ k ≤ B.card := by
  obtain ⟨W,hw,hk,hg⟩ := (coeff_pos _ _ _).mp hc
  have hd := (safe_edges _ _).mp hg
  have hsub : W.image x ⊆ A.image abs := by rw [← hxA]; exact image_mono x hw
  have hf : IsSumFree (W.image x : Set ℤ) := by
    apply (on_line _ _).mpr
    intro i hi j hj l hl e
    exact hd i hi j hj l hl (he (toLex (i,true)) (toLex (j,true)) (toLex (l,true)) e)
  obtain ⟨T,ht,hfree,h1,h2⟩ := lift_abs hz hsub hf
  have hm : (A.image abs).card = m := by
    rw [← hxA,card_image_of_injective _ hx.injective, card_univ,Fintype.card_fin]
  rw [card_image_of_injective _ hx.injective] at h1 h2
  unfold right at hk
  exact ⟨T,ht,hfree,by omega⟩

def digit (n k : ℕ) : ℕ :=
  ∏ m ∈ range (n+1), ∏ t ∈ range (max 1 m),
    ∏ S ∈ powersetCard t (triangular m), factor n k (matrix S)

lemma digit_spec (n k : ℕ) : digit n k ≠ 0 ↔ k ≤ Erdos792.f (n+1) := by
  rw [drop_zero]
  simp only [digit,prod_ne_zero_iff]
  refine ⟨?_,fun h _ hm _ _ _ _ => factor_ok h (Nat.le_of_lt_succ (mem_range.mp hm)) _⟩
  intro h A ha hz
  obtain ⟨m,hm,x,hx,hp,hxA,U,hu,hee⟩ := label ha hz
  have hn : n ≤ 2*m := by simpa [hu,Slot,Nat.mul_comm] using card_le_univ U
  obtain ⟨S,hS,hc,hi,he⟩ := compress_pos hx hp
  specialize h m (mem_range.mpr (Nat.lt_succ_of_le hm)) S.card (mem_range.mpr hc)
    S (mem_powersetCard.mpr ⟨hS,rfl⟩)
  simp only [factor,read_matrix,if_pos (And.intro hn hi)] at h
  by_cases hq : 0 < coeff (right n m k) (edges (decode S)) univ
  · exact upper_test ha hz hx hxA he hq
  have hw : weight n k (matrix S) ≠ 0 := by
    rw [if_neg hq] at h
    split at h
    · exact (h rfl).elim
    · exact h
  simp only [weight,read_matrix,if_pos hi,prod_ne_zero_iff] at hw
  have hpos := hw U (mem_powersetCard.mpr ⟨subset_univ _,hu⟩)
  have hcpos := (lt_min_iff.mp (Nat.pos_of_ne_zero hpos)).2
  obtain ⟨B,hB,hk,hg⟩ := (coeff_pos _ _ _).mp hcpos
  have hd := (safe_edges _ _).mp hg
  rw [← hee]
  refine ⟨B.image (sign x),image_mono _ hB,(on_line _ _).mpr ?_,?_⟩
  · exact fun i hi j hj k hk h => hd i hi j hj k hk (he i j k h)
  · rwa [card_image_of_injective _ (sign_inj hx hp)]

def number : ℕ → ℕ
  | 0 => 0
  | n+1 => ∑ j ∈ range n, if digit n (j+1) ≠ 0 then 1 else 0

theorem number_eq (n : ℕ) : number n = Erdos792.f n := by
  cases n with
  | zero => exact Nat.eq_zero_of_le_zero (bound ((raw_iff _ _).mp le_rfl)) |>.symm
  | succ n =>
    have hb : Erdos792.f (n+1) ≤ n := by
      have h := (drop_zero n _).mp (le_refl (Erdos792.f (n+1)))
      obtain ⟨C,hC⟩ := Infinite.exists_subset_card_eq ℤ (n+1)
      obtain ⟨A,ha,hA⟩ := exists_subset_card_eq (show n ≤ (C.erase 0).card by
        by_cases hz : 0 ∈ C
        · rw [card_erase_of_mem hz,hC]; omega
        · rw [erase_eq_of_notMem hz,hC]; omega)
      obtain ⟨B,hb,_,hk⟩ := h A hA (subset_erase.mp ha).2
      exact hk.trans ((card_le_card hb).trans_eq hA)
    have he : (range n).filter (fun j => digit n (j+1) ≠ 0) = range (Erdos792.f (n+1)) := by
      ext j
      simp only [mem_filter,mem_range,digit_spec]
      omega
    rw [number,sum_boole,he,card_range,Nat.cast_id]

end SignedSchur

noncomputable def OMA.answer : ℕ → ℝ := fun n => (SignedSchur.number n : ℝ) - n / 3

theorem OMA.solution : Erdos792.erdos_792.answer = OMA.answer →
    type_of% @Erdos792.erdos_792 := by
  intro h
  rw [h]
  unfold OMA.answer
  simp only [SignedSchur.number_eq]
  exact Asymptotics.isTheta_refl _ _
