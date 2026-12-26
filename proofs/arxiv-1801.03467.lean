import OMAStatements.S_arxiv_1801_03467
import Mathlib

namespace OMA_Helpers
open Finset
variable {R : Type} [CommRing R]

def sh (A : ℕ → R) : ℕ → R := fun n => A (n + 1)

def r : (ℕ → R) → (ℕ → R) → ℕ → R
  | A, B, 0 => A 0 * B 0
  | A, B, n + 1 => r (sh A) B n + r A (sh B) n

lemma V_eq {α : Type} [DecidableEq α] (S : Finset α) : ∀ A B : ℕ → R,
    ∑ t ∈ S.powerset, A t.card * B (S \ t).card = r A B S.card := by
  induction S using Finset.induction_on with
  | empty => intro A B; simp [r]
  | insert a S ha ih =>
    intro A B
    rw [sum_powerset_insert ha, card_insert_of_notMem ha, r, ← ih, ← ih, add_comm]
    congr 1
    · refine sum_congr rfl fun t ht => ?_
      have h1 : a ∉ t := fun h => ha (mem_powerset.1 ht h)
      have h2 : insert a S \ insert a t = S \ t := by
        ext x; simp only [mem_sdiff, mem_insert]; grind
      rw [h2, card_insert_of_notMem h1, sh]
    · refine sum_congr rfl fun t ht => ?_
      have h1 : a ∉ t := fun h => ha (mem_powerset.1 ht h)
      rw [insert_sdiff_of_notMem _ h1, card_insert_of_notMem (by simp [ha]), sh]

lemma r_congr (n : ℕ) : ∀ A A' B B' : ℕ → R, (∀ m ≤ n, A m = A' m) → (∀ m ≤ n, B m = B' m) →
    r A B n = r A' B' n := by
  induction n with
  | zero => intro A A' B B' h h'; simp [r, h 0, h' 0]
  | succ n ih =>
    intro A A' B B' h h'
    rw [r, r, ih (sh A) (sh A') B B' (fun m hm => h _ (by omega)) (fun m hm => h' _ (by omega)),
      ih A A' (sh B) (sh B') (fun m hm => h _ (by omega)) (fun m hm => h' _ (by omega))]

lemma r_comm (A B : ℕ → R) : r A B = r B A := by
  funext n
  induction n generalizing A B with
  | zero => simp [r, mul_comm]
  | succ n ih => rw [r, r, ih, ih A, add_comm]

lemma r_add (A B C : ℕ → R) : r A (B + C) = r A B + r A C := by
  funext n
  induction n generalizing A B C with
  | zero => simp [r, mul_add]
  | succ n ih =>
    have h : sh (B + C) = sh B + sh C := rfl
    simp only [Pi.add_apply] at ih ⊢
    rw [r, r, r, h, ih, ih]; ring

lemma r_add' (A B C : ℕ → R) : r (B + C) A = r B A + r C A := by
  rw [r_comm, r_add, r_comm A, r_comm A]

lemma sh_r (A B : ℕ → R) : sh (r A B) = r (sh A) B + r A (sh B) := rfl

lemma r_assoc (A B C : ℕ → R) : r (r A B) C = r A (r B C) := by
  funext n
  induction n generalizing A B C with
  | zero => simp [r, mul_assoc]
  | succ n ih =>
    rw [r, r, sh_r, sh_r, r_add, r_add']
    simp only [Pi.add_apply]
    rw [ih, ih, ih]; ring

lemma r_zero (A : ℕ → R) : r A 0 = 0 := by
  have h := r_add A 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

def dl : ℕ → R := fun n => if n = 0 then 1 else 0

lemma sh_dl : sh (dl : ℕ → R) = 0 := by funext n; simp [sh, dl]

lemma r_dl (A : ℕ → R) : r A dl = A := by
  funext n
  induction n generalizing A with
  | zero => simp [r, dl]
  | succ n ih => rw [r, ih, sh_dl, r_zero]; simp [sh]

def W {α : Type} [DecidableEq α] (A B : ℕ → R) (S : Finset α) : R :=
  ∑ π : Finpartition S, A π.parts.card * ∏ b ∈ π.parts, B b.card

lemma W_empty {α : Type} [DecidableEq α] (A B : ℕ → R) : W A B (∅ : Finset α) = A 0 := by
  unfold W
  have h0 : ∀ π : Finpartition (∅ : Finset α), π.parts = ∅ := fun π => by
    have := π.parts_eq_empty_iff (a := (∅ : Finset α))
    exact this.2 rfl
  haveI : Unique (Finpartition (∅ : Finset α)) :=
    ⟨⟨Finpartition.empty _⟩, fun π => by ext1; rw [h0, h0]⟩
  rw [Fintype.sum_unique, h0]; simp

lemma W_insert {α : Type} [DecidableEq α] (A B : ℕ → R) (a : α) (S : Finset α) (ha : a ∉ S) :
    W A B (insert a S) = ∑ t ∈ S.powerset, sh B t.card * W (sh A) B (S \ t) := by
  unfold W
  simp only [mul_sum]
  rw [sum_sigma']
  symm
  have key : ∀ (t : Finset α) (π : Finpartition (S \ t)), ∀ b ∈ π.parts, a ∉ b :=
    fun t π b hb h => ha (mem_sdiff.1 (π.le hb h)).1
  refine sum_bij (fun x hx => x.2.extend (b := insert a x.1) (c := insert a S)
    (insert_ne_empty _ _) ?_ ?_) ?_ ?_ ?_ ?_
  · rw [disjoint_left]; intro y hy; simp only [mem_sdiff, mem_insert] at *; grind
  · have hx' := mem_powerset.1 (mem_sigma.1 hx).1
    ext y; simp only [sup_eq_union, mem_union, mem_sdiff, mem_insert]
    have := @hx' y
    tauto
  · intro x hx; exact mem_univ _
  · rintro ⟨t, π⟩ hx ⟨t', π'⟩ hx' h
    have h1 := congrArg Finpartition.parts h
    simp only [Finpartition.extend_parts] at h1
    have hat : a ∉ t := fun h => ha (mem_powerset.1 (mem_sigma.1 hx).1 h)
    have hat' : a ∉ t' := fun h => ha (mem_powerset.1 (mem_sigma.1 hx').1 h)
    have h2 : insert a t = insert a t' := by
      have : insert a t ∈ insert (insert a t') π'.parts := h1 ▸ mem_insert_self _ _
      rcases mem_insert.1 this with h | h
      · exact h
      · exact absurd (mem_insert_self _ _) (key _ _ _ h)
    have h3 : t = t' := by
      rw [← erase_insert hat, h2, erase_insert hat']
    subst h3
    have h4 : π = π' := by
      ext1
      rw [← erase_insert (fun h => key _ π _ h (mem_insert_self a t)), h1,
        erase_insert (fun h => key _ π' _ h (mem_insert_self a t))]
    rw [h4]
  · intro π _
    have haS : a ∈ insert a S := mem_insert_self _ _
    have hp := π.part_mem.2 haS
    have hap := π.mem_part haS
    have hsub : (π.part a).erase a ⊆ S := by
      intro y hy
      have := π.le hp (mem_of_mem_erase hy)
      exact (mem_insert.1 this).resolve_left (ne_of_mem_erase hy)
    refine ⟨⟨(π.part a).erase a, π.ofSubset (erase_subset (π.part a) _) ?_⟩, ?_, ?_⟩
    · ext y
      simp only [mem_sup, id, mem_erase, mem_sdiff]
      constructor
      · rintro ⟨b, ⟨hb, hb'⟩, hy⟩
        have hyp : y ∉ π.part a := fun h => hb (π.eq_of_mem_parts hb' hp hy h)
        have hya : y ≠ a := fun h => hyp (h ▸ hap)
        exact ⟨(mem_insert.1 (π.le hb' hy)).resolve_left hya, fun h => hyp h.2⟩
      · rintro ⟨hy, h⟩
        have hya : y ≠ a := fun h => ha (h ▸ hy)
        have hyS : y ∈ insert a S := mem_insert_of_mem hy
        exact ⟨π.part y, ⟨fun e => h ⟨hya, e ▸ π.mem_part hyS⟩, π.part_mem.2 hyS⟩, π.mem_part hyS⟩
    · simp [hsub]
    · ext1
      simp only [Finpartition.extend_parts, Finpartition.ofSubset, insert_erase hap,
        insert_erase hp]
  · rintro ⟨t, π⟩ hx
    have hat : a ∉ t := fun h => ha (mem_powerset.1 (mem_sigma.1 hx).1 h)
    have hn : insert a t ∉ π.parts := fun h => key _ π _ h (mem_insert_self a t)
    simp only [Finpartition.extend_parts]
    rw [card_insert_of_notMem hn, prod_insert hn, card_insert_of_notMem hat]
    simp only [sh]; ring

def c (A B : ℕ → R) (n : ℕ) : R := W A B (range n)

lemma W_eq (B : ℕ → R) (n : ℕ) : ∀ (A : ℕ → R) (α : Type) [DecidableEq α] (S : Finset α),
    S.card = n → W A B S = c A B n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have gen : ∀ m, n = m + 1 → ∀ (A : ℕ → R) (α : Type) [DecidableEq α] (S : Finset α),
        S.card = n → W A B S = r (sh B) (c (sh A) B) m := by
      intro m hm A α _ S hS
      obtain ⟨a, T, ha, rfl, hT⟩ := card_eq_succ.1 (hS.trans hm)
      rw [W_insert A B a T ha, ← hT, ← V_eq]
      refine sum_congr rfl fun t _ => ?_
      rw [ih _ ?_ (sh A) α (T \ t) rfl]
      have := card_le_card (sdiff_subset (s := T) (t := t))
      omega
    intro A α _ S hS
    cases n with
    | zero => rw [card_eq_zero.1 hS, c, range_zero, W_empty, W_empty]
    | succ m => rw [gen m rfl A α S hS, c, gen m rfl A ℕ _ (card_range _)]

lemma c_zero (A B : ℕ → R) : c A B 0 = A 0 := by rw [c, range_zero, W_empty]

lemma sh_c (A B : ℕ → R) : sh (c A B) = r (sh B) (c (sh A) B) := by
  funext n
  rw [sh, c, range_add_one, W_insert A B n _ notMem_range_self]
  conv_rhs => rw [← card_range n, ← V_eq]
  exact sum_congr rfl fun t _ => by rw [W_eq B _ (sh A) ℕ _ rfl]

lemma c_succ (A B : ℕ → R) (n : ℕ) : c A B (n + 1) = r (sh B) (c (sh A) B) n :=
  congrFun (sh_c A B) n

lemma c_add (A A' B : ℕ → R) : c (A + A') B = c A B + c A' B := by
  funext n; simp [c, W, add_mul, sum_add_distrib]

lemma c_z (B : ℕ → R) : c 0 B = 0 := by funext n; simp [c, W]

lemma c_r (A B C : ℕ → R) (n : ℕ) : c (r A B) C n = r (c A C) (c B C) n := by
  induction n using Nat.strong_induction_on generalizing A B with
  | _ n ih =>
    cases n with
    | zero => simp [c_zero, r]
    | succ n =>
      rw [c_succ, r, sh_r, c_add, r_add, sh_c, sh_c, Pi.add_apply,
        r_congr n _ (sh C) _ (r (c (sh A) C) (c B C)) (fun _ _ => rfl)
          (fun m hm => ih m (by omega) _ _),
        r_congr n _ (sh C) _ (r (c A C) (c (sh B) C)) (fun _ _ => rfl)
          (fun m hm => ih m (by omega) _ _),
        r_assoc, ← r_assoc (c A C), r_comm (c A C) (sh C), r_assoc]

lemma c_assoc (A B C : ℕ → R) (n : ℕ) : c (c A B) C n = c A (c B C) n := by
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    cases n with
    | zero => simp [c_zero]
    | succ n =>
      have h : c (r (sh B) (c (sh A) B)) C = r (c (sh B) C) (c (c (sh A) B) C) :=
        funext (c_r _ _ _)
      rw [c_succ, c_succ, sh_c, sh_c, h, ← r_assoc]
      exact r_congr n _ _ _ _ (fun _ _ => rfl) (fun m hm => ih m (by omega) _)

lemma comp_eq (A B : ℕ → R) : OMA.S_arxiv_1801_03467.compProduct A B = c A B := by
  funext n
  exact W_eq B n A (Fin n) univ (by simp)

lemma day_eq (A B : ℕ → R) : OMA.S_arxiv_1801_03467.dayConv A B = r A B := by
  funext n
  have := V_eq (univ : Finset (Fin n)) A B
  rw [powerset_univ, card_univ, Fintype.card_fin] at this
  exact this

open OMA.S_arxiv_1801_03467 Polynomial

lemma sh_g (p : R[X]) : sh (goodwillieDeriv p) = goodwillieDeriv (derivative p) := by
  funext n; simp [sh, goodwillieDeriv]

lemma g_add (p q : R[X]) : goodwillieDeriv (p + q) = goodwillieDeriv p + goodwillieDeriv q := by
  funext n; simp [goodwillieDeriv, iterate_map_add]

lemma g_mul (p q : R[X]) : goodwillieDeriv (p * q) = r (goodwillieDeriv p) (goodwillieDeriv q) := by
  funext n
  induction n generalizing p q with
  | zero => simp [goodwillieDeriv, r]
  | succ n ih =>
    change sh (goodwillieDeriv (p * q)) n = _
    rw [sh_g, derivative_mul, g_add, Pi.add_apply, ih, ih, r, sh_g, sh_g]

lemma g_comp (q : R[X]) (hq : q.eval 0 = 0) (n : ℕ) : ∀ p : R[X],
    goodwillieDeriv (p.comp q) n = c (goodwillieDeriv p) (goodwillieDeriv q) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p
    cases n with
    | zero => simp [goodwillieDeriv, c_zero, hq]
    | succ n =>
      change sh (goodwillieDeriv (p.comp q)) n = _
      rw [sh_g, derivative_comp, g_mul, c_succ, sh_g, sh_g]
      exact r_congr n _ _ _ _ (fun _ _ => rfl) (fun m hm => ih m (by omega) _)

lemma sh_id : sh (idDeriv R) = dl := by funext n; simp [sh, idDeriv, dl]

lemma c_id (A : ℕ → R) (n : ℕ) : c A (idDeriv R) n = A n := by
  induction n generalizing A with
  | zero => rw [c_zero]
  | succ n ih =>
    rw [c_succ, sh_id, r_comm, r_dl, ih, sh]

lemma c_dl (A : ℕ → R) : c dl A = dl := by
  funext n
  cases n with
  | zero => rw [c_zero]
  | succ n => rw [c_succ, sh_dl, c_z, r_zero]; simp [dl]

lemma id_c (A : ℕ → R) (h : A 0 = 0) (n : ℕ) : c (idDeriv R) A n = A n := by
  cases n with
  | zero => rw [c_zero, h]; simp [idDeriv]
  | succ n => rw [c_succ, sh_id, c_dl, r_dl, sh]

lemma g_X (n : ℕ) : goodwillieDeriv (X : R[X]) n = idDeriv R n := by
  rcases n with _ | _ | n
  · simp [goodwillieDeriv, idDeriv]
  · simp [goodwillieDeriv, idDeriv]
  · simp [goodwillieDeriv, idDeriv, iterate_derivative_one]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_03467.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ p q hq n
    rw [comp_eq, g_comp q hq]
  · intro R _ n
    exact g_X n
  · intro R _ A n
    rw [comp_eq, comp_eq]
    exact ⟨c_id A n, fun h => id_c A h n⟩
  · intro R _ A B C n
    simp only [comp_eq]
    exact c_assoc A B C n
  · intro R _ p q n
    rw [day_eq, g_mul]
  · intro R _ A B C n
    simp only [comp_eq, day_eq]
    exact c_r A B C n
