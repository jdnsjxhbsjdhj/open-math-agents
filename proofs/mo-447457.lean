import OMAStatements.S_mo_447457

open OMA.S_mo_447457

namespace OMA.P447457

abbrev U := ZFSet.{0}

/-! ### Definable predicates -/

def D (P : (ℕ → U) → Prop) : Prop := ∃ p, ∀ v, Sat (fun x y : U => x ∈ y) p v ↔ P v

lemma D_congr {P Q : (ℕ → U) → Prop} (h : D P) (hPQ : ∀ v, P v ↔ Q v) : D Q := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v => (hp v).trans (hPQ v)⟩

lemma D_mem (i j : ℕ) : D fun v => v i ∈ v j := ⟨.mem i j, fun _ => Iff.rfl⟩
lemma D_eq (i j : ℕ) : D fun v => v i = v j := ⟨.eq i j, fun _ => Iff.rfl⟩
lemma D_not {P : (ℕ → U) → Prop} (h : D P) : D fun v => ¬ P v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.neg p, fun v => not_congr (hp v)⟩
lemma D_and {P Q : (ℕ → U) → Prop} (h : D P) (h' : D Q) : D fun v => P v ∧ Q v := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨.and p q, fun v => and_congr (hp v) (hq v)⟩
lemma D_or {P Q : (ℕ → U) → Prop} (h : D P) (h' : D Q) : D fun v => P v ∨ Q v :=
  D_congr (D_not (D_and (D_not h) (D_not h'))) fun v => by tauto
lemma D_imp {P Q : (ℕ → U) → Prop} (h : D P) (h' : D Q) : D fun v => P v → Q v :=
  D_congr (D_not (D_and h (D_not h'))) fun v => by tauto
lemma D_iff {P Q : (ℕ → U) → Prop} (h : D P) (h' : D Q) : D fun v => (P v ↔ Q v) :=
  D_congr (D_and (D_imp h h') (D_imp h' h)) fun v => by tauto
lemma D_all {P : U → (ℕ → U) → Prop} (h : D fun v => P (v 0) fun n => v (n + 1)) :
    D fun v => ∀ x, P x v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.all p, fun v => forall_congr' fun x => hp (cons x v)⟩
lemma D_ex {P : U → (ℕ → U) → Prop} (h : D fun v => P (v 0) fun n => v (n + 1)) :
    D fun v => ∃ x, P x v :=
  D_congr (D_not (D_all (P := fun x v => ¬ P x v) (D_not h))) fun v => by
    simp only [not_forall, not_not]

lemma sat_ren (p : Fm) : ∀ r : ℕ → ℕ, ∃ q, ∀ v : ℕ → U,
    Sat (fun x y : U => x ∈ y) q v ↔ Sat (fun x y : U => x ∈ y) p fun n => v (r n) := by
  induction p with
  | mem i j => exact fun r => ⟨.mem (r i) (r j), fun _ => Iff.rfl⟩
  | eq i j => exact fun r => ⟨.eq (r i) (r j), fun _ => Iff.rfl⟩
  | neg p ih =>
    intro r
    obtain ⟨q, hq⟩ := ih r
    exact ⟨.neg q, fun v => not_congr (hq v)⟩
  | and p p' ih ih' =>
    intro r
    obtain ⟨q, hq⟩ := ih r
    obtain ⟨q', hq'⟩ := ih' r
    exact ⟨.and q q', fun v => and_congr (hq v) (hq' v)⟩
  | all p ih =>
    intro r
    obtain ⟨q, hq⟩ := ih fun n => Nat.casesOn n 0 fun n => r n + 1
    refine ⟨.all q, fun v => forall_congr' fun x => (hq (cons x v)).trans ?_⟩
    have : (fun n => cons x v (Nat.casesOn n 0 fun n => r n + 1)) = cons x fun n => v (r n) := by
      funext n
      cases n <;> rfl
    rw [this]

lemma D_ren {P : (ℕ → U) → Prop} (h : D P) (r : ℕ → ℕ) : D fun v => P fun n => v (r n) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := sat_ren p r
  exact ⟨q, fun v => (hq v).trans (hp _)⟩

lemma D_isPair (i j k : ℕ) : D fun v => v i = ZFSet.pair (v j) (v k) := by
  refine D_congr (P := fun v => ∀ z, z ∈ v i ↔ ((∀ x, x ∈ z ↔ x = v j) ∨
    ∀ x, x ∈ z ↔ (x = v j ∨ x = v k))) (D_all (D_iff (D_mem _ _) (D_or
      (D_all (D_iff (D_mem _ _) (D_eq _ _)))
      (D_all (D_iff (D_mem _ _) (D_or (D_eq _ _) (D_eq _ _))))))) fun v => ?_
  have h1 : ∀ z : U, (∀ x, x ∈ z ↔ x = v j) ↔ z = {v j} := fun z =>
    ⟨fun h => ZFSet.ext fun x => by rw [h, ZFSet.mem_singleton], by
      rintro rfl x
      exact ZFSet.mem_singleton⟩
  have h2 : ∀ z : U, (∀ x, x ∈ z ↔ (x = v j ∨ x = v k)) ↔ z = {v j, v k} := fun z =>
    ⟨fun h => ZFSet.ext fun x => by rw [h, ZFSet.mem_pair], by
      rintro rfl x
      exact ZFSet.mem_pair⟩
  simp only [h1, h2]
  constructor
  · intro h
    refine ZFSet.ext fun z => ?_
    rw [h]
    exact ZFSet.mem_pair.symm
  · intro h z
    rw [h]
    exact ZFSet.mem_pair

/-! ### Natural numbers -/

noncomputable def nz : ℕ → U
  | 0 => ∅
  | n + 1 => insert (nz n) (nz n)

lemma mem_nz {x : U} {n : ℕ} : x ∈ nz n ↔ ∃ k, k < n ∧ x = nz k := by
  induction n with
  | zero => simp [nz]
  | succ n ih =>
    rw [nz, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨n, n.lt_succ_self, h⟩
      · exact ⟨k, hk.trans n.lt_succ_self, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
      · exact Or.inr ⟨k, h', h⟩
      · exact Or.inl h

lemma nz_inj {a b : ℕ} : nz a = nz b ↔ a = b := by
  constructor
  · intro h
    rcases lt_trichotomy a b with h' | h' | h'
    · have h1 : nz a ∈ nz b := mem_nz.2 ⟨a, h', rfl⟩
      rw [h] at h1
      exact absurd h1 (ZFSet.mem_irrefl _)
    · exact h'
    · have h1 : nz b ∈ nz a := mem_nz.2 ⟨b, h', rfl⟩
      rw [h] at h1
      exact absurd h1 (ZFSet.mem_irrefl _)
  · rintro rfl
    rfl

lemma nz_lt {a b : ℕ} : nz a ∈ nz b ↔ a < b := by
  rw [mem_nz]
  constructor
  · rintro ⟨k, hk, h⟩
    rwa [nz_inj.1 h]
  · exact fun h => ⟨a, h, rfl⟩

lemma D_isN (i : ℕ) : D fun v => ∃ n : ℕ, nz n = v i := by
  refine D_congr (P := fun v => ∀ I : U, (∀ e : U, (∀ x : U, ¬ x ∈ e) → e ∈ I) →
    (∀ x : U, x ∈ I → ∀ y : U, (∀ z : U, z ∈ y ↔ (z = x ∨ z ∈ x)) → y ∈ I) → v i ∈ I)
    (D_all (D_imp (D_all (D_imp (D_all (D_not (D_mem _ _))) (D_mem _ _)))
      (D_imp (D_all (D_imp (D_mem _ _) (D_all (D_imp (D_all (D_iff (D_mem _ _)
        (D_or (D_eq _ _) (D_mem _ _)))) (D_mem _ _))))) (D_mem _ _)))) fun v => ?_
  constructor
  · intro h
    have h1 := h (ZFSet.range nz) (fun e he => by
        rw [(ZFSet.eq_empty e).2 he]
        exact ZFSet.mem_range.2 ⟨0, rfl⟩) (fun x hx y hy => by
        obtain ⟨n, rfl⟩ := ZFSet.mem_range.1 hx
        refine ZFSet.mem_range.2 ⟨n + 1, ZFSet.ext fun z => ?_⟩
        rw [hy, nz, ZFSet.mem_insert_iff])
    exact ZFSet.mem_range.1 h1
  · rintro ⟨n, hn⟩ I h0 h1
    rw [← hn]
    clear hn
    induction n with
    | zero => exact h0 _ fun x => ZFSet.notMem_empty x
    | succ n ih => exact h1 _ ih _ fun z => by rw [nz, ZFSet.mem_insert_iff]

open Classical in
/-- The natural number coded by a set. -/
noncomputable def val (z : U) : ℕ := if h : ∃ n, nz n = z then h.choose else 0

lemma val_nz (n : ℕ) : val (nz n) = n := by
  have h : ∃ m, nz m = nz n := ⟨n, rfl⟩
  unfold val
  rw [dif_pos h]
  exact nz_inj.1 h.choose_spec

lemma D_nzv (i j : ℕ) : D fun v => v i = nz (val (v j)) := by
  refine D_congr (P := fun v => ((∃ n, nz n = v j) ∧ v i = v j) ∨
    (¬ (∃ n, nz n = v j) ∧ ∀ x, ¬ x ∈ v i))
    (D_or (D_and (D_isN _) (D_eq _ _)) (D_and (D_not (D_isN _)) (D_all (D_not (D_mem _ _)))))
    fun v => ?_
  by_cases h : ∃ n, nz n = v j
  · have h1 : nz (val (v j)) = v j := by
      obtain ⟨n, hn⟩ := h
      rw [← hn, val_nz]
    rw [h1]
    simp only [h, true_and, not_true, false_and, or_false]
  · have h1 : val (v j) = 0 := by
      unfold val
      rw [dif_neg h]
    rw [h1]
    simp only [h, false_and, not_false_eq_true, true_and, false_or]
    exact (ZFSet.eq_empty _).symm

lemma D_vlt (i j : ℕ) : D fun v => val (v i) < val (v j) := by
  refine D_congr (P := fun v => ∃ x y : U, x = nz (val (v i)) ∧ y = nz (val (v j)) ∧ x ∈ y)
    (D_ex (D_ex (D_and (D_nzv _ _) (D_and (D_nzv _ _) (D_mem _ _))))) fun v => ⟨?_, ?_⟩
  · rintro ⟨_, _, rfl, rfl, h⟩
    exact nz_lt.1 h
  · exact fun h => ⟨_, _, rfl, rfl, nz_lt.2 h⟩

lemma D_veq (i j : ℕ) : D fun v => val (v i) = val (v j) := by
  refine D_congr (P := fun v => ∃ x : U, x = nz (val (v i)) ∧ x = nz (val (v j)))
    (D_ex (D_and (D_nzv _ _) (D_nzv _ _))) fun v => ⟨?_, ?_⟩
  · rintro ⟨_, rfl, h⟩
    exact nz_inj.1 h
  · exact fun h => ⟨_, rfl, nz_inj.2 h⟩

lemma D_vsucc (i j : ℕ) : D fun v => val (v i) = val (v j) + 1 := by
  refine D_congr (P := fun v => ∃ x y : U, x = nz (val (v i)) ∧ y = nz (val (v j)) ∧
    ∀ z : U, z ∈ x ↔ (z = y ∨ z ∈ y)) (D_ex (D_ex (D_and (D_nzv _ _) (D_and (D_nzv _ _)
      (D_all (D_iff (D_mem _ _) (D_or (D_eq _ _) (D_mem _ _)))))))) fun v => ⟨?_, ?_⟩
  · rintro ⟨_, _, rfl, rfl, h⟩
    refine nz_inj.1 (ZFSet.ext fun z => ?_)
    rw [h, nz, ZFSet.mem_insert_iff]
  · intro h
    refine ⟨_, _, rfl, rfl, fun z => ?_⟩
    rw [h, nz, ZFSet.mem_insert_iff]

lemma D_exN {P : ℕ → (ℕ → U) → Prop} (h : D fun v => P (val (v 0)) fun n => v (n + 1)) :
    D fun v => ∃ n, P n v := by
  refine D_congr (D_ex (P := fun x v => P (val x) v) h) fun v => ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, hx⟩
  · rintro ⟨n, hn⟩
    exact ⟨nz n, by rwa [val_nz]⟩

lemma D_allN {P : ℕ → (ℕ → U) → Prop} (h : D fun v => P (val (v 0)) fun n => v (n + 1)) :
    D fun v => ∀ n, P n v :=
  D_congr (D_not (D_exN (P := fun x v => ¬ P x v) (D_not h))) fun v => by
    simp only [not_exists, not_not]

lemma D_const (c : ℕ) : ∀ i, D fun v => val (v i) = c := by
  induction c with
  | zero =>
    exact fun i => D_congr (P := fun v => ∀ n, ¬ n < val (v i)) (D_allN (D_not (D_vlt _ _)))
      fun v => ⟨fun h => Nat.eq_zero_of_not_pos (h 0), fun h n => by omega⟩
  | succ c ih =>
    exact fun i => D_congr (P := fun v => ∃ n, val (v i) = n + 1 ∧ n = c)
      (D_exN (D_and (D_vsucc _ _) (ih _))) fun v => ⟨by rintro ⟨n, h, rfl⟩; exact h,
        fun h => ⟨c, h, rfl⟩⟩

lemma D_pmem (i j k : ℕ) : D fun v => ZFSet.pair (nz (val (v j))) (v k) ∈ v i := by
  refine D_congr (P := fun v => ∃ p x : U, x = nz (val (v j)) ∧ p = ZFSet.pair x (v k) ∧ p ∈ v i)
    (D_ex (D_ex (D_and (D_nzv _ _) (D_and (D_isPair _ _ _) (D_mem _ _))))) fun v => ⟨?_, ?_⟩
  · rintro ⟨_, _, rfl, rfl, h⟩
    exact h
  · exact fun h => ⟨_, _, rfl, rfl, h⟩

lemma D_pmemN (i j k : ℕ) :
    D fun v => ZFSet.pair (nz (val (v j))) (nz (val (v k))) ∈ v i := by
  refine D_congr (P := fun v => ∃ y : U, y = nz (val (v k)) ∧
    ZFSet.pair (nz (val (v j))) y ∈ v i)
    (D_ex (D_and (D_nzv _ _) (D_pmem _ _ _))) fun v => ⟨?_, ?_⟩
  · rintro ⟨_, rfl, h⟩
    exact h
  · exact fun h => ⟨_, rfl, h⟩

/-! ### Sequences of natural numbers and recursion -/

/-- The sequence coded by a set. -/
noncomputable def sv (S : U) (k : ℕ) : ℕ := sInf {l | ZFSet.pair (nz k) (nz l) ∈ S}

lemma sInf_eq (A : Set ℕ) (l : ℕ) :
    ((l ∈ A ∧ ∀ l', l' < l → ¬ l' ∈ A) ∨ ((∀ l', ¬ l' ∈ A) ∧ l = 0)) ↔ sInf A = l := by
  rcases A.eq_empty_or_nonempty with rfl | h
  · simp [eq_comm]
  · constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
      · exact le_antisymm (Nat.sInf_le h1) (not_lt.1 fun h' => h2 _ h' (Nat.sInf_mem h))
      · exact absurd (Nat.sInf_mem h) (h1 _)
    · rintro rfl
      exact Or.inl ⟨Nat.sInf_mem h, fun l' h' => Nat.notMem_of_lt_sInf h'⟩

lemma D_sv (i j k : ℕ) : D fun v => sv (v i) (val (v j)) = val (v k) := by
  refine D_congr (P := fun v => (ZFSet.pair (nz (val (v j))) (nz (val (v k))) ∈ v i ∧
    ∀ l, l < val (v k) → ¬ ZFSet.pair (nz (val (v j))) (nz l) ∈ v i) ∨
    ((∀ l, ¬ ZFSet.pair (nz (val (v j))) (nz l) ∈ v i) ∧ val (v k) = 0))
    (D_or (D_and (D_pmemN _ _ _) (D_allN (D_imp (D_vlt _ _) (D_not (D_pmemN _ _ _)))))
      (D_and (D_allN (D_not (D_pmemN _ _ _))) (D_const 0 _))) fun v => ?_
  exact sInf_eq {l | ZFSet.pair (nz (val (v j))) (nz l) ∈ v i} (val (v k))

lemma sv_surj (s : ℕ → ℕ) : ∃ S, sv S = s := by
  refine ⟨ZFSet.range fun k : ℕ => ZFSet.pair (nz k) (nz (s k)), funext fun k => ?_⟩
  unfold sv
  have : {l | ZFSet.pair (nz k) (nz l) ∈ ZFSet.range fun k : ℕ => ZFSet.pair (nz k) (nz (s k))} =
      {s k} := by
    ext l
    simp only [Set.mem_ofPred_eq, ZFSet.mem_range, ZFSet.pair_inj, nz_inj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨k, rfl, rfl⟩
  rw [this, csInf_singleton]

lemma D_exS {P : (ℕ → ℕ) → (ℕ → U) → Prop} (h : D fun v => P (sv (v 0)) fun n => v (n + 1)) :
    D fun v => ∃ s, P s v := by
  refine D_congr (D_ex (P := fun x v => P (sv x) v) h) fun v => ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, hx⟩
  · rintro ⟨s, hs⟩
    obtain ⟨S, rfl⟩ := sv_surj s
    exact ⟨S, hs⟩

/-- Recursion with initial values in `A` and step relation `St`. -/
def Rc (A : ℕ → Prop) (St : ℕ → ℕ → ℕ → Prop) (n m : ℕ) : Prop :=
  ∃ s : ℕ → ℕ, A (s 0) ∧ (∀ k, k < n → St k (s k) (s (k + 1))) ∧ s n = m

def r1 : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + 3

def r2 : ℕ → ℕ
  | 0 => 3
  | 1 => 1
  | 2 => 0
  | n + 3 => n + 5

lemma D_rec {A : ℕ → (ℕ → U) → Prop} {St : ℕ → ℕ → ℕ → (ℕ → U) → Prop}
    (hA : D fun v => A (val (v 0)) fun n => v (n + 1))
    (hSt : D fun v => St (val (v 0)) (val (v 1)) (val (v 2)) fun n => v (n + 3)) (i j : ℕ) :
    D fun v => Rc (fun x => A x v) (fun k x y => St k x y v) (val (v i)) (val (v j)) := by
  refine D_congr (P := fun v => ∃ s : ℕ → ℕ, (∃ z x : ℕ, z = 0 ∧ s z = x ∧ A x v) ∧
    (∀ k, k < val (v i) → ∃ k' x y : ℕ, k' = k + 1 ∧ s k = x ∧ s k' = y ∧ St k x y v) ∧
    s (val (v i)) = val (v j)) ?_ fun v => ?_
  · refine D_exS (D_and (D_exN (D_exN (D_and (D_const 0 _) (D_and (D_sv _ _ _) ?_))))
      (D_and (D_allN (D_imp (D_vlt _ _) (D_exN (D_exN (D_exN (D_and (D_vsucc _ _)
        (D_and (D_sv _ _ _) (D_and (D_sv _ _ _) ?_)))))))) (D_sv _ _ _)))
    · exact D_ren hA r1
    · exact D_ren hSt r2
  · refine exists_congr fun s => and_congr ?_ (and_congr (forall₂_congr fun k _ => ?_) Iff.rfl)
    · constructor
      · rintro ⟨_, _, rfl, rfl, h⟩
        exact h
      · exact fun h => ⟨_, _, rfl, rfl, h⟩
    · constructor
      · rintro ⟨_, _, _, rfl, rfl, rfl, h⟩
        exact h
      · exact fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩

lemma rc_total {A : ℕ → Prop} {St : ℕ → ℕ → ℕ → Prop} (F : ℕ → ℕ) (h0 : ∀ x, A x ↔ x = F 0)
    (hs : ∀ k y, St k (F k) y ↔ y = F (k + 1)) (n m : ℕ) : Rc A St n m ↔ F n = m := by
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    have : ∀ k, k ≤ n → s k = F k := by
      intro k
      induction k with
      | zero => exact fun _ => (h0 _).1 h1
      | succ k ih =>
        intro hk
        have := h2 k hk
        rw [ih (Nat.le_of_succ_le hk)] at this
        exact (hs _ _).1 this
    rw [← this n le_rfl, h3]
  · intro h
    exact ⟨F, (h0 _).2 rfl, fun k _ => (hs _ _).2 rfl, h⟩

lemma D_vadd (i j k : ℕ) : D fun v => val (v i) + val (v j) = val (v k) :=
  D_congr (D_rec (A := fun x v => x = val (v i)) (St := fun _ x y _ => y = x + 1)
    (D_veq _ _) (D_vsucc _ _) j k) fun v =>
      rc_total (fun n => val (v i) + n) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) _ _

lemma D_vmul (i j k : ℕ) : D fun v => val (v i) * val (v j) = val (v k) :=
  D_congr (D_rec (A := fun x _ => x = 0) (St := fun _ x y v => x + val (v i) = y)
    (D_const 0 _) (D_vadd _ _ _) j k) fun v =>
      rc_total (fun n => val (v i) * n) (fun _ => by rw [Nat.mul_zero])
        (fun k y => by rw [Nat.mul_succ]; exact eq_comm) _ _

lemma D_vpair (i j k : ℕ) : D fun v => Nat.pair (val (v i)) (val (v j)) = val (v k) := by
  refine D_congr (P := fun v => (val (v i) < val (v j) ∧ ∃ t : ℕ, val (v j) * val (v j) = t ∧
    t + val (v i) = val (v k)) ∨ (¬ val (v i) < val (v j) ∧ ∃ t u : ℕ,
      val (v i) * val (v i) = t ∧ t + val (v i) = u ∧ u + val (v j) = val (v k)))
    (D_or (D_and (D_vlt _ _) (D_exN (D_and (D_vmul _ _ _) (D_vadd _ _ _))))
      (D_and (D_not (D_vlt _ _)) (D_exN (D_exN (D_and (D_vmul _ _ _)
        (D_and (D_vadd _ _ _) (D_vadd _ _ _))))))) fun v => ?_
  unfold Nat.pair
  by_cases h : val (v i) < val (v j)
  · simp only [h, true_and, not_true, false_and, or_false, if_true, exists_eq_left']
  · simp only [h, true_and, false_and, false_or, if_false, not_false_eq_true]
    constructor
    · rintro ⟨_, _, rfl, rfl, h'⟩
      exact h'
    · exact fun h' => ⟨_, _, rfl, rfl, h'⟩

/-! ### Relative recursion is definable -/

/-- The graph of the partial function `f` is definable. -/
def Df (f : ℕ →. ℕ) : Prop := ∀ i j, D fun v => val (v j) ∈ f (val (v i))

lemma mem_prec (A : Part ℕ) (h : ℕ → ℕ →. ℕ) (n : ℕ) : ∀ m,
    Rc (fun x => x ∈ A) (fun k x y => y ∈ h k x) n m ↔
      m ∈ (Nat.rec A (fun y IH => IH >>= fun i => h y i) n : Part ℕ) := by
  induction n with
  | zero =>
    intro m
    constructor
    · rintro ⟨s, h1, -, rfl⟩
      exact h1
    · exact fun hm => ⟨fun _ => m, hm, fun k hk => absurd hk (Nat.not_lt_zero k), rfl⟩
  | succ n ih =>
    intro m
    have e : m ∈ (Nat.rec A (fun y IH => IH >>= fun i => h y i) (n + 1) : Part ℕ) ↔
        ∃ x ∈ (Nat.rec A (fun y IH => IH >>= fun i => h y i) n : Part ℕ), m ∈ h n x :=
      Part.mem_bind_iff
    rw [e]
    constructor
    · rintro ⟨s, h1, h2, rfl⟩
      exact ⟨s n, (ih _).1 ⟨s, h1, fun k hk => h2 k (hk.trans n.lt_succ_self), rfl⟩,
        h2 n n.lt_succ_self⟩
    · rintro ⟨x, hx, hm⟩
      obtain ⟨s, h1, h2, rfl⟩ := (ih _).2 hx
      refine ⟨fun k => if k ≤ n then s k else m, ?_, fun k hk => ?_, ?_⟩
      · simpa using h1
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
        · simp only [h'.le, if_true, Nat.succ_le_of_lt h']
          exact h2 k h'
        · simp only [le_refl, if_true, Nat.not_succ_le_self, if_false]
          exact hm
      · simp

lemma df_rec {g f : ℕ →. ℕ} (hg : Df g) (hf : Nat.RecursiveIn {g} f) : Df f := by
  induction hf with
  | zero =>
    exact fun i j => D_congr (D_const 0 j) fun v => (Part.mem_some_iff (a := 0)).symm
  | succ =>
    exact fun i j => D_congr (D_vsucc j i) fun v => (Part.mem_some_iff).symm
  | left =>
    refine fun i j => D_congr (P := fun v => ∃ b, Nat.pair (val (v j)) b = val (v i))
      (D_exN (D_vpair _ _ _)) fun v => Iff.trans ?_ (Part.mem_some_iff).symm
    constructor
    · rintro ⟨b, hb⟩
      rw [← hb, Nat.unpair_pair]
    · intro h
      exact ⟨(Nat.unpair (val (v i))).2, by rw [h, Nat.pair_unpair]⟩
  | right =>
    refine fun i j => D_congr (P := fun v => ∃ b, Nat.pair b (val (v j)) = val (v i))
      (D_exN (D_vpair _ _ _)) fun v => Iff.trans ?_ (Part.mem_some_iff).symm
    constructor
    · rintro ⟨b, hb⟩
      rw [← hb, Nat.unpair_pair]
    · intro h
      exact ⟨(Nat.unpair (val (v i))).1, by rw [h, Nat.pair_unpair]⟩
  | oracle g' hg' =>
    rw [Set.mem_singleton_iff.1 hg']
    exact hg
  | @pair f h _ _ ihf ihh =>
    refine fun i j => D_congr (P := fun v => ∃ a b, a ∈ f (val (v i)) ∧ b ∈ h (val (v i)) ∧
      Nat.pair a b = val (v j)) (D_exN (D_exN (D_and (ihf _ _) (D_and (ihh _ _) (D_vpair _ _ _)))))
      fun v => ?_
    simp [Seq.seq]
  | @comp f h _ _ ihf ihh =>
    refine fun i j => D_congr (P := fun v => ∃ a, a ∈ h (val (v i)) ∧ val (v j) ∈ f a)
      (D_exN (D_and (ihh _ _) (ihf _ _))) fun v => ?_
    exact (Part.mem_bind_iff).symm
  | @prec f h _ _ ihf ihh =>
    refine fun i j => D_congr (P := fun v => ∃ a n, Nat.pair a n = val (v i) ∧
      Rc (fun x => x ∈ f a) (fun k x y => y ∈ h (Nat.pair a (Nat.pair k x))) n (val (v j)))
      (D_exN (D_exN (D_and (D_vpair _ _ _) (D_rec (A := fun x v => x ∈ f (val (v 1)))
        (St := fun k x y v => y ∈ h (Nat.pair (val (v 1)) (Nat.pair k x))) (ihf _ _) ?_ 0 (j + 2)))))
      fun v => ?_
    · refine D_congr (P := fun v => ∃ p q, Nat.pair (val (v 0)) (val (v 1)) = p ∧
        Nat.pair (val (v 4)) p = q ∧ val (v 2) ∈ h q)
        (D_exN (D_exN (D_and (D_vpair _ _ _) (D_and (D_vpair _ _ _) (ihh _ _))))) fun v => ⟨?_, ?_⟩
      · rintro ⟨_, _, rfl, rfl, h⟩
        exact h
      · exact fun h => ⟨_, _, rfl, rfl, h⟩
    · constructor
      · rintro ⟨a, n, h1, h2⟩
        rw [← h1]
        simp only [Nat.unpair_pair]
        exact (mem_prec (f a) (fun k x => h (Nat.pair a (Nat.pair k x))) n _).1 h2
      · intro h1
        refine ⟨(Nat.unpair (val (v i))).1, (Nat.unpair (val (v i))).2, Nat.pair_unpair _, ?_⟩
        exact (mem_prec (f _) (fun k x => h (Nat.pair _ (Nat.pair k x))) _ _).2 h1
  | @rfind f _ ihf =>
    refine fun i j => D_congr (P := fun v => (∃ p z, Nat.pair (val (v i)) (val (v j)) = p ∧ z = 0 ∧
      z ∈ f p) ∧ ∀ m, m < val (v j) → ∃ p z, Nat.pair (val (v i)) m = p ∧ ¬ z = 0 ∧ z ∈ f p)
      (D_and (D_exN (D_exN (D_and (D_vpair _ _ _) (D_and (D_const 0 _) (ihf _ _)))))
        (D_allN (D_imp (D_vlt _ _) (D_exN (D_exN (D_and (D_vpair _ _ _)
          (D_and (D_not (D_const 0 _)) (ihf _ _)))))))) fun v => ?_
    refine Iff.trans ?_ (Nat.mem_rfind).symm
    refine and_congr ⟨?_, fun h => ?_⟩ ⟨fun h m hm => ?_, fun h m hm => ?_⟩
    · rintro ⟨_, _, rfl, rfl, h⟩
      exact (Part.mem_map_iff _).2 ⟨0, h, by simp⟩
    · obtain ⟨a, ha, h⟩ := (Part.mem_map_iff _).1 h
      exact ⟨_, a, rfl, by simpa using h, ha⟩
    · obtain ⟨_, a, rfl, ha, h'⟩ := h m hm
      exact (Part.mem_map_iff _).2 ⟨a, h', by simpa using ha⟩
    · obtain ⟨a, ha, h'⟩ := (Part.mem_map_iff _).1 (h hm)
      exact ⟨_, a, rfl, by simpa using h', ha⟩


/-! ### Truth in a definable set is definable -/

lemma D_c5 (r i j : ℕ) : D fun v => 5 * val (v i) + r = val (v j) := by
  refine D_congr (P := fun v => ∃ f t r' : ℕ, f = 5 ∧ f * val (v i) = t ∧ r' = r ∧
    t + r' = val (v j)) (D_exN (D_exN (D_exN (D_and (D_const _ _) (D_and (D_vmul _ _ _)
      (D_and (D_const _ _) (D_vadd _ _ _))))))) fun v => ⟨?_, ?_⟩
  · rintro ⟨_, _, _, rfl, rfl, rfl, h⟩
    exact h
  · exact fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩

/-- `A` codes an assignment of the variables into `M`. -/
def IsAsg (M A : U) : Prop :=
  (∀ p : U, p ∈ A → ∃ k : ℕ, ∃ x y : U, x ∈ M ∧ y = nz k ∧ p = ZFSet.pair y x) ∧
  ∀ k : ℕ, ∃ x : U, x ∈ M ∧ ZFSet.pair (nz k) x ∈ A ∧ ∀ y : U, ZFSet.pair (nz k) y ∈ A → y = x

lemma D_IsAsg (a b : ℕ) : D fun v => IsAsg (v a) (v b) := by
  unfold IsAsg
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_isPair _ _ _
    | exact D_nzv _ _
    | exact D_vlt _ _
    | exact D_vsucc _ _
    | exact D_const _ _
    | exact D_pmem _ _ _
    | exact D_c5 _ _ _
    | exact D_vpair _ _ _
    | exact D_vadd _ _ _
    | exact D_vmul _ _ _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_allN
    | apply D_exN
    | apply D_all
    | apply D_ex

/-- `B` contains the assignment `A` shifted by one, with new value `x` at `0`. -/
def IsCons (x A B : U) : Prop :=
  (∃ z : ℕ, z = 0 ∧ ZFSet.pair (nz z) x ∈ B) ∧
  ∀ k k' : ℕ, k' = k + 1 → ∀ z : U, ZFSet.pair (nz k) z ∈ A → ZFSet.pair (nz k') z ∈ B

lemma D_IsCons (a b c : ℕ) : D fun v => IsCons (v a) (v b) (v c) := by
  unfold IsCons
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_isPair _ _ _
    | exact D_nzv _ _
    | exact D_vlt _ _
    | exact D_vsucc _ _
    | exact D_const _ _
    | exact D_pmem _ _ _
    | exact D_c5 _ _ _
    | exact D_vpair _ _ _
    | exact D_vadd _ _ _
    | exact D_vmul _ _ _
    | exact D_IsAsg _ _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_allN
    | apply D_exN
    | apply D_all
    | apply D_ex

/-- `T` satisfies the clauses of Tarski's definition of truth for `M`. -/
def Sc (T M : U) : Prop := ∀ A : U, IsAsg M A →
  (∀ i j p n : ℕ, Nat.pair i j = p →
    (5 * p + 0 = n → (ZFSet.pair (nz n) A ∈ T ↔
      ∃ x y : U, ZFSet.pair (nz i) x ∈ A ∧ ZFSet.pair (nz j) y ∈ A ∧ x ∈ y)) ∧
    (5 * p + 1 = n → (ZFSet.pair (nz n) A ∈ T ↔
      ∃ x : U, ZFSet.pair (nz i) x ∈ A ∧ ZFSet.pair (nz j) x ∈ A)) ∧
    (5 * p + 3 = n → (ZFSet.pair (nz n) A ∈ T ↔
      (ZFSet.pair (nz i) A ∈ T ∧ ZFSet.pair (nz j) A ∈ T)))) ∧
  ∀ c n : ℕ, (5 * c + 2 = n → (ZFSet.pair (nz n) A ∈ T ↔ ¬ ZFSet.pair (nz c) A ∈ T)) ∧
    (5 * c + 4 = n → (ZFSet.pair (nz n) A ∈ T ↔
      ∀ x : U, x ∈ M → ∀ B : U, IsAsg M B → IsCons x A B → ZFSet.pair (nz c) B ∈ T))

lemma D_Sc (a b : ℕ) : D fun v => Sc (v a) (v b) := by
  unfold Sc
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_isPair _ _ _
    | exact D_nzv _ _
    | exact D_vlt _ _
    | exact D_vsucc _ _
    | exact D_const _ _
    | exact D_pmem _ _ _
    | exact D_c5 _ _ _
    | exact D_vpair _ _ _
    | exact D_vadd _ _ _
    | exact D_vmul _ _ _
    | exact D_IsAsg _ _
    | exact D_IsCons _ _ _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_allN
    | apply D_exN
    | apply D_all
    | apply D_ex

def ThP (n : ℕ) (M : U) : Prop :=
  ∀ T : U, Sc T M → ∀ A : U, IsAsg M A → ZFSet.pair (nz n) A ∈ T

lemma D_ThP (i j : ℕ) : D fun v => ThP (val (v i)) (v j) :=
  D_all (D_imp (D_Sc _ _) (D_all (D_imp (D_IsAsg _ _) (D_pmem _ _ _))))

/-- The graph of an assignment. -/
noncomputable def gr (v : ℕ → U) : U := ZFSet.range fun k : ℕ => ZFSet.pair (nz k) (v k)

lemma mem_gr {v : ℕ → U} {k : ℕ} {x : U} : ZFSet.pair (nz k) x ∈ gr v ↔ x = v k := by
  unfold gr
  simp only [ZFSet.mem_range, ZFSet.pair_inj, nz_inj]
  constructor
  · rintro ⟨_, rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨k, rfl, rfl⟩

lemma gr_inj {v u : ℕ → U} (h : gr v = gr u) : v = u := by
  funext k
  exact mem_gr.1 (h ▸ mem_gr.2 rfl)

variable {M : U}

lemma asg_gr (v : ℕ → {x : U // x ∈ M}) : IsAsg M (gr fun k => (v k).1) := by
  refine ⟨fun p hp => ?_, fun k => ⟨(v k).1, (v k).2, mem_gr.2 rfl, fun y hy => mem_gr.1 hy⟩⟩
  obtain ⟨k, rfl⟩ := ZFSet.mem_range.1 hp
  exact ⟨k, (v k).1, _, (v k).2, rfl, rfl⟩

lemma asg_ex {A : U} (hA : IsAsg M A) : ∃ v : ℕ → {x : U // x ∈ M}, A = gr fun k => (v k).1 := by
  choose f h1 h2 h3 using hA.2
  refine ⟨fun k => ⟨f k, h1 k⟩, ZFSet.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨k, x, _, -, rfl, rfl⟩ := hA.1 p hp
    exact mem_gr.2 (h3 k x hp)
  · obtain ⟨k, rfl⟩ := ZFSet.mem_range.1 hp
    exact h2 k

lemma isCons_iff {x : U} {v u : ℕ → U} : IsCons x (gr v) (gr u) ↔ u = cons x v := by
  unfold IsCons
  simp only [mem_gr]
  constructor
  · rintro ⟨⟨_, rfl, h⟩, h'⟩
    funext k
    cases k with
    | zero => exact h.symm
    | succ k => exact (h' k _ rfl _ rfl).symm
  · rintro rfl
    refine ⟨⟨0, rfl, rfl⟩, ?_⟩
    rintro k _ rfl z rfl
    rfl

lemma cons_coe (x : {x : U // x ∈ M}) (v : ℕ → {x : U // x ∈ M}) :
    (fun k => (cons x v k).1) = cons x.1 fun k => (v k).1 := by
  funext k
  cases k <;> rfl

lemma dec0 (q : ℕ) : dec (5 * q + 0) = .mem (Nat.unpair q).1 (Nat.unpair q).2 := by
  have h : (5 * q + 0) / 5 = q := by omega
  rw [dec, if_pos (by omega), h]
lemma dec1 (q : ℕ) : dec (5 * q + 1) = .eq (Nat.unpair q).1 (Nat.unpair q).2 := by
  have h : (5 * q + 1) / 5 = q := by omega
  rw [dec, if_neg (by omega), if_pos (by omega), h]
lemma dec2 (q : ℕ) : dec (5 * q + 2) = .neg (dec q) := by
  have h : (5 * q + 2) / 5 = q := by omega
  rw [dec, if_neg (by omega), if_neg (by omega), if_pos (by omega), h]
lemma dec3 (q : ℕ) :
    dec (5 * q + 3) = .and (dec (Nat.unpair q).1) (dec (Nat.unpair q).2) := by
  have h : (5 * q + 3) / 5 = q := by omega
  rw [dec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), h]
lemma dec4 (q : ℕ) : dec (5 * q + 4) = .all (dec q) := by
  have h : (5 * q + 4) / 5 = q := by omega
  rw [dec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), h]

/-- Satisfaction in `M`. -/
abbrev SatM (M : U) (p : Fm) (v : ℕ → {x : U // x ∈ M}) : Prop :=
  Sat (fun x y : {x : U // x ∈ M} => x.1 ∈ y.1) p v

lemma sem_mem (i j : ℕ) (v : ℕ → {x : U // x ∈ M}) :
    (∃ x y : U, ZFSet.pair (nz i) x ∈ gr (fun k => (v k).1) ∧
      ZFSet.pair (nz j) y ∈ gr (fun k => (v k).1) ∧ x ∈ y) ↔ SatM M (.mem i j) v := by
  simp only [mem_gr]
  constructor
  · rintro ⟨_, _, rfl, rfl, h⟩
    exact h
  · exact fun h => ⟨_, _, rfl, rfl, h⟩

lemma sem_eq (i j : ℕ) (v : ℕ → {x : U // x ∈ M}) :
    (∃ x : U, ZFSet.pair (nz i) x ∈ gr (fun k => (v k).1) ∧
      ZFSet.pair (nz j) x ∈ gr (fun k => (v k).1)) ↔ SatM M (.eq i j) v := by
  simp only [mem_gr]
  constructor
  · rintro ⟨_, rfl, h⟩
    exact Subtype.ext h
  · intro h
    exact ⟨_, rfl, congrArg Subtype.val h⟩

lemma sem_all {T : U} {c : ℕ} (hT : ∀ u : ℕ → {x : U // x ∈ M},
    ZFSet.pair (nz c) (gr fun k => (u k).1) ∈ T ↔ SatM M (dec c) u)
    (v : ℕ → {x : U // x ∈ M}) :
    (∀ x : U, x ∈ M → ∀ B : U, IsAsg M B → IsCons x (gr fun k => (v k).1) B →
      ZFSet.pair (nz c) B ∈ T) ↔ SatM M (.all (dec c)) v := by
  constructor
  · intro h x
    exact (hT _).1 (h x.1 x.2 _ (asg_gr (cons x v)) (isCons_iff.2 (cons_coe x v)))
  · intro h x hx B hB hc
    obtain ⟨u, rfl⟩ := asg_ex hB
    have h1 := isCons_iff.1 hc
    rw [← cons_coe ⟨x, hx⟩ v] at h1
    rw [h1]
    exact (hT _).2 (h ⟨x, hx⟩)

lemma sc_sat {T : U} (h : Sc T M) (n : ℕ) : ∀ v : ℕ → {x : U // x ∈ M},
    ZFSet.pair (nz n) (gr fun k => (v k).1) ∈ T ↔ SatM M (dec n) v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v
    have h1 := h _ (asg_gr v)
    obtain ⟨q, hq⟩ : ∃ q, n = 5 * q + 0 ∨ n = 5 * q + 1 ∨ n = 5 * q + 2 ∨ n = 5 * q + 3 ∨
      n = 5 * q + 4 := ⟨n / 5, by omega⟩
    have hl := Nat.unpair_left_le q
    have hr := Nat.unpair_right_le q
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [(h1.1 _ _ q _ (Nat.pair_unpair q)).1 rfl, dec0, sem_mem]
    · rw [(h1.1 _ _ q _ (Nat.pair_unpair q)).2.1 rfl, dec1, sem_eq]
    · rw [(h1.2 q _).1 rfl, dec2, ih q (by omega)]
      exact Iff.rfl
    · rw [(h1.1 _ _ q _ (Nat.pair_unpair q)).2.2 rfl, dec3, ih _ (by omega), ih _ (by omega)]
      exact Iff.rfl
    · rw [(h1.2 q _).2 rfl, dec4, sem_all (ih q (by omega))]

lemma ex_T (M : U) : ∃ T : U, ∀ (n : ℕ) (v : ℕ → {x : U // x ∈ M}),
    ZFSet.pair (nz n) (gr fun k => (v k).1) ∈ T ↔ SatM M (dec n) v := by
  refine ⟨ZFSet.sep (fun p => ∃ (n : ℕ) (v : ℕ → {x : U // x ∈ M}),
    p = ZFSet.pair (nz n) (gr fun k => (v k).1) ∧ SatM M (dec n) v)
    (ZFSet.prod (ZFSet.range nz) (ZFSet.powerset (ZFSet.prod (ZFSet.range nz) M))), fun n v => ?_⟩
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨-, m, u, h, hs⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 h
    have h3 : v = u := by
      funext k
      exact Subtype.ext (congrFun (gr_inj h2) k)
    rw [nz_inj.1 h1, h3]
    exact hs
  · refine fun h => ⟨ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨n, rfl⟩, ?_⟩, n, v, rfl, h⟩
    rw [ZFSet.mem_powerset]
    intro p hp
    obtain ⟨k, rfl⟩ := ZFSet.mem_range.1 hp
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨k, rfl⟩, (v k).2⟩

lemma sc_T {T : U} (hT : ∀ (n : ℕ) (v : ℕ → {x : U // x ∈ M}),
    ZFSet.pair (nz n) (gr fun k => (v k).1) ∈ T ↔ SatM M (dec n) v) : Sc T M := by
  intro A hA
  obtain ⟨v, rfl⟩ := asg_ex hA
  constructor
  · rintro i j _ n rfl
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      rw [hT, dec0, Nat.unpair_pair, sem_mem]
    · rintro rfl
      rw [hT, dec1, Nat.unpair_pair, sem_eq]
    · rintro rfl
      rw [hT, dec3, Nat.unpair_pair, hT, hT]
      exact Iff.rfl
  · intro c n
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [hT, dec2, hT]
      exact Iff.rfl
    · rintro rfl
      rw [hT, dec4, sem_all (hT c)]

lemma thP_iff (n : ℕ) (M : U) : ThP n M ↔ n ∈ ThSet M := by
  constructor
  · intro h v
    obtain ⟨T, hT⟩ := ex_T M
    exact (hT n v).1 (h T (sc_T hT) _ (asg_gr v))
  · intro h T hT A hA
    obtain ⟨v, rfl⟩ := asg_ex hA
    exact (sc_sat hT n v).2 (h v)

lemma D_ThSet (hM : IsDefinable M) (i : ℕ) : D fun v => val (v i) ∈ ThSet M := by
  have hM' : D fun v => v 0 = M := hM
  refine D_congr (P := fun v => ∃ m : U, m = M ∧ ThP (val (v i)) m)
    (D_ex (D_and (D_ren hM' fun _ => 0) (D_ThP _ _))) fun v => ?_
  rw [exists_eq_left, thP_iff]

lemma mem_chi {A : Set ℕ} {n m : ℕ} : m ∈ chi A n ↔ (n ∈ A ∧ m = 1) ∨ (¬ n ∈ A ∧ m = 0) := by
  unfold chi
  refine Part.mem_some_iff.trans ?_
  by_cases h : n ∈ A <;> simp [h]

lemma df_chi {A : Set ℕ} (h : ∀ i, D fun v => val (v i) ∈ A) : Df (chi A) := fun i j =>
  D_congr (D_or (D_and (h i) (D_const 1 j)) (D_and (D_not (h i)) (D_const 0 j))) fun _ =>
    mem_chi.symm

/-! ### Truth in the universe is not definable -/

def enc : Fm → ℕ
  | .mem i j => 5 * Nat.pair i j + 0
  | .eq i j => 5 * Nat.pair i j + 1
  | .neg p => 5 * enc p + 2
  | .and p q => 5 * Nat.pair (enc p) (enc q) + 3
  | .all p => 5 * enc p + 4

lemma dec_enc (p : Fm) : dec (enc p) = p := by
  induction p with
  | mem i j => rw [enc, dec0, Nat.unpair_pair]
  | eq i j => rw [enc, dec1, Nat.unpair_pair]
  | neg p ih => rw [enc, dec2, ih]
  | and p q ih ih' => rw [enc, dec3, Nat.unpair_pair, ih, ih']
  | all p ih => rw [enc, dec4, ih]

/-- A formula that defines the natural number `n`. -/
def NF (z s : Fm) : ℕ → Fm
  | 0 => z
  | n + 1 => .neg (.all (.neg (.and (NF z s n) s)))

/-- The number of the sentence stating that the formula with number `m` holds for `n`. -/
def sb (z s : Fm) (n m : ℕ) : ℕ :=
  5 * (5 * (5 * Nat.pair (enc (NF z s n)) (5 * m + 2) + 3) + 2) + 4

lemma D_NF (z s : Fm) (i j : ℕ) : D fun v => enc (NF z s (val (v i))) = val (v j) := by
  refine D_congr (D_rec (A := fun x _ => x = enc z) (St := fun _ x y _ => ∃ t p a b c : ℕ,
    t = enc s ∧ Nat.pair x t = p ∧ 5 * p + 3 = a ∧ 5 * a + 2 = b ∧ 5 * b + 4 = c ∧ 5 * c + 2 = y)
    (D_const _ _) (D_exN (D_exN (D_exN (D_exN (D_exN (D_and (D_const _ _) (D_and (D_vpair _ _ _)
      (D_and (D_c5 _ _ _) (D_and (D_c5 _ _ _) (D_and (D_c5 _ _ _) (D_c5 _ _ _)))))))))))
    i j) fun v => rc_total (fun n => enc (NF z s n)) (fun _ => Iff.rfl) (fun k y => ⟨?_, ?_⟩) _ _
  · rintro ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h⟩
    exact h.symm
  · rintro rfl
    exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma D_sb (z s : Fm) (i k j : ℕ) :
    D fun v => sb z s (val (v i)) (val (v k)) = val (v j) := by
  refine D_congr (P := fun v => ∃ x m p a b : ℕ, enc (NF z s (val (v i))) = x ∧
    5 * val (v k) + 2 = m ∧ Nat.pair x m = p ∧ 5 * p + 3 = a ∧ 5 * a + 2 = b ∧
    5 * b + 4 = val (v j)) (D_exN (D_exN (D_exN (D_exN (D_exN (D_and (D_NF _ _ _ _)
      (D_and (D_c5 _ _ _) (D_and (D_vpair _ _ _) (D_and (D_c5 _ _ _) (D_and (D_c5 _ _ _)
        (D_c5 _ _ _))))))))))) fun v => ⟨?_, ?_⟩
  · rintro ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h⟩
    exact h
  · exact fun h => ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h⟩

lemma not_df : ¬ Df (chi ThV) := by
  intro h
  obtain ⟨z, hz⟩ : D fun v => ∀ x : U, ¬ x ∈ v 0 := D_all (D_not (D_mem _ _))
  obtain ⟨s, hs⟩ : D fun v => ∀ x : U, x ∈ v 1 ↔ (x = v 0 ∨ x ∈ v 0) :=
    D_all (D_iff (D_mem _ _) (D_or (D_eq _ _) (D_mem _ _)))
  have hN : ∀ n (v : ℕ → U), Sat (fun x y : U => x ∈ y) (NF z s n) v ↔ v 0 = nz n := by
    intro n
    induction n with
    | zero => exact fun v => (hz v).trans (ZFSet.eq_empty _).symm
    | succ n ih =>
      intro v
      have e : Sat (fun x y : U => x ∈ y) (NF z s (n + 1)) v ↔
          ¬ ∀ x : U, ¬ (Sat (fun x y : U => x ∈ y) (NF z s n) (cons x v) ∧
            Sat (fun x y : U => x ∈ y) s (cons x v)) := Iff.rfl
      rw [e]
      simp only [ih, hs, not_forall, not_not]
      constructor
      · rintro ⟨x, h1, h2⟩
        have h1' : x = nz n := h1
        subst h1'
        refine ZFSet.ext fun y => (h2 y).trans ?_
        rw [nz, ZFSet.mem_insert_iff]
        exact Iff.rfl
      · intro h1
        refine ⟨nz n, rfl, fun y => ?_⟩
        change y ∈ v 0 ↔ (y = nz n ∨ y ∈ nz n)
        rw [h1, nz, ZFSet.mem_insert_iff]
  obtain ⟨d, hd⟩ : D fun v => ∃ m t : ℕ, sb z s (val (v 0)) (val (v 0)) = m ∧ t = 0 ∧
      t ∈ chi ThV m := D_exN (D_exN (D_and (D_sb _ _ _ _ _) (D_and (D_const _ _) (h _ _))))
  have hd' : ∀ v : ℕ → U, Sat (fun x y : U => x ∈ y) d (cons (nz (enc d)) v) ↔
      ¬ sb z s (enc d) (enc d) ∈ ThV := by
    intro v
    rw [hd]
    change (∃ m t : ℕ, sb z s (val (nz (enc d))) (val (nz (enc d))) = m ∧ t = 0 ∧ t ∈ chi ThV m) ↔ _
    rw [val_nz]
    constructor
    · rintro ⟨_, _, rfl, rfl, h1⟩
      rcases mem_chi.1 h1 with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact absurd h2 (by decide)
      · exact h2
    · exact fun h1 => ⟨_, _, rfl, rfl, mem_chi.2 (Or.inr ⟨h1, rfl⟩)⟩
  have hsb : dec (sb z s (enc d) (enc d)) = .all (.neg (.and (NF z s (enc d)) (.neg d))) := by
    unfold sb
    rw [dec4, dec2, dec3, Nat.unpair_pair, dec2, dec_enc, dec_enc]
  have key : sb z s (enc d) (enc d) ∈ ThV ↔ ¬ sb z s (enc d) (enc d) ∈ ThV := by
    have e : sb z s (enc d) (enc d) ∈ ThV ↔ ∀ (v : ℕ → U) (x : U),
        ¬ (Sat (fun x y : U => x ∈ y) (NF z s (enc d)) (cons x v) ∧
          ¬ Sat (fun x y : U => x ∈ y) d (cons x v)) := by
      change (∀ v : ℕ → U, Sat (fun x y : U => x ∈ y) (dec (sb z s (enc d) (enc d))) v) ↔ _
      rw [hsb]
      exact Iff.rfl
    constructor
    · intro h1
      have h2 := e.1 h1 (fun _ => ∅) (nz (enc d))
      rw [hN] at h2
      by_contra h3
      exact h2 ⟨rfl, fun h4 => (hd' _).1 h4 h3⟩
    · intro h1
      refine e.2 fun v x => ?_
      rintro ⟨h2, h3⟩
      have h4 : x = nz (enc d) := (hN _ _).1 h2
      rw [h4] at h3
      exact h3 ((hd' v).2 h1)
  exact iff_not_self key

lemma not_reducible {M : U} (hM : IsDefinable M) :
    ¬ TuringReducible (chi ThV) (chi (ThSet M)) := fun h =>
  not_df (df_rec (df_chi (D_ThSet hM)) (RecursiveIn.iff_nat.1 h))

/-! ### The set `V_(ω + 2)` is definable -/

def Cl (W : U) : Prop :=
  (∀ e : U, (∀ x : U, ¬ x ∈ e) → e ∈ W) ∧
  (∀ x y : U, x ∈ W → (∀ z : U, z ∈ y ↔ ∀ u : U, u ∈ z → u ∈ x) → y ∈ W) ∧
  ∀ x y : U, y ∈ W → (∀ u : U, u ∈ x → u ∈ y) → x ∈ W

lemma D_Cl (i : ℕ) : D fun v => Cl (v i) := by
  unfold Cl
  refine D_and (D_all (D_imp (D_all (D_not (D_mem _ _))) (D_mem _ _))) (D_and (D_all (D_all
    (D_imp (D_mem _ _) (D_imp (D_all (D_iff (D_mem _ _) (D_all (D_imp (D_mem _ _) (D_mem _ _)))))
      (D_mem _ _))))) (D_all (D_all (D_imp (D_mem _ _) (D_imp (D_all (D_imp (D_mem _ _)
        (D_mem _ _))) (D_mem _ _))))))

open Ordinal in
lemma cl_omega : Cl (ZFSet.vonNeumann ω) := by
  refine ⟨fun e he => ?_, fun x y hx hy => ?_, fun x y hy hxy =>
    ZFSet.mem_vonNeumann_of_subset (fun u hu => hxy u hu) hy⟩
  · rw [(ZFSet.eq_empty e).2 he, ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact omega0_pos
  · have h1 : y = ZFSet.powerset x := ZFSet.ext fun z => by
      rw [hy, ZFSet.mem_powerset]
      exact Iff.rfl
    rw [ZFSet.mem_vonNeumann] at hx ⊢
    obtain ⟨n, hn⟩ := lt_omega0.1 hx
    rw [h1, ZFSet.rank_powerset, hn]
    have : Order.succ (n : Ordinal.{0}) = ((n + 1 : ℕ) : Ordinal.{0}) := by
      rw [Nat.cast_add, Nat.cast_one, Order.succ_eq_add_one]
    rw [this]
    exact natCast_lt_omega0 _

open Ordinal in
lemma omega_le_cl {W : U} (hW : Cl W) : ∀ x, x ∈ ZFSet.vonNeumann ω → x ∈ W := by
  have h1 : ∀ n : ℕ, ZFSet.vonNeumann (n : Ordinal.{0}) ∈ W := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, ZFSet.vonNeumann_zero]
      exact hW.1 _ fun x => ZFSet.notMem_empty x
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, ZFSet.vonNeumann_add_one]
      refine hW.2.1 _ _ ih fun z => ?_
      rw [ZFSet.mem_powerset]
      exact Iff.rfl
  intro x hx
  rw [ZFSet.mem_vonNeumann] at hx
  obtain ⟨n, hn⟩ := lt_omega0.1 hx
  exact hW.2.2 x _ (h1 n) fun u hu => (ZFSet.subset_vonNeumann.2 hn.le) hu

open Ordinal in
lemma def_omega : IsDefinable (ZFSet.vonNeumann (ω + 2)) := by
  change D fun v => v 0 = ZFSet.vonNeumann (ω + 2)
  refine D_congr (P := fun v => ∃ a b : U, (∀ x : U, x ∈ a ↔ ∀ W : U, Cl W → x ∈ W) ∧
    (∀ z : U, z ∈ b ↔ ∀ u : U, u ∈ z → u ∈ a) ∧ ∀ z : U, z ∈ v 0 ↔ ∀ u : U, u ∈ z → u ∈ b)
    (D_ex (D_ex (D_and (D_all (D_iff (D_mem _ _) (D_all (D_imp (D_Cl _) (D_mem _ _)))))
      (D_and (D_all (D_iff (D_mem _ _) (D_all (D_imp (D_mem _ _) (D_mem _ _)))))
        (D_all (D_iff (D_mem _ _) (D_all (D_imp (D_mem _ _) (D_mem _ _))))))))) fun v => ?_
  have h2 : ZFSet.vonNeumann (ω + 2) =
      ZFSet.powerset (ZFSet.powerset (ZFSet.vonNeumann (ω : Ordinal.{0}))) := by
    rw [← ZFSet.vonNeumann_add_one, ← ZFSet.vonNeumann_add_one, add_assoc, one_add_one_eq_two]
  have h3 : ∀ x : U, x ∈ ZFSet.vonNeumann ω ↔ ∀ W : U, Cl W → x ∈ W := fun x =>
    ⟨fun hx W hW => omega_le_cl hW x hx, fun h => h _ cl_omega⟩
  rw [h2]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    have ha' : a = ZFSet.vonNeumann ω := ZFSet.ext fun x => (ha x).trans (h3 x).symm
    subst ha'
    have hb' : b = ZFSet.powerset (ZFSet.vonNeumann ω) := ZFSet.ext fun x => by
      rw [hb, ZFSet.mem_powerset]
      exact Iff.rfl
    subst hb'
    refine ZFSet.ext fun x => ?_
    rw [h, ZFSet.mem_powerset]
    exact Iff.rfl
  · intro h
    refine ⟨_, _, h3, fun z => (ZFSet.mem_powerset).trans Iff.rfl, fun z => ?_⟩
    rw [h]
    exact (ZFSet.mem_powerset).trans Iff.rfl

end OMA.P447457

theorem OMA.solution : type_of% @OMA.S_mo_447457.main :=
  ⟨fun _ hM => OMA.P447457.not_reducible hM, OMA.P447457.def_omega,
    OMA.P447457.not_reducible OMA.P447457.def_omega⟩

