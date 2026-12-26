import OMAStatements.S_mo_185241
import Mathlib

open OMA.S_mo_185241

namespace OMA_Helpers

def Df (N : Set ZFSet.{0}) (P : (ℕ → ZFSet.{0}) → Prop) : Prop :=
  ∃ p : Fm, ∀ v, (∀ n, v n ∈ N) → (Sat N p v ↔ P v)

def ren : Fm → (ℕ → ℕ) → Fm
  | .mem i j, r => .mem (r i) (r j)
  | .eq i j, r => .eq (r i) (r j)
  | .neg p, r => .neg (ren p r)
  | .and p q, r => .and (ren p r) (ren q r)
  | .all p, r => .all (ren p (fun n => Nat.casesOn n 0 (fun k => r k + 1)))

lemma sat_ren (N : Set ZFSet.{0}) (p : Fm) : ∀ (r : ℕ → ℕ) (v : ℕ → ZFSet.{0}),
    Sat N (ren p r) v ↔ Sat N p (fun n => v (r n)) := by
  induction p with
  | mem i j => intro r v; rfl
  | eq i j => intro r v; rfl
  | neg p ih => intro r v; simp only [ren, Sat, ih]
  | and p q ih1 ih2 => intro r v; simp only [ren, Sat, ih1, ih2]
  | all p ih =>
    intro r v
    simp only [ren, Sat, ih]
    refine forall₂_congr fun x _ => ?_
    have : (fun n => cons x v (Nat.casesOn n 0 (fun k => r k + 1))) = cons x (fun n => v (r n)) := by
      funext n; cases n <;> rfl
    rw [this]

lemma cons_mem {N : Set ZFSet.{0}} {x v} (hx : x ∈ N) (hv : ∀ n, v n ∈ N) : ∀ n, cons x v n ∈ N := by
  intro n; cases n
  · exact hx
  · exact hv _

section
variable {N : Set ZFSet.{0}}

lemma Df.congr {P Q : (ℕ → ZFSet.{0}) → Prop} (h : Df N P)
    (e : ∀ v, (∀ n, v n ∈ N) → (P v ↔ Q v)) : Df N Q := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v hv => (hp v hv).trans (e v hv)⟩

lemma Df.ren {P : (ℕ → ZFSet.{0}) → Prop} (h : Df N P) (r : ℕ → ℕ) :
    Df N (fun v => P (fun n => v (r n))) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨OMA_Helpers.ren p r, fun v hv => (sat_ren N p r v).trans (hp _ fun n => hv _)⟩

lemma Df.not {P : (ℕ → ZFSet.{0}) → Prop} (h : Df N P) : Df N (fun v => ¬ P v) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.neg p, fun v hv => not_congr (hp v hv)⟩

lemma Df.and {P Q : (ℕ → ZFSet.{0}) → Prop} (h : Df N P) (h' : Df N Q) :
    Df N (fun v => P v ∧ Q v) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨.and p q, fun v hv => and_congr (hp v hv) (hq v hv)⟩

lemma Df.imp {P Q : (ℕ → ZFSet.{0}) → Prop} (h : Df N P) (h' : Df N Q) :
    Df N (fun v => P v → Q v) :=
  (h.and h'.not).not.congr fun v _ => by tauto

lemma Df.or {P Q : (ℕ → ZFSet.{0}) → Prop} (h : Df N P) (h' : Df N Q) :
    Df N (fun v => P v ∨ Q v) :=
  (h.not.and h'.not).not.congr fun v _ => by tauto

lemma Df.iff {P Q : (ℕ → ZFSet.{0}) → Prop} (h : Df N P) (h' : Df N Q) :
    Df N (fun v => P v ↔ Q v) :=
  ((h.imp h').and (h'.imp h)).congr fun v _ => by tauto

lemma Df.all {Q : (ℕ → ZFSet.{0}) → ZFSet.{0} → Prop}
    (h : Df N (fun w => Q (fun n => w (n+1)) (w 0))) : Df N (fun v => ∀ x ∈ N, Q v x) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.all p, fun v hv => forall₂_congr fun x hx => hp _ (cons_mem hx hv)⟩

lemma Df.ex {Q : (ℕ → ZFSet.{0}) → ZFSet.{0} → Prop}
    (h : Df N (fun w => Q (fun n => w (n+1)) (w 0))) : Df N (fun v => ∃ x ∈ N, Q v x) :=
  (Df.all (Q := fun v x => ¬ Q v x) h.not).not.congr fun v _ => by push Not; rfl

lemma Df.vmem (i j : ℕ) : Df N (fun v => v i ∈ v j) := ⟨.mem i j, fun _ _ => Iff.rfl⟩
lemma Df.veq (i j : ℕ) : Df N (fun v => v i = v j) := ⟨.eq i j, fun _ _ => Iff.rfl⟩

def DT (N : Set ZFSet.{0}) (t : (ℕ → ZFSet.{0}) → ZFSet.{0}) : Prop :=
  (∀ v, (∀ n, v n ∈ N) → t v ∈ N) ∧ Df N (fun v => v 0 = t (fun n => v (n+1)))

def r1 : ℕ → ℕ | 0 => 0 | n+1 => n+2
def r2 : ℕ → ℕ | 0 => 0 | n+1 => n+3

lemma Df.mem {t s} (ht : DT N t) (hs : DT N s) : Df N (fun v => t v ∈ s v) := by
  refine (Df.ex (Q := fun v x => x = t v ∧ ∃ y ∈ N, y = s v ∧ x ∈ y)
    (ht.2.and (Df.ex (Q := fun v y => y = s (fun n => v (n+1)) ∧ v 0 ∈ y)
      ((hs.2.ren r1).and (Df.vmem 1 0))))).congr fun v hv => ?_
  constructor
  · rintro ⟨x, _, rfl, y, _, rfl, h⟩; exact h
  · intro h; exact ⟨_, ht.1 v hv, rfl, _, hs.1 v hv, rfl, h⟩

lemma Df.eq {t s} (ht : DT N t) (hs : DT N s) : Df N (fun v => t v = s v) := by
  refine (Df.ex (Q := fun v x => x = t v ∧ x = s v) (ht.2.and hs.2)).congr fun v hv => ?_
  constructor
  · rintro ⟨x, _, rfl, h⟩; exact h
  · intro h; exact ⟨_, ht.1 v hv, rfl, h⟩

lemma DT.var (i : ℕ) : DT N (fun v => v i) := ⟨fun v hv => hv i, Df.veq 0 (i+1)⟩

lemma ins_mem (hN : InnerZF N) {x y} (hx : x ∈ N) (hy : y ∈ N) : insert x y ∈ N := by
  have := hN.union _ (hN.pair _ (hN.pair _ hx _ hx) _ hy)
  convert this using 1
  ext z; simp

lemma emp_mem (hN : InnerZF N) : (∅ : ZFSet.{0}) ∈ N := by
  refine hN.trans _ hN.omega _ ?_
  rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.omega0_pos

lemma pair_mem (hN : InnerZF N) {x y} (hx : x ∈ N) (hy : y ∈ N) : ZFSet.pair x y ∈ N := by
  have h := hN.pair _ (hN.pair _ hx _ hx) _ (hN.pair _ hx _ hy)
  convert h using 1
  simp [ZFSet.pair]

lemma of_pair_mem (hN : InnerZF N) {x y} (h : ZFSet.pair x y ∈ N) : x ∈ N ∧ y ∈ N := by
  have h2 : ({x, y} : ZFSet.{0}) ∈ N := hN.trans _ h _ (by simp [ZFSet.pair])
  exact ⟨hN.trans _ h2 _ (by simp), hN.trans _ h2 _ (by simp)⟩

lemma DT.emp (hN : InnerZF N) : DT N (fun _ => ∅) := by
  refine ⟨fun _ _ => emp_mem hN, ?_⟩
  refine (Df.all (Q := fun v x => ¬ x ∈ v 0) (Df.vmem 0 1).not).congr fun v hv => ?_
  constructor
  · intro h; ext z; simp only [ZFSet.notMem_empty, iff_false]
    exact fun hz => h z (hN.trans _ (hv 0) _ hz) hz
  · intro h; rw [h]; simp

lemma DT.ins (hN : InnerZF N) {t s} (ht : DT N t) (hs : DT N s) :
    DT N (fun v => insert (t v) (s v)) := by
  refine ⟨fun v hv => ins_mem hN (ht.1 v hv) (hs.1 v hv), ?_⟩
  refine (Df.ex (Q := fun v x => x = t (fun n => v (n+1)) ∧ ∃ y ∈ N, y = s (fun n => v (n+1)) ∧
      ∀ z ∈ N, z ∈ v 0 ↔ (z = x ∨ z ∈ y))
    ((ht.2.ren r1).and (Df.ex (Q := fun v y => y = s (fun n => v (n+2)) ∧
      ∀ z ∈ N, z ∈ v 1 ↔ (z = v 0 ∨ z ∈ y)) ((hs.2.ren r2).and (Df.all
        (Q := fun v z => z ∈ v 2 ↔ (z = v 1 ∨ z ∈ v 0))
        ((Df.vmem 0 3).iff ((Df.veq 0 2).or (Df.vmem 0 1)))))))).congr fun v hv => ?_
  have hv' : ∀ n, (fun n => v (n+1)) n ∈ N := fun n => hv _
  constructor
  · rintro ⟨x, hx, rfl, y, hy, rfl, h⟩
    ext z
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hz; exact (h z (hN.trans _ (hv 0) _ hz)).1 hz
    · intro hz
      refine (h z ?_).2 hz
      rcases hz with rfl | hz
      · exact hx
      · exact hN.trans _ hy _ hz
  · intro h
    refine ⟨_, ht.1 _ hv', rfl, _, hs.1 _ hv', rfl, fun z _ => ?_⟩
    rw [h, ZFSet.mem_insert_iff]

lemma DT.pair (hN : InnerZF N) {t s} (ht : DT N t) (hs : DT N s) :
    DT N (fun v => ZFSet.pair (t v) (s v)) := by
  have h := DT.ins hN (DT.ins hN ht (DT.emp hN))
    (DT.ins hN (DT.ins hN ht (DT.ins hN hs (DT.emp hN))) (DT.emp hN))
  simp only [insert_empty_eq] at h
  exact h

/-- definable relations restricted to a set -/
lemma rel (hN : InnerZF N) {P : (ℕ → ZFSet.{0}) → Prop} (hP : Df N P) (u : ℕ → ZFSet.{0})
    (hu : ∀ n, u n ∈ N) (a : ZFSet.{0}) (ha : a ∈ N) :
    ∃ G ∈ N, (∀ p ∈ G, ∃ k ∈ a, ∃ y ∈ N, p = ZFSet.pair k y ∧ P (cons y (cons k u))) ∧
      ∀ k ∈ a, (∃ y ∈ N, P (cons y (cons k u))) → ∃ y ∈ N, ZFSet.pair k y ∈ G := by
  let r : ℕ → ℕ := fun n => match n with | 0 => 0 | 1 => 2 | n+2 => n+3
  have hB : Df N (fun v => ∃ y ∈ N, v 0 = ZFSet.pair (v 1) y ∧
      P (cons y (cons (v 1) (fun n => v (n+2))))) := by
    apply Df.ex
    refine Df.and (Df.eq (DT.var 1) (DT.pair hN (DT.var 2) (DT.var 0))) ?_
    refine (hP.ren r).congr fun v _ => ?_
    have : (fun n => v (r n)) = cons (v 0) (cons (v 2) (fun n => v (n+3))) := by
      funext n; rcases n with _ | _ | n <;> rfl
    rw [this]
  have hC : Df N (fun v => (∃ q ∈ N, ∃ y ∈ N, q = ZFSet.pair (v 1) y ∧
      P (cons y (cons (v 1) (fun n => v (n+2))))) → ∃ y ∈ N, v 0 = ZFSet.pair (v 1) y ∧
      P (cons y (cons (v 1) (fun n => v (n+2))))) := by
    refine Df.imp ?_ hB
    apply Df.ex
    exact hB.ren r
  obtain ⟨p, hp⟩ := hC
  obtain ⟨b, hb, hbs⟩ := hN.coll p u hu a ha (by
    intro k hk
    have hkN := hN.trans _ ha _ hk
    by_cases h : ∃ q ∈ N, ∃ y ∈ N, q = ZFSet.pair k y ∧ P (cons y (cons k u))
    · obtain ⟨q, hq, h⟩ := h
      exact ⟨q, hq, (hp _ (cons_mem hq (cons_mem hkN hu))).2 fun _ => h⟩
    · exact ⟨k, hkN, (hp _ (cons_mem hkN (cons_mem hkN hu))).2 fun h' => absurd h' h⟩)
  have hD : Df N (fun v => ∃ k ∈ N, k ∈ v 1 ∧ ∃ y ∈ N, v 0 = ZFSet.pair k y ∧
      P (cons y (cons k (fun n => v (n+2))))) := by
    apply Df.ex
    refine (Df.vmem 0 2).and ?_
    exact hB.ren (fun n => match n with | 0 => 1 | 1 => 0 | n+2 => n+3)
  obtain ⟨q, hq⟩ := hD
  obtain ⟨G, hG, hGs⟩ := hN.sep q (cons a u) (cons_mem ha hu) b hb
  refine ⟨G, hG, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpb, h⟩ := (hGs p).1 hp
    obtain ⟨k, _, hk, y, hy, h⟩ := (hq _ (cons_mem (hN.trans _ hb _ hpb) (cons_mem ha hu))).1 h
    exact ⟨k, hk, y, hy, h⟩
  · rintro k hk ⟨y, hy, hPy⟩
    have hkN := hN.trans _ ha _ hk
    obtain ⟨x, hx, h⟩ := hbs k hk
    have hxN := hN.trans _ hb _ hx
    obtain ⟨y', hy', h1, h2⟩ := (hp _ (cons_mem hxN (cons_mem hkN hu))).1 h
      ⟨_, pair_mem hN hkN hy, y, hy, rfl, hPy⟩
    refine ⟨y', hy', ?_⟩
    change x = ZFSet.pair k y' at h1
    rw [← h1]
    exact (hGs x).2 ⟨hx, (hq _ (cons_mem hxN (cons_mem ha hu))).2 ⟨k, hkN, hk, y', hy', h1, h2⟩⟩

end

noncomputable def o (n : ℕ) : ZFSet.{0} := (n : Ordinal.{0}).toZFSet

lemma o_zero : o 0 = ∅ := by simp [o]
lemma o_succ (n) : o (n+1) = insert (o n) (o n) := by simp [o]
lemma o_inj {a b} (h : o a = o b) : a = b := by
  simpa using Ordinal.toZFSet_injective h
lemma mem_o {k x} : x ∈ o k ↔ ∃ i < k, o i = x := by
  simp only [o, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (ha.trans (Ordinal.natCast_lt_omega0 k))
    exact ⟨n, by exact_mod_cast ha, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by exact_mod_cast hi, rfl⟩
lemma mem_om {x} : x ∈ Ordinal.omega0.toZFSet ↔ ∃ i, o i = x := by
  simp only [o, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨n, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, Ordinal.natCast_lt_omega0 i, rfl⟩

def nx : ℕ × ℕ → ℕ × ℕ
  | (0, m) => (m+1, 0)
  | (n+1, m) => (n, m+1)
def e : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k+1 => nx (e k)

lemma e_add (j : ℕ) : ∀ k n m, e k = (n + j, m) → e (k + j) = (n, m + j) := by
  induction j with
  | zero => intro k n m h; simpa using h
  | succ j ih =>
    intro k n m h
    have := ih (k+1) n (m+1) (by rw [e, h]; rfl)
    rw [show k + (j+1) = k+1+j by omega, this]; congr 1; omega

lemma e_surj (n m : ℕ) : ∃ k, e k = (n, m) := by
  have h : ∀ s, ∃ k, e k = (s, 0) := by
    intro s
    induction s with
    | zero => exact ⟨0, rfl⟩
    | succ s ih =>
      obtain ⟨k, hk⟩ := ih
      have := e_add s k 0 0 (by simpa using hk)
      exact ⟨k+s+1, by rw [e, this]; simp [nx]⟩
  obtain ⟨k, hk⟩ := h (n+m)
  exact ⟨k+m, by simpa using e_add m k n 0 hk⟩

def Cod (N : Set ZFSet.{0}) (w k n m : ZFSet.{0}) : Prop :=
  ∀ s ∈ N, (ZFSet.pair ∅ (ZFSet.pair ∅ ∅) ∈ s ∧ ∀ i ∈ N, i ∈ k → ∀ a ∈ N, a ∈ w → ∀ b ∈ N, b ∈ w →
    (ZFSet.pair i (ZFSet.pair (insert a a) b) ∈ s →
      ZFSet.pair (insert i i) (ZFSet.pair a (insert b b)) ∈ s) ∧
    (ZFSet.pair i (ZFSet.pair ∅ b) ∈ s →
      ZFSet.pair (insert i i) (ZFSet.pair (insert b b) ∅) ∈ s)) →
  ZFSet.pair k (ZFSet.pair n m) ∈ s

noncomputable def tr (i : ℕ) : ZFSet.{0} := ZFSet.pair (o i) (ZFSet.pair (o (e i).1) (o (e i).2))

lemma tr_eq {i j n m} (h : ZFSet.pair (o j) (ZFSet.pair (o n) (o m)) = tr i) :
    j = i ∧ e i = (n, m) := by
  obtain ⟨h1, h2⟩ := ZFSet.pair_injective h
  obtain ⟨h2, h3⟩ := ZFSet.pair_injective h2
  exact ⟨o_inj h1, by rw [o_inj h2, o_inj h3]⟩

lemma cod_iff {N : Set ZFSet.{0}} (hN : InnerZF N) (k n m : ℕ) :
    Cod N Ordinal.omega0.toZFSet (o k) (o n) (o m) ↔ e k = (n, m) := by
  have oN : ∀ i, o i ∈ N := fun i => hN.trans _ hN.omega _ (mem_om.2 ⟨i, rfl⟩)
  constructor
  · intro h
    have hs : ∀ k, ∃ s ∈ N, ∀ x, x ∈ s ↔ ∃ i ≤ k, x = tr i := by
      intro k
      have tN : ∀ i, tr i ∈ N := fun i => pair_mem hN (oN _) (pair_mem hN (oN _) (oN _))
      induction k with
      | zero => exact ⟨insert (tr 0) ∅, ins_mem hN (tN _) (emp_mem hN), fun x => by simp⟩
      | succ k ih =>
        obtain ⟨s, hs, h⟩ := ih
        refine ⟨insert (tr (k+1)) s, ins_mem hN (tN _) hs, fun x => ?_⟩
        rw [ZFSet.mem_insert_iff, h]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨_, le_rfl, rfl⟩
          · exact ⟨i, by omega, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          rcases Nat.lt_or_ge k i with h | h
          · left; rw [show i = k+1 by omega]
          · right; exact ⟨i, h, rfl⟩
    obtain ⟨s, hsN, hs⟩ := hs k
    have := h s hsN ⟨?_, ?_⟩
    · obtain ⟨i, hi, h⟩ := (hs _).1 this
      obtain ⟨rfl, h⟩ := tr_eq h
      exact h
    · exact (hs _).2 ⟨0, Nat.zero_le _, by simp [tr, e, o_zero]⟩
    · intro i _ hi0 a _ ha b _ hb
      obtain ⟨i, hi, rfl⟩ := mem_o.1 hi0
      obtain ⟨a, rfl⟩ := mem_om.1 ha
      obtain ⟨b, rfl⟩ := mem_om.1 hb
      rw [← o_succ, ← o_succ, ← o_succ, ← o_zero]
      constructor
      · intro h
        obtain ⟨j, hj, h⟩ := (hs _).1 h
        obtain ⟨rfl, h⟩ := tr_eq h
        exact (hs _).2 ⟨i+1, hi, by simp [tr, e, h, nx]⟩
      · intro h
        obtain ⟨j, hj, h⟩ := (hs _).1 h
        obtain ⟨rfl, h⟩ := tr_eq h
        exact (hs _).2 ⟨i+1, hi, by simp [tr, e, h, nx]⟩
  · rintro h s hs ⟨h0, h1⟩
    have : ∀ i ≤ k, tr i ∈ s := by
      intro i
      induction i with
      | zero => intro _; simpa [tr, e, o_zero] using h0
      | succ i ih =>
        intro hi
        have h2 := ih (by omega)
        have h3 := fun a b => h1 (o i) (oN _) (mem_o.2 ⟨i, hi, rfl⟩) (o a) (oN _) (mem_om.2 ⟨a, rfl⟩)
          (o b) (oN _) (mem_om.2 ⟨b, rfl⟩)
        simp only [← o_succ, ← o_zero] at h3
        rcases h4 : e i with ⟨_ | a, b⟩
        · have := (h3 0 b).2 (by simpa [tr, h4] using h2)
          simpa [tr, e, h4, nx] using this
        · have := (h3 a b).1 (by simpa [tr, h4] using h2)
          simpa [tr, e, h4, nx] using this
    simpa [tr, h] using this k le_rfl

def FnB (N : Set ZFSet.{0}) (h : ZFSet.{0}) : Prop :=
  ∀ x ∈ N, ∀ y ∈ N, ∀ y' ∈ N, ZFSet.pair x y ∈ h → ZFSet.pair x y' ∈ h → y = y'

lemma fnB {N : Set ZFSet.{0}} (hN : InnerZF N) {h} (hh : h ∈ N) : FnB N h ↔ FnOn h := by
  constructor
  · intro H x y y' h1 h2
    have a := of_pair_mem hN (hN.trans _ hh _ h1)
    have b := of_pair_mem hN (hN.trans _ hh _ h2)
    exact H x a.1 y a.2 y' b.2 h1 h2
  · intro H x _ y _ y' _ h1 h2; exact H x y y' h1 h2

lemma df1 {N : Set ZFSet.{0}} (hN : InnerZF N) : Df N (fun v => FnB N (v 0) ∧ ∀ x ∈ N, ∀ b ∈ N,
    ZFSet.pair (v 1) x ∈ v 2 → ZFSet.pair x b ∈ v 3 → b ∈ v 4 → ∀ y ∈ N, y ∈ b →
      ∃ m ∈ N, m ∈ v 5 ∧ ZFSet.pair m y ∈ v 0) := by
  unfold FnB
  repeat first
    | exact DT.var _ | exact DT.emp hN | apply DT.pair hN | apply DT.ins hN
    | apply Df.mem | apply Df.eq | apply Df.all | apply Df.ex | apply Df.and | apply Df.imp

lemma df2 {N : Set ZFSet.{0}} (hN : InnerZF N) : Df N (fun v => v 0 ∈ v 2 ∧
    ∃ n ∈ N, n ∈ v 3 ∧ ∃ m ∈ N, m ∈ v 3 ∧ ∃ h ∈ N, ZFSet.pair n h ∈ v 4 ∧ ZFSet.pair m (v 0) ∈ h ∧
      Cod N (v 3) (v 1) n m) := by
  unfold Cod
  repeat first
    | exact DT.var _ | exact DT.emp hN | apply DT.pair hN | apply DT.ins hN
    | apply Df.mem | apply Df.eq | apply Df.all | apply Df.ex | apply Df.and | apply Df.imp

lemma key {N : Set ZFSet.{0}} {l : Ordinal.{0}} (hN : InnerZF N) (hC : CC N) (hl : l.toZFSet ∈ N)
    (hc : ∀ a < l, Img N a.toZFSet Ordinal.omega0.toZFSet)
    (hnc : ¬ Img N l.toZFSet Ordinal.omega0.toZFSet) {a} (ha : a < l) {f} (hf : f ∈ N)
    (hfn : FnOn f) {X} (hX : Unbdd X l) (hcov : ∀ y ∈ X, ∃ x ∈ a.toZFSet, ZFSet.pair x y ∈ f) :
    False := by
  obtain ⟨g, hg, hgn, hgc⟩ := hc a ha
  let w := Ordinal.omega0.toZFSet
  have hw : w ∈ N := hN.omega
  obtain ⟨A, hA, hA1, hA2⟩ := rel hN (df1 hN) (cons g (cons f (cons l.toZFSet (fun _ => w))))
    (cons_mem hg (cons_mem hf (cons_mem hl fun _ => hw))) w hw
  obtain ⟨F, hF, hFn, hFA, hFt⟩ := hC A hA (by
    intro n hn
    obtain ⟨y, _, hy⟩ := hA2 n hn (by
      by_cases h : ∃ x b, ZFSet.pair n x ∈ g ∧ ZFSet.pair x b ∈ f ∧ b ∈ l.toZFSet
      · obtain ⟨x, b, h1, h2, h3⟩ := h
        obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 h3
        obtain ⟨h, hh, hhn, hhc⟩ := hc β hβ
        refine ⟨h, hh, (fnB hN hh).2 hhn, ?_⟩
        intro x' _ b' _ h1' h2' _ y _ hy
        obtain rfl := hgn _ _ _ h1 h1'
        obtain rfl := hfn _ _ _ h2 h2'
        obtain ⟨m, hm, h⟩ := hhc y hy
        exact ⟨m, hN.trans _ hw _ hm, hm, h⟩
      · refine ⟨g, hg, (fnB hN hg).2 hgn, ?_⟩
        intro x' _ b' _ h1' h2' h3' y _ hy
        exact absurd ⟨x', b', h1', h2', h3'⟩ h)
    exact ⟨y, hy⟩)
  have hAs : ∀ n h, ZFSet.pair n h ∈ F → h ∈ N ∧ FnOn h ∧ ∀ x ∈ N, ∀ b ∈ N,
      ZFSet.pair n x ∈ g → ZFSet.pair x b ∈ f → b ∈ l.toZFSet → ∀ y ∈ N, y ∈ b →
      ∃ m ∈ N, m ∈ w ∧ ZFSet.pair m y ∈ h := by
    intro n h hnh
    obtain ⟨k, _, y, hy, h1, h2, h3⟩ := hA1 _ (hFA hnh)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h1
    exact ⟨hy, (fnB hN hy).1 h2, h3⟩
  obtain ⟨G, hG, hG1, hG2⟩ := rel hN (df2 hN) (cons l.toZFSet (cons w (cons F (fun _ => w))))
    (cons_mem hl (cons_mem hw (cons_mem hF fun _ => hw))) w hw
  have hun : ∀ k ∈ w, ∀ y y', ZFSet.pair k y ∈ G → (y' ∈ l.toZFSet ∧
    ∃ n ∈ N, n ∈ w ∧ ∃ m ∈ N, m ∈ w ∧ ∃ h ∈ N, ZFSet.pair n h ∈ F ∧ ZFSet.pair m y' ∈ h ∧
      Cod N w k n m) → y = y' := by
    rintro k hk y y' hy ⟨_, n', _, hn', m', _, hm', h', _, h1', h2', h3'⟩
    obtain ⟨k, _, y, _, h0, _, n, _, hn, m, _, hm, h, _, h1, h2, h3⟩ := hG1 _ hy
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h0
    change ZFSet.pair n h ∈ F at h1
    change ZFSet.pair m _ ∈ h at h2
    change Cod N w _ n m at h3
    obtain ⟨k, rfl⟩ := mem_om.1 hk
    obtain ⟨n, rfl⟩ := mem_om.1 hn
    obtain ⟨m, rfl⟩ := mem_om.1 hm
    obtain ⟨n', rfl⟩ := mem_om.1 hn'
    obtain ⟨m', rfl⟩ := mem_om.1 hm'
    have E := ((cod_iff hN _ _ _).1 h3).symm.trans ((cod_iff hN _ _ _).1 h3')
    simp only [Prod.mk.injEq] at E
    obtain ⟨rfl, rfl⟩ := E
    obtain rfl := hFn _ _ _ h1 h1'
    exact (hAs _ _ h1).2.1 _ _ _ h2 h2'
  refine hnc ⟨G, hG, ?_, ?_⟩
  · intro k y y' h1 h2
    obtain ⟨k', hk', y'', _, h0, h⟩ := hG1 _ h2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h0
    exact hun _ hk' _ _ h1 h
  · intro y hy
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
    obtain ⟨β, hβ, hγβ, hβX⟩ := hX.2 γ hγ
    obtain ⟨x, hx, hxβ⟩ := hcov _ hβX
    obtain ⟨n, hn, hnx⟩ := hgc x hx
    obtain ⟨h, hh⟩ := hFt n hn
    have hx' := of_pair_mem hN (hN.trans _ hf _ hxβ)
    have hyN := hN.trans _ hl _ hy
    obtain ⟨hhN, _, h3⟩ := hAs _ _ hh
    obtain ⟨m, hmN, hm, hmy⟩ := h3 x hx'.1 _ hx'.2 hnx hxβ (hX.1 hβX) _ hyN
      (Ordinal.toZFSet_mem_toZFSet_iff.2 hγβ)
    obtain ⟨n, rfl⟩ := mem_om.1 hn
    obtain ⟨m, rfl⟩ := mem_om.1 hm
    obtain ⟨k, hk⟩ := e_surj n m
    have hkw : o k ∈ w := mem_om.2 ⟨k, rfl⟩
    have hQ : γ.toZFSet ∈ l.toZFSet ∧
      ∃ n ∈ N, n ∈ w ∧ ∃ m ∈ N, m ∈ w ∧ ∃ h ∈ N, ZFSet.pair n h ∈ F ∧ ZFSet.pair m γ.toZFSet ∈ h ∧
      Cod N w (o k) n m :=
      ⟨hy, o n, hN.trans _ hw _ hn, hn, o m, hmN, hm, h, hhN, hh, hmy, (cod_iff hN _ _ _).2 hk⟩
    obtain ⟨y', _, hy'⟩ := hG2 (o k) hkw ⟨_, hyN, hQ⟩
    have := hun _ hkw _ _ hy' hQ
    exact ⟨o k, hkw, this ▸ hy'⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_185241.main := by
  intro N l hN hC hl hc hnc K _ hKN
  refine ⟨?_, ?_⟩
  · rintro a ha ⟨f, hf, hfn, X, hX, hcov⟩
    exact OMA_Helpers.key hN hC hl hc hnc ha (hKN hf) hfn hX hcov
  · rintro X hX Y _ hXY _ a ha ⟨f, hf, hfn, hcov⟩
    exact OMA_Helpers.key hN hC hl hc hnc ha (hKN hf) hfn hX fun y hy => hcov y (hXY hy)
