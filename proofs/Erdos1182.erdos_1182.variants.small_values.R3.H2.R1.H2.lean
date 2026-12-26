import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1
import Mathlib

/-! Four templates suffice for the lower bounds at orders seven and eight.
Every connected eleven-edge graph embeds in a template of its order. The denser
template at each order also witnesses the existential bound. Two triangle-free
hosts on fifteen vertices rule out any witness with more than twenty edges. -/
-- Credit: @wholien
-- Adapted from @jonradoff #165298, @dasante78 #12188, the small-values R2
-- reduction and @bigdegenenergy #359188. Prune flags are now implicit:
-- recompute forced failures and encode just one bit per surviving node.
open Finset SimpleGraph

namespace BBHFinite
open SimpleGraph

theorem saturation_witness {A : Type*} [DecidableEq A] {P : SimpleGraph A}
    (hm : Maximal (fun D : SimpleGraph A => D.CliqueFree 3) P)
    {i j : A} (ne : i≠j) (no : ¬P.Adj i j) : ∃ z, P.Adj i z ∧ P.Adj j z := by
  obtain ⟨s,hx,hy,ci,cj⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) hm ne no
  have hcard := ci.card_eq
  rw [Finset.card_insert_of_notMem hx] at hcard
  have one : s.card=1 := by omega
  obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp one
  have iz : i≠z := by simpa using hx
  have jz : j≠z := by simpa using hy
  exact ⟨z, ci.1 (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) iz,
    cj.1 (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) jz⟩

theorem saturated_parent {k : ℕ} {V : Type*} (G : SimpleGraph V) (H : SimpleGraph (Fin (k+1)))
    (hm : Maximal (fun D : SimpleGraph (Fin (k+1)) => D.CliqueFree 3) H)
    (avoid : ¬ G ⊑ Hᶜ) :
    ∃ (P : SimpleGraph (Fin k)) (S : Finset (Fin k)),
      Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) P ∧
      (¬ G ⊑ Pᶜ) ∧ (∀ j, j∉S → ∃ i∈S,P.Adj i j) ∧
      (∀ i, i∈S ↔ H.Adj 0 i.succ) ∧
      (∀ i j, H.Adj i.succ j.succ ↔ P.Adj i j ∧ ¬(i∈S ∧ j∈S)) := by
  classical
  let B := H.comap Fin.succ
  let f : Fin k ↪ Fin (k+1) := ⟨Fin.succ,Fin.succ_injective _⟩
  have sub : B ↪g H := SimpleGraph.Embedding.comap f H
  have ht : B.CliqueFree 3 := hm.1.comap ⟨sub.toCopy⟩
  let fam : Set (SimpleGraph (Fin k)) := {D | D.CliqueFree 3}
  obtain ⟨P,hBP,hmP⟩ := fam.toFinite.exists_le_maximal (show B∈fam from ht)
  let S := Finset.univ.filter (fun i : Fin k => H.Adj 0 i.succ)
  have mem (i : Fin k) : i∈S ↔ H.Adj 0 i.succ := by simp [S]
  refine ⟨P,S,hmP,fun e => avoid ((e.mono_right (compl_le_compl hBP)).trans
    ⟨(SimpleGraph.Embedding.complEquiv sub).toCopy⟩),?_,mem,?_⟩
  · intro j notin
    have hne : (0 : Fin (k+1)) ≠ j.succ := Fin.ne_of_lt (Fin.succ_pos _)
    obtain ⟨z,zero,jz⟩ := saturation_witness hm hne (fun hj => notin ((mem j).mpr hj))
    refine Fin.cases ?_ (fun i z0 ji => ?_) z zero jz
    · exact fun h => (h.ne rfl).elim
    · exact ⟨i,(mem i).mpr z0, hBP (show B.Adj i j from ji.symm)⟩
  · intro i j
    constructor
    · intro e
      exact ⟨hBP (show B.Adj i j from e), fun ⟨hi,hj⟩ =>
        (H.isIndepSet_neighborSet_of_triangleFree hm.1 0
          ((mem i).mp hi) ((mem j).mp hj) e.ne) e⟩
    · rintro ⟨e,ns⟩
      by_contra no
      obtain ⟨z,iz,jz⟩ := saturation_witness hm (fun h => e.ne (Fin.succ_injective _ h)) no
      refine Fin.cases ?_ (fun l il jl => ?_) z iz jz
      · exact fun h h' => ns ⟨(mem i).mpr h.symm,(mem j).mpr h'.symm⟩
      · exact P.isIndepSet_neighborSet_of_triangleFree hmP.1 l
          (hBP (show B.Adj l i from il.symm)) (hBP (show B.Adj l j from jl.symm)) e.ne e

theorem mask_of_set {k : ℕ} (U : Finset (Fin k)) :
    ∃ w < 2^k, ∀ x : Fin k, w.testBit x.val = true ↔ x∈U := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,Nat.two_pow_pos _,by simp⟩
  | @insert a U fresh ih =>
    obtain ⟨w,_,ew⟩ := ih
    refine ⟨(w ||| 2^a.val)%2^k,Nat.mod_lt _ (Nat.two_pow_pos _),fun x => ?_⟩
    simp only [Nat.testBit_mod_two_pow,decide_eq_true x.isLt,Bool.true_and,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq, Finset.mem_insert,
      ew x,Fin.ext_iff]
    aesop

/-- Certified maximal triangle-free extension tables suffice for the prescribed
complementary embedding. All possible neighborhoods are covered, including
expansions that remove old edges and children relabeled by a permutation. -/
theorem covers {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ) (cert :
    let edge := fun (p i j : ℕ) => i≠j ∧ p.testBit (max i j * (max i j-1)/2 + min i j) = true
    ∃ A : ℕ → List ℕ, 0∈A 0 ∧ A N=[] ∧ ∀ k<N, ∀ p∈A k, ∀ s : Fin (2^k),
      let S := fun i : ℕ => s.val.testBit i = true
      let E := fun i j : Fin (k+1) =>
        if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
        else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
      (∃ v : Fin k, ¬S v.val ∧ ∀ u : Fin k, S u.val → ¬edge p u.val v.val) ∨
      (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
      (∃ f : Fin n ↪ Fin (k+1), ∀ x y, G.Adj x y → ¬E (f x) (f y)) ∨
      ∃ b∈A (k+1), ∃ f : Fin (k+1) ≃ Fin (k+1), ∀ x y, E x y ↔ edge b (f x).val (f y).val
    ) : ∀ H : SimpleGraph (Fin N), H.CliqueFree 3 → G ⊑ Hᶜ := by
  classical
  let edge (p i j : ℕ) := i≠j ∧ p.testBit (max i j * (max i j-1)/2 + min i j) = true
  obtain ⟨A,init,finalRow,steps⟩ := cert
  have classify (k : ℕ) (bound : k≤N) (H : SimpleGraph (Fin k))
      (hm : Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) H) (avoid : ¬ G ⊑ Hᶜ) :
      ∃ b∈A k, ∃ e : Fin k ≃ Fin k, ∀ x y,H.Adj x y ↔ edge b (e x).val (e y).val := by
    induction k with
    | zero => exact ⟨0,init,Equiv.refl _,fun x => Fin.elim0 x⟩
    | succ k ih =>
      obtain ⟨P,S,hP,noP,dom,mem,old⟩ := saturated_parent G H hm avoid
      obtain ⟨p,hp,e,code⟩ := ih (Nat.le_of_succ_le bound) P hP noP
      obtain ⟨w,hw,enc⟩ := mask_of_set (S.map e.toEmbedding)
      have mask (i : Fin k) : w.testBit (e i).val = true ↔ i∈S :=
        (enc (e i)).trans (Finset.mem_map' ..)
      let R (i j : Fin (k+1)) :=
        if i.val=0 then j.val≠0 ∧ w.testBit (j.val-1) = true else
          if j.val=0 then w.testBit (i.val-1) = true else
          edge p (i.val-1) (j.val-1) ∧ ¬(w.testBit (i.val-1) = true ∧ w.testBit (j.val-1) = true)
      let f := (finSuccEquiv k).trans (e.optionCongr.trans (finSuccEquiv k).symm)
      have f0 : f 0=0 := (finSuccEquiv k).injective (by simp [f])
      have fs (i : Fin k) : f i.succ = (e i).succ :=
        (finSuccEquiv k).injective (by simp [f])
      have lift (x y : Fin (k+1)) : H.Adj x y ↔ R (f x) (f y) := by
        revert y
        refine Fin.cases ?_ (fun i => ?_) x
        · intro y
          refine Fin.cases ?_ (fun j => ?_) y
          · simp [f0,R]
          · simpa [f0,fs,R,mask] using (mem j).symm
        · intro y
          refine Fin.cases ?_ (fun j => ?_) y
          · rw [H.adj_comm]
            simpa [f0,fs,R,mask] using (mem i).symm
          · simpa only [fs,R,Fin.val_succ,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,
              mask,←code] using old i j
      have back (x y : Fin (k+1)) : H.Adj (f.symm x) (f.symm y) ↔ R x y := by
        simpa using lift (f.symm x) (f.symm y)
      rcases steps k bound p hp ⟨w,hw⟩ with ⟨v,none,unhit⟩|⟨x,y,ne,miss,empty⟩|⟨g,hit⟩|⟨b,hb,g,hg⟩
      · have nv : e.symm v∉S := fun hv => none (by simpa using (mask _).mpr hv)
        obtain ⟨i,hi,iv⟩ := dom (e.symm v) nv
        exact (unhit (e i) ((mask i).mpr hi) (by simpa using (code _ _).mp iv)).elim
      · change ∀ z, ¬(R x z ∧ R y z) at empty
        obtain ⟨z,xz,yz⟩ := saturation_witness hm (f.symm.injective.ne ne)
          (fun a => miss ((back x y).mp a))
        exact (empty (f z) ⟨by simpa using (lift _ z).mp xz,by simpa using (lift _ z).mp yz⟩).elim
      · let h := g.trans f.symm.toEmbedding
        let hom : G →g Hᶜ :=
          { toFun := h
            map_rel' := fun {i j} a => ⟨h.injective.ne a.ne,
              fun adj => hit i j a ((back (g i) (g j)).mp adj)⟩ }
        exact (avoid ⟨hom.toCopy h.injective⟩).elim
      · exact ⟨b,hb,f.trans g,fun x y => (lift x y).trans (hg (f x) (f y))⟩
  intro H ht
  let fam : Set (SimpleGraph (Fin N)) := {D | D.CliqueFree 3}
  obtain ⟨P,leP,hm⟩ := fam.toFinite.exists_le_maximal (show H∈fam from ht)
  by_contra miss
  obtain ⟨_,hb,_⟩ := classify N le_rfl P hm (fun h => miss (h.mono_right (compl_le_compl leP)))
  simp [finalRow] at hb

end BBHFinite

namespace E1182Cert

open SimpleGraph




def tb (m n : ℕ) : Bool := Nat.beq ((m >>> n) % 2) 1

theorem tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  unfold tb
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : m / 2 ^ n % 2 = 1
  · rw [h]; simp
  · have hb : Nat.beq (m / 2 ^ n % 2) 1 = false := by
      cases hb : Nat.beq (m / 2 ^ n % 2) 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    rw [hb]; simp [h]


def bEq (a b : Bool) : Bool := cond a b (!b)

theorem bEq_iff (a b : Bool) : bEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide




noncomputable def allBelow (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun m acc => acc && p m) n

theorem allBelow_iff (p : ℕ → Bool) (n : ℕ) : allBelow p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ n ih =>
    show (allBelow p n && p n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkn : k < n
      · exact h1 k hkn
      · have hk' : k = n := by omega
        rw [hk']
        exact h2
    · intro h
      exact ⟨fun k hk => h k (by omega), h n (by omega)⟩


noncomputable def anyBelow (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec false (fun m acc => acc || p m) n

theorem anyBelow_iff (p : ℕ → Bool) (n : ℕ) : anyBelow p n = true ↔ ∃ k < n, p k = true := by
  induction n with
  | zero => exact ⟨fun h => Bool.noConfusion h, fun ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    show (anyBelow p n || p n) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      by_cases hkn : k < n
      · exact Or.inl ⟨k, hkn, h⟩
      · have hk' : k = n := by omega
        rw [hk'] at h
        exact Or.inr h


noncomputable def allL {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec true (fun a _ acc => p a && acc) l

theorem allL_iff {α : Type} (p : α → Bool) (l : List α) : allL p l = true ↔ ∀ a ∈ l, p a = true := by
  induction l with
  | nil => exact ⟨fun _ a ha => absurd ha (List.not_mem_nil), fun _ => rfl⟩
  | cons x xs ih =>
    show (p x && allL p xs) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h1
      · exact h2 a ha
    · intro h
      exact ⟨h x List.mem_cons_self, fun a ha => h a (List.mem_cons_of_mem _ ha)⟩




def edgeP (p i j : ℕ) : Prop := i ≠ j ∧ p.testBit (max i j * (max i j - 1) / 2 + min i j) = true


def eb (p i j : ℕ) : Bool := !(Nat.beq i j) && tb p (max i j * (max i j - 1) / 2 + min i j)

theorem eb_iff (p i j : ℕ) : eb p i j = true ↔ edgeP p i j := by
  unfold eb edgeP
  rw [tb_eq, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => ?_, h2⟩
    rw [e] at h1
    simp at h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    cases hb : Nat.beq i j
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h1

theorem edgeP_comm (p i j : ℕ) : edgeP p i j ↔ edgeP p j i := by
  unfold edgeP
  rw [max_comm, min_comm]
  exact and_congr ne_comm Iff.rfl


def rowv (M k v : ℕ) : ℕ := (M >>> (v * k)) % 2 ^ k


noncomputable def rowsOK (p k M : ℕ) : Bool :=
  allBelow (fun v => allBelow (fun u => bEq (tb (rowv M k v) u) (eb p v u)) k) k

theorem rowv_testBit {p k M : ℕ} (hM : rowsOK p k M = true) {v : ℕ} (hv : v < k) (u : ℕ) :
    (rowv M k v).testBit u = (decide (u < k) && eb p v u) := by
  by_cases hu : u < k
  · have h := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 hM v hv) u hu
    rw [bEq_iff, tb_eq] at h
    rw [h]
    simp [hu]
  · unfold rowv
    rw [Nat.testBit_mod_two_pow]
    simp [hu]

theorem rowv_adj {p k M : ℕ} (hM : rowsOK p k M = true) {v u : ℕ} (hv : v < k) :
    (rowv M k v).testBit u = true ↔ u < k ∧ edgeP p v u := by
  rw [rowv_testBit hM hv u, Bool.and_eq_true, decide_eq_true_eq, eb_iff]

theorem testBit_false_of_lt {x i u : ℕ} (hx : x < 2 ^ i) (hu : i ≤ u) : x.testBit u = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hu))




def EP (k p s : ℕ) (i j : Fin (k + 1)) : Prop :=
  if i.val = 0 then j.val ≠ 0 ∧ s.testBit (j.val - 1) = true else if j.val = 0 then s.testBit (i.val - 1) = true
  else edgeP p (i.val - 1) (j.val - 1) ∧ ¬(s.testBit (i.val - 1) = true ∧ s.testBit (j.val - 1) = true)


def Good (n : ℕ) (G : SimpleGraph (Fin n)) (A : ℕ → List ℕ) (k p s : ℕ) : Prop :=
  (∃ v : Fin k, ¬ s.testBit v.val = true ∧ ∀ u : Fin k, s.testBit u.val = true → ¬ edgeP p u.val v.val) ∨
  (∃ x y : Fin (k + 1), x ≠ y ∧ ¬ EP k p s x y ∧ ∀ z, ¬ (EP k p s x z ∧ EP k p s y z)) ∨
  (∃ f : Fin n ↪ Fin (k + 1), ∀ x y, G.Adj x y → ¬ EP k p s (f x) (f y)) ∨
  ∃ b ∈ A (k + 1), ∃ f : Fin (k + 1) ≃ Fin (k + 1), ∀ x y, EP k p s x y ↔ edgeP b (f x).val (f y).val

theorem EP_congr {k p s t : ℕ} (hst : ∀ u < k, s.testBit u = t.testBit u) (x y : Fin (k + 1)) :
    EP k p s x y ↔ EP k p t x y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold EP
  by_cases h0 : x.val = 0
  · simp only [h0, if_true]
    by_cases hy0 : y.val = 0
    · simp [hy0]
    · rw [hst (y.val - 1) (by omega)]
  · simp only [h0, if_false]
    by_cases hy0 : y.val = 0
    · simp only [hy0, if_true]
      rw [hst (x.val - 1) (by omega)]
    · simp only [hy0, if_false]
      rw [hst (x.val - 1) (by omega), hst (y.val - 1) (by omega)]

theorem EP_symm {k p s : ℕ} (x y : Fin (k + 1)) : EP k p s x y ↔ EP k p s y x := by
  unfold EP
  by_cases hx : x.val = 0
  · by_cases hy : y.val = 0
    · rw [if_pos hx, if_pos hy]
      exact ⟨fun h => absurd hy h.1, fun h => absurd hx h.1⟩
    · rw [if_pos hx, if_neg hy, if_pos hx]
      exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  · by_cases hy : y.val = 0
    · rw [if_neg hx, if_pos hy, if_pos hy]
      exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    · rw [if_neg hx, if_neg hy, if_neg hy, if_neg hx, edgeP_comm]
      exact and_congr Iff.rfl (not_congr and_comm)


def Erow (M k acc x : ℕ) : ℕ :=
  cond (Nat.beq x 0) (acc <<< 1)
    (((rowv M k (x - 1) ^^^ cond (tb acc (x - 1)) (rowv M k (x - 1) &&& acc) 0) <<< 1) |||
      cond (tb acc (x - 1)) 1 0)

theorem Erow_testBit {p k M : ℕ} (hM : rowsOK p k M = true) (acc : ℕ) (x y : Fin (k + 1)) :
    (Erow M k acc x.val).testBit y.val = true ↔ EP k p acc x y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold Erow EP
  simp only [tb_eq]
  by_cases h0 : x.val = 0
  · have hb : Nat.beq x.val 0 = true := by rw [h0]; rfl
    rw [hb, cond_true, if_pos h0, Nat.testBit_shiftLeft]
    by_cases hy0 : y.val = 0
    · simp [hy0]
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, h⟩; exact ⟨hy0, h⟩
      · rintro ⟨_, h⟩; exact ⟨by omega, h⟩
  · have hb : Nat.beq x.val 0 = false := by
      cases hb : Nat.beq x.val 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h0
    rw [hb, cond_false, if_neg h0]
    by_cases hy0 : y.val = 0
    · rw [if_pos hy0, hy0, Nat.testBit_or, Nat.testBit_shiftLeft]
      cases ha : acc.testBit (x.val - 1) <;> simp
    · rw [if_neg hy0, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hc : (cond (acc.testBit (x.val - 1)) 1 0 : ℕ).testBit y.val = false := by
        cases acc.testBit (x.val - 1)
        · exact Nat.zero_testBit _
        · exact Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hy0)
      rw [hc, Bool.or_false]
      have he : edgeP p (x.val - 1) (y.val - 1) ↔ (rowv M k (x.val - 1)).testBit (y.val - 1) = true := by
        rw [rowv_adj hM (show x.val - 1 < k by omega)]
        exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      rw [he]
      have hy1 : y.val ≥ 1 := by omega
      simp only [hy1, decide_true, Bool.true_and, Nat.testBit_xor]
      cases ha : acc.testBit (x.val - 1) <;> cases hr : (rowv M k (x.val - 1)).testBit (y.val - 1) <;>
        cases hb : acc.testBit (y.val - 1) <;> simp [Nat.testBit_and, ha, hr, hb]




noncomputable def prune1 (M k i acc : ℕ) : Bool :=
  anyBelow (fun v => !tb acc v && Nat.blt (rowv M k v) (2 ^ i) && Nat.beq (rowv M k v &&& acc) 0) i

theorem prune1_sound {p k M i acc : ℕ} (hM : rowsOK p k M = true) (hik : i ≤ k)
    (h : prune1 M k i acc = true) (s : ℕ) (hs : ∀ u < i, s.testBit u = acc.testBit u) :
    ∃ v : Fin k, ¬ s.testBit v.val = true ∧ ∀ u : Fin k, s.testBit u.val = true → ¬ edgeP p u.val v.val := by
  obtain ⟨v, hv, hc⟩ := (anyBelow_iff _ _).1 h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq, tb_eq] at hc
  obtain ⟨⟨hacc, hlt⟩, hzero⟩ := hc
  refine ⟨⟨v, by omega⟩, ?_, ?_⟩
  · rw [hs v hv, hacc]
    simp
  · intro u hu he
    have hrow : (rowv M k v).testBit u.val = true := (rowv_adj hM (by omega)).2 ⟨u.isLt, (edgeP_comm _ _ _).1 he⟩
    have hui : u.val < i := by
      by_contra hui
      rw [testBit_false_of_lt hlt (by omega)] at hrow
      exact Bool.noConfusion hrow
    have hand : (rowv M k v &&& acc).testBit u.val = false := by rw [hzero]; simp
    rw [Nat.testBit_and, hrow, Bool.true_and] at hand
    rw [hs u.val hui, hand] at hu
    exact Bool.noConfusion hu


noncomputable def prune2 (M k i acc : ℕ) : Bool :=
  anyBelow (fun x => tb acc x && anyBelow (fun y => !tb acc y && !tb (rowv M k x) y &&
    Nat.blt (rowv M k x &&& rowv M k y) (2 ^ i) &&
    Nat.beq ((rowv M k x &&& rowv M k y) &&& acc) (rowv M k x &&& rowv M k y)) i) i

theorem prune2_sound {p k M i acc : ℕ} (hM : rowsOK p k M = true) (hik : i ≤ k)
    (h : prune2 M k i acc = true) (s : ℕ) (hs : ∀ u < i, s.testBit u = acc.testBit u) :
    ∃ x y : Fin (k + 1), x ≠ y ∧ ¬ EP k p s x y ∧ ∀ z, ¬ (EP k p s x z ∧ EP k p s y z) := by
  obtain ⟨x, hx, hc⟩ := (anyBelow_iff _ _).1 h
  rw [Bool.and_eq_true, tb_eq] at hc
  obtain ⟨hxs, hc⟩ := hc
  obtain ⟨y, hy, hc⟩ := (anyBelow_iff _ _).1 hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq, tb_eq] at hc
  obtain ⟨⟨⟨hys, hxy⟩, hlt⟩, hsub⟩ := hc
  have sx : s.testBit x = true := by rw [hs x hx]; exact hxs
  have sy : s.testBit y = false := by rw [hs y hy]; exact hys
  refine ⟨⟨x + 1, by omega⟩, ⟨y + 1, by omega⟩, ?_, ?_, ?_⟩
  · intro he
    have : x = y := by simpa using he
    rw [this] at sx
    rw [sx] at sy
    exact Bool.noConfusion sy
  · unfold EP
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rintro ⟨he, _⟩
    have := (rowv_adj hM (by omega)).2 ⟨by omega, he⟩
    rw [hxy] at this
    exact Bool.noConfusion this
  · intro z
    rintro ⟨h1, h2⟩
    unfold EP at h1 h2
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at h1 h2
    by_cases hz : z.val = 0
    · simp only [hz, if_true] at h2
      rw [sy] at h2
      exact Bool.noConfusion h2
    · simp only [hz, if_false] at h1 h2
      have hzk := z.isLt
      have bx := (rowv_adj hM (by omega)).2 ⟨by omega, h1.1⟩
      have by' := (rowv_adj hM (by omega)).2 ⟨by omega, h2.1⟩
      have hb : (rowv M k x &&& rowv M k y).testBit (z.val - 1) = true := by
        rw [Nat.testBit_and, bx, by']; rfl
      have hzi : z.val - 1 < i := by
        by_contra hzi
        rw [testBit_false_of_lt hlt (by omega)] at hb
        exact Bool.noConfusion hb
      have hacc : acc.testBit (z.val - 1) = true := by
        have := hb
        rw [← hsub, Nat.testBit_and, Bool.and_eq_true] at this
        exact this.2
      exact h1.2 ⟨sx, by rw [hs _ hzi]; exact hacc⟩




def fld (F x : ℕ) : ℕ := (F >>> (5 * x)) % 32


noncomputable def nthFree (used fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun j _ => j)
    (fun _ rec j d => cond (tb used j) (rec (j + 1) d) (cond (Nat.beq d 0) j (rec (j + 1) (d - 1)))) fuel


noncomputable def decodePack (m cnt : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ _ => 0)
    (fun _ rec a c used =>
      nthFree used m 0 (c % (m - a)) +
        32 * rec (a + 1) (c / (m - a)) (used ||| 2 ^ nthFree used m 0 (c % (m - a)))) cnt


noncomputable def falling (m c : ℕ) : ℕ := Nat.rec 1 (fun i acc => acc * (m - i)) c


noncomputable def freshAux (F fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ rec x seen => !tb seen (fld F x) && rec (x + 1) (seen ||| 2 ^ fld F x)) fuel

theorem freshAux_sound (F : ℕ) : ∀ fuel x seen, freshAux F fuel x seen = true →
    (∀ a, x ≤ a → a < x + fuel → seen.testBit (fld F a) = false) ∧
    (∀ a b, x ≤ a → a < b → b < x + fuel → fld F a ≠ fld F b) := by
  intro fuel
  induction fuel with
  | zero => intro x seen _; exact ⟨fun a h1 h2 => by omega, fun a b h1 h2 h3 => by omega⟩
  | succ fuel ih =>
    intro x seen h
    change (!tb seen (fld F x) && freshAux F fuel (x + 1) (seen ||| 2 ^ fld F x)) = true at h
    rw [Bool.and_eq_true, Bool.not_eq_true', tb_eq] at h
    obtain ⟨h0, h1⟩ := h
    obtain ⟨ihs, ihd⟩ := ih (x + 1) _ h1
    have rest : ∀ a, x + 1 ≤ a → a < x + 1 + fuel →
        seen.testBit (fld F a) = false ∧ fld F a ≠ fld F x := by
      intro a ha1 ha2
      have h2 := ihs a ha1 ha2
      rw [Nat.testBit_or, Nat.testBit_two_pow] at h2
      have hs1 : seen.testBit (fld F a) = false := by
        cases hh : seen.testBit (fld F a)
        · rfl
        · rw [hh, Bool.true_or] at h2; exact absurd h2 (by decide)
      have hs2 : fld F a ≠ fld F x := by
        intro e
        rw [e] at h2
        simp at h2
      exact ⟨hs1, hs2⟩
    refine ⟨fun a ha1 ha2 => ?_, fun a b ha hab hb => ?_⟩
    · rcases Nat.eq_or_lt_of_le ha1 with rfl | ha1
      · exact h0
      · exact (rest a (by omega) (by omega)).1
    · rcases Nat.eq_or_lt_of_le ha with rfl | ha
      · exact fun e => (rest b (by omega) (by omega)).2 e.symm
      · exact ihd a b (by omega) hab (by omega)




def gadj (mG n a b : ℕ) : Bool := !(mG.testBit (min a b * n + max a b))


def detNon (M k i acc X Y : ℕ) : Bool :=
  cond (Nat.beq X 0) (!Nat.beq Y 0 && Nat.blt (Y - 1) i && !tb acc (Y - 1))
    (cond (Nat.beq Y 0) (Nat.blt (X - 1) i && !tb acc (X - 1))
      (!tb (rowv M k (X - 1)) (Y - 1) ||
        (Nat.blt (X - 1) i && Nat.blt (Y - 1) i && tb acc (X - 1) && tb acc (Y - 1))))

theorem beq_zero_false {x : ℕ} (h : x ≠ 0) : Nat.beq x 0 = false := by
  cases hb : Nat.beq x 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem detNon_sound {p k M i acc : ℕ} (hM : rowsOK p k M = true) (s : ℕ)
    (hs : ∀ u < i, s.testBit u = acc.testBit u) (X Y : Fin (k + 1))
    (h : detNon M k i acc X.val Y.val = true) : ¬ EP k p s X Y := by
  have hX := X.isLt
  have hY := Y.isLt
  unfold detNon at h
  unfold EP
  by_cases h0 : X.val = 0
  · rw [h0] at h
    simp only [show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, Bool.not_eq_true',
      Nat.blt_eq, tb_eq] at h
    rw [if_pos h0]
    rintro ⟨_, hb⟩
    rw [hs _ h.1.2, h.2] at hb
    exact Bool.noConfusion hb
  · rw [beq_zero_false h0, cond_false] at h
    rw [if_neg h0]
    by_cases hy0 : Y.val = 0
    · rw [hy0] at h
      simp only [show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, Bool.not_eq_true',
        Nat.blt_eq, tb_eq] at h
      rw [if_pos hy0, hs _ h.1, h.2]
      simp
    · rw [beq_zero_false hy0, cond_false] at h
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, Nat.blt_eq, tb_eq] at h
      rw [if_neg hy0]
      rintro ⟨he, hn⟩
      rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · have := (rowv_adj hM (by omega)).2 ⟨by omega, he⟩
        rw [h] at this
        exact Bool.noConfusion this
      · exact hn ⟨by rw [hs _ h1]; exact h3, by rw [hs _ h2]; exact h4⟩

theorem fin_min_val {n : ℕ} (x y : Fin n) : (min x y).val = min x.val y.val := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Fin.le_iff_val_le_val.mp h)]
  · rw [min_eq_right h, min_eq_right (Fin.le_iff_val_le_val.mp h)]

theorem fin_max_val {n : ℕ} (x y : Fin n) : (max x y).val = max x.val y.val := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Fin.le_iff_val_le_val.mp h)]
  · rw [max_eq_left h, max_eq_left (Fin.le_iff_val_le_val.mp h)]


def gr (mG n : ℕ) : SimpleGraph (Fin n) where
  Adj := fun i j => i ≠ j ∧ mG.testBit ((min i j).val * n + (max i j).val) = false
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by simp⟩


def edgesListed (mG n : ℕ) (ge : List (ℕ × ℕ)) : Prop :=
  ∀ a b, a < b → b < n → gadj mG n a b = true → (a, b) ∈ ge


noncomputable def memPair (a b : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  List.rec false (fun q _ acc => (Nat.beq q.1 a && Nat.beq q.2 b) || acc) l

theorem memPair_sound (a b : ℕ) (l : List (ℕ × ℕ)) : memPair a b l = true → (a, b) ∈ l := by
  induction l with
  | nil => intro h; exact Bool.noConfusion h
  | cons q qs ih =>
    intro h
    change ((Nat.beq q.1 a && Nat.beq q.2 b) || memPair a b qs) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact List.mem_cons.mpr (Or.inl (Prod.ext h1.symm h2.symm))
    · exact List.mem_cons_of_mem _ (ih h)


noncomputable def edgesOK (mG n : ℕ) (ge : List (ℕ × ℕ)) : Bool :=
  allBelow (fun b => allBelow (fun a => !gadj mG n a b || memPair a b ge) b) n

theorem edgesOK_sound {mG n : ℕ} {ge : List (ℕ × ℕ)} (h : edgesOK mG n ge = true) : edgesListed mG n ge := by
  intro a b hab hb hg
  have := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 h b hb) a hab
  rw [hg, Bool.not_true, Bool.false_or] at this
  exact memPair_sound a b ge this


noncomputable def embOK (n k M i acc F : ℕ) (ge : List (ℕ × ℕ)) : Bool :=
  allBelow (fun a => Nat.blt (fld F a) (k + 1)) n && freshAux F n 0 0 &&
  allL (fun q => detNon M k i acc (fld F q.1) (fld F q.2)) ge

theorem embOK_sound {p k M i acc n mG F : ℕ} {ge : List (ℕ × ℕ)} (hge : edgesListed mG n ge)
    (hM : rowsOK p k M = true) (h : embOK n k M i acc F ge = true) (s : ℕ)
    (hs : ∀ u < i, s.testBit u = acc.testBit u) :
    ∃ f : Fin n ↪ Fin (k + 1), ∀ x y, (gr mG n).Adj x y → ¬ EP k p s (f x) (f y) := by
  unfold embOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, allBelow_iff, allL_iff] at h
  obtain ⟨⟨hle, hfresh⟩, hedge⟩ := h
  have dist := (freshAux_sound F n 0 0 hfresh).2
  let f : Fin n → Fin (k + 1) := fun a => ⟨fld F a.val, by have := hle a.val a.isLt; simpa using this⟩
  have inj : Function.Injective f := by
    intro a b hab
    have hv : fld F a.val = fld F b.val := congrArg Fin.val hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact dist a.val b.val (Nat.zero_le _) h (by omega) hv
    · exact dist b.val a.val (Nat.zero_le _) h (by omega) hv.symm
  have edge : ∀ x y : Fin n, x < y → (gr mG n).Adj x y → ¬ EP k p s (f x) (f y) := by
    intro x y hxy hadj
    have hg : gadj mG n x.val y.val = true := by
      unfold gadj
      have := hadj.2
      rw [fin_min_val, fin_max_val] at this
      rw [this]; rfl
    exact detNon_sound hM s hs (f x) (f y) (hedge (x.val, y.val) (hge x.val y.val hxy y.isLt hg))
  refine ⟨⟨f, inj⟩, fun x y hxy => ?_⟩
  rcases lt_or_gt_of_ne hxy.1 with h | h
  · exact edge x y h hxy
  · rw [EP_symm]
    exact edge y x h hxy.symm




noncomputable def permRow (P r m : ℕ) : ℕ :=
  Nat.rec 0 (fun y acc => acc ||| cond (tb r y) (2 ^ fld P y) 0) m

theorem permRow_testBit (P r t : ℕ) : ∀ m, (permRow P r m).testBit t = true ↔
    ∃ y < m, r.testBit y = true ∧ fld P y = t := by
  intro m
  induction m with
  | zero => exact ⟨fun h => by simp [permRow] at h, fun ⟨y, hy, _⟩ => absurd hy (Nat.not_lt_zero y)⟩
  | succ m ih =>
    change (permRow P r m ||| cond (tb r m) (2 ^ fld P m) 0).testBit t = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, tb_eq]
    constructor
    · rintro (⟨y, hy, h⟩ | h)
      · exact ⟨y, by omega, h⟩
      · cases hr : r.testBit m
        · rw [hr] at h; simp at h
        · rw [hr, cond_true, Nat.testBit_two_pow] at h
          exact ⟨m, by omega, hr, of_decide_eq_true h⟩
    · rintro ⟨y, hy, hr, hf⟩
      by_cases hym : y < m
      · exact Or.inl ⟨y, hym, hr, hf⟩
      · have : y = m := by omega
        subst this
        right
        rw [hr, cond_true, Nat.testBit_two_pow, hf]
        simp


noncomputable def isoOK (M k acc MB c : ℕ) : Bool :=
  allBelow (fun x => Nat.blt (fld (decodePack (k + 1) (k + 1) 0 c 0) x) (k + 1)) (k + 1) &&
  freshAux (decodePack (k + 1) (k + 1) 0 c 0) (k + 1) 0 0 &&
  allBelow (fun x => Nat.beq (permRow (decodePack (k + 1) (k + 1) 0 c 0) (Erow M k acc x) (k + 1))
    (rowv MB (k + 1) (fld (decodePack (k + 1) (k + 1) 0 c 0) x))) (k + 1)

theorem isoOK_sound {p k M acc b MB c : ℕ} (hM : rowsOK p k M = true) (hB : rowsOK b (k + 1) MB = true)
    (h : isoOK M k acc MB c = true) (s : ℕ) (hs : ∀ u < k, s.testBit u = acc.testBit u) :
    ∃ f : Fin (k + 1) ≃ Fin (k + 1), ∀ x y, EP k p s x y ↔ edgeP b (f x).val (f y).val := by
  unfold isoOK at h
  set P := decodePack (k + 1) (k + 1) 0 c 0
  rw [Bool.and_eq_true, Bool.and_eq_true, allBelow_iff, allBelow_iff] at h
  obtain ⟨⟨hle, hfresh⟩, hrow⟩ := h
  have dist := (freshAux_sound P (k + 1) 0 0 hfresh).2
  let f : Fin (k + 1) → Fin (k + 1) := fun a => ⟨fld P a.val, by have := hle a.val a.isLt; simpa using this⟩
  have inj : Function.Injective f := by
    intro a b hab
    have hv : fld P a.val = fld P b.val := congrArg Fin.val hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact dist a.val b.val (Nat.zero_le _) h (by omega) hv
    · exact dist b.val a.val (Nat.zero_le _) h (by omega) hv.symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun x y => ?_⟩
  show EP k p s x y ↔ edgeP b (fld P x.val) (fld P y.val)
  have hr := hrow x.val x.isLt
  rw [Nat.beq_eq] at hr
  have hy' : fld P y.val < k + 1 := (f y).isLt
  rw [EP_congr hs x y, ← Erow_testBit hM acc x y, ← eb_iff,
    show eb b (fld P x.val) (fld P y.val) = (rowv MB (k + 1) (fld P x.val)).testBit (fld P y.val) by
      rw [rowv_testBit hB (f x).isLt, decide_eq_true hy', Bool.true_and],
    ← hr, permRow_testBit]
  constructor
  · intro hb
    exact ⟨y.val, y.isLt, hb, rfl⟩
  · rintro ⟨z, hz, hb, hzf⟩
    have : (⟨z, hz⟩ : Fin (k + 1)) = y := inj (Fin.ext hzf)
    rw [← this]
    exact hb


noncomputable def tag (M k i acc X : ℕ) :=
  cond (prune1 M k i acc || prune2 M k i acc) 0 (1 + X % 2)



noncomputable def dfsStep (n k M : ℕ) (ge : List (ℕ × ℕ)) (nxt : List (ℕ × ℕ))
    (rec : ℕ → ℕ → ℕ → Option ℕ) (i acc X : ℕ) : Option ℕ :=
  cond (Nat.beq (tag M k i acc X) 0)
    (cond (prune1 M k i acc || prune2 M k i acc) (some X) none)
    (cond (Nat.beq (tag M k i acc X) 1)
      (cond (embOK n k M i acc (decodePack (k + 1) n 0 ((X / 2) % falling (k + 1) n) 0) ge)
        (some ((X / 2) / falling (k + 1) n)) none)
      (cond (Nat.beq i k)
        (cond (Nat.blt ((X / 2) % nxt.length) nxt.length &&
            isoOK M k acc (nxt.getD ((X / 2) % nxt.length) (0, 0)).2
              (((X / 2) / nxt.length) % falling (k + 1) (k + 1)))
          (some (((X / 2) / nxt.length) / falling (k + 1) (k + 1))) none)
        (match rec (i + 1) (acc ||| 2 ^ i) (X / 2) with
          | none => none
          | some Y => rec (i + 1) acc Y)))


noncomputable def dfs (n k M : ℕ) (ge : List (ℕ × ℕ)) (nxt : List (ℕ × ℕ)) (fuel : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ :=
  Nat.rec (fun _ _ _ => none) (fun _ rec => dfsStep n k M ge nxt rec) fuel

theorem dfs_sound {n mG k p M : ℕ} {ge : List (ℕ × ℕ)} (hge : edgesListed mG n ge)
    {nxt : List (ℕ × ℕ)} {A : ℕ → List ℕ} (hM : rowsOK p k M = true)
    (hnxt : ∀ q ∈ nxt, rowsOK q.1 (k + 1) q.2 = true) (hA : A (k + 1) = nxt.map Prod.fst) :
    ∀ fuel i acc X Y, dfs n k M ge nxt fuel i acc X = some Y → i ≤ k →
      (∀ u, i ≤ u → acc.testBit u = false) →
      ∀ s, (∀ u < i, s.testBit u = acc.testBit u) → Good n (gr mG n) A k p s := by
  intro fuel
  induction fuel with
  | zero =>
    intro i acc X Y h
    change (none : Option ℕ) = some Y at h
    cases h
  | succ fuel ih =>
    intro i acc X Y h hik hacc s hs
    change dfsStep n k M ge nxt (dfs n k M ge nxt fuel) i acc X = some Y at h
    unfold dfsStep at h
    cases f0 : Nat.beq (tag M k i acc X) 0
    · rw [f0, cond_false] at h
      cases f1 : Nat.beq (tag M k i acc X) 1
      · rw [f1, cond_false] at h
        cases hl : Nat.beq i k
        · rw [hl, cond_false] at h
          have hik' : i < k := by
            have : i ≠ k := fun e => by rw [e] at hl; simp at hl
            omega
          cases h1 : dfs n k M ge nxt fuel (i + 1) (acc ||| 2 ^ i) (X / 2) with
          | none => rw [h1] at h; simp at h
          | some Z =>
            rw [h1] at h
            by_cases hsi : s.testBit i = true
            · refine ih (i + 1) (acc ||| 2 ^ i) (X / 2) Z h1 hik' ?_ s ?_
              · intro u hu
                rw [Nat.testBit_or, hacc u (by omega), Nat.testBit_two_pow]
                simp
                omega
              · intro u hu
                rw [Nat.testBit_or, Nat.testBit_two_pow]
                by_cases hui : u = i
                · subst hui; simp [hsi]
                · rw [hs u (by omega)]
                  simp
                  omega
            · refine ih (i + 1) acc Z Y h hik' (fun u hu => hacc u (by omega)) s ?_
              intro u hu
              by_cases hui : u = i
              · subst hui
                rw [hacc u le_rfl]
                simpa using hsi
              · exact hs u (by omega)
        · rw [hl, cond_true] at h
          have hik' : i = k := Nat.eq_of_beq_eq_true hl
          subst hik'
          cases hc : (Nat.blt ((X / 2) % nxt.length) nxt.length &&
              isoOK M i acc (nxt.getD ((X / 2) % nxt.length) (0, 0)).2
                (((X / 2) / nxt.length) % falling (i + 1) (i + 1)))
          · rw [hc, cond_false] at h; simp at h
          · rw [Bool.and_eq_true, Nat.blt_eq] at hc
            obtain ⟨hlt, hiso⟩ := hc
            set q := nxt.getD ((X / 2) % nxt.length) (0, 0) with hq
            have qmem : q ∈ nxt := by
              rw [hq, List.getD_eq_getElem _ _ hlt]
              exact List.getElem_mem hlt
            obtain ⟨f, hf'⟩ := isoOK_sound hM (hnxt q qmem) hiso s hs
            refine Or.inr (Or.inr (Or.inr ⟨q.1, ?_, f, hf'⟩))
            rw [hA]
            exact List.mem_map.mpr ⟨q, qmem, rfl⟩
      · rw [f1, cond_true] at h
        cases he : embOK n k M i acc (decodePack (k + 1) n 0 ((X / 2) % falling (k + 1) n) 0) ge
        · rw [he, cond_false] at h; simp at h
        · exact Or.inr (Or.inr (Or.inl (embOK_sound hge hM he s hs)))
    · rw [f0, cond_true] at h
      cases hp : (prune1 M k i acc || prune2 M k i acc)
      · rw [hp, cond_false] at h; simp at h
      · rw [Bool.or_eq_true] at hp
        rcases hp with hp | hp
        · exact Or.inl (prune1_sound hM hik hp s hs)
        · exact Or.inr (Or.inl (prune2_sound hM hik hp s hs))




def par (lev : List (List (ℕ × ℕ))) (k j : ℕ) : ℕ × ℕ := (lev.getD k []).getD j (0, 0)


noncomputable def unitOK (n : ℕ) (ge : List (ℕ × ℕ)) (lev : List (List (ℕ × ℕ))) (k j d t X : ℕ) : Bool :=
  rowsOK (par lev k j).1 k (par lev k j).2 && Nat.ble d k && Nat.blt t (2 ^ d) &&
  (dfs n k (par lev k j).2 ge (lev.getD (k + 1) []) (k + 1) d t X).isSome


structure Cert where
  lev : List (List (ℕ × ℕ))
  cert : List (List (ℕ × List ℕ))


def units (C : Cert) (N : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range N).flatMap fun k =>
    (List.range (C.lev.getD k []).length).flatMap fun j =>
      (List.range (2 ^ ((C.cert.getD k []).getD j (0, [])).1)).map fun t =>
        (k, j, ((C.cert.getD k []).getD j (0, [])).1, t, (((C.cert.getD k []).getD j (0, [])).2).getD t 0)


noncomputable def unitAt (n N : ℕ) (ge : List (ℕ × ℕ)) (C : Cert) (u : ℕ) : Bool :=
  unitOK n ge C.lev ((units C N).getD u (0, 0, 0, 0, 0)).1 ((units C N).getD u (0, 0, 0, 0, 0)).2.1
    ((units C N).getD u (0, 0, 0, 0, 0)).2.2.1 ((units C N).getD u (0, 0, 0, 0, 0)).2.2.2.1
    ((units C N).getD u (0, 0, 0, 0, 0)).2.2.2.2

theorem step {P : ℕ → Prop} {m : ℕ} (h : ∀ i < m, P i) (hm : P m) : ∀ i < m + 1, P i := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
  · exact h i h'
  · exact hm

theorem universal (n mG N : ℕ) (ge : List (ℕ × ℕ)) (C : Cert) (hge : edgesOK mG n ge = true)
    (h0 : C.lev.getD 0 [] = [(0, 0)]) (hN : C.lev.getD N [] = [])
    (hall : ∀ u < (units C N).length, unitAt n N ge C u = true) :
    ∀ H : SimpleGraph (Fin N), H.CliqueFree 3 → gr mG n ⊑ Hᶜ := by
  have hge' := edgesOK_sound hge
  have hu : ∀ x ∈ units C N, unitOK n ge C.lev x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = true := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hx
    have := hall u hu
    unfold unitAt at this
    rw [List.getD_eq_getElem _ _ hu] at this
    exact this
  have mem : ∀ k < N, ∀ j < (C.lev.getD k []).length, ∀ t < 2 ^ ((C.cert.getD k []).getD j (0, [])).1,
      unitOK n ge C.lev k j ((C.cert.getD k []).getD j (0, [])).1 t
        ((((C.cert.getD k []).getD j (0, [])).2).getD t 0) = true := by
    intro k hk j hj t ht
    apply hu (k, j, _, t, _)
    unfold units
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨k, hk, j, hj, t, ht, rfl⟩
  have rows : ∀ k ≤ N, ∀ q ∈ C.lev.getD k [], rowsOK q.1 k q.2 = true := by
    intro k hk q hq
    rcases lt_or_eq_of_le hk with hk | rfl
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      have := mem k hk j hj 0 (Nat.two_pow_pos _)
      unfold unitOK par at this
      rw [List.getD_eq_getElem _ _ hj] at this
      simp only [Bool.and_eq_true] at this
      exact this.1.1.1
    · rw [hN] at hq; simp at hq
  let A : ℕ → List ℕ := fun k => (C.lev.getD k []).map Prod.fst
  apply BBHFinite.covers (gr mG n) N
  refine ⟨A, ?_, ?_, ?_⟩
  · show 0 ∈ (C.lev.getD 0 []).map Prod.fst
    rw [h0]; simp
  · show (C.lev.getD N []).map Prod.fst = []
    rw [hN]; rfl
  · intro k hk p hp s
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq
    set d := ((C.cert.getD k []).getD j (0, [])).1
    have hU := mem k hk j hj (s.val % 2 ^ d) (Nat.mod_lt _ (Nat.two_pow_pos _))
    unfold unitOK par at hU
    rw [List.getD_eq_getElem _ _ hj, hqj] at hU
    simp only [Bool.and_eq_true, Nat.ble_eq] at hU
    obtain ⟨⟨⟨hrow, hdk⟩, _⟩, hsome⟩ := hU
    obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp hsome
    exact dfs_sound (A := A) hge' hrow (fun q' hq' => rows (k + 1) hk q' hq') rfl (k + 1) d _ _ Y hY hdk
      (fun u hu => by rw [Nat.testBit_mod_two_pow]; simp [show ¬ u < d by omega]) s.val
      (fun u hu => by rw [Nat.testBit_mod_two_pow]; simp [hu])


open SimpleGraph



def certA : Cert := ⟨[
  [(0, 0)],
  [(0, 0)],
  [(1, 6)],
  [(6, 0xe4)],
  [(0x33, 0x6996), (0x38, 0x7888)],
  [(0x313, 0xc94526), (0x3c0, 0xf84210), (0x1f8, 0x73e318)],
  [(0x7c00, 0x7e0820820), (0x3b41, 0x38dc30852), (0x3b8b, 0x38ec71c4e), (0x3fc0, 0x3cfc30c30)],
  [(0x1f8000, 0xfe0408102040), (0xffc00, 0x7cfe0c183060), (0xf7401, 0x78ee0c1820a2), (0x7da40, 0x3cb29a183050), (0xe7093, 0x70e62c584c86), (0x7bfc0, 0x3c78fe1c3870)],
  [(0x3fe0c00, 0x1f3c43c0c0c0a0a0), (0x7ff8000, 0x3f3fc0c0c0c0c0c0), (0x3effc00, 0x1f1f1fe0e0e0e0e0), (0x3cf7401, 0x1e1e1de0e0e0c122), (0x7de8001, 0x3e3dc0c0c0c08142), (0x373e120, 0x1b2758a4a458c0c0), (0x3cf784b, 0x1e1e1ee1e1e1e11e), (0x79e088b, 0x3c3cc2c2c1c1310e), (0x395508b, 0x1c2a54a2c1a1510e)],
  [(0x379f82200, 0x3727ac29148586030180), (0x1fc6e7000, 0x1f31a713960b05830180), (0x3f7ff8000, 0x3f1f8ff81c0e070381c0), (0x1f3effc00, 0x1f0f87c3fe0f0783c1e0), (0x3e7de8001, 0x3e1f0f781c0e07030242), (0x1e3cef401, 0x1e0f0743be0f07830262), (0x3c6dc8013, 0x3c1b0e781c0a16051246), (0x3e7c78440, 0x3e1f03f0381e07038070), (0x3c79e0893, 0x3c1e0f385c2e17047206), (0xf79e0cc0, 0xf1e0f186c3e07026130), (0xf39514c0, 0xf0e0a88a83e0682a130)],
  [(0x73731e63300, 0x1cc7303f0cc330c3c0f0e0380), (0x67673ec6000, 0x19c6707f18c60e038380e0380), (0x3f3f7ff8000, 0xfc3f0fc3ff03c0f03c0f03c0), (0x1faca46cc00, 0x7cac5488d44ea0d0340a8260), (0x3e3e7be8001, 0xf83e0f43df03c0f03c0c04c2), (0x3e3e7de8001, 0xf83e0f83df03c0f03c0e0442), (0x1310ee46b301, 0x4c60e1c88da328c5c17060642), (0x7676ec4220b, 0x1d8761db88e23881c781e040e), (0x18c3263e0013, 0x632328c43c701c090a4142486), (0x3bc771c1120, 0xecc74e138b12c4b1138c0300), (0x1b27b336120, 0x6c27164a6562a4a9158d0380), (0x3a3673a8021, 0xe8360e435f03c0a1148c04c2), (0x3e3e7df044b, 0xf83e0f83ef07c1f07c1f043e), (0x1e78f03184b, 0x78781e18661b81e06619841e), (0x12418d0a088b, 0x492181a094a0942606410c40e)],
  [(0x76c70f71c1100, 0xec6380f4708e2624c4b80cc380700), (0x3ee3e338e7000, 0x7c718e3638c718e4e09c138380700), (0x7e3f3f7ff8000, 0xfc1f83f07e0ffe07c0f81f03e07c0), (0xe2724e9a03301, 0x1c43904e09be030660c3606c180c82), (0xec7679f200033, 0x1d83b0790f3e03c078030d82704986), (0x785aaca52084b, 0xf02d0ac2a4a92a1681e035055081e), (0xf87c7cf810893, 0x1f03e07c0f9e0bc1782f05e043c806), (0xf87c7cf808495, 0x1f03e07c0f9e07c0f82f05e080e862), (0x1d8ecec0618fc0, 0x3b0760ece07c0f8180fe21c40780f0), (0x3e1f0060c4a4f2, 0x7c0f8606c0d82704e030cc624cc074)],
  [(0x9b49cb1c90d82203, 0x13624e4b18c9306530a48a48530c81c81306), (0x1d876c7c771c1120, 0x3b03b0c70c7338338cc4cc4cc4338f00f00), (0x3f0fc7e7efc0844b, 0x7e07e07e07e07ef81f81f81f81f81f8107e)],
  []],
 [[(0,[0x1])],
[(0,[0x3])],
[(0,[0x827])],
[(0,[0x46e37f])],
[(0,[0x91eb62e68c02b38068bf]),(0,[0xfd1857cbf])],
[(0,[0x14babb5d885ac5ef7d77353f]),(0,[0x1fa3fffc125b53f]),(0,[0xe937fa53a797cf2d40caf8fb3a9827a1c974faecc891f48ef53f])],
[(0,[0xda060fffffffffc98d05027f]),(0,[0x2828b6f6023796f4917d93fb32e5027f]),(0,[0xe98ff7007d4e75e5ef286bb132c0f95bbec53cb34af4fa1c6e6345afc855d8df515049ea9ab3a12750154650e985ac9628b7e02260391e6ee5aa1ece9d26364d36d9df314ab9c58b2c85ef3d399b1c8c3bbe1027f]),(0,[0x16611c6b0ce4069f691acf753050f2f262d911b0c27169cc8e9186f381a11c13e1d39a43d9810e53f4266351e8bd45b033befa366621248d3326faf62eebd1a20b2c827f])],
[(0,[0x25d5cd4565790e76de723b8f09000164293a9d35496937f3ff7ec745806df6dc686c5a1e4b04406b631326b9ddf0261f82144d217f]),(0,[0xeacdd51f6a136e4b4710341002067e93e7c8e00ae2adede143cc786cdc4d83075f3dcd319ceb4cf691a7562b1197244223a3330203431e98d1835a02569fafb96aa4f82d2831c5724569f861e5c438cc336151e212a0fd937027d11f368bdb2305706e85d2d623f967bae7173a84e523ba76a0f5902592135adf81487a1803979561cb4638d78ad4ee7d3a0157d53b4e669f8ccdf84ae42d189107c4a0c5a0aa5fa743505217f]),(0,[0x19fac094294f0d4d159e7be72a71d0009887b5ffe5217f]),(0,[0xfa65fba4602eeb25fb900d618235a0989ffe7d4166d217f]),(0,[0xb478d60feea29676cd806cd0018fad47f746284b9cfd1b3917e85c4cbf]),(0,[0x6bb053a6ada408069b1efd1a435fedde13dc5ed8743677a99ecb83a6a5210026b1d95b647d9c5dd2bc46b6378a29d94fac53c4b5a06b01dfb3760f8d2245a93241671060e3da1530b56e1b190266e41dd5c0f97314de0ae6043f6620d445275aa7aee8043adca9c0a79ff6d8d63e2f54869a2c46f4284766a23e578c4f17b2d28920eb49cfbfb54a60fa0c761013da1eff871e4c4d7c98827da6b81b9bce5acc6a50e5b33126bbceec051d2f9679d44695cb4e3b1699389c5e680cef02cf08c0abb7d56c4dabef1de16e23adc2f7f7dd773bc913d9e23b14e58e141df6059217f])],
[(0,[0x49c63cef7fb40be2e6c0aa5ee7c9a5a74f0d932b72c9ef2256283aecc6b9b564a79f2a306bb709fe4df684ae0d687834910130f17e3a89aca2f1c8d6aa415c266db01894fe4c27f]),(0,[0x630b389ec293b377dbd6ae7ff488251c2436f99ee1807bedadcd1031f0f1cab4566094bfb2d62898c93fe9a17cf4f4cb4903fd57b2d8639d5e69d5765d8cc7e0df9132152a885b532d20708d15215dcd4379cf4e900f60250c5e332ab9a882d73492ef8098a88ce46be79c87c962c5a8f3ab52d21e763477dbdf5af4a72f2252286ca484b346f366f1782504eea56daaf4bb901f87a0eb019e8c1482dc27f]),(0,[0x95673e56a72a9a01f4b63471f463ddd28bf2b58b93cd739b666d71ca45ee6a60d2e7f75b5c8289803f682fa29833bb43e5d5b213b96831d13fefcebd20c6954e956bcb1338dcc1de41b142223f7b9cbe4f82571e27ba5f92ea424c87ff85a9786d0a9bf1fec0b9ba1b96871becaa673048f0db836cc5ae67d77514f7cd2eca4de29e876f1ad913af96c2e53a257aece637fea0cb3891125fe58d766d8d5db82761f770da3196636f774753480c7595d30c644b4c0fb6d82e7341ef323e4d319c9067e59bd40c107c5837d956e32f2638fe02b5212af75ea2551d1ed9e16fbf5a4897ee4cc2f4a6694a4c9c29fb7a2c9198aa136c1e4ebb4747cfb08971ff678982b6444d7e7b2ee58b14d64657996b38808ee61848a764affcf9bd7c4b7532438365428ac81358380bb9b2fa7e7a6c7fbc9ddb2eaed0c44e40255d024df6a97cb048fea762fc7b705aaa6ad3ca921522e299acdb1c9ce0441b4c692af9e72f406c384c7ad9e4dcbec13f9e712ff55f264755a61680852c9051eac4688ae980a1654be4fc9b4b0b302cf1870ed560fb68b5d9cf34b726e7f6c85c031e3c9268adb84194a4ff93a739e7bdbdf9096158337de1e389e40b2b013fe4583f01e1811ac0e4da9c65df7942f637bca7f3663ae43755370649f274de3872fbc121fa336fdb6bd7b81d954858edc24a1c63c0deb60ba1a55d128035ea96353c20b6f0a01f53052057bf121df388828efa4e9510697cd67f3324e3813949508db5250c27f]),(0,[0x8765b2056126cebb53c3e760e367debe2afce8b203bc21b71f376965ff1e62561a283aacfe26728961da36092306f6005c13ed6272a88c3f5206fe8ec27f]),(0,[0x1b197e400e119747f701109c6c8aabdee97325f886b0f637c4235b6e639ac7dd3a2e187990c72f64d47b5298f51e0d02be531a4b79be8c199416094cac6f3851c7218ec27f]),(0,[0x773ba84f97139b4787149b974bc7d64bc32a7d6f06ffbe3cbf344f49aae44fc2b17ab236697c1615f75d30aaec27f]),(0,[0x2c672a38f4f7fc06db39d420b24723a1bca1c2072d760e01fa1db3c24e74b7fe4a8642b8562ad3c4620ee1367f19f35a3c96a47ea71de4c8b50fdfb1116c1e3705cacddefb2da92fad733c3428eb18f63dd5d17bfcc767919a628b77289bb3e47b0ed4db17a65bc090d6f8c9f1690b2b84c7a66ecd57f7b2d8616d9df658a959f2eca8863589597e94a6029c8b25f3ffc1a0eeebf4d04d40066a108f3805dac2c067da62640b14c39cc2932e86c6d793eeade85fc5fddb0d68f504c56d14cc2732fc1a97d68c815cf46f4d3161355c1011571eb1f82a6b34ceaee9f11e00f96f2258977e8d666b6e02186a922ef4b8ef093e7b3f43a04abac5dc9070da42deca4c32b73286d7ae4f4ea573d85ac33fa79f0bec4e3e1b65bd316c9ce755e29901a8c6becf5c56a9604bc35febf2d35e76099e4683383e24724ad107ef827f8b3327ed5c1fe27f65373acabec191ebf0785a274742c52492bd69e31528c24cfb2a84d5a772f047c9a7f2f19eb8e95712051e67dbdd92fbbf3740c33b24ff53c0d038044801829b59b011b36a4c6d6d807bafe2cac94e7c6792d9851b6bfe6b7d876497da39823b7ce77ba8093d6009597a7f372840e41cb6ea8c5c2cd50ebd830fb3dd053e6b7b13ea1bc43106310e2fed1cb85223f1b39168ed307ff5b033f0ec64001f38e90a5104ed5f66ead65dadb0fc119952a3481fd9a56d3f8ca1dade404aaa932ef79b13580444c10b9af8b2c4c421856582f6e2e5752c13a695c4c9b576a8b23e9630409832611a62a5ec30959cd39775ab51dd187f001a5fe8f0f517b77751cd8d549271ba71b0c5c27f]),(0,[0x1f639b1b9a668e38b739993efdd4138c96510a2a91f1a0134475f38dcfb1faaa6cc63fa0f4387926fac8be923a1359de759dc7ccac5ca15befe753de4b29645ffd79c073f742ec27f]),(0,[0x3182527cda2360a57c29ea38920be0d4db8c098b6708381742ed219cc5f50912f346b6690318e0bd0a415f56b97e64e28b362322146213c3c7979b42249f45032593f])],
[(0,[0x18924738d167ddf6032ba695fc95dd8a6e370da78fd72c805677d51654f70f3c069405b31f39c17f9b10077f016f746248d880da80bb31dd753a95e12a6483955524d62187e9439e34a43797013398c0276f6a20dfea8aedaa81ede6a1fc051e3f4e1f4a883a3c87f52d14773e0971cba28dd19b6b83e8a8800405c791c7c556e9c5b8cfe4f79f6ea721de22eb25f]),(0,[0xb0d9b801412939fa6de20130b0d353558985dace187633ae9196e2f586c8330b17cf408094d0c71aa6082cf02e022dc24cb5435d26acaa029af1eae8d0656086eff0d6ddc20c43583e94268b29de17bd1a04dbee4fc1c52acadde23c1515635f4b82ed555026dd7553de43455c85e7c88362cb0e8a0c201feafdbab246cbfad8e444a8a84e60c0345f69ad81b2e5377e37e16a6852b4628398d82e9d7a771f0ac62f09ee42fa2933bd692bd396b2ec4174d31de613f4be1b0922b1d8f58f5fbf]),(0,[0x2355b412763565284755ff07bb83ea60c18701897c60d52cad3b7d1bbd40ea5cdbe3ac2ddc670e283b9c439a0e841dcde7a1d69c4ad96d95bbb01f3d3325bd2d1e03f0cfc91369e0226f3a7281c695e68be301ee6611a15a2d1b33444145fb425dfbf03c5ca80ebbe4fddf73c3f4a412382e8a11b5f41030e65e20aa1d527cb460c500fd5a3427b0cee14cca200d36f02ceb03b65d5ae0b285a62ee910cf143fcfeff8579b2ea2c29133e92e7f44f1c6a66cb3f2d254935a053ee22c06776d4140b189169ca2a1cb20a29046b7e8a31d5cf712e8106b86762fa74ff7526a2f5bcafd5a97f]),(1,[0x5ceaececf043fafe328395815c491cd9383b59527756f17cfe681f1c6496cda44008a21bbd14321f2546fdadedcccddcf62ffdc45b31bb2ba7f6fd0f3edd8758702f6624a428867cd6675b997559f2487f337a5f2bf8550d15d8e9eb5b19e252b437accf31a6eb51b6a85303ec0814dba6e4f2f68e202df011854bf2aafb36ff7883cdc849afebacc3801e9f2158c7ae8f1eaae05f95fbacb213337490205ce1e0dc69fe45e192ce99d242f1c8ced038b6e3fd522472ba9c5bfe86abbdf9d200236d69f6edcb9bb3d13aea9382c81e20417faf30695d498d0da0d652e3ed224266459810f76542dde51e567dc2becbce48f3144537ce1d3c14e4e67b341b6016c9f77c38c9546730c6f22eb0cc1da9996a6e0f8d23f462e45cf4e2e08f82c168d7fbef4f25c79a1690ad90e84d8b51811d42cfc4339b548797773def34265efaf97066d6b698225276c3fe9a723d646fdd2ad1e447fa7c8aa34162e4b7dd0b7b9f275fdb14ad0b7a98094a3c7fc268d3896272a1c90df478539dad75d15f3f8a76aaae72958965e019d5c5be6b2abdac2294297439a960aeef2325f8a9bb86254ac12a352e7eccaab5da1f236325165ce668946671c2cd09c9dc7bbb3e817f3de4db22bf0b00aa072deb0d2348e003e85a2293b5c6d3d79921969851c7833f3a0d53673e9e724232284f8c8b723e573d19c3516acb5c08453786dbad7bdff4ec731c4a9901da3a5d49d473bead058b53777db807cc81b8893f65a7087ad31ce34e479cc8527ce100bd74c583f0032b58833884dcd2f586d6505b7f1780b689a4534b487c2d46a17d0feffcbf7ddfa8222ebb819c353a9e6f64ebd90be8ad4d0dac64eb25e2273f2b2857f2a9cf4530763d1dbeb7b23269b9e38ecdff3c88c43b424e179aad72bbb13a89516b22d12615a7600a71fab3f34f9ccfd584e9aae0d47de2952fa082dc83bf1b3864c188803a487a1b5966cb26f3bc54f3f,0x24c3a9eac193f46b0108253ae20d9dd3b300fca5ab47f18b584ef52e57cc6260ca2dd7401e72bd5e8673bb613a4c4fa1746ef0caf218450f427d0ac4fde46021bac8e440eebd66f1ff8418907f18fb5308a7324b19a69d6a14611caf134ae4fc19e2d8ecafd4ec8ae720d2b1742c9d2f52aa384515cd1108a1e21a56e88a78ad05e9653974ca7900f1230448bdc06268ac2b415eba08c50a3540f6078a35411f6c6adaf6ea63d88e93f75dea620f8942077f82c9da5ecf48e1f55913ead75ee33efcec51f1f3a5d9d8112d7699bca8ec222e8b4cc86ba2e067313a51f6a7e218cfad56c42231e915ad9f2c1a5a2df42097b03acb455bb30b18e3baaab71f32317bff1bbe08be97d53098f25adf49342b83f67515f9d2328b29e6a3b5be96275ff08804d38b48add12c80f28ea037c916b386a93c4a1ec9fcb8dfb86d14883ea9b0cbc54b095f869821c41f6742adaa90d826c46ed7cd14d0dd609c962502271e543b6630d24d49cef560f6bde2b5893920a6ac0351413893e47f9043de0f1c4b6ed46b4bfe219b70a7e56e9c40268fe14d576d832cced7a0783aba4a945b072b60bfbad40c419b9b89af4a54b24f1fb5934b83173c93d05376b5824523185ec909e2571339cec5fd7b415218e78740d6f7d097ac4830dce954bc3e499b5147ea6af14d8f99924d7fedfe9eb587b04786823e9f25f7bc90c5e2a01230b74dc66f37ac93c79f89fb226d373c98728ef6657f74e405487c5605447ea757c644d3a074dc555871b2771ff41d5eb687f75d125bb34bd30e44f5985f7379aa6d327c268d2df12d8e3c0c686ea6ee52354b03ff31e13189c9dd0b83cf3edd89d910bb0aac83dca5f032f9a2bdf925bbedfc65af80fbc9bc23e4d68b57be0fe2a836d8acd4bf]),(0,[0x76d418de4315fa936b885c91c69dba751396a010b8377a95c0bf560f315bc952fcfc3431b3b076f273e15e404bfa01830652057b22efa37216d4eaeed16ff49979e916c0cd28a00c3a1c1c94d4bc3d5a30704f32048e9a3dee7a933ca3d1a97f]),(0,[0xc5dc25e8659336949cfa59a8d1849e79011803753eba1ad9e10a8f2542b33e3ad4776a2beafa063b1c43e39cc163a0a87b1cd1895f82cbbb49c998f31222726c998b1d4b21bcfed76ef4062bcd62d496be5acc5c1abba6b7d856e92cf9ef688d3b783c39c8d30c6088126a6ac22ff051c527e61ab83b7ea5f76b598a736bd8522bda4643d84f70d021cdc3b7429f91a90b7ced3fadd27d5c80633fdf68df974f17fe8aae9dd3b520f32579b536dc3126b5a4148265f70703481ceca58c7ec062c01a1b9ed87fbfff9d1a97f]),(0,[0x21532a672fca690404e12efe92a574ae074e18232859dd521c1d47a9f0033ce2f840e6c1b713f65bec626b34b45d4a826105b85b77e6790fef4e0a537307f0f031640c713ef0c769546d6daf9e0b8a2890b0b917bd89e0c963a13a1ef8677d1a97f]),(0,[0x5665f8024a07c233b4c91eb803ee8d2816dc3c7fcc6b61ba76cc673f9b1fbe87f182040c873ec459d89bb94bf33dc102bb9e24904ed10972d67075738b37e1a8071cbfc6546ff6dd46dba0a266ffaaad9d2d0b8cd584f5d5b806e771573cbbe1d32f5ac1a28b3a3e85f3de2d2f61b98a65f779a67a780c18c60a5e583345ac3825f811a97f]),(0,[0x1c49ba96bfed87940ee8e950bbd30396f5935cb6897e5cc48c839b6828180e5e0f76309a3a3480524ab66bb12d6075ea3a53521801ed274053d2a6c2120658c2ca5cab6f22d533a536452b828cb06f81ac5b8e84a016acc792a267c64930742caa6e4a7959b8b66b82a4fa34b01612a84f257dda3d563d748fcb361ccc6abd10125f6f8cf92c764df0be3bb7ce707f2b1a0bc3c0057351a97f]),(0,[0x675bad5f5ed0ac3ed1bfb2611c9fe6e0b044386194af4a5f66ac2645e995006a284878a1bcedf4a940192e30727bea9f74b29e79d1617083b7d95a4b0162817384bee71ca90c8ce9474df671420fb95b75bc0c1285e1e57849d7dd7b242ec3f4a0f408f3ca57a3a7b414662983611e3a111927b8f35f6eec494ef67256ecf8d726b627bc854a094a94de93694beb5ab46f60b6226c1f634a151bbba7de96b241aee6696c4ffc857de8bc1ffb8a77d44a459306c8209ed263c5e8262b739bd0a16926125c0dccf5e942ed0810a21b64cd4f0d4ab9cfac70765c9e7a1e034babafd56088d354f9b2e384e029ea86fe207f08a5325f30e3ca97f]),(0,[0x4faa5ce61b4e1b00eaf3c6c18bf0b48cc43ebedb1a2ed76fd1a3c39c77ca83ddb7fabd52299c683cd1225a18cc20f7cf6880520bc120a3e912ed76ab281d815af91c4f0fc4e43c3edd8a9a0f93b47bf])],
[(0,[0x1876ad0abd2423f7c2a7eab41901607e499c0af3ef870384d217ee4a23d29a9d3651e561f3cc5d6a4bbb1eeba1318e0b9fb59bab901ba7ac214e35d7d45e4979d6cb1b425a22c985453f3aba359086bf86e5c59b8ba7c150f09e4828eecf8ef098c59f820d671fc5680f0ad51787d267d142f68da0be494aa1433a7cfaacc709793721908902b43786049267493898dfd5f0d6497adf43aa31b710e5d286bed3c57a53182bd73850a3f58ca3549bf59647147f5bf4008611d95168f58c262514625a212a3ef177a715b3a4dc643f36cc8a4b1aad450f20f736c29bcb409d1669f40f307ecd6f60882920c2819310cc519fa58ce3be492d3a4bbaf9195fa43565a7778139b46e6e898ff19bc8e9e045e1d5e950bdb91544a22f3aa3d2985ba667f5f787501c191c1c6118c2103f]),(0,[0x1e2168c4984173bbbdd08bb1844cb7da0568210a52412a93c4d4fe44c00f908430de4c21a560e186454db875b71b3387b27fd4aa7336befd5eecd3707d61514e153da852e9485aeda90dedaca3a368c5b4235861be7f2d3f0b3237f4573651b5e937d6a54fbd2b17d01341adfd4b88436f8c95c401252f1d870b38fc4469c51c3aeff4799ab0048245ed59d1aac9e83afea1d7fb1029310610a4f72ce874db1747042ad45e5cc5c40ba51a741cd4004a83498710667531eb91fbc10d362d35eaafe3dc6864766e5f7e7b5d34a4f5e1525a31c284182120dfc721fd04be6d1c9373f]),(0,[0x6d1cbc4d8aaa629ec3633d950cde8695b3ffa52e002ea43ede5a223da175ab6201db8fa975c73723938a84a00c6b9c8765e98f0952b0a9f49aca94932ceb0ccfce367951061dca6adae5a1e76694945a2997d2dea59146bab920cac7035f9ccd564b9535c0197ad71229990e9247eedc08b085ef43100a3b15027e78517c6aef7e740ca2d5d57cd714989cda3a71b45ad35b0ec48fb52e5f7ee69d35e7faaf627f2c880c70ce56cdbb13b269490afb7576e6953f920c3bd6dfe5efe48aa3253feac13cec3a46a9a55de5a78c7409a62b4ce2023cc59d5ace2fce84f01361978031f8053fb7f168cfc93edf84ecfff143dfc526314e1ab12e340a391733f095c31bf081fc963e026350d15f9a170de60f7c901b53e997398c256808f940340b899b094b6d997e2989d5fd744766aae7f]),(0,[0x17b3379466fdc41b982d749fe5df6b905db3cbd8ca4da506fe932ee8302b4bcc517d4244850ffba2bb993aa1a759ec2d15175b5afe8995353b6394fa396e824d1488cc9ce0c56545d45cbcb0c769d8cd0761fb9772a6878b043d98394c9ec66378d8cb9c4665a335d69b9f25c9653c8a3d609dec330de8b523510343d365cedcd57373efd4a4bfccc2208f57e00beafed63ecfa10899fef44f1a1bd59c9ea075f756750f3ffd06a3313fe4fb96b9e60eb0d3f]),(0,[0x41c32a4de695fcec1b6d43c5d2846d56739c64a93ca82e7f8a591682865599dae2b1044d207dcdc0f646993b601c4f969a4244228e1103400c1636c6d52d081998f0b3e332727775167255cf32f920366ac73c919231ed7f502d5eae03d819c83ecd8062d827aadc6291a46c9393802eb27cafff12d734dcc8132721a4986c4f9e7d274f9d6bdde4a3f08f726530fe57e2c525c8562282b09ab371beba4dbfcf3b55d8f8b23ab69bf328982930480c1b7d2500b3153165b6e7f]),(0,[0x3546909574f29ebd148cae9d32f0686c594b393bfa4d38c4dec67208d3ad7c0c56708f5b3814e5b05b7016d9fc32ed612fa5e9012c10b57d4725c77d5bbb2e25a45c6cd2ce0bf08a73a48ee365e3297916b18c5332a8dcf925d8025c0b4141f2ff649934c62a25a92c896a1fdd55f2478ae7f]),(0,[0xa0a9b7013dbb01c2b1af818a0e389577713d14a597ee2457805f15ac688494ca8ba0db3d4d1a48f777dc571dc0a5d3e7cd829a78aa60239972987bac5beb1fcff25110902a0b61151353e6b4b6b4a5dbc8b77f89cf467b9ffa47635bc69ceba166d04e96ea88f5cfdc1bd0b993f6d56aa6ec11f6d3e13d2bb55bc855a381511df26724e03fd6b27d50cc3135359e758d8e364010af397a8479cc189f8540c3b5a1f0c8b366ddfba84a26bca1e86e748bcf624e61f]),(0,[0xa229bddadb088035832095d2609fc293cf9e1b78ba198f9b4bcc362e7b03f446260509b4c6bbfcb18df32b38a5c8b1c8ec47c26c70c8f0dd2dd2eaf4a40ec05353e5bdd51db3fe6f7cd82e69a4fa0f14d05fb094288a3e952f3a110681d5c77869379a9a2f79145732333be57f6a0ff5c1828e9908e62e613f26866db783aedbb65787e566f409ed44d39de8a872a2008bee5ed1d783e9e4d14f769d920c961212610c4bd258a0c76b66f92621f3e2c0f]),(0,[0x20f338027b5f6013bdf6ed2023db771ea1ddaa500bfa1c0b7137cd14c476007ebe2d243f9fae5b6eb92f28b73cfb728acec88fc5f3ad2410ba773]),(0,[0x98ef6d48f9f60634cb599cb20a22c43d7a170561fb75dff92e13d9b2d29c604d3e8a581cc40a73625fb736bf71b33a21d617039e5b6d10afd69766f979aaac9e18ca874227183e90688d0b1cec792bd68fc8b8eceb06bb4b04d508197cf9036022395288ea274d6d2bf4fdf79448b96ae0ed005c34cd2da921327aead57e5fa21ea3443c4e74198e835c3511e075aa02686301bd3f24e7f95f7a2a2f0fc57e002e3d60e274e073daed7ef080996d942d2aea95c0e277743dd727129d422cdc1f7b825f694f4e59680cb02cef7adb230c56ca3fe3b7736563f8fb03164df89f5fea20fd02a7e700541ffb44b156166424260f79570f6f233058ec2c90d27fab52a8d56d91a29f0c507e78024150587adeea5903b4b0d07a07836ff0eafad0133740b83aac1513586203f8d4c415c9b47ab2f1d64980a235524330c90299f2e77ffcdb77a55c400da6fbbd8695b0ea70faa136db129b492ddeabb3caf1b9f]),(0,[0x55913f6b912a3c5d7601d24e3cce74688172185806210bff291eb3d0acded4ddf7c9e2f78cee4ae79dc439d17d845f9ec88ca58900116de49e711058367c1b5b3fb2d4030f6a2883d00a7ce1a8a4f21fd6b4912d50a6de09e84719ea916789c58d61c449307e6cd022762f5a19de33e7440b0eb27da0ee3bcd2c25dcb453068a6114223eccd8ab4f2950ca3787f44f2a13fecddac38d2156a783a5df7797611b8198eb75384e9a8ee51dbecfb40853bc8f27748acf8c9cb051e90db2e45c6629e265f73eefacb01810ad3c2b67ce15e6052dff5853b3f3b83dbac55fd0d0eafaa3ca1d1d3dddde61c061de0a8a63ff7a67a9b3ccd816c469f7323d5436314ff53c2d7666476e8f1822479932ce9c5a1e157d642d644e56a9bbb1e753da7c5b3c4c261f6c454f5aec9532ecfa60a8b9bfdfe15f7c63c7c530261817ff3fa3f155fdb5533f]),(0,[0x55e026f6c6f0c7a6c383d75de9a195798158996809f209f0d05e2ac98fe5509a777555501238e5f2b3bc50e5d68a94967850e6edffbada96e03291ed4a19b5135006d72aa7f87de5ccd7bf2909e417dbd205b48e94aaf831c3be7a446e14a64b482e07632ebbf7cd6ff15f4ca11978bb5245e3013165b6e7f]),(2,[0x1b430e0fabe81903ec5fd646f83f9049a7fbfd89be953664086c34b0e137f4ca1d0ad566c387daf47238990d51771f20a654262ff547ff5b77b7a31218dcd41dd9e09fea275f0d1b54fd12a22f940e01985b31f0f99e9871942411e328a7e8ee36dd311333f0d993e7248bd1b420359834889f0a012811bb9ab2b8f61d21673057f5e49b44eefa88149671a7e36781adaaae0b2c78714e512778c3fc1925e74858ab006bbf2f730e8f405b1f5b7ba98d177763ef9c9fecc03eb6e79ed4c38ee0ea37d9b3a6f6f15f03f8f2e777854ea5422e96fcd3f6ba3711399407184a14a2fb572b820493785859e3c6027df55e8f7482e781463ca342556c15b446608c923589c079826a5a758e20c9365430b49cba35bc65a784c22305d2b596bb809ceb9b63be1fb537eb11b8463e3844dc2f5ccbb06f63fe29d02a2beb0d628ff3b61744daa2be2172fe5a980fb973b036a2fa3c2262f10da49179bf546936b89b90ccc9cda4211733aebe44ca8e7c3b309050273d7b7f82b6d97f3094fe8b9e1e6fe34e0244cddd3ab827e48baa3b8d3f6f0fdd68a2b366110b5d38e69a7bcc1a842c855db5d5afee9e0f71623c31cce821ffe4358ff488a0db308ee42dcc132241406bbd16503edb4f8939392a2b1dae64fe56226073539b28e33bd34eff4921160b4b458456af9d4fff127e5b8e5c0b3d3160fcadd7ec6aa4cae5f13345358f10873f63f7a180ccbd0573a832f93c67b4e5a58a7c50350ca99afd6a20f988156939c4b7ece83022f6ab082781fdb6a98292dc6b594491bcef7f37122a97980e95e527e5a8e8223450245e53372c7ce4e690fabdf448872aab212b2fef96b1b32ace451a8c61e2094a68d78c23d12e66dc6194e3834f321a041b3851c020c553b9c1b619ec1ea99cd3af6393378c5852c7abf023e6c2b360e143b8a2ea8383dd23fb256e28677894d8593006b09c87f9bac9836dcc350361ec9fb28c9125e934d7c15dfc6ebaf8ab9cf26bade71da9e316b683013fdf4f8670635a5471170bbb0e808ef883be6249a611f166550e083b12bfddc7d384ec47733f9694d8a0bcf318d0dc3f60f23633a1a6f3dfda94db6eda4c4a78ce75d78af461e8dfc8190badc33f,0x74863e4540f84f1e11298426f1580fa181ec8f9b1ff324202bfeb90796133225004413d670b321919846d0de77e347ee61f898eccbd8a6f3a00b8e425cfd7890aaf3faaa8d4e10b9ef781125cd70d0cd272ed018768aaa37683c7748036adb98c6bafb2f25fe68b82b8f807b21516b95bd5a200448b4a20ed1e55bc56cb6d5be7c712d954e6794abb95b70ceef9871e19a6b01c3de97e3a84724f3ae6dd4428b835104e9105ec18d1d61158713d7b5c8b8cd2297a6d5f468f7a04b6a0068e631f28da802d100d2bd5794468c954bcdec363a8f3f7a35a6a850bd43fddd4a97cdd71c98b766777bdf4d9f4ff91770c8c0b17e4df854a71b571df905673ed6d742656622fc7b157b1e5748ccd7aa87f9179a6d55d0da4033b91392ced3bc0c03e199a5798ebb6cae23c3f98b09e41c549014a2d4a8b569fd35b698c3fd6b9b1f24cc6e17c15d52a4a745b1ffb2286e6175887be587f4bd2a11589793a75ab677e22a4bed6f00cc92a941a8fc7fbe5d8b92735e4b388700378de0319a0d9ac1d9c4fa9bea5db0b19e8d2ff3dafe7ae527fe6a60f5d4f0e8fd14bab3a08d9521e3b059c2bb1a6da58d751a347e48b32cfdd7d04ab82271bac34fa1b2b8d73677780ef33c43ee5dda833e542d041950241f7d78a75745afa5e3484f08f90192c841098f7d547f5569e55480f3ec408e34d66eb1bb5d8c0cc1292cb657010e70b0407bf67893c6897af6d9b3a7aa6e501b04deb86dbc6af84a0e90287b47ffdafcb004e5622e35df5e576ce38598fb65737e275a29b0e64586f6dbbfd01a290b96f49ef5d4eac78fa26c53f1fec4e13cb8d7846d23dc8c41c1d24a8c4cbab50f98c4b664a446c97c98fae997b2d77443cd756fa6bd23136a84aca0008026b1e70cd93e31df9daa04c96a1d19320f1db831490d47722b44f3b5accc17827b21e5a5e6679356ff3a0abfcd92456fdf262315d31a2dc9f987890f1e662048aaf8b359b28991e1efa0f72251f,0x1e01952feeb4583e2f01bf5646784afbbeac53a901b1a8cfae569ae16df3a5f7efa8c4826a9170ffff7709285e8d664eb5f935d01576ab8721690ee6f295ec5dcc3a476484ceb4a289eabcc130bcbeff135eec7d9f7f98041d48321d424ddf9631c55f66373174f6e4805a0e84ed6fe1d04436492399a13d97b75f9d755efd9dfd22ee6df8f38fc84f6c575569695e8efd181f6c13ebe82ee8cc2bfd2b81ac3716000cf67fd52145b5eb59733e38c6dd3108df8307c7785169eaa9389c523a31a8d5cb5c09511fa524ee769ede8737a46a6fe12236885ac2cfd9c13578093e01a7dfc48cdbb2865d183b45261b04f36eb47020fe98260ed5f9bf63c4c5e2a88487d663cbb2fd9e82c580ea7810cbf58d3f11d5004bf0bc9b259300454ea9ceed0dba9e350f56e5917861ba63b987fcf0c3185f2ac8aa1800485fabcd123e503999d2dccf4a0a125e76214990e1e19800a2eb883d84b028b31767878a5e4236f58bd35580d02f0f6b9febb1e93fecbcee7a4c752e7cacc41291d9fff7409a053d18f9dffde36bc3a2e3ddb21dcd463351d56313e2ec3bbc77c63375b00f278146ba4099887d13e399e2ab1fe9f7375a5ad2cb3453295799097795972ec771940a3f87fa67a1e27b3757afe72ee525a44c114635f9c94585ac403aaee93c2946c67b677d7f7a6962999ef51c1280a15a22a743e50815585456bc5319f6cb90dcfd4f14380e096a7cb1f334ce8d66af55d77a399d7ddbdb4133c4510f29f885590fee5a10bab05063939367bca68ee571ce1335825d6507f15d10063023695777e7aa5925f921b6fe591b992688f412df72111e62c34d05564bcc1f1cce431fbc5a8c205d766bc87e3065bdc0d215496fe97ba3ff96b5fb4a054bc0d3b28879ccb164e2bdf2ad357f0b42d1f147913dc166ad4e0679ad1ab821d50a8bba66765a0939b10277df64a3787f848a8593da20942553677da529184302c3dc2f5ca685de4be119bba07aa558a69c5ff,0x4e33f136c8c30bf78f554f2a12bc5ee2d5c664c1390c1de69c45f61edb937b3a731701f6934577042e9b79a2e59e3d241b3b09d64bd6c4eb7516a82cea78b51480f34b05163d70bfa6e353e21f625dd095140e8d7561ae053a5c86bcd112e2e8af3fff364c2844e5c077d7fbd6a93c3b4f0bc99b3dbd560bd0d5ece88ca378059e3412f0c4d2fe3116e29d4008ac4985e5f0d6cbf9d13c02a35303b9c78ca9c68ad009b4f147ab40930059c51f7b9bc1fd5b614cf3401bbd38777ed9e32f08f7230873c143faf59a9d47f748ffa8d8ce5e3ccc8d52fe03436467163f4abb2ee687da7403a38c40d4a61ea3bdaace6785963a60a066c8489e72ca7f200d49bf383f513152a35afdac116a4e5d25345175606acc0453dc1674cb588bc6bf1ec724ef1212dbd5489116fd5321b81859dc5d4663d9b8a15a181120b0aaf459280bbe6202613873dbd663c00f72d3785c217a7c7a4812c67b8735c21d77fae05a0bb3b1e986e07564278eef3c85de85ca94c945a0e03595c154dfcfa93526f46ed4931cb361d8dc70b6ee5418e74c9f7de81389330228e162c5966c90d153f9fe4d7f61049b208114e84c17ea902c3a04de397ff07fab5a2a2bff9ab082b6d42ae857c3ef342c3f635a4016b9c24e9c609ccc1003398845ee98d00638941cce52e1dff2303bf77c6bd8cad553527befd98d4efa8eef3eb2131d0fedfab8e917edf3a2988fb3b65f54c609e75c41923c139c8bf94748c60da2345daca3df153606e6a567fffb9f]),(0,[0x120d9d981b4842bb0257da68bfbb9da0826eaa6cd5390a173811ebda2f3383350882cd35064700a29429bbe215da4b7c2e42fea385e9404d0fc901db4fca9e694d082eb9050c390602a0d78ba9711e26a247c1bc35e9d10b996ece42e1f7ad5cb73604f7f46e9612f18c095cb1109071f272b88cc4d893bb9b542880b32eba84122275e1f82793ebb5da605d04d22fbff6b99ec8a56bdb4143a7f2dde07c0105d99debdd433cf24b3e8e70dad115278d4475c7a393841297714b3ff3d5cae7a39714fde896cc34dd04d86940cce5fbbbc67e2ba1983204cb4921a3c6cd3ec51b021ee54f44faef8de71abcbc448fcc4e87edd5328295f7e1fc3bf50860447fa2b97c7c784e1ad0653b6e8835d70372390308255e57069085176bc44aaf3522bb5f460df10fa8f08b9b505b2c3655f43b970975b24deb909549d5d2cc8b0b21e8e0fc7303436d12cee6387c1ff99c93a1f71de33b983994d312d5638017833d59fc5259d961131503610f1edfec84f4845b61c9dcd05737db01548f08a6d83953bebfa220b098ae0aeb8ff5e10be46ee7b2868f551d9812d94c301cd6b5a41a9e07a5e8c473fb9d548bec4732d7642036e8cae0c6f170202adf52fd7b0a787c9325a43934f399e9381a96e7bc4f1e95d150d703d40c05f86ab2d48c45a9440748b17e12cca919c4f65bac08264c1fba7e543a1ce3bcc9fefa13af53ad0846678e0722cc16259e7871e6e98894fa16e31b49461f75e63f]),(0,[0xdb587f22f13d77d41362248e5c656165a1a5d73056e4ba7ff16a4b74c42fa153fd99c7cb7110f2c52150cf1d3d5174c801f02e15f640a9aa768eb])],
[(0,[0x5ea03b6b239a78ca3ea60528756fd4e0063ff852a698501f7f128be65058e29c0c566612d53c95e23939ec5465accea88fb5fb23c2f9cc10794dc72d63eee45028a59b4471b68ad24ad24ed577aec28c37d2576c7d2c189fa66842335a553d941a18af689064c00af800dfcb91aa3cb3cf0fcd696f0abfc49ede908aa2d4731fff9f63776699c2df04533a5bf6b9fd015a4ffe1863caae12979194ce27b76b0bf74b1bc1ba24b6fbbcb4e03fac1f9daa4b16ff03c8c6094c9adc154e08fdc561d2bc4e925f39bdb7fe3accef4fa677e872aaee5a3c1efe376a0f62a0dc81270e430884195dd582dbb1443205fddc4de99258a9418e8db8a908f87f4a1de7cd5f399ccf610054ddf33666f2cbc47e0f78975c86cde756c15c338b7c5f]),(0,[0xc854fa482c2734f444af475fbd266b2a806d0f42a7a8ec4a31a8792e5ad4adf68b219d5712ac605252bf172c840ad65f01675b431e0607b8509ed58e42b53f97c9bd26795207615d72b94db883a6a48176bd4c7133baaf4396c9001c45a2117d8b88ad83b0e4cc64812c93a0807ff77da75c90420fc1db79edd418e1f27ba3c13fcc84d6e79cd97a3cb047ed0809fc5a917ae1d25b426468bc7913d9008ce6d559fbc73696ab46bd58db221f3195e1b3fec8bd1c6785d8c89796c9bf5e708eb888f59c79cbea6b26b84a2d19584d9073ba40c3a197c651a33ae585e9277465b2bf18efc4047971837005eb244d8acbe0b4e1cebbf23f93762678efddf844c4a8e02fccabe93a614c772aec784707b5bd2541fa342b65b9a07e7f824e636145643404b827c56b13cefd1d0a7a1b8c1d06167e4f49973aa761b7d9ca73ff3a73509824abc843a59bde935ab8f6f06304b878a7ae0959d2846a31c2bbed8fda9cbe48f0839d295a9533fcbffc5edd316e45ac2dc38d4ab7875bad243eccb4d85780563fb7c04cf04f53d8199f13a669e66315647885f70a7d22c69ff29a7ab14fa709bd08706a5909bd591340039486c290f20b56f205c74b968a8d8419be3bd0b573b83d4fedd0fbe8f18f57f8a3b5327682cda61bc081ae78e31404288dbc162636476fc39f053535ef4803542f88b1214c4770c03bd323e6edac1373c15b8db5645a6ca8afe5d40c2f237767a84f4734d4ee707eaf1347d874aa4ec4ee0d73cb3f3b40f9aec98962bb65600b418460848434dd0c0576a2592f629dea3dffbb81247fbc9da1ae6bf5b5bcb75bb30784aeabffe9dc553f0cf4076a5319e26ff70f510a54726fa6b41c992f94ac027c75f90cc8cc686073b0bd44db834ab515a08c213c00851caf6bb735cfde6d48331d348a7b3888b02db8be3a0ad7208d2206a27eb78d8511e8c0ea4783f56f5da10388e5402b76ff828bee122bf]),(0,[0x1095f0e2f7e980c8a81e3225fc867b4bce5f2962776dba282ac5e52cca93f6d96db1496189f98a48c4a1b2d464e678587056e94fed741ecd826e884149e1713b9e6f0c432d04fad8de59f4e5e19789a15c76c6717c05107a7aac71bf0a6e98032c07839ca07f1992aba5f09bb087c5de242dbd9f81c471cc9058706be9c397c6217649316798ba77c1557473153486d0d461042073e2be2f61f538383153a3494edac75833b9e69167d48c42fc1f0b18f095a6e8cd7f58d9047a8da428577f83f90b6711e28471176cdf9a411649af3ea757b9281376b05d7622f80b1a818e406b7c537a79bb4aa4c16d0fd4d460210e4ebcdf61976ed3304408ec0589c915e313b22c2276a01ba7d931d8cf584597956341c5c05577c06f63a0b457059a13c22f4ae56a6cfcf455bafd5e1467b23c4683347b190975aa6a1d3e697694a1f6baf36c20c54cede99e7a392d732556314bd08cee7a4ced8c8d04086b30f2ec83a8fda70ba6a92fa6c4a9022b56ea2edcacb82d20d2ba1f33b50278ba6e682f17f]),(0,[0xb6d3f214f5acd106a7072c2008f04fa9e79a4a00cd82ea86a2d1f2922ce5f806468127836d4414a63313125473a7db155eddc7baa030bd5d6c00266d8ac7c565e47ae205bc6e7721e8aa1db0c27dbc8ebb2f2609c2f7bc0aa5c59925473eba0d05890962facec71095bc40a146f69a1b2af7633c9fc68645fbd3a92963968e0587668be58179480325dd15c38dcf023aa460ccd96b9a7642acb5aba48616eeff6aa7253f23b5fbd7b57b0a80a0d832e5e597ae78bb39067ab71c01a18dd2cee01d521227df319f724ac7d59620c322f820c169869b]),(0,[0x695c00f752ab34e2e30424dd8edeb0c5f30dc57d92bcb2eadbcf6004c79e3eab9f8fb1130fac9eeb8b580b9b652a0b9b9567140969a31f68a1b1e63b9f15a2150165ab74ed4f801cdece6c1ffe25c5fba8cad72e36bcfdd5b34c51eff7d2d7c15fb3e00a1d3f769f8459ec3051aea526c42f4e21737e689175f036b2465fc7ae4c5e5280550ad69a9ac23de821290fa233ed3e474d6cb40dbf52102a3586ae7afe761d2d69b2f64e84ac62388d3b607fb3b4a3c06d6a4e212a382f3bc11d821a1e90a649cfcb1c8c1f7c92abb6756fa2ae147c066e9f1a55b149532dae8f19a59cd55df1b8e29477aeaafa3c87f646919e882a4f442bf1c2bb807abf94024549376a9faaea6affd76ee873cf126050e5bd49102870820f27fb78a2ae85728b330b]),(0,[0x129462641b50baf9448a4454cc0fc8b5224a43e88847c345e1e481f518e17e04deda6cbf00b09b030c12830b6568137b9cbeffe7d6a467b7e00d5667845cbe32454d8f3ec2e6f6f0e17332fe5473bfce76d8138f5d66b5da74deead612b6ff32014498fa19fdfb395be6eb1578dd80a832b0832d683d176dfdab78e8b987ddb5cd18e86223f01f4b4e423d970664f711129ec5043abd45a71e1c7412f]),(0,[0x4fb8ec60cafabcd38d456727274078ed96ae1fdc30eab81594ca9a91daacee5f140c7301de8edd66201808ab289bd4ffb5d29178a2c9ebcf8bad080ce8bb2cdbe45ae502056a67836800a44a86c2392e756338c95bcee409c36b5aa166d9a0c8f85430812f]),(0,[0x16a26cb72fe9325497de6823ead7ccea3a530fe8df60141f8fe85998370288cacbb0a4f7f02e126264bfa8fc1d8164d04670121987547bd027305f35ca33b7130485ab0b66c7f327682f0284ba5bb37fc0eb9ec55a9c976a7731981900a7542f699420b06dea7a32331939889fe9d87c6b68f5391c7561b076e84d783079d7bc4f9ee0f2d914b19d0e1cd135cb3bbe4e9732d6c59b0c7b057d21613c9fd22abe42aa261fc7e43aa0f172ab560fcbc50ff3b39f8eb76c43070ef]),(0,[0xd9b21bec2d01b5a46dcda384c8f5c789577c34ebbecc64c6f12245627b57d7b47477ce123cc45f0a98a011e076a83ac4d6d87009e1808b663d357a2ec64533a33bcb91ad1a3a3899ae69d3eb782772cc925ad9e24a57346866f32d100eea25132498597aca323b80a955c7cf26413db36a4954102b1509d9c55962e21d36fd01c8e7a4498ba220317d3470c7d17b65bfd640e545d6b8d5d8d74995fb619ceb70fa1717e1499211cd6d2531c9df492b40153a103b72ac7b9a5eb4210a95aadacf2fe8c45eb2b827f0f2537649fbe61cd22284e79b5788a3892bf612e0cfae7f0ae851cb22e2a6d94916e48dc58ffffc7c4c706dbdd3fad73969ee77451aa1cf90b006434fe7248af877f200cc9a508b239d2e45749861f7fbb60a6fda74c63bf03b22cb9c7dae274be0849829f9005f4fce7f6329858e120924860ce3f6247e049442bac463c6e66fbd34e24e7f73d6f627232a37b5f]),(0,[0xa53aa85c8ab931fb292e74aed1d7adfea6638d38a5263fd5a1ddea1eca9a90098b1d50c7cdaafdc9496e8663f4b8891ec93ee55eaa1a4c92431545e8aed88485691e8e9d4bcdd7f8f5b4cc44d871d4bc26806121b746199c04ecbbdde17bd5b3416e5ea0cbe53608e770ea3d9ba4e2e10e822a3d9960c6a0e7a44d5ed462be29d196052a659f2e8995a95b695610016a9d8b434e04730783ed1867f5f])],
[(0,[0x77559ff516fc1b94fb66b7b36ededb38ecd34939a2d31a81af69583e0b1bee1c7cc8a8e5f1f4a18ad8a22cfd47802e692deebc22aaf6bb5ec3685e16632fbff7315c6a9ecb031095aa16e8c1f8a1de6496cd0bdc42ff70d0308acf6f9ebe38309cf7f3538cb0898b4bb8b7cb54212c8543bcecf5ecac709c32799e7fdd05fa8d09200c32ecf4463879e39432d6de9afe737f09cce135efed043131933c8121341b4855a8865222a6695253c1e5715676a7431b647dbf6e8f1f047688b70cd9d83f0dd9cd1bb63e4304613bf7f556c7a2e6c1701ddd6298599aa929eef63d9bbd81895d433c350f0edc912729fbcaa9f2eac397687df74b]),(0,[0x781b49238026a6529d643af52bf0cbcee8c44974d577c45742ab969d4ae45314e16f9a70efb1603f946373e9a9e183cc4d00470c4a21dbe94a7d457b6acbb61b95d5cf7aa3a0d10d393cd023a7989e7090ef146ad486d6289d033536777ea6a0fdcc68ad8fba0d768a9dd7fec8331d2a1218e392d22ef848c58e84429746f5933ecfde606c566c4d3fa0ee8efeeac540eec85a160225034dbbeb6a86b21e0d53d3ca2e4e0934b37f8a4cc0fd36b47a181034f683365234641cacd7fd7165c803612dd4234905ef51bf09eb107c1b36b51401b9c7297617951afffea1f49cd083891ff3abc99d4d712412b4c9eb65a4ea0a861443dffdd178b9e0359edaec09e0f8571f9653982bd98edd4d080bf00bbd987a1a8621a183bf6d1f19345ba212cf5f931ca08ac806b22492e0d769bc1e306e3105e56d99c9b4fcb262a89f63a0be2e5771b39fe86a2a4328fc8a624de32f179d060bfbbdf1d94e0d03dd3d61ec9d00597833f7e8cb68d807c98c31f93ae5f5ad630c9db8bf9640b0e55af202e3adc7246edd15ff72abe23f226ce8cda10e7f7fd4c3ae1a6e751f69a343247e8efcfd69a73f026ca43429c778ed60e89c7b294daa39ae9acb1a5976c69f970cd916b42ce3d81d98b491c209b95628c1b3774183758b1c0f193755dde202e28d8873c1cc5a3ee2b827405b09d242475eea07fb81db991a589652bd2853ff603332fb939b8c111e4c731511733ef18cd791a4cc4d446d40454666ffe5119fbde3b38a325cc123980d86352cabe360e2163ec06a2f6c881fb90d54c326dd64f05e8e722ab1a6c53b162b08a87aeb542e616092727a1a36aa00cd6408e3fd1f36f2e4133b37036fd7eed54f9b635da1bea45d251617bdd57dda2ca03a3c93c6e7ee1bceafcc4b6bc7e9bc33e4d47e9506ad4f0ed19155ad173d3f06a998e42b8246d8e1f32abd011660e145e4b05ac311bf8c001bb50836f594ca0f2c4bfff914b6209503c69d761059570108dc30c625dab33fc3ff8332495316d415738bd5de3a5cf64d496237d34eb29ef5b9ef580509c5d1b131b622ec43c47033f824e7fd95a9449f]),(0,[0x7fa63f875b6cff8dace3fe6e6cb4eb30a8ec035687c3c83bc2257d927beb8c949ce9befd5b281c1ff8c661fd9b152d6b42784028f3f65d66bd30335b2257671c99aab86fade7439c33d3f784d26a3d873322fa09de43e01ffb2a8e1cee5729adfd58f9bdbf0c26529bf744e067528c1f3e3c3dcaf409df288431e1a18f909d3c82a626c35fe378776f294198a51bdd7955aff8ef219f89065f084fd1505b3625672221a29e6b5ee205b27e15675a3d57f94ae944f4f6fa4b088bc55a5164c88edc325afb41b56a5542eff64088d4e783564e1ae46e3c22ddea3a12a0dc995db1aba188cf330498ddb1575489cbf044983a3bf588a37b67c7228e75c9a2b6ea09fc4cd51cae461b01f5d19e54fb7a59e150b35e6b6718cb98d7796c55329b878da86f257fba9968bdf4b45e08f853f46d9b54cb39078caad22bc8ef44578f248ba565dc2f40f])]]⟩

def geA : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 3), (0, 4), (1, 4), (2, 4), (0, 5), (1, 5), (2, 5), (3, 5), (0, 6), (1, 6), (2, 6), (4, 6), (5, 6)]
theorem geOKA : edgesOK 8757838336 7 geA = true := by decide +kernel

abbrev PA (i : ℕ) : Prop := unitAt 7 13 geA certA i = true
theorem lenA : (units certA 13).length = 71 := by decide +kernel



def certB : Cert := ⟨[
  [(0, 0)],
  [(0, 0)],
  [(1, 6)],
  [(6, 0xe4)],
  [(0x33, 0x6996), (0x38, 0x7888)],
  [(0x313, 0xc94526), (0x3c0, 0xf84210), (0x1f8, 0x73e318)],
  [(0x7c00, 0x7e0820820), (0x3b41, 0x38dc30852), (0x3b8b, 0x38ec71c4e), (0x3fc0, 0x3cfc30c30)],
  [(0x1f8000, 0xfe0408102040), (0xffc00, 0x7cfe0c183060), (0xf7401, 0x78ee0c1820a2), (0x7da40, 0x3cb29a183050), (0xe7093, 0x70e62c584c86), (0x7bfc0, 0x3c78fe1c3870)],
  [(0x3fe0c00, 0x1f3c43c0c0c0a0a0), (0x7ff8000, 0x3f3fc0c0c0c0c0c0), (0x3effc00, 0x1f1f1fe0e0e0e0e0), (0x3cf7401, 0x1e1e1de0e0e0c122), (0x7de8001, 0x3e3dc0c0c0c08142), (0x373e120, 0x1b2758a4a458c0c0), (0x3cf784b, 0x1e1e1ee1e1e1e11e), (0x79e088b, 0x3c3cc2c2c1c1310e), (0x395508b, 0x1c2a54a2c1a1510e)],
  [(0x1fc6e7000, 0x1f31a713960b05830180), (0x3f7ff8000, 0x3f1f8ff81c0e070381c0), (0x1f3effc00, 0x1f0f87c3fe0f0783c1e0), (0x3e7de8001, 0x3e1f0f781c0e07030242), (0x1e3cef401, 0x1e0f0743be0f07830262), (0x3c6dc8013, 0x3c1b0e781c0a16051246), (0x3e7c78440, 0x3e1f03f0381e07038070), (0x3c79e0893, 0x3c1e0f385c2e17047206), (0xf79e0cc0, 0xf1e0f186c3e07026130), (0xf39514c0, 0xf0e0a88a83e0682a130)],
  [(0x73731e63300, 0x1cc7303f0cc330c3c0f0e0380), (0x3f3f7ff8000, 0xfc3f0fc3ff03c0f03c0f03c0), (0x3e3e7be8001, 0xf83e0f43df03c0f03c0c04c2), (0x3e3e7de8001, 0xf83e0f83df03c0f03c0e0442), (0x1310ee46b301, 0x4c60e1c88da328c5c17060642), (0x7676ec4220b, 0x1d8761db88e23881c781e040e), (0x3bc771c1120, 0xecc74e138b12c4b1138c0300), (0x1b27b336120, 0x6c27164a6562a4a9158d0380), (0x3a3673a8021, 0xe8360e435f03c0a1148c04c2), (0x1162975a8021, 0x45a290e835702c061248a0542), (0x3e3e7df044b, 0xf83e0f83ef07c1f07c1f043e), (0x1e78f03184b, 0x78781e18661b81e06619841e), (0x12418d0a088b, 0x492181a094a0942606410c40e)],
  [(0x7e3f3f7ff8000, 0xfc1f83f07e0ffe07c0f81f03e07c0), (0x1f2916d4ad200, 0x3c94a160d42554a168d21582c0640), (0x7801a2652ac021, 0xf020d426853054c8260508521808c2), (0x785aaca52084b, 0xf02d0ac2a4a92a1681e035055081e), (0xf87c7cf810893, 0x1f03e07c0f9e0bc1782f05e043c806), (0xf87c7cf808495, 0x1f03e07c0f9e07c0f82f05e080e862), (0x1d8ecec0618fc0, 0x3b0760ece07c0f8180fe21c40780f0)],
  [(0x334a42cd4544404b, 0x6625242c0d412ad08a905212c1b01c8101e), (0x3f0fc7e7efc0844b, 0x7e07e07e07e07ef81f81f81f81f81f8107e)],
  []],
 [[(0,[0x1])],
[(0,[0x3])],
[(0,[0x827])],
[(0,[0x46e37f])],
[(0,[0x91eb62e68c02b38068bf]),(0,[0xfd1857cbf])],
[(0,[0x14babb5d885ac5ef7d77353f]),(0,[0x1fa3fffc125b53f]),(0,[0xe937fa53a797cf2d40caf8fb3a9827a1c974faecc891f48ef53f])],
[(0,[0xda060fffffffffc98d05027f]),(0,[0x2828b6f6023796f4917d93fb32e5027f]),(0,[0xe98ff7007d4e75e5ef286bb132c0f95bbec53cb34af4fa1c6e6345afc855d8df515049ea9ab3a12750154650e985ac9628b7e02260391e6ee5aa1ece9d26364d36d9df314ab9c58b2c85ef3d399b1c8c3bbe1027f]),(0,[0x16611c6b0ce4069f691acf753050f2f262d911b0c27169cc8e9186f381a11c13e1d39a43d9810e53f4266351e8bd45b033befa366621248d3326faf62eebd1a20b2c827f])],
[(0,[0x26099a381458ce3d47afd898bcb0a6a2159b8645e055b7ea1cb41c6c7f69d866c900019221da7a13d52dd60aa0c8536256144be37f]),(0,[0xeacdd51f6a136e4b4710341002067e93e7c8e00ae2adede143cc786cdc4d83075f3dcd319ceb4cf691a7562b1197244223a3330203431e98d1835a02569fafb96aa4f82d2831c5724569f861e5c438cc336151e212a0fd937027d11f368bdb2305706e85d2d623f967bae7173a84e523ba76a0f5902592135adf81487a1803979561cb4638d78ad4ee7d3a0157d53b4e669f8ccdf84ae42d189107c4a0c5a0aa5fa743503e37f]),(0,[0x19fac094294f0d4d159e7be72a71d0009887b5ffe3e37f]),(0,[0xfa65fba4602eeb25fb900d618235a0989ffe7d4166be37f]),(0,[0xb478d60feea29676cd806cd0018fad47f746284b9cfd1b3917e8520dbf]),(0,[0x6bb053a6ada408069b1efd1a435fedde13dc5ed8743677a99ecb83a6a5210026b1d95b647d9c5dd2bc46b6378a29d94fac53c4b5a06b01dfb3760f8d2245a93241671060e3da1530b56e1b190266e41dd5c0f97314de0ae6043f6620d445275aa7aee8043adca9c0a79ff6d8d63e2f54869a2c46f4284766a23e578c4f17b2d28920eb49cfbfb54a60fa0c761013da1eff871e4c4d7c98827da6b81b9bce5acc6a50e5b33126bbceec051d2f9679d44695cb4e3b1699389c5e680cef02cf08c0abb7d56c4dabef1de16e23adc2f7f7dd773bc913d9e23b14e58e141df6057e37f])],
[(0,[0x24039613cb84260e7d1dcf3bffd8d22fa9f52d402da33d34a20ee43d7e563ba8d8921d0cfc42252f4c99d4ab78741d93d528fe7d6069129f8ade7f]),(0,[0x5a57332af8874485b3410532c5b1977d7a1191af95762e7c68d4a1ea6060cf9b5a506098472d38fe3ac3deede4fff5ee03b670e3d1ff6b5adc8390370282861394b6a6bfc1fbae130a16d16da418830c322e3d4604e8b25b756987a8de50a49cc761bb0bd776f1f332c47a093b9c7a04c95af9422e6c459749cd69d6e313e3473b878fcc9d708c6bc1bfd809d0a54c37e33ba6c9122a87307a53ed226de7f]),(0,[0x11c017d9eb037d30f26ddab79b7008bc53e421f24bb3888d40e3fee5d35a90da211d79fbad861b9fd035d4dfcf492782b7a198b614756430ab224856d328b532b89679e89e35c53112747d2df3039b4e7f085c5d41c8a89ed4e7aeb149557701b0e510c3c2c2fd8af13d50272bd1bf32508b7753558fc520562486f3699e5c91718b76ba229c58f81189dc2ad3467ef6ed38dcfad3ea1940dd67d42a5214e4ec71e5b7bf6c5dcc1dce98b2c9163e4c8da1983a240cedcefba45689bd13561e2e7316056d8a979e44fb780ab0a77222eb8353a0dfa3aadf8d9750ef5d19181a0c720c449e2e60ce98ca206d8d3bd08049c8e8205e4d4d384a88201888ba9d03fa54200a61207a5c328c9ad6d2f8cf6636323a9d6d752a02c746a12d238191ca6d5a43b005ee998cd437797e6b397c3e429b1670949aa6ca4c0a3f5efb60b5cde1179006a02223bcb8eee696a834a39c72d89fa1fddf8cb232447b5af106109d9c71d5cd06845fa85b2472e03da429be7154aef12f6b6cf4d23270ae06ac450d526ad5174434526e260f1f06a1f07ba07848ceffb01626ca31b2e6396a1c8b31db028d117f36a6db797a8790b93960ec0e689fb4568feaa9e9110be2683130f809860697dcf428d2ec2ae57541f96a0f030962998fd88066c6031a3ce503f277b1bb78721c036bfda1cd54b262452a6495d4ba776f5a59ad7695af0332bf820791f0bb21591042391c26ade7f]),(0,[0x1a313d609fad787b671f0048b3946996bf78b8ff7a8b237ba957de48ad943824b43ad3fada53af4db95ba23a0aa919795e78fb67ab1f41555414fe8cde7f]),(0,[0x19c56ca6d429a184e3066537ed3093a945823ca40cc4dc7c8b5dfb6649dc81a535f8455d4918568283ba1d5237b0d2108ffb9874c4fa4bfd04bec71aa96d1c42f99d8cde7f]),(0,[0x2e1d97d8a1c27a5ea295d782a5ec843338486b8dc4b5e7a60802c223790e7d53517f4ae0f003e87f406466fa5084a0c870482eeb397a5e5ccde7f]),(0,[0x15cf757b5fb287f255ef1dd073912167bd6c00888e2958066fa60d604166eec8d9b767d28ad5a3e81e535de1b93f5c4f3b751ccf1555c6d9b93e5f618c2fc63c01b76dca71986271d00879492e6ab57bbf7a763307588778b73097361e4f82405fbf3d0b59188d5334ac41935c88cddb5fdc8bfd701ac966feeaeb4a3dbc9e6174ad0ea210d2a2d1019e9598d041e452d688b4613d140c2a99077c0f8c1932d0cbcc6057b25b8c973c10fe21d57aa8ed881e3f0bd2a2776d9e55e90dcb1ed22d66d7ff766a5e1e010730103e5e42678d14a3c51e433b1316d14ab389531e7af7cfdba658635a968c7e2f991025e174b47cc1132a3ae5b7cb25d5e4f3b595e1742392a74f8d9ec348ca5cd0195f6861b30ab6b35ae5de8fcdefb3748fc3361fcd5f9d6f122fd47ac01d74be10e9c10ce99b9da1069f00b67c5143d1b35df3523997aae2df8dab96fa38bf859be4ee1f080667740ab24c3740ad5851989806b75cb661d94b5ad9fef58c8368b9a014f81ae13cfa93623564fa045d80d6e94776bc324e63536cbf42beaa4ea506e2c771521631f0f689e5310b57e4d1a6dcbb4f6afe978d697f60e53f216f8236d2ccb8e2fd780baf310d3809a06f1c8853f6e99c3d725b7381abf0d01ad358165f645b8f52e70c8a8828b54c41d05396306f55ee05fb9180afb21f94e98c5edad611f6981d9eb0fa2451ea373efb53e35cc8ee0f56b56af97d0bb8458278a41d17d7004167fdf9b2599a93bfda46c35ff358ba71982da945f878af1c092f62b0a6983c2b733c656d8d07405d01853dbf311020c754c464300da5476707de7f]),(0,[0x43ddb22b17df89f4baa0f4a5ca2cbe229ccefd5b94ed1c03d7326fd3e40ce5f3cd65cb82590ebb0262f7f841fa014a5a1188d1dd726725603ed1c6f6797255bea85079a0ec2cde7f]),(0,[0x473cb4c0112bc16ff57d46286628f9e020e713e625d4bc32298ef5718ca9c5d760660a0fc6fc7b631be6edeadb0b1cf5d8f60948946a4b4d06ba9a45189e1480fddf])],
[(0,[0x30b801312c756c80671c2136a46570df59a9f2a9e848dec0b50ea10210fdae8757b2fdbef642ebd7ea453e68561cbcaa07fc20a7d66c1dde37036bc1bc19b49fa50d5fad3f286e70df6e8a264fd366454bf31c7f168bef95063a0a266f2b55834a994aeb70024c1628c9a36630e088800efc3460737a41cc921b4bceb0419c6db61e4338dfb3873e5fa052efa13d984e5a124bf]),(0,[0x1eb0fe574879854b289c722238a2994470caed398639854712fc9c3abcc08a7d5ff54a4e7577b250405289771fd4d09b484e3894e753e5ccb4445902b173e2824ff9164b0830e532899048ad09a7ea775db090fbc0fa79df4917f38e6b88dc2a593672b86ba2daf07d650e8ba24529029e5e0fe61c26e9004d815f87e4fa76000c7c57e69057836debdb41c502fca996bdae2a476831eac8cca26bfba0ec7011348887ac38115a0f61dceff976d23e6c1fb0eb6d3900eb87135b204e6fa103a4083f9be31c0ac7d788b10001eff443bcbf6d331d02114ba0a609fc4be059a8536d80eef7f]),(1,[0x385b8c1a64f4ef04dbb9bca2d5738fde7dfef25997c59113cf64c3a5e63536066d76798f65daae92b7b9048f3f38e587a1d92df2d5b15ade5c811ace31d178dadbd95c0dffb22895c9fcbea6977cb08c40add2296dff186f54379baa279182aee3f609767d28e9f2c201d07c6c6c0bac80b5cfb9dbb31ba2944310e9eb4dd14fe36cf9ab64db7d3186042ccb9aac8f4be2362ae09a2e3cbb8220b54aae96d7ffd2012942244b6dc671d5e60b9601854ec7c87ff5f7a5d0ce451950c44a9d4ee2e04a1edc63af53a8085f933ecea746dfca8df1cf592e0af11fff9d192f7abb2a6a901682d3dbc80b781c1007da2180990aeb1081e3f8ec269f6881c8a790dec34bc74a1cfb29c791eb51eea5ae4d596cebcc36d513f64a6c5e699462cdfa88e0ca39511faebfb85edf0c73fb5750b8bc4ac99e29152f49dabd8d37e40eee922f1d967dd1053b177440365d4d5a2afbe456efe0736c7f95381d1cff7598aa9f8f3e52622423ad0776ec3314216f251dfdc8e3a5a58234497809a0cb57c34fe34904bf0af1459d8f53239ee0740b51876fff824ff7e5e6e6db4add64c1d73a2d7cb77f5a7b305b5566cbe0a2f653054d4259ac746fe6c960b296d1e13f391413c3fdb351ef74a2e656a063d7b627163807b36ed9d5ae9d495a6341e4cb3e4a67ad8611d5f0ad85f82e66227de577c823449f84803264c6e49a8db169bcc7382d04e11be000ba5e5a5493e6271e476007d1e99e87ca76e4263e307f7786e0b8be3e733e79e4336825f9c36a66def4d3c363b733264b59e6452e82dc72e6d912da7a4e400aa27c77883362e439701d75bce7cfecd5a8a13ca525f394abe3f6396db99e2a2ffd10bbee13ccf9700b1f14de14e6a1ee4e4e7e4e2f6bf,0xc63d95c582154155fac96adf9e66b085677dc5038d08c538951aa60af0f6d54bedb0cfaede5a4c5829610131cb3970cb495ef80fa961074edfcbcc966b1da6d35f6668751c3d926595ce39c755637fedd8879b8c54f53b647561ae2ce7874806dc011d48c34b27d9c1bd9206343b9f530eab028eff81bcaee388818f253ec4d90e9bd416d8fec218f2a6b2c1ff2c09a68093a9a9181e5e99609dbda8abc0b6324412e45209b7abceb0738c2cca153a34642d166c8d4dcd8a61305765a68ef1b57300d81d1c5be5ddd46f217d61971a654b840b4ede77ee9f7e6fb75ccf68b5a887dc8aef0f0b7c5af1bfd050054d17e8a6c8767c6f5cf3600ccb6955812b5306634b23bf1ee1e877969be5e6293c02ec8d4359574468b221cef48962a0209bfd46411607f384329fb4d9c45aebfc039b1372e05a7f2bb0a4dfd294b47faabd3eb0558a32a285f5488a8a89300e3c874468fd6e610ff03b41f43ef0f87751afc9ad42b14e468087caeb33a55a8c281bff93a35fb4bdadcc79b7a9d71873e873839e9ed8334c1c8a5fc2bdf883c575f1b15508e7f1becf71c57c6fad294bd95096627db597b5ce27f3b4205eb3a9b39f4c6d6db6d996ccc4859c404eefd5195ab0edc959ec6cdeff32b72101bf343e13b490f03fd7a81ccad0422d00a007ac1942f90cffa4528fec5250a9f02d1327694c00142996e3d4d5968ee3dee157e688cdde939020b85eb69be827d6e5a2130de7d858a50aec3c9e27e5985f8a05293d0377bf]),(0,[0x64f8e1f66f8b87fec67352402efe7a8e49d5435acf377d9d8226935998bed1b0911472489ca3add250c988740a10c2eee303b29caa77724d1dc47d0808598c3d4f51dc2fc0ae40136ff3d91bd10f1b24213dda5b2ca20e96285256d55fceef7f]),(0,[0x92b144fa7ae65d5d1acd589327a30ea5112538ff59ac5848b257d02f82f3f979fb9c5115aac88494a0a7eba33ca04a90f68e7783bdd6a9e7e8057f831dc6b3fba9c2d9d5fc4826a0eaa03eef1d7f209ce1598069a44c9535c97ff2444e3809944c9c940e78fbb50aaca84afa75db0426893e5c821a7c9889da04b00e3225d1c8438a070485a4beea8f26c4ef7053f7cb7303e733d38a9be22a397c272cb007ce2047ec75c224cf3ee346c43d11d763ebc3aa732e7bbfa1fc076cfffff9ceef7f]),(0,[0xbefb48f7e94c9831f2cad5505fafeaf8012a21c01652613c832f414c3dca72b547dca35365ae44d5898eaf719d6e9bd7962a21f2348288d75c8f0ecf78defa44d0ff8650bcca8e280b31a4254e736ec82f901dd94a3dd9cfd428a463b8d24166938ec4fceef7f]),(0,[0x66991cb3ab71cb501d5520ac59153a855dbd45684284f6a48287e873826fe035d64c0ed5be7605d9f1bf2f007d52eb16b1366f1baa45a49f18e58b214473bb7435b560eb77b037da2b68eab088e343e93cd7cd6da0eef7f]),(0,[0x1ba571658a6d62130449bfbc6cbe0d891790cdb140a06bce851f677d82f69b557a9c206e9e4ce6d69d7a59453ee5e32aedd5a0536a13daeda237ccd392a9e3d51918dcbf07e83a923cbd05d733f244974d6aa2b9b7172e24d45c97ed90bf34dc2e91b2cd47ad8e0212e371590fb49d3917cafc3e66cc9371fa22eb0cfc2fe545817a6dfaddfc8e79b06494fbbf94eef7f]),(0,[0x502b9466d63795ff5a7ef37e24abb1f6a88685aae8b77cecd71d2f7591e9500e0aee8a752b1fdd740423f288b8e4db3dee08ec27950081b8e6517a4d31169425249e0572c10b3ac2b03a2b69fc8069928de0e2eaef10ae9193376e5b659d92c88f59163cd5392f99ea269ed91056987f4f28e3a474fba80d37ef58ed13b2c0ddf9e565635355c9109986396a86e646c4991cff3cbde8bb0caad2d70746651ece57cd95e0803cd65e250a9c176e9250258738bfdae577f27df485f96e0ecb997307e260be4ed66955ba1474f5805c84a6aaf5da3e0f204bf25b293eb68325c19d3f5ab83c124d6babfcd0d3f43659d76a275562dd694ab8821ef7f]),(0,[0x34616eeecb0e07c4762f9855ddc8eac634e1575f12080d7b0d2985f546206093f51c3d692d9ccffaafbfa46ae6bdd21e72291cf12dcc4fa0df36f1bbb01a5b7064fd65b783fc1bb66997cbf])],
[(0,[0x1bf26f0a86885b35072eef26002f2a991aa2ab205b7f5aec5449578a3b0b914227c8c1cee534a069bd54794a91ac9cb76fd3775d80d909aec66ebced935759e749268f635c54e50333c24341c589f80010f22cfa74ba82d320cec6cb986676c0fb870f7bcdcc172df5e465c4ed1ba6d17b7573877ff5c044cd914ba391a96ca36501896d13ba1e051cc3dacffe2a2f7c26125e3eb3e1b178e922f26c6b109991130029f1b654ca63cf8b266734918f2e37807abba23a61f]),(0,[0x4c7f1a3fd2768e06cb495aaf71206c130542ba27683685819df29a29f62bd785f0bd44464709b066d3a86c4f854e79f1229ae59cba4d520a6ebfd7c9404ad042af0fcb36eda9cb0306d5aa3ec19ce1a340888bc867c1d07447e5f9330b655fee691aa2923e49d8d8135947bb79320a135721908491c37b6a2db6dd9400f6a01ad4609aa126b7a69d297c9f9f2e8eb89e7df9bdc9d7ee415b0a72ab5381fd4025aa6b415de67bef08d9e78219590d6e504b83fbb23f5ce54ff604c4a51313fa12a874e22650390b9bfc57dcbe7eead4086e94da29c390a1200de9b897bc2e115814bdfcee077d9e8281b9218f6187abf3f378d2aeccc9667ee10326032f5855dbb02cab97ff900775322e868d2924825f64bb0b17be0a6ac548c07182202851b9ad2ec9ba5f00709530f87ba6b4ee87f]),(0,[0x23f84d3f6312733efd320cc36b5bd9c9e6247ee57471b5bdadfd8d93219b35474322e6a9c6a182b9c418ce33f4ee28da98f1f725743e70f1d40c2ae2956490b46f6124388ba4bb78fe362493ccb46713360ead95c40c39987ede3cfe21cbd6742fd2145091c36475592abd952e03bd6ca5cf42a8189d806b439688d6c3e21b27efa2ac96289829c4acafd329c09cff4a0fb56d6bb53e0a25dff87a298f131bff5bff1ecb21a4f16d195d62ed90dc7199d6af2484c185422a87f]),(0,[0x1d23dcd47e82b2479a7c496e2661b748b1b796fa7107766b9e9f4c022e8ae750db5900d310e2885ef5bba24976300d6fd87091e1818e55e5cb54ba2ab326f9f8d5686ef8410c66cc96f84be8cfcb7ba8667b89d0f15c43ed2f3f6dd2daababb804257286b641c5fae1f7831fdcbccbe74e87f]),(0,[0xcb39e1d767f301497443950b4df070bc44b4615ca6fad45feb45cbc0c11afa84f807599b15035c8b0778cd05d4128a3a24e08874f06f8f2a68081f0b78e9c31985b5fca1167c5f04988e029f6d12c42ef66dd935a6054f01ea0dc5383345aa67d32c2ff60437297fb63076b98aeacd13cc4edd1cde8a58b0d72968ef10f881b2809947113b203f132f54b72e1a222d3f8f30b50e149b9adf966831f]),(0,[0x281151ecc0a3efd80014b8b35d7af33c6dc5feaafa9b2be63ad14db282af7ecc44c4d5b7cbcf17e180ded6569962625dbd853d8f592f6d6466aaa9d82d4cbfbc6c261c28ad4714a8dd5cceb7d76e1fefa7c826a9cdb40354038f1103da00047256e32087d61b11f5abb1acc8d1f5eab0f]),(0,[0x12b681ba0e7c19fdce069d3d6aa4947c6fa8d0ffe634897fc9d70dd1be8b52e71aa0f23b41b6632f56ca9db8ff44c846f245cf08bb6c3d562476fbf4969f99fe4193cdfb6d585e13ee7dbb19cebd24a530e40e6153bb89009530022712339d63efa02b68b4135351b1eb8abec8711251b55d85f04558aa1d5717e13eac091a8e1d9cc7ded19571b7a16355d7b4e7297ee33786879cd7a6e79d7de9abe0b1e05a149bd706a725e8f]),(0,[0x247661bef64347fd60b41dd050920f0707696f12719eb5d2354ea346bdda01d8c9a18656e5c301b03f0d583a40fada9706b0035a6989d96e007a974611ef319d3f443c8ddae1911de1488539f2f58ab601c8de0af2bd47aa77503132d2eac9e66f3545956f0b9f336ea55d1ac4a88663f2632150250bbda2f9321bde2121a06bacdeb2e991e6c0568640fe78ee3cdf7e32771498c4b477c4c524e3abb77d5ce74a6b6ec1c03c1a0adac681bfff57f12ec0779cfc0380cfe87ffffed577db4db9af9b93b93fe7ce011f]),(0,[0x29b0a9b49cea4223008b425d799a964f62878989f91c6bc8cb1617bd2a506a2b7bc98fa44f6c664c2e42c411af1af7dcf37b7a5a48a035bd5a1e6e7fd9bbec2910cd08e9349b3ca1145d56c36baf17ebd0fe80b521867d807315ba96de2cfbf239c7c096c08475c3eee3997dcb82fd8c188644bdc4860da088a899874859c55319080298b8882dc7df65883d7ac893a609b695075343c18255536d2cf8f79d85422a87f]),(0,[0x17413ad689c8dc1f3ba83f27a6f7f932789f1f65e4b7ce3939dca5142581596218ba4d04dccd226ce4a087034393a7de2cea6fef6ea1a07b6d89ff91005181579ccd9406ac1051852a3d0bb7079f109559855516d4e68199a667209b1ff4b0e8cd996c71258f03]),(1,[0x339e77acaeb18e8236513be0903a253982c7cc67b1bf0667cc315e889ce71edaa8760fc39fa4d73c16724af8bd97faf460ca549baa1577ceaa3e881a4642dc685207407e8c8776d7ec95fd22f87e995d9381dc30c12213ea49b3bdc25eaa57b0024ce05b400039645b015cf26247ab9aa625b626907892badf1acac6dfa06281e097abea8d63825ed8c7e928e5cde0682cd9f8adaf8081991fa288c97c27b5ae07a4fa3079ad5aab2a591de31246c9416f557ef11dd545c7b6216010d588657f607a5f51bd182fcb1b0d718e07a3c079d577d190d3d2d7fa3e7f6f1469374117553cc1f7414431d05ea4c123237a729783d0663efd7e71ab27371ca699bee8560046eb19b8cc30eb8b153d5b6a05db3f6d29369022c621f3282739e3e03e5f567e813906b719c2672296f234afc3bf9472bf835b7ad3dc9b6af7654b0fe0a500b7bee460011a8409a01d15b35fd37f41b12ba2c10ff876e4fb14a85abc88beecc481dceb2c56d4207453a719b69cfd78a8085eec2196313a4c96fd22b68a1cc48e4d8779e34b7c8fc83558c534a6f2a67721300f0d707df86cdfe3f182caa0b21c9207eaae6933b2440d7fa6f679724137ab24ec61a642e7da379b1d2cbf721a81a0c8a11fabd8ade008ec068d1a0f0199a42261972b77aeeb5d6ff4f372db19c010bd7a18c2b89ccb19795ffa14214ad56106c0ba787a9fc9b57c04a5e880328ced6372b7cdd4a50310575ae3ee35b39a25b41faaefd966238b9f32401dbb98465eba546967caba105acb82ffda3646c9d96b33ca93c598888430d7b98efc6bace91a4c47af156a78e3831a8e8ad8098812e2713357caf7807732d436fe234946b15e6ae12edf5f35ea85b9533416eaba0b34f43c977a5563dad6de6225f41df99fa85b6eb18c4e6832e97327141deb1d3b9a0f6bfd055d65c21c9b3f5306f8b456647cf16b36ae525c3b9e26957987d86f399df3873da5f15acafefbb6e48b6b6b0624c5592356dc03074b8300ab2fb16a6985dae5ea8af9f4c7f4f80b1879895dac5ca9ba2d6005622d0cbf3f8054a23474dbd5b5b36ba1a96fa93eeca9796f460dc861d9858783f69c3524a80f6f54385a8fe1ef387253fa378ffb442806288cfe542447117aa1b554f6c380932349d253e86879c0a7a758b2c42fa59026630ad407eb5c648facec3241b7fda43e0965be01cc8f71f8a1a3100a02cc703ad75011752ef003d83465a8a47ac75edb51cdfa192917eb4384fa91473215cd970f8546777a258cf4df109d0cecdc601351f4441c1b1c39251d4dc69747d9b380af0d4db0c68f7873541da8b2dd9a4c51fb86f73026f4dba4f038441db6b582cd858e0fe74c0e9f50efdf59ff937ace76f265c4394265e4f45e32f0c53eac295104dfcb41f643ca641e001cf5d2fe8a293ccd1d02bcf8628d4b0095568088ebd43dce1929f91509b660ede64edd2e9c8f80a6b7c2cc7d2eb2f86acdf9291302a05dd76436c66b90edf6f1b5400fbf54b31599d6ce7c445842e38b54855b7f7dc5e3ac6db9dd4e6d1e761c6aaa461c5322829323feab0ad516dba8ec63bbcbb2e6ec85541c4062918f65ba9d0b476e5d8d2c0c5fd156eba63ef4d3e53337ca269824ffb0da4a85fc40bd6f1a41bec9dafc222006d3c986cfd5d81ad0f211ae06130b282a85109e567bc103bd8237a1cfe64e0c94f05b9d88e522a12b89c7c67ee7ea99388dfe7a84d2e5ade575f73d300d66ac84c00ec2a7758cea5356cbe65555ef7074446cd95b5fac743ff,0x4a8d3f8aad06b1d2d2f15b2191ef5df4ee8e3647d30a4c3238637f5a55433fbd5d62a49505373eb843daaa3058f935f8251a9c54639697d3df42f7be9434e9902e48148dc6dca4a57e69cf134892930b15ef28ccbb18d734c718979819c4341e27c2e7fe92a2b0b04cc8da27aa8e84a21fab4e56163dd5067174b6ac95ac7ccc32f756962c53d3ba945574250ae9a32d781ac9d2720916b10ca3806c85f23f3a0d657330f351b8a0e0393cbe85acea3e76bbd2f792b544325cf6cba7065bd1fbcc49b93f265e1e8f18a7a1111d9c6e954347f2c74f2aa70f53daba0bcaa55d1aca98ca49e0cb45c9faa94e87f1bebe482dbd2b40aa2f2aef84b6defd326a69036361466deb57aaa8773e921545c19ff881de781725495095b09c2709f29fdb61288900d306d63f8539961e529829d1e794d21aa53a8c094c975b4ce4f4ac42cfeb4f3c736f1409538d8e736c1adc941ed9db160c0c750a2f3d1a3d276611b7cf7092ff40f2a414c8aa78ad5081e77f6a51f8ea0465ffa1cd9a2e676c2ea7d63b878e2cc54fb48ab890dfaf6eeedb421205c292207f50980a8b788ea489d99b7d3a55bac6652636f78e880f87617482cfdad6357ad02218b3e92a3bde91569433b8d405f2ca8e7ec7f16dbd20aeebf2c49d126a2e4a2159a7933f316837107bdf9f96bf378fadd604d8cac5a1bc0deb57d7bd6e65499b72cc5098e7d70c300e876ea64e0b5e637853c02c832eb8e601080bb459c75d740b1e80595bc73db0e93e354e7ac9f4be4c0e44f4cfb7c233dcacbbf6799419f34224f6207aeab342ecbe82bb6fbb43bc8ee446043f9ba09f53351cd105c7982d031127e68af157ecba26147b2728f21bf5932d163c969d3604e97209bfc57c2cdde44f1e35ba04a2ace1d2074c75dc011dcd71a726965d8b163cbf64caa37a8f22812a47eb9d14e4c85b206b01c5425811d76f3572abc4d5a0e761f33e4e4581d6957c90f1f89d7c72a82e91465d5d9ec26d9faac056e8b47849fa0ea8325738cc8f7fa2e69344cc16a25cce93a8a7ca8dd3bbb4789792b59f489dfc6d2599d28c42eddb589eb047edc5afb44b075a2984c5790dc3511113903c43eee1cdd306a926c779680738fd8c6e4564c9f7b7098b4c6f19cdf59b857b9df0da5f8e53f0a58d7abd4a5921e130ce9e7b785d66adbeb00eb57580988230a90131ff7a65e91254e282aec37945e472c66d5d94ebdd43f]),(0,[0x58206e75705cc468286ee22f033499f1fd3fca16a8b680e7eb0d9bcd695629134ad6b632a81906fdb597ea1b716fa654544e17007f8a810706369d2c6509ba14c9228422c9eec0466e4ee292cf73daa3a7332529ad6013b46136a94a8b021f246ce75ca90c5f4a3d887ae35fd5e871653507d471ac48f576a57e7504123131c7e5c0ce1db733776dfb2124f43f1a9a263cf933a2d32e7e90a431b7e28c09136df9c896901499311d020a4cdeb92bf094a6b1876b648970854d915c5cb57b59a9ba0194c69c86e71ce0dcb83f0d8ed388e92df3e7e4da4e183b8eaff2c320094d59707c2006cb49be99d73f42f3cb75526d29812a270b3068dc04ec2cd7d12333dc6e6eae073311affca70fab009dd8dc1c2b6678ccfef30247333e0294d9c9d01fcf468c4e352adae2998838f2c7e3c0e1a60e2dde0e170a8bd49457c385334b8d2953a2ddead6761ef4e87610a930dd0d87b930d3fa7e753f3bcbb726cf4c72e0cbaa6f117135db58f0e010cfb4b45b0db4c8112d04e8a0f]),(0,[0xf8521fc13d983638f21a14c7211c7825a21e65eceb4dfe612e651cb37ecdc2bd606d08218d88a58edc787a64c4ea83f26ad033e562b38771595036a21526036fa048d3413147])],
[(0,[0xb11c9c107a2dac934bccc79d0b23673f69e3c41919bb3ccb7633473d985bc664a8bced30fe7f27161212023ba50f809c93227bdd15ebac4c3fe49fc435c46096713f9d07c08f243a6d9e10fb1831762068d32c45a74c5250155933b02acf1443658a3697d0e040b26d109a2e51e9151d5b1bf6d9420e73886e103904d6fe78cad9af45e97689aff5355055ed4284c0e8a0c8536fb20f87f9888eca334661ee215ec14dba5916f6616f4e4b214f36cf56ba99a93fe28f1e01d9fa3a62204bb5f1155ee7728ba4610ce58c701c67b2315fc23871aa96ce3f32dbcd48ab37566285cbd4c61aca033f41341b6fb7778da82487f575aeef20bc7cdbfb68b25f142e70ccc3dcdfccedbee4647eed2d48e20ef12ce30feafd421c2589fbf14151e7b5dbfa822ea8c646c27d8770ec50efa28cf05a00fcfff98127c79b9a248d438b7bee0b460039537d32b767c0c118f61e9dd6d4280a41238cb356b1b0c13c23e7c649711313ff9be43465fa6d0231d48ede3043956ff485e1e100eb71a0896de37f]),(0,[0x5028599af24ea3e3738d9826e39dd0c85a7cebce882f7f545a4feddc5537f60f0be0d397bb797be45fe71a9d47dd538e0f3072547a8dc69d2075e22c1b73203b7332cf3598a3a8fd4166e1abf8ce45cd83a1bf14efb5d3067ee725a32d57db424fe8e30e508519531e929eba607cc1abbb7e66742781a5ad321a22cace7c1f871bf95f8c26dfa589e8ef64e3940a9f]),(0,[0x12c09e164479cf8fba81a26cf36c50bf6e47e6079235e2d1d5c6725c88c72ae7f1b102312af94cb035a0314c8a903502aa2e20486c9ed614471a64c3204e595fc4c61f590bd25dbfc34726d928e097a6005bd30652cf006361fc457eee86d6ef41c8d09b]),(0,[0x117111d615f9d4baa2dbc198301fa767bef331b6df8ac53b153c00e03c78d398e834f4fb747bd25c05f9269718324b0698696f9a58694c4511de8c982f3bd096e93547950b39ea44d1f2b0775ed97584c5ee2384906b5ad1b68a51b3b1dabd310e15902b7afc8e9eb4a87c80e574910b]),(0,[0x4fb8f96c6215db088bf680d99dd84cb05f4a8ab0b24b64cdd23340921fad5f15c73831364825e7d9589a4ae7759202cb37db8b1d095d0302504e6902c0027d22bd03b212a9ac5a8252bed30b5a806ecd58ec767a52ff8b3f5c6349841800a01a17601129af]),(0,[0x105adabeb61652490baa95870bb3646b6f3dfc3ee235fa067ada2a47cc4a0c268e9bec25a54a6c32a07747c8bca8c1db7681c91e615a501d482f8c5463739ac6ceddcafe0369cca63d78f273c4e16d26d0f3fe0b85e0c2cc6a596fa8b66ec4a05bbdd13dccf625e2fa836539c75b3f9011b92f]),(0,[0x4335d740b29a0651d5791abc4bf4352695ca35dd5f0132496244c7ec14beed673f6bcba7086679437069722d4281770fcf58950b2eb5f7dba58ffff45562b2925b136ef0fb1338cb122cf28d1967ef3e29f893a9692f6bea5c4cdc1c1e15d699f6638c462a5b460e76cb908f414f46f2b5bb8ef139742bb03a3c738bdcae2cf0676354ce67f574e7d4ca7cfe0a79b68daef237419b3bc91a2b8fbee0a819af8d7fc8fea653498456e6763844af60534b5f])],
[(0,[0x1c59494684a5125f6bad50056c9096c739ea778cabbbb85b791f3ee7aabb3e86787d32404f4b8d27a16c49440f7f8bc487f55c40ef2c0b51119e56faecd0771cfdd713165bc29714a85032a5b35e635c51cbcf6c633ea10369184583cbda0236cf25ea4cd1745b]),(0,[0x7fa6e7b5023b1516853d53011701a12223df6253311cdb22c41cb94b769fb47307afe5ae40998f46be9be80b9173dcba8736c471a20a87b4d6cd4708428dc0419b387de22e33a1424d71ab335c7ff9dff288feaed3fb049a7d6c14fa71f4c1d23a9a13c12d31e5a30f5aa64bc612dc419aedaf0204d6e8694e544f5e8b1f76d411f15a09d45e813191661b2d15fa500e22ea2aceb04f4aa721d4ca4387fa926009e830637c268008c24f35270cf881232d40eb02f3a37f157fe65fde63fd143e131faa869616fc2edc0f7dea8a9e6dd46e87e106ad5628d46167af13dbf8299d2a536dd8198b787c29d7d5c17950aaaa545daf6db2b70af3fc135ed15956d1d1b6780dff572dba833f64b3bb36ba73ee45c171398d76ed3a176335df15e69fc3c5837022adac615414357ebb1d7ce729a2e69d4b350ca5979525fd3e17798c7d3a00d5877af])]]⟩

def geB : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 3), (2, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]
theorem geOKB : edgesOK 33688088 7 geB = true := by decide +kernel

abbrev PB (i : ℕ) : Prop := unitAt 7 13 geB certB i = true
theorem lenB : (units certB 13).length = 62 := by decide +kernel



def certC : Cert := ⟨[
  [(0, 0)],
  [(0, 0)],
  [(1, 6)],
  [(6, 0xe4)],
  [(0x33, 0x6996), (0x38, 0x7888)],
  [(0x313, 0xc94526), (0x3c0, 0xf84210), (0x1f8, 0x73e318)],
  [(0x7c00, 0x7e0820820), (0x3b41, 0x38dc30852), (0x3b8b, 0x38ec71c4e), (0x3fc0, 0x3cfc30c30)],
  [(0x1f8000, 0xfe0408102040), (0xffc00, 0x7cfe0c183060), (0xf7401, 0x78ee0c1820a2), (0x7da40, 0x3cb29a183050), (0xe7093, 0x70e62c584c86), (0x7bfc0, 0x3c78fe1c3870)],
  [(0xfe00000, 0x7f80808080808080), (0x3fe0c00, 0x1f3c43c0c0c0a0a0), (0x7ff8000, 0x3f3fc0c0c0c0c0c0), (0x3effc00, 0x1f1f1fe0e0e0e0e0), (0x3cf7401, 0x1e1e1de0e0e0c122), (0x7de8001, 0x3e3dc0c0c0c08142), (0x373e120, 0x1b2758a4a458c0c0), (0x3cf784b, 0x1e1e1ee1e1e1e11e), (0x79e088b, 0x3c3cc2c2c1c1310e), (0x395508b, 0x1c2a54a2c1a1510e)],
  [(0x7ffe00000, 0x7f3fe030180c06030180), (0x379f82200, 0x3727ac29148586030180), (0x1fc6e7000, 0x1f31a713960b05830180), (0x3ff818000, 0x3f3e20f0180c06028140), (0x3f9d88000, 0x3f272c68140c06030140), (0x3f7ff8000, 0x3f1f8ff81c0e070381c0), (0x1f3effc00, 0x1f0f87c3fe0f0783c1e0), (0x7efa00001, 0x7e3ee030180c06020282), (0x3e7de8001, 0x3e1f0f781c0e07030242), (0x1e3cef401, 0x1e0f0743be0f07830262), (0x3c6dc8013, 0x3c1b0e781c0a16051246), (0x3e7c78440, 0x3e1f03f0381e07038070), (0x3c79e0893, 0x3c1e0f385c2e17047206), (0xf79e0cc0, 0xf1e0f186c3e07026130), (0xf39514c0, 0xf0e0a88a83e0682a130)],
  [(0x7f7ffe00000, 0x1fc7f1ff80e0380e0380e0380), (0x73731e63300, 0x1cc7303f0cc330c3c0f0e0380), (0x1f2b8ec5000, 0x7c2b11c9845260d02a0e0380), (0x67673ec6000, 0x19c6707f18c60e038380e0380), (0x3f7cf818000, 0xfc7c1f183e0380e038090240), (0x3f3f9d88000, 0xfc3f138b1d0340e0380e0340), (0x3f3f7ff8000, 0xfc3f0fc3ff03c0f03c0f03c0), (0x7e7e3e08400, 0x1f87e07f01c0780e0380e00e0), (0x1faca46cc00, 0x7cac5488d44ea0d0340a8260), (0x7e7efa00001, 0x1f87e1f780e0380e0380c0482), (0x3e3e7be8001, 0xf83e0f43df03c0f03c0c04c2), (0x3e3d9d88001, 0xf83d138b1d0340e0380a0542), (0x3e3e7de8001, 0xf83e0f83df03c0f03c0e0442), (0x1310ee46b301, 0x4c60e1c88da328c5c17060642), (0x7676ec4220b, 0x1d8761db88e23881c781e040e), (0x18c3263e0013, 0x632328c43c701c090a4142486), (0x7679f800013, 0x1d8791f380e038060a8182506), (0x3bc771c1120, 0xecc74e138b12c4b1138c0300), (0x1b27b336120, 0x6c27164a6562a4a9158d0380), (0x3a3673a8021, 0xe8360e435f03c0a1148c04c2), (0x1162975a8021, 0x45a290e835702c061248a0542), (0x3e3e7df044b, 0xf83e0f83ef07c1f07c1f043e), (0x1e78f03184b, 0x78781e18661b81e06619841e), (0x12418d0a088b, 0x492181a094a0942606410c40e)],
  [(0x7fc33c79e0000, 0xfce1a3c4788f2e05c0b8170300600), (0xfe7f7ffe00000, 0x1fc3f87f0ffe03c0780f01e03c0780), (0x3edcbc0710400, 0x7c6e0bc606888a0f00e01c02604a0), (0x76c70f71c1100, 0xec6380f4708e2624c4b80cc380700), (0x3ee3e338e7000, 0x7c718e3638c718e4e09c138380700), (0x7e78b41638000, 0xfc3c0b421681f80700d01502604c0), (0x7e3f7cf818000, 0xfc1f87c0f860fc0780f01e0320640), (0x7e7cb21a18000, 0xfc3e0b221a80f80700d01a02a04c0), (0x7e3f3f7ff8000, 0xfc1f83f07e0ffe07c0f81f03e07c0), (0x3e3e7cf818400, 0x7c1f07c0f860dc0f80f01e0320460), (0xfc7e7e3e08400, 0x1f83f07e03fc0780f80f01e03c00e0), (0x1eb172942b300, 0x3c588724946158630c9611c2c0640), (0x5e66a92ccc000, 0xbc330a922c867880e0a81a0340540), (0x3e66d4544c400, 0x7c330d4254c2548d20981c0340460), (0x1f2916d4ad200, 0x3c94a160d42554a168d21582c0640), (0x3e66a534ce000, 0x7c330a52348658c4e09c1c0340540), (0xfc7e7dfa00001, 0x1f83f07d0fbe03c0780f01e0300982), (0xfc7e7efa00001, 0x1f83f07e0fbe03c0780f01e0380882), (0x7c5d7cf810401, 0xf82e87c0f8e0ac0f80f01e0220a22), (0xe2724e9a03301, 0x1c43904e09be030660c3606c180c82), (0xf87c793c10803, 0x1f03e07903dc0b81780f01a0470906), (0x7637c371a0020, 0xec1b8c32704d3606c090892380700), (0xf47679ea00021, 0x1e83b0790ebe03c0780a08a2300982), (0x7801a2652ac021, 0xf020d426853054c8260508521808c2), (0x76b8b807b0022, 0xec5c0b86060dba0740e0812660484), (0xec7679f200033, 0x1d83b0790f3e03c078030d82704986), (0x399cc03250bb40, 0x730e6603c258842708dc618c0d0150), (0x1f8fcfc041084b, 0x3f07e0fce05c0b81701e03c047081e), (0x785aaca52084b, 0xf02d0ac2a4a92a1681e035055081e), (0x9e3dcc4780080, 0x13c1e8cc2474c160242e01c0248680), (0x1a8e2c90003283, 0x350710c9e01c010640a26108508906), (0xf87c7cf810893, 0x1f03e07c0f9e0bc1782f05e043c806), (0xf87c7cf808495, 0x1f03e07c0f9e07c0f82f05e080e862), (0x1d8ecec0618fc0, 0x3b0760ece07c0f8180fe21c40780f0), (0x3e1f0060c4a4f2, 0x7c0f8606c0d82704e030cc624cc074)],
  [(0x3f8fe7f7ffe00000, 0x7f07f07f07f07ff80f80f80f80f80f80f80), (0x18985e6c6ce210300, 0x31302f86c86c07138278088c710710c40c80), (0x2e87cdcbc0710400, 0x5d03e0dc0bc303a22541f00f00f004c08a0), (0xcf33c1f4143c1800, 0x19e19e01fc41c211380c6e40e40e20e20380), (0xfa998a116992400, 0x1f14c18a6112344320c99c0e20c80a40920), (0xf1bc61f1c38e7000, 0x1e31e301fc1cc1cc1cc1c3e03e03e0e00e00), (0x1fa793c03e468000, 0x3f13c13c60307208de80e80e40e40980940), (0x7c0785a990c28c00, 0xf803c05a099906a05c03f00f004c02a0160), (0xf86c4eb2988a400, 0x1f03604e0b214c291509d40aa0e80f00860), (0x3f0fc7e7efa00001, 0x7e07e07e07e07df80f80f80f80f80f01082), (0x3e8fa7e7efc00001, 0x7d07d07e07e07ef80f80f80f80f80381c02), (0x27083de21d38e7001, 0x4e181e1e221da1ca1ca1c5e05e05e0601902), (0x1f0f479ca6820003, 0x3e07a0790ca134704e80e80f008c1d01206), (0x1d17441c1c33d1003, 0x3a23a2c1cc1cc1903ac443c03c0321c41086), (0x6e1b8b93a0511003, 0xdc0dc0b903ae02c22344f00f00c211c1206), (0x9b49cb1c90d82203, 0x13624e4b18c9306530a48a48530c81c81306), (0x1f624a42c35c8003, 0x3e3124a442c21a039b40cc09c0b01c81046), (0x3d8f67b7cf800006, 0x7b07b07b07c07cf80f80f80f80183e04e04), (0x398ec797cf800012, 0x7307607907c07cf80f80f80382581c08a04), (0x1f07c0190c1894913, 0x3e03e0c19c0cc0cc12c12264382191069206), (0x1f07c0120c0c8a713, 0x3e03e0c12c0cc06c11c0924c132191289066), (0x3df0e7878f021120, 0x7b387478478478b84b84b84b84478c00c00), (0x1d98f39c671c1120, 0x3b0c71392c6538538ac4ac4ac4538d00e00), (0x1d876c7c771c1120, 0x3b03b0c70c7338338cc4cc4cc4338f00f00), (0x33937a1528846120, 0x6709b1a1252644988a18524464898d00e00), (0x3b0ec7979e600032, 0x76076079079073f80f80f80306c09c88384), (0x7c0785a690e20840, 0xf803c05a069807b04d02e01f004c02a0190), (0x7e1f8fcfc041084b, 0xfc0fc0fc0fcf02f02f02f01f01f010e101e), (0x334a42cd4544404b, 0x6625242c0d412ad08a905212c1b01c8101e), (0x174a48cd8452404b, 0x2e25248c0d83225248d0521b01a41c8101e), (0x3f0fc7e7efc0844b, 0x7e07e07e07e07ef81f81f81f81f81f8107e), (0x1b273003038c4e960, 0x364398c03c0344688981a4254648983a0350), (0x1f87e0060a1429661, 0x3f03f0c06c0ac0ac05c05c09194268381072), (0x1e87c00a0a0a2da61, 0x3d03e0c0ac0ac05c054168293140e83210d2), (0x1e87c0060a0a4da61, 0x3d03e0c06c0ac05c094168291542a83210d2), (0xf43d1e81224a506d, 0x1e81e81e8e12e12e14e141e1e0506a18501a), (0x19a668c2c271c0473, 0x334334cc2cc2338338cc1cc10c6c09309036), (0x7e1f8fcfc041088b, 0xfc0fc0fc0fcf02f02f02f02f01f010f100e), (0x1d47505454061c4b2, 0x3a83a8c54c54c03303c11322c063090d80e4)],
  [(0x1fc3f8fe7f7ffe00000, 0x7f03f81fc0fe07f03ffe03f01f80fc07e03f01f80), (0xfc3c1690e311638000, 0x3f03c02d021c231205a01fa01d00d4059025811c0), (0xfc3c254b4151638000, 0x3f03c04a8168415105a01fc01b00e404d029811c0), (0x1f83f0fc7d7dfa00001, 0x7e03f01f80fa07d03efe03f01f80fc07e03802382), (0x2c627000e25433264910, 0xb18a70201e04b04340ca4314250a48611940a50780), (0x1d43d000c0903a50b312, 0x7503d0601b013803429428509908c11910c4b10344), (0x3c8761ccf1e90000313, 0xf207603981e20e9f807c03e0120c4893046812306), (0x6a562e26284424c5014, 0x1a91628c4d851444c0924624284e09212488919c00), (0x331198650c2052248f14, 0xcc49984ca1984c05908c82580688c22944484581e0), (0xad2961a54a90112084b, 0x2b4296234a294a90a841893085501540e104c4201e), (0x9321c20c92c8498084b, 0x24c21c241a1244c819244c1184a41c80d204c4201e), (0x7e0fc3f1f8060c3184b, 0x1f80fc07e03f1e06f03781bc0de01f0087843c201e), (0x1b2398006058c25a284c, 0x6c8398600f00a88c88940d10948c18908d08948618), (0xfc1f87e0060a1429661, 0x3f01f80fc380dc0ae05701780bc090ca09a0702072), (0x1f03e001c3114444b283, 0x7c03e0603b063814c11602451830a2381484922246), (0x29c2c400e0754c40b288, 0xa70ac4201e00e854431460611910a4189c80d20648), (0x3f07e1f8fcfc0410893, 0xfc07e03f01f80fcf817c0be05f02f817c041f2006), (0x3f07e1f8fcfc0208895, 0xfc07e03f01f80fcf80fc07e05f02f817c0807a0c2), (0x1e63cc0c46261c2211a9, 0x7983cc618b0c5861c309e10f09806c0281e0c2218a), (0xfc1f87e00c0c14514cc, 0x3f01f80fc3819c0ce05702b80bc031e08c881a8038), (0x9e2ca4d18462c4084f2, 0x2782ca29a2b08a625315606b03803a032824330074)],
  [(0x3f83f87f1fcfefe020844b, 0x3f80fe03f80fe03f80fefc07f01fc07f01fc07f01fc040fe)],
  []],
 [[(0,[0x1])],
[(0,[0x3])],
[(0,[0x827])],
[(0,[0x46e37f])],
[(0,[0x91eb62e68c02b38068bf]),(0,[0xfd1857cbf])],
[(0,[0x14babb5d885ac5ef7d77353f]),(0,[0x1fa3fffc125b53f]),(0,[0xe937fa53a797cf2d40caf8fb3a9827a1c974faecc891f48ef53f])],
[(0,[0xda060fffffffffc98d05027f]),(0,[0x2828b6f6023796f4917d93fb32e5027f]),(0,[0xe98ff7007d4e75e5ef286bb132c0f95bbec53cb34af4fa1c6e6345afc855d8df515049ea9ab3a12750154650e985ac9628b7e02260391e6ee5aa1ece9d26364d36d9df314ab9c58b2c85ef3d399b1c8c3bbe1027f]),(0,[0x16611c6b0ce4069f691acf753050f2f262d911b0c27169cc8e9186f381a11c13e1d39a43d9810e53f4266351e8bd45b033befa366621248d3326faf62eebd1a20b2c827f])],
[(0,[0x9767c3ffffffffffffffffffffffffb44f1f0b46ff]),(0,[0x218c82c696efdb3739e933c90d212ddac036bb19ee359d20b4b7a7871df1225d04785a697219555c225cc142ce74a23f4f6cdcf28e4424a9850d18f7bac005ae261533beb0c9111c157c80f7e4163a6eb1e1459e3f1d55a589673b62dd874a450e53293be817f01f9fa142f486fa10c8c9c7005ef4337286950e586039623cd1665f3b65ff1c29c043b30a6a95b5561690688aba715fffb9bc8bc8c57e9fa0aad2914617ee6c146ff]),(0,[0x1bf9de081ddf59a1aaec3d4802fdea1fa2d072df9d946ff]),(0,[0x10917cbf43400bf9b296b63cc95ba4c7c0afef36d6b7146ff]),(0,[0x246498c76b57ae1d9f1730069b6a6b69f290c4546c980ff30100189946ff]),(0,[0xaa1e5cede4017eabb4c6256745806c717515a7689d651d41d6ba1a54bfc2530f6c4fa24dff7b73c0715404236aef16cc0839e63f6060cab34376ce33cc460330a93b85f442b5bf15b872494c2262b73a2409ca947f36f0bd50789f28314ef1a00affe6f8284b592d662241149678d7659b52e769de886147814f156e37f996f8cfebd6d1858e65acf55b1aa7a05668eb922e98dfc509dcedbb151919080a1b2a2f0428b024257aa077a8c51f944da476b424395c6927f44961d1ff7f73d329467664a588480aa14e7a86b357e7fe7e08be7c6173e6f08752894ed5c9548d5fb9946ff])],
[(0,[0x18336a631767f611892b1f745db9ada99348e3e215878df7379aa4a25040bc716452eaba274819df0a6a9d9251c8a8ea95e98e685ac4f77499d59f2b93de2e4550a1ca3edc416fb50dc488c3e53ea8f2d231d2864c23662227fb777d0e9a71fd441ff086d0e087f16d07603ed14ff]),(0,[0x10a049c10c71f6c8d5475dbd8943b2459ffffffffffed5c95d51c079fe4c2904a0914ff]),(0,[0x14f32b27226fe4715dab79b8111d3be8439b1ea0ce93342cc7e82a3f136134cffad238740ee83544591cd3e0e1a7b06699041e9ba13e0e0ef008e3463c9e8168278559220ed6febdd82f854448853e5795efe4f985bd12d01fce69a52130565eab937f8546b3bd3e0e0e5f4decf8cc4ea7ce0923102ecf36f2402ba56092ffd2503ff45f0e8aa55a92615d43fcd79906b536ca220dccfe68ea37f11a7c6cea4a1ecc362c39e7ef5fdb097a460c1aedd6e7d6e72c34b4c77aa57beb38bd0c75811fa8512f4c0c88acf8498b46ae1e2396b67d63954b71846224bfc043110a8ad3556ef485c03e97d00310ce39818c3997efbeaee62ace0b242b2731af4bb8d7d41d10f0230c72d593ea3951c7dc69eaf69d936cac4e21dbca97f5fc8db18ae784501c8f6bfde7f2a3c31d6f12c2b43d59a45095b7cabc5c866c04e71d872ca942a6451032d8d4f01054d43dafb43826eed48f23775f0b3846dacd331c96ff1bdecc925553b4713c62d80ba25102c78fd5e3a57afe67733bf4bda22805694d695daa40f0add005b3a50f2d54806db114ff]),(0,[0x8a17f115d2b95fa70e04593591816e14bb986ce735181a6fe37d77d1664fc92c3a9822a01d5881f246ffd379d5a2ae45ae44438f6893654b354caae7c79d57a4cd63261908a4cecc77dca5a0f7ff0a35ba087a3a805cafb3289c8c7ca0acbfbd24975f8bb1d05237aedb072d5d963e3ca23c37fe52bc825f070074a9dd60759fbe747678792ec5979233b65fdcd9211b481aff9868d0c19ec6385b6f116624f0b7f851efa21c8d4a0a35b73f3364ce0c0ea616ffbf0ce788491cfdf37f731bccbf9186dc2867a4b85d89d4dae83c5eadfa768511149ef1543ae43b7a66f8878bad9e3ef91c1d416e8d2fa7b44ab5d9aa7d7d792b4b2382ed5d39714abc4c0eed1da2e2895f6e8bba0aeaaaa802e3b78a3feb444eac9c8738c3c9dfcc29d059d8afdb7a395a4dc83dbf658992d973a3c5538e564f5637b02593834c34697f2c0110f83c13a77006e862caf317d6c1cc186470741775967ec920cd54aff06e564b1e435a417d79ed126a9a155696cfac5a4f4978a6980ff05d07c7ad2563b7966032a4e41e2fb1425711543b25ed461dc062abecd6eb25b3183a8c037981cae6440fbed0624b26bad9ba21f089ddc6fcd28c2bb22bfc5f69a914dcf425dddc87e76400ffc2f8752fee45c084f61611d5ec1d070eb0b4f08eb9b48d0d9a09c3d5888971cdffceefcca21708a648e7db397d774e4f042fb0a78a730926574f9ecea271c1e9263ff1880829ac7d2d767b1d5a268ff8c20148b56e68ca9910206b9da10382c3ad261cc1a2edc9cac39f270143e114ff]),(0,[0x1b4d34e8273bff31a8da975605d7a284c23537cea4b7f0f18fd07f4f5365c4086abb206d9c231227fbab83bc271e5cdf1d86b15fb3310781dd6273bff3114ff]),(0,[0x12a691d6149cb7b766a55525acc14e8d2a2541c131e5bc3fffc684bf775ffffff3114ff]),(0,[0x2c8c82dc749937b5222b37893e1cabce41a9835a5a757964a8e08a0afad81ac9c4628aa688f8c9e15f6845e7db114ff]),(0,[0xab4c68d9a2d52b454b2fabe1efbe64d07e873c46c7738e73d2cf6ea3245ac3016aa6b383977cd3f3f17bcc473f80beaefcdc37301e395dce5b64fbabbe964eccd205c75f499d5f3aa9b155e9c8c312c4e7201aeb396e7d1eb2e3bab893515d1dcab86f7f10f464cc6c8f7ac96eb0a0fbff2b01c2eca9ad85d7ea8402e343d4f91e2bef98c269ee26ff43ba801124741c4a117832a3bd9f024350dec8d6b8fcb936a577a82e34b95c8ce8f97274e7c8114e32be4636b034186d7ee6c29481b823c5d305e53cf013f7348f35e36e73c8ff03eea20554d928314bcfa8c28fbe2b3d59eb2490d4ed736e27629084889953480065513f953b4893013cb1caf4f09156de0115db21399bd952c3a5b9d24c5c7bb3b50458469f88897811675ae925422b7d741be16662113356444edca6f0152bddf91a1a00637c5d2d4bcd9e4e95fd0794965a602ef46bdf4c62f89cb70f2ba4e2a03b7707bae25c4b8609a5e77f5a2e7300e66f2c4d2483aea761cf73d3657986d29ee519b4c78ae6dc41dc53d08909c5c8257f66e67cb0f1e30b9d0a2648f3e4c0f605e96924c475f6e913dc627191e023eda901385f28039f7ba6292fc7ed771b204e295828914d5cb1d91ab1aad925d7806841d7a8084099d0659f614b867498ae746cff2bf68bf6bcc011f8bdbce0f12ee64aa80071c828709c5784deef267d3a09958f02781ff172cbe2ac555485901310ff60897bf67f008d4e8ac0469e9fd9252660034739ac4893db5d273cff95bcfe22dadffca140df1416201d50b85159b464d8b77377e4f4e4a85d1b55167eb989f824b6699702f2fb0c19e5070b8e0a392c1027b63abef5035550cc5a114ff]),(0,[0x14a92f4c9275bbd14276fb7976afed58e3e1c37f7e61d0d66dc8e8c65110db5fbe525f09cc2e9ccc9a7c91662add2a1125c1e5e4e9f8315a6f12fd925e1c773478723853d74e55b114ff]),(0,[0x4a45abfc1e0b606d911ce0b45c046b4d3f84f9e1216fd6f29080bf6ca0159d5f09bf4bf03a33ebd492a09f5b128749e26b18995f275a90b3df24590badc4998d27f])],
[(0,[0x12e9bd948718555a66bee75be412531ded4a38bd5bcfa32881f45754eb63e91e218a63d9b78b06e65add4ed08e9945d83943785528abecdbf8f05a0ff2fae5355cb053cc5a078351c7041cc7355f5bd9674ab6a95a6790463e9b919ffdde8d7294bcd2b271276e133cbfbc76acd4ebc5799d26262a8b0548e95c63aa82856519ef8f28f696b08bfe03defff0579dcf710bdce4561f3a0bd3391957dcd3ecb7d10e3ba6642875d3febc2b7a440ea340d672155810423728bc09178c4663430fa49b0c3f7f4c603324464e1a94d255d44a6ac41187ab6df1e1b47de5d1adab205a75e28be62a87da1c249cceb59b383c9973b52d029744783a0c663d891d35e40c65e095eb7e144e49df67cc642abf1852bee5eee614052fc92538ebd3e2af2e331843257abee0f53ec997381fe91178e1237c0a8774013ff04d3cba929d5cf0beea602ae1f674769ab803983bf66f5605e3eba62f7ecb49bed831ff9e6251d8a1e23c4aabf27d699e1076d6e809b6291006560a225ea92e66f8021f1b8ed68bca2103f607d8f45d60d16f1481f9da334d5e2a280cdb253b187fb77168dfc9e0ca0096bc8e3ad000a3955401666e179805957e43e3b464d3239e16845720f04e127dfba39abcb0203a8af77b15e9cbe50b39e8541dffd3432ff]),(0,[0xd4eaed34efe8096a7ad9511a793c9b144d345057a222cc9c11f35eb244c1d3d7e636c72280ba26a38fba1c217367c64c6fa00f7111150eb951ea295ff40953e5d8ec0e40eb7b85838c64c1166a5d26af9f5803942ab3c666cfaed8923246f734ba0b8b59cec0816aadf86e9839c265791f1f75364ae79d832ff]),(0,[0xc2b1a8cfb409ea470d7189c92ce590737631610bb65838c1a22f19f0108979ea66d6e010ca1874029144a8ae4f39ae29f71b2e070c3f8fc1bda27cf338c15ca66ec8aa4088dd42dc2deed23270362bbb25f8353dbb7b2912c4dd7816f27af448dd42b8b0c2b058d20727409056927f32291142ebc8febfe45832ff]),(0,[0xbfb6c3feb0e53d79b0c5454c120a54f5c598c5cd106bad74a850a76ba4dc03c308c3fa9e9ebe8901bb0fe6ca4be152215d48d5c61d5d2b9e84d31f320d7e1fd7c7076235f2e4471b3967ee03810fab3aab2a8571a95dcfa65f599235702268f552eed21d755f2311809a9f1ed8a9d5ac57dad698f877b7a1af11832ff]),(0,[0x170bb7485ac2a26aba5ff929270bf5ca51e056e7ea5741f7df6e32ff835f90ce1cd060a7d623447984ef172004bad3dd8739867b80d09c4cafa1af67c8b3ab5ab569d61a02bf6e81ce7db58e24c9189d3ae67ce0b0a1b0fd231af07ce754b1437d9815105fbab683915bc533821fefb2c837f2a396de6c6b5e3fffffffff7048965c22832ff]),(1,[0xe3f9b67fc374b6dee78b909c0651200d6f75250cb0eb34fcadc45499324b56b43ada3484854333374219e116f2bb2911f77a616e57614546d4a32f43d397c38071ea051609e0ad8d0dd9aa4235386d3abe9615850884d06f6b227b291ade4e9ce3ac47276b5aba4eccfc5326ae5617d597f9284dcd2bc1e1f534e9742819978e6a447db48db3597969256522589a6b19a3a57cfc7e08cc135938eb409129ee087d896446e796cbccb7ccaab571b668787dd5ff7b6f1d74299647776171c2deabb0fa324656d3ab38d06a1669709fe218147a3cd65a8229027b70d3119a49b518e0ad87b9b3ce8d23d097c59bbc0c99ebee126ede13d01645fabeb0f3cec1e740f5083985fd759b7ad9d812f2bae0f1381ca15e1246c8930b9147da5ff477694e4610c9fb46cb2e53caf90a7ce69e4ab746d1b0b3cc8b15a8131ce970123d387c210e902235b5b11e9931e1f06b2e32a46ed8a08da5ac16c2a9f4dc62a7c0d2042d8496a6681ec1561747547143933645fb39c7f9aaff49884c6460651358a2d95b45346022d3b1e60887c73ee3c6e5b6779fdd54ca9176efa4e5203500fccf640745ee4539cc250c4395268e7e0ad2519d6d0deb2a61a34b48173de41bcb3b8392dcce86570fc008ae09e59ad4b5c0ee0ef084e2fc9a86b3556ed63ef149e0805ec284bba0d1b56445888f02145cb30b69f74a81723c2e857ddeb86c978ccaae65f2dcd282842de62a0186b3a1943d5a32e25d9a427f65312ff546b5ef969af4d7af8393d7990e1f026527e8bf8657ff39cd9d3a58d6b8d1ff6fe5123216f1c9112f160f8d36344f2a7fa2321a4e4826981576f865c0640ee49c0f3ea3a85205db10ab6f82d0fc67a6b6e847e86bfbb82f94d7a0ea403247f,0x191cc58a6090ee1d97fec06d3237e799e0ade376c8d8462769f1a60b1f75debe6296f8a58cb5c4305e32c8bcddc7ffa2f790d5dccb0b8f5cec64d2b1f9f0533ba497e1ee73a10a34d5c91cd800d26e554d78182e52ba104f80480aa4bc85ac8f10e03a8a76584672833abe1a3a4e90d5c332dccff9a3246f419c6f899b0386b9abf8c5ae9c8200e5fe664d2699a60f56a10c6b3f1e21d5516f8f3a43ce7cd1376622d381aa33d235fd3bf6bd9701473bd6b09acb88075b7c6d9051173194a19b7c693364a30b328938efb601733d824161d71d4fdd36d2473b191718fac83f43ee871d431822df00e1aa092d2b37538ca67258a9dcd4194427239590a9323fc609653dba32115aba343b131579994b1bab2323b57aedf1e70ed5517b48cbc604ad79e86fce230518f2df2179c03535b5e894301d5673661dedd5ab166600ec8d99acf4ccbaf71eb55d6bdd8b4d2d0ccde3d0f78aae8bca0b5b4f4a254705c2c631f19906da86341e9c64e7bdf618361c16a150f1182b16989c4f89077088db8c12f4e974e86e125e0b60320d01f7837fb5a099ae153701a24b19c4af0a0e7301453973eca08985f7f02d62f87da660917f3e60b176bdfcc152721bb3c1fd370235a4e9f20fe26564b0890399d3bb065e7e8247da9d47bf99cda41cc2607a4145415266656b98ab0d5e2047c3cdcd271b84ff6b5142e8f3c5c25279fcd21b6c2834ebf880738f4f10935cb56951fec49ad167372262aa31939e6a2db348817ec58c1531cfa3261f9a3917391f18c14971633c62899a8914904eba351c9799dc16621b3114e055e7183d9b447e6d912877ac72d0635ee8c7691cac240cfea3d819e5a9222a035976b750197f]),(1,[0x10cf33b2d16d1ab7c431e1c766d22ab2ebdbb6d7078bb3bb3011cdcdcabceb3ed6e10ac979dba040f2ccc3cc27750795d10c2d03068c464ec3180202d0162930f67004efda6db8d73bee6ad4588e366a13a15fe10c006436ce09beb111f95f366e2431761b42d1a4c03d0dd14cc9a3946b8f11cb673499db4a6b97d0fb1c32b8f0ea899aaa2d21ed3022addab00d4a21d2acce71cd3638fa55132bfce3b09a0527da6965fc2d2adfb24eac7e8423d4f509ea30f8f9845550750e2e84f3b9f7c25d02593f78b287b87200423c2846edd41220f54f0542997c54d1153516a802994c2c91c346b43cfe5c8001ed7f3ca8c25fd28deea5945779299429217677e11bcb56a47248f45dc84a457fcfc67e8eb3636408261081a1efdc44d3ee9af6fd1642629ec49a9f856489397998b13882a138f37b74770c058cc2649556cd4535264e898a7d7851cab3dcbeff8cab932e8a9f705977c373bf276d23a513c58ba5882fd48069b71eeba2bc62e07eb00593936b1c57d0db97d2a760d9d62b16bb180ccb33f8e0ddc96c9bce96bcab1d7954bdfc2b6684226192b8e9382bb2b4c6504cb8cb6fd1e53de5d9dee62d7a66a1ac4afaad7db3a0cb008c4118b48f18a8144cad14ba996aeed38d0eea80ea0cb7d5fffd3046f36fcdcb9b988a5d693db4666bc41d6df0eb76fc43e17742ac99b7ec61e73bc8f15ea90df0eb0ca184fff2d739a6135bc08b1d5b5885e364a9c93867938f7490cfd63176803ab1849270497a90af34879d537dc6bede4bf9cd9f54cddae890c4be395f49cc9f07a50fe7a6aaa073a3ed2d22b6c87cbcc1b48989e2c7fd223b818fc9f9aee8e03e0f291029c50a73baa35439325eb23ca374eb6c4380d669467b1a98db398b22a505c860c250b76f0d4a0799731fcd18bb4e8e75ef86d4066f1ae951cd4216fb18b09f60d282a1dfe459c3f53dbdafcd787432216371835bd9e72d79e65c8df4083cad72cfaedc433a23c4c0204838dbe06da94c1b5a4a73f7797bf747bfd15020a31f85f0a7f,0x4b60680f8f2871acaca9b50ab3a5b6d4804ec370093845f559339d4205d73867ef3e2179c2689eb854aed5de5f166bf20a8cc2adff7d44cfd41a5436c4ad51a1482fcf2e28e735747295ff22f707f6805e5fc3cb341c2d0897e4a775b8a0a2645a788c0c4b4ef45b52c83a9e620f918aec3c3d9bf05b6189563029332bf88751da0de95f3d3844cd2ea2e3a57edd0fe03713ac1f9afdac7437a16053b6bbc76d253865329b62de3f482313c240405f06e83d59006fbf9a98fd055f34ed788819a03ed49e743865202d6d7ca5448705408777ac6abf7fa097a6aed4b78678ffdb10bd0ab3bd213ab10737340452f38a006ec1410c52c1b18ea428bb6016f35ea1b4b198c579c73da5ebede904d1fe0816b482bebd96b6c7cc2487af645838779659110f717483352cb497dd8ae8ae353d741430fdbe7df4a69adc33f60a1d1b6de1b3f5ed410578c9bd7b45991d169617cd1971532adb895e6ec7c1e4fa3795253884a952ffc57af2ac850279286210c17f3be38778f48b0c860723718694ca356b826c2cbff24fd864322fa5a27aeef60143a38f759b30d5520cbb6e4c900a2250db2d1f4610d53ce5ed80330b9664e5f8593a0d3ba8dfe1c3918d971c1582545f471267576452f263eb01942c856855812aecbdd0366bbd4e5521da337a9e28623a5444b2a09f6b0cb3c6588ed885e806a1b9089a02b480245d7d745c51b3d4c861f587e246f738dbfdc3433f9c7cffd8eed0c505e6024da27a301cd238eccac189f651ea2d0a3eb2ab35043c3d24fc3eb2916f341d26fc080406c80781a7b7f5eda124251ec0212f6d656ad2de17b3a5adbc1bb0f6284bc0dda9445fbac5725dedb81552f226af7523bdf1f45d72060449324a296c4c1945758d6a712d118d84c7764e1d2ef902638cba20b675fd9390267ab1de97834a59da81a991387833fade42b90484251b6677567a293605f2978816bbbfdcc4fc8e9f5cfd4d568951e196530a7247c261605996a6ae95e96160a77447c197f]),(0,[0x3d8eecc14a38ca0e39bc3db4468f46e07b55a01f73da6fb482b994cf4f28d1d6ee625be645e2e268b0d41c22ee16f04478e87b44f13ff7371daf7235f271d8939b53402fa5ebd3219bfb4fef8fdcc0c051aa6361a6102d003b65a2c527cad9045f0b2a557f84201c5c2dea80202ffa71df66b2f6636c1669c4d51b9ffe65832ff]),(0,[0x19aa8c13ca7a0aad836b138af6d964012b9f76183a5fe6dbdd601868013c8e4f51eee214202c992ff1eb90cf85fa88b3f6652d963531f1e71fafe4b339572f6da4b07f9d32e287dd092e34798b4f048572ebe3391f84ec8ba69c5364dbefc6155377a25ab0b3111943581ee83344a920172981e46a6bba5ac3fe39fdaf1b5b0649bd6c3ba13ffffe65832ff]),(0,[0x257158e21c43170eed9cf50a1edd65091960afa00a3a631c3f02d4f8fad3d85b8fe6bafd0d3165dfc69c33ff1d6e319bd2555f200ac5a0f9c369de996968473ceb68deed651f173fc170694b7c8b0c17cda024928ca462ea71eed1d040a2f1c1519d09d5d5c03e1e46e007d1b521af74bb2f1d6f8b72ba194e33ded392295a484853c6b7aa99c00efca98b9216ad5cd824dc2fac94b79c228fda07cbd5fab30ceca9309450b0651301c08b90a843867f03abff6c1e2b4f3f8fdc7012d50dfe92a363f23a64810461d93e6c1fff5f1b57f]),(0,[0x12c6284db115801ee6a55ea6874052776cc242852fa1aaa17aedccefdacd71f2e8395619c9f5248465d5667fa972ea89cc65031af2523bdc81311f7d66de1e3fdb2391ad3ab0b71590e01bbfd7080819306ddf9bb91d85c5cf9318da8da2612971c20e399aa9b8ef09ffe65832ff]),(0,[0x50bd2cf11c70c3354e96386b1082d08bd641af0737a740a66038e26fb62b9670b802983fb4816f1adcd23c1a6cc5d9332445b5d2883e2b646a9a89320ff5a8efed9263e0d429b9de90de2cd69470c2cf9ca2ed9c3fe16ee53b8f86871a7278c4a86c6c1385aa22e232a512a8e1baf6d1fd68d6ecb3d9739c4f1bbae9abbba101c9025e7d4b97c7fb3e11bb56df90328fc17bf830863d5d9631f81bddd1a2cb7b4765dff4276def5f5df6ef99bdf1a04177b55832ff]),(0,[0x49ed4e8144d3eac6f823f74814fef3c2b0e80e9eaf9b871815b9d04af006042ad1308cdd735ee42e7425970053c8819fc1f9365a2c48ba7312eaaaec3d15796cb90d2297efce6ad7dd1accd4a3701bba22cc0f5c79094dcab89cf52049f35fdef67064d6979e49947c7e9add0993306d99c36d2bd9c79cb9ffdb34cbe57603fdba23c05932f236a7e496abee748fb4738175dc871494f33a3f2718d7f]),(0,[0x63237bfb0ef3326eb257339c7e84be3eef5bc7b58eeb9c12bf4554a11c85e998c631f2668ac9e90b357b301f39cc4d34f3c47daf7726b4f59b8dd03018c556e060a7418f9bc53f8bff26ffdf5f39a6d77efb56536e94f63ca9f692946bd8cf4d07b424f706c4d797e8b75434a9c6820e3cde6228824db224f480253b13032ff2cc99e62f3f9128e390f0e54eda0372cc8cb6369c6ea6543105ab68ae849128e2d40a480622db208e0c2a700633dd759e2f58edf4e71b8be261b94864d79b84489fb79ee443927605384cd80edc9699106e188fe65832ff]),(0,[0x14760919856e5625402377632eab8962e8d89686ae845fed605d1aca9fa9439aec4796e094b1f2ada19e97424e565ed8c9995fb30b11ccbffbc95101e9de06d7f5ec506bc5ec737f])],
[(0,[0x3027926ed09ab6f7ec62380133ca3dd09fdcae60baa0aae9dde7d97849423992855d014163277e1016476542529359440c74b6cd9217385b2c2a570354fe9222855647acc73122b50564bda62cc01da31b252ed1df637dd9cc9f3f9530b482a7ee1bce3d6e5e8961646edc98c8adee498fb51f724922da4e5228e74c60ffad18eba08a5f16e7b360ab22e8cfe6e39adacf759904be75819bce8a551b3f6435daffb949ed5b8ab37b32c472e83af702a201cf48fdf1e12bf49c260032c8d4142e078d6a75ceb75ef37d081fc2e862293fc702352e1583091e58b2ae6d71382d60bf2c03744e8cd4bc68aba4aa18c76133e2c370a19898894e354f9279e8a61640d1510539f99efda51a6485a037ed0a80aafd979f7cf3447115513bd638394e44053ae4bdd96e7b6962d1d27d2292cdf754b5e0d38232674bf4f9a079311a6ba4abdf654f6dbc8e85d256fcc3f0c5f72c8ea0bc14b58912031be680a73d8787722bcd278841e083dc9f565543c05e57e397f51aebaf1fa8773ce7d74488eca72ab1653ecfd4445e3fb82bb4326359809739da30ff42364912b340a0d15b7dac92aa7a3d88420feb756c4f643ae88ac5910ad98bfe6e3ca0a00d9c97011f84f3118e8f7e180dd066c837cc973fb2e6918fc6064727ebcc1ca2cefd1365a9e01504833e14def2a209b5b0d5e7ecf0cf55411fe894ebaec4125728c941aaca72a2479b3b16b044f7946b52d8dd33ffc63b91f23ac004646b9c020cf6e0da01d8f51da519fbdf6aa2facfa02f249a327c33092f1dedd1a4b8bbad0d43d437a28ca7f6ffcee0151a48d98551e49f58f45d0b41a0d604e092476d76d8809d3267462e1cd0b294b4576b12ad58b7434d913f8fd1399bc78ad299dd92246661469f56bc3ee4f1a9dc00025bf6905ce3022ac2491b013fee21593c1decb548e8c3c9f2968965d0d41235dc8d7359b467e00d9a6de52fcf377818409e1568a402e285e5bac8ff]),(0,[0x1b70141e344b4b0e7196e67f408f20759fc03f6226dd400f88940c091a47cb5ca6b2c4f2918ea845f2f91ddd78ffeb4c07b638649bdec5df93253ff66a987024682b4cd69cb72acf24f7bb579abed020372c7baa83b6d6980bf133d5bfb1a34e1501dfdae4563abf81c494fdb79db9c5b2631cc4599aed47026351a1a3bef5b03e2cef56e8251c08e59d5eb91318baf5f8a4078a7b55fa60a77447168007a2c0c31c3477f5e6b7b499e07e008c583992000730eb141a7c97c61656284606fd49c53e3bd81c3eefed871f2afd77144b6c0e59d1ce6f4fb7afef18a9f5e1ee0c3aa211479f11f4d03756a4f6fa149df354702192fb34d25d84ca6c2d9d6a5cb8e1249c83c12e5ffc4af3389fd95a48bfd097a35a675afca9648f3fd9a7419b0623868b87accd7ba67eeee22cd12536011eee8cf7645d8d3645359d7cc318d213cb1f7dc259b52aba67507c565344b0c11cc30d1f77376755ff98bf0880f21afbcfdf66b442ea8322d6d8fffb67dc985b2e57479d983678e9567ea5d2a9373bb5626cd3c20dc986c2c8a3b6c2458238890b58942650281563fbf012c09b5f820b33e630ab3eb3171f94012a278588ee891ffcba9d856d94efb1336f4b33bba4fde0fbf5e6c5c729a727db718f798ce40fc9384076dd4c681cc4df74181edde4478ebe01e713f63662c6c51b0e464a878f06b254297cccaf60fdf7af297fc1a9f759b93b288f92e5daa566d0275d361478c213dd1e90f1b8b08cc2b7e512408448fff348b6c718e4a2f78e31d8839356ffb2c8ff]),(0,[0x35128a8a15c5b112453718542f8e5ccf343a53178f48d4a8bf4c91863d581374c02bf4d73b1fee2cd55feb2687b9424a40ca6c41fda4510a0954c85b5b51eaaeb7109eeb1eda85b77b31fa1c673ebe0dbcf51ac75266736de57148450b0a32a91e07dcc901bbd97a8be11ea19e073951a932c8ff]),(0,[0x132b98d5126a1154bc04d77e8e2c484ffb0c0801d0d89a38d7ba6890ca8d4a24973a0ecd3d5636196b0588b44480c7e4f6d30486c11904896548da007fdf8583d97c1ab206ef8ad40431acfa60e35d58510a25612461819744ffe21bff1d7d12d5d7d29af22785db9b715566e26b2be791633d9d9c456e79ffd6a00a9d37f8de846850eb43dcfbf136b8943bd5a50610fd8cf00763f2f91c448e7e59290cbb2dc01bf5e28d2a8d4ec3f9480d365f168da06ad0fed620d91c63a9b790816dfd2f25f77f9e225d4949a5082771a4c8454e7f4f603429eeb476a453dba55f2f928a6f2036de3de40835d2401f473f6b49454071d2139654415a98b10c9584a24c067c4bc67435e73ba593bfc1722cef567ec2a1244a9b0f81f1b0a888abe5ea0efcac539e5b95e8f208170b15b006257320f5036f96756a8c2f4835a9c56a1a1242466ae0d23b1ac28863f356e3177558854d5149d3e23aba004d3bbea1ca2e159db385250d9d375a7eb7eb7335a8557f2a3c2943da1378a32c8ff]),(0,[0x222d87d0df41d77b344fbf525e7de6039c0b71eb8d0c0ce8d29e09b3783b1dcab739becac07c16e909c94cee9240793e3face4f2f61099df0bb40fd6765f9fb001fb757072613e42c69c45757e2c50b0b3db903fb7887376a0870f5e2eccdd23986a0e65d97ffdeb5a3372326370b8606df8c341740f166f657bbde1839d813bfd2bebee1094857363ab4f81d2c2deef549518971341b622108db5ba00e286df35f727cddea021ffc640f6ee30509f9fc60e0036a8be2693bf806431fcf04420db7c384aeaded81d72ce4be125559da702a36128458e2f2f84be88e5abe5b80f6d3995529c5667da15f11b388d8f655f6f3a967774e6ee012ca721ca994314fbd4684ad9426c9b141c5f59f279c4e9b87b30d751984133188b484f3d1e434b1ea15e4be16699a467b569fcd18aa8caeca6235576692237e79a486704107b8c3efa15fad951eef85eb527082c3a4b227df6d32d12ebc2d4eb553e1cba6a1e6365ae7793b303cee6d5a0d6a55a3e59de31583c00b07a777ca4df6df02b4b93b91b7762edbce2150dd316722d9a0604d7ff9bc8b4c8ff]),(0,[0x3510eef4e8d015a8733638f63511ba766e4e1df27511b0322aa9d60199ed9f34f373827ac00671698621a739c5ffb30dd3f2f995158a15ffdfc60ab4028044b011395ba764c3152ea0c19c47b3ec02178c6bf8ea020cca23072827886ba8c0ad7388559f1fbbbbab1b6675f83c9dbd4167636a05797f8199fb6420e877dfd68228fcaf3ab80cf3244510774e9b1e9606474a1178dd8a56dc03b10ec43b0ba8fbda53e36ca86cd9b410ff7a33b2de9db042e060f74c1a4e647f78f0f3b914ebb3c90720ac381880c12911a36cc42843d9e8eaeaf6ba3814c09042afb0711b8ec6d111b216d4c4a029ae89991cccdf62589c890609feea6153281cf98465266067fd8c7bb23702c9105ef7626c5a7be90e836d138bd7d389dfffd053f37f6ddb1220077f0232fb1111edcb75f2c964e169ae4bcaa175a59ea57b8e1930aef3fbffe0ae7b26db7d1af1e6e1d8088d3a2161fca3d2c131d0e788e54c3c4abcf3b94c3d6c709353ddc2e360863c6178ad25fab24b17b112d1013c4b1f8833b601617ce7404a45ad4ac50ef5c0e121794b7024845e24b466a1b1f3a44ec2e360d396d794e1965fe4278d6d1abf6346d5a6619852c8ff]),(2,[0xd358fb18776b2f37afca6748247cb48970a8e3080e3c674c2ec485f952b1ae38778bfe02267c7b1a1cdbab57f3f6da9e2d484f58b2cee9efe7e44b16006a5d28311f6c767d1bb30d00358649babfb265c313df31db5325b0abdd8c1c91a5a640a108a6224ca28f3d0d16435bc1c7e099591b34bedc319e72a12675b3819350d859b204086f32e70e96323e897827357d963d63bf5f2ec8bd1cf3350f3b674c14356b15f824dbc373707bb749c89c0b26779b2e2ad8c587436010725f368d8558dbf5071d4ffca08c900f852008f0f4e4d649853986101a851f1b705a61439cc95b1cdfe5c770a6c382f15751f67485ede9939466a2643b9659322de956a25561922793abbf9aecf564b9b1a6a2df1b17702bd84d6a6845fad792e1bd2d503e9fdaf4f09c60697a02efc12b22b6c0bbde12a4a5282fed0a847ee8061c27cdb924b40e4a31929d03728cc4b9c60df9c3268e3459855cd82d2ada8e4f933c20745ecae8a783f5aec2e928a17b8b09f8575dd50a419fe688c67d0a4b25451c5e492a6e00eb63e3b687c151dbadb480aa7451dd5553fef8eb7f6dc5e805a384686bba605f5f35f7bd4149d97acffe10f2b24c96392b1fd13eecb1fef08afb693a4df23c68e358686f2355d7bea8f1b51380cb4b33efe644f5fc67f5ceaefebbcb0f4c1aeba8455f7bdd653ab6fc495635e84ce3de0c6ddb336a30c27843d388cafb8e3ec771093a5978d42f2ae0b9665955c053c4d2651e0e9632bfbcd0ae7ca54907cff969756d11a6299143f167eb108f230c9ce1f1e78299bcf4d47ac0643b67d016d4689b0ce237ddba86b2c53f86ba56a464d04f866903755e86a9c7931cce2de58ca1524f0eb2d5dfaa9e096370149c15afeca90d7eecd87776c057f5e6d4b1cfa3070d1c140d29dcc02029d237e1e898e69755532e83ba5407734d44d4b8753fa9b6ce9afba97dee759cf86213c4ee358d10266f52062b40adcbdddd07440291da2390fd4a0469b7847147dca97ba7b59adf7e65eee894614e8f04ec0344d74d745ee45c743e3f,0x698f94c920cf626107e33f37ee5f2ed4d2354da71e367703af3166a8025d1502ce5dcd695fa537789768be7e5e9ef102a6e48e3bac3dedbbed3844e8c3f80d93b27ee9fd033f8ff30f32fabdb32320d1aa19388704be0c08b7b92f546752b1c6d8a706af300b8dad324897cce9278bb13c89133c306204601e1973ff904930664e15a4ef5d4556c83127b2d7ee0e3ab59dc964c8a6fd41fdb7dc4d5e47877ea4ceb1c2358ddd51ed5e26a3d20e9162decec7b4ae23ec794b7a2e6846fa2a206806802afcf13aac948e28f0cf5158f2720f66a979e98308d15c173d770000998fb6165bf728247ae0642cabc46ff028a41a3dd9ce97ece397b627e04c39ccda6133b7d3e37540eded78ea06e9c86268e91c79dfef427ff17c82773641621244302c71aa2b0bc64dd61a0015ea9bf99ff47f79a7c2e88f9342c4a532027f6cc87691027af376dd29cbcce25306e0fa68596db1f5e82b18e367984ee9c2a36a825b308622ba84db7c591e585b7c9e075dc52a1277322dd3a379697de3a2ceb2c124f4f2fb7157ba972dd909e83fad070c4a1ecf5519dac310aee13b741e6777737b5d810ebf442b18b5dce2b13714b8dc28b7b34336b599934d49d99948a8b7448954104321e23783b8c17fa8addb05dd492eed8757bbb317c2d0b22c55cf66e39f24ef8e4e9e64eb6a4195429c07f0669e4c8a2fee80878c5f8ca15a84435462a0116b4379ad7f75935159bc1fb7efe3e4d6c6b1b3ba93d529389f3678772018f96860f19c337469fa866db0abece15e3b05ead4458c0e74eea9f6bfdd8eadd361111e5ce01f5adf3a326c4a6fd57c2e25c50f2283ab33e4b6e22b71355b05c570a8827202b28cb5d97bd6e0af5946782a6f504f4c423d3912ee67fc225d1edfd8c7310803a02c9edfbbeaee6421062c847b8f2ea8c27a4b9131937bf,0x698f977a21fbdfe2d2fe6eead0625a30b52e1b5a58435d262f491c14272e0b9a1847435883f3f865767f26140fd7c8b7cd187e5b38bd8373465a30bfefc60190625fc6046404e927e5e98ab3b6019f1b7b77e151cf323cd620a4f762e496dbc692a24fbc76a80f6e446fb0d114f9a5cc9b14b686d7303e547478806cf1bd429b6feddb7e9d6ed8d6a9d75923a7077d879f149f457fac796f3f75443e9974636a34de2638b560ff491585a192666a9f549423f25d55d1c1c872d22ba5dbce790ead65c6ad0e1be1c4a0308a5dcd5ced28e7eb6ca541a066b5f6c96f8101dc3d7026df8b19bf8188aafec788ec195271c0547a2a8c167601064048f072880d6423d7fe5471dd426015b334874de4087e2d77f27f313aed7b2eeaf58392e6dfdbb67f9e66e8b3d9bb5b0d59ce655279bd2bf1d0b19a095075176c79a9631cf9d22c6f3d00cb6ce7eb0774f20d1441f54b77f3caeb9779a4ed47846a56cf0c05739756ab873a76f698df0ed67cf5cac2f3ae2dc3a0c01eaa60e1edf4ef40ef497052750b21c18055aef0c229dd47b39be2768a4e56a35263b8ce1455fc943cd5c2579035662bd0e45c479b69fd8b980f3d13d498fe94e01bc62490d00ef0b1dc5ea1b91bea70dc974b1c09432dde76e8a06b0e8ed0c34786234124fb641d78c68db6b01f798514dc4378904358762528d1d7a6096d9e5ad11cb943ed84c420d36068e4fc47f586312ea6133fec9cf6d61fe330d9f7a403b55540ef77280aee9b6ca9df345b0985bae0db944a820b1dae9cc251896c00b3ef970338ea538ffa2d022e306efdbe6dcbbea9d730dcaefbee3f7266d661314270aeb4d0431041346f23ba7355b73713506ea31a17c6e5a4561c0b6bfaa91bd27b93567ab9f3d7e3bb3574cd37722c9959ab64a38b415e50f403a52ec74cc579c13404020383f,0x41a5d143d1ff548f196cc0ba637972de909c5b1c4f7c1b28905670f807d77bbcdedfe1a66fb94c826e5bf7b0353e07ca6c1151ac372580a3e65a991565122fb9842fc8064e0884ae4099ab87dcb3b0b1c5308c284b260d2fc5e823e4e2225e3ba1f017b4b3c72b9fa5bb4a26cd75c4aa69e2810b3bffcab126a6cfab37f3ce5624fa93ec2ed9ccbd9bed1b198eaa86a4201ff50245972466aa6229bfa47915da686374ce2d3af2a6db63f53d378efe3ad5d174be0434dd553b06b14bb950129b1a7b0da276de0b4b3c3d1c70de136a559005b90418132159cb70f4e6c3d7beec652c89cd20bff6b8264b4c772b40fd1a24e865fc7b4c6d0a76379aa0528744c98ec03c3d8bdd3477821d59de29b8a161dce87dbbb442b7fa4a585dd032b8222a6de974b0a0b6d6cc67fe6396802d366cca9d51059f1b3c20a79d23e0afa9604689323837cb3c574f8a96c8d5fc0ed4e70e63b0c8dfd28ff8982cfdc8c068b4657ce2ed8169c4d8dfbb40dfce6104d9b44f5014a433ec6ad7439c7eadb0d61c57f8fedf2c87052afb6d787ca3a362fe1a048eb71fa8d317e6d198dbecb5e3d1815fe55cb262db661a45c805b98702823749b1e98fc3dcc008ed4e32adfa58454dad5185fbecd2bfeff800cfa2e7b756744fbf8a6ee7a7985ea0412d8eb700b95d50898b5dd4b223770f6116b5e56c731c744a879c2a1adb763b9d2a943e10bdcc6fbaa60d5ec9bae5f4c169a7d300f9e57aa8c4744099d3ed51916b8679c02afe374236d847e0b23f]),(0,[0x9bec5b3bcf83339db89ed26a6c65d487497ff991aafb9ba5a0991c74aac64181863bccf565ee2f97abdfca4996159de193ce3211b863d8a90d91fab84723da9dc27a086d9443e8a3d71e8ce449391578d0b2b1dc124886bf058ef3689cd816165c6c8c94bdb413f33975b06658f9ed8dca6ca963e24d4e4ffee11dd63b819f38500d4d57ac613395d330d332f6c180371f4a74aad052b64275a0afce1b130291ea6656345305282599dd2b6e3aac1783a407e9916f5992997d2e5925f8df4436106d0ab658ce0c74d5ffcc71bf14682dfba76018c73dffff871867803a9764c8ff96fc36d8b61e66c4ac9d158f90619ced899f2ad34504607e33cfe9c1b44b8c1c110ab5a8a7dcadd7441e24712f218e7720980215b911d32c5a651067c417b559ed013f7e91ef306131d8f2742b2c8ff]),(0,[0x812779a73f2640f4cba0b7ae4f89c6b8bc7536a261787b8c3f789494b2b6fc821aef71923610ef3effedc8d7453063a1d06d47ef32ea710d67ce7384e062f16618b4a70cd4bf5f3e37403ddd74937d6d3b1aee7152bdfef321afb75cee538eb8b6899dfeffa0d0cd495fc4c0cc77e3b19b54af704bc0e900299079ec579caff5f6f63a05b34788fc7e90c49b12ce044c17f7d1437602ad417b911701e8dec8847ada3c7bf72f1361844fd5e3f2f75aacf6a4503720d440d7bf0acab774b0ef3978d635e8d97e689711469ca23b1c246f08c7ba7bfbbbe7b2a75c10e4c5e5a3b678d8d331f17b6b6293c092cc47f]),(0,[0x470617b3d951ab0879d795a38eefdee0c49f851a72bbb790c74e9a3c22327f9eb9c98924a986ceb52974c57e151b7eb9c49824dfc6848d92b2f8ebab2cd65a9fa50361e132cffd67169b5e2e06461977449d13160fc6553e46360a84b40bb1f48d3e3ed0748a05b3b86a0a9f0436d2c359eca09504c13a0a6381ed43a477d3e87cc803e992b6c4fdf56c005d97233fef361b4f5e29307fa639cf7466e6ebbcd9a84ec6145f7dcb8f885ece174e4d06660997d198c2f8f7f5db4afb476f22aac637fcdb60002185621cc5586bbbe0c5bc60616e8cdc97fb53f795431b6e7124885c5ff7fb2c8ff]),(0,[0x11e78985326a8b0cb2eb58651adefa4b009ea61e8b713c32bf5ab8e10e8216f889cb61416766c20afabbdcb63698a90edf3f8db11f0f09627037ffad6ed6e5303a658824141f76efccda0bedbb5bdca8cba2a61be6e0dec585cc0d272b192281306f6bcc49e72041d297a4fcad1bd7976c2cdceb888596b9f92cda6aa6acb67f35e35c0ff305f842346652feb7f5a798531dd4659228b08f8883431829216160639726a0643bea107f56a80164822177a4f4f9bdffd4799b455024747c631f7292631278b7c223b874c981c6988643357b0d872b71b85d948e6af4e5751ba26506dacc017e75b03599b7e9a223f226002b47611fc361861f40e9ba1811dc32ee446594a71337c1973d2ad1511a5c888481844e5369790f4bf9ec9448e149f31b77a883ff6522d324e21850070ff73b5cea4d2f0e0b4799c40e7d25e861b8cf5236d50d20f6cf49f4cb672b93083c20a0142a60e82437f4b1feedb9bffcc47d9d0d0066237178d0a0d45217cc04ea19ea2a58d97a441d572b9881a693508180b7f05bcc2b9beefdf25a41102575a5586d83878f501b5a489cae8e96c3eb137e02645010206c639f1b4d06fe270e827e8d40a752d10f75bf7406d70bf6aced4627c084ead8613c1ca1a6e59e472228aa0129fba54004c2c7d7d6ae43f3bfe74cb077b4806c7f51688177186ba62ca865279156cf18aa2b66f2914ebfffffffff7fb2c8ff]),(0,[0x110727da096962f2e7c1baae4eb54ed0621dcf53d3b0cf4c4173d2eaf88a945d382195d29faac01b87c072748400ccef7a60745554afb18456c5a99c4910f9d4fe2d59158505cafd86225c8664a0b4f5723364ce4affe6d480288df601c5cab282520b0d21d7e9dfb35a1ca03a4b52cb02e9c1f3d96f5839d1f61f09c69bb49454770ecdcc2e099399d00984d1e38e4597693035bbda5d19597675e840579ec670439683aa6e45850305e9b87738107314b1be3fffffffffffff7fb2c8ff]),(0,[0x4572b39d8506c6c35aa6acef0686a7d6e7e24d6b672514fce5341890a1849c6dff39fb9f15164567db14d1232c72f6ed0fe9359eec6dc506d089577d0d3f1ac6e0ddc626764712e7267b23cde871b6f3c24091c6408b33518202097eae5e467e613d493488ed147ec9f68535d81295fa00785bd961b3c5354db36b781eae1435e60fc319573694edfdfeadc98d7a78a9bbd5b323c12e988f562c85b7b839102778b025c397863c07052570039cd6c36c7606a401846680db9511d2ea32c7110da6b03888b9742f06e5d4b5f29dfa892183e1a4dc30f2069be786765336036af499c2619656f369745c4c1d23a2095225dd479341ba3da04cc1c52e48046642cf64818949a243a3c6e2a9702d6fdbc01b9a8da473c6211ca25ab0d4778d2058c21caebb7fd1864a7fc46ceb6b7b1da30fe89740ffe6e810157382b3ef6bc6c3087bcf9830d50024c55b41f4a71357adf64432ae0fafd4f9d994f98f93fffff7fb2c8ff]),(0,[0x67ad8083b527ad3a7b911939906b25de588707675163513904f59e4c7ab0841fae998f753f441d4f4caf7627e97003421d41e790d3adbec7befedda116610eb055d471ed2334d76f859cdead133ce701b1efdc06305953bc52691124e9c105d6481696d958364419b968bae901660f83158f1a2ef71ebbb6659ad8de0834e5e08971c3f2e93887b85cced09321a5952c34d14f248f04732ad431ae4ca9ba9098f375fb4f72ecc4b50aa9f44fe97494856ba1efa1431890339183768f76763c75911c53a0e1fd2f7579420a1357a4794bc46a39447082f900a949f43a6db74347de2d785c760107f]),(0,[0x1afe4b1d6f60eb6f097025e79a81ef6a785731f8e82e377ec1f2e8c7e34462a8042e3f698e0eccd492c5d0b9d7d191ece7f2b75ce32235a9320edd8daff4306385d6eba6127e38d6f98286ebfaa926c323b97a35d41c3b833857bc61951b21ad1a64f980e2f6a23f90326c0b9d28fc1782a83758e1e02d2af7f7d3103c2dfbeba20021356de275702d16f6a507eed2c9a653c7f80bacabc2d2321bfc0cfe4ee3d9a9b9c14d64aef914c3def45227037999ff83ccbeddf4c7dc0001f302832db4fac49f05e61a8c20aa62b5bb9834f1ea6c0e9dc9049f9f391bb403e4970e7af574e5377f8906e5df87f9d1ff744e3c44c6ca4904953ae1059c9049bd63b7e810af7ec3a1b97cd914426b9b053bf9ef8524a38f2bd0ecad379cac6a7809743d65406892a00fa3eda8d8bfd16a81874bbcb2d032758b3465c53bff3bda5d8ebd5e5a08280dc8e5322a8e1180c9d7f2bda7a0485af71fa89cc0d5b7d8a93879352a55be7110eb12ff5876192cea4cfe18bf844ebc19d9bf12fd87d546df69b34c486835e24dfbe7b455276f750a5838396ef915ca3a338cf7f8750e7bbdf26704ebaea0ab40f33e8d63e620a006f43d75f4324f46f8488122337ccb66529bccec28adc8060eefa2b2963e611fe92267c373974c32dd22fa5b7a9e4e0d51f123a54c52dade1379a49c5ad09530bd5be632606e4fccb977b2c8ff]),(0,[0x30640f5c9887af55990b458d0b588b3d0ccdbab9aeff83058cc6308cde47e8e296e56e004d04781f8af2e49d796a78b254b729f4882810d3cd918f52f4c7a8d5e64945d7f568ca5f313f89f9a00247f]),(0,[0x3f08fa9fc19c322286bd3c38073ef4ea0560c9f377d4f13e7301fcc45a85825a31a1c29f0423a9efb028dd6a0a801a173398dcb63adaacdb35e6924d4d2f02605fd5f5097f908e971d4b152b74129ad9b780b0142bfbddbacead67282bcf74e959f1a97afc404d9ed1523dc83c22a6a858910fe1f8b413e376494b0218d3b651bc4556dc2b7f52a3ef34a06fffc0907f611d38fd2e083eb683be16bf77810e86c253380c7695cf7609421bed43659258dfc0e675131e3246da1381a55a6de7198792645a2bf609222e43e919f698b9d79645843426af8964f0c8ff]),(0,[0x1208d99c8feac8a9bc3d2606503dd37163308dd6232590444f37e491ce32e1be781d329814bca5c7406204b122207d641f5588a2fcb22dce469429483c83eb548e7de0eecbcfc8986df53af1e07ce728379a150c4c1feb9a6990f4e25d8a89a5ed37f4d0e861f6f897bc7f4e92355ad7e9f2c9f0eb28da38b351f137e4552e4f48723f549bca65f1f55f1a61ab6eba358fb3fb39249af7395b83f761ca4396ddcc76c28d664c01821947a3a9f134ef7e43b171842aebc4adf9c5841faa0f0eedd844007ce86a9e999e4ef1f129f80ecdd359d20d221da58babdae29f30833713f4f66b3ae976a186d639bdd85f5d1004efa6d10c346d531c5b41694401b2c0e7bad05cbd805d1f25b3bea5acf2455deb0c828273a709c539d5b79ead3fef635dbbfd2f01b8673bf0dfc7363e9427f744e7a6853c9b46a326feff0063cd5b2a396d25dff53d754a326e6a57328fdff8830e40a85ca3c06370259d3b5e7af62b16ec7571318f3bad782d8f9c88b6e8c9b68734033af7d9112f2ee6ea402b41eb35f6d6d740f617c8762e29f]),(0,[0x63476bcf9757cdfdfe6b4e43d3a7fb4019d9407562dee5a49d94ad8649e7f9e8f47c3c528bc277d83aaa56865c10c01e155f2c3295056004279257b39e890ba8ca0c61ff520e472443f63869c411d077219faea7b644829fd80db2af44b52d58a808e812295e6c19313bcb98c05d1d1cf3b70cb1048b5280d4187f1d88c7a74f750163ce89e80f86b5f140fa434d7584801ba5382920900cadd0d1faf0594d4eb0ce0caccc9bfb0f8e1fc5c8363afbb9fca7b3f1ce0dc09783349fe4b56eff2f403a92a63d33444c4160e07318c92bacc8ab84aa693232442ad2201e32bf43e3511fc891aa2d37403d804e2ee0fd36a94343fb2c8ff]),(0,[0x3b3a0a6af0c0f306d940e4dfb05c7a268e67c35fda0b71146bc8f7bb56214231e1118cc6f782644dfcbceb902fe257f98de3ee32dffbd44dc0896af13d8b8a8d24c2732fe248dca3b0e2238e21caf93f7674e4a3f3938942cef80a0c0729dd01f5e91aa95f653b6404923a493ef21c57e28e25c33e2ad9502439e05a370ca2a051ff3788cffffffff7fb2c8ff]),(0,[0x10aab99e6a4c8eeb7cb3514ebca837d1d9ed473b21ae792b7ae1deacfbccab82fb91bb92a6f9b20515c8f8afae3965edbc1d524cbb7d69100864caa772f3e94972b535c49c92c632ce37e5f30e9994d22794858b48d31541d65ffffffd36e207f]),(2,[0xdc7ef7d46a5e63c1ae0132f1e3aab23d49dfbb030f1e729b54dec0c6ed7bd0a20d28b917ab5562538760af6b59c9850c94819e9e3da8b57c165e66f96f89ce906d4bf264b31b3957dabbc6a7dc8c9c1b4e9ad70bbadc661f0343c7eec95618ca9b4088e0fd83c23d2aa3024f89502d6a02bce9df756f02b560cbb8047ba56d9aae0f2fa63dc9fb9cf9e1c8e245461d096631cf128c5ff306b4a644b2e865c5ce4cd8973e039eb59e6487b3980bc117aa22028e15bfb196856c6189bfad5f268e359b24375414d78081ac7b08ccee2203403e7899700b36fded96e43a0b6f20bbb0b4967ad92b59c187908590f54443d8c6c3487d7651c194edbea11d079e6eeb57098756a7350716db2ff052aceb98959265dbdac2082927724919896237bdf3e27a5016f24fb11e9096eba12f5129e38a67cad17e73a8c5a71db9a0751f2dc07c29e75c47911147239bcfa2ba1202ec450515f56e195f13092b77196669b8efb9aa090e4f72c9a1b12ce6b1622fb3ee27c68ae5199113ec992bd51731ae81e7798d0af2affce5ea76c0047428a9ba6b9f1f50a8cb087be0cd05526d2e82e95dfb1ecc3c99218058654e821a31d089f81157c96be9ed3b711702b751b40a94345ed846387b2cae5aa64a416890f56c87fb151127827e508ffde0bd24ee451e5ed9e2e881a979ef8c40176af28f4387888889376c938f2154b38c80e79c409efa5c7ad292c0c66ebb3e51043d63f76ccfb3d5ea996c9ecdd6812bc0fefa4868c6d9df98175255f4d6e3027a0ab0603d3e2b2212270b468c8ce5e9213fcbf55cbe253cacb09c2f1efb74ce2f0c3811b980952445b4a1267004053384de6f7ecd51bc5d6c15ca96c90d7dbf96f20fdbe3185494e928109375041b1663fd4ace92ea1a0ef364215de323bcb710d9e550747aa645449a2ab68b42c5d7ba211388d7520f309c1cfcf7e73fa3297fa6a3b4a25a7af8eb8428804e4a6f67e8e8ccb5e53d3db3e436a774bf96403240eaa499eb2f30221700edff9e83c95b1d88c04b18df0d9139a1be499a4b01a490c64448461fb13291a825400aec94ded7eb09484f891901e9819e7b2c85290d40f044d6aa4ada30cfae2317b4af26dcae4fd5ce798609caa64191a9eedae2e7f7bd74ad5f8bb19160a851ba31ae44efe3d248244970b2fbc0b3a41c3553510ab0d995028e767a3450f9374db0e615b2b402eda269ae5935abb936cdbdc67f,0x144efa239e7ba3549574cb12c2d202c3c066733909c727ec959e7e1c7986f4ebee9c479dee7c508292a1114691c3f09699e1786dd417c0bbcffe0b160f349f649496d097b9244055b2ae4d923463c2055719948ce4434ca2b6715450c44b992fe681dbcff05a949b348e050aa46ab5e9fdac64a6df2205e5a83ad646b552bde35d8e1e93ec1296d90a71c6cc132d255a6f181cc8ffd7400a2f5e017206334e57fc0d6729529f7042062194f705e314ef9e5b038538cbebf26dc06b6f2ea46dda73c0342624964b16bb4351ae222c9eb4efe2282f8234464d6a620069120aeade69c881d020db3b7d6a39941c6344ab686000538569cc4027b323e4e24a6825fb9fa9fd9e6df36b9043420a1ad5f2897ce1d55c648b3d6cfe052104f5f163457ad8392eccb7b601d2ac3df2c134a11767ef8597544a690e1213c45115364a42b97c992eb78fea6be677481099026f122c331b8ad4cdcedcd226a5e5c32638de75445a266edda4ae148ad6d63d0eb1f2416f7d9964feac72a0a74db80162681fa7f037022d45d6d18307394bdbef3964ea795a45b0a74d7fd7cf60efab16ea579cdbcf65b46e434aabf05a8eeb2c7c1d7e938b1d573cf7b3416b67fe556b1327e40b8407a9b35cc0c5fedb67770b7beebb0b7c40399fd9a7fadb35d857bb4a86eac0a21b71bd5bd4e874fed1dd77ecc44e70b5880e1eea4941a09a71a33fb148bbc6872de5b7e3c965054ffdadf4b3c66e98d29171011ff943b66625961c0a6a4069f4fa6f3af64244d71b26c54a814909cbe6b0337af59a6de662abcfa0126387b4b74422979c6569c525bd75e1e85c16307df8d2640126f28b141ca40db6d9fb4184a1c7addd51538cde6939b3c4cb5c8e96823b336a8ee5d9f1779f82eded507d21a4eaa67da0ae48f2ae86c0785c882e8c996c9d0aa29fc70fecba171a31d6c62a127f980da36592852e2844ead6382059a3087a68d285b103127074a94d71c87dcae6fbe885e282a783a43270dc9cb0a4ee4ab35cb3dde60ff6299c90c4205f504765d00cff968a534f6b140a49dc13a986fab4c75d0f204e783d538044275d1e155a35406832b3efb401df2e2f0f47973d30397a78f112b874b84826a445f95ced5bf,0x83e11b574f6fbe76b7f5aecbb5c08c1bd13227443db30d7130bc5b0001720d59dd9bc515601ef730f0ad94e3b8604b7f224480027abdb270aa5ec536bf0a1a1dde7531c4e4e1e44f010705df7adcf4d2bba5551a1c6e2f137001839a831f07776e59ca435acf787602ef42c219df92c82edff16742a0aa809d3b2c7584ac9f555ea4612aa364142be96f952b8e06f635c61e8e4cfe5e15863600a3a2f07414eec7a90969daa404341f05e3e936dcb28b94a4f07968333ee14073e7bcd3235fa9e49267a6da7ef9e73ef8121bcbf94508ad1a5f01cc62a350f344073634ffbe4778b6485298d177fda32b5ca68c6866ec26cd85aef7fc3b9bf29713924bf99ee3113fc96cace6c460e2d94e7d27276cc4b4373a46336807921cb0a17410a697fbfd2cd4540023a0183376e3c9bbaddee0438c7edb7ceb0d3b9e0a4e3d15742bb5b7ee50d9e7e6c8f8fc1c2602a719feffd2fde0c11a1467993e47a036d2cabb8bb6148e9c1b719696d2b6986d662692ad1e02db51e458f9ab5c1f2977bb33246f3dd0f60282125ed035ef10bb4afc8732ec6d4de75b37a5a173cc4b6c2f1d5476fa3cccc18862f2e04852029449bf457eccc7e9da6d06208c2c15b8ea45500cfbc9968a38bcf2b0023ed82f0eb474ff19572709d0f2db11b8cd8264cabdc5f5ba1818d1625a5bf50dca88d931f705ae18213c85aee5ebacb06a014ac9dc8375281d3a6cb6a8792a880fe1a290c103a10e6b6eec7969f01628980cb99f60c8b87ab003001a5db8b6c2b77d4890bcb6ccb93a09c16d2095cc47d9d8eaab1bae8e57e4b31349257738476b38ea8355922acbbc0e4d5695c0b939d196f23613d571ed450b56ec3954902a483ae3d586a1e56eeb7a37e10e74f0b2ac52762d24f788713be29130168da7fa4b57909a22a6a2cf5ae1853ccc7c050d5aef1626eddd89901e297acf4ef639c6010e4f71a98fe7ac0e64266ff2eb33e23e6ddd7da04de36595224a4db644bfbb6b249b7a9f5a259864b8c591b89896d1042e726f34bc3f31c2f68e5f813c871ea7ae0261b5cd87d4271b3bd04e6145e597d0dd1eb1261667cb12ee57611f363ec17e66affb34ecdac4b13d783acd2c0601f499c16bbe2c11d31a22d3f5acd97d78ee94069fdcea512f7b1c43c488d43ee4b785fd33e8a4eda9c6194a31ff,0x196ac77b37015742aa959a5d5c54545949e369311813580029a23a5963be3b37d24f234667853b05dbbf54061c598787ba472f1d81f4937692d9fba49f3d3d688fb8d10c32f408495cf6b8b6e269426737d500808c573272ccfdb10c2914347da7b114ce246bdf7520c5208d72174bff150351ac02b0c37d402d65eae88bff02830f66d9d2ce36b165c660583e1daddce3d2e07a54cb560f2342a308ec27c55b8aa0d025573bfa672696089b4db743d90533385eea5b7911fb4c03e666342b893e1d4347dd8b82849a0745b5691e22aae7408c2fbb81b195504a7cf341008feb966a478704c5a916e28a8722d520c6108846cef9200fe67eeb91a88b9b5116fb6a998eb32b1889433a14e042c85d3fc6a14de7a833283802a20e556057d552b4fd4c5a7d5b8a74a7a30d6a5e23b6de6f661ef9e35931b47fe592238646e5d1a0823cbe860e556927d82c797dd8efbb1c2aa833aa5219ba94a7842fd0862b0d8a72f94ff870e87d03b080ae29cae9b4bf41c8d2d925b7b8fc531488cab6f7ed6a28d691ac19721686adead361676cadce9618bd5debb9e7177898d85d3b9ba0c25b7eaab24854893f12c8e6f1c56362f9b4c1b01b852335c0af84526726b1cbf2142163534826bf029e04babfe35ca72df312f9f62e3a6b1d11c21e2e7b3bf62e120c810499770caca56f00992ac3e17175570db4d81f7fa22002011be468025030b7bc2e1fee7f9cd398ca589a9f3295f911d4cd407d54623907b8a4f1e3ca13a4ed71e4525fc61a0aaee15eaa16882583d2ed00e1376b330eb83338696b562aa466f805abd15040ba44cb04838712e7afdd4296c21329e9c2e63ff72b5d3ef936704288a3f858609bcb66dd487c64a07ac4df79fe07d47c1a0f075a702a4672574d04a2fe40ba39e33dab340c817d9966e12a719e6c2898156abcc62e106830b750f26852652c5c7746afed40257f99986bb23f]),(0,[0x7b301b2f63b994ab08cc183a60f2f18f92a5da52de4faa4e647a0ee413894eeee36bf36d8c582e78d3f31490fa700ce2f2a4ffa3a2c26f48b9519f41faf79c99822a5531631312623d907f4d9df99d90dee6fc698da7542e8e0b290611243f78077a4e4f13a5a30ec9362f1accc0d97f9de957b5cdd691ae3cbc5143999f3425ffb1be1c5cac7f657d6212e7a277736551686605839f5f3a2121e7a193f893b9ab207f268cb61caae12bd2d5d4a7f4fab8fd2f8f058566e5bc29dd0a30a1f550ec3967c26e159b92cc0a6a8afc2825ab163cd5efc7f5baab7f631fc3d39abc13cd1181791026f2ba2e81855b6486d6e3ec4525836d6a4b321f4763ac191307e928d286c9322a0c063c55c1b58710e2da37f45cf8a86729cbb356c78d123e5307396d399bc89962f1c7bdbedd86e60bf2ae548204c5995b4a5cb0951e0b78d07e36258c20ef0fe8925542118475e62afea74249a10b33bcd2a4103abe0252a767a6654ad83159dde4150b84c392cce254cc7a0cbae26bad61999f8b7e15f6b3cafa5937b41e8d4e3630ca484eb82b732573bac1d9bc160e57f347faaba63a1a78930402cfee6227d4414b0d7bd6cae84e6ea30487963a18a6a1cd65c1eb4c905221f325a760674d0717b2a3ccce3ef7a9821f9619ac496e1bb84f33d93f49896ecf3bb77f226f3691b3bfb9c48605ba10226917eedd7a5a5e7107ecb5a0da9894b9a6b84a7ac90552fed2c0fa4c725ef604e34826bb4984b05b454e60e8ee4eedf672913e1018a9207ce38bdb41348042628416d3d1cbf33d29e3b2a59556d90db11cdcd7ed9d6fe14f5444dfd9ee406f0bd0b6e09ee949cfa515bd6255dd029b23eaf741057d079efff071c7a1e4160806b0ec2642ae2bb7e2715c5bc8fc2a7889b2d7bc41cf36074051167956faa2547beac57eed6d58ea9227a57b90ffff6e7985262dcc2cb4e5422a0482c4f941c7dd0ea4c032a02eddfdd665b2abc0593b64548d4b805765fe518b3a0aafac027ac8165d04d6ca06a8976d9c857b9e3bb88081408dcbb061f53623b31bbea0150a140f715a0bc7f0ebc9dd5e1a5ee93628111fa2d17570340b94035b62c540fddaaeaf23dbc3f]),(0,[0x7a33dad8af4e35e2bbc2acf5420107151430f91579ee2cde7403dcc80f57b61a83cb73bed2c75f82d01be351a7215f4046fe7fd6643c7d5ec339c83d2967236e5f1117cef7d008a6b43b4c9f])],
[(0,[0xe91cdef0f5b6b609ddd95d1f40f4bdb5e22b4bb624113d9ff04d0f9ced61ad0583c57dfe039c9f74523f9498d0d4055b8efc1aaa484acd90039817889e41934888c4e59739815b014d3ad1d301709bd9f7e43cce901e2a37412bd2967611db41c7cfb82e3b3239c26c7966c2f70474c7f8edd423f8a09bbbfca557e152e8c581e9169608d2b56b4526ffe5c7eb97f59d17385c06f77ab62646ac163660f7b8e403a6ec99b4b24230b9a8e4bf3050f5b073c7beb816a45f0d476cb4444ebfe33b95080414120aa8d91f40157d18815375bfb2af14a24d26b9699261247059314f2279aae992a8affb313b2ccb4a6529293f428eb701dc059fbfd338094fd1ca32caa89ac11ac3144a6238c26d64bae04b873bae7c05430e9263c2cf18eb69349debcd7abafa8e0fb04d77e1a0be0f233c7f5f0ad8acb8908d648230551f5c9d154ce526e63b43797e97deafbd9359e5dc862f4067ad540dd49a23c067c2745079baebfbaf772d3883f98ecea3bfe5749310f647145a236a4172ce92b5a864d59bdc00d875e74c37abe3fc3cd3806da799d02e24c23825135f8c2a30548bab020b236186131c0455d2512908f541786c454c8d52a377007c079ef761690f1997fc7638927632ae32a1eaee0df59bc3c062e4de900ea91d9a4bb5e86b4f634bbd9714a51b62a341fe1b4b76a8dbbe5b04b2371e293cd321265e50e786dd595ba83c09102bebb3f557b453f6b25831bcb4148ab5ecf9f163d2d36ea6f1bf77e48362349d5952a9568125d1058a82e438243282e79a8c7bdcf7922f70fb6801f4e4bbb9c5c0c96075688c27479034620c04cc34ac287ddfbc93ab92649f8dfd6c7758a77167fd61aec217c776902cfe3995b6d60331f7ee5260c47b76b1869d6c785bb4d51cd3652ace693ac2fd46dbe8ab53b11fd2b25e95164a22c7c651271d67d66aabe6ce23230718fe2d6d4c21bafd36a640516452a81e53ccc7b9d1cd185dc6fc7dc4317b7b4bd97006e02cbb73384e84010c15cc1b932217e6be1d2229317f]),(0,[0xd1278636fb2fe9a516e503165e913a2633f12f77a2e22ce95d064b375b96dd194d71a8a7c5606f833bf25517a72da9575b20ffcddd6953565849111a3bfe5a3eefd2cddec3057e2b9ac89ee08d3f700a9bf288a208261297209da1c762a4850e42e388c12bc5b963e9bde1fbe38e34c761493294d353d34be1e3c7a32e1fe8ceec575390032a9336896220fc896cc1aa504895cbf8eb3db7630de52a1a2b1a7014fb60c1d70fd02657ba32695acdb3c107dfc250e63a555c4349149f64ed6a3f456877e2ce12acbbf350e0d2d0b8d8c915a02ba87b7087e5bcb68bd9ce7a7da20c1ecfde8127ccae74dc05681901a66f429d90f2b4234d1b172aedd339b0a2fef92c471711ed7281e283339ed685e191ef5f97e35742fbc5efa752864da23bb01f62df0fe950cd03b0028bc0c8ba7fe64eb2247c68729f03468dbe82736ab33d4f2557b0e48707525fcd1b819b980df15c001b04b90a604f182e75ef808c0cea406e2c0c591abc497dcd0861b34a9d8ec31d37dbf3ea3e6031015bae8b3951c7ac0e1e1765cddb26653b99ee1a9036b4176cd95d7ff380ae824edeb0fdcb5ab7985553b8a3648586b07c207791287346b0b9107a564c368f07e55b59a95a852c28fd3477bae89044532b76e22555ed8b154d07640ca0aac5baf75adc975a680391c65ab64725307c28139cf07aae549976f9df512705256b69951a4a29b61f223bce8512d619370faab80796cfedb74d22c54b273de738cbf9297e1f2f3edb2666b9a74aea48fc4df78bc29ed908d78cdf2c0ad1fdd7764037827d851667d20df0f6ed02458cf45f4bba5dbfbff0cccea58bf53c326c2e1872036fd78969a2cd9e18b7ac50747e9a272e7ed450dc73c03df60bf1d15eae2f93e806cbb653ae363bb9a352bba8cd96ba7c5c6765122f2dfd2e862ad192abbffeaf1360ad0ad166711c17eccc3ffa063baeefdd3617cce50c3a908922fdb78049e8c49fe4ab8fc77b0a6e2c67f8a1120b7cd93a8301fb2b1381558eddefb5afb6b48dee8b571101fa4099e6ff3c1f31f4b4908e429ec9acbcc9eca9b3559d874b8b687754ffddb0b5f5984cbbbeb5ac701019e6c35b13b89de3c6680b5eedadd707ac40c98f9dd0b8aa298014844962c39d4b9e8e66f8fb2419e5c8f9761229c985846fdb7c4f62f52ea17c93db2eca4ef38fe357aa9c43c7109b454a1780a7fd9cdd9d5019e14dee512f1a1f97d2f53374169c7799ecf55e77d34e78f39b8a2b320b18d050f7ff1759d3bddfc7e3768b14246eaf29c29b5288efc4eaed31280d16f11bed72e6c4047d23f5420bcd3fc88ee32913eba12c6090c766c4a3184f50f2e52ff]),(0,[0xfa94e265d71573dd6775d5cf7cdc1779c887c0f3477dbffb21d70684282d947d20f43b75b3a06c0ff78f65d9f8d78a4f9ec7c7f215220c3615451400a672e9839cfc8621df755305cc5022ce410909b9ce70105f720b12712bd3d7843903bd0f87aeecfa15ea49656f99bd9e6238d242598b0ac603069d085d7c43fd0a4e97167c30a94e2afcd875be4d22e2bbc1928d6a727b0208456c0a0cbb0bf826b01aae93d6da8cc1ff7fd85fcee757d498c350432a9837e61e53dcb27d6ceeb798efbba592f65088298ff2583309fa852ce849b1b4116b43df29085a9f0d523ecdaa1a610bba7abcc5bae74d17b3bc7e21aca5c6e2746d1f25bfe0574eee0de1ed8faf1cd20e0e96bf]),(0,[0x8d29d4cc2e99dddd661778e8c05b07fc32cc342c4993b02d8f3833c8106a180dc30f4b07236ae437e21ae2bb71ab54b5d8d94ef1394e79ffdcbbdf867b393ce0269730007cf846bb30be920b7fa17a653ec712cdf49c7a92d3934729696a9721cb703c320ef9da8904e3c78d6ac8f8d6d9ea63d289a21118a9f50b2e2e6bcf488b7a17df8f026314856b9587db1f1bb7b4d02858ec1d1a080471f3e73af5fd0c75ec1cfa5eb251b76d6ffa86f9f306f638cdf8ca151ebeea6a11b2624a55a05b7ed5b90a492d43ca7a5efda422d40f8c25a02293167872cf7109ebfd9155490145a4f182f769e2926fd2ba0218b9bd55bbeb18a9e68922bdc92694d5ad07f9e1804f2c179a0335be7198a3e2acb25a9596b1d26a1f1f298c0761bdcf6182aba9fbe9f92618be35421c62b968b2f397a770376fb42023ffa255774fb6fa39998abfcd8eccbdc6f0ddc27897b61adeaa490f0d93211bc26cd6800d366d7ce034a26ee27830e08ec6679939a7088493c2832f2f2fe35264c09f62f8e44f1bfdfb67a3e0a241b648273a1db89b879da3d70370e5eb839424dda5879446b70345bc7d2c0c20b088b3df254ab7399eada243e486eea48df]),(0,[0x9315d17c97768fa0dbe0f5ace5fa272ef0d044d1f8ee13ef234cb74e7676b2ef8cf6559d53f4691a634aa979b4f38e20371986e8f5c67ee23450b38a3162d356aa522a55704fe14e82b4ee263732122e0beb184b0dc1e05130863ea52d8d2f6018d433cfc7b404a7b58d7842010229e6e35bb68d5d0afa4f89babdacee39d4318fcdb7b7226fb4810528907210cb04b7fbb51846501555b1956f99f0fa0861a07eaf09b74ae240b0087c0aa69427e37de5377617bfa0877260cd810d74d4e470d2d4c6ed85b24be51357e296552fb2c61bbcc1884d2f08480012ceec10c6c9a79b24d38298899df81a538d5cdc5257937ee86db17fe68111014751e2538d450f5a1431222f36234ba7439839bd1be6443c5927548913ffd3b8d98180b8e713ab1e0b13599e3751c41a94d5e11df8c3c9be6a36a78ee1b78bc6095d70de613b3ac1f4a62c03ab2f13847749f1630812ba06ec9636936394d761f5e94d28aade1583b674ffbf9e9cdfb3a9df267c5a85359ceb2faa62eb03bc7dd952e0bd02061c7fe06794b465ba56d48072fb37a085158b80995df16a82348f005648b018299b979ff8b49b314b2c0c711e704b3649690d95e5e7a7a1320fc3db4221ce2cfa1c7468001f798d039aeea6bef9c70dee78052aa6ca1f2c7bc2bfef61b78d58d54a9214cae8f9a12d0ca2ee285ecb09c218bdc4ca8c3b43dee6963a497bbf421262f7a08eb41544673e78cedc7e9d643f66e5e9bbed3dd2017d5ab0bcb2f00e7209b2018f0707f34ae9e8950c61a6a64fcc9a58b42a06881d367b607d41c3f72bb625a0c990984de17e2d1b085d3a36421af8246483664eea6d868ba3a63fa1354d1957a5ac94afade2c77fbd1e924c768d47178a26c3cb5059c3520337988ad1fc2f5e4e941f8d9335cb3adcb567c1d6435da1caea31b3f20b03e176ef08c68fc2f0daa467164c77c33a71bfe82d6a6e716890614762837b265c8ba49b50bef07d6060b5d6b6c2922fedd6ac54f9cf4905575e0c5ee436b9e0228d59a85459268e1c247177d2c7f43dbc87d142797ac31466f95ea7c127356bf]),(0,[0x1f54b81be0e2af80689341dc6c9673a9dd6debb2b1ceda913dff1e6f5a14ffc66d1b85da41a79f9c6fe6183b66e3d831de131575915144d01e89f304fa3baea935c6c479ae86c86871533ba814e1c25d5db997d7748fa84ff093d10f682b4643f8cc057623c2b2c71c99f2322e9d57c9232f2ccac5c2b07b0e9f4c6f6383d8c6395e979a5f4278abfd263058336e8e67d68cbdedc3b03037253cadce94bf7d585e55714e1f12febaa2da7a1955067583d798825f862fd0223b06b1c8b115fcb0846a3e154baaeae96ceb5ddfe85d01b9c3bcae50a2c1c85e7742ef3e42d883652646b1baa529890cdd23ce80e2ffba9339456d32341aae864e7186ce8cabd65e90a0e46ea8461c87b7005e70f33114e9ce7a316f2532a8bc19127b82484b2699d136060e130b9903d810df3e559e7770ca185cdbe7c402d56911050ddbe030ffa4844a22287c9b8ab657a006ca3c689db53851bd44d92ec4593087f35b15559f194321cc2491c30bb5495420d5a0a9c970c8c173975e523f5e3fdab62013a22c86638cc4d5a07f8e8b964eec49e354bbce06054ad4b8c86fda8564923e56f272365285d42259cb07f2109ab015bce07ee0675c43262c691735b31b1d657f]),(0,[0x2ac29074f98faa491cc2f265d1ce87663ca1ec8cf3d61170d553b95756d422f251bb53c3718cbb9a3b8e81fd750e9ac1567f643967f36f45002033c35e8227640728f3561f6c2cedb23c547dcc05162f2126013c82e6cb8d8e67906178af523b030947fcd4485f1c6264175a14a3661e0cd32d1a3c3f88288deb8e147934ebd656ab3b1f01a181164710d3780574c122d9d83171fa6d6c6d063b4418ea7a1de0e3e646e0ce28937ec0521958e287ef56a1197d2591ab1580465f50f31eecbe885b9d2677d36301a3d0d66150870782f1c5e9a087029cd652ab5fd556c066e0ad6f1c9e147ba2bb0d377ba5f8b7bf714fef2df8f692083087319cb927e42afafe3cbd76bc3d96c22b98f364299a647a4b5856c2849befc50f9683956a6505def69ee3738ff1f43e41106119572c2f721cfdeeeb86ab316b34d94c7589a3fe4824197ff66193493fb494045a1f01bad3b2f177e2c1380c4bb01c857c90aa8ece020f45026838811b07575a5b50fc26dede2418f6bbfd33e2736b1bfc6db7231d6f01faa9207688c5a4dfaf7a78296592b9579ae9207023370d99808fda6d3afff1da8e52fc777dd378760f6b80ce2410fe0f690d477aaab3819ef26ffe1db367be35c4ba80e40ba269908269b2ee4b43138c43489806ace60fe6e25254285fa2633eba2e7fc89e656cb7884b1b8919c4ac678f13747fcd0e747e7036eb5c1ca03a79a340c0487bca857da3d3f0a3118af38a66ab79f2ece1f6400dfbc02a4eafcbd7f0203bb81f561e5a431c687022beed53b6c164cfcdcaa1ef0b0f787c0d7072a8bb5a613c2c366253d5c9d6ec3be381b8cec404c6ebf2a4cf354749d7017082b633c0da9ae3cac52ff]),(0,[0x982735a457945f59eb0870388706b71c6f9c8c939d48d758da9570330d4b4b66177e83dd6ea1a184224f50b9580284947572be0bfe07085d3b102995fe4566fc3958efdda3f86c01a2a86e7efdc58bd9ab9be2bb578afdbe2809cfbfbda85ebe7b9913c68bebc5617d8ab8ea5ba7c6eaa8af8aeb9d5e3bf42bf23e8fabd9c49de9ad95f7534ce362ca7c10aeacf8ae46e7b99c5a6e09ae4f902f8140098effdeecec33ccd2dc34bcbcaf36d8937d3e003a60be6a6f348c4f597aa2dce00240ea9abfb4ee03f2302e177aad7a81a166cd40dff868fa04f066c6c63f0f37012b7afa7ec398a2e21b453322cdf09978d2b60d655da6eb357b78f97b514f14d8c7fc1c1cfa8089d5198a16e97f7adde34849985dafa15dab1325601b70d8e62d89a2e02f1fdf7def6fd97539f9666c3d15c3a78f658e50baecfa76af9d44ab299138a1413f6f6f00567a1290e8cd6a1bef26a404823da53d253d21594137e12626986a396168e05b7eb6a277e49ffd1c418461e83edb05cd8cd697ecb1c5b5517f]),(2,[0x6f31399c3dccf7e289211afe951f15efeb4456c9a32016ec8edfeb0f038bf7de57941d2b54782829acbd918f06fce43be3c5ed06aebdc61e9f482db64b12ebfdbca339d7946a344af7d622dadfa43eea1f8c5cb466ae0acd4d1909810991a6abcb46b691b0e28bb98b7ee601b95036663f956a26654f70d392ca80b32227da1eb2f26d260af5f652a9835df74a791dcde9e79da6d7269b6bbbd91786ba84675450a33f967ef7025f1d931fe9094ecc0f7ec921d43399153f43080d14a9e66d6166971cb10415256786246cb1c576d387294fbadd58e8be09fd85dff760873c4416e66403495e0373d1e3864eff93ac105bf9e24aa4b62f884afebf70185cc864baa6d06f2f08d607e78b57326695a9f45e4061aeb08ff11516c72bcbd4b410e394eb4c74159ebdf0369dd81c98882e5326290c66f7dc2eb159147bfafa09d9161205f34b6f152276d536f0f87d2bc68dec984c0b6a353e2af6b5f729079d54f15e386e8585e0bc1aeb1430da87bca6f33b58b5f2aaa9625bf8b289889f73f48fe419c2bf701b9c8756ff65607270dd08ae6533368309397c16c1ae1bb32f0dbcfd4b794ed8ce718b293f869362c01c061f88585136af7455f87ac57250f253068d12fe34907794c57d00d7e68cbdb1d801c3d386f406c46ea5f20a63b820546f3c6ff3ca780e7bf425ba844f9ffab1559b0fe534325a6c983ed674ba17c5c905b9bc702adbb08b00ef918cfe20adae55809183f0de0bbdb85521f4beaaeae065c494000cbcd3a1db080062594bcd5895f5b1c7a247c3e051e2ff2cc8f8e7518ec94e1a3e10bf7f1a5c6aa79d0e2d72c6d22e295f1d5870ae64a04dcac401bed827b1e81fee79f9611e96556c9b7f3913f7fdc9122efc197c3cd3241d6f554488a0cd4842eaaf224152bd8734b6510d9546cc82090f2bb69b28bef64b4fe25f8729e06a50573e83d5c26519314bc71fc825ce7163594a93bf476a9631d58db9fbe4d37169560aaaaa3dc668029ac1d1c4d718cf5402835b113c58c82d5d480b3af68999047cf84e85cdfbe08d3c042d58e7efd7308d7d237ab1a7bb5cce50a290f6831cf5b6c9ad5fc012a287c29f7d647c809cd8abf0dd15526509f6e65a32419ee8dcd274984c42ec88dab00f455ad0ebd2c5c6d524d4de81bf2c2e08758cf01c933838adc5a5023112f36eed26fc5d5bd21762e26c01831c3d4fd3b964ffd86596229f2ddd271b76b1b511332f2071725e46bf280ebd8d35bd3d2030305676e4094f3ee736bf58f5ab47f5e02e8b4411551d9ecaa719b61c6b13c3ddc0c48b328ddce75dd3bb8429de2cfa63d97be7ba3f6188add1e1b50f56c34acc0d1509c6d48d31843d3ea34bd16515fb0dab5a2771e9d78d88346dcd203e068eae3989f905adcc6610a59d23720f8febf45d83a5445eab780acb37df42025b23c3d6b55473f356b5fb0b3e185814596c6e3210b57f2a2babdab7834f242b980db7dc7a127b2b49f3609e81f1699e090764e1a63c52fb0ddea8f73cb8d73b10e2c53bcf8aedadfbf4f62a128039f4d31a13336dccc04a51d8a3b744787dc51f54cd5c90a1b621444aa35d4a9923c94f183414ef6bc35ba66f8ec8077268666018456f653c671b6b34b2e45c3ed4dcecb8ae1d1b40edc169f82a3990258b7a942a7232d340f607a09e9a7ac05b0c74cea7c008fecf8592db4558b68e8f24ef578943490f58b05a257fa65c81401d68d9d567fe1a3e36e5850de574a85ae5496c1d69e723c3a65045dec468d54ae39b41425125737cbc02445b16f838ad900e9694d7f6e2867d8b1a164b1417ea432fb6ab4065e6734b6859ab16460679687e0ff0534a0a755a1c71fb083fcd2d9c237928f659bd98563208ac7cbccbce7e50d7b9b053a03313c1df54b48053b640a483dad5da0ae045212e0d5cb30d310499df6f0065d1297eb139c2bf409761c4c736568b6156c286b0b1d92b49c096a4b938424a4955c2eece83d3d4bb53544009da2ff33f3481f79c35175601e3b29ea969d780c9ab8667fd6da5cef61f3414537cbe8b3215a3201532ca7af0363a6505610ebe33813bb1eae1b2ca91cd2752c0da28867c7e9eeaaa8a432180ff848497c14e8459e80c87e0940949deb6bbee909e62484cbae5cb43e04af754c750773cdcf25b24d5046ba806b3e75d59de82751fb913b5d1a15b8e141a4a03a1a25e3de3cea32a57227ccd4350899485e0f38261a4840a1e1fa33f50ead58a8e38d0ca9ed7e427c09911d64c26c1c6c1f1f54c8b4a76e64ec0812e195ec3b2826f75ced2071b95ffaad21bf,0xe69ddad76f4834c9c3748124abb6b7931a52e99da3c5995dd31b620d8992dc698556860312825c6e57ed158e76fd68e38e1b03e69449be43131754007baa25a6fe8b23a10b0408045da1640c91f188a6766249d1c02a6a031b091111908c57a2fe916f622b304013283719bcc98e8e287833df3dfde8e8943e36ab4bf3e77d821e512f946d9e924f8af09a8da9a754b1736ba0c468df1b08db935e08fe6f4b5772d4e704c86806548feba31713ccf99a18c5832f292d407623c4db4bfbc6b6dc51f94947824363eaf2cd3a9ac9152c6dd2aaa639932c20c6e98e1fbfd3bb4dbe5a32ddf219df8facf4470808bd588651982c709f54657d265d4998ef6a2f4092a69dadcae866964278339b0f0e86d538301f2b39a52f3b01f7040f6152cbd5bff243e3181de179b6972e443cfb230fb5bb866d928dff5ef1684b4cd70fcdac1f987d33001da3f6c5dfc7f6e52d27ea66431748a822b74056892b5383d90ea96b4a5a020cdc0635892f3b3bb7b461594f1e635d74c1a3ca1cc63257bcb0018bd296aead6d62650a6ea88819d5dbd4c3f36d0d4b04ebc4a665567627dfd3db16187f3df4ffe70a67afb3fad9e664d5bf6eaa6f8874290db0db6120d5d4b2db29ea4773af7bdef1bde96d05f8fe9a8a6e7e6cbb68f6fa6dacf18b48e0287271e49690771ede482f290218a5be28b82f8294d5a4ccab17166eff6149f5425cabe855dc541c85fff740b6e0165895f19550d971e66b23570e29f00aa607ec42bac8c5f9175f4250bb71847562ebdcdcfd60cb45e82501376602a920c090dcc88ac87b62a8fb11937f0238f01f6245acce49184a7fa63bd636e5d1198646ffd397c13024ccfe82054a4d472019b802560372f955fdae4354f2a4352891db3d80d0ff12669f93a95b9c5c8b492d9280e1d5e6859fae597086021de824e6d6b2f66aeb63f68989d6b2d9dccb455a61de4a645522f53a355d8aca41135a44fd024d44804da8a7bcc4d5def094d057ce61525331d30c3e4be0121c52beac2fa5fee2d10366ad591ebae77eed2e93dd5624fa5f8f5801b2bdefba3cebdac5bc4895d45cfdeb310f8a7107ff3a01a81f7a1f12daeb199e46b25b869d492970bb434703f8290ddb10767e79568d38b3b0e23c9a23e80e1aea31057be3605a87b0e21cf258a3f22d609cae797a26dcd70303ec7eb37040fb70722de6da9647d1d4e15e735b6dc942a840986572dae5987b31343e0cdd1205b568c5b19613d61140b90e79d80de779e840ede59433ec32a436433696ff99f1c239ce143d8e1e6cf20b46ba21ae77d18e878c025953cbfec7de1ec5810c57035c641a704d0b87158637b6257beb24513169c3d0c36a58791905ed65eab860030b5f74b44fe244a6a4e63a90315f4d9afaa1a93649df650063d38c3432f618d0d6aa6d412f705c4ce387cc2a9af0d7cc3f92b6d3d127c4dfc24e699f3fc9b4830ada837a79b27fd88c72bdef39d4ba63e579ff4803192666bb9b1d64af1f29e611a9c684bf9a45fc0c80fd0201f2932aa0ccf1c6eb2adf3fd016f2d413649dd6a6ba6cb8481908391cab5c36459397d4950e52fd25885b7fd52214ea5fcbdd61850a068798cfb73fcc64c811ec54fb59354fcf6636c8fe101de4ad7fdf22f1736f950714cbf4286d68f59205d27623ddeed80030567fd10852bb4cf93e17c0dce666a66646e41e686759a9ae0c19630d704493c3507ae8223f33103faeb172e01790392295124c93ecdc171a1fa634af517e7caee725c06c03a02c7f57ca4ccee54ea91c8ba9fcc4c7a5f636a259a5c26ac9659e6f871abf,0xe69ddb5eaf4e5ff3e1ff9a7f2c9665f3a28190a03620c2e296cb2abb53c6054514f813e483e11d41592bd0cc4813ed0276c06f2ca165665f2f747111c54574acce402614bc2a63072185def1b056893207ea55f7ac2d2c77f497c53b7fb47cd93dbc167442026f6aa384652196084efd6ddebf6023fdc49953e9e491e65476e07c8eb3ab2da9b250f393b025bcbd546872e7486769b4fa4fe299c94ce19799b09492e1cb0a31747cec4a975e6e9788d2b08e7dbdf2e136320376cb9a689e3406d241458934733d892a470a3953f7035a5a5de6dbecc9d42ca822a90de2f1def8bf1905b3cd8a6caeaeb9c27de678f116778b4e6a7512e800cb2f58d61cc621872057e2d42d81c0bc04d6d323b0682b43e77d6e8b5f7b4d73ca9432e3a6c7346dbe3f16318ea749917a636019ec92d36b993bc15dd38db2223d7c51cf85a2983f26e67a60ab46c67f60ab80263d2c95184814e61fd8b72b7514aa2cd42af365b87c829f847e7f1eb281bbf13f7732f96203f011d13b3bf8631e2a9fff3e85e655363ae6d011ee8e96c23790a753fd03bb2d582349b454f75710f81478c0a26ec265c48a7fbf07e248e998d7c413e45cdf5ef7810f65f161e0bf9fc8697eeb499607a03f3f3dec10622cf199cca1116c1760b4242fb682b454355dda43d6adef56982434adcf824dc993b681e7783c8409e8c01d26737ec0fb3558858ecd08d9f8dcefc6ab1e53c774bd60f92f83be2d3c3f6dad75968deadeddd024c1e6f2ddea9787f07224419a2772e5985dcc1bfba1320abdc32f71025ec6dbb4796d19ffc33ed5e58475d8c314f922f0eaa3d32cd3f912d27c42851dad35927e0b999a955f2a6ccf9d48a36908bc3e3e7d1dfafab12efe939f191cde0509c5cf1e129321e2ab2991dbafabad1e25864e95809cc69cb96bcc5693ca15ecff8206832dfb357ff22a8d1cab05ad1304c591e3b4893ca5711d15b09a0cf02e5c49918b7ee27f0487697a880c89c4f4d738a49a5856c65e37252f8c8f64af9a77fd99705f2afaf736187e64e2de3bfede9361ef88a0f8f192c8f7182e4a1d83e0c644f605cd92d4a010f2e202a8c42662f114627f9dc8da9b8f9c33f1f2670cc0f5a4cef58e8c762b272f787530f56f5b1f1c9e28cfec1664c36acb516615692473e0277e6f68557f119f15eb50107e963297d9c36f728e9049eafc20cdf3dd77ac23f14bd5260c1907c455018bad993944f81b92e06d438fd75ca87cfc06bcd2013780b35c7f2b5bc0e30dacf2410c602b0a0e639d333e19f4c4cbab87ddd65ff1b283fcdf55bf2b344e99352a9d04b8da73ada6d15ae8e162f0a922de16a6e3c1089cd3c2f1a4717d7dfb65310433fb54b6cb1173ab00fc4aba8af61d21350c6ba7a5d49df6290a75ee2d9f7da11be205626e2deb8d3d98fa2e52360c9bb6bec57809d2f1ac3920b5c9fc04148f19d029e9f2c58bc946f033d805f2fb93d7965c19e353061c463e830edecf793c0293d21558baf67d330cd88af3edf62db7450255eb14e89e46d95a135406cff5e7d87c898378b91e9c8e769167384765068cafea7962fbfd726a86c53aec3c15982205e818c175a2357d44d765c638649652e3dfb393b08a8dbbd353ef1944210a1dd1076848cdd3e56ae998ae5892829d5422403c0df5d4a50157bb28b9fc17148892a367f99d1db37ff8d6d880b10698cc894b7a08bb1ed37e1518e011d7d60790ce52ff31b5232ac2c53b4643e1f107aa11d68063f0519d77eacf5ba8da73487537d5ff751df799df2422493335daafbcb0e8b7dcc0ae34e0de471c2c429c1b3f,0x2119408750f893a3fa22a2c22e32920d63ecdc6f8aaec184fdb337388ee4abd34909a956e6d98f00a18b66ef159986f3fc1bf9944e29de3a7ef47da635725a409376fd6cefec94d27d3fa3de43267368a3a18cf5e3f2a758816266ca4b3ffba9039ea9cb2840828ebf2210ad1ef4a974f84fdb757205a5a6fe51b7eb89ef697ed1653605bd563bf6dd2a1060760ab7495a82ce66bc2c320e96c314cafa69d9b4b83205048556274d0945b24f43e4610aa62dae62ec815c53a6b4f3f9b9a72d80655f4f9c76df53cc7422c1dc846fe71c7f8fa00cef46143aff42e1ffc02edf5d5a062e9d8f767074923d2c969c29283e99cd7190465e7348e609dac52b258c9fdd695a4651ffe6923daea888a7e28edcf29a7a3e54b199b3631f3f48688ccd0705477083cbaddd2fb6bdfb222121f85d277b78035b85a8f6657a00243012da8184a65d33de03e3cf2c49439f300f90246b69c7f1582720729dc9bea5b65063c01b84aa66fc6912e3c05067a9d14d18b019c8a5b1d58f983bc112c54e878829813aa8dfd44fc81c26dd838b23ffc3e4c743fe27623f974e0d95d0dac3fe62f650ec89f29514c16ca16775102d1f9cec685a1a6455107d23f3c122ba3c08a75bf17c63daddc0c84cbafafe74d54c92a6c62d0c237bcdef8d0bc08bb6082f08e2b68c1d20b9abfe469d0b4bb6ee6dc641b10b70cac2f78a663842edfc22bfbb0e44550b514c7498de3fb5978420e35b21e463f9dcc11f8232086891bcc15e4d00902bba5c8bad6ff3bbd379b025a5bf1a116c62e0f988cabc1ae976105b6a569cfcb29b848cd24ad793b8f43ecf40c5b04d34ca12c3b5524473d28ddbb12a05ba3d65caa90bbaccf665c42a8c6cb4bc82ed595ca5454f5fbf29f6b8d641650a4423031d186c6166ed4c30a7faca0ae6e217996344a4be5a5f1c28c41a9333bcf370a953e9169f80bfe27e0215e6e2db9543e2c12ba38e98ea23856633776cf2efc8a0544c1c5f5358a8b86d2784b5f94b6a1ce4508a4aa2579bc7a4412fbf716c3c9cf0470e0421f381d5a921ed346517e5f602f7bc766a7990e05ddbe5ffa460fbedf88f10d4d9b89dbc3c336c139f68fdb8f2f36c3565f689e511054c601ca6b63dfb7e73a05680f938ed30cab63c7a9b7a4183f363dffb3bd8851072e0e1b8796b9a7a39a13ee3cc36ef3eaa66bf7e83d87f565f4b41560d9f863f6b5d29da2312568b80ad7c97aeeb7835c96edabe6d0f54879a852ee51f7d5914c8b416178ccdcbd021ab225bbd4b9ae293d66068d1f4f2fb810377e3b94bf]),(0,[0xf4820cec47aa11689d3bb5fb6b572a361759c9360a7659c1fc050980b6ac95e2c969282a300f09eb0e26016137ddd1d06777316251f0a7810ae39528a4f0ea44ee1158ad748ee6260ffe2fb70a20a8ad21b29b5fc6956828f18c7fed41b784d20590dae4b4aec3abb5b2d51ab87004cc9271786325ca73dd298155eb4ead9db0fc860e702b5b5f7b32c89c816c5766cc7bca243905f5f17a277cc0796d1dfb75eccb7e69c03ace485d7375e315367427444f5d1ab70c704995bf4fc6e37dd5bd6fae11ac99bf467c2044f2dfa83ca2dcb86adc857d6970ef8034131aad5b42b5166020d0f8a5356a82b132c10ebeb6db160deca709445a1b8c28e06580659896d5cc6fc084832dae2b1aebd47ee5823417166d4b55e971f436b139487bfc23883e7f5306de4366535a9e17f5fd182e3e5e36190d7fe1c91ff4f4487dd86bb1113a899f2116896b9ff7ea9e8e9bf3fcd62b37567ff7013f41253b1d2110c2bf954e056ab732871a723375ffa6cc5f9cf83cd7a5ff6685137d14706632dda99c076626da3ac1de06ee75f928a65ed6c106f3f40efe8cde0c808e7c8bc8715c2d632960d7096056defe5045b47f105ea51721f56232c497975a9a48e21ec25c816c5d2e94dcd9a3dc0309f47fdff1040fa0bd9e5b8b9a54dbe0fc389b47313d5ce79f256432ade177b0375683c710a06e34b20b1e690f82571033a7f15ea6d5e4e7ff98375a8c866197875944a1f92f729b305aee3cac52ff]),(0,[0x28b992f48a0fb8facc9163c999ef3e5eabd98ec3b3a9308833794f198555c5cb03f03f0c80e3c167721694c4020ae8f1705f6357daa67c2cfa69cb89129c23ea30642bdd3e9e97064dbbf86972daccadb9ebb909fae5f88608f07d7ba9e063799324985c279cdca3d403f9c90e9333813152940466d505a5df703eea638e5921e3dd8ddd8011298cfd3197b4ddea1f7c6c4e3acfafe2d4439173b4255b3f3507c8490eae551703966660c18c2e15d3a5cd552772436e432d0b472c8662cf5d1cf8c6290114937ac0c1ab7b9da3d48c7d0c68c4293c411d0d4834f01a1214983fbd3f0d0c32dd0f49071358e80d6ba8f20d537afe4372614d4e7f6b1990849f515e8c109a6243c89018e0079944ef414af06f0e19eaacdd5914ecfb9c9dea6ae394e70fef105dedd3cce49fb69e0076084e9aa859ef4f41882d7a7519f1d2a548f870f3eaf7df52adb0953ad6b698f4dc3f0685a5a8db8042314a0a83f6bf25f28135ea86f7c2b66e9ac9e2ca3fee28cbd6dca14dfef15310548742df407f3c0287d2a98f95abe7b5b5145ec47c671e5ca7fb6a9593d971de215e6d554d846e866dacc6733267b208eab023630e575f2f2123eec852abfe3f1a08878e835fcb87b8f5c3dc6452aac267bc7c7994fc14785c29309e98b173868734921a81715068c973e4f6f6a0b17a3a6ad263ecbf9439b150e53f24bbdb983ed802423feaf82a2a6b402201a99925dab7026e0e3a2a45308ade6174529655668e52ff]),(0,[0x4095530ec7b76262ddb17a12b0e84533849725cf8826295ee91b2075d2d8b95d49cdf3672646daa9d1d8a8ce336a12bde1a4da4860debf294536a97b3e0c883cb4b5ae419c869e1fc8311993c907c86a0d95286ad3a3b9a8aceb91d18a0d45b9c6bfe936da8096ab62d58294b2b4eebfa7bdb76b9c2a531dc3a914016e467001f56e0dfacd395c41182c231ad78bec9f83fbbab56ea8d001d43b3506f2fdb8c0e2fead1ed0e92cdd253d7e7329e90861d548b48cf9d33b80c8e0dbc15c44165d6551d463d0f143f7e013592d8037b6beaf9e987cc6329b4982cd3f838b6789418268829901e5a12e354e5ac26c1696018be8782438d61674fc35009946f2e3879531a59dfa1d0fcbf]),(0,[0x37b64447aa4a063b1513f4aa968e2606065188c0490cb1fe4a6d586c20a978c1b847161f24b2cdd9a5d2c3db46e2188de8f73031efe2828468bc1ab2037105fd18c0c65f1c3719adbc00a2c44dc453b5de1a0c6868abc574cfd87bf25a93868ac0afcf2402929b2585979947e1937a660f9b6a42e45b09c5874d61f6bf276e0d67cf13575ed5ef9b0ce25fbfafdf3fe044e6b5785f24d41cde3c24f44d741cc44811bf1d5fb36a52ccd6b9d6231972335e1591c299e4b860dfe835197f]),(0,[0x10869ba188313b8c1dfc7ec6e3ea178279cbbbe81faaebfef722804f3f95b1f26658f9d95765143221e6f6b696d18cde8ed06ed1db59647eaf6a94d9dcd00b7ada0e6a78c198cd0f4bd27e6103be399fb26c1253a9e0164297e2b174b6500e0f0a45d0706262bcafc4f5c5cfcb8918c75465fd3aa7772c09560fd4e7098168d621c65aca02396efadf0adad9069d6d486e36bfec7e2c82ca8426ed97f775d84e4399afb0a43290a865087c811858acba684d6a30fe530b751b1c5535cffcb9f769fa02ce3adb2d16fad06367f65970ca4f3aa790fb6a374ee283ef89aabcb907c1d56228c55b228346089199b80e3e3eea2b6240ea0a552845542cdda8b330574ad5c850b63967fd2d48f89833a36bea9335d3dbfc2ae9b08a90bd14b9118dc78f800ad223a0ca04abf]),(0,[0x16e9194233971babb5aff80769e867b97cc5406008216654ece280396a5476bbcb1eb0ad65d3e8335ee5f43813406d8e3ee1c9f932f94c24ff8ddc2037e083a9f7cc568e10c0a06bf3246add76d794e122815ebfd704b241e776642c67ad4be3dda4ff3a12fac05d99d2ed22f77c6c8ee3b0f4913a8a66faea28d61d87e24c5172d2956b33540f9329177cf990044e4115b1058accd2f5c60aa0869ea403f18083b32db6151c21bfd90e25c35766abbb984c7acd69b4c747fba96885cb274e278cd20a8058c4b6f947a4272bbb650819abcac65cb4bbb2c4becd54593d477fe1c64ae66cd5caf6ee8142d2ad3c12efc751d997f]),(0,[0x1dbfeeed9f1f014960522e53c39905fad21129748b639cb51e5a3e575e9b9e09db675796aab97361549b7cfb64865892b6bc65d5ead893dd842decdcbdb257209291373878a7389639569d4cc80f1672085e5cec648dd3ad7fb9463f3abb2e063b0c2288f1253181fcff8bd5ee1e0cd80e55237e0fd4b55bc4d18cf27ce199047b9becef880fb190d85dbab1d8e91f09fdf944afca0e002b92e524812288ae52a3235865ba61cec98bc9d36242bbab644af5a76aa62b9674d5e50349bc2e280e983f3eb7fe4741ea4c186ec6a13f31d947ce2f4066710d35cc4f95ac39928ba03bf3c12e2b198026b927ea828a4404ff56207e996200e27bbbb6addeba0fcd3efb564b7da3d38a9613226503640839f6fe7ea15e8cf5dfebcdf840ecef6a22005d744de3c02e743e74f2f647071699883c381c1f6ec63a5e83543115ad3913d66653b6cc152e392626a2e59e824bb6ceaefa571e22d59e1a2e1be1e297126470d3423939c9297985091f748902d20ac0bf0d58cef5b4c3640133c3fcd93dfbc198b49f66c11327600ba90ace4974a54b7c38fe8af8ab5b4756830daf75efdca30121b9c2922776f4ca2e8cd14dbd7160a3946f4545c2cb14480230bd22b2ce0ca6e2d9ec5b6ba3e1a4ebe4ad31d93139a88084d40edb9cb02713a417f]),(0,[0x2d616c35e0fcfb6587de4752f6d1a48b1c89be2b887b2a72bd46024010a9ba7e795ecfe183abf30083a6e2566f56563ad2b2b39820da39948437f10d8d77349298863dc711a6bcd620955230932aea3d56e9bbb12338f4be5ad06364cd9d52ecfd2fe49cd1b6a8ddeaaaafffb5888e0ab4912c9ca2adddb24b290ec72eeadcbb1514b6dda1c2b66084bf61e19451ae73ed221efa12ce081e8dc43b3b313ce4532684e7eae50e027a5b3b596806bc8b20b64f0f7c29124e5431c28fc4aac9b272e679a02a058ff0972b6e590790c7284214f16220c9ba80a361e7368f6c78b462eae5da438f3247ae34ef31e0d4ad9de502bc13c43653de0ff2a7781372b44ec66c8a57c56a9a736cbb42a73c240be30bbce0fe4e6927e542811c7e5a2aa9af9931f82f29581bf8d00ebe4789ce5b4da0c64c9c72d25aa8119a8db6c21cf81373bfed24ccd1a5e90bcc45e4949e1dd5767fdb77ec70297eb4ef6677ee2afb76f020d3c78e589bb16246296d1f556e5f086098c4afba55f0050503ecdb1404138c77d98805fb7f749df90c597c8285b606c08ac5e16e4010e4800339bea8b772d04c78e74852c1890a8ae4fce987e6b13f5b4d8204d3f2a20d5e3ceba708d9bec7a25cc4df4a8278ec91f663d6b5f7838e2c52ff]),(0,[0xfc05235b3630c3606261a712645ebadcf5b7145895c9e0f0a478e7931eaf49ad406af017b7714cec7e741a44d33896d09e7dc7125e1b4e499426b22805541bc259573d011af9ce86ccbcf2843e4576ce4632e218a20d783aa6de0ebaee1e5cc2e5155d105693197a55e720c7152f5826d32f4a8b397bc542d5307d508f2925f6d5f05cafdbea4379d9ee1a47746128a14a0265c41c9db4f426ef14fc85bcef040d2418ea65acd67e39ebce03b268af5185886651ffd32b26cb2fc201bffe155488524333e14ce91558d229f8574c3536aaf09740bf7d905e24379af3a26fe54e9cc7a30061a9b634c086896d06e6d5f8735ce6688cff696bda996b7641ad60160e6054d2882e69264c9aac9e05b31b8d08c408abfbf6a8f84cb14b19387231c72a29dfe478e52ff]),(0,[0x2ea76634bb3c5f22dca93599f605956e9727cdb44d3732c029945e7b088e22d25c1deebb9f107159ab36d5785efa10fec82fff1934a753718ed735a002a5244e343a1c3b35fa1528416a3c9f2f66946d23fd55f8024900e3f2ed6944b827792f914f6d257c41e04b46e226c82786c61178cee34b79c6446d4d87abea78293205df1d7de6ece68a661e2db02d6490b1ec1817d26a3dcffad3fdb0ac037b4e577ab27947e34cbbb496a46d5987a44902ca5271504c54ea3d33b23d679bca1bae4475b6f17561473c265810395e70ab24630aa2fefc28f225e2651134e7907f880b5c1076ae7bf8a3dd23927be82f2cd5ba3730c602ddd0191feac066f7823ee0229831b6174e771b9968a1a21893940f8a9ed6c338e44d35987d0b93f34783872621d384507733965830c772a841a309ce36c597de564ebeece41257091ff965fbc07eaa0619dff557d6d7400f64226afc57d26f8e21a39172efcea5b78a60003264700a43458e84eb0cfbe109e8c0154a59c6009bb62328d05d31033674393138ec2083de0a660b1c52ff]),(0,[0x4d2c51e2a169fd13954fbb64c7f922d2ddf6e1b2758dea4f2df2c73f749cebf1986ac2e0cc6e149d711fa4d6de6333143b0448ca5f2338de5ff3fcb27a84e0f434b43d2068011dcf82b3f3cb7eb32af4fd781b282519a91b38c5846fbbfec1f0e42be75e7d9dc263190ac35e6ff714e331f0ff1e0e29aff83004f5c5e9ec0111a33892469961c507a06e431558573f6b2ffffffffff7c25dbbb62c52ff]),(0,[0x195e13a8eac04edaf238dcf83d4749345466c8a8a6d639c8ffa02ac89c9260ba5e0bf135d9b9f85ab66dc9e4cabda316b8c318d9afc4f557d92c16f227227ac0fcaa1590328eed55d06eb83527e6590e961536cde06154bcdd13c10465d346b524a5e6d84e82e38ec5a4a5291e5867fed9747d3a6bf8c87402ae6ab24c29e9af7ad01744ce3c2b8d01302a9507647f63cff3150a5be48dbfd960468cbeab6d6c4118aed3e69b6ee7f261389b5c257b5604d7b9664bf5374600106b799d5e41a6bb77beb180d0ae58bcb5c6d66ebd5ac2172e944f1a4bc9c17982f55c8485ff8c04b44310c42bbf0f179d6c749a449dacedb8e0a5487fad6569233c2867fcf23483a451f40ad469adc7a15805572e9803929417e03457930d8c88539011697e264ad11816bf19dcf10b58640c252103c82e23cb957f]),(0,[0x1243f40639dd78092c2142c9636fcb34ec9826cd256fba26b943520c9e99b35ef388c199a27787253a18fc1570329974cb29526d695d01e648f72b3a30178a90a7ab99cd9a4eaf8acf163de2c775c737c00f16a3364a4230d1b83ca7409a9a06a9d37e49c965b76c6335a357f0d6ca748cc87c4b00d038bb7adc089f3749dd7c8801106b20a3b11405224cff21ffd06a38da3f701c21801def13766acbb20564904cef532e6affb5b079c1496af73f3cbbbac5d533695e868f4d8bbc34dd7ecd15d763edcdfbaa35a4a6e39f5c819ff90b1739b9ee82cb04e8872bd5889fa12a5ca3d386d7a2be144a65039066cb4c62238f54959d50a9ea9a96ca218e2182ccb4309f8f430c722223bc11528ceadfa369e684d3e36b445217f]),(0,[0x435fbd3b70be7c41ddbe1679cdad3781bb5319c7f1b0f05679ceb425e689c9ee4567fde6023593cf0821182a411930890418f0907fcfe4428089614ca6d0e747c6323a38976e57371f5677ad076407fe2269806fedac51595d234eb4e53f92838fd425fabd0114a4373eb1b0cbc0eb7f37360845124ec3c2eaa3026540dc3348d4c4f3062af8fa670ac7d5f74599e1502b595477e556fe2fc78f7514595fe4c60d3ef112e9c45237b04fc99e13c7f54e41b2e1e062251c5893142ed8de789228bbf32c57a3ecaecab08ecdb96fc032957fe56781e5e9497af58317ee6b61c07c842a9818a08959f32de0b63fa3413311f663d6b5f7838e2c52ff]),(0,[0x8e36964b9c9d2410e4093bb5b7dcc97b6a6b5a958619d172d3ecf203abb0f22b0372ede05a808ecad71ec1a0171ad78dbed1d78e7cb592b28e94f8cce21841f98a63a39fcac92052f1da779fc483088e21ae0ef7218f942b8a188d37f95fa4aab25810f02060b014d18c97d0b1bf115705a9a8b583c9780ea78463c025be77c67ffffff40c8297f]),(0,[0x38e45697de8258dff32552670c4d207bc47f3507a5cf712ef957ad21609e938f26e6ce690e33c9cf3148b9f9fb3455909a5b80cde79367f94035509d7e8bdfb036f9ce178a53cbee8121be42702838cb0de8a370d5a40decbbdd53f3ea08dc2265c7a06339976a54f73021b12edece784c8fecaf4e2d5e7a9678bea0f6d7bfa346a62b549f4f856dce5b9e9ba29a0f353a1985d23f5a337e2a5d32db37]),(0,[0x191b9d44acbc76c13806e9ff553d240c79bbafd5b660da13e22a29978709bb2bda3cfd1d77c84d064bfcc44ca6d09bba0aa9de74bfe12317e9033f44744e4411971ebf5ff208ef7f5f3680d2a37d603df06124b557937176dc297d779584a4a3cd38fe29cb741aaed94079434c91e0893cdcb094263eb578665a7b3c39b146c67fe8ea344164a67cc1d8d2f6e9b91374cc4aa948d82d9512100f1e38843185e976411f7be604f21387d0f415f330516713049f7818c5f560bb5a9d94b67eab2f21d0548bb210cc2a65b5a4a479284a5b6e955b927248247e3c992b2b3040cf1672c7c716449625c7bbfc1b331312e58fcb2dd4d87c89f038623884858e594e5fdef0105cb0ee2c8cfab48b0ddb5815910b7990cb523067856c5bbd098b4883e32b20ea0eebbe867e7df2acecf2dbda6c48d48b38bd525d01e3942fed5ee19109c703c7fca34a65900dfa726e4aa6b706a6769bbbb2596298c387e054bde13ff97993e7fd20ee4669c990e6b04357596d5df665674a39abfabfd3c8f6516282c1e0c0bf0d79c892533be88374db1ee3012e5daa528590830814aa0991e9ebe35d0e48e39e8714072106ec8ce7091237f2165a585a5c8e37b80064448744c36a7cdc439e79c3432a05a2c29984a1b421316a07a971a30878abe68f028296ccb92b61f62759cdbbcb7aab2340fa775e8bb9e3bbb84089cc17a6f36b8891f491731b4539ccf1186c0af8c92266d503db56b20f91cfda93184afb228aadeb0b51577a28d7772e55d8f058ef0dda2109a3024e57a6edfde9c267dc9d7cae0b4e5328a174b591bad168cb9ad6312ec9e8e3398125136fea871443da430df0dcd6839e357e3f1f07a8f95a6d6a63a659612caeaec91d1edc47f7f8a299b2263e29090650e935bc890ed49664bcb2048c222ff8a6e579c1e2480fb0126cc5a8678b511b746fe3ff0473d83c340c94ab4b4b96b643dcb5a64159a4a9a13dc8951c97361624aae0301da67b40ae25a9c58e7946623690459ef31699ec814a055c1dea8857c781fc30b0d34ae5f2f87c582449aa52785e5dc57f0a909728ce5e0f7f3200c021976319f0080f14ebcc8d545b0ea41f984042252e8c61e4e4c37b0bfa60efe53a9d6a732d19f289b18a5eb4bf646d918fb72ce3b7838e5c6c6eecd2384b0be68030de2b92980de2be76f092e92e271b2a32e6e9e2ead21dd43b1288adf0a06a7b622b61f30504922ccdb3db02bcb95bdcc3d2546ad7a4f8dd281bbb7a2f40eeb45642b7a1fe698521ba88b8d55925aa5362579f3d7e7eb56d48c82a76d888c1f23435c9deebb4705959bd14d931e246bfd2ff55935be442ab527d6df7ecb31d7cc37aeb4ea1d83ed4d0f74067a33cc1079e067265771eeda1050d902c7b12fef508b4ed4bf2b5a35b7f1deacc26c773a3fd9a9e6a8eb6b6fccf277ee979aa8fd19573893478ef7ebd38799ee34489598937d4ee04db9b0610b890900b33f337b758ea000797bfa574492eda16db4451c916691ca394b2720ac1b6dcbecdce00a56930ed40dead8e06ed0fc2a1f06b21e71ba8ab6037b3202e660a237799186d622af47a3091f663d6b5f7838e2c52ff]),(0,[0xb328a16471bdc2d98562a01a40f496258b85c1416cd9b190b0ecd218e25ccb69fd5ba9863744939f1bbe3b83caa6f004eefddf3e4a4be191b2a816f22282a5b2da4e6b323b17fb52003f3c1314f3a6f2489ff8bfc611a33bab906141ef9ddcc32956f7a735ca21d45358581548a7f2b2eb2b604bfcfc01a9861e1352ff1f8fb0abe59191b83f555a07b7a01d3aad6cff5643b6499fb8cb803a5add82cd104903076907e127828ae14d10976571cc2bed965fceb9ecc2b71c78cdbd8220803f7e7e6fca4a1a8d2b978ec085632d41e8cb66bcdd40e609ade23f6a5f]),(0,[0xc87c2cefc3e6241d4a26ed1da815307208d0d4bcd85db2260538fe3244a8fbfe883b0cd406e3aa2a5119b61f3419d233c19e8f0ffae4d809a1d9ef89989b26267e75d8c8e801d47625e57b8d33796237b6dd1b5d750b66a7796c0baedcd251d34067c57e842f5aa8130c9f77e3287d5357db88f7cda2f7c472b7eb5fe5fcb599aa74f1c49e87a6247d13fb80c8cdcf977fb7d507f6d2e4e7efb5f1c982750ffa8f219c56f9393f7666cd81551bc449522be6dbb303ddf6cc75e114fbc6bf3434e9fa97aff5f0d1a02c04522d5adbf327b26e0916fae7b795baac087e4741d229cec6b1a6937bc082051b807a916d0aa6c865b6fbd423638b0e40bda682a711c8284cef9ef5f78b67b0c9786d616fff9b3bd9404e4e257c01d463db6361ef46253c758f6be2d0e48c1a0cbb559143daf36ba440cea5d64f60dd1eeed090a5f00165044a3a27056e190bf2e76bb4bef0bca5069a9f2103b4d865e333dd32d19bef297a7910fb8b2abb54e7989b8ef881725b798ca40b59571df9073b0d962a9168d6d51ee520afef2ddf4e7022557454f5fb8a61325ac2a9b4957c1c7fc885049d1bb868283c2058396fbd45a5fb50c476fc090c64ce89dcd357550f8fc03a6042b00fb1cca052584b228a7c7dd7a9d7af7c58913dd2bd6a65914225ae3320588e55c54dde22e9a27b119a7de39f5edeabf524cbff5f61b1aa36130f4c035f9715eb250e86a003b1e6bcaba81780c38f810ee7793157728ddcc8e7b714358f66c874f830f74696e152c970e0bba258ff938a81d60f0c21c98a429fdb25b1c6eaaeca16cc8a232b1d4ed86297c30a00aa768d8f362959938871f52dd6e2ff8a4f5b18ad3ef8bb527c0ad449b47952b0fa9e94fb87e6d864c22cf0a5af674909cacac1f7d4adbf90f275e34184eda92075d4ef4768737d16049720674910a1c5c330904ef18bc93bdc1ed68ddd6a5018ee3d4670b5b9a41bff55e1bc60fea4b2ce4e173ab038026ce9a8ccbd23b150ba863ac84926cb1ba2f1da154d9ad1af1aa5cb1cc7b1914725d41c43943446ed076fa303674b053ec16bbce38211392825eadb71fd9f2ad21a3b46f015ec4c4ee8939d11bb2249c627227c719881d5a1ee02830ff80a37085723ad9b43feed89004d8428cbc2438e3b7344ad56b087b98e61c47220f4a71e33e7cc4d79517533570a078c99691713d528204b44fbb70dd22b86a853a4318720bdc63fe9d5ac835f94cbb010cea2f1beaa27744d05f6b34199e0fe281de92ffae08501956f8247c39b8dc2afbc7a37143247ca2177ca9c4e7c096f]),(0,[0x16c22cb96e80822130003e3a84d167adaf3433f567d144e111657dce40a06fae53358434bf72394406032018af85e1dae4da1af95e598e5afea21ceea329da3afeee35b1a644dc556c81053f4a9d7da7f0c3743b3ae5a5e480d278bfb0dfbd9e28dd792af008d6af0a325838850ad425457ad066b264622bc9dd37079d3c5c4134e44bbb21af1a3b40c982171e17fb37601fa6971fec4fa9b65e4d5f580e00f70ba45a9dab32675cc87a242a08d11a27c42990d908096231a58523a10e0818b3cb0126f41795697ee7967e38efb1d8bb17aefac01bf3728ff74c6444b1f78db178b2d4bb70db17007c87cdee7a035cd5dd30076f48db9e593c236ca6668f20efdd4769975f22e6b002403ab01f19698422ebb3e1bbeebdef673cea5b70356f75dc05fa301865fe7d913b1c35ac74c4dcae81867015b8c393653880823a9ac6e3452c2f8b6fea6edd0f279cf148e9f646392065ebd82a1a77868772aadc783c1b0a7c53a8e9c3e81aa1f4ed09fa2e19684c6dc71fd5097695a2920de4b1e926c208a96a6a2e03a67381befd1d4f]),(0,[0x63a2b9e821f790511c666922f86c63c48d2e18c21ccbe783b884ef324978712e5824670bca84f19d527cfc90450bc964f4e130317b846fbe0d4224aed8ab863045667ecc3cf28e85e896f33c6527c9700648bb7300ae374d117bbcb621eff3f7e7235a7e26ff3b2bccff36d15168a526a926919ea0c1b736d31360844fd3f5f4e547db473bcd510e0b5bb2a67764454f44fbe60d11824e217820b06c99bfe444354fa96b2bf823b3c80f82b8ce5c0a4ac2319a49856f8556049dd2e0fd56a843462af736dccc233f50ccc0719ee2c414b13d373064d66e55665235139905b5dbf3f0d36107e64ea29dacb8ec7c520cdf]),(0,[0x1456e39ae50181eb46d1cb05205679daf11fe7addf0cd5628b78a943c0ab844d5ab26e18034a72379c6827bdea95914082040d22156652c480282705fb675e8dc0f31729f41dce74e5a8f53da30c04dd76b4a57d7b65523a99b2d13532421029acf699e070baf99df593a01218876be029409cc1c0def7f22303915376cb4a02bba13ae28fc3df99246b39ab9bf1ff2fc742d87865a00d6b67d454cc046441f9b1bacb]),(0,[0x2cd69a6ecf91abc71d91a56fa58a78d89326433372095868803bd5e16c13853d5d47d7afd6ae9008b5db80b196e3b43b712d7149d791c5daa733808e321431c1166fa39ecbfccd147402f0f51aae48c46e4747f8eb974c5c4a763ec2218bfc875df3a5f392eb51a0d9f0eb15f4861c4332721299bb912bfeda23166cf450d7c7d162cef40f61837f391152ad12ea5b8198e3a49ec9c89fb96a97f802c29c7da780aad659c78a499f44a171b022e20cecf202c6ac7deba1ccb4b189a7248b41f24c481ce72ac40fa4502b21692adf39c22f3b59adf1081cc1c9ab23474ced04878535cf868d2257b4c4fb284dce503b618ba3870a16a8fbb26f07c12b3dbf257b8e2d7e89ca8d95825ddda46065bea34f0d201232c21d7aedd96ccf0163ae388e068b08ff9b605d8ebc659aabd47dbe67e78715fb626d9b4ee95669c79958699e9cc8ad8279c10a5768117c888bf21e44d7935d05682dbdbb2053f89f6bd3f9b1509955a53b37406f172993ef76cc61463e3b84a8362d51ca35faa89d91c9b545fa5c19e06065d545a5fb11739d2ee83b6bc897f0ed424ab091e618295a0991a6eff555061efd220fe9154b43536e129a29bc2015f63d7dce24ce026cedba3423a8640a1ce1da712ea1925bd9e8dc323003e39c397ecd0b832bf2c39530758a2469699859efad6f22c5bfaee580acc41ad61e06e3e1cc2a6f2d1334378595e770602f4d988d2663ab8d8d827a0f2f1d64ad7b1b93ace078dada3d3141302836ddd91ddd065d52bc05a79a7b9866e36869a339f228848a909de7f313a28192d29b9cf0c43a60209e8f6d355cef528eb3d0d86465f65f8b8b261e88ab75db120af37178319372eb6df6371a113f2660c51e6060380b3b39ae9433c748c7c4802ba7e4c0c5a12663c35b1dfefbdc15c02ed53dc1c8079933bb0cb80950d1078e52ff]),(0,[0x8351058d13e7456aab9ac70df9e6e0b0520445f8cd3923410ad8f347de0f9bfb9e12fa748a671848b5e01b7f5df81687fff44650951c95e4b2ad9ae9ef22f83d837b360a336c0922b0e43f89135d890b70730a43f2f49f65669d372551bf263dfa2f584b3d7b466f1c679b3451fa67153d73d148cac2988c51724f3e61bd6a27797451ea619f46c4aafbe3f627e831f7ccfa300b3b781b7b2f505bb651006a254ffab58e367a4cb303ec8d961b27193c37f2bb72dc2b6c2d5757bf9f7c55692a4dd3f67f0b71d2321fc85c8ac71bfcf7f1ef76005baee0998ef8ddbdc4b380fc3c5d751348b29bbb358d92b476b645393b55dec3a6f516a5e771f439a5f1395c7f81a68729f5406e3e03d0dfc20433a7259422a490845995da13e551501f60a2209dc6b7a8120df85190b5778c4ec6d17fa2980a4cbb206f2c41108826088c539a719324e9b52b5db761720d26e345ec0622537f3fb9ef52973dd8c817bcd81180f536b1b8c90edfd856fa64250677f424d7ca53702c3fda7cc13dab7904e1f59ada9eaebf35ffa814533db658cffba2132c432a3e2f0c63633abb7c3740c857c3da0ab8133e0ce539fbd07210d334f22d36d3281f2b50f8687c11499c5c9f88bd757193dd62a8b9a5ed5c34c2f27c9eb49e22ea330721d707db8529a62eec856fd3e300dfc6e809a5f04e356b64d26cdc45d3ea543bbffd3305f7aac6e396e5ffc7bc8d1abf409b659655c1e8d51ebc045c1eae841de6e8e234d7e3b53927e752adcfb2c0fab922268a08132ae2efe2f0d3888f4b3cee1976b10dced45ef387121c9797713106d48b0142222012b7ad1a41c31324f930392410306dbffc97d1fdcd58af73c6bf6f13299ede3bc98f5c5ded467d6dd8cd0da17e9ea09459ad59862758afeb6d81cc158e76cfc0efa01daa4ff7e6aefa0fc663f16023bbaa55b8e3630aea42794f66093784fcf7813a5602d2a38dfcee29990080150f628736b27b1f6181e14e0a967103d9bb921c5f172a9a418222cab7da39b75953a28d6f2434c1445a49f6882612cb3b8ddd5731bd6c22866d0f0b156af5f6ff63db7a984f4c007f47b80500267fbb1c5caeb4c34ce5ede98d67e56e6d5f77d7d1eb22fde92a00f9654272c2e6175863866912b8fb959b0737cf69a785fd2e1927039dc5a14c431e1c23c1864f58814355fa68c8694fdd227616cb50e91cd546913c1977a63429bb70eaa959fdb77191a3a67eabef35d2d47e7e0580ab7e1768dc2effaa333b3b0444d7bf08b05c4aff1b7c926c7dc274f9d07bc8668573f4fa4fc74e3011e235ad1e9bdae4d03f945cf1163cb3cc985b21e15709da607e88f18be0b60d79847186d39e21405ca956613226149ae22ec6e2c7b14717a5a8c7bc38ca1e366491638cd05757117f1c6c7df94eff0bcae43795bc48606375fb2262ed7e689d51ea89c81316e86025a1dce30540f67d05b0943f8e52ff]),(1,[0xb15a1527cec2c59c5f685f5f9314eb96d1a3012a65d5f4d821e00d53c1302a2768fe68c6714a0b0536b62a4c4b748d12795039bb821817ca178daf713ca7b9b3b207ae2f1c585c3ce7b0cae2d1dca219ded83b1a1cd83f175982c2aa253c8673c47c7803fd452f458a222e2139f05baaf6c15d03aeaa54fe031ae42e40d8d1c1a1ae95d4e7772f97a2dbe1f77ab4f0e95004f4258c910752cc765fb795b1e689899bf68af5c591a995434434884fd5498cf945ecefb4c54701e4d5bf222b0689bdd1ae731b6003f67ff343b5e3ca9a9ee1c4d184e4a285e19aa3b9c752f8484a7a36d2e9159bd1d2953717320d061781473918e0f5c3e470a3b78649c456439f97b159b76bf80e1279942420c3436cfb609b54f8a96e4d0d15abf7997d4c2c3d2e1836ce009195fabe40b1681579d4919f59ae979c25b3bd0d3e9b91775b7a70d039bc68ea58a1c1c2809e1b781232f27af9b501618184ce92f59051b7f0c8bac949aa678b0cc19aadc0b55e3de024e57ae896f29fdf19f660c377293a66613b489b0a7780d9288058618ac5c8338dd458a880c93342891ac04c368beaf95a2d97b9c4c727706ca2df3858942def481dd81475755fcbfeba8c2f2d2bceb119f36d22b08d031016d6997276a0b903ce501df592bd6aee43c346db18b54a3acf609f751952034fa12adddf39a9423c023fa3a131d425701331965ec6125099910aabc944262133773e73f1e2c2e3f94f01add72e09746acb5421e839b1762a223d16de1a7e26f341f7fc91673274447c102ae43b58915273b68c833300a9d772771a1de4c8fb9930c237dba6c12a9d942b24afd73ee91ee3eaf05569b545a4882091de552737e588529103eadf3f0d5fa6d1de42896a862c80778d3aa06e3ce27af932b0b6ad909e51ed1793a71442ce203bea04294269595b9441755cfae6ad741dc2a880f5e2e2e4ab59db38a57da0e8df8c5edb9e46579ad4f2192198ef5cdb4276138394f5df64509b191a8298b495e0f3b6d9f24d352fc47fb7723e14e571852b87350d27ff878c8741a9335ec161ca23e83fe4a08a33d84767609ab9dc4a1924d6d142532c6e93a9e2e954b6d6f7367db5546d5579b0ede47492d32a93509a692ed8e2dd92b89f58570306a909b87d75e5e6b9958d0d0b2202a2cb452924dd1e0dc8c2d81bc9dabf3e53666f1ff6cb9d1300c0b61c4cdccc2c43b6255358ab2976a4fc667641b041ed8a4d562c2f4c01c60c5ee7fff,0xd280ad46e739070247496eae0ecd7d09f86075ab68bac9deebe2c00f81d0218b61e845b415e59b59a6399fdc1e732fcde32416119e76267a5d65ab1925c9dfeba9c718d5e84f805ffbb2ff643c03b7877e837089642159389f999a86fd9cceee8c99e261211e90298f5e3b1b33b03941c865514e310cd6ed47e833de3ccf7a2e012515a7dabe33882281f9fb22f90b3c953999bc9a9b21c6e6d1bcdf41a296157b6d637585ce6007b9d785443c879867f18cedaf01310c299eb3c145b4fb0e16612dbc6bcde10ffdd1ad9ea1c9472aa886b0057d7a5d840fe58c5746c7a4d2df1c984ebc3649b4707718be97d0231a840955763d5b3f28777883e8072f503c46c81d5e22cb62e008a764aade15e9833eef304e3b04cea2e9b6f5a2f8a949a0a0ec6b8ba7395d8fe33f627b6ebe6b133995d51b64bc9284caafb9ab78facdad9260c14aed68bb820d8aa653b8d75ca20669550667e0c591677db8866845d30110dc8ef9e849f61282ce9a72a7ecdd779bf947abc78864720409778772dbf8a612c130a28367799a3887a24dd6f212b68a51fa3dd0ee9e6c1bca85915812225d9bd754bcbce98096ad8afb58803ccf5ce43dd7b0aa6991b427e1d1d6f2c78a1dd73bae968375b8213ab9579a058bce0b96f2baa90c20a48272ead8989e660cc310e2cd4147eabc86a9dad88a7058a386305f9b9850410ad1fe11b65d4fe2613fd292a0973d619cf492272eddddb6283c51155d60b2df543ff46a0cf3bf413de34aee70a24f829a19012480086bd0f2f]),(0,[0x55ab4799004234bc309be4edfa611addc4737c02e6f544c5a8b529c07c2e2de50758b579cae3e7f98b049383b28052077317f60c661135e85490fa0271e9a662ee00e28670f2c9ae6152fe03ee71cfa3f9b8a06144873aa5e22f12f0387e1ad2f2053274fa23f06de7c46442cdd30b25e6883cb695e8fc9a95dc7e101ffea091f7333a9b792190c6e525ff7ca03128a24fca1dbde47289bf968ae1668acd6110f5b4111fd980aa2717e2e4c0c1b2237ad44656865db3cda9a5783d933c36ac2189697d642c2df72af1dca65fd09b73b1bcf0a5aa958a7357c772266d76833c708248a91942e921c4b9969fb2afcc52b1ca0da7a5162e6802f4ba6893daef60135e0f4e11311f8ee9cac8644a370d5bf7ad9fa78e18c96e3c850431b4b176fe063a94068743f07e2cbab1fd499ff564fd89082bc2b58bb5dc9d06c2dcd4a7e51a5365f36f1e8fcf976b6272bee0694500807e3c5f942f5c56ba92e51a29cc1c6f1214dc8ebe63863d113e075fcf1a39e035267da90f40f3e1c137cd88c1bc07df2118c55785fc2b349d96d4c482f9c8ba764d8e93ba1d1c24a3ea2980db73b48690bcc8e2efd06d6fb1ae2050c86e564ee4c8b5f])],
[(0,[0x13919dfce49722a94cfaee334b55fe5c94dd4d2bf4538fc24314d112a361624af8d24eef4769d481f6d2920ce491e232847b4b756b94846f965d6341edd754952ebb1d779c224bf36a8d3d2e6aad91a830d9c9ab4317c185e67a37f4c03767248cf1a8080059ac19920183fa0855a02ba89060f41ecbf9d07311fa9de87ed887ef7e0568c297380cd5d35018bed76a04b2a68337f22c3c4c9f70d4c7f55d83059b6eda154e03b80f7c4f5fb25a15ac51688f4c2820eccc7af11cf8b40e6efc0c2829b68a484501d6fb046feafdf7a31523a4149a27c3655caab69affe8255f79a20ed0cf09ab3b552d0b2272d7acad8d2d8f126f6e54075baf6141a1c69bf59cdf5ff98c0fa8c8ea5d6076d0786b47cd803fe9a41241f9af930d0475e5434bc311d32a14091775731ca4661b5a0c7744333f66dc5aefe6bf132e38206bcba38656b3074d71bf822941a0a707fe459346f72b02df08ce7ada926e7c9f08eb915bfc7dd9cc561061b30ff64a9fb97271c99f081645e8ad2f67832fa39d3d1ffd8fa1ed0521305ce61b8326f2c8b5f6ac13c16d915c5492985bf41b2f3ce151832f6ab1f252ea2adc19f2cbbf591b582cf941da727f3d2e4c9516b3806ccd44e9d01ec331f845dea799946feca577d591e6520d316cb9b225d1f3015d1da787759f7a1a11a538c199a7059dd368b188483abe08b5a40187d34902d5f3d63ae3d8ca45a3f5b2d8b1328bcac0e1c0f99dafeedfc48f6eb4806a534622da25bb043521516c8f8e05832947c37eb2276b8446f4bb93ad9e147aea5a550f7629ab6bdce7f50fddcfe4640ae4e4dde7015d0d89bdbc5dc24db1aab0343026cd1502a20fa39e3185b3c06c4ba7ba328909add082e9cea910c211a208b813819e34b79e1cbedf8509191bdc116a2b38728271b35b8b85e67681e0a7edc2fd4f48aaff4d2f4a29c2631bf25a5cccad9c4cde6702bb95518dc5b5c2e781c027b58064d5e9879ab9ddaf1abd80fb60b0804d3999195c97cb2e511b630e156d056cad8cbe1314ee3da70595e3e63185edb8931d1cdd458b8b236ad7ed9138cfd0d48b8f6455ab6a6cc0eeca5d1fcd9fe59747389434cc1ab702b99aedd2cfb3347ef3c941206786c22ff896912ddeaeca6184b58311418d4d8214f9fb74cf3ef9454cdf93b37eac409ff6d966fb5e82ce47f0ce8cf3384ddf7e9383f37a8e689de2505d3899f96f9cd77a9eefc19521093d012abf6020f91495460c3c92f8107f0a2c56c1da73fc8611ceece66c9aed9349599627624c9d749cafda6ed42a237dd350266d4153ecc4883013550ab74a237ad5d03a29f0c4cd7f07b58cd9100f875265ca4c7379b62019cf7b2b8b93c53909fe7cb9a99919be17887325a8f5bb481f4d83a6dc02b0fcad4663f0032bb215974d2bcb75dceb3d2f0552f7bb4dd6214fe801a649c1c06f9d28d8ce8536e9a6d6200ffb67b83776d8c7bf4d7ad94d91f45101fb8e405c25f7c5bcaf932d3fe0c8e9b366aa641a0071f2c5115388b7510a70f36234e991ff2087b1dfab2746a919dd673f4610e57f429a6259e1d79fc7afe152ec062f522fea39740868145312eed4ee29cc851875f6ae757e819c6f106647b23d712bb4075c6b9d3b56cb76a930245724963214674ff36f49242c10c8fcf024a0b58e78b6e467e7d01f94f53bfefe81486aa776d1af4dc0c4ff0a5c73c93ddf6c1339916bbf0f3f9863fdcff]),(0,[0x197b11f432183f1a8e5b73a69e9473648ca807474a7b97b751a2862d0ad59ce7d74647043b1158757ffa68460b3746fab37c717167b6bc3ea023c54886db45a2ab5f61372dc31ffb74890d517def066675e389d2d8e640037a318fde2e02d1ee68af7dcdc35d7b90b0a109d73f67818a7ae4fe72c80840e227dd16da6c9f539ca338f0dfffee46a7bb6fd114bf5cb5794d00c422b8c0afe913d44e7000bddad76316f4ce43596cdfadfed1060bc5af460895d01aa22f0ddb550acd2ac93a396f08c05d789f6d722a634c0fdd9193be286e7a6c299be6abd9465ccfc5fb8e646a2b766c25da8b994dc4fa0d832694a271083442e96c5b48f2ac68b325d8a6e9df41c2843c4811e54db8a172da3f9018fd1415ec66d0f16f9c3467cb62a06401ed631ee63e29200c86936dbf9dca279105cbc0b914a673f572ea098b1b9a92051f7d9414f625aa7e7cd9efe1e49f51b4a82792c75117f7f772986078d87930fb875e93f195619e4baad4d715e06d4f4dbe9ea4921632c2f0da6e5d2d8c39f373f9f]),(0,[0x772ebda7126eba60890a9fa73bbf208c61fac3c6190a0f1e565d61411d3f9223f03c3fbcf182e4704bed5a329c279f65e0f4321ce20427b5f391e27bd04757a4a04f765634bb9ae667f87db306e50370b80ae6d99deb09f70afa8e8160be74da4b9e2ff356331f69eed68ef8336c3f531717cb2eb5b5d42c2020dfe2d3e8829d8eb440a3876e4e35a42cdc6b91db68f9d188f86c46909eb44d0b10909fc035c637a96f5566593b68d2961b65c11ccb11ae003f5fddb65766954b8c27c45e6116ee1b462fdfbb4b1256325cef9aaf6f499deffe6f1e2cc3dccd688b5af8ffcbf264e7a54f9a42bda8168475fa03e853ea38a6beff3d6925a8fc593e27283278e68bd071db7a71095ab6dee1310dfb834ed21869f722aaba6d51f5367af81328cec50073fc30ac819690cf0776c59c230ee0581bc05fee7afbdaf73c5f55b87c2e22c1b73bbc04be614a434e4dcc2214a613e6ac9f0e6e402371bd29df85ecdc2a1672af1ba81bc8c5e6fd0b435fea4d12ee8838fd27249dc78a649b84790ecf1604f2388c67b9682f39f51744349d3b988d62999cb5d850f2581890c4aa31bbfe421dd3ee0aee706423f538bfc56507cef7095d531afa57e1ac4ffb39af2ff8d7a236b4c6c13036daed91484129fe09e76a132d320c7db73ed8f8b6c2442e53561356d95a1bbf]),(0,[0xbd778e7f8b310409880526935b5e4b266d98d6ccd914d99365c702d91978281b7f3c49e0ee0651f2c54f658a21bc47236bb15e3b39c5b9ed618935b20dec7e9373d434ad8c3489017427cb4d15cd7eb030d1539da1ae36e1263305b707f4130612d248d11412cd9c2e413ba659a908e9705359e98fccaaf7827c596e20cbd527f3943026925c3283768edfa77d2017a1b6e9cb9664d2a3f3c86179aecea7ba6a3a81d4e97b68ea448ae514cd0b32ec9ae20aea28c50b23c57ea3c565ba3cf0fcf11fc77c9cefce6b27c80a094289fd07288a48416e54133542ffe22c39e4466c54375fe840ac924fbee89b5252a5d8a86d38d4df8fac50113af8d3dc1d4013f0992cdb735a8fcd3b7162aa8be9f1d7ea877b3f]),(0,[0x454982a5effdb52a72ee70e763264015d7d622ffcdc93c920b60365977de200c4ca9487f74a2789a2b6158c4e6c682f74329f355a3c1fa57f2c6514367b6ab1b3ad139cf3cbb53171d3d46bc5daf3f9b4e63ab5016e69812e6b691c3396f9c8ba58345b4686a5b10d602f0f590fc78e1b4413b65d95653fda699b03bd6e8b1fb1b626cc3917c193fafa67a89bbd4c119fc7e0a6afcaba51c4a41ece5833c1fccffd493152f7cf357f2ccb65afcc776d39d504613840820abd0a813baed65346fc405cc823466a214fca64e6ca92852cefbeaa937dec3dfc164fe525eb96f5793b9a7838dce676ae1fdbdff2361cceb978287dcb350cf7f705d592b99423ccdf239d676636ef809d896ae6a5d1954c5f9ac455e1e7005b1f595d4d1e7f6d93213dfed1ed0fa38a5c6827f9d811f1113717f002859ce149f71e57cc2fb0b7ffd50ed286e25ed978099b047ec8e4ac7db5335001c13f]),(0,[0x4bfd84dbad8289da4cbcc4ec7aaf336a1c4e183d2934dab7a11e480043cc7185051f233ce96c70f6e61c589e9933020aabd3b345ba92e0e598bad7f92f72bc0901bb3dac415528a54379d6812083ce09ab2b91fb7a3ae3c8644300da148d200eae2e50f45999dadbfc47bb0ca705968548666f7aca24aa1c257e448c0f0cddfe37c48b80f0be96895e89366b28b1d7e2206b77594af0c92d49bdf5e8500fbcc275d33f1c3383262e3007541ee5641f6776c487e51148c0299a776e634cbbfdfca8d907b41ff7f6cefa88e56447bcb2ed569f0cfd79336e249d7550dfbbf6245940c314988b82339b4a0af92de7a32e6793070d36b8df6c03915b0fd88b99d0bc69365db05bd76c5e1c088348db5e135808ee4d5552b527a2b746e163938a764bb71681b86dec9d310b1f7868576ea2a556ec4281ba75b2a3c789f2f73077907b706cbcbfca47068c9ddf5da8e5df87f642c9cd787dfe499bc811c8100c692ba57f1f77a4b556f77f56ae25d3016d3ed19f17c74d0f8fdc70606560000cd4ff5ef08b3be535b4e0ecf1ef98c58c82a23bec9e6a42f5f54efaec8e3a528e3b6c274577b744c50ac00b5fc89066c19545e4248802f69b2d8b0f814ad2674f2db3070dd9f3041ba34d1d40752b1b71e45e793cfc6726a0826ad5fc65dc949bbf4fbe68e7a6f7537b317365c8ce0cdb807595d796154b8cba01b534bcdf4141192cf061cb12822be879a10bb04c6104ae3c6e5479d041167b1051e1b5f019f68b3f1d3210f83c73603190db2e9f436183f54d9344dbcbe968f7fbdaa2a1dc810bca9bfad4b759d96cd15a56a3b9d8a57dc52fb7fc863eaf051afbaa7e796a7dfa47c86e1e05b82d9e962ea12b2855792fbb8a8147300c26260e465b39187aaf70ad3ddd597f6f9b1d6dcd4257e6f1f52604bb703dd3fbebd84de8cc53f]),(0,[0xde13859977da3d3f776974122d014e0b124a57add6c59e23526c42db07cff1c4c5f91ad8ff0e2f4b41918f3b6becdae43a050a1246d97d1a66dc00e6426727fc246b6b9f112aa8813854edb14190d089eb4921fd224c7d734ad36ceb4e6d253b4c55c4d386b588e0e2b845b818624890b455f6180767b9137b4244111ba144c7ff95f23a77a8068b6817e1ba8fbc836b043edab17852463d448d3d53f24d4821e6e2096877cc1e718d338f1c5f840f580738977bc1fb123acc55fd3ec4fc7a057ec018ce4b243cd9ddbf59246343893092072cd45dfed65294e4d087dfb983aa1fb225fc32b3dc04571f5d79e6ac5272d2c8aa0860b839ea5b5abd7d2bd0a7a192ca0ca2bd697fcff5a5a56f1bbe44ae2f6e4d52df64904e000fc415086db7310297ce27de4f5b505db72b1f55caedbe2f2e7e5aba95fd76b80052e11431332d6ebf928ed3b4cdab5ff0ac8eb14158c5f3bc807c82559576714aebcf471765d8147e31cb0ef91e0e0ba3252dea04fbf77de83f10fdf0d8ff70b3d7273f6616bc65c06534a5721aa1c9e6bb097a1fde0de41d67ab4cea1be7f]),(0,[0x74f99a11d790100c865e3b1521e0d9b5feca22909916096b586c4a188db0c844b3a3291f322ce6e30dc402bdf881f7ae61be16289e83b63834d7b65d87a95247600262c447468020b3c01b6530ceff86b72c4ba945bf9aa7305274f20b5b38d67ec048967faeb0a08fee10111716ecd9b7405a56d4d857d8dc7cf718b960a09f37dad37eee8e1aea08eb52ff8126b1f6b719247fa1b900b126a569c555932214485e7b4c296fcd64048b45f89efbdf908dc9584220b049063ab90cabe0bdc79d0ff2336943c1fb966c90bc425ea8d10f0f55d83454f4b85ea0acef8a68c5fd5f45ad67937cff13b42897ab2ebd8c1594983a7a4aca3dcd7674199b09a8a76a386bb353f8ea287fcadf17805ee37240dee93f05ea6ff8f5168ded0cd48360dd5f66ca255ad1f970269eaeb91d6c4b2c953f]),(0,[0xf8dfbc9cc3e1041afa9c8cb6dbb46793960ca08392eb2dc6f6d37e9c72b22178fda37a751846b349f2db98ff3b4da9b08954aaa9f21661689de82e75fd0fed7500ec2a3b58b535f0c4b23856b63629044c5e2debf56f97286e1944eb279c2ca3bdeb3cecc02cbd500b22997a0333a6b3fe304037e1d8b035cc085f188fb690767062462fc5209a2120b85c506b3aa9441fba3e49da34b33ec58302f53501c7f9da0c924143a4c8b0a0a9fafcb029651392900aa44988c9a1e1860e84699ae0f38123689d51bb572a8c419c7c622bf54135fb6e3666f0dfc5a9493a64bb17cba5c1b3fa90c7962448786259bf4345eb55a91791d8315cab5b7e9e63647a950acad043cd013b489aa7b94ad672de8552a10cfa9c132de6a7af82208ebe83f0b292fe9dcf91c7a0fd73b4fafd6d2d66d4c37f460fb41306b0e5f11b916a33eefd297ec5146342aedd4bdf901dd465d1f8cc9a0a95b01f4dca8ea9b4da1658d36b706594dc037b9e04b307ff590d0ac4abb259756d5e28bdb2c707b133a6d25e9eab7279967fdffa67c75c0129d34135c30ff269e8e6a67a13f]),(0,[0xe263ab31d2b963f9c4585d1f2bda8cbb60ae74a96ca0b02e5c0dd8480651d365dd7cdeec53d748160a6d112dedf4478149ad9bf632bf006796d84344c3e0f1b7d2f7b02ab714233c92c2ae0eab06e813f370d43d7f2c86a7b3450d580df10e9747792b48ccf8ce91e24a39581ecca702362f6c242828721635eb29099b049baa50f954b102bf939a3cf01346d1ba9cffa0db3f628f48a8dce17a3ceb5dc5f4834975612951a848037557e8bd75eca4e0abd399c3eaad74f58d9fd7a99582705a39a7c933415f9524674c534fc58295112feec037085af409afdf338e8f5be8268123f4244104760586c43588a79882c1b28549e6cc7c96ec3f277072044876ef1bf854ea9fe5a35df82e9aca9d200f96b3cf3e00608ee4cc733e865dd97a6eeedabaa6c26841be02ebb6fbce609687745e4a06ce5c547096dd3f9c9cb226934134463e82b1cb0ca605b2637ad2d7485515ce3f4f3aff7e3db934255c6952b1f40f617acdc9ddf9fb2dbfdcff]),(0,[0x1246d101e133b8067ecd4f749d8fbc8d9c15c13b1746185594f648dfdf2700599ccdfa4003384c63a77ecabaf0257e55365747fea55bc2680504dd7a91e1e40d2e68471db9eef9a674d57cd0785a1aa35cefcbfbb9036cf4a809a5f7072817e165aa492448f6d23ee53aeacc2955d8ec544b34ed7fc95d31f40f5a506225c5a1f166f0b53b48e0df7edbbe4a956f67ba8cff0e0589c4b83cb99c52c38a0ead54cbf8095e073ebc3010e355dc1468b1de7097f9bd676dddc10d3ead9a55c6f506cc4dc0dcf7eb7f7598df91555cbbe3bd1347ac591b920e2844bb776b948e050325675a487d62e02f0c041c0de2151719a660c556d63ea0f6c46d999bf47f0da9b0416370e5ac8b35b5ae1e5a839b7df87cb1b73ffd9be2c1912aa13af956a63686624c665bbd51fd2dc5889d2814610d28c692a061d3cf97e83a1d39a6937232610d76ab9df552a346f83bf235acf53f86a38d6b4eda8b65e5ced7b41184a059d6d15ecbb1bb75320162e5275395ae0a53af4e3778dc0e9ab9b26597d2fecca47eafed948251720039021ca3a47cf9ccde3de97a618c033a612b2d4cb4063b151d991dd1d8213e06cd159a31f2b30adb883714fce081492fadd4425831e39cb1da8ca96eeac1786258c6cb80f7060af32825d40c5c41cd52d64e47d610fb678328db0e6e0ef4a9fade9dc756968cbaa1b395cca2a8003730c6dd3513b70c3fa3ded2babd2a25606d98911b307128c4e0422f03673178b0e2b09e6281e6f6856d46837d9850a76b3cf80b552bfb718e16408b6f2c870431dcff]),(0,[0x4f158ea75b1a60efc43fa7f4d390e2717a89729d708b23c39dea3f473ca80982ea9803764a108f273508faf07a5e7ea9df809972c4de81224e09935716c7eb50d8174c9aab43ea51b01cd391beff72f08da06664bfb02e3c0a494381c3abe5e51c9f7c68ede7bb5ee00171fe51d8a802aa860c3b6f3f83c2430add38744a694d1fbc743ce63f704d2e551454ef5585f9d917a5a30c00cdef6ed6172342918f3545e5fe9232b4a95ca1af2a5d189c44cfb8fb2d10c1a5054762eb1a915e1d52a2896db1d808321acf633be9f93da55e46d5d6d8240bb77f9aed0bfb9b7105af8e061161bbad65da5eb913f64f0feb7a80b6bf2f7b761c3e9ce5755ff3a6103f3af844041c2a381b2901bdec8889614908537f3b664493573a778c5d3d3ed06a10854190e428f2a316e45c5f3510dd14393b728ef62c5ad16066aef5349b86d88761ee70ed46805529b4633ac692d043c6ce4d2975755f5df36c7b436029877971033e26b883068d9b459597bfb6526aaeaad78cc2c898baa9984391baba0b4838475a42d0c14bd0fb253cf6222052c980e5a77f818a32793b7965519fbf17b91e53ac388348a133aab0cf47f7874cddeff34d21f1e88aef38590b3fc2c53e418379204486904b396f89b14f67de242a87c2086c26dead21f8faa07fcaa1cc1f9d01211fb6af749797ad578738660276cb13b6db9af0df33a9804e0b659a73ae39542e762967495995dbfea2a95b90efe67e7498fae535d4b84247b8f604be1cc10d2ec57a63a7ab146874680d3329f137cbffafd8854d9c508ad6a0046710237b5fd20741bbf44184de8cc53f]),(0,[0x16f0feb4d0e7314d964512a1cb0a50b6725e7f42e19c8d88c926fb92a77b286319e54e6a7802b9f68fb548082b48d099d4dbc7bacdb0546a5a68294f132b3646bbb6ee20a72ee8f4d90018c4b14be11cf77c3c48abec10517ad0de7649fd21ce523d0ac9097fa3558b33bd40751808caafdd1ef6b59995da95c106cb58efb3170c318955c7033d6bc9b3fecc0e9fc882bb9a98109fd767c638e3133377fa6e65018cf6b343c94929c48a59204a6773804bdbbbf9ae2adb163a3fa30071469e52de94e4bd89dd614568ca17b108483505470094302bf8b447d8f927dd0dd3f7af63909709cd860475ad0b9d0270432fb9d610c1e1c15f84c87a3248d63b2f9dfdac613919947f410f64cc23d760d323847d14e57b22d5555480fc1140fe84a4039299fd1eb0b8ebaa6afd0c8073]),(0,[0x317d7059e75b9ef9336521c1fb909fbe39099e34f41bed35acd59e387192a0906980792fded2431d541e7295b778ae35943ee5215ab9e91f326b474463955b93e06ee1ae847857dccf87ccd15927be04dbf5b24c0eedb411572db398c35018825578889347a848cfa15731816635369ad3d4ef8b57a2ad7e762782c0ea4dbf6d4a62ef418aaf10bb8b06de424ab56930284e75dc1073dfd189be2b7ae224455102c826c47476bc84e1f91a68cd992738ad12466d371e785c8c624d738c205b3]),(0,[0x6069cde2b6011372ca9de05a774191c91d14f3e9e4e188ee68a44ce1703c047a9ab003f761d50d8b7fe0b06bf1f0cdc191844c5f7f94ecbb4344ff8f0bfcdb4f5dea4f2158bd92ab46b9fda23733ed535e5bbe8c30066aa489a4f3577997e4d1b1717efea1c8f5d10d05dba902341450fbc7c8051d7934d4dd35e665db27a45b79512d15fac90e1d100c3e1e1b930c0fc66162ea1e0c49171df6b5c81aabc3ab65f17bcad393f668f7464789d9a41432447081eba29bc0dd50f5326238f3badc96764483b2fa8f21c654027fa3bfc2364dcbeaffc3261e18aca3472aac604b741fea51d3f7b18d95bd007817c7dc1a4945d7bc9fb316cc464eae3159d9e4ad39ad8e9f7aab0fa3]),(0,[0xcd86e68f435a8418ff8764c66fc53dac8fde945802499feb72870c29f6a45ab8bffc4d8e85cba4b0a90d5a682b58abc09ee0937b39684291aee058302beebd5a2b55ec6d569ef6a009a4fa6257b0b01c33bfe544fa402618e5060f1759e73416852c7117a01b4a793ce75bc9677eb318ef95fe96cc45a164c6334477f31d372f6bca9d0ea1ec715535698669d23b18a3d6bdbcf5e69b9606239e3bc644a4a8aa03d59ee11bcf775c710a3efcb4523b236c658e64dcd86aa99724f8fd01f6558f0ff876bb03d61b83b6ddcb240958e21a3bd92e011765f6146226c348bd15ef5e6f3c726ad538a32db27dbbbf4d043892b1bd75e199d8713461147420ce31af2218a382d8b96e0712c77a91090ff9200f84f3bec76ab1430bfd2304503c0cc570ae9aa0e57055d2af0b1db181e63a8e1f30b8e202befb3b10c68b58509bda330f09b6c5e1dd7a47a8e65adec878b4f8e456b7766f138ed80a0483d5aad34a7d1eb697bbf58de27a34603d756bc6aada7da7b8719cec70a98fd971a2e7f47aa2707c4e8df29c1756849b7803c672300519779b322f433e30d43576db52124f3f9a8d9d7a6138f1940ef9c93f7b7803e49fce36af8adede05d403875f6dd41699de0649af8565752d433d58d36ed8090308d70a57096d670b074a1d63c3605f64d88bd3e8c0b532d9b1bab4bf8d61a906823bbdb532c43512c774f49cbb1fcfe91336b63bcb8ab64771f8712dd5e06f8164f4480000edefd133b4b6a4312437f1dab7aec39f190f3a9b20a16b7a4022f51a2b4bab7b56102173d1f168f01b5f6bed930e66b17ed9b5af42e66f3625bde942f46468890c50b99a51ff8f6310cc2db2ed2181d21f7602c523d1594a2f39f59f87545e6030472fc3d1510df96c7156b57d5a508fd4e8656b256a7801837abe7]),(0,[0x11a85efe5a97aa576a5c3189c8bfd85cf1dba343f3561d8a0954e8f2a39156ca98664e48ab4166b76b886b7755805a600ad85070dc8a6833ea2adfc6c6199c8b6a97ebf2f9ade9f241eaa025b34c9d7992b8bf45d49485591118c6aa8164d5a874a1087ce6775ce04852965517d92a0a1ad0ae39aa95b5b2eac5db74682ac774d5448b5df9c6c3de2d01020f6dadc6c558750cfea7fb5e09691a5322d502ced55f3d67bfa56ed0419577257cd9b2a06c2063be5082069f70a2826339ecd91303007e39ed03d6103460bd66968fd1208afd5ee909722324bd0166a0702967dd3]),(0,[0xac8b60a1b1b9665ef61f7aeec5658cb1d5d8265276805d66e23a8075d1ce9bf890baa31b0299944c8125b72bb01e0580d8e221c713b56158fd0f7beb746cdbbfeb6bf9d05d98f19d87c443ced66891bc67e836bde030a292bd423739d02b88f8af9970f3e818d08a4b6233b036172c8d86f0a735967b3ea2150d28aafbcd1d8fa4124458ef3f51cc2df6df1b57396c0bee806269b008a86c3a84700c4cb84be60cd6188e32cdb21b730d82f0fe9b0a9aad18e0a3ab20ba0d3cbf07fe4b3f8697d7ac3a90c5d06a8a97a9424a682d0c3eaa9cecf806085f601acd5c50f2dcdcf43643b9c452b64b1d685a284e9c7f28b5c30e5d76ea74b3cf8b30d64165b4250f06e1e094403475029de9a261e9545c45ded601621cbeb3292891a2e16bc0dc552cc29303bee4806fcfff2c25c0002064c45c8611f8b99220f53a2a0b75cdbfc5df3c36a6715433f4fa96c2695593cb29038c5696fe1d419478f79c09ca9ef57cfbf7563ba159a1ac43921b97712261c5a6e8ef9f5277d58c6e1bea65abfe6d9666120910cdca625533d9aa38e2d50cbefd8f6ae2b79b72ec9ff00d17cba44746160d48814c52107025de3f9aac78a3a8396f9b4545ad6370a514f3b6d33182ebceb2e749553fb2f4a8b631bb0234c4b33f3bfebc55e8b8a647f006728b4109ba81a83fee0ec9f8685d4cf6e5f599c1131d336b867cfcf2c4c04dbe4dd2a5284f59b7e4e5fad05b9f388a864351dd72137c884e68edd0e161b1f3ca0d56ad59e56bf12a5ca5e820008c5b7fa160db8b8ec695926aab71f91ba8262e0b58a48344821d6923d6be169319f2174d6bf351bfdd498e04890e564511412142c40be5d115d5329c23928ef5e79d4c7940e4819d0ac4ead34548154ac51f468eb22778a66e621e498460009139aea4ca912029e635c263d010eaa36363fdb6a347d74bf01065f17960bfa52ab5abcbc6735af3b855e52404a7ffaea5bbf2c14d93312fbe97495bea7d27306c5cc7f68254dcf187cbfd3e4beca1a3747dc7a3dfe2b31cf7d528ff71c7141b40de357fa01169a311d36e6c2f6d437e3954c7bbf60195592c2563d7625de073a78e47f3bc48a5ef39dec090aa73ac9b232b6718c9ca7c4f316887bd7dd246a8fca8ca430e884e9aecbb62ff8a43803e151dc17d3e7255b90efc3a1e57065080b619b3d187a3a9bb697ba7b22928470659950a76b3cf80b552bfb718e16408b6f2c870431dcff]),(0,[0x3e73f856d41be5c5558435346926c42d7983d8866598ca411884601248afece8162474485165a737cf6ac0add0ae692926212df3e00cf0580ff3b92a665989b0ae26a93f6c7ce43efb9bb5b71ca3ff08b601e010cbc5722a27e883f5fee99b60b2a72d130579cebbbac28ce73343917bca2f45d018e0b6cc4461b6c10c5ec6dc74d8d08fa2ead3116e3c0cdf3ffa7b0b850c421bf3585cf6841482f61d5efac1ad1986732275518503c9b18dd022c5414e7385dcab482013b0c3f7a3d56a738fd5bf7623183d3066b0c836f526d0829af7fef24c120b815d3697f17059ea6f8d971eeb15d59c47a812f1406c4d6c412dc873bea414f1eca69a04ecc6916b7d54afdb9fae178224a58068da013c09610e595bab64d3f8389b4ae414e1187e1df66a3b3345795a3d793d62271be40064c261b8951f585d178450ef5a1fe7b65870f1aca99bd91c37213464a1d7f60d57f6ccb578e1736244949634d0a3db8f73a8e16408b6f2c870431dcff]),(0,[0x5c46380a6356f2ae3da5b8600954265ee0902c307653ef3a8ed0aee011d2569dae75916727e6e31ad09ebb82c0e385b7dc01fa7f41709acfe1d204f0b7ec5c38c5371a03b14be8d04d616c8cce6fe0578d937358f4a6f87ed687b8f1311662c63ea19091b5001f35211e14caa4509d944d72c7e0f40e7b68574a3e8c08844920a56ba77886349d9db4314bda35de17a163dbaaa064a77b038bc7869facd7534fc39edc2bf1f28eec6ef68393ae03fda1e14f519540eb9610d12ba51937107e979e9632f3d68ca265bda3d6f5c5ec48c9c833a91c02669b668ed7e1e88dfe4a7a132f13b724c558655c0a3]),(0,[0x597af168ceecc48c1183ac459a836131d15e9f699b4b6dfdbb7f2bbdf6868f05036b6860350a6ae3a6c9a0e1b6547948b0ea7fcbde4203addd2dc7642c4c9a6e7c9ada9de13d420de4872223f22dc7d409597956a428008f308aca45cac1d4b2266b5740e78fbec13a64f9d3145ee1b46d56cfdd8ea1ff091fc532ddbbadf75d22feab30f1283ff4cc15d6a6853e3b2a9e8606865035c734a33fa5876ca08c6ce83d4d8c04c599c0bc49fb788aa1e6c6650b12dda710b6d7747db19bb89471136b8e3e7c0d059d20e6af]),(0,[0x37015071cc4b4210260f466b4c32311d6e52826515948c823f3064087fd47b2a6340fb045adb2860ee6f1d9a2564ccdd8c27355caa7a275fd5913aae694274dd7942a62ef429e1b792fae74c7923696fb12fe2bf8e95ed219eb8bd695bf75de93608864d71b19feb3222db4a7153b83a9c21bcdaaa8d2d1c097b413dc7ce1632f28a88ce278fd022f539040c8312b17ea0d81e5339a171adae525a3e57007d848ad53724ebdd8165e1977a0d7162167caa94dd5732bf7432c180ee32b61e48f84c7f381fe306a308f004e195484dbab8b843dbd9d5d9afbfbca35fb0210f703080e4f5e3036f2a70f592a210a392d074ae4f0c49dc12ce570d8358979c5879cd89a8f7be0e37da4d04f9e197802e28ea0bbb7730c18553a3e013f65f8a63c2f9071d69939bef563906e1baf9f0af502df3f41210bb6a10d3840895fd4312ebb45c34fe3b7c52a04acd9fcf6b6b83ea88a5f7e4d56ec154a75c9617fbc4bf6e7995c51d8e9a6814ca250077890add43df5d12cb234b4b1bd938ce8065645d3a6cfb72c19d237feebdde00bb18506f32083012337d7f4bac54fea6507fab3470cf57a3c307dcbd762ccea296bc79419231a45fcaef46cb40ca4660ac723238771ed7acd01d92dc75687ed591d73351ced3c334461b83fa0b3b58fbd58c672f9edc0d39750a30e0335d4ec02a78544cae4514aaccb70e88c7505e36f5ad9b41b327cd248a7a450074e350a00b35dabfabe0af9151021c167abe4c14fdb4bb318afd0dd75ada7d52c316b2acba275584ae7699619de4ccd56b824d94f6bd0950326d28017858ba931711113f829187422fb472b099b60cb53952b080b849e1ab1f7b79daf318220d58eb3137b3fe5b0e4862dc71313075e00125178419f8fda5d4ba17761d08c04bc57d3f4617ca453e8a764e924fc3eb824ec8a177a7f857cb09572368cf63446fbccca2e97009e056c262026de3461ab2420a853dbcbd46afa6cf8bca471bb5ad5dda8c38cb5f6e55063f50b32afcc2af4cffee4695570c6b82fdbf5b852f6165cb752142addf2a924967c84fab2b970f390525237ca5a997b19e4726f4a70f835edd84843a9761251c5f57d41509601ea34b24eb70b5a8cf8804af11b0b55ba0a0a325960f3156a6dafd6e3b8167581268638115534537eb5c836cd19654d7e51403ecd92759dd3d886abc0675aad75cd3a064a6e6c0cd604d02a6370aa279f]),(0,[0x2aa037e45756c9368afd6ad22ded62a64d79101b47e904e379166a037912d952bae8147a19b031a0c1dd2f4e96807dc7ae5089a32c36ac65c8d50705be5065f6a52bc61000610a617ee6a0cd28ba04c01651b4f60397ce5a488a749eb29f9c7a2113359b56b04f1f7914a573a5823717aa6ae1e3af61c156a907a3a2c8c7908071a8de2264da05b0319f3be7f5ab816f0e6a71ce29ff1a2d24a13c3acb18f10dd2cc18202e511dd9a8582cddd24d44486301efc7da59817832b5b419a2da0c6f3fdded28c5b78cc799a049cea2bfdb050392ba0cdfffb3cd04c902786a7fbdaf41fd77d12136894da991a079ca9649dba93b327f114cd51f20ba610fb38fc0b4d571a3dd94de3914abd40f6ce849b0fc80eb5bcb49ba2957c3bf67fbd4f82183cdd1eacc7bbe66f9719385fc7b68e514d68f63e7227748e01c943b99ca99d9e8edbcff4a5b727230e59396f39b796c4a7b5357beab90868e9cbc59f40474708d57a0e2235598d2c6fe0a94f9a00566449a0191260dcc991413adb0374c2cef94b0c7eb8670c2ca3ff64859847f7e969f81920debcbda48e85b7e30802527b71a7d5a7509b6ef68eea97bdd4c0c8c0a493a12e69c67f29f6ac413cfaf6ae55c7473883132a8e9ac33d1e5e33a5e4814ae7ff31dcb83d58144b486b072ac122fde1ba0b67f64f1ea9c203e60dd021f14dc3c4f7d0d4075dfa07dd22a54f2b13342589744b058d8fec8cb0beb7dca6ebf810008d38126aa0d6f13838c0370fe3ed78b8bbf3f2d2e17495633aa328a1a448914c901a188949682d0857c846117ce4f4af51f50b318154733339af0e4cc0179e22c7eec2199c56c49da13a83362ccbbe78a881e561a8e77d8765965cb9647b751a4e0286f3bd7c98a124f5bcd5594b42c57c237c454b4afabea42253204cbf0645439004ec371b89f]),(0,[0x85cff845f15402aba66e37b905ddcdb5810068b18ba23f980d865f306e8cc214e9f7fe59474fe9d76fc63c9e6f3ecc9462e7c126f37aa6de8ae030cef37448a1c9a67904ab0a82d6f4dbb3399c231201df9dd9198c7a16217add94e8ec8ba7ae0dd8d5de75f8982d7aab5a9000b18d2025e5d65d40e88cf600c2a8ca01e341428d9b21e36a176f025ed790e562cf1f54bffded578827302e3d2b400c9017b53be2c65432ca7a995ecdccdcb87c0130573cee0866921a9cce9f903c1badd3ea3438cd63e201ff5cb2b3e29c2c63ba4464533e8ebbd1a4ddcface45877fa6220b29526aa9413e607b60788a86527b08c2cdadb9a7ec96c561cf3635a2f3fe2d469d0d2ae00743aa3b3297f0e73a5ff4f4647ba339202261a2e8c64f23784f70d5291855355de5e2b629cde6bcb1afcfce63fe940b84bc02eb1b1eddb1b123c6144d0ee96a559c00504311fc117ffbe66cdb638a54d27376684368722b593b00e33d777b7730e213d0819bf8b0c264127347ab874fbe85232535ee8a7b250ef07d1f60c6db8bbb8b42ae07d6b6eff7269265a35a5bc06b51bd07553e224891a830e0cde50c7d5c07438d45c1583363b66ba4130251aee7b576d71f8cb52d166ea0ccceea6193534129504b37a71d2b31893cf58a82c0962285be3e64a7361b9750f9ae2f78e503c62a5cc7379159ea7c0602c7613471cf79bf59393e51b0dea8b36c9a0fb43a22ee8fb676b98e2e5e1d3d8c483e3c8707c83097e16b4f68afc8effd2565bc64ada421b3b2ea791f7c3f92c7594bf81697ed05e1015f7a1de0f7cd6b032dc7b8075b51a9cdd3863cb80a7e3170bb63322749a5d83fe9a64c58ee81e2e13265033310c263f52aba74f5943319b5dec4e2a666314a49fbae958109f47c946e5bf291104f01e05baa4a3aaa645ff80e5a9ff0c7c2cd6de0dff0bb09aa08140e390c18664ad7d07aaba2519ec5983529245339a6edbe90d1ef4d33801f81ecbb32e6c6d56b6bb840faa080c41b27b7431a1facfa588422ae255d6ace333cd481d7bc10abe3fe4fda790178820a6145aa8d7391b71c393db4ff2f74d90e032d762d6ca7db55a955dc4d6020724900f7d57f0bdf973c129ef53ad2146247b547ebba645f4b5bd7d623c312ddecc823236ce15a62626c5aa820b7b3c7a30898522c51329284dcf14e5922fa7960a1bb3b3f1f1daec1495d6c1546cbac08ded46ce6b11c665d93216797e0e4335bc6367ec560779277722af6dd3efad6c7fa05dcae9299cbc98174db9b3f7545cc0b882ba9e5b66bc8505044d60daf7a6a21026beea6df7d07aeb84e1ff4cce15c834e94269bb706810b3acfc32b38ad4c8492587cd4a759ce2f5582e0c7f0b92fc80d84a32898a1ec596f2118e4e2ccc48cee759a8d632f99adbd429d2a832462c4a4de3fc67cc6c546de1ab99196be8241bf893fb2a7cebc841ca9f9de1e33ce61496fb54c2f3a03ef2914ccf97fbeecb1a17d27f570822fd5c3deca7dd350f5b5e7837b9d782dc179bc1aaa38607c9e308781410752d3c166d29d9876e43ef66edfca73e154b111e298cf53987eee1f]),(0,[0x6a9ff151e63c6c185eb3428bbde9ce7df216d2c5f2bc44c4bdb4edc64373c0de645029cc5f6f4e1904019167afaae5c1f68f66a575d307b2bc0ad9f6e5560f5ae5f05c184b242679aaf1473136e34c05292f5c3e44f21a91ea475aef420647bc9837d289e4612076928ffce0d72b6d1a3df829814f4392ea88e3a3170004acc27c1a25a37756892d516f8f0555ee658ab2bbbd17a172d62a755ff47e7a8b58cebad98d8dca72e2f04860b382733f0e5068d530b8f89e6dd74a0e6ba38fa20feb5dd95a254066f83614f8700d28b862778e43a37116d793b1249a70ea510b4fe7815919f480c88a7efc5dd2cc2ecc333b27e1b49abead53ebd08694a32314a5d29aa3106472c5be4474b93aa5b135461e1d7690b76c985f4b288f6fc8d524cde4da1b0f52453694befc5fd0e7b5050fc0fd7fe8b16f5151f6ec57e0221d988fc020f9ebc0dfdb26b6168aa0ac09da56047257fb45e11873e6a435e28a4df87b65ad67506b48f6be4d32eefbe1749b6cc44502b0aa7ea0ec62eb2c3597e1076e06c5801226a23cc3dfe43ee47d04c791ad48f272650279fa272af2a2b2524ffa0df5d739301e1b90647b8582e0c3f52335da75635790d88aff51d1877404243b26b77a2a7ac7056e17e97f72f846c1b91dfdba6de30ccc2a501591fe2c59b84c935e67fe5796cd07b131dc845cd9f]),(0,[0x60bf85bbbba0de48d8a68ee19f0bb7863efef8a94f40eff4bc45340f6a9c293e60fa8c00b6528951484538dbad52d93491dd3fd161bdb4b78db15e0ba9a9b94be3b78555f4a3157a11364b9dde17f62eba5563364772e6a488a2aa717faf6f0c6daca440328d99fef7a9561554665a5e9a75523f0026c78ccbfc4a285c6643b3bbe73dc2ad4d0adadafed09cc68ace3e092e58c7f10af6d5761e988a65e2bdbcb04280ccba5a82e79d20c4e4d86d9603ad0753a2a02e6e2b4bed871799e0725c28ebff9788c226d0be7fef963f565d96c30aff4ced7cecdaf90fab7a9d18e98e520ac3581015c230fd94cee3d07c433b8eed98cafc84e65f953dcaa988363a6049cd358e3b7c5586af73b949ccfc44d529ac6b96fa59683c921d2edfdca407dd25b2ec68039c270ef15a25c0cf1dfbd563a15d4f72d6cc779d1c0cc8e1d6e8d06a9385bc21bc84e4ae88bd00e83a1e8faeea2984c8081c4b6fe8f12b1957307482e6c1d690076ce4bbea4c4ca20d8ed2be6e7217923e6a83c92fb063b20557cd449185d1a0d84bab4cb4c84b2da930bc9a030db0b7552bcbbe5f69473f979be9146ce4b473b1add32a71ea457ea9944074161d27ecd1e8e38093b619e77eb20f03e92f68faae0ad449be6215669c4eda677e37eeae97a6f01743cae97e2c5b0c45b1a4bb16286b4a56c41d7d12d22cb04465d58fce19a0c78ed605411e451d2cbd2cbce9fab3eb9dca64d59e6ff548993b9167c4d37eedfd624da6fc3e494c5de0d4c86f64db449c294c4932cb90666733d52c2540e1ee8d224ed10879613e01210b8967b597663f73261bb22c5c61692042570981dac82b06f31103c140eb5987691a3a822730e16408b6f2c870431dcff]),(0,[0x5e90d4b8960a1a2ce91856bbc6edf2561dfbd4da3c858ef7614e01a2aebb289bc9159ac0ee4c41e4465008777c03b7a2f5dc5bd17a0405b3375b8ea217a22d872d91702f3fb8107cb0acefb1b848e662b44853dcb26e2beb91330903a48249cc9eee8748087d3a00938bb1ee485de7978cd2483c4992e805d144ac01961073d32cfe0d4ed8aed7adae771c12389bb425b14200f5a3453778c3bb381a4a8867c57a2a8b2eeed15d1f2cb3d595eed616d15b368a5a06578f18f93e5c9c1adfd3daae25269dbff4f1da0ddf863c19812a356f8dff0cbd100698dde142f13d16d849d7c1961e6df8b8568092b372e3db7c3bf1b76c9b9780f336515619e716fe704f7505b77b895d644b9c79a69c30460a472a8ef5adbd807a6719b65c6235a1b185137e05dc89f2ffc35be1f]),(1,[0xe12fd5101f5035f458ba579d5eda319ba4141aedf0e676e659f1355aae7f5628ae9cc91997022cffae2fcd5a9215db916a385e49063892aa7355a537bba525c9472d81e7c2bd4330cb305805478ac8bbc42303249e54883ad4a8b26e17b8cb8257869ad3f78fec7db85bf4f12c2b4f013e207eec638632649e67a2baf290cb4d934f2270c14832b67362ee52715fed1d3d9a455fc7e3caa86646217bde4977e62dd5ed16098310d29a00e3c1006cd5d6296e222bd25f81b8d665d7a14860cd1e72cc807d425188083d710c595bad8b20149b0b352ab0e41082d16cb3ae7363bb52c27429e4955da9217298344538daaca41ef51a708c8837eb704efc0b8f5c2e7f46e6c8840d8463512646ef71765455277351a2fa7d2252edd6e2557218f032fbfd650dfcc063df0c7cd18829aa440754b9a33a9b7895655c729f737208f02a6a98df47e3d4b02bab01fc051c2bbfd173237acd09771dcd07cc6f963dac5a1d06960cd9f24d1a778c81242bfd7c67b793f2ed616c80dfdb3d10c80da17016e0f0154226782a38550f2604c0f89821f578ec21e749df80b67637db5c028b30c01565217f4b6b1987e9143d42a84e48fb46a1494c3696392c325ed63d642a63d0c896310f12a7492b42ba443cc81a04bd302d67828304a8fe7c860511c58f938331c55b9945837882193e81bbd250416baa104f8649d50bc4ab975773e9d18e42a8a6171569eeb3b4f323073943989bc07faa97a8a6215d07cdfe7d7124e892447e64d83ba31a68c18f507cd2c7dbfbbb68c3cf27942592d4d81b1abf22e91474317a372b049d2647347fbeb410658286eb477541d6bf726e2481a1646e0f3cc8e284dd4512c033abe0df7ef07fe1345613b48e77e019bad692df1de696348312825b149a73113f79736533290d9036f662ee22a59475e1262e930d02e3179b68353ad80a7135b5cdd7f2676bbe411c3d1f211bf27f52d2d36a52314a36e5615703635aa7d5e7b4b59dcba8b8f4d7fd5c157f6e0265e14ba0ed1ecf998693fe10ebadd93067177814d581d510987446fd5e5af944964bd3bf9bc05a9a288e1f4f7de6c01bd7cd6010f3ac79d6aac48be14d885f1cac75d47d790c0274635c882aca3da91f2aa9333293d7cc1b3b65a0dcd5c491ec66d679206931765bae9cdda79384aa66ba86cdd79e3b336f207b2859c9aea5b3235947253f37b8e198c1d4c30353555059b58faacb1203a75be8bf4997f8e6129c6e629bcd5a459fe4ddfe351a1aba817fa41a3cbb17563ff161f07073c4a46e89fe2b1164d139313a19e92811a500359b691ae5e94215699a7688e9bc703a338e6d8937767b1e2ab79bf3f9b3ee1f7bcf845892e91af948dd9bc097d62f74f9a64f355ba78e92892b822268c72789a49f624db190c7c152dbfab3908297f8cc737de6208b888c666295fe29563484ec2a027487121343cb4041331e29602ecb9180ee1ab7678cc67ced127fc9a4b1d1a679eefbbb400cbf8b44d309b99f7a3e576d840719dfafc4e2889ee1be4b5f546fec6d7dd85c0414163fca93dbed1965224591e6d4de76ad4ba318e8368733af5f4a92696dd5171f2df2c35e0328e50ec75b38141cef114559bcb7856b7af7a3c612d7bcc77bdb3060b3e363afc5c20335b3b1b1db253a3cfc27c7c9515460544e912248d396e6c4b438d05336603c43b847b5ecd4dc70504204a42ae6414d82a229cf6751c4b02bedf1ecff19f0cfbee154691adf68dfe37a1f4e8b6c1c78cf6744b3473617ea34d21f5882fd6ab063d3e5d837d249b4b0f85b258eb2ce1f98bbfffe650eb53143da9f965a3d677b4841e17f945f51cbbd9edd24e90b9ce6099a26932eec9be0db21eeace48f3b177acb810ba79e4d4f158f48f16c366174eca4c50f95d16bea6c825b35e08eda0bc2ebcca66df70eb4bf4d4ac46ce19b106e3c1e021e3b43459607e879482c64518597f0615a9b76eac554cc1832ba2c00bb2fac13a97d5dfe31c5215fe74797b655c58921ab5fe35d175b9d6bb98b612829e1846b9580e75fea7d49c79541a235ed7d5e6de6e12eec8a473c614f8e757d6866bb61457772733c19619320233a40015dd105e176b4ecf9a760a57d691df6a7b7426f21fedc3805ac82647ed642e1bf0e41990957767affb1dbe590d32b6c96ab4a295087903bee40e632b0a38281f56df1677bb6a36ce37343e8a562f8cf6c3f96f8b22e1a0b22f7e10095c0700ef5e0064de70d3a569e699905beb8fd800515120ac7cdfb87850a934da37b5790f5d94cf74368ef7f1fc87b02d312a428ef1fbeae2bc4142de787bfa90150b5619347a296910c2b91daca4995e36272c7153f54a317c8477f9c666be669b3a8230e5301fad32bfdbeb9e2ae707f,0x1d52edf50e01e07]),(0,[0x12bc06b0f75f090381db2a084ec87514c93acd69864866a05b0cdbcc6a98eab0798ef5d6ad9ff1999be8d5af8afc988b470ca3756718ded36cef683c047aadbb8af263272ef6f72ca99ca5ecda06ef5b18b6ee1d9d8de75ec1aea196915cc0e33800e74130cde07039f9dc5370f4c5a846dde4c9f8ca96479006591deb48dafefee78ea130598474b15a1dba7dd998381296a618460460d275f390220aba43be420d0fad5f0c7c1bdc8e7da639bf787ad76cc5af11b2460f8e39eab5794662fc3c3801d651ebd23235e786a7ce8f7964056ce588558f7c351cd5ab7ef26823355dfc67383113827aeba196979d4b44ed337ce498059870cf91ab933f4028ed3e69bd96d8fadf82c3b8dd4205e8ea5a58165c15b91a3ad7949a40a53fbd1010c6eee6265c6b39c577be4af8bfaa2d04c28e36411d4ef4041360e80aef16dbb4a769f536c559769c5fddf1e54537d5fc9691a30b964996e29ad1bc8daca4c03fcd3d0d14be01673839c36e0df4fa2ddedfabb164d0be2373eeb90a40e8e4b477f499e85656a03cf3c8334668d36952e350a80787d85400fa850fdcf4aa851c63ed79f20ec8fba839b7fca67eb0ca0eb462fe2b17abdaf78af97ea642125a70cfdece62ebc9a65d7403a9d9f43fd18b79f538363e5e5cfb3086edf3bc49b7b4b083dee79e4f6ad2fc79af776683cff1fb91a7f367ab7a56cdf8b193f3f661454aec360508c1e2f578b22a0a472a565f28b7084616631f7]),(0,[0x22beee4a3d9f3faf38cc81021d55a23d9dc34feac71808ad3ff8014522218977babbec1ef55f4a554b72d0fddd3a710081ddfb6e07cd27af70c02b1d0d863c41af3dfae9623f0bc81df536dc2bd21625cc89a4364706697aa411a4c901f9a93a24209d2a884da8adc3c72033909878e99a898fa801f56e81a14c6e9302f9831cc8f507fa4f1164e53fa3dbe96e28c82c46e0051aefeaf607f3fc489d5019170ea6783a9e6c9fda6b58f86f831ce28ac5c7dbdd9e930b996bd29d63046b2ae09cd681d0d66092d83e37946405a8bfae24aa48ccb78de11edde93c385d692914f071ab482fe875e8428bd3eccb70ca7982574be4333e739262b713fd92ef3f06fa86c556733953dc873de36c32256c801d8cdb41669eee5ef]),(3,[0x2f0647298bd5cda5a3f0689de5984775f936796215300ea1b5bdc1da214f45c06be13ee5c9981c4fa9624f245ef0f2cba92d116a44f8798c3483c9eba99b5812c0d0ff21f76cf640b9dbb5c37960e4a7a2adb937cc92772cca3ec148ecaf57d4c12f5f3d0df632565037b8dbf6fa370da3ec27dbd71fb841933f94f5e04e08dd24246ea1ff0349e0b3e1b4cb57ca1fda6b3f847ec355f40465eb62f80eb62b9923f92dd627231c13414384dbd77839648515a5c3f0019744021dcba2dd1bf7b74a35cb663ec9b81f7d34b5ca0f9effeafe1d5dd3b04962e106a5ffab2b8e1d9f14ffd1ead90ecae0a9578e37d14a0a24869851195c7652040043ca0100b843b282c5d9f865cf459faa3e09f3afaf79eaef822f137d06ec27ad5fae57d4a60ba5252a27327c580a2f8e125e51d720ad54f8d1e0417c3cc4e2350cff39eeaed80a571b06967030c73a1a481e705a7294ab96373d2344571bc5161d60e8705ef27b05d10695366cdb00d2a2dcf3e59d48e88b2f8b9ccd95b4fcb0cacc9845038794bd97e382a0122b61a595b936da32f218d2f5c4798d7aacce89b7e42fb6db1ff7fc975d9820de45b6e36a70cfce563df876ffc790cba2aff6ba062509b09e90ab813c388f20d376a80498902a3330c4dc878a32308c90d8aab18daab37df8814b37af76f98f6e6af5d267f818bf9bfb3c688a67439f16e6513ec5c316dbb8b223c9f88bb4757a093da20d84b16e772186ac80db72815722585326ecf1777d9e74483aed5f59f53a3a0922222617795d3c0ee21685a6e348500886eecdb172d69fb45b2c3c9ddcee17bd0bb337dae6a5e2358dd3ea999f96c870cbc555e32660df8e1976a4ddf474d4076fc34e4af82dbb6cb252304edb81fa4aec2cd122fd5dac2e4aafb7d100c656f7de2f6f4153b57e550f2f69d9e3e0fd9d797f525946f23e83635bd52ff2bfdea6b483ac4e83dcca371f82315f237304b51345faad08300982441fcc006a8101b867663ad04334f39d828e92ef604b6741de54a3223962201d7560194cd464d9fe04526f05cd9402764dc2e2aa8948aa6671807eb03242fe4d86d048ca764bae752c54bc7184dd66be4053c1a1f68f2d8af10ce1835e849a342ee1f4f7de1dd725ef33e7f17027a9492fdd3e8022da3325cd45b394d2a179b37fcd1ed72e6a854b124cac399d37db99161633dfc9821bf9203fb2a049a18320758feedb2b38a2fd261cc4f147bb36a1841977861517fca93cae9de4a16571a570a86fcd8415b0aee89856446945a6b68040af3c6dccbff4a809915da065b6890d290a0f8f2432fd110a61d8e25f7b7fdf53babd59cf6e94f596668eacf3953b506af19b348068830f84898aa55b218840f5453d10236b50a85f93982b95c5bda301bfc5d14db4de239c40b29a475b9a7035acc355bf865784120072391dd9f063bd01711e9681396b8f82e73bb8e974319f9392e6b199b83c94ce32782431d4de6771dfebffe2be266ecfddae1e78a92d6a73546952459520e569353ca3da7f6122b29b77d57c6e1e44a6e54c84b229b90f6b5cb10826186935643b4fb0b72af764f9c6b7cce538412a46c347b37e414260ed35a0d45fc17db15da6a89ef5e4f92c2d0a8d970ff0909c5d6c9d41fdd03620ed1a97e59cd4ba035fc96154ec06a90c0eea51a6bd5095faa0def9c3a45950ead78f5fc87522ad0d9fd9de2492b88c435dda22379c96ca5123d94f6de06858a0f90a2d04d031ce5d3894bfe8926c08e428719b324cb1d864e0bd014abbce58f69e082966cc1ab1af19bd68e052422f8ba72bdaf8087fe01ef010f2e49270b62dda5f96ce1c60ecfe85dc411ac6425afd54e86b7ad92f9954f93296d3489431244af5722ad317c41ce43984a9616725c9d315b4ae405c6ea44a4f086f47b93c9b9729500c041a59a7bbc23270f840dfd0cbb05f5657cd0be33cc7eecd58428961e5f8846b92dc38b1d41a6a92b5115f3d62fe7e1f40c3dc1cd7497143ba30c021e078ea8a9c8b6f885dbb15353dd4667e65aa64f9bf1ecc5307f51ecec4d25fdd1f9966d0142d690fb01f579ce2e76131adb8cb1c89261e2f184558e35d57abf39aa9993176cf786b1738e300cf37eeb3d648a440a709e1e9de36019f4b831fa4fe74aed4322746138e13f4f62787868ba2bc96125c3f,0x13af44b3d0e8ed72284ec96f649a4e17d4d157bdfe58d69a75c85b42372dd7caeb5dcd1ccb9ba8eda57f17eb0c11e8f8c1dd9ac3fa2baa9b715ef93b46062c9b2fff7ff27707dad87c06620843be857d40805bca4238f29f851c0e018eb42a955b94303a33d4abbf22ddd981e06e019defcb60ec9b85d6c437b4a3ee77baae5bb0739447f07cdc20bde4cf99c99287dab85087a135a5d945f001366488e0fba03193f529501ba35941d701c9bab300979d963898400fb908535a0f31ed768a90623ef668e9404093783e0f9ea26d5d52728ac01a3e142052d4e8a6fbf98aa2ee7c3fb9e36cc50b3805625c8bd1add64987214ac64fdb70d23e52f5abd986f67432e2e4ad6e3857312daecffda839f65725bd215db4110360b628d9823ac1bc03462b8cde6d4358989be79059a4af04483a306af2db5442c299a92efd0b674ef50889365b77948e8cc3a147e5b4b7d71a86733ffda40f7e470fae303e0e7741a4fc038bb9d3ecdcc012aefc97553eb27df74e9edc5e28db3735d033de468eeb0c8b1d22fbe2f5b56034a6f10f970f9a2b99f5fee8284afba7fd659cf997bd4ee09931a0af1a42b9b60193ad0ad69e879687b5e68bf15eac9d823a94cc94a5d8d7cd41cfd73aae8c7f329c7147cecf417bc81d07512e3c818ecbd0d2528c2e815883d1b00613a10a86fe4617b534bd28cff5c35f82c23c3f54c6530bac4a59ce85c6ae8ab2d47171c6e4d345c8ee87229b7844b3a0375499aa5d6cad18be62283c3897c6975d782e9dfe55a9279777969651ca4ec2459a824b8b28fe8d6ca755d75e36cf6302cdafcdc430137f0934174c7345ab017875b3e28cb0622d6bdce829ea2ba2e86c85e8aaa1ac8a7510350fdad3caf38d3ee7fd9a3afc9a530e2890b36c6087ed86749dc8ee902d8c0b978a972acaca6fa7f3c522126c8342bde4769fd0b24769f35e003f414cbb4cfe805b96d859816e718c13fb37d5e4285ebce75d5fdd67700fee81921b381f1de727763f6bcd91bf0064065a370407756c165f5b5114e67e2c8f4613ef2168e99d9491f16556770d292e51e70ecf16d3eb2153b752fce95bf71492ff26b853632dd12bde6732aec35e263a55fd8889139067800aded904f69139c850aa28c0999088460eb6180f7872e4f29d04f64ed44c462f760d00028a655808d03126e3ee29ba14ea474fa9f7948add4ca2a34b0620c4b237baef5aa39b01d2cc299521fb8614aafea440b314f0e00850855b256fbee3256d8e953bf9551c83e179d29b07e9e09a25250a4755df142938e99c022e2ecd2fb31255d23aad269afc1001d09823d67cd41f2c75063aac399bd5fee22ef4e16a49768a66e2f695de4c65c2c995901d1428ac00b5c7bbed1e51a053460f761d3528282d8592db5cc235b8e45c6a57bf140c678afb44d53efcfff2cb2292479a476ac4014f825959c0a505e55b9ab5687b32ba853509c9b3008acf64a99577e4bee523aee608e673b4a7de7e21e6cff56d4830d2f98782ea77e5981f4369b4a249acb4627519a1db4485e0fb61f,0x54c0e2a4b1b099b92cb941a63ce074b5e8310b30df0002b8793075caac02f0e042a4b961cf5a4d29ceeb436657ffaa2d5111d1081e6c50b34150bd1068ed6827e7cddc24508b73be0264b4abc59dfd65979ed4e3b5351b7e6f8b0fa2f5867530872b4685ca23a3ca8105f1fc332f69c7271d316f3e519981b9d6991cf880ea0be38b2fd8d7d69873c20670ad6a990430d46a51a49ccbb488cc4655860484e75ba06e514de2928194ecdf36b76993f310407b33001bcc18aae61ddb2e5af22fecbea35d9e1a532413a2d4a8ceb5d666034ff4b73476a65d0288a1227f07db470954d72bcf58f17b5b30639d322da027e2319ae8e48b14d2a60a0b266150afe30469fccc02c5fc1b5740b713c72d7494f30c28c52cdc0bfa10c8b83e0749c657ed205a278d2bc65f8b3d8054a62cf9c396112da933c380eaaf9fd90a9d20ec93504a6b2b2549e512f8c2448e1e450cb5c11da9075970c138a885f747fb274dfa100baafc1fa389f31d7de39530bde2ea7ba247e0928991244c6acb959820dc7c27f74a3f84d859171ddc4968843ccfa07bffc61b83e74eb98cf284e88674b09195c48a36814462716bda0aa747bb4e2a927276d23333255c2e1238389877d2dc0378d54a96c6f8e7d2925a10ecab710509d006d10aa10b8ee51116918557ec2f07680a42d18a1949f71fcd06091b3996b87b77e9e4d956d144da12d5eac932516665b6faa2d3e412719f186d2c9a62ae1b418cb031ae52b216ea2b3339f9dab9666c8984cd4c8b3be8c18d081322a898756ca3db0f344572b16a6e0806065d2e4e30c57b2128b9ba69edf4a40fc553119bc70d266b8f152033039266cfdc1e717794ed12819cc394f59ef743c21dcf3c694e4cd77b790e34991a70b366af04209dc090f6932150c0480e68e5f76a47269bd082d08aeefd373f5e0fe3165177d5981547ba1573c1335aa0f65e2759044ef417d0cbfb67480f9ffaa5ba65c881d9666d36a53df458392b224c38820d25cf216b9b085e976e118dfc9ebb03cf17d17fb207a8b57ea9bba9e9477e5a7d706db69554955ba394cfcfdfbadffdd3a7296cd5b89637f646d840dbd53c3fd95dd088f3823c5887ee11a63468be89adc682aa443936f289298011c159a8c8e9ee138ec31e952c269ca8006c1692f9b8bfd537e692b8b3769b0a320a3131e90543dc61f5048abbfc3fc4d5b27b27298145fb4d2109d1eb1a89f850511d47319e4dadd2b833c0a8125d5fcef54dbdfc65580c1400ece2689366f383910372d17558c16a12dd8f49fb804c763d65363a405c8ef2b44ce225ce70e4b01df5519027becd3eac29a2ac4ffafa6211ddb79f60f6045eaa40b98e6825f2f33d3ce845cad52dc93799d5d3565ae3230c3228c764120c62d8e0e5af5ff3ac1390679a4d386462ded2690fbf29325ca1f522e5d4741ca9deca9df5b4f839a3df3dc7d0d01873176385f062044123d223e7ebde6a8c8768d7b6074520d05290ebef7cdde4c27b9c454fab55c9bb2c4f0928a41923e8e4179573dfea690babf23d786f761981a0129df0a666c791453da9a9df6d065e527c33bf87e1803186130daf6328d1823446c41697df1b9a18128d2b68d9b6ee5ec719460b6659f9e344f951523d8334d310cc7b448b5bbba7939f032f9ea8d053453a4fb81cf498dd5f0991d118ff69d0e7426b59310ace91f9fc7faaaa91142ac9bb2a6a24430bbde774bb1773ddf54bf,0x231d20a5ce7a354aff3885a1875541e1b28654017c99e19b28223efe53550175e4f792e5d90f741145879055cb05769164d1d2a9a1c145b07448cbfc08eba5e6f5fe0cfb9d5f94b7ec1f248cfc523d508a524f4b729a3baf688030733b06707786a99d3819d127bd5ab4222aa0dd0058e58fb7ad784564cfe92d28834a68fab504af7dbabe4891e3195e34a43530f2ce3b1a408581507637bc6de2adff4e4a063ee468ac869ea331328f5c2b0e1eed6e45c760b0c64938f9d24668c10f92361a04194c1145be2879946167f68ab9d62831736d672a3a8293e02a29b736e57b0eb0b36a97d1de71212e61acd97760e79182a87fea175531ccb85d0563343a84c8a55aaff7d68c3821ea77ce9c4056e569c524293d6f648bf851f64e49e86bcb0340e52d71e816d139fa4e7b10e2cdf3cfcb384c6fcab7792eff14c41c19eeaad71ae1ec40f6ee3ed2ec2ed1ae0c349d8d37fd8eef0835ad935fc49285679d311e47463a07c1bd8fd70406e4202f7d4b09242694ee55d8d3ef90d338ba6a0a1c0e900d3c489f7e092b393560d3ee0cf4ade96fa8187b7761b4dedf02da1d72d5cb55246d0a69926cc6255479335bf8a2338f752ffcc2caf5b48a6eba02f6ccca73f7168ba41167c7553ff51836af324c0cafa12cc8c884db5177a6d495f3dda9d64d0b91c402aa77c667cd44b3d3737f1b2fcf71d27bdcfceffa7f28e528e6b9c99701c7b8745b668af7d1e4b6f793200b6aaf790edeec9ec8deadd8afa4a510d462b0d5b59412fd6893a82e3898b2e168a3321ac4489deb73d6dcdf436c648324e976d376de71db2991e3cba59895ccea42d2f64b2ec3eee22500bbdd33b8b99bea0e508b9fdaade2046e913c608c0b87544fd8479ce665d91ec166d07980ad3764e3c48d19f,0x54c0d93c4394173d08c1799e3b78ead903d57e936ba69be4813f04ed7fdea88114e317e6faf3e54056772506cdc601681385270d40f972df2895aca716dbd4829ad05aa261572480775e4f55fa4bf2bdc1df47944f0073e654f6584a4000785700356fa72592437ada92d48f0f7e00b9346a86a570e967b97398f48a466cda52d717278300bd3fdd62abb693cbbdea0525503c982b558f4882abdb024fe5ac784e9bbae51f8cb346dbbc8cea2548acc018c356fa7ac28e274d772aee792ace1ac5ac80aebc3f2ea8eea223238b22f3cbce5064ede3eee62ccf84c011fe7af4a897d607b12c3f7fcd1fca765a055eb324b77e2ed6f01607597b5c79652bad4f1fa7783ad3816171b66d8cd0e745171338ea0de73964d0f94ec7b7b37457a148b82e177d234741842424731774752d079a7965aca1831b68b1b1530d09f49495e5c6528e8b975f6968b1b43afc9a1a969b550a45e839ddeb262bc5bca6b77467222e5ad5566e057139bf1fd3a43583f616bc4ec37732326e5dc589ee74b1f95b3e21ccad23f32ab0db78b33489a2584079a159c97ed7d297af253297d92a85256d5d88d79d728d3329e0c780c0d3d8213512654f0d690c486897eb41983b255b7bc4a5cac82a5b759d0d0a56af8a440e3d5a2120f353df9d6a986c6b8d2db5ad4d443fbc0de4e93c076877a94e53e1d4302f8de3a56f5d29fcab9d5249750ae6573f88af61c6293f62ff3c31c1a527f4cd71d529cab4567da0cc90054b181a0594ea95aa5c874450728b11c2d7214a640441b85bc7eca293b9207b9b380c3a1e761830a97ea821bca99227ae13416328555e8e5113d6f2aa29d1dc64e4bc066b4ceaa916d9d39a678a5841abeafb1431d3612779c457037bca26a1ba29c1845c160cebe28834450798bb6dc68e26ab69f01a1f681fe3931dcc6804db414564233cbc626028bfffa64943f01a217b78e72470b6f48e3d38df078757f9d9c71d5152490aa78d7a323737822e112a22c7af6fd2e62158b3aee6b79251907ac32d289b04d5ecaf7b49f572bd5aefdd3a874b928e04f0eef33934e478de5836b54f8c5415468cae57af3e95d75b27a2d5312ebccf7b43d8868825e9bf2077568ab5ed8b11449ec8e04b9f6ee32561bac6cd08774c47ff46868fa5318b5baeafb22004afbc8164e273cda7f123ff269305fc69939586bdf7789a0580e6fc12f15b03bd359a83e4e89cf05b7bc39a081ae0158e471e1ced3670ac42dd29a3fd2bb195757384f3f51c1a516212bf974f301883d6d94cd1cdec15ea81aaf8e02cd4a4727a205fe9556023a0fe093aa5437d254333598f7b8a7ff3da53548d2809216ed613f6951e8100b8052006549c7a1868a5a41d9411d0fa0e8f6ff7ed58d2c0e76040c33b85d652e5175316ba930a3381c5e56447a4cea8d8ea3f60b0f5d6005c8a22a7bb39d112b939bc992dc71225c1876b971ce1bd967bf5696dd23dba2e12c0b962a0498fc6bb0abf9dd167a1aa7d167686d7124d8d1976744c0b54529a2f5219b956851fad95b831b366766153119e8474ad454dca2f564ac515bbdafd9540c77e29d4790687c0d621747eccb763308abcf7035ea0ef5b769ad67e794b7782681478b85d1bb4af29cba06e58ee5e89396d3c90426a0fc50bc35c9590b9960f852878ad3f8919dea9b12fa145ccc7d7f4386b2060b091013e11bfd52e2e170f222a01178d67f780e97faf69dff7c553f,0x1b5d16e2b0c76c6692beb30a2963ad99c6e7e6e11baede383fad440e2f6f084b1799027931745d987346ab2da73a0d2ca6c4c09d11f27e0faa87fcc1dc26790ad81e9057671c91fb481f8741367f84bd09a5d1e2a189b5d2283d857441d2b03e255fafa579c104f6794d87f6dd436750a3fcaaa93481a4b4e3f40e909ad1b28d6c7dc7332dcab8158d7107d94723b777585c7b0e2f4ac2d38e43fe1eaac06598028cc461584dd13fee64c7b9d72d73cfab7d5df5682f367340180d054c864a3c21e13450ee34389604544d29856f4624a3b59f4e7254ae9140788bcff467108656b93843ca6f1ed73ff98f0e6999c221844e073edf34dd9492c9842610629fbf78c64653f673c4523f744d493d4cd51d7a181992a8af604a8ea88412e997622a4d6617215ff4f5032e76e2ea1a55580cb9d65e0a5f27b5c52f242bf8f3a929d8ecd0a715db771925cc46dc3e5cdd64513945f9caad1c2ca28a92ee4f9f95bd5b4c275d12c21d2617f3a177eb5559c10d898e9c98ee4b00328d7fe49a6a32dd3c01e27e6c8078a3878d6d0e119edcf7ae9007be08e9fd7ced0d424b0690ad71cefd70f056dd45f0531d4204a71f943a1355e5bd2ce4a68c1042f830dcca531ac1a6e058340af59bdcd6e1a3b166a3c9220761dac121a44ae15bf495b23a8e043439b6e8e963b414833bc79e86b6642d1e89283fc17f51de8334fc4572605002e7da6344c2eb840a23cd2c839644cf6449fa6de4a5c51470852ec7ac381a05d731614d1729aa1ab3b0ea8a7aa78405ee15a9b38ce1bd3d92201a69afa0e71470b2033f09ede64334c18c438623e23ddf83e8f7d9a797c7fc2bc91eeb35cea53292aaaaef019aebe0e92439c806e6695751b02dfee34877d03c9e05dccc10c0c3ce363ca26c554df,0x67ef70b5530f389fc705db45f90a4bbd2bbe53489c0daad1a9924dc581eb15a8b4c520f699396e5925c5059f546960683b3b6369f04fd166b6e71aa10c1f39f08af3f00b36bc1e2f4624fbf1a89a5dd61c6274d0b42f717dc159baeaac8c25d937b43bb4e2c1a2bd6ec09724cf24af5cab0c86d6ac522f9643eff961b1cfe190c2d307a2e061551eca3c07bc75a9005dcff205c856bc2313c3f72e3649410773c6353e12f6bc6e5e5a7495b254e65cc1c96faab979f5f40133caa7bc7d65fe5805197560a2fbffa0bbf869297dc01467e183bfbc3a643ce795adcfef07e6723c89352ef5737ff54f195abbb38477b436e6dc8327d08ba4a0f04815ed6ffcff84cdfeaddb102544cb0034721f5cd664d9a427e4382604761cfe40cc6b48f67e2329ecc471534c6d139b5889f26b0036a2b6a5b11bdc6164d2d9bb803791756b51e9123e3e705b90b33b6da58f9be324f36c2edd6a71efcd32921f2e7253c3c528ba37f05ae0f4afb55626ff5ecfea635eab70557a831e5fa613edc93f43a92186538af0c88b9d90e8a1baaecc665159f38ca8ca9fd07a27ba20a964f8dcd4059506178dca51a0d2721b717f3a6c5c41e8afb095a9237c472a6be0f215236e155012a403399729eeb61b9e7db29672ffd86c16838973691a95426f9cc8ac245a75857a9a40112a95b801c3e58f1f53844f9fd7f1fdd0658a4aa1c8e45cfa596a027470e8a6b906658e7b7c741386b3e29644a11e95ce5365bb295aec7c5ed0d58373021422ee385af9d65283b10f555c1a1066d23d753218e6b5897eb31cf39d2451dddbee617b070502e2aa7e5c6eb11d3704a13ee98d5c4024cac2d2bdcd70f2966ba76ec1d1bfdddacb21e06e6692eb05844cfcf3c7c484de0101ab9ad985726fe39a080d791db4eb4231de50ec6ac559558f2ef0040ff74a3967171d12e430a8ed70d9a8393e5ce19d838582819056ac6e6176a29c58a75eda3ccfab4d3a2a77c4102537e7836d8109a24fdb4f70b61658f8042f91d52ab580f9f03a1a1f2492fecc8439cad5f712210b19194d27ca249da14eb62ba90b167ffae8e6b901c5eb7b890cfbd93a933fbc210863ce813f93ad36f7eae98d708eb8dab281919c7887a1f2149113ac1b1bb9bce360b1fab5ef98e25d3ec9fd6a7876ffadb750bb7b3fdcf4ed8e7f7be21991cd3551d676f18873256cba354fd9fb136d3e356e770dec5f45c7fce560c6d6445c8356871af938d4e4171cf047fdfbf92441c43267d1d98fdb24d9728d1077e1c4ed4bea9b316016c57fcfd0b680e44937fb3b75d3cc427bff89562a54431283ff,0x1cce03003e1eb9f9a5b83c4472ebdeb6be93e35e52adfb7bc8922c939c9c56e28035f3fba1d26e45f061b38b5b132076d688c5fd3e3c115f24014ebb11c290aafbf2cdb8d681fbd4152164c3ef77fc7ad7ea0e3310d98a9490e7d464c07cb23c4cb3b08e98cf7193e5fec57fd06f6e6377f2a1eb4720928a041395ab747a6c3220c042ae13d54ae2b42a1fae268550b179a1ee420cc3f1e433f06e195bdf9bb0e5e2ef3e6d4ea2c3bfa1b630504887fca53b3898b5707ab1cb568a34d0550be87883ee107557a4f2fa8792c8d298a4f92050dc7c771b444e3732086cb2b00b627097b048ea27c64ab526be34004d3255c89729eca6343e9a6c2e4cf67988b4364a16dab49687d9a298a194cb6876d52f29e8f000da457aff1e2722eb5a2c91f821727c82c4f8ca7b9436f79d534d9b3cd7ab1069db6120f94a33bdc94224cffedb47bff04b55cb0275c0124ab9ff49f51425358b34e2b60587c93c5c2fbdd9afb45f047292807c6cba7ee859f0e77a056ea76296063b9f]),(0,[0x30a8ca5e5726765ba7f9a68c610e4d3c6696d02f1ebac1ebd0995b691aa39f036a7fb91267b4a64ad3e6d8fa610c17ace89ac5e0ef6109195a2613d11ed8d26c52d11630c82b3b312deb5417c6a53810719b04c0911394447d7bf5eb6c7065e1831f5ebefbe007d5a7db01f9caf76ff94e0e3d1dbd6bfa800956ab31ebadadfaeda8b49a21f56f349fcdcb8944d6e62366c2804aa078b2712ff1b105990f0a353a2d3c3b0b7ddd37ad1e01a425c97e8f985937daac492b3b5a2630288d2e1fd811f03cff9119e2ca4d09ac0dfbf89c8c968c2140c2d17a586782ebb99d253d609e769869766fbcc33b5df2e25d205093c471845d889be96ccd398bd09f0f46e5e87ab8881eb7f6c56e81223a1135082b66452cec55e66dc8ef0d2737f86b2559d5c3be03ed62b7d928aa537f33f0f8b0758ada3057fa5e635fe877672ade07d4289b0134553406b696644323e8384238e5ab702693f65cf0a871de50d71efb7f9fc918ca0963030e1923a088600570d6a209b38af99ca052f19441fb58200811d90e869f]),(0,[0x1a434930d2963344dec63dc84f7481a671e4ed4c7cf7557c225d516976155cdafeb08212419590ea7d6f29d5732a027e82c8629ccf78678e705f1231978e39b3bce0881d8c21bf9334a38291fbeff6eb09944c7570ab43006271181e498a62c21bc9a4a8f811a37700011785985d3dca4f7d9e4623a8aa37cfef5ddd775f59d602945de2573127b55dfc1ad37208e1fc5847ac866b864b8a7f49ffb38b27cf96015a8b5c824cbd4c9ca89ae98dbc9b18c3a5f8f5468eb2507435dbf4bd8a7ecd5c59a533695c18e854aeff99dba9722238c8eff0aa9225ec611c3b0fd8609aa4adb555e694f2eda52a6be87958bef380176326e0dee5c4aa18e375e04731aff0b73db9b3507b2291a94f2d8565d7435c3d8e15dc870951d80fe93ee55ce94e168a534c78e6b221eb99f31735a5fbc1c0328cdb0b5e5f]),(0,[0x14888bc005e4fd45f67db7bb22ac4bd1498c5402e09899ef43589bad3ef99ec191e10b1310a2bdd27ff0ba4d091ed1cd86cd4c401e276698efae69ab893618f4a0ddf1cc31957d9e58ef67730d7254c28566ff81eb5aab9ac53cb6a5a18e97be139b3c1ecede902a96ff4192a205518bfebfe45ca4350e79796af326910d02c1e30eaecaed482a52919ff89bd9129406d7f6ebb668f601fe52e9da8985ab128b4664acfe8ad87864b133a967388499e672b3c085d82e3e3b44066556c15eaf5510e01bbeed98d01d49f3af9fdafce3b6cc6352fb19b9c060fb0c212df]),(0,[0x2949b2fc9a687ef0e9a7ab7d7859dc91add10814140e26d65214d26e68a2a9186a3e2ffb37981819fa2c7c5e6be678be3f5f130f0c08118e1bedcb5318feffde9fcaa7d53d0f59b46aeb80014bbf7c6744f29508ff4d30b200446f49b4e72f04080dbd9d50c02875e5b922c90305afecc1a35bf8c07f3c35aa06bd31b5c3ce2a3a3194bc9fdca1055d4c57b80cd0c68d1f7bfe424a0e085e742cc673f50c829e545088edfa21b7493d0f0ee2496b3e84768d9deffd28d80bae8a1aceafbec69a4bcd19d3937720115aace137870c61da971e9d0bc512e1802065f30441afbb219ee33b59fe39bea9866e8d07bd0da240ee0df9518a29eefcff6cb706e3e7fa84239ed646266be9822ccb8cbd7a4572be64850ee237f8aaa84fc1de5855d5b2c5ffffc7c06740f15f747a2b6783e43d19104838421ce515bfcdc26603bb8f528d637ed8b69e5e1604611cd2e854c8aa27cf1f]),(0,[0x26944458a802dc0af02e1d170e83957066f96540b8a61bae7c3e4100064e0f871a0ab715bf74ef8b8213ba347dd314a82123269ab9223937a1cf5a8930b05aa82dc37d8a1802d76e6c6e4d16680184229e884928c4f16321504a62b9ac1024b79a390801d7aed6934127821e4f2e746f544cd2d4f951b6d302cf140ebf222b4c5b331c840f821856b251eda6695f9ce187cffb11e7330e297afb4011b643542e7f080e5a629cf2935f360a4c763577b8b1d84d09010484bac8735f73dcd4af652d62394b66f03d124913905425b2e9ac772981729b60c8943214b9ada3da0fd273fd35484ca11ad50a67b3116792f2e60c296d8c548611ee0728501f66e51837a7aae241c01b0dfaf7b83b594aadeee70192de1d93070143da1802d3dfd7ed4bf3bd6290ac637e464228edabb9c7d092d86085f17e20eca3b4bcad88f532ce9d457701a817aefe44f15a1e0bf664f5c2435c1c7cd44c99a4e71da58918e9c51c4eb658d486710438cb10a687ffb9f97bf220ca1007b0cf7f055104389d50c6c9f922356388739ff77a2a2fa5507d52eecdab079ef]),(0,[0xe7481934a274b724a6e8b1cd4922f8604746fb17dfb6fcef459f34c5ad66a1c482389737620b04d5f706778ad6f0acd8b75544b4900a0ce28a1dce9cbbf8021ff840296e5604b993fc2313e1d4cc764b24f4449de869d109d14dd9862b4c20417b4363c820a9ecf3c2baf1cbaac9e63d4b4aebfb82f3534a04f8fd58880cf8cacd8b75b2f04f4bd4e9e4b2dded81902f8e013a3784d483484bce0201266560621a944c46804ba15f74be332d1772779c4fe54b3a7c16d91696ab9e23389050475672d10ae5110c43c16ca89a135dddee18eed7cb7b3383eea6be2ffbbb701c5169833dd5818e6c23f6f17955a1831e4ec69ea4767d71d3849dc655a1f9a72176b86734b377ca112116dbba35725264005d82e3e5284395ac88fde5084fda2d22fe80f0bb43ebcf577014d8370da229e408347d03df4589c397813ecb5209d641ae5abb79372b4ba0af68a65095c12b4f4d27756d76a745d73ff671d43f99242ef3fbd5a38aef7a6cfbef67bc021a07eca7de17734b5f8f978db8fdde48e6b418250dae3d8016c4fb8e5fe1eee9c7b76aecf35589d0b179a32177d3fdbdb99c2a71f970f]),(0,[0x23d242994995413c7093d5f407358d241a8e1275d6ab0b16d0279659540c3b34d00e78c0860bc0f53bf8d1e1205a0c2e2d0564e909237569bd654457d6c6ae340e038994a40c5ecbc78a48e475175868117c2c451c2d4fb0245472ee183aa4a30af35031528b5c76101ec11f231c38e1472bce4a042a02d060b2e0c84895adce6a9ace48cac199e2546f2d92cd12f8d2627bdea3af073136a5433cf9b96c1f1bad57cc58eadf254b75945782b0201ac20e72ee75fd078a376b901a666c154d6def3394be52ec7636ac7a830aaa39ab1f17fed2f0065389fc9c8f04833a513fdc7372cb3af375d12c8621b52ede020b3572d198a857836c982f1fdc1331462875d8a01a48479d2c7a41613a69940dba6f96199e1462508202fc1e78187138224aa1f0dbbfd0fbc9a7a30da2ad336aeaa85bfbc41781af3d7ed88b1e8e26698aba666133dfca0bdbfd03c5ed904a8ff68c24ded1e8fecdf5933db1bcd97099ee839cd35a6fc8c3195652d5c85ac918743571aa8a83247796ba5b3caf33429673f1d4d1cb623abb13c70e01276de02fc6da841602dc30dcd3b36e57e18f41d5b0c1e6397b38db2fb0682795ddbafbd468b248a4be6ab0625a73a6decf3d8f9bb984e004a731f9bc442c96324873b69c124c267e1975f286b218516b3883eed70323caae48265f74bfcd041260143ad7f3b41b61689c9110751654ac8b38e2d2985f4b80d1d17f1eddad5af09699b8b52eaad6ad9647f6dea57a9a993cfd5e74a3b7d11805dcd1d648595e0075aeacb34dd090884d67edfb7766a77889cee648f0a9b72844d1c484c7793d32a71daa0f7df5eb945c104ebdf2e8be0b77fd614fca6b239ba543df976d04149de0ee491235b4e109b834292d3e2223bf44dc9631398e1ae52b1a7cfaa1576fff64269ee0394b5d3184400511c835e8ed2826e2a315e8e8475398acb860032053080988a9371fc2bb8a12270608c96d3201f44286bdcd40a65c690d75e5f67021cbd21d24f8f25a3c7b052dd14b5959187f602d195d0d2177f21a2130884c46c0e9d8f53df]),(0,[0x6fb76e143df99a2a87206d63296124d7321f24c921946727015a0cd10fa541e613f60ae3025307af3acd964ebf8af48dc9b7fe2ad0eedef4d62763b9c98f6d732a740f00b3afbd82649512dc24a7be6b301dc80e44eea2a7266864b2f6809d6b20b0ebd5bd562491745bc1c0ceb3743348fc1e28512696afa8f7204aedd5f16a399b52f79f0ff33bd833cc7c5a08e1f40f83f9e6298b04c7c2327c126116822da87c7c80d81a4d0f208385e9803ea07dc4fbadccc3e3b4839dc002e3f53cc9c03c9cab9a4bd3cc7569dd21c891da500b0d1af4a2fde3bf39275d82535e54b6123275d8afc76e1db0c7c3e21c36e214dfd286fbfc3119ca5f39da92ee2f5093779d6963078ccf30aaa2cba94cf0fa0d5d2766cafe0cf7c5f5d4e5d1340a0ef702014ab966848ba7e419b5434d57bc79132443f14fede8ea79f19eb8eb7c1e270dbe727a54ee552f04a27616e232e880a6d0ca018ce0814bb959352d7d55bec7804762f091da518149818e1a919cc627b5897114393d093856a3ebc5c9e3652ce65ac8f])],
[(0,[0x64a73f98bbd15582373454e8542574ae32409bc11ee26506e841764c503ddfcd047162b93e145ee2c0d38da77f0e18cb76f8011c2c6081ea685582038cbd35029143f1cca16e3fe3858f64003b49625b9669fb91dc6b132e30665d76ebb4617d4a323bbbab38f4a19932b53ce52b1ccfea375fd7679e3941875b1bdf6b232819986f93823ecbc422495b5d27101a957302caac498096242f1aa263afbbf86fa3ad1efb4b2e3518c884dbc31800f1bb70c5a142fde293690ae504696c8094ef566136910ee3015f88dfb8b39aca0f897d1335bb04cd958b09516da871219b7d3f9d42d7a7ec30fef0dd3fbcf9fc981d0167ef6f7cca0d57a934e8ae92b08f4acb6be077d30cbadbf12965d2e4e8f49b4d28573b661b472a514f800c80dba7a7700b2b1ef90b49084e8ddfd95564016e74cdd89bb487bd83b6877d5e6b7e1f3861a456d3fa2160a164c47ae551ab5ca08cfbe5b7e64a9fadbbbb2ecf2156a369ddd2c88f49966c93528886f0753762df2a0b5c3ecc221f6d420c378825c68a472aa23c0e24c39505d75158fad1dd1d6e5dca773b91f7624e769bc61f2282e7dfdee095ca867f82f57c12b375291791c90912d7fdc158313fd90e166001ecf0aa478cc070382a092ecb00c2ca1bcaa15d5def176eeaa7b6e3d3b9c5c91f3eaf5e8b711709bfccf34e74f63ca3d4bd94b46b29c2f72d378e1eed83b5d5c9d5ae7cec3b1d92399a57bfb6e01a4044c4b8cf28e34869e28004b360761ab56118d2a51ca6a75d19f9ebb088b945d55a4bbc2ec4911d39d58e537ac06d92f2d01365c8692fc5f5aecc6e1a898a38d6fd262bd022f34759d7116111cc082df786d8ef4f4ed2e2dac43be8f1cc1d0d59007386246250958d0f3e80a5c9a3f5bbbcb9d859c63d1b1fb229fa1a3be6c75ea6c44cccadc4f9276e2bda688ea8e5f6ac43ab3ebb3ebfc4cd2c9c2f22fc333732fbf25630c49c5b609f55dd52451c545d9ec695206cf85e216fa43fad23ab6a23a1673e1f31f9e9bafbcbc24f1ada65da70bf7d2faad053ad98464227d5d0e44906689ab10cb94a1e9cdf8ecce4a0f2a87bcc5fdb9bae625b250a7aea5f838f7ce72cc4321eb9821b564ed96bb4662e0ab6b06a264443e6ec913e4a392bb7f8f7049ca48dba890098a874e668985baa1ec5b7809ca7f627bfd52efb0447b89ef202b6927a6109cbae4f2526ba11bc755a5b7284a1cfe31a604288082add12a57f1233b113b1054ab201f28624847bfc8d41b570bb84b4628b44cf10b8393ae90f5834ee3f98d8bc4feaef8e4f53e803b66dbaee513498b1fb912e2b4d33b420ab50a5ddae6dfa970eeda1ac913a23aa65a7e108926362e802677070b63daed1febc2f7ed9691eca3ebc6439ca24acb922c37241db0f8cfe6a98eadbc81c1b3ab9172f12e4d852fa1e0b516686b275f55c29d8585c127cbb69cb71cc34d0ee7a78c155144bf11bf4579c8c831d45e94344ffbb2e4c358aaf430e1687ca865b79de7ee14924eafb9c594f2fe391fded3957debef343a47db5c29092801a7b3f637c931d96e0c3671af40f30a9cbdfb513d6b93c6bbd21089c93504c9336d27e226fe6c493768cf4cfaa3ccb635e65e294d3f9e69557bfffa6b56d05f64a6cf8ffb2704b78e574bee75d7584b9708c97ea89e075c7b9d66ba646d71d384fc1feb2b4bcece4855abfc9f224b28b3e94d08ed5df412a1b5dc9d65a81d63b79db06a4cdeda525af3fa19f05c5f9d814d251abda4d8a42593d1899fe882b5295e5be3db7605feca8e078119a3baffd47ec7bfd8baf8353a0514d79defaa21e9dcf718af314654c3d473418ec311d73a864f6f76f6e2de73aa38ae718e02a4f88a70bdaadfebed2f8568eb2a45cf8c6195297e9beb98a4309f522291cc10807761fb2d1ea67021de03c89d959bb4e32e14d3d22cf03d84791db8428cf13405b7ae3f0cd3af3382ec099deb31a3fa1b9c9f2944b8f540d61e1632579b9e307ea41bb3f231d1b474bce6b5733baa77dd9873777f0bf100a04b2aa92ea49980b6f6a287b490bb3c59f1c44a8e1088e11f4f4a12c373fcbc2f8c2d03fd5ebdbab1750c7e64199eda8b2cade2e9b34a88f6e7e71a2d09531fa78a2ff]),(0,[0x315428fc1950da96deeb9f8f42e75e859d597b77b2142bb85c786ee260e61c2510f06e834a4ec24a17d7b22d0d144dd0da509c44a0cda508706abf52141d6810ae20b5875821feb7ce17268202f0d2608716f6b5f10a0182199c21b4fca16b9c1a873c534b1f71d4209fd59674eb2555894f17feeb3faab08d8753a654b233d7df70526a800bcc788f7e89a825c5483e140afcc4120ad93c5540192dd860435a58391a11800d36629736501a0add31dc1ff1e97375a092409fccd80660d22304d93b3abbf7f6106d2b31886080b1b35e7867ef5fa58c1b17ba9f0eb873affa8ad0f5566af1c35a25a9e90a239df45f45f3f5a4ab10003022e3851fa78291ba3f89248f0e06dc9bb086536f99490322c00b00f53329177325c94c5b1eb0e37ee67c64fca5e94c54794344e94ec8ba8e65b91288e50150579e1f65991ebe1b7b98150364119f38952f4db6e53060d822cc96d53f0e64dfb9ca77b80baae1167029dae6cbcb28c91d0c60a5478bfbe0a8423c22533652816c6affbfdcaead4f345ff4451bd3ee4f79ae4bbf214ea6c6e31f0c00dde38bfa5c4be50d03641e88ea0282c68693762a6692630e3ad9d7a53eb3f5744baa3bb0509d6443128775b374ea79d84985e85d7b4bddf1c79d73d11dcdcb17e941a9fc70096aa61917c17a106faf516d292fa121bda53839dce72d328ab099207f931815accf6bab834fbb14d382256270bd38cd51913bf0de03f8983e021530e17f7caeaa7aa3fa8a24fe3798692d56e97ce307406be1d52e11eec479bce182bf86bc66fb9e4bb0c2b29bf6da62f1fcac78849f3c0ed9fc286e1ddfbacf3a828cb334d28ce463cdc56bc8554b9e312e0f498510f5bd60ef0e862f56d33506e4b85ff3d668865728f406279eb36012d96d8145b179fc6f0d4cecb919aad784be3ef297d0f7555a44fbbfd53971a7baba46b0053d5afdd27d1080972788e138d3ebaa35cc9491f5bd56b95f47486efa7ecae1d4a15631fc66ca139804b7b519b19b5ca00dd7f]),(0,[0x10cc22c2f06e37dbff1daa81cd6acd91f3937a0d0e8b60b0ea9149167fb49d3d791562a08acc02be51c6717717cddf091f0658a02d2f1fb6e4640c94e8a4e7197c8a49db4a060dd91ed1947cdb786e03b242504afef9ef5db08a4c45e1c80420c5d82a5218f75ebc1a3777f5e43cecdcf00d760f98404c73235d9e4c3aaab9c00435e1639b4c3d8c55a6586c4dde666efb43995fa24ac681fa1d490b09329c7030c1791cf2d8884fe9072d6008691947c3a005df80d6c831b9fe77cb1c70bd35933b7f2908ee5bc0642a283dcfb037a6d2d5c4d9d56d36252cce0ba36fdcba0fd78bc0bb58f2b0a819aacf23ad679cbc617ce01fed4528214ae40a15dafdfb5049421cbaa75a0c31bc0ccf6cf9f930cd91fd78bbc2d81ac2d0466f2ebadda04bec32999221c5782f33c6a888ac9a15188b8d7d428823a1322c6d5ed4d2610e9d335dff9577882fd81451a4a5e33c5f5e9be63e9e93b21c291a796f0442a2bb92038d97c518cafee30c15130139e6e24e8dc864439551900aa4f948b02e2f89994e0a2a42de36ab027ff5b040a26ba05b260302cc0dd04714cfb833f38faee4f292d693b585f7cdb9711f2a5d5765461efa26409718c80307f74a7d4bcda85d33e6ff66d42110143dd19c421561d1fc34e6067e315f43091d25a269a7a55826c43c25c60bce8c2d252c3760b74952ca763e190237237edb08c37a801142a024b07afd41079f7848a2fde99575641636f5b1aaec82fc1a3543ed60ecab95d3bfc7f5ad3ba16d9bcf8a69f604e5929a8b9d5f2719aedee8e7b4c9fd2774f63e5b8458c6968b70d28c6f40642555a98a234c39d83df405dd660698099b5bf46d4bb03b51db175cae340c43ce4761614994452428d4c3d72bba1b0197fbb6b4d5523bf828c88ad6959ae69cea8e200b6c526543c656751b0d6d1f4c8bfef334b43eab1c21c3f854c8bb952b828de13bce0917f47c1ab8fee911a940bc0a2642ea9fb95f7477304101c1f170606dc37b7f]),(0,[0x936dd92a78e8c3f24bcce755620e403f491f2d8179d279471780b4b1fecfc9cbb942b02f0ce844758dc87413864f982ca6fe23db87b14d6d88060e9f37df6cb63dcba4e7317054105e266f178b85d40a6b6c00c74ef4bcbd0f75c3120e17a8e9e14eada55af5435651059962f8d039d5c4bfd8c44913ac08c098be3fd91f59779cbfb5940620b426afbe1df4d693d70f592274a76fba2809b631547cfe8376da26bf3c8e95b4ae797da2086904045873e2fa1c260ee3a6ccd3a3a997499bb32c5596089145cede490cd1f4efe01d99905960445e5d4c6efdb805960f0dbfbb46df1c25327c865157cfdce1469b6030b38a96041b765e78f0d1d7decf991aad20ca2761252ecad622687f19ce9461f37585d6a8fb4ef3623136e0d0c920d65397278aee017e4d0cd313675e237ede502fd5975a9975bb726d1bd0dae2ac28a729239e324dda5395e181f5ba5b3a7350a529fd44e105200db6ed40f3cce8a3ba6ceedc21ed90a45a3dceb12ed1f1025904e3f7e5311104ffc47c57a2fdad27eb8329a72c7dc513c8eba6f42cdbfbc3b65c34af6923faadd6aa277f194257f4130bcefbad0aee84aee14a9ebbb3536455cb013f1c1b807f735eab16aeccf34a01a2b0cf0eef4cef64a69fca1748dc249b8cdbf9caa4f74285375ed5b6ca696b1f218d87f80456bb425822188f8a290cdfa216d3473f2a44aa971678e1d662fc0b3258ad2d781a68f7ebeed9c0ac17b158601e875e6470c0a002488d6bbcfeb48c109aac9da6441ff340261f871e80fc83727761d20afc47e626f0ecbc1b50c71d16fb1d07c6efbf624ea2ff]),(0,[0x37fa8edb4a968dd1e092d90490023fd1004e411a0dd96447f7f066cb135507f1951237d0293806a5c7d7d6f845a7c67790b89c315b968fb5cb5e7a22d30b86a4d6ff1bdc3e0f1e550f95bf5fd4679da28904536eea6b92b42671fc907d1b820ad095b11afe2db3e5e03ff89e382105f9c99c61ab2c047b83f6c0048abb109b81bcc50b464268883fbee1fa456ab5c0c80cf3208a50eed146b5880324bd852f6fef]),(0,[0x1d33bb948edf4d1f8520c8bcc00627bb0d550394bd7f2edf9951ef9f2c502a06a5b28fd45f2ba301017605e1973f4f10ce254d151c16d2fdfeb0b5ce450abc578e8433ab227dc35689fb0419f3ec282355bca8fa19b3efe1da724089f8fdaf468cd8455872064b45c1fd0fb20d1fe7773c682058907fc46da50a42497e432cb31fb8860f9576c62d5ab4cbfa3b8bd402f1a10015541c2492ba813668f6007]),(0,[0x10c31c5c667b462dddf583f7f038dbe4a072d4fe8cae2c5a0d39b2cd54c103d10d4ea162fb960bea257c9cc61f754e6d33ee7a13f674dcf08873a0f83fa8e7948ead3216265ec991500252da79afe433c9db6ae8e5e3d5576e84d39505a2c328689ec0d2fcb0337f6b4ca3d1074bc6ec4bd194e2ec8da9d150773111da0b33c4798690e4db1cbe808124510bea416fd03440ccdf21dd57b8447e32931be1ce1001577bf9018e3f87cd1c26f78ef368705b9666fd81bdc69717406be6abcc59dd63f766714e7541d4056c9c63e53b2a8a967af19927186d1ebef58c295ea0a6ec81cb118dd76b7789f12790ebc8fdc6681782220f4406a44c1708f8f33a5a0e21b901103031140622e0b8a4f43b855e78bd504dbfe00297eb75122ee944954ee80e08d00c505fa1b99e50d26dd5bb51c3d4857cd4b76766835d3b99c38e4dc9dc74b5101ee9597d1c56daa043399778909557b847a909cc2843969c29e6ed94bcb21e6b8f0f0ab0b4c941cf0f75c9e3c5d6060807a20c6976ddb8c2d4e5b7578c28ff98f17a3268143f9df203f8b97ac298fc536bc403c83bcc1122772fcff28f81cdd304baebb26a20b796dbc0f1a298892c7a2ee6a89d39a80a1b2ff2ee9b]),(0,[0x3423006ee9306daea342b7f094172b0d8f8996f0edd206bea767257017f48f34bd685a7036020db21b45eaaf84c8090bfd6a4c87dc23daaf2cb1707d1f2feb4c21744db5700ce501af720d9f4e06e585bbfa452acbd8edae235c6dadc9e85a0abb1c4f36d05bd2c07586e98977a99a3b6ca4137017d2eb8b3533386780a3e62729e22774654578f6c271fa5041cfba2b4d879fa7eb285b1bdc1f8407b186896b923374c06e5f1415bd36804b8c5d947efde797d690ab8626e7d14f8f0d187f381fad355b9b16c9a77a583fdf745fba514d274ece9ff72d83c412a04afa25806d61ff387651504a9d75fcd6ec6c2768c1016d1c075b15223df513d420cc78b9598d785276240c76ca8af5b7]),(0,[0x486ed5383354e351f33614659528d6dd5870e3f0f5d147a17ba67345097a31acd22eded2abd487b9eecd223b77c3a42345f7f26635f0aa9b1783196254e56fdb45ce43c0aa34ace65442c3154bb20ef697ee47fe89270a699a61f1a4b1ccd9edbe7133abaf09e33b12d02a7089036a9ad9220e16cb8e1279b493842b95bf2b1fe79a7]),(0,[0x368c710323560967a93ee16a4359e5be5120bbd7daf8268aef28c17a2a295e673b7cc8cf8de0b797a7f1af36eab3eb80b4e5142cd98e83d5700ca563db380b2cb1590e7bf82ee5b6803c00fc5a0a99cd1c2f79ad5efd6cf7dbf70afa2d8366670ad2dbb29c42914ca706f643c3e449c9d0095503d4604d4780bfa1a53535f96d2bebb79d79129e815f31302256c4892fc32bfc87c7668a68441f1b660be1139b7be1736773654fd3e86ed83122e7afa851019c7e5682d2c5b4e5f94763e24fce7ece4b967bc7d4debf92ef4568b46dfc159223321f5f1425051ce1476d562b]),(0,[0x8135855465a8dffd2aebc848c65ddf018ba439081713476bcf7d49d428dcf421421f5e6739dd6185808d0358eca19ef918a9f6c80cc1c554a06f8072ca838726ad021fb9284a02df220ad749c8757b1aa460d832bc97e1402157debe86a63d66c9e0a53b0f8e676dfa8e7bedf0f4fe11e0c8eb481e0b55ee410d8dfa7669a11bad99651cd2208f4f58f24f4ff39165f8a3b7673b]),(0,[0x119ec659ec4834754d0bbd61d1d671f336ce49f5ef05ff415fd87860122f82525681221fed59442fb0120663512a14ade44bbc4004de92fe859f17a595d7f4d6ac789cf96159fd0c66a7f517d8e561f240c30fb3f40e996aa3934bd3e00db548c2aad4bcb21ad98c4f46cc55e2904395d7b643f91ba6e09a283bba3a172813fdd1febd6c1203ba3f780a5614195de6affa1376d052958d7914709496fac9207ae0a9a70460de888ab137fedd2618e13041712a15fb77bac5be60d66fe4d97a6654443ddb7db9db0e757c0c8fd4e5ed154b04df6abd9fb3c494044762e85dd754a1601a43a0b18e90a445e90082efe0a76e1b8a42ce8b3ce71813828c1ea051682c47e551372ab3ef25c261ab290bba8c74a5430bbbc5e2b8256659b6e45b088f4b34d4e214ac1b6dd46523e6364201f73c71be4dc28923c5724c8c6b2d9e2630d9c49dbacf640457c5f565210ec8fc04903a24582b031ba4ad24acec09bd6d3db56a427f9cdfaabb24e49936516764d1b2a8505c61688f86f521f73655583e1e1457e81663317cea56b000e88ad8091bc641acc97c5e34a554dd4a00dcf36761ffaa32060deda46d741c4537dda95cabf7ff733b6acc1ef15bee6759b003f2625ab6b8a556054c61335a0c2b908d3ff694d7175620b7bd776bed115608c6dafe8c9d4d874fa9df67601b408c23253264bbe5b2371cbdec41883977d1cf6bbbe3f038ad21b60f0313a06eee1a6de5b81176c23cd953001bb75633232b7b44e2a8085c080c8444bc93d358c2cd1e865550ee981150da55c72c664f26d90a6a36f526357cb3cc09b19f93546ac258e6b9b0313489d6896000b59312663ba4adcf00af646adf38c23ac69549a07991c8b4e454ca5359becfcd6c8510a021e0f906617b469c7b47ed4f83ca7860bc4b0131285f224594c9f3bc4b05d6deffd243a3e3fc0d4db5fe0383770d7485a771d6d99a3da4a0113170168b576a7b815165c2b2e997885d1aa9b298cc7ecb29a0ba2aea231be4947efb0bc40c1db86ed9a9bf7d040ecb5a2ef7cf912d4c4824dc0cc6e9478376018ec8fa062373ff14e3baf38df7d65b183f187cd6033d18cdc24832f38ef48168f]),(0,[0x1f6e77cd6df1c6d5c6eac5d1ee6791e0c89605692b19494023abf62f2a14304088d328cb38a0a1b298d217a708f50207ee0308bc95b4a5fe5942eccd2b3b45a6eb660888b212ce2759bca58b0b4f5d6b764304bdc14c896b7cf0206b6d83d215b746fe38bd13eb4d82bfdba47]),(0,[0x7e0aeec0f6d7ba848b00fceac2bb68d2312687e8cd38fe1563a56d48c57051bca0a6699bc71a02f6ab09267ba3ff63201f02c45226ad73a8a68e763dc8090ec35f319560bacaf11c6198b04eda39376d3f93e15537d63da99a645e7acd938bc7d1e6db86d0303ccb8695f623e1da5b32c91d8a65fddc15dda386f0f06a7a96fc6ba8a2692f14e7f75706c1eaadcbb1851bcc7afb1859c1e15389fbc775aa47f14444968d3a7498b3b76d7993dd4db8d093209125a2e8e96470bdaa289ba713a1df512a316dcabc00975b506adfcd2913477f8b993e137b9d61afbad3b369b74d1cf6953bc9e33b40e606f37696a3497875ee4ffac7515a95dfed55c79c4b5cfd62d58beb946f81f2407b3968462864ea06c4f65d04bd488982bd361d15d325a558b309a6934f13416e538f26751c86dbf7d02194b197f954dd621ae12d67be2a08a1290e504399db40e73002244a15a2f4b664bc4219479363ae619d56f2ec64a905f4eb4e824b1e9f5b3d7b295f]),(0,[0xd607276ec58adea73997ed1743c46988f9705a195cb533093f768d42f2e357cfebb26c950df34dbd992613ce98f39632acc66bca3055198c74180b8f0eab9e729187206c5c0590c52eb4936ca3b711f434a413cad1db5e4894a3b2a23b7a7b135fbcea874c445e095aad571bf1c6aa6a1fbd3bb3d7fdde9106bf6202b2773709b2c8df8d11180b2aa1159020e4899c3bfd0dae0a41abc11d860e4c8e1870153bb963589506217a09e16317a3e6f6c344231e912a912cd0ec459699c831ffcba79295b4f1b2b]),(0,[0xda87e05ed688f6fca3c31c99c5962f598fe221f95cfae33efc3efec676688a3976ea384fc8dc1b365dfe9be759854fc36b39e4bb3e4db671b498f7e3aa160179f6fb51264e6117ce046d35d8b5bc7ca141772914a9917ceccbb1d1d61044282bd3ad99af3af]),(0,[0x6536d69473a2de03bdef3d5ad758895ee7899e9699b00d0de959f4ef438168232e748ede4b8d3b29b9e872b2923f06e0f79127f4e7d4cc35f222264bcb8205788734d1581303a30bbf0d02eb563b802904c8cc7ec8535ee3c8ca735086a9ec1f6478c658e817d2cce3dede28473744aac464b2be833a79e3023e30f7896c3c69a20f1f12d43ef5c1ccece0aecf90cb22071c4a06d93835d770635145f945eae6c3fd9050ba052ef084901724bae6d5a054522ca1a95d05714e5055be65a39268d7b53e6da209ff30b1bc1188cbcaad4cca5a50d6a58889ed1cf9425134245648172824fc519467a704166794d42bceb75fba3495fc8644c8beb6709bdd356b5a156d2e2d10e14eb3ea480bcb9d630e90ba1613128f84c4839fbedcbc321c2af7a6c95a1a13d86929c2a9416e823054ac666325b5b515027414c23f9882167f5aa96c14ce7bfcdb5f4891867faa216508448b06a6febb194133a68f6c5b718d1e6f9e8113547d708c279de4d0025f]),(0,[0x7b8d595c32b61bc57c4170bb645dce2585e92789b1f89ecc07ddfd675cac868374aeabbf6bc7e6cd3b082d46044f4b379c2884b78352f7cfda67392d7e67a890e7386a60e11b3ac9c4de093cc9eaf0b560f0471fe44c4abf17fec61790a6daef2a3381515b435b46e0a0243b3ad0980330987067d761f62abc9cc14645b1357e59bc20f7f1c305bca23b9aa113af45a36b4253343b580dfe4a319d511266a2744ce5fdf9c09b7e2bdce23442141762095a8aec3a250a25ef11eb20d7ffd6fed94727a172b43a5b92fb3abf06912b9f670602f087d2d97aef5796dd2effd70ef6746d1901af794343b8ede5e6349c20e7e2d4feb9343d415603e0fcc8adf1eb19f6d99b9181912ec5e253781ac767d2f2c3380c20ec299d1747f0f1e7e313cb3320df9aa5cd8119293df74c321fe9a02f2012a9c80ec78807a0f2d70781ccabb35b85da776413eaaab170fd73e150d100577e6be501ffc84cc60ba4edfdcce83a53ea8c6dd745ec174ce0d4fb2826409d77c3f2e14054a57d5e3e17fd8251aca1abf304a6a8cfe8096774cd36eba54682a4f28f7b6b4fac3cc9379a4b8df9394599c9867e253144e36a6274b46af1014a84861e2203997b5f0bff83f4cd152de9337b614fafe0baeace7ec1736658e27864d527980b6dc25b7effc930b65341e57d5c3ed0e9dc77cf6fb564f9f8ed52a023b187828babd0666a7f30a8e6da4156fd94bab1c8b23b1e6c3694a42f]),(0,[0xbf79c9ec13ee50d3b7bc4bbe5778383a76a6308047c8e6c5eb6360ce8805f7c0fe0296e9ca3f13753477ec0604bdeecd9d55cf45df89caaa0e4249f656de8a716cb5d931a3507a2e7f3396808a7d17928237e0942f6cf96a93b1f0fb17f17b0d1496d8305a64bbb73b5664c9e33de75d7552f16c88297e8dbf286330e2288f4a01f63610ca8b5a9b63a8f2e396df7cc63b3e6aecfa247698811f56ed27102ec0b4d31c20ebcd9ac958241beb9ae4851797e3deaa34052a0da32bcb6a348b749602ae3cfd0e719ac8cb21d63f7f4139a4ea765efb95eed01b832d9ac914e2a7f83947cf6fae3ef444b9afe27b986fbf0c13]),(0,[0x2445c3ba91e00bfdcea6525e5931af93732ab6955c2a3a1f9a2cc11bf20042b21699f04c32d2ee6a31a4bae761a65b1d451c020dc5851fb6b885290264c95764d106d1f58939f1645c24f15674eae000c261ecc608324f6f0512b8738281564e7939d86287a3dba1c6aa6b4f75eb270f16b54130594a8b05a5cdd016a71419e5c65df9f9cf2c6fb6e382292a028068a2a13ecae78bce1746ea0b0e7748099d85988a185d779cae2b1151b7868687c98295a356a1a0b4358e07440196e0dacc74daa38c1117e2507a4894cff03fdbaf4d076a67b09084502d8cc6ffb5b82bb4c0a3c3c6406f30fe131dd819b1a929f320cf45f]),(0,[0x1148c3b1b79c872443e4a80829bf08dc1266bd0c25b333a71ba1d888fcbc110ca334d79f308995b4f32b5ca84bffcaaa3ace3d370a76b99955b9bcfb794072d0c0c975d0abd58c791dc6261be08d0e1b19771a115251ea569001e1f1385c2f48119d30dcb15dc1ec4dfb6680eb442f4eba9b544bc1f1969897ffc9134718bcc48154121300980ae63394061b36ed91a43a6f7453af0db30e92e130e6eb278b293dffe1325bb55d176aef2fbb299a103fbbde49e93ed0a974eb585f6044a32a97a55ab556da4b9ae05ff2b4abedf6d5cba957e10421ea1f25e6a3ab3f12c31b954d4dd144fd1958b8c40dbe9f5f86c7af9dde75806af51c01696ec991425ed2e379437])],
[(0,[0x302bcb187a3e3f85621c9ace8c10c23c85ab3b69102546f3ce002e5405d6c281dfa3ccb9e55ce30d7601263aef2b05c4bb955d7629434560449d48697a50313f96555582e79b59f514072915a1e199db9118d7be938ac3089f672d973b1489379813913a0bc95ca13a35983d467917faa1c29172a2e3107beb5457ebc449feaef70343e09717088393cd47ba9644307bc16e38db6d1c793bf249dadd601d890e91ab17dc69b8f6ccc32aece6c89484ffd6b1a5db4f3b9b41dc57f9f9db75e2131803711c26be9a3ba2f339755cf227b55b855c8eef693a88c040cbaf1119825b3b27d76ee4437d1973bf4f01eb7b0cd00b9b0d288812aa890612adae9278408b3b4c7078dcc22715dc2bad0b65f1e975df9f1a54fcf686542b805b116bfdde5dad647f281a3eb3338a153156ccaa8c1a9100665e801f010b97b99107cbd96bfa00406bdbc40d8bf3c19244b729896cfa0a21d5c57185117ed9c7eaa115c8dab4b9f60cb7d7f775a86164907534b8f461e43d0d9a23c1bce389ab5f0b546986b15d59c7358077006c182c8f30f30c51b173f6ddb4c27c100b8e685ab960fef6dd8878a49931090cea5431252ecbbebe4ad2aaaafad40b5b2abf5ab68a01622b08b44e5473a210d2ff70273280f55bdf9f970dcb0c6794c5d0ecdd1d75090d476827af869439575c5f35a557421ae9106d233a9ef11b19606427d04aa7a4f5143087998ec7f3280a4a1860ca74d20cfcaff03a717015ec31384636ce42cc7af0e810b009df688cb188cf83e9bb600b0b5819429192e6b8d84978bec76f2c811e8b9ea4dd1f04ec99904a1dc1f61f875d3df6fe20892ae9dc403402280e540b3924f4cdf136168b3ed77ab7deb16aad1e151023676ea82861cbae0eb4d4e49c735a516d70b7b084eed3ac439d23a332e82f80366c93cfa6a5faeba1db1334aaf1780d737329f4f845bdd7bfa01b9084e6b42ebddf49fa3ab4aeb6b5a3f3a2c4acc54e81d3e60b85f5b38cb4db692e61f49aa4001c8da9bdf610c3742af023ab29aab6b6f5dfe0fd70604e33d1ba85fef284b84aefc97abda941a61e7314cb7f887d219fa8dec7940bf9e28b9012ecc8d9643d2b237b1131b6912a388db5d8bee47a2783a6171a96967065816c3c6f17fec0e727180971088067b48855ad21a4e05e58837cd0fecab1730a491f9c0b6fe028e2f8ef4248af8332aaf5d098a8301ef48f6c39dbe32f14a82885db55c08024627a39189e7d6270a07027d31a0dbff0db5c0f1c89988c1b355ae9612464f979e0fa1aa68d02c7d79f42bd6464d034fc86698e355ec6da88fe3f25e163aba409d91c19702c2f2b4b22115af93bc869ab9251b4e1eb80ee3a1ff294dcac9b5078cf40d5d7366b070ed25385eafb07365084669c9fdecf47da55e4e53ed2e309e980b9be77369f0da37868163cc4da7ce807185e15bf9e3fcfef094999a1f106c0e264724679c5a3c145b552a1f4a17f51d6a468e69f1fa4f2a97cc1767ffce3be491ea99a82c4a99a9a27b0beb8db1ef151318fa96d9ee3d5a41df212ae3bb386483a9548fa319b3083ac67fdbba0e083161f6c44a7cd9d808e10b0f282eccb2493761ef7fdfc3571a79c3ee6d617454702d71c63549f7e5e41ea47a17cabe8916a5265cd0da6884ca526e0820e2b4d7404de36afcc1e4e4e30a06f2f15775bbb72a1fff9f0d5ea098da5ebf3c68c5d300d9c3efc715c2e21550b7b12b64f340f723200732f933f2522b168a16a061323f8cef2dfd01f4ba1f96020c34bfc5dc37ea1a8aa5cd8d309516519136c726e733337cf87c6ef8c1fffb5604346ccae765a4aded5e1d97d2ea9ed0c119ea41677c3d8220b6a35fc7a2227aa0be962fba2bcd0818743ef23aa89615a5dc9f])]]⟩

def geC : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (0, 6), (1, 6), (2, 6), (5, 6), (1, 7), (2, 7), (3, 7), (4, 7)]
theorem geOKC : edgesOK 36169948434793600 8 geC = true := by decide +kernel

abbrev PC (i : ℕ) : Prop := unitAt 8 15 geC certC i = true
theorem lenC : (units certC 15).length = 184 := by decide +kernel



def certD : Cert := ⟨[
  [(0, 0)],
  [(0, 0)],
  [(1, 6)],
  [(6, 0xe4)],
  [(0x33, 0x6996), (0x38, 0x7888)],
  [(0x313, 0xc94526), (0x3c0, 0xf84210), (0x1f8, 0x73e318)],
  [(0x7c00, 0x7e0820820), (0x3b41, 0x38dc30852), (0x3b8b, 0x38ec71c4e), (0x3fc0, 0x3cfc30c30)],
  [(0x1f8000, 0xfe0408102040), (0xffc00, 0x7cfe0c183060), (0xf7401, 0x78ee0c1820a2), (0x7da40, 0x3cb29a183050), (0xe7093, 0x70e62c584c86), (0x7bfc0, 0x3c78fe1c3870)],
  [(0xfe00000, 0x7f80808080808080), (0x3fe0c00, 0x1f3c43c0c0c0a0a0), (0x7ff8000, 0x3f3fc0c0c0c0c0c0), (0x3effc00, 0x1f1f1fe0e0e0e0e0), (0x3cf7401, 0x1e1e1de0e0e0c122), (0x7de8001, 0x3e3dc0c0c0c08142), (0x373e120, 0x1b2758a4a458c0c0), (0x3cf784b, 0x1e1e1ee1e1e1e11e), (0x79e088b, 0x3c3cc2c2c1c1310e), (0x395508b, 0x1c2a54a2c1a1510e)],
  [(0x7ffe00000, 0x7f3fe030180c06030180), (0x379f82200, 0x3727ac29148586030180), (0x1fc6e7000, 0x1f31a713960b05830180), (0x3ff818000, 0x3f3e20f0180c06028140), (0x3f9d88000, 0x3f272c68140c06030140), (0x3f7ff8000, 0x3f1f8ff81c0e070381c0), (0x1f3effc00, 0x1f0f87c3fe0f0783c1e0), (0x7efa00001, 0x7e3ee030180c06020282), (0x3e7de8001, 0x3e1f0f781c0e07030242), (0x1e3cef401, 0x1e0f0743be0f07830262), (0x3c6dc8013, 0x3c1b0e781c0a16051246), (0x3e7c78440, 0x3e1f03f0381e07038070), (0x3c79e0893, 0x3c1e0f385c2e17047206), (0xf79e0cc0, 0xf1e0f186c3e07026130), (0xf39514c0, 0xf0e0a88a83e0682a130)],
  [(0x7f7ffe00000, 0x1fc7f1ff80e0380e0380e0380), (0x73731e63300, 0x1cc7303f0cc330c3c0f0e0380), (0x1f2b8ec5000, 0x7c2b11c9845260d02a0e0380), (0x67673ec6000, 0x19c6707f18c60e038380e0380), (0x3f7cf818000, 0xfc7c1f183e0380e038090240), (0x3f3f9d88000, 0xfc3f138b1d0340e0380e0340), (0x3f3f7ff8000, 0xfc3f0fc3ff03c0f03c0f03c0), (0x7e7e3e08400, 0x1f87e07f01c0780e0380e00e0), (0x1faca46cc00, 0x7cac5488d44ea0d0340a8260), (0x7e7efa00001, 0x1f87e1f780e0380e0380c0482), (0x3e3e7be8001, 0xf83e0f43df03c0f03c0c04c2), (0x3e3d9d88001, 0xf83d138b1d0340e0380a0542), (0x3e3e7de8001, 0xf83e0f83df03c0f03c0e0442), (0x1310ee46b301, 0x4c60e1c88da328c5c17060642), (0x7676ec4220b, 0x1d8761db88e23881c781e040e), (0x18c3263e0013, 0x632328c43c701c090a4142486), (0x7679f800013, 0x1d8791f380e038060a8182506), (0x3bc771c1120, 0xecc74e138b12c4b1138c0300), (0x1b27b336120, 0x6c27164a6562a4a9158d0380), (0x3a3673a8021, 0xe8360e435f03c0a1148c04c2), (0x1162975a8021, 0x45a290e835702c061248a0542), (0x3e3e7df044b, 0xf83e0f83ef07c1f07c1f043e), (0x1e78f03184b, 0x78781e18661b81e06619841e), (0x12418d0a088b, 0x492181a094a0942606410c40e)],
  [(0x7fc33c79e0000, 0xfce1a3c4788f2e05c0b8170300600), (0xfe7f7ffe00000, 0x1fc3f87f0ffe03c0780f01e03c0780), (0x76c70f71c1100, 0xec6380f4708e2624c4b80cc380700), (0x3ee3e338e7000, 0x7c718e3638c718e4e09c138380700), (0x7e3f7cf818000, 0xfc1f87c0f860fc0780f01e0320640), (0x7e3f3f7ff8000, 0xfc1f83f07e0ffe07c0f81f03e07c0), (0x3e3e7cf818400, 0x7c1f07c0f860dc0f80f01e0320460), (0xfc7e7e3e08400, 0x1f83f07e03fc0780f80f01e03c00e0), (0x1eb172942b300, 0x3c588724946158630c9611c2c0640), (0x3e66d4544c400, 0x7c330d4254c2548d20981c0340460), (0x1f2916d4ad200, 0x3c94a160d42554a168d21582c0640), (0x3e66a534ce000, 0x7c330a52348658c4e09c1c0340540), (0xfc7e7dfa00001, 0x1f83f07d0fbe03c0780f01e0300982), (0xfc7e7efa00001, 0x1f83f07e0fbe03c0780f01e0380882), (0x7c5d7cf810401, 0xf82e87c0f8e0ac0f80f01e0220a22), (0xe2724e9a03301, 0x1c43904e09be030660c3606c180c82), (0xf87c793c10803, 0x1f03e07903dc0b81780f01a0470906), (0xf47679ea00021, 0x1e83b0790ebe03c0780a08a2300982), (0x7801a2652ac021, 0xf020d426853054c8260508521808c2), (0x76b8b807b0022, 0xec5c0b86060dba0740e0812660484), (0xec7679f200033, 0x1d83b0790f3e03c078030d82704986), (0x399cc03250bb40, 0x730e6603c258842708dc618c0d0150), (0x1f8fcfc041084b, 0x3f07e0fce05c0b81701e03c047081e), (0x785aaca52084b, 0xf02d0ac2a4a92a1681e035055081e), (0xf87c7cf810893, 0x1f03e07c0f9e0bc1782f05e043c806), (0xf87c7cf808495, 0x1f03e07c0f9e07c0f82f05e080e862), (0x1d8ecec0618fc0, 0x3b0760ece07c0f8180fe21c40780f0), (0x3e1f0060c4a4f2, 0x7c0f8606c0d82704e030cc624cc074)],
  [(0x3f8fe7f7ffe00000, 0x7f07f07f07f07ff80f80f80f80f80f80f80), (0xfa998a116992400, 0x1f14c18a6112344320c99c0e20c80a40920), (0xf1bc61f1c38e7000, 0x1e31e301fc1cc1cc1cc1c3e03e03e0e00e00), (0xf86c4eb2988a400, 0x1f03604e0b214c291509d40aa0e80f00860), (0x3f0fc7e7efa00001, 0x7e07e07e07e07df80f80f80f80f80f01082), (0x3e8fa7e7efc00001, 0x7d07d07e07e07ef80f80f80f80f80381c02), (0x27083de21d38e7001, 0x4e181e1e221da1ca1ca1c5e05e05e0601902), (0x9b49cb1c90d82203, 0x13624e4b18c9306530a48a48530c81c81306), (0x1f624a42c35c8003, 0x3e3124a442c21a039b40cc09c0b01c81046), (0x3d8f67b7cf800006, 0x7b07b07b07c07cf80f80f80f80183e04e04), (0x398ec797cf800012, 0x7307607907c07cf80f80f80382581c08a04), (0x1f07c0120c0c8a713, 0x3e03e0c12c0cc06c11c0924c132191289066), (0x3df0e7878f021120, 0x7b387478478478b84b84b84b84478c00c00), (0x1d98f39c671c1120, 0x3b0c71392c6538538ac4ac4ac4538d00e00), (0x1d876c7c771c1120, 0x3b03b0c70c7338338cc4cc4cc4338f00f00), (0x3b0ec7979e600032, 0x76076079079073f80f80f80306c09c88384), (0x7c0785a690e20840, 0xf803c05a069807b04d02e01f004c02a0190), (0x7e1f8fcfc041084b, 0xfc0fc0fc0fcf02f02f02f01f01f010e101e), (0x334a42cd4544404b, 0x6625242c0d412ad08a905212c1b01c8101e), (0x174a48cd8452404b, 0x2e25248c0d83225248d0521b01a41c8101e), (0x3f0fc7e7efc0844b, 0x7e07e07e07e07ef81f81f81f81f81f8107e), (0x1e87c0060a0a4da61, 0x3d03e0c06c0ac05c094168291542a83210d2), (0xf43d1e81224a506d, 0x1e81e81e8e12e12e14e141e1e0506a18501a), (0x19a668c2c271c0473, 0x334334cc2cc2338338cc1cc10c6c09309036), (0x7e1f8fcfc041088b, 0xfc0fc0fc0fcf02f02f02f02f01f010f100e), (0x1d47505454061c4b2, 0x3a83a8c54c54c03303c11322c063090d80e4)],
  [(0x1fc3f8fe7f7ffe00000, 0x7f03f81fc0fe07f03ffe03f01f80fc07e03f01f80), (0x1f83f0fc7d7dfa00001, 0x7e03f01f80fa07d03efe03f01f80fc07e03802382), (0x9321c20c92c8498084b, 0x24c21c241a1244c819244c1184a41c80d204c4201e), (0x7e0fc3f1f8060c3184b, 0x1f80fc07e03f1e06f03781bc0de01f0087843c201e), (0x3f07e1f8fcfc0410893, 0xfc07e03f01f80fcf817c0be05f02f817c041f2006), (0x3f07e1f8fcfc0208895, 0xfc07e03f01f80fcf80fc07e05f02f817c0807a0c2)],
  [(0x3f83f87f1fcfefe020844b, 0x3f80fe03f80fe03f80fefc07f01fc07f01fc07f01fc040fe)],
  []],
 [[(0,[0x1])],
[(0,[0x3])],
[(0,[0x827])],
[(0,[0x46e37f])],
[(0,[0x91eb62e68c02b38068bf]),(0,[0xfd1857cbf])],
[(0,[0x14babb5d885ac5ef7d77353f]),(0,[0x1fa3fffc125b53f]),(0,[0xe937fa53a797cf2d40caf8fb3a9827a1c974faecc891f48ef53f])],
[(0,[0xda060fffffffffc98d05027f]),(0,[0x2828b6f6023796f4917d93fb32e5027f]),(0,[0xe98ff7007d4e75e5ef286bb132c0f95bbec53cb34af4fa1c6e6345afc855d8df515049ea9ab3a12750154650e985ac9628b7e02260391e6ee5aa1ece9d26364d36d9df314ab9c58b2c85ef3d399b1c8c3bbe1027f]),(0,[0x16611c6b0ce4069f691acf753050f2f262d911b0c27169cc8e9186f381a11c13e1d39a43d9810e53f4266351e8bd45b033befa366621248d3326faf62eebd1a20b2c827f])],
[(0,[0x9767c3ffffffffffffffffffffffffb44f1f0b46ff]),(0,[0x218c82c696efdb3739e933c90d212ddac036bb19ee359d20b4b7a7871df1225d04785a697219555c225cc142ce74a23f4f6cdcf28e4424a9850d18f7bac005ae261533beb0c9111c157c80f7e4163a6eb1e1459e3f1d55a589673b62dd874a450e53293be817f01f9fa142f486fa10c8c9c7005ef4337286950e586039623cd1665f3b65ff1c29c043b30a6a95b5561690688aba715fffb9bc8bc8c57e9fa0aad2914617ee6c146ff]),(0,[0x1bf9de081ddf59a1aaec3d4802fdea1fa2d072df9d946ff]),(0,[0x10917cbf43400bf9b296b63cc95ba4c7c0afef36d6b7146ff]),(0,[0x246498c76b57ae1d9f1730069b6a6b69f290c4546c980ff30100189946ff]),(0,[0xaa1e5cede4017eabb4c6256745806c717515a7689d651d41d6ba1a54bfc2530f6c4fa24dff7b73c0715404236aef16cc0839e63f6060cab34376ce33cc460330a93b85f442b5bf15b872494c2262b73a2409ca947f36f0bd50789f28314ef1a00affe6f8284b592d662241149678d7659b52e769de886147814f156e37f996f8cfebd6d1858e65acf55b1aa7a05668eb922e98dfc509dcedbb151919080a1b2a2f0428b024257aa077a8c51f944da476b424395c6927f44961d1ff7f73d329467664a588480aa14e7a86b357e7fe7e08be7c6173e6f08752894ed5c9548d5fb9946ff])],
[(0,[0x4e60242e407da6a76d5bcabad03c269bd18573578353106da5bb62c3bfa36e6cbb51a0c0cdc3b6ff4f2351cb4dbf105ded3bb2b8cca0dd6860b0ba40eae2e536baf4e4fe3becb5169a52c10e1af699007a083130ec4a7511dcf13f4ccb5e4da27da2049a66ff]),(0,[0x10a049c10c71f6c8d5475dbd8943b2459ffffffffffed5c95d51c079fe4c2904ab666ff]),(0,[0x14f32b27226fe4715dab79b8111d3be8439b1ea0ce93342cc7e82a3f136134cffad238740ee83544591cd3e0e1a7b06699041e9ba13e0e0ef008e3463c9e8168278559220ed6febdd82f854448853e5795efe4f985bd12d01fce69a52130565eab937f8546b3bd3e0e0e5f4decf8cc4ea7ce0923102ecf36f2402ba56092ffd2503ff45f0e8aa55a92615d43fcd79906b536ca220dccfe68ea37f11a7c6cea4a1ecc362c39e7ef5fdb097a460c1aedd6e7d6e72c34b4c77aa57beb38bd0c75811fa8512f4c0c88acf8498b46ae1e2396b67d63954b71846224bfc043110a8ad3556ef485c03e97d00310ce39818c3997efbeaee62ace0b242b2731af4bb8d7d41d10f0230c72d593ea3951c7dc69eaf69d936cac4e21dbca97f5fc8db18ae784501c8f6bfde7f2a3c31d6f12c2b43d59a45095b7cabc5c866c04e71d872ca942a6451032d8d4f01054d43dafb43826eed48f23775f0b3846dacd331c96ff1bdecc925553b4713c62d80ba25102c78fd5e3a57afe67733bf4bda22805694d695daa40f0add005b3a50f2d54806e5e66ff]),(0,[0x8a17f115d2b95fa70e04593591816e14bb986ce735181a6fe37d77d1664fc92c3a9822a01d5881f246ffd379d5a2ae45ae44438f6893654b354caae7c79d57a4cd63261908a4cecc77dca5a0f7ff0a35ba087a3a805cafb3289c8c7ca0acbfbd24975f8bb1d05237aedb072d5d963e3ca23c37fe52bc825f070074a9dd60759fbe747678792ec5979233b65fdcd9211b481aff9868d0c19ec6385b6f116624f0b7f851efa21c8d4a0a35b73f3364ce0c0ea616ffbf0ce788491cfdf37f731bccbf9186dc2867a4b85d89d4dae83c5eadfa768511149ef1543ae43b7a66f8878bad9e3ef91c1d416e8d2fa7b44ab5d9aa7d7d792b4b2382ed5d39714abc4c0eed1da2e2895f6e8bba0aeaaaa802e3b78a3feb444eac9c8738c3c9dfcc29d059d8afdb7a395a4dc83dbf658992d973a3c5538e564f5637b02593834c34697f2c0110f83c13a77006e862caf317d6c1cc186470741775967ec920cd54aff06e564b1e435a417d79ed126a9a155696cfac5a4f4978a6980ff05d07c7ad2563b7966032a4e41e2fb1425711543b25ed461dc062abecd6eb25b3183a8c037981cae6440fbed0624b26bad9ba21f089ddc6fcd28c2bb22bfc5f69a914dcf425dddc87e76400ffc2f8752fee45c084f61611d5ec1d070eb0b4f08eb9b48d0d9a09c3d5888971cdffceefcca21708a648e7db397d774e4f042fb0a78a730926574f9ecea271c1e9263ff1880829ac7d2d767b1d5a268ff8c20148b56e68ca9910206b9da10382c3ad261cc1a2edc9cac39f2701448e66ff]),(0,[0xda69a74139dff98d46d4bab02ebd142611a9be7525bf878c7e83fa7a9b2e204355d9036ce118913fdd5c1de138f2e6f8ec358afd99883c0eeb139dfef8ca7f]),(0,[0x12a691d6149cb7b766a55525acc14e8d2a2541c131e5bc3fffc684bf775ffffffde66ff]),(0,[0x1646416e3a4c9bda91159bc49f0e55e720d4c1ad2d3abcb2547045057d6c0d64e2314553447c64f0afb422f3e38cc7f]),(0,[0x55a6346cd16a95a2a597d5f0f7df32683f439e2363b9c739e967b751922d6180b55359c1cbbe69f9f8bde6239fc05f577e6e1b980f1caee72db27dd5df4b27666902e3afa4ceaf9d54d8aaf4e461896273900d759cb73e8f5971dd5c49a8ae8ee55c37bf887a32663647bd64b758507dff9580e17654d6c2ebf5420171a1ea7c8f15f7cc6134f7137fa1dd4008923a0e2508bc1951decf8121a86f646b5c7e5c9b52bbd4171a5cae46747cb93a73e408a7195f231b581a0c36bf73614a40dc11e2e982f29e7809fb9a479af1b739e47f81f75102aa6c9418a5e7d46147df159eacf592486a76b9b713b14842444ca9a40032a89fca9da449809e58e57a7848ab6f008aed909ccdeca961d2dce9262e3dd9da822c234fc444bc08b3ad7492a115beba0df0b3310899ab22276e53780a95eefc8d0d0031be2e96a5e6cf274afe83ca4b2d30177a35efa6317c4e5b8795d271501dbb83dd712e25c304d2f3bfad173980733796269241d753b0e7b9e9b2bcc3694f728cda63c5736e20ee29e84484e2e412bfb3733e5878f185ce85132479f2607b02f4b492623afb7489ee3138c8f011f6d4809c2f9401cfbdd31497e3f6bb8d902714ac1448a6ae58ec8d58d56c92ebc03420ebd404204ce832cfb0a5c33a4c573a367f95fb45fb5e6008fc5ede7078977325540038e414384e2bc26f77933e9d04cac7813c0ff8b965f1562aaa42c809887fb044bdfb3f8046a74560234f4fec92933001a39cd62449edae939e7fcade7f116d6ffe50a06f8a0b100ea85c28acda326c5bb9bbf27a72542e8daa8b3f5cc4fc125b34cb81797d860cf28385c7051c960813db1d5f7a81aaa866230ca7f]),(0,[0xa5497a6493adde8a13b7dbcbb57f6ac71f0e1bfbf30e86b36e4746328886dafdf292f84e6174e664d3e48b3156e950892e0f2f274fc18ad37897ec92f0e3b9a3c391c29eba72b312b7f]),(0,[0x4a45abfc1e0b606d911ce0b45c046b4d3f84f9e1216fd6f29080bf6ca0159d5f09bf4bf03a33ebd492a09f5b128749e26b18995f275a90b3df24590badc49ef337f])],
[(0,[0x4337233fb99e79f76d91d82ee1040a7237e8be2e3a453ca59ed55b62935c1b06660146bb7c0efa2aacf005ddaefe25e5e7014f62fe3de23292e8e0dac9a8584dbd9f8871afb772bdb2e54a4983710ec63c944f4545f709c3945fe5439057eb686e0dbc738ba2a2108f2b17ea7ac815acf7262f0778c8d495eb653e135f8649a1687df82f0885b75641182c3200094fed13450ac03d7da56da18543a2be4e411209315e839f3d3c85eb5d37edaa85033cac5228240220268ed19125fbcf06cf5e1941cd2c45cd5651b536d40ea014b88c8eae8d4b7616283f9f92b868b1a134400de9254863897155051e8c1f126566a084fe697359100241fd86e34e05f2df35fc42207ba0b1c2808efe7a86ff]),(0,[0x3ca6850cc433416fcca2daea614d9a2e4095175d527c48703116cc74750d270eddaee99c30af2a0267c97b21355b9cc204eed39b83905aa8b0c2a3ba4a34ba0b8b59cec0816aadf86e9839c265791f1f75364ae7b1e86ff]),(0,[0x4fe69416b86cff2be71c7822105ce5a15f22279fe0fa8f49715fd5d5b4b90b0a33d0bc80ad9902b1032161664baea406000c91dedd73062828aa77e828291b4db2c67a17758ad15d975ed76f56e1276a79cffdc238472a1a72c5b845c1ce03bab7227b6b7714f796548a9f276722ca9c6140429f7a1e4a2d49c6e708657619e693e1e370becb1b198241fdfda6381ecedfd6d0b3cb522167bb6658f7a2ae00804abf436ff080f57f]),(0,[0x126781efbb89bb42ce7a40b0bba63505843ba49ad09152a41b8e668ea8585cd89927fd44997c853d19937952efc89edc3593d7675e9ce8429b81ea02f1c469daddc498068bbb5d8f5522d25e5c4c9c4d26ebf63aa7cdd69a38e439eda86919bda62dc970cce987c6620135c6c1af25e86ff]),(0,[0x264fd593ade52bb8f1a88391b67600e0a28ce7bac70f639405f1098ad796f28f8cdb8e658bbf5c6b5b46e057a92601c5fd32e9de9f7cad954c2ad614c64e34919947711bd730e2708ab63521fff26e107f9f54d8fa31be664925538f8316b6f42ad864d3d7e5da59d816845c24500a139c81e409cfd528827bc823ed914c93afa5ba21436147204fd2d304eb45111221f683f7f]),(1,[0xe3f9b67fc374b6dee78b909c0651200d6f75250cb0eb34fcadc45499324b56b43ada3484854333374219e116f2bb2911f77a616e57614546d4a32f43d397c38071ea051609e0ad8d0dd9aa4235386d3abe9615850884d06f6b227b291ade4e9ce3ac47276b5aba4eccfc5326ae5617d597f9284dcd2bc1e1f534e9742819978e6a447db48db359796797c2a81106453c97aa5e5de1e4dc639be7510e45918eddf2ec987fafd29ca91d081e1da97d875a116379a936d7e40124a836d9121c579ac36c7449f5e40b2e53e106dea5a6f2c8d442bc2bd23655dccd8da855096ed6cab577b5debcd6ea69fcdcedd5946fac575a2ca17ac3b465fd4b2611caef314aadf47d575164b8f1b85aa9e9f8d7b215047df1169d7861b6e1d72dcb8eaf789fa58174c0988a6d569d165d4118245666fa7c46195b7631b150d3030a9bf77b03856584bed554581cf41d17743cb5fad4a7a592c10dcee22b34a08d912fe2ebfe64e55dea0bbbd3929a61aea9bfb0087f48d184e9109139cf2abc6c1694f612081f876f12b59ea8ea006112fb0a072a6dfd96734e8b242e61e023980c578084c1b2f2fc4cf1043c9e2e468b82b472ab30793aa61a03c7beadfda0a0afc1ec880e897431482b860d4933d9073eb712c9c00a07110b2ae8c3ed396fbc350c73e4558b30941df7cc4ce80e8ac6f5cf3f93ec86d14fde7ead848bc414b08c3ee8e632dc29bdac9885c4fb9da2ea4b99cb901dfeca26ea3b8e37efebe6e0ef126f0308ad2e9522e8b76553a8426d5f86306e65c1ee8590a69b64005928fcdf9f384a1fdab3085d6441d198b04152d6a853ef4bcf02cda93060a185ac33fba33327972cee8298d60f36b60cfbc653fd8638684a60a54e3f46cea5d0a7f,0x191cc58a6090ee1d97fec06d3237e799e0ade376c8d8462769f1a60b1f75debe6296f8a58cb5c4305e32c8bcddc7ffa2f790d5dccb0b8f5cec64d2b1f9f0533ba497e1ee73a10a3468218b498a22a02b0993bdc50043142434f83e7b36cce5074bff987821e544c17f40769b7004f7574daf1956ba39efae0209ec40bc58c5a82f941ce1683649c58bb710fc1665c641a5636550141730269d26e238e4f9d99bf85e48bd9d292c53c8a6c11a5d23d5356c7ec64b3f465eca18e727cd00cd79e8418babe7607884494f68c35e04f2a8ce1f1a9ed04f3923b22d17a658cb3579f29c1e9dd347cb43a002ee5aedf311250d937a1164da91bc46febae33666063816b0e04f8e9c116cea562b8f36c65d9c87e23176b51bc1a751ecc636eaf1210795b946af2f824bbe19ba87120d3240a6382e2944b7d229399664c6c29aa651b22da55543623623c787902a555603dce753f4fc6105195359a4e2aa7ea89e6b90785268aa84b3471b4d8364a7d369cec93d442dd53765c96b2fdbb07dc571f242f7d435c565ddfba7db91621bc6f0e887c4b9c9d4144c41be4a307515e187dbd354e906afebe3ed12ac8e1f50557c5e5b33e94a4d8a42f1e30a33a08f768f57978d48fe57a3a70df8a9bfbee20b6414e3a690c4888e17046cd5fb7a38ea102fb0d0f27a87eb8a3bfdd46eca9440cc24d0ec0e8acd1564cd98400eed9638bb74282d783c06304fdd238fc69601837d4101006d76894c1e2042a25998cf62a2bc7a7ea33f13e3a7832d2930b9f4fb4adac42212be46ab2dd0fcea7696f9a4754da284884c898994e1d79cd48359ba1643a974202f75b1e84b8f78248cf7fcf962f158e165d9a1ab30e4b7f3437f]),(1,[0x10cf33b2d16d1ab7c431e1c766d22ab2ebdbb6d7078bb3bb3011cdcdcabceb3ed6e10ac979dba040f2ccc3cc27750795d10c2d03068c464ec3180202d0162930f67004efda6db8d73bee6ad4588e366a13a15fe10c006436ce09beb111f95f366e2431761b42d1a4c03d0dd14cc9a3946b8f11cb673499db4a6b97d0fb1c32b8f0ea899aaa2d21ed3022addab00d4a21d2acce71cd3638fa55132bfce3b09a0527da6965fc2d2adfb24eac7e8423d4f509ea30f8f9845550750e2e84f3b9f7c25d02593f78b287b87200423c2846edd41220f54f0542997c54d1153516a802994c2c91c346b43cfe5c8001ed7f3ca8c25fd28deea5945779299429217677e11bcb56a47248f45dc84a457fcfc67e8eb3636408261081a1efdc44d3ee9af6fd1642629ec49a9f856489397998b13882a138f37b74770c058cc2649556cd4535264e88358932cb0a8d4e83ca404a934d481e534b9105b9232ff25379d488a50ea9ae7e554cb390f45535fb71ce1bf589bf86f9a0bd4916a9cf1ebbf52e5bb0f99c9a5e984a397fa032f9381a846f26eb4ec5d0216981edfc5ab4d58faa4e6d8ed488a3883442693561ddef41d7529cf49186cc62925625cd610febe5caa7edfff396ebc2916ffbb5714feac24357c7c714c18cc363329d0280e1519161758050d728257988fc25356e9064b66117d93b32cf46e70b2756f21856bec52ea4291bd7fee290699e299dc6b653e2eccca08d883186d66c24e131434d413c8fb5a18ab1d9f7f99a5ec287b8e224a5788ae18e876d179ef7f1e131d77ee1d63dc626037a62ba1f8af06da4d87330572e9e34bef90b7258b464bc7c98687bfd7aa94fff4ad58cbb209346ba39301004cfd0cd4d418a1cd785a2314f14d36e539352c25ee24d9fd0e2fda3235eaa9a531056626a3e90733a99c719582b70f3a365f6a52698a7128e91b18171ed05463849e230eac48e258b2d05bf3e7ded12576c820206071e297625bba70e263305f527578acf6bdbf9856a25ed83943c75cde53399a7f,0x4b60680f8f2871acaca9b50ab3a5b6d4804ec370093845f559339d4205d73867ef3e2179c2689eb854aed5de5f166bf20a8cc2adff7d44cfd41a5436c4ad51a1482fcf2e28e735747295ff22f707f6805e5fc3cb341c2d0897e4a775b8a0a2645a788c0c4b4ef45b52c83a9e620f918aec3c3d9bf05b6189563029332bf88751da0de95f3d3844cd2ea2e3a57edd0fe03713ac1f9afdac7437a16053b6bbc76d253865329b62de3f48231229bb4b64cbc19e40a55c2051b67c941354bbd4032f5298a625db2ac4dbf54c402e70f36ad0e498ea0935bfd991ad4023ae55d82ab39a1808d7e94b0cc634e17aaafdb005c43fdbb0a1c2496a4bf39cda57a24f43777e78437176bfecdc42dbbc07c6cb08d0a79f2569b45f6b32bba150791fd76a7b77f468d09b4e83d5a334df3b2280539bfc5c14ce8c2d64a0871e93539b0099c22937ea22f3c6336941b899bbee614dcfeadf8ebec78f61435598800cc5ded366a5f0d01615cdf0ae3f40d2d692078d48229045ca2d507bbb5c87cb3bfa27d523f794a01217d7b234dfdc77c3b45644abfe5888f0baa04547650be863f561d57526c5260fb1cf141734a990d8a71b3afda01af632eb15f3a6ad37c6e8a7c462f7eef1d1e21083cd146fd55f98eca09ced17510b25a3e2d2a59e0dc72a99d58052e392bf9e9c721e212591c440f31b9a77d988ea84bce272de8b7adcdf9e6b80e9cddfe14e121ff010ae3ef59a75c7059cc3904e2c5f0fd814a953f063aaf0bcbe10600cfa62d63c97deb4492c875285c7189390f5ac34fa932557f8dccede6c5fad4a47add2ef52e46dd95f63c7e7fe4934b7e9e79421ee6af6cf689e0a9bd682c4da50434d4bf92b48027020f5ace6db085317b7990f5b8da03f0aa4253d8d193411ff27de1324bb9c0a90997cc7cdc91ce6a48f9d0d15e86896c31f922df92a8a7f1eabc2fa0ce4fb23759e409df2a58c16ca08bc7a6759d876ccf07c86f46dc2147c0548ac379de5d44f6e5dfd2586e67df451f437f]),(0,[0x111217368d56ba273d970bcf0b9c2efd153cdbc6a99cd7bc86bcb44f277813f8ac4ba6daef16dd0e9f84b523c36ebdcc78bcbc1bc7166fa9021d09c35bda50dc7684405263d78522690151a56a4812a2539ef78b9e4b47137f6a495ceceea26d94d79fb501ebcbc8dcbcdbfd3b121fd5a7024edadcb5d60f909a05055a5c725208f4b9e86ff]),(0,[0x19aa8c13ca7a0aad836b138af6d964012b9f76183a5fe6dbdd601868013c8e4f51eee214202c992ff1eb90cf85fa88b3f6652d963531f1e71fafe4b339572f6da4b07f9d32e287dd092e34798b4f048572ebe3391f84ec8ba69c5364dbefc6155377a25ab0b3111943581ee83344a920172981e46a6bba5ac3fe39fdaf1b5b0649bd6c3ba13ffffe79e86ff]),(0,[0x257158e21c43170eed9cf50a1edd65091960afa00a3a631c3f02d4f8fad3d85b8fe6bafd0d3165dfc69c33ff1d6e319bd2555f200ac5a0f9c369de996968473ceb68deed651f173fc170694b7c8b0c17cda024928ca462ea71eed1d040a2f1c1519d09d5d5c03e1e46e007d1b521af74bb2f1d6f8b72ba194e33ded392295a484853c6b7aa99c00efca98b9216ad5cd824dc2fac94b79c228fda07cbd5fab30ceca9309450b0651301c08b90a843867f03abff6c1e2b4f3f8fdc7012d50dfe92a363f23a64810461d93e6c1fff16f5f7f]),(0,[0x9631426d88ac00f7352af5343a0293bb661214297d0d550bd76e677ed66b8f9741cab0ce4fa924232eab33fd4b97544e632818d79291dee40988fbeb36f0f1fed91c8d69d585b8ac8700ddfeb84040c9836efcddc8ec2e2e7c98c6d46d13094b8e1071ccd54dc7784fff448337f]),(0,[0x50bd2cf11c70c3354e96386b1082d08bd641af0737a740a66038e26fb62b9670b802983fb4816f1adcd23c1a6cc5d9332445b5d2883e2b646a9a89320ff5a8efed9263e0d429b9de90de2cd69470c2cf9ca2ed9c3fe16ee53b8f86871a7278c4a86c6c1385aa22e232a512a8e1baf6d1fd68d6ecb3d9739c4f1bbae9abbba101c9025e7d4b97c7fb3e11bb56df90328fc17bf830863d5d9631f81bddd1a2cb7b4765dff4276def5f5df6ef99bdf1a04177b69e86ff]),(0,[0x49ed4e8144d3eac6f823f74814fef3c2b0e80e9eaf9b871815b9d04af006042ad1308cdd735ee42e7425970053c8819fc1f9365a2c48ba7312eaaaec3d15796cb90d2297efce6ad7dd1accd4a3701bba22cc0f5c79094dcab89cf52049f35fdef67064d6979e49947c7e9add0993306d99c36d2bd9c79cb9ffdb34cbe57603fdba23c05932f236a7e496abee748fb4738175dc871494f33a3f052137f]),(0,[0x100cf66bec8df2c9b46a39be52704b84f1aab2d914fedd76395f77e946ab5b89e6ba05ebce4fb680693e3ca6a4468478a7fddd4848f5122e2152b88b474238eba8d25caa5706995a219d32a56f8d423f3ee23271793b6a96b2075ab00b3682fee4c2fa8872c8caf87c2b573a9db0386be3e071f1d4b92e111358b0c7baf1b2f4de1be7a6960079832b5edad6abaeea8aa54dfdb165a79d0bc3216ee79e83ecd0197f3c9e76af2db37f2bf3f563c055756b16946eda578f3271fe11131d9b3b7c724afb4f8b3c2604529a03c444f62a92811ab42fcad197e3690c47f3d2137f]),(0,[0x14760919856e5625402377632eab8962e8d89686ae845fed605d1aca9fa9439aec4796e094b1f2ada19e97424e565ed8c9995fb30b11ccbffbc95101e9de06d7f5ec506bc68f437f])],
[(0,[0x20913d1ae5856a03ebe269e0925ebcc2bcd9780d48124de2d1129a7bd89e8bc34fc8ec5e470dc7affffad0a3402f5bb4399fca8b318dee0820c3581245bf18aaf08a7defeca1c5f0ba3bab083f342e982fc73667704b5ce6f8683ab144beed2d59919b0c0f6cd99d6997c971d8d5d26f03fb226373af22972a25791f69a75c8bcdd0419389dedb169fd4d34e6684d4ccd17c5332a06321387e395dcfc0d1b52ceded372c90de2f40bf16113969e8377e766d16b17f591a521dda2e3ea78f2614129e2f3db00ef732f4a3d3682d1054b6ebb8d5e6c6cf7ceed8324ff5399b69b1659161fabb98a96498a011ebdb192c758cfc9d9895a12f16f5909f6cef90b21907dabf987f2d8f862f357f4eb70108c8ed20551c8c02184dae3b3ec7018a1564dd302d259ad19ee5b28e0cd4863338054cab386ebd89f21965eb8c6ce625e4d4f2c7ebdc3f2ae1eca01e25ab3a2687b71ffc7597cfac9d548fc0993b01e23c5b5baca824412f47ba5db470684e94926d47798fb282bdd3f36ff]),(0,[0x62bd8d9ff7e7953f59e617b57d5326abff40da29f0e0866d6c124e1af5be08196e9df63634365530ce0d498a0f30f892fa39f1840b896f7fe73cc4d3629ab623a1cec3bbb7dd73f45873731e9620b3d4249c2397a30e7b168f3281780491cb622793e723ffae0b69ba7f3b0b44fbabeaeedef2c9a8a24416483ada1ea612f7884f4055897faa724e44d9bde37da8652d137558fc4dd75f371761af7d0b750c3e0d37ac08f755eebfa2364291aa7e42c9c26c2b341124b57ed0ee22b976aa269b98b3f2ede9e869ce162ee917f03b0d5713b00ec212995f01946160a612acf16530668cb0348e40218dd7d9b19160354eeb860c9401ff781576e8e9c3bdd2b43f9874773e2e770153d548868dbeffbb93ff5794773628fb91c68a8d5cf20a72842fab0ea38c2038c91bc9772bdcbeba060a7e80da14b55390462b456a5a5c5eae4b0eab6579ca430eba17a5c0655600ec7f893e5fa28775d409f61558e28ebdf7da451b3c5e9316aea4c532fee602275f72a8fafe896f340c78ee2056c56ddf51136be849280bc4ef66695609bfc6a98210c98a36fb2abf3d9d1508ed2f7f69827d5c0706df8361363beee379bfd64fe27366a280e2073908097db0ed2a50d995968f533ca0b7d8c96842094685fc3291d4d01adfacdba5341da3f]),(0,[0x27e5bb62c157e880d3d70503eca1c7b67c119d65c60f3dda01e40111a36f7623c13196789460505f834beaf5661dc6191f13e9ba9518cb05a68d601f8dbd598be8f3d577eed58e0da4e08b560a533cb702c7bf4720327f]),(0,[0xd9bf3be0331194af13865327c74cf06864bc4063a70da2e81b6d71615ef14040d723433541df343ad17822b449856ec165a2e327d84368fb2671d1567016260f056c7629ca44f37ef119b8f6cce1f757ed0ef41bbc7e3510393c59d33587df9b323bb8ffb1218ab1b295c82fd35ea8d99027ad2e73bba62145177ec89a9055ad258b18e8e60137d7b079f2035564a0a664decb4441c10cd25033a72cc96203e98f3a0e8a928f5f46cd5d57f27bd35006dacd94952553055472f7ca076a0769e65aa2140c8e8ace17b4b378e8ec0ba50bb1f6331fe2a154df492c30b90d716f36ff]),(0,[0x19556b2072c4592df88e6c1550e05cc6cebe458cdcbedde504ee4c7b5df498b5318300db8f3644448d448b18544dd929cf31c332630f4898e707b003986b81290117ea9dcfff956565edb245a717cdc640ae39ffcc08fe71b4fca0bb336e6d4019d1b33354a973302deac68945d3999068d7df527688449c229aa9066bb9379cc708ed9d38d91b21310887ddf6cf3ae34a1f14f17fcb5499e9e790e5f4dbbd58be9d0794c5d719d869dc635365f844c173571bc077448d3b343336337a82e7f37fce03880ec954f62bf5f050cd8e722f57625d0bb6272e3013a43d9e12a5c01f26e4ecb31bae8f221f3ed5355dbcd17d838b1793c75ab93ee3752b1b6d7574819264ea44e091d1c67f874073d54136ff]),(0,[0x10f519aad5e97e04429d29377c2b14dac86243d534ea4dea49ec3c91b151129447f640a137ce694e396351612ea566cb27144615371e5167172c93e1ded9c9497f7445cddf605e277812dc3d0ab5a3d0f4ddc61c91623d2e88f74b8fcc76cea374f9389436f885c8d20d00c6e823974d4394c2a218acf24db8a47a58598183a86d5a17145a376f1835992673a324434ace608d45c0dbdfed1cdd83f82f4ea5941bc3be165249beb2c3292aeb4f02ed107b26c884247bfb2e3217401bdf79fc16973776933d80e5e1a5305e3bb390fe52390443aabc27f]),(2,[0x12922c392afb763b03d1130c2e71968d3cbaf962c39526d20119275fc717ca4c786bf4532ff2b969fb0e0b9c08522f33d6247bbd8d3b924cbcdd00f04ef40b9e0158245da8190a81a068d9aab441cffc423a1602fd104d78a1fd8983f42d11cec9fa4b7b2cdbe7d075052b2144627fd795b0a45110fb1eb7006199d07b77c5ee87a831beb58232a6ae3a236b4e897d3d24c1f3e26d5b9a91f0845a48249acd1ef0e23a2f8d82b7fd4dd21dc75a109b431bd94c848edfc4c30196c3977a2c77e0fc38c871a6f2b5c43c0c6c43091d25a7ca6446b1c2d4509ac4210bb8d89cbd4dd43c839c1bff2937459a19eb08fa9adddd16d71435994116541cf2ef2b79a8dbb3e24d0524e82559d953eb888dfc4e9ec565037c3b13ab61e739f63a9e73da102d42c1813b8b09bd534377acd80ef32e06f5819216679f9938daf246c149d2748828d3e870ff5415a613c771e633a056b84d0d56229ab0c44b815cef541a3affec641f390a2c83613fcb818bf17eb58e0236541a22627cea942cea4c7dffa52bd298990e41c6ac1d37ea21eb7fc04f9ba0ac373137f41fd083a6ee7e5758589d2f57de5ab3f0dfa9dee1181714ea8a7f8df11df22a3073ce2368c6f854da790d09883e597f040b4a04b2cf2b5ff9284d8becf7fb86787b5790bb68c3661606a45316f2ad154a87e74e7a8e72a69a576a8c57475cabc350d75da94d934d8450eee63337a0f2a898ee04ea7ca2f52da8256dbe2f4d79a8f16c6aa7e46279a949a1523c104740a1ff0cc6a40b250dde9c50e173dd9809ab3e6f46f216a319d1171a62602bb1b8d8485f98ec19fe2ac3c47c1554ecc8626ceecb15f65ecaaff79c488c99dc3b4990361cd5073165ae124707851fd5022b2dacdd6f52a780ce396ff38c7e490dcdf8fc13e76e0bf5405ae51ef7408aea93a075f8b388aeee30480acf999f5fb76163128ff0d712dd4621a52b1c7a5d74d7ab622bff4ea90732f7738db639bec68bc999525427e55bddb60d8460d8cd21bd040dd1aa53dfa7479fb0fcca3f,0x40fd3d409370c2adb34e013bf8a3fe61193f9c84d85634ac3dac14dffa0b63c9abd715bbbda14f393c223d0ae5f085d14bbce6e1aa259965bc93f3b2ca17526c264efac58e55043406daad1648580d1555af90480b4973251e195aaf99dbe21788dca124db78cf63e9f25555465a5721c2bf8e19fb4ee3d28028cbcfc96da1fe905caffeebae264b5d121fe614112ddf1b4f2304cb5654ea5a6a1ab2d03ba8a859829be46e2856c532ae79a0919e6cdccc9233ff4c026d8a0e7324888bf9ab1758ea7c4ca77aa9c87c615fa018e4b8bc659d031f989af405ea1c2fbbe956d4e0ed1b3c7b70b26f495df361dbfa4638e4e1c93f9fc73a322d286e8ac618628f8babc3be1184b53772ec9f704f22cb4e860d04a0cc9a70cbac5bd64486f07224b0933c3cfb7a3805c8a6f3794a8d81c4c4615bb0004d5ffa581bb2b168ce672bc2dcc0d5e324671d7073d9deb8da28d33dd26d514ebcbc7eb740e1f7a27478b0303316b5a989bafaa6203b85722d38eddaf6305f0f3c48b19f4b7a5571d8116a04db50f1dd55b1a79336146630994d8318cfb4834def777ff0c14536470a12639a75ade5f8b9ebb521e04ba3140ed94edf80ab63e06fa5a6f30af0d72bdf59981f4a25408c1a7b5a1390322f2a49350548cb31cef0928f491517a1d1dabec3c971b450257ba4317785dbfd3ea57c78ba69691ab6db0ca9324737bf2d94966127765ca4eed97300abcf64b3573c29a656599219a8c7939e132c7f2fe730d0a0fd7a61f24e3fd24876302426baa5da29fb52ad5efc15d733e14b26457ec9dabb6b0f5bc8768bc8688a8ecc174bdba879bae714fc5e70e8ff75fa019743820586f1a5ff1bb5b90d59078e2ad0b18fbf98f4034cd4b678de0f265246b9c3f81270fb9db24c62341f7d4a68c7b545750e030fdc00073408f3373f,0x40fd3ee8c4179aae580741253dd97de09dc1f64885052a9a1df7330f834b82024b0169228d24b4d062127715ceb85200d432f1912fee5ad6fffa6cffe89759e485144c8e801a8bd04b0a4a21acad76caccc583f3e25a2b855fdafb0521052b07428f577ac5d12be9628509e50df46b75bad77035c1f54f8f90077373f6b5a0d49343a8521e47f0a476bf468d28987d6dc92955bd16d4faaa4dd0d49a18d0bbe71523db6138dc8e1532120253290e1dbfde2bd87691d4ec84b13a029d111379ebbe4bdb13ba2a184c33b1d9a1b9100775894e8d1f6820b5b16c3dc568658e3cd5870ba58dfdd21891bcb3a92af1b063f819a162f1de2d01bf5cfe6b7d2b9be5b6a2cb5116174a4824c3cd2a18b3578c7b232df03328d800c9e469102a0b6640ecc4ac2d7bad12125820b9208b59e598b75704197e823a1f4bfc32cc78f8b168dbebfe10ace726d2d47130222f889f13f0075969b82e1aca4a25d8e87101edde21d5ff783f1991cb4d7c54ed7516bd22249106c57e2228bbd190a717af254c69dea1f266fe15ef4cc5b2a689607b9425eb3e24eb6d51a92b39834bc4bdd8f2319a596cc6ff684d85b1650016beba930d384665382fa0e73af8baf3b45dfe38b863fdcee32889d7194d48d46e3d2343a40df124cfd4c96a2d374954265017ab2d966dae4da549a51d1ed6bffb822b531ebfbd468e5eab6642ed900055d293aa199f82fb7f721174478dedf15b58ff239ab9bb26c940ba1342953844c70dc0d626812ba9951064cd97ed105c74880c151aa5dee0db3f69c5bb36d3006ce03b13e0363ec7595921f0d3a20ad24f58116f49c46faff0d9341b4646821565818266780d878ffad60cd282dd7ecea284703815771aab98f25ed9ac0b954ceea1bb01b035685e669b83581fe607fcaae991cd6832372e1135fa37bf,0x90fca2f07a84c5f467c61a07716d72541eca3043e2461ccedfcdcb6a22cf74b3b5448aaa554ed97ec03d6979b8b9265970e08c476f8e8bb3b9ed1c6de02e4d3e8078b9be5192fe479e057aa2d3abaf3fa279da04a3bb681e05dcea0e870840113001337f45ed502a7f60328e8fa2f2a35de549a3500737fada78667ab0cd793424d51cd1f9af4bb3cfffe40f6b45cf36aa561461d9836d18b37ce9ee5fdc1cd6e9fc9d2facfc90ac9f0fd1f3c1b0c15f9ce809b371f888ab8d3f6036c122ddbc52f311e7a61c714fbb80ff4e9d6436c0f66d72294b716af9c6d6f40dc33e7f02ae59cc3dc0ca8e8db60e567f08b0685166e57fb41d405d3f0f20459016264d8d80687fd22d694cd1379581d1f55f2cecfa24f6827a40569d1270c765aa96abb5373d91bfbcc627f06c0495bd3c7821e1d4e327f0ff60bdb10adfe8bbe11015fbc823eac62c4dd732e32c9931fff84c2747ad3aef47d624dec39e18b654900c0d5d5a9f904e5d07cf3563a5efb7a56adcb10a7ae0aec56c222fa4899ef435ec37b52206f13be3c538c0e2683bf1662204b1bf2e81dbd455b56facaa73ceb2e9adbf3083eab29c48d7e6da71a0d0610019cdfff663d62c604d50db26fc0fc37f9c69d56fb46ad2b05cf12897598b40172839c12e9c8e4134f5eacf692a788dacee9184888768d327b9d9911e58565717c1954103b8c6cd0f13516d4fecc1822c659d254900d4e1b8d92451927eec7fd9272d65f300b54f830052669017873f3565774b83cdbf]),(0,[0x1c968bc168aa8a0954f6a949a07e424992eaace1d52b437f4004e1fd4209bfda872783f5a55f7b4d8220062ffe09a6bd17eb07d54fad74ee334f99a3cdea444347845e5e62260e4a2caa85643eb23f0c668d681b9410dd79294537d4caf129f94e0d17449a20194822f3b7ca610f4c44d2fe8e1d862c83b064b6660ff72405648256c9f6b511f63935ee78341e5ed0f9c01a7bc3af356f36ff]),(0,[0x26b58aaaaad5e2bbf0f2ac694ce0ef13171541b1c4df9c76cf0389f6aca2998b5c78fb4ef5d611de45a85f15dbe6e3595b44289129bbcbf63bf85624fd4ee1dfcbe865ecee3d1dbc0ed8e4e04d498e2e9cb8dce16441d1b0173b226325899169809c8bb14401f92415b700d8a97f9fae29bd6e879d0e855422ba4a97ffd1dd6f68608ef5d2f1ac9c87489069cdc1a8fd504150dd83d2f4174635200c46e282c90d1bf]),(0,[0x11d245142f68469fc81a4af9594ae6b8948220b947c08c66d6a0fd368b0d955ded10f50e59fe750738288a3ea9845417a3073bd2a97f65977fa8137b7aaf414eea09353cc496f4fdf5815388275d017228e1586177c479ee90da1f7b724740f4311d36cd5d3e1667e8779a69e3f55097dc0cb1b269206befa54e63adbf551bf11291890de704b4a69b2aa2c02cbb9eb4716c193c390e6483e3167b5c961a704584b11dabb39fe2a899d8e67def36ff]),(0,[0x6ec4f265662494258cae9483c62e9b847d742c00b8dfc4d2f16777866280b5f04a1ef88af9d042f68a47255bc96110621a6373469d6470d6cd2f9f0ab105f387f68bbefe27d31b6d17044bf0c9068699d9eba678d51f1bc0c271e8ef521fc8c454e8a4fdaf20999417f86510ee30d992679abb6ff6e9bb94d17b3f0e4ce6fbe0cbc59e9e8a94259e23250c993f598ca0d13d72a14817443e4b6a93a6b19eb1d5f6301dad6e3e66bd03c0871f6b2753d620e4328f4d46177f7b5901a83439d3f3c31d08f8c2426c5cb38aa48803aaa14e8d67fb6638145ba5b07f5a95eb5416638adc31a490ceed87724f58cff61ccc1f332e4863436aa50dcc7437165dee32d06190f8fab578d2389a6da862d96cbb8865824e6ee3589bdd567a9bc0df422fff1d00ae70d36f4c050cee936bac2bdfeabe85fb007756fcbbfff6aa3795a0bbe4882950ca8b9e2141ce5d724d596193c50b41daeeb6309304af057bb0ac7c5e1de19bee7fd73c64f2076dfe98b26d21e6d6fb0d5279b2e47c96c6c87f2881916b724f0e368fba1d1059d5832e27e8d16843fb5fbbe73b6f59e8a892a53644110d47a85274c72a51df9534a58185d2a3959a59dcee6c1bc586d5920dd746bc7c020ed59acb5047c00452031de50fa27ffffffff81ef36ff]),(0,[0xe4496a565558d9dabb8c0d77e21887b3acfeff610e393d82421fa55df503de3dd4bc3fec2f35d03345366d5da3c0c251accd457aa286128ceaac01262f5b8c2a7b0d8e8a6339bc99e3f72e8f24fad679041d12fb4c633f252fc1fa6873d3c645560da2576edd5965586b3f314b7618f245d599063bc6e2c05dae3d16e2cbc591f9c4d47e34c875905606940b7ed792bc071cdd1aa6fc27f]),(0,[0x8ab4aee9e6c4fd23c610a481c41aa8cfa0aaed85d6462c29f007e2f4b72f9f3c006fa48c4ce89db30d4e1655a2aa6f32e3340db0382379076bdec0e10ca2537f2ea1840e81a63d6be6d7e961c276609acd2163ef1affaa549b948bc2a934b7f1051b12986e04a94869a2d97ca6a646e9894178441464af4f605864ffca6eaa2276895d5fc8c813a685d4685ff48207d4e8034191589ecfa7c4e6e2d5d77b82012dbf271f13a8c74a9d10793a1cfd8f26f824608879006e775cbff18b4179de15daa9a859b4d779980380abf47c0b35cb20a876accea5f73c11807e8f4a34895a4904d548e225b82b8a67c2b5a66d96c9378546dc4284d81d29432153b7f3cb46d2fc46169a4132282bebe1bdd7d6c732376a112ae8296a7e14c3cb1d09ab42884bc49b1ee81a6690280f323692fe8b158c7eabba04d81b71e221792279cc514bfb59e471708ae6ce3064059c39cbc10da05f0b8a5aae98b5d74fffff81ef36ff]),(0,[0x1425a80089be1804062755d60cc247d76bf986fbb8fdbe5ad707f3bebe877456542ead07f4503a55608be19ff9b6ff6043e4b2a22b6307ba9974fb50df1d3d81fc0b301a1c63033304b884394d461187acc8f8c134c45b47834dd590c8df0cb3f608639f913d8533d95388d82f0e5248ad7a84980499914a33d924627a330d6aeb37e16592895c41e6c6baa47139919301399be0f85da42cbcb9571bf078ff0a146e785b3247c59feced8a79dd058f4df2536a2e3e8f7bacb9c96e332110ddee83beb22554f67c8c03fbc88407efb8304cef43b62959b8a2af58ef5399d3f]),(0,[0x4f3e60634466255c538f69c25fde53b3fc4681193da8b263bf7997af8035063fe8eaf6029671319857246b5a35cdd5546bfb8927f53836001cc1062946d62ba2994d08e2aaaa1b6172b103c9b5ba06471788f11e852b15c0c08b02eb565ed6efb8306c96c828d107ab345edc8ede115e27e1aa3fae4270610be8ef7510e85e40c19e62f1bbf3e932df9639a78c25927163f82f44af5b84a934d2b53f10f89ffa55188ac5992e449a7f2d1a605b03ea8162650c3812f8f4c6b6fe654664785a342936c7ba5dafeffc0aed07c8e54b24ac1b7abc1a26d8c9ba692960639d088e6ffad2b5daa4b93c2088c7c697a04ffab47aedcb5d09b019a525b7cd4ad365a76c7dc4bf704d36ae889e313775b2158bae7e976b9a6f875ec9c5d186c8a07f02d3ed34c5bd7ec53ce7cf60747091b8847996c6cfcc811a79939d6dff7e5d2dd0446a9f1f6d9d0bb77232d0ec9383f96b37376524c783303ca4ca45ec67662ebda4d36bee3d56269ace4a64cd5f004298f2e0c4c084818461b2a230a1319c1e268600a0196f1f2a2b8527bda13bb15f8ddb194ba467429b21efc5838e5cfbc0d6deb003a3de5ca2a665375105f153eee98b12684e008a48d3750e0d7a533a6304e9cee134a847ef7ad89ab344766c78b9ac6f45254b9d05ff93d4a3453d8a4c8ee140c440470ea07f1ecf996c336b60ce909ef36ff]),(0,[0x1d56a528ec1a886f3f700c9d5b53bac5ad7b9bcb919636b4c87b72dcced1d0fad65a0925d0afc3cd6a7e74121f1c6a2b8446b9467cfa143e8a80d4af]),(0,[0x2e50362eb6035f203331387d1285823877f5e2cd4f1d52833469d37fc82541d3681191844905a77b1e86e82d4cd540a09380f2cf10bb4342651bd15c631abc3500348f61ac3f834591bb7f9721184a14509a82080189eb5ffbd257a9e55e6a5ba5eb809e6c6624a39693b7b55001ac62c2eeb06477a23cabe674fbfece4beadf2a149f63c6d6d91036da955301ad50642eccb78df5f32a4faf318e23f4df2ecd726d0905fde61fca7a13e7d71b0c455741ab9728e39edcfd4a31b29af879166737748ccd50409006f907537763faa881d41a28dac4094840ebc0dfc120234b0b4e2f28c3b405b2a47ad632f40762b3912ecb96f4708f136ff]),(0,[0x27abff8b8fe3d7bd17413a991ee9a5e42e770a416742bd1ac22c27b3f234c0d12181178bbca07b862c50f9e41beb272d901ecde61d7e5aba05d320172da6bf89a8d698fde2a23546178ecd011aaabcf5ad41d2648e75e6b6d40a97dadb858121328583dc5fb35c00c1886aa103b9e64e399b4569c60c32794f9a770ad933a16bea62abf8e51004250f66101a208d7a58f9c228bd44ef89021bc2f12b553e54e2a064979965e2e763f7c0587f0c8e0cd6b89baac62f02b4dc63023ad0ef34cc9cc746d8999d37b86407fb22954d55f8763b87f0775e2f594d189ffdf06175cf8cb91b58486ebe7e1297535e57176d4d3417226b3df435dd09bd86c2768b608b3da4addbba44839eb3c2c817e70345440c16f55ca37bb9bdca2c1aec005e439c1e3a53e6105b7d70782822ba0836443eb0c442d4822d74fa11f]),(0,[0x57c18be7f88d420d1d888800d92146ff1ddb0aedbddd590d4af6a79284b4c42f85f17c444afd0e4f8201fb01818614f1d72a6976754d36106b407c4fcbe0434a83d28855b5d50fdfac970e99fd05a1de4781012d52f334dc99bf0fd5377a663e30b8d89a3a019b4ac80687b94769cd62376be20094b901583488f00cb157660e17bfbf976dc7099040f44d8389ca3def3a10cb6bb7f15c9b229d41e46c81ea6d92acc91c0e593982e2f6b8ac65218df8b4ae93efd10211cbc2851b67dd2d30e13f122a4ddfe454e1d1ccaeba8aa6b026393bb134c6cbbf1a05da9331c914ef763318df29748f2f3ac46435ad7f31e6af4a06aa9fc0b46bbe2cbd6e3a04231d4959209b8ab7b123c8f206e962516dd725e6f922a0ebdc4a5441d7e28870232634f8df33583f]),(0,[0xe43963827a3c24c6e857ea673e6de7cf7b6e7d0bc8ac8a0028735738794eed9c57b8d18ebd28701b96dca892c5007a0c8131b86061663b8a730040ab9f10fecde8167377265009df73aa8dd8b8afd35d6d88ad052b3c2e3dccac6eaca016f8ddd67835d0e617d0a3e452cb44a760202d3235ea76b397b4c9d8cd94d61870767faafa35a1d3554f96d2965778e7f]),(0,[0x42388e023618d2cef6d55c4fd5a4613ca92299ef66deb4ddb543e8f8ec226b91497ec3a8cd9fa9b08b18f7e0d655ad820aa50b9c6741ab98443c8fa62c2736d368287d5a0a0c052fedf0b18f65b8eeb20425715ffffffc0fb6e7f]),(2,[0xa8c75c62ffab914f92e45f0b90ebc0581f3e3ac3541e616e32400202760aaa855ae90a04a94720b175936f0e14ec1879f1687f741591769806d9609da2765090d70a6e01d78f879fa0074d373f0dc5177e8b4624d66fdf21496705685f59dd48efd50e890c6d2602d9cd7ee467b95adc57c8058bce5e602fcea99f13fc5bf3022efa9235160bd12ce974c27b949dabece00e6ff036ceb42083622afabe7f7e32e9e6dad5be86f31166730d92162bae2f11716e1d697ffce361dfb7ee7da7b1aa135210720f46a17bbe67620f2dfff30af799c1915d212e68e578dc736fcea469bd0aa576ab4691a083e91e73cf9a828931bc1755910a4231c13bbc512a3eb6966de8ac66ef7290bb0d86e92e868ed551c5a888906151a4794316fdf6ad8587f6885ccf4bb186c95792cf6061e87d62a52e19a2cf26d1d6cc39446dc8a45f4e7cdb842e9f66584f07e715b17ba2dc6385e271a431cde365d58111d19361870a85b7e1cb9fbbbfcc70e4665b3a345a00d06b586794c1a706b131749d145e6fc9ea25f98836b27bf4808d533718231897d5fd7b3d223943a8d67db7e98a69191a8633a863c2572e8c8e46d5cca474c2e3a456e7969bf7f2ff28719a29698b3dbd47fe1a37de20cc098fd462190889e7c85b247ff1b1dd9022889bd2d4189a8974f3534ceb5c61b55bd8a0839be56e106fd52101fa6e8e007f70c405cb9c94e11fc14f147a336bf39f82d506b945fd76481e563a6df8b9b2f89ef0f725996043a089e0eedf5e9677a40935d6d80c45eafacab90b286350aa04488730184e940b0c07df03d9580ce61866e9248cf2e7c384a4fefd9feb973c78346efee37d310325c1f59694d8691bbc078becbbfe53707c2e7fd99ea976dd25f7484621506eb688aa700bed5cb866854a0db68096e04c240cd6a1c5091ea906cb0f88119b582ca0a77b00a7c553f5a2638468b0d12710c2257929ce4de6a3095546d2109e734ad23a7afa597b35cb6dd609b7151f4af128d7081d7bf73392947f5de3afd8e14b7f297f9c88d417d790ae70b2558b5016dbbbb135316806c978f6fe0267ca6ef7f0997facfc82e3bce503f2b2abe8d1b29529237bbdff4b02f4ec5d85e306a3c45cb7e8178affef52939b93baa87a9416fb28e81e93ebe41aaf282b9f5ddc8b2a1494ea5d12a602533e67beb3c920a7043431c3b91cd1e72ca402a91431313f27b7e37f,0xcd93f8ace3b26ddbdf678f6737c3dc43aa28d5737e274c2d30ff008b87aec111a1fb55c23279903ddd1e7c7f5e6d5bf434fda6ab0eb4a065f7a08b44fe70fffcba71c29d6404d6b5ed23570d3823b5b61799ca07756ad200fd0a90d2be04675159909ed56902d8e739a37e92a8003db1a7298962a007464d47d7cd7cc3a13b50a6468710adfea9a3bc472d0e3e52d5ec26c3f34ac4b6d73570cece994a767b08be81d18be10affa4267f9452770098955a138b895b1eacc6bcb3f7923bbfd5a8eee4636325bf99f7ea35912802a6776b96315cb698892b9bec479648257f4b71bf7595a55925c7d036f67b45a686036972cc02eba5816c9b976e42b14da12f35de55c90030d4245318b8a4507ce697b8e8919dcbd207e654ca37a47f1fd4aec9dfda3518a85b7b0f33271d2b78b5eacdef83ce050e10892b0a76dd0681e1e80247d67d3ae7402ce9343eafe23d757a6bd574feaaf9d6e6628c8b45c838e23009140c98de7ff5474d14a297cfbc05d10713abbeee00f95da9d7f641a492e14e07c0dcf653e90d8dd4b5793a94620aab4d364d5e06b55ff8d685ce78b9804e3c4a21da401213f17348cfdbc06b6a28250a1ef1e1624c8fdf5216b4d0c0815af3f022add41e4c87f167b3b713b8508e7acc7a791527d923014429113e0d151f2c544cc1c478d856b85479d0f32dbb1c11546b750c15f7c78ede160ff0d1fd042e92fe5342d6eaf6edbfe1c1293f815e9bc0ddedaed5a5a46301f3b7a03cbdc15ea94d55db785aecd78d5609f0b6ddd6c95288fe8d69d327b0ff29a31f35a12bfb41bb2e6c80da115f43caa9c161ece105f4e7bff78f4b060142b4e8045db3973dccdaa0e01ab51e014d2df9b72198e23493e37b066e68cd3e1374638c7680799ee2c9e5a6fb927424ae516ce8e5c7201bf1973ac3beb43d13567d09b1891fef008201ebad54bd8d9cd1756cbc68e54bba1a942ca56235ce0995f3fc8b03a0c05d81ef5b67bc3244627cf42cd1653e52f9a698c79d989996426335964f793fc269339d78d3ab594c7a9db709518fed2c0bd208fbdd69b6cbef8e13f7bbac0252263f69fa8cdc192cf14480a980315bb2f1e77840ebacda0d5093ec29a2e3bf,0x5380610ddda2090899b9c1ee83b6bc3bd41397ff96799b467d0f27c0f7c0913125eb645e9676638e90d8e24d61a1b3b04a63c5be0e421a24fffd8a134c3ab4cf9a9f75ab2bdb4ff9829c1951e0179b4cde8ee3e94b3a137993b6d81f74ee857834e5cc08b2e708e98f1fcea4e4af60ae664abfc27d991200ea675000ecd15fb26f0bccc9295569e355eeb54fbbcc57a236bba208733fd3cc14fcdbd54ff7d62f12e5956e385bb40f4276a27b28bc551a30966a694718cb7b9b9e70d06e8a1c49a50c589c70ce4face0714773e36c86b93f735726b40b4adddcc91388bfce4c1feaa43708e0fa1d9e50e4f81474e38735f52ad76d6e0814864323cb6a7e567a742d373b83c27981971ec2427d735900b3a117c6a8435f5fa5eb0ab634aea9397516eb25fa539c3b3288214f9cb2fe27a2e73e1c0248d12db12272645f0245bc18f8c966c4063a341df10c6a243a41007cdb211f27a1539e28fe1ed275e99e02411dd60c5712335e183127d97c6670fa7418c2d2af7689e8bd91e3ae2aaf5ae31409c75b88298cab3efd967288a2973b8e2e659f6aee7756e8d03d55cf62a75b134a445aad6cff8c2a4571ed41d16e9ce4f9cbc7ef99db60b7a13e6a4f73127c0de8589f47eb4e88c0827d23d4bb4925f745edab4042dfcb60aa6b4a84dbf4f58093fc11eed8f446648b80620d2b02cc407fe99f23b992fb1a78a74b5d2da2833982e5591db3b60839fb5066a9089ced0fdeb896d066084d72fb4882552cd18deb6de3109a1664ad1ca97b25ffe28a80cceb575216a6d6328b5a5a94e31b37e8ebf02c5fe8f2101136d1b9e0920e31a236de85a47615c65d4cc91c7f55a7abb4ceb9df7dd8fd4e8e2869a860079c833f1074d813bd9de8046599e6a498d259fffd4d4d377e564b6985775a01fbb63b3009e6d41993424b329339bcf14dd2c994c13d3355d12c12a8322ec5ff4db7f8b39d6de15701350e4f50034cca3ef0d7a480711c35744224b864b28bb6e0054902d3a5f12e5a3656a8b57fb46080cfd0f77eb2bb90f5f1993868588007f77705dd1d0da0db032a3c78b1f6842a76f3a9b0f67a3cb965077e75e52ecfcca0300aeb39a26558457066315ef47962965e71fa364b30868a4acfe90311d48114301f1aed24eeff802cfff4722395a3d9ee8bff,0x14e9c0162bd8ae8bebaf5df6d2060778d4e065982271ad67d27b525baec9cae3f508dde62411d5b29449a15088ed5d8ff35830090938369682b09427af7d8fb6efb2dd12bc931c7777964b93985bb2c22d56f5d38498efdefd3e5e180a684aa5d50389bae4a66f98728be5665aea8b4f65e6159adfdbf0d795c4657d219ec27172af236651b1564102b14ce944bbc5dbe3b660ad7860f559e34a98c82e0ff942594c54679db6a064efeb9213a4854cecf7d8b81da98a7a80e0e103bae2e674f23064ee1c8621f582d97f4fbe19ec8d3339c92cfe2a0b8155a6ec9f259011845128c07975464cd30840dbb95b2fafd1ead3fc43829bfce7c17679fb4e695867711ba665143f7170ee43b06484bbd38097f9dbb653a4233e6b1b60f72173e2ba05a21012364a5a30f334268041bfa70a7d1b4fda8322721afc8b96a14500238fb2c50634f2bd1ac53100daa6fc29095894639b1173def2415ebe2666af121d867fa9586caa580a9dab8b07fa343f731dbf323e013aa3b0073babbe7a0427ca5173c303d021a6b1667177be1f23707ff250986d58f967b20d6e18f6b7136a04df90991e96b1ebd8913c88c224119766d5dd31a1707819138fe6d4db2e7cd2a9acaebfc27135a205c5c46f3524f4cde7212a9f9e148708194e04a472233ecb71a9f0e1d442c8c9ee703a8de45921a054b151f16a3dd21d238ef4ff3fc7b302c43e2769e71d28ba17dbacab437ce329c63e365881ab0b28272398a253e7c8b03aa65fcc7cb86178aede96c327b1ddfa6e8b370a8cf3fe9f505cd1b7284c9571e0e8cac64a152d7f2e21a02c694e890e9d597bfbc9e408849608ff02e21158180990f0c29362891fc6351af41c81d2952400515b16a6342b2b849b212c7cdae6dc4b45e1740aa0287db7a377baf2bffc66f08ff9e85b29b71f7eb661e90b1e083293eeb3149f2a97f252c37b9762a566cdbf]),(0,[0x3e66115cfd996c9ede965f2c26e738b44394a19494bd2cca1cc20f09ecf19f76dbe1475f0a5f0453949b8df41ca88928775ec8229fd224bd7b1ea7a3d4a75125198716cbfcc9e51cbee36dfe105005bdc1213131858158164746b2a12f34d9b70b697f84b14e2bdc89b1cf8a1ed712bc671438c807a37e4dd0265e15e5ed5b7798e407ec95921da1c89b2829423cc17667d0e2d2ba332699f7c3b8d86578f01acbfbfb2383b6c5ffdbf55fb62bcf2b87a819d58782b9e84ef330f4308d0923eb32ff5860be444591498237249928e17181841185ff6c9f20d52485ff334aa7eff27fd48e47e35d7a225b8b6963b3bec561b6eddb41b3bbb846db3506a05b3fcc8cf2fdb7c69c6009ca5433c093fbba85f98ba190c2b186628c9ba38cad9ef71cba330e8d7c35b3ec8037f3463f8195898e5fcf2588b1cbc64294fcc2ff338e3bbe5b98136bb83df6fad1ef1047ee6ff117e9115e31108c4019fcbcbeb08c66517ba07a0c3b9de813e2040ce271678cb4b7991a5c2500619748a54ebec8a16f5466177fafbdb9689304bf33eb63a9e3452f0c2fd152f9d3b37c52c0b0f91564c26c0693b4947b6c2bccf7d9c236646151b30c30adce654f90973c635f1247465b1f461b6c7c9ab5f089ced89306b80213c22fb1f1626187f94e4455332bc461ec3ee842f0d680b12df356b9d29a01d2c26116c87de99af1dd78b682990099fc0a0e64bc21a22c122bfd05da22fe73fc9f08078cb71bab0d0df8a80e01d46ba8206b1cfa192bc2144fcb03343b4a7c217aee1a60d80905032f85a50f3246fa9de73bf2da162caeea51d9304ffcb610754ced1c8ac4539374bb5c75eef56b98193276effc4fbe86c1aa675fffe7694df4f3e53c004c9025ca35b54763fec2b35faaf71eb9100d6c6a4710ff63522e3addc3b15291470c8fe98b7b7eb9970f62a6c046cda5c0f907e843555ade9c8a237dc8d5930afae422cd8cc1b2afe7eab28c8dfb0fe7e932df9c8f19ed02db71951c5ab44063c46641dd9878ac36890765a3e5d553df9771f643d507f2ac78343af736e36b7b236a4a063949bd8150a3a077a1094eb83d3d80cbc45f09b0676793f]),(0,[0x1611e29b436fd723eb4ec7b59c995a51b1b692ea1be2a5060d6e5c1b80e03b22d25debb840c1b3dd3ee1a893497ba682586c77762069fdc584909c9773f86ead256f])],
[(0,[0x4f3818fb5bf58e956a6ba5ceba63ad91a2dd95a30bcc88c86398eb659359e31af451b5f6c9246bdbe26faf265b9f23549efa894a0cea05559b9319333f7b4acf64660b56c4d0076c4b63e4e1cefcf09326e2ec3c0e975967932ee26e66eec8186456baa78f40789736f3e42a2eef1801970d464d8b755f5fedceec39e3f98f6c5eee41e2e6241dbef2dcaec6a9fb2e58b03cdd2d16e837a781a88a05617e992612e059cc929c1dfd5a675118346ae58574471b49fc4c05bb1c37a358c4a05fe41b226d10786a82538da10679925dd162065b75fa08ebc7cc49f126032b18869e1763c3a6d0e2f654138932f2f198fd2c3c7b1c4289678f4b8437106f71beb142d70711b362b11169fd9dab5f0e69bf07a5eff0b94552674a6647ce095072ceba247c6f30c6f7742b1477f6a9243b9f1ad723c0fd2a3ff1949c765a168a958fe8a964dd46082f82fe589e225a759944578d7141de2b0799bfb144a4dbd7f]),(0,[0x4344db8984c54e005f99c430fdfd86220a3276369ccab1cf849132bdfde40933856d5fccf15c80df0fb2c8d6f8f106e50c1ee16a7d268a87e2bb6cad38f4fc246029e3b89f4ba8f687664f166773e7b37d4c2d618671aa3a5b9592113874b91e8575a6eaf0642b60e52f155f3d9d9f8c4ab244d453185ff34a775d8a7ef13d792d63fb9a9538afe4a736438594e0c600b63a1c35466fd597090d4538caa8f43daaea4e03fbf75c69d35b5f6dbae988057d80ea5cc3d581248d260c891cf41bb08cf40e45a23e08c9440f0441b372244fd304fba093abe1a86830f8c7ef65c0b7e670c72f72306af9fc45fb6aef12f96b0ab2551b0b4f7a7e5c55a5627431e70bbaf0b26f31c24598242c6c2064c2553ed121d63a39b477585f4343fed78695ae2d4a14480935a90d7489811f9fdc66dbca926a990edd08e02577d27ef3ddddfa10c650b5f6d0a931123605840e5d854eb209f5e1527cc40b9c2ecda4c6243488e0883a1fb0ecf39c58f3c86b41db9508fb608cbc96182046b25daa96a0182dacbb820734cba0e54bf517156e51669219a601080e4bd261db9ff2bc91602a8210b1d8a1fd471db60a2b32669dd08aa0641b67cdda61ea1970120df07fed4d0f41e3fe38ae74794b16880d8b85e16f48df52ec45e14068d5813f593e3f01984456320ba3604f17fe130822b732aff]),(0,[0x307933ffc0ef27d1ae0b3444c1597200eabee379e2c2a11f8a6cf5a5b0ef055753e89a27290cc2a7e01f7d458ca13624126afb49085c25a23328f1e5afd208794b93562730287b15654ea85a21bc38b13ff946432f386f7134963271137074c064b44015009c832bcac688f06e268718ddd7af6f96e1d7d35f034140373027aa82423cfe7313b655ee273a03e8c3ce79c11c4381e57421539f547712a7794d5ed36705f669db591e285c0934d713a18ccb4c2b82019626130ded81fa2beac523eed3967b951528cb0e67e22a5461d756933295258c09fce38cafe858add4512f958b13ea808986c477dd9293da05c31c4ec7149b3fb1fc93834d14796a0b18a6a4d5383b95534e7ab3146e9b83ffafd4a9ef7ab200cf78476a45c26edbdf610a2872a8b1e4b3c31041d7f521fb4e57725f]),(0,[0x5454c169dbbc241754cddc9256e9262a3bd241d00e423c6e184270969b761f3ca07bf9eb443a1676006fe4b1af5cf4d7b8dc25492eb029fe8644ed51bf28391332c7053a0040ff7b04723ce8684a9da28d81d1921476c567b552bf97826ab0f5ce470d99ecf534b65df09f234723aed9bacda9ba490fc9f8fe644f74868372fcf52b31ed1443efe410eef9d216e6f8dfbdd001f0e75ef5d31ce00c2c535d8b3b18931f68548e3f852406cea892f073a2d53e6b0be56661c39b44aa98258fcf4ff044c84c50f9ab48224ba1b66de0f64a0c969b429d028d04ecc02b625490e7a365777ec34d51ec2e31fdd65e424ed148a1c64e853b545486be64435de2c8e632bd17801e97362c8aa2cb24aa8104f84b70090c1c8c7a5fd0d181c7f3c93032924db3e516c0202081888e949acbfda8d42866f011a337d001de264d0f12d8b1143db19e37d6efca655acd94cf62638145db71029ab8f9b424ed9509cccb7a265f303d4a4cecd51d25054015ed7c8fbf90641c6a93854d7b4742eaf2368bf]),(0,[0x513c7bce0ab6361a69852514b790695a09cbaad3f0fdb90deb3885ada845895b901f7363ef89e961f856c0294c5257648aa4068a7057ed8ad8b98a1d3ec8e4366dc89d7808fbaaa6a84b36de69af849e56f87a64bee247f43a99ef5bc9db22742d04d71705ab3648362ddb9d80f29f4073959b9327a9c56a09d4b73c4c421072b1ea961a291e101137833ef4b7277722b74561a28e6de319dcab96983d3b8de0ae510695b9550d702f261373428485e7c73460cfe8630cfcf088365ab676d688ac5ae990ac0e589a46ad0c1d638ccf14b7ab6e39fa1aae5c12084a3e2a81903ed15e0aac451b403fc798c3b3d7e9d2499da8e36b564c0a2e71e451e19c068c4d5804a477c42febc09e2aaf206c1565ce09c98be4b3a791a20d63ce2c52ab67ca1f995af98e44137b1f0221d588e31919641ec7dad3cdbc63ae0c6ff12e089359fc416e00fc81badeb8449e76383ea7770b965912aff]),(2,[0x19b50a8fb9b31947032a9510399c127630c47e4d6cee2d4a2e2d2bcce9da83dcfa7f9b045013adf6d30c916b4ed3ca36a1259abf94b8ee241d6bebdd87bdc5a0dca50462dd0b0b7da31dc8c3c0b50e9fd5ab3d850aceda3d463d4578d556f3f990f2246dc4655d5412ab338249c3f511de03bc9d20fc36de42f8e86409f2ea3da88556a4d2efec8160f78b16066e7f19afc1a15e4360c43dfbeb8f8ba7e7149f98b16f61baec0d9bac3a3fadb9454ca7cb6fbd6270e16361e71c906da655f13a25a730282a63a2a8b976dc162c573de8b7df7ae7250042aaeeb7f55a2568c2144210e45154259a94273998ec81d5412bb8f6df7ca06bb38968d51832d19d4f3b4124b9c1af65b10b2a7bb17aa102f59efad13d2fd8b981cf0798f45d51daa6a3dd9c6ecc0517cde91c88a1ed67fab0fb892aee35d98b3224512ebcb48fce1e9847275b0b5017c1795d42d8d9e622a328b5ffa81d07b8adb96c6f00cf1059f1e6c0e89fc13a1edc84b28c385b7d4abf6e1e25ea7eb35e07e7ff3397e5fe96ae9a139c7cb60baf519cd0ca7895ce109341ebb429691660eb7a213a5926a6e98af01317427df26bd8cc1510f9b6c722eba5f7009ec432a0d02fa8dad29c23b03f6f323eed28aad76ab9f4ba8764a051e9f41e59adeb3d07bfc26cf49ca746a47a7829f2e5eee6a36527a916bcafe9e0d8fe812a75814f8af0c56180eee44acd6aada292d46e66c7f921aac71e250c0807e9f3aea53f4151abd7281375832a55a624e9c8d86ab00a69bd55e754741be1aab1a65d916c310b377a863c7987583bb56c133de709e480d1320f79f81d4640977a893fc4587b8eb428a0149e0e4f1de98bbce87071b6142d3ccfa1b32519db142a3fa912dd27c9463704373a670e07b989778fcecc90321014d842cc0f0d9daf089e1a7491712ec22aa79e68979b67621461e5cdd86d72710c1955d0c116cac54edfa303d8bb83bc4e566ef9a37da8b5cb2d09cfff7de00a19ebe33471d4e9b0154a74f7ff6dd86ee5e1aa58715ee6283cf2026d08e11ec77e34634386e62e7cdd74bf0699a4003d56b1259bf07b7cf2dd2f93bd474d4637a8d8031ba5e1df7841755c6c3931bd55ad28b64d4b51c4e9d3ebab60b59d71259baccb26576a6cfced6e364743416d84ebd7e0e2dddee06e08688187815732727dbab42c6b8db7f2c978bbe4d79a40c8132c0ab6d451badbb299cd568368d067715f78021a07a86cd80c4763b8e491415b827694ddf8c19b7772086ebeabfb6e10eccd1dc8c9cc72680bb0936347b93ede43473137e04c42a6defacf2998cbd6a39e903fcba0b093fe53204374d5de2d087a282a29c3f0c7632647a1ef7aa0ed3f84548daf661e8136a0a89c4e3e4b4bf1d0a5d7b53df3fb8e9704cceb46027bac323df1cec679bb6bfae1ce7c7169268ad898a04adc93174d2d93fb12f73462f2cf70e39b556720837dc58b00327a1b1a52102fd5a042758f8fc622978d40d6c4c8b298ca9d7e9d48ddac22d00484fb398f4904e299ff585858e13deb15e8f28558036dbb685dbc06a3f5092369407b7ae78acab6f53aa4d24b6115e516873359366a6738485c06f6cc884f8423be8c4caf0a1daa77d51db3c6f3bd0f5788da2fe9d55321d0907573fa6ce4fc3aad53c009a88027be0d4fedd26462277110b547d66d852174332f7b821effab798f9bb09d03ccb4cea4ce7a5a669accab223761071b6c72b2c523309fbe13ce2af428dcad256e9f5de55f5045481b528a9c0f4ed075c845e8b196cf7f0c29fee6021d688fc2dd54dc19552bd2017f546e88a279cdda30ca634010d30468c9ca1d2d3215ad5a719979b3d499d5e0536527078a6383ad3ab0d21df304bdb73e05ec03fcfefe85acb4b1f32a81cdc25bceb0ccca4d4541e386b075fadefd48dcfa9f1c5afaa6e2f0a3ce1f79311171b9dc9ee6205a2d0ace5d3c7fc397b243cb668f054e94ceeed694f6dbb85179f309b8e91e911c3ed343116731ef7d061c4e2429b99f07215f7dba48e9ed1625aadada95c4e1fe5c1147fb590dcea29ace00773e48fde0ff12a4485b810a80da2457b3e73166e3c5a8d4de7a5d879fd10747e0c51e1cbfd81a437b21b5d5c6b6cc71a7b5218f8b7ae8b7b1f0df55a2bb20de102e2959dcdd1e3f9d3d774266abd242244ceb4a2a0ad520403ea11a22aa8e223ed7f492b39e2b41c46613a638fd596c600c371d66d8119b019be306e1c51478b8dd65a8cdb1f6d40c7d1726fd852a33442e813486b8a455bf,0xf4386d8e6e3801a63a6402178511fcbdb7080d0171aba358df5a738744eb8086cbecd92baafaa4aee5772a68c895ca92c4e082f1b7191baec66374557d053a267bc4e1b0bee21a0450aaef73243068b1f05902dd88d031e3820bcb33dd2548b150978ab1034802c272ae66eb1270e224a78736893e654d5231eecc021d6c98d9de9094a0e6d4f95ec5788c75cfbf612eacfc50510a1ae82231063bdda10ef019ec2821e69938f7d2105938f53c88003358a4abe83a9e061fd8a8c736ccdd586570f79f4bc9ec730ae08f3823da02e394e67fc4bed369fb01cafd17e69045a216b46eb7ad2c60be797775b1fa97241dd49f6a88b752e06889622919f935442415647601084ac9ca134b31f518a92f95ce14c07049fc5e7c4f353113e60d8403ce447c1bc358440b5514e0f069ac22a26ed45f169d4b1ef851936fa385223d3a88f5f96e98fa03dbd67b1c46cf3af1b939b61578275bb0bfc6fa5f136e170fbd84b0d804a820a86313cf5316f046df29e9701b655fede4b6693ce12264edbc7437d74e41396126214a55fd88c8ed0b4da0bbb99a70e5ea7b846aacd3df520412d99dab66b1b8357dae79173c19eb560698061d0712f6004a3d89aa3538a91281a26b565efca22baa3cfe6b3de00b1a0764ecf9d080e973cb1d8d896f1aead37d5192eee7eaf4015d3c862d03878d42ddc5aac8a96a3177e87e6018e8c1eb5d0e85164e1feecd31964082a206f6420b810aae6c3f56e7aad2d1e58bff11500884baf23fe60a53b45822b507f92781ce4af6561c74cb6cdac0ec7742beb1f4add8013adf4ce339deb174b43a87dc40a968ff2b2a7de6eefc9ea84c267b26b5ac3541992862589902395b55baae8df0a330fecb0110a3d707b1c4ce04c76faba0fedf8b8e8cad3964f3424cf69ba213820b47563819756314bd5cbd8968c154a86581d0d2bba146ae949868405e4ffb4f67873088d9a36b89836360423d38aa00a67f1486ac6884678155eabc019116bc190364e32ece080b909b73c9a49f9d74ab4b5dad60f49a50de791eac10687eb46314faa355cbf5a2c13e8ee55a9dc204f3495223338fe42e1a4de596225f5280b36c85dc5455a659f106fd1c06c84e94b3e53a76acd939def2fe8b42b30762ec91097fb4622f985342fb43f4c9d22f0da037b7ad9be55bb978224237933bd2f4786b1417a84078a1674223f5255af04f03264b19bc7fec6de6e4d85055af66e6f954427714e43af7eecc56f362377c3969f1db12c0f2d955682a3dfdf7b57dfb9416d20c66b9d3f151fd36c660e1c74a6bf0edfb7e08b13cca5b4b2ff4584312f5aa09ec7c5eb3cde7e4cd118872bfe128c586e27f01239bca9a7351da1ba12a85246f99a61eb767bdb113ff2a490dd6d0d7c6882eaa36840a3d6233f5decd128ee9562769d7cc5116cf17ecec609bcf7da44639f3a266c20204de265fc2e7ccd2dd931717e8921c772473130413f380797960a81e07db91b8fb465e9ee46d45d3f238a45e15eaab57f2c74d49d96b79a72e5950ebe7687c68c82b6089f93929741fcdaa791dcba8656865d961043466ad471362862ec995068adf1b49100d7282ac5b0736f09a5f2c31d77e630cdbe8aaf67bfeb29ae8b57ffbd6ca91a415d1b6c87b7386b951c2ceb1d927a83eac0c9b48b01560ee8bd7a8fba7aa45b849259990846c6cdcc12c315fe227afa6fa3cc4c5910ac1ea0b7a4f8595df57d2724f254050148b7cdbcbf5a336e68669253602d23f9a78f7a99c829b47be85ec0b3c7a9a425ca546e9acc022d8bf,0xf4386e1da8ac4c01bd017dc2d1b731943d5684aa97ff24755c24d96a516ff5833c2db596884f9861fb5e8c88762c6be20d35653390d098bacbb3369d4572c32a7494f7a0d03d3ccdd76a1617b8c4d480208cc7839fb88bc4d18a282ed269207e426cef09941fbf6829d6532069add2b603e5bc2a3f5fe3dbe1733f54173e0f84b029738fb3756b7f526f811274d090c454b33c9849c7e4156355b135bbea58c3ee67d49012024c5a2c14b19480b068026633dc86b2f16694d77944e97c46d1a2207e93482390d08ff52c71af37abbae025f59b54f52cd6af3e438345a70c7b37839fcba6fa43ca691fba2259a7c73be8cb9798ea0e369c164d635a3fcd8c0dfbdcdfba0f6458d5db45399e1cff9c48bc8d9e51bf5fa563092c5b30b33d174629d5aeafb9d119aeddb766e8472aa92ea3d24dde4b3788253626396a6a8fa3cb25be6a8aee7bbe1b60908b5c06bed143b50b49a5f096d6f6fd917c470d17e41f5a3ed858718a064c11d7a3c4dfdb53e84ec04ec4c089a75f64a020d90975ec262241d092574c8e8bfa4751c2727bac7f0bfae3e52c87213e45eeef42e007a5cbdd8a75bb61586ab7e6cf8a7f2f2a85795915c496e70e4c466eb9b39c70f1ad4980df5e6c946d214ebfb8066a512c81ea8b4b3c444a72aaab93bcc6481a3c3bf6cd8aaced60f1d0f63be050a9f032bd3e133c799206d86dc05903954a0a93f94b23b6cb2f6325785efe720ac658ec83b78091e8cd8f8afc554f00f1b0ab199c85431a51bac46f13a54d6781662bdacb3937734194e74d3db5f63c5f6f5bfa22a4c14e06031dea344a3f9d6ce301a5a31f6fe047daaf2fbde3bfdf4450e5d1356194327d3c48f235b26736f6165fd24aca62e0041cbc62a4684de1c18977790125d0408a0ac05a8f48aa2087c9f90eff296aecab2bc1df541adc4acac08780c49d9e469640ed3bf83166f6c38baba8d8ddfd652168451c29865eb82fb61209cc54b28fca44fac61d936d9419563d71678e721cbcfbacb3c70c31cd667d24c3be56eba118905a6311235bb2a0ce9ff0bb083bb316a8f25cdb2856e5e5c23446e458aa6066c7abb8135a8bc177c0a8360027c3b1cb8a49b0f4f6d58b7a02d00e512c12c4bc924fc5e7ce0196a610030a85142767f006fa4afd135b373ea1eda91c4952d129b6eafe668f3f24d5efb54187419ef6c083ea986e8e5c3748c6729b4bf1e01db3d360ba84ad10d7a8bd92099fc1e2b1faa9ad7ade27398759e33e2c3ec665bbf094351032576c6ce4ddff98f2721378d23f7a351c1d3cdde8747da0b14c08cc1b0e8ba85846de8509ceb55f18de38c8189a245104d774416f74baf622f35b0d273f6ccd72b5ed7a76554d09250b3e5590bfec59b232f6334c2e782ec81d8a313fd9f81ac48996f470b1b42760981ffcd4c4b1b9977fb5719c3ceb187347ec4fa60db94cf9c29f5f3c56acfcab902540db2bfc63e74b5fd77e20108114b5c85e927107ae52350b7f30787a85d1b70e386b1c31e2ef09cfdc5c18d99f48ab0f0aa4e34e9bd1cabd30184f0b0327611cfe89a5c8c09da0dc12b9aa77ee21bb719b3a001647d7bb9fba970d40f855f96638c02319ef6afcc954ef6c482d905f5be5c3ca398a305107db3528ee942678680c465f37e0740e473e743af0c85f614e9e65e11aeee36b08914bb05bcf5ca28ee0fcdbfed9684c350ae8ac6dff689e157ab099510fc0bb99bc8ace8a19fe314cfdb7bd40ef3b528bb988a03adb19f748261772240e664ab39981a97627fbbe9f419091c4103a9337d93f,0x3e92e68121dddd4ccf090e0e1afc31715388b01f37d8e1b7b6e4883433b9b29f5b246a793fb732263fde506bc9101642244888dba60e8d11e4177f6700dff9309f641d6031f5280ada4a29c94b4dff33ff1d6e38d73714ec85c75c7b69fc413dacf09055c3fbea7a7291cfa73402105dd87e17ea05f347effe3d8623bc6aaac2eb48ebb640cb8354ccdb58dddd3479838983a206f6c882182483cbe6f23386c1f09747868a80ee28762653be042aff48c66622a8dda6989b249c49634908e903723292a81746b1f06c0b64b9c6e8025b35a4c71d8aa5d3566f52fe49fdd5244cc461c28267e09e329733190fd3ed6bbb0291666c87d6c9b0aee3ea214e737314a869420ce2d1ef7194ec04fe0b50fdf31ac98dbffeecb609f2fc531cb49b959f2158a2899988d03f83cfe994537c53ce292b6ff0fcf0ee3393319bdd4742048a6470764eb76c524b34a84b76ffb0a821678120fd045d8b81d4bca563d4cfeee9ead847ae4ef7687030503c3e92b1467fab28297e5f537ed73a9ed21624180d2373243aa519a277283d09429ca4ae76d5b55637ba88539eef21b65e21f293eaa9fbc524fd8fc7e6b39011260bfec94177dda880b7c908a096e29c42083d2aef659df333369434dff81d258bca0d0e185ebba4f9f6981c29894627065d822d012c4c985ad8ef1e5b1541a910c7077ccd19c92bda6aae2217dc05ec77840ffd0e16ed9be346880642263b0fbf20f38d5dbe4dd81f658be965f86599fa88a7bda61bf59bedf12cccd2c032969caeb50fd5c58d61d04fd07be53e776a0ccd67bdf0fd30c9436f2872554a3635b8e7cb9624c38370d90701e873ccf3c3a5e9650d0754a7fd721a6594b610cda577503d2a490b4a6711dead0f361ef35eb76a788cc2b6cc0475a4105fa5a7f758e6da7f563f468aad80ca4ea32ca9c9ef5622f0baf90583ffe404ddec9eac7b6044796df05933e0ada99d64e51b9be4e9515eb1a391477c02dd9280fe10eb6c58ef4bb6d804d316d973a0316504709d460d89ba09845471580085beebe65548670ae4409a53ef084ddfaaf9fda48a258c474fa09e130d31cb0211c9963b67f008280ea3d003bdfe1aaa39bd0752d54041c9ea584ac79c2be8e97213479bd7a3a1c234aa6eaf5113daadf9290620c9a34ebd1574537d646d913279c3efbf7350623ea64aae5dc257ec032598896ce253b10c33bd04ec12e6dd6223f4579640ba1212ee847d00734f9453d7b65d8eca4f72c00ee656cd09f3d22c1ba37423228ffd81e2a5d88898cabf]),(0,[0x5622f3df6377df43f940365660240b1dd8c885943b98f04d51f01288b4a4c88084087bfa6aa4884849cfa7cdedd0f0ba7559a58ceb6e32920737809233093c1dfc7050039c6bfc3c6b4e566e0038a655e64e16b3aca3490d85ad4c74c28d7aae4a87fc47a90b9d10c0cac94ed329892dd268a41c85638ca949d94bc10007ee079c3f32e7799c0baff82d10cc2f9b237613a157c48f1cb5c5f797d1ab9bfca0a6a78c91083bb02c2216803f8b9e59e1cf19e11e542354c1133dd511a7f9987411e4e7c51f662de7006aabb951e9c75b2a2fd205c491c29662ac401af3a9f79fc7de356e16972397ef21e40c8eeb28952e2a396657d092e0dd20f08431385310d4f512992621fcee39992d3d508c89d1b45833e71f3518b796888b577248267236e7a3889fa87ade9438690871d5804b82407698658765ed88dc92028edcbd0cffc738aeb2a7d29870cbd92eea7fe66fe2af0efae963d991992738a9845ba346f54327315e61f09dcf4e169749aa0f974e418ea6caf107aef68e13b53e81965912aff]),(0,[0x27ab56a622d85be2977ae01323ab2245faf4a0e6f18d9c906a6f7972cc0a7eba27f71941a43d7f866f4a8d57fde4525e7eadb0e95ebff740a5fc108f98332fadd86e73a2d2aedf8491fa3390f0045708df88b471f7ff10bfaa75f75b87abdc28eb70efe1749b6a54b414674715679073a85dd134c0e055c1f79646e12a0babd2c281076ea05b5777fa5910a52411cea2ca1ad3fd821358cd21db3dc3622735756ec2a0e317644de5202a3df57e1168b41f09d570127c5d7a8cb8b432aff]),(0,[0x8cdc3fe70491eb8d7f15135026d8de3625282229c8459712ddad0dac4076b8a6b45e2fb2db6fcd81025858366523c28d19ca46f4c53b9f5cf24749abd31bed21a22162d28fd4198215b3009398f17fef960bb3c6cffeee489eb9f370867e7267aabd49eb54548042fe7fb91ebd702adf7b62d06d6fa829b3611fe1182639522fb439597e85be43b734e9b039b0ae6b60fe42c4028ce887538c30d5c88a5e4a562b2a47cfc33cb1692c4595ab3b9110c80f44f80abdeccac96894e99cbc8bdace86a1052e32930d2b586ece7df087bc4114954925f4cf1bea26a638804d8fdca305ea2663f88c315777fa4fdbfdef1efbf60bd3561261ac09e7cde5e5b9fc08b0aae9568bf5f6f4f9a0bf]),(0,[0xdae396f749160172b8929b41a187cac12f09fa874aa6ffac6f541c282c20fb15e6455dddefdb59a6cb8788d6eafb72c52992b715ab702bbb4c045aacb54ff1a30bba5e66c28726f4acfd55b5d8afb5036da1a71b700a67b342a3af32d3013c7939b6bd04badfcc5f47cd1b9aa5877ece7f0ffcd9cc2aa04f991282f3c21c5285b28e51ff675ef54edf0717878685aeb5b19369f34179a646556dc1596a3fb5288305667cb80962f694aba1f5f68e6e9ecebf]),(0,[0x49a9e34a4fabb93fee8f48335ab3a3c97a8cd65b2893607f45d6f61a08179deeafc2446e8280cd055bf06a616df9ca4b1c7fdc02123020882f03a1df0fac2ab89585df463756e50601ca42a8c06ee4c6cc712a5fd8a0a339de1ca25fd26277bf32ce83f6d61463271909e7666d9c3975ca14986380e2fa6fef414c3bd89e3e1d0ee429af362def7075cb38375028d60ef386540bf73d826e1d3fef90ef66e4924f3a97c0476ddacf5c90eb2cf40b14af13d3ad76a795e98ff0720130d01fbb454dcea00a15b479d6c4a8c88288621ba11c5b8789a1e5a655e910187750dba8a8a54fe5ebf3d386c19e7ba300a68c70ad7da6db93f7599a1b998afc90fa20e36d559513428431093bf]),(0,[0xe888f328be197ec870e1ce47af474adac0ed70ab9b3bd457c8e68a4bb34e8add2408a338ecb62e22a9b8e774534e91424647105ff9dd12c99699f38a59cd77cef34e9d167ef7f2a349d2983d94985358b23ba92237fbc7e1017088ed80e86ee338b29580e32e2d1c61830a08270809d1c35fe1b141e2942e771c45c752accca493f73ef9d28377bf0a38b89c57f676cf7f126012706d6023a8b703caa971eca4ad8e65ee4357f781de535a197ea8ccc291ab1f3604b3411ef31460310ea50db16409552416be6277c371bc7617c8bcdc042b82b0341b1c3ad07e0662b5254a296eb990ea7a79d235d28b39b754ebc36d1b75f6e47de851cb8fa1ab5c22e316032233760e8e09212c340690106cd2b96710924c2c49bb803bf]),(0,[0x4369b8321a552e5e1da816ff43f529dff6160b4593f98a2f03600b473c79da6aadf991f1633856b31e5d771874e7452d8a68b81a0e1d5b862e8a4bd1127f5ace572a4511bea465517a5db88797ff5c211dcf641623ab4ef2cb73a86ce4dbb6f0b0eefc2808fa60987af2a57f6b4b42e035554d0ec09b8959e8d6878a6a8788e714432c78e7c9b5a6b8a6a9b6fff29b4548b5109d9e46ed62b9010d539c7c38d35285d2199c0837bdf1da5d8ac3bf7968c68d341ccb8e44192a16c1d157c12602b96bdc4262cc6fde7c9362c450b1f41adfa27aa4abeea855f7c8758e60364a81a4266d0e9c4de1f9b6271ede884c796c00a58a309bb51b598b10e7fed547150d099c38d8c2d6c5d76cf25d8d7cd2ee48ffc8cbc7c38bb2dd24b271fb6bb85a69dffe07b0fc799a7e8cce138787c66fa2450004fe512aff]),(0,[0x2f1e2a4b9c2748e6a36de96068e128198276fdf464e91061b01f73851ed611b300ceff16a46e253599e7fa3106e78ae3692aa52dbf998e0aecbe04404c92eef3e62be4969ba4e5ba0a2ec2e3b8e6a45b8b03b5f3fd03a37289e2c18466072bdaea9b0b4394235ce3a9ee4d911fdcf8379d88a8beed6e02f7d4b105f826aed004b82c3b501da77c16453ac6f3afab963f623701cf194db438ff9c71c4c2df4c36b0ca49ab39a07dd562dbdae9f0c9a5f699417bf305d7fdc8b331447218bbc9f7ffb9645eaef71087432aff]),(0,[0xa773ba44fcb9202db445edab25bd16756a515b4eb4e64b71e8e9f91fd9f756bf26fff212600a7d0c1f27e8c679733377b0de0d4971f18e3d68c8e54ba7fa7fde40408a060b7ba279eed578c009d79f55de8fb3082ee2712fbc6334d2d4553a16e50d9ee045dc3fb84f76007d627282788102714797b784c3e16e1f207f5b3a244889d2dbb8800ab898c8d3bbdccd6f396e884a588f1de10ffdaa10009bb71fb08f7af73394a073291db2bb44af086b1d4f4a3d9d1fb261bd46387b46cdaa9200e02c70029ee603c4de1ee75b499ac821bd933bb18c898a9bf19fbb6532b02e4c84f080b905dc1dd62fe4ac21f3708118e741e5c9765447c5fa898d3387dc84d77654c3a86a134c314388a171912aff]),(0,[0x9b16b142355615594ee21464411cd0ed0f7b29f12d3c822df8eecc0d8d9b04e4958d0e6423e89592918fd5de7d55387413c73ad68420d78da7298b960ba6b8cf484c5d538857b3e0b3b234e2ae5b888f4f6880b1198b9940848bac7d17364bdf4c5b70705b0cab469049e8a72948a58a7990e6ab5f12f3d336dec1a5accb2c54b3bb1d4f618dfb6f0506dbc04b2acba85ab53038c1c97b43515f0d4dd6a41e82744d83e087d8f01bc430ff194de5a062a2316485edd78f5f102c2e712618fce706195aaadf49b48afdc527483270e9cad877617fd00281bade6d918e679e774e2319759fdce5aff47ae9c3a7823fe581346e8fabc26bd1fd3f3fde55380333fb745cdd6b4317c5f]),(0,[0x126164b25e848c10e37be608cc502747d2b80b732ad8468ad6a778952ba0c15fc0df0b609bab45f871afcb54655117e10ef92fa056cb129bff76f9ee45e7843290fb90230d3cbacec9d1411f3f7de1402087e0c86e119988cd76429976a4c26c192f3f5822f8a9a5bb034e2fa8df69587fa4580c2fdb8c5576838be36d4dda931403d12d23b4a521a50ec7fff20117de293cdaf94cad8c2f60d9b7bd01c5e3d84d6cf9f450364c8d4ee9bd209c0e68464c1f7b60a51041bc8a7b2868ff886bc04ffb3bf4ffd376b2b4186c2fe7a67ba93b89e2947cebb5e5ba1d4d273eb1aba7e2989a5402bf]),(0,[0x10f4cd8b131eacd616775a5d1391e34fcd450b3f7c55ac96bb57f02a45397db9ab1b4bc8b00126d3d91f7f5004d2f02ef845e7ee69960c8bb295f8c06b5f83d466b09e8b03584605acefe8983c361d8935fa868489e22225d03cd36e0356ba65e7ffa62d651a2f605b4ac0651da31d2e30cd9ad4d5779a40aeb76a13891ebf1baec3a8cdb169414c01b397515709e55193028b079fb5d75f2e5990a1979f0493f52113627b86012013b3766ed314f1e53c93e2010952982fb0269a7cd101c99a776794a080e902ff9bdc96fdfc02f334a2785bb65c8f22dcdc8925560f31959b1175a0b7583f95d539a4c57c922178ab70187d73a987182db57c48d213d8f172f1fad8dc5228948ba0c05a556b91a7ab3d2834d35f408f0e93a0f730affb41585a2f3ac913cab5a91556f8c75dfb40f19ccad7126f2a812256b4f8096dc6fb9cb556ce468c6ce9ff61d93dd1aaddec7c66fa2450004fe512aff]),(0,[0x3d5d5582690e2a5af67548c1830e0230dd39056e53c8eae7e3a66d3eb59d1ac86e4bb3359fa3acba24e4a736ea3446e2eb4df7ca60e73cd3f99539c278ab5faa3153bc106f835910c7852a0e12a7f145e2b7db7e36e593526e8e32d9be77972425c524a70310cc15713df66a156bba8c41c84015cad227a8f3c42bf8138e542b06fd478a5f06e5d2f]),(0,[0x2d34a42e0ceba8e240c1a55cb6d9e4e2a94ff1e77e9843326c5c8c39be978deaa5d88dfcb8b476d7095fa3f74759ecddc297c591b21ab34693637e5755d21ef0a60d37ea8a63476dbfecc7f204f2635451f723e59bc2c0d7b031f5f9f980d9f2602d6d1b0c33c57e5c0239004569e65e484692439cdbf248d9a7f95e35e90a1e70aad7ea30610a5c65accc4f99aabaf6ee7092e83ed8c3bd7efa29af20a80adbd2b7a4fa724b8a925948315418297]),(0,[0x3029b14880d66b57a089aaa763bb96d160977fd7d4f1b4a5e60ad279d4d205a3cfa0f181ab1dc0a93db8ebe5bdd1c832c2681608f35445bc74e2887ff66c82fc2477666d04e46a624a5f23a81c0757afabac92239a592e76c8d16c3d088ef97837d6856530d84ed156b7d304c0e07354f552cf68a3c8988bbc761511e4e2a04733040e22be4bcfd68eac74bfa3e2e2991ce97519b30619cac7243579ccdc3e18cf0720b415e5c96c012e0dc426e0e371ba9095c3c3f20a12dab420b57fb228cc6ba22f7b91ab6c9abd484f017dce7328709e926478cf9e8ee1531d8b550137582e417f37c259cd3b24cb0b902a26fe82822c1bfd87200102f745ae75f24802dadd6cec5b11dd823b369cab83cec584596da9032d7c8ed8d65098c0910fe5ec6084373bc0511aacb67b126ba0564d0b1126721f30763013d86719e9cc8b8a2f528acd031ad4f54b209290bd8b811dcd60dbe2f2f54fda65b0b8d39887a555d78d831d2a5d4500ad4c73786c9f8b4cb00d5d77c18506adf085a0e010cadf6df51d6bef0a1e2e809d047816d902ea8715b7ca46d8cd3212ae68423f2beed2ac81a32b3a8e5a163647bd0255a243c498a94754679da033f69591011e2cbfdf43a73168278c1c12f8eaa614ab545754a677a0b06c32d905703ba93be8f1e521c11acf970ddb2facb47c83185425928016ea844f2f845933987ae5534bb72aa1032b0c96b93cfb3cf557cdaed2624c73430c02166b91cfdb1a49fe4ad735867e421ed0836abcfdd362af72976ee09921cfd07601b20b5add081a0ca19fdd8152f135bb450da7b7a80b7e9c646f5d6ea4d427ec4436a1743770cb6882dec7d03608339d4d319e557f59def5dd72c51a8c4475972b9761e858f390603ac246515c1a56b585709bfe1addc9d6c4797ddfa4320b87c66fa2450004fe512aff]),(0,[0x4d1ebb84ff8c53a5a56bac4ca8f64e45c127d15a005b8491c896678d34d27049fe5cd3d8d7f973689f3fa16cd3bcc10f1e0cffbd18f5393eaedb7e7dc00b70502bbf312907e0b70368d91592b1d678f8f3722556a5a906e529750f9b851dbd10652b39e7fb79b034c82274b9f577d6d016c6c92f95586e8a99dd3bfdc7be97630a61a577328a695bc70d051d19237168eb7d51ebf239105f]),(0,[0x32db34ac838c1833d65cc6d982d0c7c90e4539bb95339a76114682747b6e49fe0114350caafd602e4a3736ebf498aa58d9e08409e75d809fb1031f8437d6c0a66329c81a097db4148b3731929ae2d05e44dc4e4f8844ddc1317f8551fd7063a6df154b86d1efa06475af247ff22d71df80d57d518a3821a5ae1a9e1463af0782d9e25aeb6b52b49dfc69562a97012ddd2217ace7cdca19d3a2ab26636bc74f905d4f36962a72f5e9351a073854abe5fae8bae2d786f]),(0,[0x324b03a08896883a3410edaf80eecbc98cde75963c16a042810a13eb78027c003ab6d1a96b4833ded3fa707c6e1a365c4a104a64c5db11472fe7bb28f97f85b4323dc68651e498a18f89fc5702f217eec672397d08326f7135f0311bff818e7f275cb4586ce51b69c54f0ed8fc40306ee0c22197faaa09872cbf3a8446564818f12c61d99d08d6739e9afe9a4d4951fa2834326ef9dc5d852205a9071baa2b76f6ec30f8a51f10d863cd72526490512fb76b617d6bdc665e0171ae8700f3d87b4989f31011b63c6cbb50cf9a397df0d8585149281724b4ca6562a86b30f6fc992d2c580a81b3c562443f25cd1eefa48c9cfffee90d94d089443d8bc3de78a438639c5d520c38cdff7662b298715192ded643eb36a6f371adba9ae44806a4c06c6bb75746af373dccda975aa4187decc3b6c602a07c57ddd43f539db2c8ccf0187c2c5e72da59b611722e60abb2e8c0072891d8c875276858dcf6047a929227d3359ed8c5a831fef1365f0352816abc99b1371953b7a7929fc998bed3f4192611c02e97f012130370c2654c990fdde48ef5f]),(0,[0x54c4980bf61293b2e655fd0ca9e2279e53081d69f2cf25e9b9609e22be36e0249357fde84d51255d6e393db72fe374ae425fbeaf2f61844bcdaa604350901ae4b05e140176d3be2fdbccb4400247dad28933b48784b8ad6254449e04e9fce2116d46cc96bbc270611886d08ec4ab86a1b66e0ec2b680fd0b3119d6d63a8f5e403aa37e238992541f568221a571235423d8861a253b792805ae24729c29bf8f010f9bb08bf69127c460984b31038c175549ae883dd3cfcf0ef4c3d0033b35736ab72a75d504171bf4025975e43d499b03c672563d64ddf897096bd0c210bf68cfb0c37ebb683b7edb509778e5cb21877f48b17fe09931b59afe444df0e7aaa54e9835d529224bc058f0d8cb60b2397774e4789363841489fb79f55f5268e7667699a4bab24f239971b9b54741f4758ec7384ce3453e729a5ffb83404f8b044900b24fec0ad13708d1761fb1069a942d02aba83e606f77a8ff13354ebd4ea621a246c85013e7299755429141ef9206280dd2e281b71a2087eae0625093567e553abea1232769c8fe65c4a45dd1e360ae7f636e3874bbd6f358b6f87e13289615fb0e9938d0fe97291338d4d51418f286f5f4feacc4c94889b1558965398a7565b7e04c1edbfacf54f1113a745341acc292be6303305ea2844a779be932d2b3e5b6ca7eb75313fa00b422f707e48a7aae9e955588d4fcd6567707a199dbad518c4f2b88f837bae7eff9a4adbaa878ee30b642ef78c2ae973fa3a999396a1af7fd636931a2bda58ab709ddd8e18394715e3bf30f20f24832c7625b35e4989e9932058d065567a43a7314a626703c331871e2a837523cb9a4e23bf048d7cabae50505840667f5f7d717cea497bd1257fec12891c000b5339fb105f43b443643c2be54fd243b84113b38c794c23cdfc1fc440d394a9c15eaf432aff]),(0,[0x6991141b5ebc5a97dcfda15298bfb9764b3452708172a779c0cfa0f60fefa251a7a99f4bf956b40a22b7cf83bcdd3f26a524319b97997d9daba3d7d6be83d0c279061d57cee7cdaa82389da7f247c5ed5a80a1f4270aca6776acc468be8d75cb2854e2ca8ec10dccfc9ad99c7a0f10053685a1d14fe74ed1a502e3b6a5a9fb62b833cd90163172cc1609d3e2932a6f3fd7d5e73fa8c1567cdadef825db78dbb0f30366249cfdfa4662b574076352f70e99e0f009b4a4887e074cc51700824e9837978c8a13d6b404073dba73b8cf32c663d5a00ecb24de67ff96f3d13ca9d6240f128c6395e472e7d6e002ffb06267951494e5aeee9362e18a8662fb99b8f31a1637be202c6b0c9239bdf7eab23e66a43a1688f3c63037f4c318a6a3b85bd15efa245c2cbbc55436a8ad2d9c254dbed1a6e80467e5a9c727645acaddd8640241d623401206a2a22af474a3ca130a5d2fc601caf85ce38641a5d19d8a3c9d4e6057964a4a96431494eb24e8a490e2377bb29cdab799ecec99decc171480a27874fb4bd055b17cdeaf7595484f90f92a246aeceb7a530436387edb24399495eb02c94e713b811d0bdb6a00d6f4b49be37848ba2a10b5afdbb1ff5f0471d75f238bfa11928730f66b298f5e46bb1f35ced6a456acc99a59b8c20bb222801682a0d5142d9bb4454e9ae04b6ca3af3600a37f1505fb110d11fafa3d7206a35c744d3fae19213c0f3198070b463b503c59051106a013d1574ec7e4de0c030849d7fbf5a82791b933cde9d0117b55669a5422ca9a6f2b824563ecf19e611a7dcac7eb341b9856d58bda3a30a9ba4bcc55e2374090405403b0d5a041a93775d57f59708e8296b51542f7c528128b39578f4ae83203c0c16eddd283f7811907f2f2832f41ec166cdf43e7edd6617e8e4f5c0ae00fd491d5c6b1fd5ac0121ba232d54162e92170cdf889b81abf01a3d5751ad27a3d78bc36a6bfc329dce9399c094d4083ed8886e1b50cfdf663869e2d1b4683ba9c7beb721f986d79c8a8556bc053b810af639b4702e23b8b77f9e38feb536a4d412a380fbb69e8bf21cebb66b43e7072c4ea2827475cf7a63041eb1720bbab9f23292a5476e7d39ef319fd48e068eb77890f5dbb55650dde5e4e4180eb246e280555985e6fb23661ed17323b87b974c03fc275be0a374c73e182b9675658d989972e4c491c27139ac51585d4f607778c1242334fe26ae2af940140af2942580c60d6ec3dd8e68cf01e6088ce391c9da66ee890de2c2763e70c8726c4a6aef3432aff]),(0,[0x175eecf87698deab5066e134a9e98b16b5980649da6558a6fd7c3b356eb0218bf91cf3a5509a766bb18392b327af4797de36685cfe3c1ab8c0b90ef7619ed09d529757e95b3a87a31e8452a238c58e5b32e52d8a6ca7117d44cc288d8e3b48786b35024844646081f8946d68fe580dad2da04f9fd3f0a84091d85a2b075f04ba661c8a27c1bda91e8d5400bfbf9788874434f2427f4c44296ff3dcb862cefbb0c926afdd64e7dd8661fe4b8aa4d19bf890238c9e2e6ff49c1ff0d1ec82e7e2dcbb3af27bd78129fa494c2b7addffe4073c1c7fec4755e1cfdf2084122d0e867dad7bfe3d7dac1f90a012eea4d8c459421d32fe1038e7abaf7950831b3a8ce2662fd5f1949dceb783e98b9b0c8dac8af2009348ec2ce97149e686df60a3e35e1f4fee210443920d3ddc78c4b54794408e73b641fd479ef0f8acf1ecf0791160b6f6113fb78f435f8c10732d33e554c917e87dffe24742e41c157ead0e4e8bf1273f1422d052eab28496331fe156ac8b6f7cb88ad42350bfbaac394df24608b3d6e9d9abc7aba66e605034ed193d33571f12c1a42f30e129b284ee885c688f980052d1b29b8075646db8e483140cb84c24f03738a98877f02328d2d3bb042bae5db2f9f6dcc62eea8fbd320dc26cc009ab934c321b63e234aa288592f8f76eb7990a07eab5a7a9b065fd4c81509e3b0eba24c8708240ec2e544f620c606870830d1bd380b4c50b7e1ca56ca0fae585a3ffbe6e50a1d8bdbbeed919f9fb8fd1a78d579578a2e6ebd86caaef488467baac8ebb131d256e14dc44400b46cfcfe120615a708f337bdc7a4d9983a6e2b84ff086d6d41618273b5245389731672733467378733f820d449d959470d78b2c330f96c17ac89fbd9fd6ec9ac14e5c108e93b461f0d7f24cfc35cee7187c5e312390c660b34f46217c77b34f9f36db5d2de9ea9c5a3d87668cb8a91abdf797a5121a589556387688f9d4e169f7f44ddd4ad6c167c695df16af0b1b4aa40d690eb12cda9230a9306513d36e187a600606640cebba4dd0f9bfd06f495c6347030728432d0749eb86d43df34ac09974ca0e50b0a7075b6940201ca5b772450900735724ab59a02eadbc4524d596af78702f0c5079b86af7b35531afc8e96a5f]),(0,[0x61debf6e5a30e2f0176f5865ead3269575da1c9c0ccf31ab176e54a55972a56862335d545e3134f4f5a6d5342cc37be6d6a52ec68c2ac2b48cc6f38ff65d0bbf54526facd240363a3668a4f83b72f355c7ce7806b1d71f748b20e072b14401533468775cced1cd53329b6eff771434fddd564be617e03304ad0fc5fba92afce12672275801e4e4509ccbd96ee1f6c99459edbf7397e5d793c7c666b5c35c2fa2845e50b6dd94efbd10d90b0a2b17e8c1da37dea2c92f11a1cb04028dad3e3e2bee4d649401538dfd371a975e03a986245138dfac04052356e10c6f3d49c09ea6485adeca6d27fab685f4263f217de943fd381209ace23df25d76c81d3e914f2c6f454a63b567cabd10977effe7261f7501447efa4117f99df99424f883bf0cf60defe1dcc1f192eb2386ed54d54cb674c4f4a5c7f4f5f5f])],
[(0,[0x3635da248a08a1311a99c11c0a95056e7b40cf8f86d1ac980c8e8952dc6089a5acd7226c76cc4883f268c3ee432afc9f93150bdd2f45b14687c7d618dbaad5d48e190e64f64695efee531c40edb683cc05906208c106f457dc68fd951a8137761c6d59fd85c5c8eae407dbb41d4fab9c5b36cabbcb37d40359182cd63c2d6f8a686a7cb8dc9dc1f3edefdbe55de4f5bbd3906d983cd782312d0cb9e881167225dbf5525ef8191a31b270f41d12953851c5346c0f09801eb1b2dde628bd1d07c6b6c26d716b77c675b477177b38268bc3570c6b5bec6cfa035196b662b77c39a4ec64c5976f929ad1a3549890b338e7bd966ac1b2a786f0f8c19cdee5c88e430377058b61a94adc97035f64a27b717a3768601141bd19d90451a9e4e81e312c5fb1921baea4cf569bebb42bd950fa4a6df95c8f68dbff4358f4cee7b5d07f2c172688dc9ee22f43235ba794bfb33fd6e4d70a5baa91137028b3fd7218620512e089e837aaf22f7bfa31883c7312dbfa89c6a8effe5394bfefd4bc726ca940de8516493c88d63598efa9157e1e3308853db986f386c386cbc4e2223c1840cf20396e748febbd8787b327fc915cd9ab6fb273f290b2df46c7da03f1897e64e7ac75fe5ffef7eaa076a33c0ada1e1f0e39785678e9ceef86bdb7d3574d2deb797f580d4472943a2b84c48b82d15b34f0ce1eff6b35df6087740e0ace0c091b777fc582b63b7ff66bc8e0f77adc0a2868990b1538cd36252771bbd80be2981e500161f475ec44f47f7871963d258bd6554ae09f66e21b3179d0f48bae8c13df177784988d41e3fe63dd739e6c05464d0f7ccc9c3d5507e83cfb555240ea20871ed21a22f9d66c1f7d76ff]),(0,[0x34f08b77264a1070791a18c906665a6f651a1d6a917853fceff4497694a624f24969555cc818b4e834598709b5b37568ac6e220d07d4ff75e0bb54079545d6d060593553d207c8fa4151a6f767067aa5aeb71f2e741b31be45f55f983067412266fe88ea621fe1ad5620de31453c2ae1a2448874ab482103b8cfb16ca51f4b812a7c76850d6e0cb34c129ff0f3fa7bca613cc690056e0ea6d4fdeac6f187ce6fdbf]),(0,[0x7efd81b66bec65536ff8a2388268fec088a20b07d9605f46c3bc4f7529b3bce651a0b0ad10541001934bff93420d04ee9bed3deb039c102f4268d59a5adce4402181c804f30935816f72699490835468e86a02c75ea33213d2a25cd853ac2a8e4a013849e119f8e2e6a656f873073e6c76ce4b577461b1d543ae3c7c5abd350f11c3f110f00c56d6a652fa9f33c2906eda4bc6bab99840336af38f952efc50c60ebbeeba45d43fe58d3d7f2742c9fea381dfa7357b355eda504b379b6eb81546bab9a914e6b7d1dac871b93a780d635975042bae470d10960265961ca82391eaa0467750a0e8b35c29640ebc334b4b951dcf6cec14703e0109f2546f0b0fc8b12b6f024f7c87bb41c29ad954b0274855cac1768286f25e931614c8e2a75c126184bf3cc1b265bf]),(0,[0x1e95a04427ee5fd9e5c08f811bd02d6f414cce47c464f4f66d97a491529bda07b1895a89622def1f604f88adfcb0c4be312f75af2e9e60c5e59696c1a59fe692789a1d3085d91f9e99a36515e58d7de5780d80f5f7d148581641ffba86d1a177205d283dc5540eb7204e1bf9fa7cc2610f4f19d8adbd9de21bc4032be0e2de89022f82eaf9d07606c0fe9f613875d99d627988fbad63e9a4772454a2bef656902abb33b11c042c3b7aad9e7dc1c1ba386de4ba0ff59d7921b3f595291461638e9d1b490369058d0292933f6d52b3a4fee511f17c79a169c804e7e313f]),(0,[0x5d3c01e08ddc5aa9939b62c989e3b2fc48a1beb79cde716a9c3ffb9296ec50b59f47e72802bdabf1fd87ea84eafc5586849ee2553f3ac0886106f1085534ce1af5e2eed26d30a473dbccfbd9fa89b224e4681211215695e8b90f1ee5e8053c44d316776aedb886b39d20a5b0ac437b4a044daf76effe9684f481b94fbda3b033243b833ea5660e909c09fa845cffc21d3c869f982124c28c438a7b23c5c2491cfd5cf157dd4c2f8bf434dc26bc1610671dd259a622364ecb447c1b9a58aac855deebcb274d241905b1055f910cb9dd5e74f78875a7acddd3c5fc333afe62e1d4be7ee3b79d76ff]),(0,[0x508f09435c998990039f945bb610b72ece7b46d6748fa43218324507a7c3200e002bfde836f174546c7a7d2345194615f2df2f51fa9b26a643f45b1a10c3031d5197e7972028eaf4dda642f504de240cfb3db1f76de691b642a5898af87355ef330c77c5f8f109fec9b25e4aefd8e48d4ef0f6579e027cf096b1777d7ffcdbb2ae1b416475c6dd4a96c6026344a19064d2be346d41103bea2e3c16cdb2be9e96f698b50660a2f930f0b1a4339d7a515278c1d0fca27bfd8094f2fe0fbaa096ca80a60c725cef27126f46d95625e64c55af1036546675313988a994dd42e151dd1d9846b73f5574427ea885d7ab5aefb474305195f8d1d136b1fbfba84cdc5268834d3c14dd6a93f9ba5012e4670be438effb5c9d2eea8d412e3e1c5a630b83863afc1207ec91202878c2460f506d039fccc26aefe8033cdb16c7347d6d0ab676bca3df7367e11222a6edb252492bc08bcf07c5470bb6b640a3dbf2fbd4dcf35fa07b80b1409366cbec8805733c019376ff]),(0,[0x1a6c9a36001ddb50a5afe8226afcc6186049e545c6b531bc621c5c7d0213e0332e97c3401455bdf5a582a45f7d8f484834b1a70cca93102db0c80183a2fb628cdc81dfc0cbd553c804739b4188c7ecdfed1deb8a6ceb04a9ac5ac8829923a48462893bddb8526090d36e315d517f648ccab9173d30c6a1a1887a9fc31cfe4cfeb10c7fdc63f3f19213d1cfc983df5042eb3d934bd17da3789b3514ae25f4718b4a9ea511526834d169f0766228272b83109d199043e18f13f3a4264986d4136c3ffe6060e9bc15555f2f08e4e0597252c9bb31f2996697b690efa2e83979fc0077f2fe9d9516e676691d963790df51eade3c84121d1aac15c29e921438e8e6adbf428fb20b58a29f9ed656f384073a1f8a268931bda9155cf28314cc1b265bf]),(0,[0x8040e6f08302c3a0468af9856e21669fd570ab762807f0e873a8a421d581f12d20a66390e447151b59c2ddc35ee77fc0125a44e021f8ecab99f32b6614737acbf2c1046e7b56996bfd1f5f5ab65a74f298ba4717f1beb2a4649dc2f014271046657e888f1b4996f03458d1b56d0b351a60dc8aaafe8212d60bb1e21b86cc592683b1ab]),(0,[0x62d5b2dfabfa25e2d91754ad7ea2f04f48c6e47549dc7c86f05b3f39683c02bb397e54d9df0b6b378187417f9b5bac100caea3e70fa685100ff40b9e38325d9846d5bac13d54b6bf78930c3c43b1b2c57fe263a74dbd7ca357b90a1764b081763a0501f129f44af78c435431ca117cff755a74e4fe2a5a752c9ccfff9d6d9e781b2b77a16705592436ce4015b]),(0,[0x14492a535cfb25122f57e74e0af8aebd99b029e6fe99deabf48b9ef03070d4a685f46c3358a7c0396f3d3dca3635589f037a74b1db219426cbfbd098313d92722e718bd27b50046029020f68c4514aacf5b24098118e4f2c00910a18f3e4a712972d3600a6a50888e5c49595383bca1b96ae210f27c26dd7e030a585940240a90a68d98d54276c5636ef2daf3e39d104be8bf67c41961ab5f058630249dc38c268436522d7b8d8b04d447041fb9215fa519372f85c8337294bdd4741a614045cdb093d60d2e940936eb8e4174ddc86ba6244f0d3c114e9b41cf30fcf78e7cbc69f7c7ba037b323d7811172cb7f49d8abe77ddea9d462cabee3ee4f7cf51a7268354bd95416d50221fcafa14095bd1cb9ad3106791abbffc59466dbdbd189e793ab21a48440d7d2fcf94922bfaa52aa2760dec09ee108bcb155042f1ed362f74a84f0d9b17f682be399f6c2d1c9d252e99ed5307a44c3ccbb8ef0c08b9368e2613e03d0f556643cfc244fc034973df9afd9bd56ee7afb1d517b1a3e192531ce56688332daca1a4ac391769311f137868b562be00d86437c968e548a0b6681831b481507c2aa173ff3e8f3185be2fe03d74efd30f35fa07b80b1409366cbec8805733c019376ff]),(0,[0xeac4adb9734e9df8f15ba4668be8fb7e81dfe78124707bec9e4d56592096a72c5f9946798a67cf32480fb060a497693ad7cbbcacb1518376c356e6ea4df21868ebdf5fe4e46be0e1d9fd2e00b59556f2d90cd10faeb4b4b71bcccae45583e6db8a2acbb1ac0d3d997a4e5ca374f8166bda08e94690250519992b05ee369ec16591fec1910dc2e18183cbd0b10b5f905be93f169cbef6dfc643a110f2f61e01757c9bbb488be2651893027204fa671d0a4e25baf7d5be6f2fb6c1c890da4e533f1b075a516d1293645af8375a069f905cb750a1a0477712cde59f7ad4f086b0948c43f0674c620992b2e87899252c812d47b49ec32a0d85a0a5880ca04ca9e329c0c85ea33faef3ae435c9b95c14dccb2c127afc5f08e637f79d2ef55638ba6ec1920f77970643a90d2b917ca04a5a6b2d21f0dbbee98d1bf1991a642571d3de42aa72c2da7e1bfa844467de3aa72db99f9c02d2c1fd056acc0b8b2eb1df385eee4851d21254a9a455cfdac6323e02feaabbdb25eab9a43d8bcf6a26c508354ffc6f38a5f7abc62426adea5495f0b1c7c9ba0cbdfabc98edca48aee7b07d0b50a8e13c999d2b443579d8882d1d1eef134b2df30082d2ea8bf91b619f73c6d6015a34ebe34c945917ebda00aad92cc1ddf19078fa763a7a1d66cbec8805733c019376ff]),(0,[0x9aae9550281f51f9950da0cce898e4eb54c740ab851b2cba83448477480005eb9ac662b9ddee5e6455fece3f7258c3bd8fcc8d562af4f616555c0e5c27e34e8a81b5c968958ce87de061d0352a4c863d62b690bdf327b395c894d0ca529c12d9d0522961ae0f718cace89e70e76fc8792352335eedc5cecdf80b5219f2776c0f914f9d469cb633f46b6d4a7bb6ee46f]),(0,[0x2454c7658a0dc50775d94e4eb53dd5dfce686a86ce6e8c0d896c822b0b2f3740cfefe62202e227662da814f4171679193db7251c1e6397b7615dd97de7c3e5e1b9ba3f5ab6f84128f83a1e8995d0d5adc4b47bc56583a98382470dcba1c4b6de55cbab524997daf70e485ea159b23d793f2bcd41641c590a8abdf582ce9679cd9ff83edd7c4d08ab2030e95b02cfae9d4317132cd580e7399a9090c1a41ced2bcfc3553faaa03910de030d9c8acf8837c7aa1c490ae25aca95c6b1980e906ba5b75026c0857b9d0bcb0dea3a7163062cd06bdeacb5221c95d54d93d1d08f2163a960771d13588c81f4533b4e04a841ab4250c621d02467f98e921014feb7159d40a316d30ae4e45d20f714a4c457c7685012d6a996bfe5ac44c22d5bfc0df08ac37bd889e4aeaf22807dbc0be68b7af]),(0,[0x11e2390daa9a268b805096f9c572f37ffbc28b42b5ffbbfde74bb5289d9c8f9343cd7e2135b481d3f75b8cf8a237d422976cf1dbfe530c3258cafb37eb91cdf652bfb85efd4abc8ca8f28a459b447132889626676e9ea9a5c564f147970a65f8b28c86e9795787376c8953f04c3bf995c2a00386cfbc63b3c6f16b605137f6ca8c4ac66dd0e6cce4a0b2963fb5c00d9e90dff0ab28896950df99793672a0f1c93de710cfc94266b26b0f9f4e3a4c89f461305e975dbe4d600f489b952030315a710741056ad4c92aaf5f1a1644d2ac43f5cdde17fdc647b830558aab9483776a9022e0b7e5393c04da25e595ad77f911c2a923f4d1733dc784f4b4aede4c0a455bdbcb14a95b700d76a2e42ccf8080f2de031aa552e64e9af2f75842a50b9061e2a63c1aac58bf28ac604ef67346f3f620ed8fda5bf38285e3d52958fb2f6afe0456dacca3131604389f1f]),(0,[0x4ac87db37b8ed00edb445f64db7438906cc2ea665d0dff8044f0e7a4442323956b94ff0ae09b76d719c7b9531fc19bc405b80740c418d5a278b7fe787507b8032cf65069d1776cd8c81dc91d605033bf41ed530a9aa28ecc293c3555bc33792240ed03b060b3287a47aa081dfd3ab66c28bb9dcd3ef43188022d4115d00a92fc5afdfd0d6538b630670f12f0e12cddc6a6f498b8e1888cc036ec24c09eea52dcac4c312fe53cbf41c4181fc52202b5d64cbd3394fbd4bf303d387b0bd20d663433d3b2d6b82dcfc5e0cb8e33d1de658bcaf962a657c4ea26ce840826d6bbbc458bee802cb94c7904dae294cfed5d99d8b1123d93bc287842c61635d4ebaea654b857074dbbd0d385a4cfbf7e644dce94aec5731f46ab75cc8157f700facbc572b517583064d08efc48800d5e3507e8bb7f12115c14dc7c486bad879e793c70e2fc1a41d6695da6c09b78e0df2d882c68f725a07360958b575eb118d44987d3164bb0fcf13d617f0352b50f17ca0f21e74f2b0816a8853943763c2efec2ffc23131604389f1f]),(0,[0x290b1854d2504641ce555e797a678fcd5088fc81938d57499bfb33e48966648bad00bc26099d96df3064ac96e2d404fac994c93a5d86fddfba41955edbb4facdedd9f56653cd1e73c4cdf9c4f75bf9f4858b7d9006410d3d7658b2449b05000bfb71746968833a16ae261191774f777770d46175e52d2399d14a25152639961d0837dbc66927ff318d6d433824ac1978e222013a34ad370164aa934985a90663a6faf0fcec13c7ce42a480bc2abb07d467146569bc433cd537d1761210d0493893c9513278777782d1257869da0e4973d005adb8cda41490853614bc174e1fb5520742b421084e0f489ad66ca88958e4fd34b43557d58c236d268a1eb9b60cb9530d26a6d06209a099bbc02d8fdf0308bc22017236133b806e4423f935698ebb884cb2f90fbfb9bbc4c38052ca6f104c4f7fddc1e3911ef2d8ce36034ba7171ae4e218674ed135d9ae8acbdec1fa4dca936b8a1fa672eda681d32523015f125bdec116e10535c638e96fb9a8555ef6d8277582ef46b0405b370929a3d9c5a9a350a1544f8df701813e6281b73d184cea5010c49343dfb366462ebce5edcf39f5538dafa620528cb436568c934358b94d8ed73b2d0c8017014038b78b181b53198bd36442df367ff9464de62120d624dba6cbec8805733c019376ff]),(0,[0x511e019da47184a18a9c6833f334c8d69f79fc0cfbb483ee9f3e697672353aee994cc2e23c499dd03cf8815135c98a6398995e7770418948d9178ee1ea5dd12197072a76473d6cef69af810df318342b3b8845101ff79ef776be5d91e32573284c70781a34c8245c92e1f2722551bf6492762bcef7183a9ecfe68143229911e0449c887a914e8a786ec1394c2c30e31742c3a71035b1e6e84502bc8bb55c4ff48a29c7c5ad39ff0277a713f8169d36238ca1498231020825f50da5ef1b9a30a5aa6821966770f447a37c892bbfcf36138b04387e44b4714807f2ddf]),(0,[0x4d8e41baa5e444dad5d0cea1a335ba623e8a4c8e017af3e419fa62d9e87abbd6484230330f03062cf50200321c9846a0ea83be437130d5c5e6d81026c87db07038ff8cfd7fe9700d481e2559ec142837fa2dd50edf7cd42e53f2f91f794d76fab71e6c6eb1f070fcea42e242e229fa91b1299cebb19373fbf2e3a6897a9d46473d2bef16d0f3e39a4c33b2cb11e63aad6e56ab00b297683fa3f3b00acfb604aeab5da3783d588aefbca884be4c1dee5dd1164d0ba78b3a259bf09868d45100c34cf572dc64c3ccbb39949c8c397ec5f79b89a74b867473e9de57e3aac7b0f]),(0,[0x23315abb39c7bdc95226b656f3a1fca2578b4eddf45a9c3ae8a67750bb9df9b118ac24e49b059d7a43e3085c7b6af72bdc629c980a1e5b2c7fea8c6e8164a5a2cb98ca302323197617238033146665ba48bb2f17293d0fced90eeab677e7732acb0ba227ef138c3913adfd36ec3d0d9ac124e9e7961dad51ed9a7d4897ed4d3807403f15e48eaecb173655f42e02d31d39ee4af41191248ba8b84cc743cbfda08701183babd81eb9e888acd48c60bc47fcd4fa330d062f18f3dff7c701e7e31a26412b307b8b673f69e2b4c9d93c1a01b9fd106b7ba20cf2353afc6a4e8bdb468945fe067114ad189ac237fd692c1ffdb1e01bf1c20599c8ee6ebe5b2f05411ad31014d261a1f7ea8f0aab31b4eaa38c2465caff142cad63d8b66a23fd1cfbd1535047f964b76f0ed1d6b6293b5ef2a446767f270d079ebaaf82047e9908d2d775509a8ba2214d430a48cebb11c108e961b3c18a374c190beaedaa8bf284d2d7106a0415e0feb4f1bad256e8674a874955502fb3dba16f]),(0,[0x351840446507f8c0e1da584bd23c4f7ad7b2da71361f02cbc4b71a2c6489d1a8fb09886fe7fbf388f1b68ed2b6f7682199a7fb80bdf65a821024d47a8bd35104868c99bc56ac1ee142477804d8eedeffee699b3a8a5060727f49a9755a683ad364d1a5e5c7870c06bfbfcf5bd824205425e48bc355e81143d5b28f57cc95087b0e3673af888e1e1680c11ce194d4465b74791a89dee2fa3b054ed985d6faaa752a5e1a6d4b8c4d719663ff699aa448a9f5c134358cb1a0c99463c794d1f73e28991885a2c81f023f457a3f1a56e6c728e4ea1b49041dfbd4e229fc87da270f107099d627719448c6b4fccdcc2c0b02b597f6ce7]),(3,[0x306b61a3e2dc4b3052bd7304eae634898bbc0fadd994ea04d0a007ac7bcf47fcf86f90bd79d18fd2cf07d0369a9e2c928ca05ed2aa61a7ce568b80e384c7a426954bcf41e6036c3ccddf2029057274012d1d153ae0bf758142e3229343b6d07db286f5e6cfc8fc3630a8fa784a8f2dc11850ec3e99ec1898f40d3b21e89a37f81daa25c80ed341c409f126d6d11b8d022899b795980b5c5269dbc636417734bc9322ace1d742151627fb3392c6d218f76e867ca7ba36450aaa3d61235747ef4df28420e763dfd6d17c1446a9a6e18f3ebca1123af12fb775325b64c47f3c25b85fbfaebed5a053a7d3fe8364a72c0d1d2d8ecaa9441e741b612d37102497c0ca36adf1d2de72c6e0f0517e5b9bd5b869ed650f7ffb085d8ef9236b960f24c234263e64929a9567759019315dc4f4f69be966ca9f367860f753a518af5b6e7debf97b760adebe5651c45799e4c18a2e3409474fbb37ad2b7dd7a45a7fa9cbfc028aa2c875d6df91675676026a7e4c6212f1ac779c6d42c201160e26eae0e92b3c7bd077a304d5d4aa3474ddff114194d3969a78c3a0024fd4385154a47b9379cf8d344a5e5930a58f43439f019c17701adf5502adb11db2fa555b3f45ccf256f02169f24249dee18e5a0b34f373d6f9c54eb0839718b6ede139703e56930f0be62e8aecadcc942403ce97a36ddc4a4115c910a1ba4af2fa58fe63afbb78be1caa3f967056505cdca7f9d5eac0869981b6125fab10929086519f14fe29ad57f48b0db1a73d7f1d6007c9b8eb85f2ca0061c5665b34148b6b4b313420dc9078324c1cff2b262fb5a7531361901fab004792be0a8d03fbe557aa9e8c4d1210772662057e6920d808659de66437018f47f608aa4cfc966f8cf3ceca3a9fdc85e4dfb82079dcb22c94dde3eca233a6b113dac4ad0b19eb0cce922fe605c10da5f7ad71c5c6a2214c73219e5c344ad7eeceadf68fac4cb220dc047e0644f0fcf6bc69eded971e4db76265dec5d7c643810be42afbdd0c32a32f3d229cab6d61af858d482118e57a656651abe946864a4d8cb58099d0768517dbea6d44675ce3d754de0aaef6c4dc736886d5bac85d7ad7a7b2986a56b58d6104d60fa77b076cdd2b21e83c69091a95dac382ca8f40fd3ed6ccde629679fb75f44bcead8d9ebe1c0be3b199d29bc9fc598763db128a97ce8d174859506200f4b4d571d85655d3fff0513f0a55443b1df147dd548d5dc4a6d8adbe8b3099399b9ec1cb8f67b04d5e595cff1eab6dfba7752b579e394b62653f193107a363da2bd02e8a25ac02e16158f5f2edb5930160dcab8feeb4bac8925b245e11192c823e0af733856a071f0366671a05775cf34437b4a886085df1bfd561f0345c056726c4149aa21f369d9c3a551210fe7ebcd99d735b6f5f165c0887ac4e2c5d35ad945f46ace155140d260d34a70526e37b34e5b9bd195414644f9d9b785e0d7810966185194c4dbe24079183b02ca9fdd834e1087de17eac471bdea0ff7f567b5603e3f53e62baa3e4ec86abde7845bfacee9614b781ef3b999483da226d5aa68a1ffa628c194bc9e4064734b805a5ea911084b51f2844a879eeaec7276f2cfa9c1d964c1d6c53c600eb070ba0f75f36a50ec6c8eb44647e7d76c7ca2bba37f78e54764d2204ef457420e115ced0bf4ca528f378f39045589773baeba7a74f7cc80e59237f5308b33930d023d3f620fede60115256d7134f35f5f5aa272afcd095b2309178fd6ee5270bcf8ce9138a666bb9b44bac0ddcf2dab71b3d12fe2bd9fa3e80ef9d6fd003781c5325d89ec2c15df8272dc1e53f26ae65866fad2a86f2ec84f14f6c25c0c70325fa3b753f3241330b0dee4c5159913eb7e186ae4cd23f6ca06578ed65f4c6c0f3369b8667d216517b170266dc307ebd5f9eaeefd41e9370fad0753c2eb3b7ca4fa2fb182ef62b670a98f4e201daa11903b450553b5b7c453567a8681e002c1213b061e42093c45621ffd3d0fc895d4fbc01f7aaaf6df5152709c6257e39a0d01fa50fdfb4d51047c236a09079f1003568a0a60596b4c342cd94052eb1e282032ac8a8d15895ed06ca1a15fd2b6db933936835ac4e6d3f,0x136e30d2146f664cfeee90988aa03e1d8bb10e7e29a698b2352503bc7bff31123e20918574fe6addbf69000515843d84cf456a0d7ce2b2cedf29f7e934531ba3b76a847acafc62aa40ab0087eec50d65ee419744fe1981d9929ec1febe6b31597de2cd059b00fd58764271ae35ac54dde163357ce8562d9d26ea21bb501fbecfed973bcb766aba0d0ec63132a5ccc0c76e32e4ac8bea7c950fb470ac8fd88abe569e35ff45d6f0fbd4b32fde71d1bd118e196dee8986cb2f4740d4c2be4c3e6692133871321508c260ad11b17541d6735f8f9cd3df91531d64d7ea5a0fe07643dc95ca3a6739557983cbcbaf6917bd14583198bc4e2353a0abeab8d032f128007dc9e841ca21b93e197a662fefa927c593baae9cfbfc59a0bfef8497d309f917cc55728e050b710b279f6f0a7c8aeb6588b465156c2f6508008bf060798c6443751d8ea5f42fc553ab8ab55225d55cc1371e9b48ef4cbebee3976817f9c777b3a1b985badcfe1c2dcbbcab1191b8383bf22067036d9202c51afa049c5203a331c5ee708e7fdc18f849024cee98c74c65487cd27a8da4f6bc1bf49d70413094261cb2aa6f055fa88bc16b815fd994a13289ea4bf125b53ae0082397c759baea35c3143a55abe5256a59f24dd21093e30db94fc74474e6be7d1b1bdf16f6bf769709a848f05dc41ba50ae409c0e6315836341d96c1dcc12e44e3a6078b033e07323adc0ef5a1ca678ec33222ee881f3a5959c12cc813fd5dc47c2f8a377f5153cda885b4cf5b2a0289ee5fafff4dc928b4931c6abbed1d9fd041ff8666ab8e74a9a6fdf289ba0acaecc071e60665816da36fd10582ab6cc78bfd8b64139a5574e2d4884f3652cef14dc6bbc53c436e3d9b543b6a9a4f6a0e50a72a8d90eda84d80f7d090cee7912e931d23919083ad97c699140cf8018969ee75f2c3566ba4f3d25f6494ae0404b8e0b15b2abb56766e1e2b44beaf0ae6ff33544a1a8cc37c53158e28e93d18bbea817438d1a259d9637a5706d6a0b398b26653a0291397902eb6b92a41717989ecb58489f1d843f760143410d510f9063e1ed4c3cf6b39119c9f9f64783ada650b8701b0faa9df4a5f9dace2ca418a160f721fdd6ca99bb13c019a8bde120ab8ea1702b95fd60fc3bcdb1a17f20ebe219746b0f6a8e133e05292306f39506a6f78d0c8ff5a4142c1d794105128e722b6684262811da66b29584e1756ae00104e7943459497965fd4d9f6598b6edcbafdd76aca1cb270030985f18102b6d46e1c2018ee9d501b81e6f7d2c8a329b2ea1b8be147e6fd9f3ce2ce46d67dac9e65250740cd1eab01d3312bcb2b6d7f13dbee903106abff061cfc5488240e19af442ad277f0bd483246e478c75788bd78edaaaf8fbc5b37262c8678fbe5616fd8727bb7b61cbff6632ac3fdd03bbb5e9e43e7f30f72540189cadb57bb9ee1559f05297a999cdb920c0dd6c74bbca167dd6d2779fe740ecf716f86e02229b003897e5f,0x5c80010e909c45b43bb0906e85ef098e4d1bd90869189e6e5e153513ffb57a15da399490f4031b310ad46cf4082f0c425fc0fbfc4448bbba29c9a899fc311583829b3549c8cf625f1a23da5a90513338332c3d0367ecf9d080cbcc3fbd6774a108afcd5f2486f5cfdafbc855981b7746e86e57d3abf9a6e4a0c7b5b624212492d7f2ece808508c6a369f30846cfc6a29da606db1f1a7aa4dea39f3614176a44a5d230a1027de49deb9f64e2b248b35f0871763478867ee95c68958930c831ac9cb0daa390180586db9b1161ad4e346b0d5a931352e3090e442e03bac0763a47a0b6d371dc8038943323ea2050fd3016834a89a7e0320c3657be9439b12c94427e21d54140115943ae55f7e0f9bf4904f843e0fa06784c2889e8d565d8a97dd243a05e6c3c6974a406cde65112d76e200b8f429a7045a1efef0f438ebfabd87edf189a08ccb123f4e9eb0dc183fc117afcfa210c7ee4effad8e9eec2f1aa4b9d7821f3697f0505c71368c4f772f0247eaaa6c1c844fa51e22f0e338f41aeea7da2a5ef0b1488b75bbf482ff9d2cd4be17eba820b9894eb3de24d9839bd1a1229f548dc9cf8b5001a3c3687653dfda6ddbccf6bf5de6967b4680821855331283c9b1f23f4e046725973ea000455e473f8874803fec66edb3687874621bb948f9aec433784b44570f81e87272847ec0a226a3d9fad63137d6663c690f04a31aabba24511c32f5ea8e0eb24e5009a45436a68c0aae62a24717107d93753611bd667ef696831964de7199b489fcdf717e9b2e80ffa2b8c2a7b643ac33ec74655c971e253f8236198bf1231a3f7c3b9aaaa8ad134693d3a69887bc4c0fc35a96812d4bb7728ddbf6df3e6237d0048a62140d32706608d7be37aeb976c8f91d45ba9561f71441ad9a36359f2ede0d42267daae6b5062e15cfd3b2220d61e63a786511f9c553d8f65dbe86b4e6722400fc0b3e0c6eb2e92a8282f83a0be17104d1793a55f8cee822ce91ded2b47ceee4e12ce6720f19864345e0fb0191d9a1395c9d7caeb4badf63197e816bb57a7d2a7a445abf44b2a608bb10810ac6d4529d27e47af73fbf285d0ceed193d7f5331bae347d6b666820f9ab2fdcd2dd604f1fa7d6c8462cce2c6a0992ce798783eabebf5f2d12af3dca24de13aaff0520c3c74fece796eae7a1d97c50557006b06c063086cee6157773ca661421d5981c10d71d60ad1f567670f61b4371a0ec884e28072958c4f43eded8f027bf613707b58af0223fa270dea43ad14a83167e798438f29878947500c8a09c5ce7104201cbbe9ee6ef8a6e81a047d2c69c9591fa17b977df6acb520130a09148e6c41c67f490754ce8f3f4d6813b89fff9a372c2baa6e910144fefd7aee0aa1d022c7eb4d7597c853dc161c23001d244d67b4a21d12c0eb210c50579583072df22893b7ff3f59cd4d093c960d12e0585dd03ebcbce1a9209516eac41e394afd735bdca48cf72e2edb887f3658e170e855d38b251f6a7b6c440f99d084575fd2986a078e875ba51805f29c9cb57bc2985dbc41266cdb2edb5dcab1e718f6a4bd1b6516084e782dd1f6f68036908ed33448a0411c52b8ef2349b641dae962b4f990e7aa915be49dddcb86d766829ab7c15b8c8048e8972e12d3b875f3192ff06038116aa5dc156aafc1bb408bfae250abdc76a124206d083f,0x3709d62fd52e0d5080df3dc35237c38b99352ea74f293f5b400fec3d0d2439b43f924accf8a49c969f05d6cec7d5ecc300e0a4c7c4e544a581603dc9a4fc2f0afb98a8f9aa465b6b7a3f1cc4424c68cda33ab366e63b7bd318a7cae50a233739deb7e8260984a9b22b3de7a292f96ee042ce07dc2a1d977599eb8a824ccec1cdc57f728df76fc7a3ad03c6ce5845c8dd02b95be5bf663f30aae5eaab82b1c5ade3ae213a3174aafbe847490213a5b40e76a52da761997585a2e9dbe3b3936219817809d3263c9fc654776c4902bb1b5e548ec475c5c424c3ca15140b5b095956de35a516e9ca6c6654bf9a9a61ba877ed15095a69dbcb6724948f127367138326884b58690403ec91d2d1d3e1b27a712be980c68b3c305bdc6cee33d1ebde46e946a9a5f90bfe388b5e2242befe347a3e99530efb65c24aa1ebba80ff9cb7ed3b82e52397a99cbd22d993f9a83b96d96f905746d5cd73e47ebd29192e2d15d0f41c70e6a99b398fc8fbe8352153ec1f70dc8f059086f5567d4fb43bd6f8cedad4fb76d43d1adf15fe3e3dfec18a5e8bbc3c041969f76dcfdfa2a969fe506223cf5050b6e115eacfd61b3ed2daa90995be1ed75fc0cb04a37364c36315914a366af56482f8d70f11e1e96ea6656e295bc332d593780c36806d7e99c8c7e19dbd6c77419f81c53fca4517b0268466a3b89c55eb5c1677b77cd76adb15c738aced6625a79972caf90a428d9a5cdbc19cf7f08ee18b98e3784a90594fb9d5de1028a93386bb18c2aa70ed34eef71a50826129e66ad22e6b618e9018e6246be5367f1be46533667c080978bf43ee655f96d0aaad9da19513a9f8c9e42c66b75127aed1a5d15c386f7cf1ec1d41c1c512ddbfd887ad886bfadf,0x5c7ff6ca006b9b8ec28d3be46149de3ebe195b61d426e35fecd3f682d425eb18b7160be1170ca9bac5face27fa7e08970b9135158ec1a51900a723309ffd4c7d2b008f89ed0a9af98d8bdbf881303eee0b03ff5277022a18acdea04e917c6d58544b3f72c43b26dafbc690f4f1ec987554018c2ff8a385fc9c23bddffa5027637b0393d01157c065f5bc3a06500838af923185bcb9bed6efc365514318106aaab934ad5121ed66af3b8c3fd27b552803ade54524da5d406472d9218385a84468f29100a6d926830a7b75c0743bc2a66904754f99ca0e4fa4f4f0b30d9960287e90463fd3a10631c450db0255960ecea5b2a8a9c1a4e1f1bde36ca55b0ce7c44902a22f703c7f1f3d1595f93ce1dcd993bb6f1c49ca3a0041baa22b26241384293bc9680382d15866fa0c696a95bc1f20ba819d96fc31d7b9d5495f26f5743158d2a7c6170627e27fc5a90419e998a9bbfe653ec4767d45c5103dc0a43b7b855c639d435e1c6e7f3f9ba0ab0467ff8f6deb400b720b0f45cadd97977e10e271145bc27ed9b2edff231ad1a22cb203da333333a036b6692d5bf69f817ea10007397f2a8bc1fa784db32bc50ebe7a51de5a627cd0fc4252e5d15c2fc5d7c1a05f56bd85fbd329b7d26123dce95e3a7202a9bfaa95c55624897a37cbe2daa2cf6a0ecac396d4096a4eede254022d465672912be8622ff83065304d2bac877ebca739278206983be0e97b70853ee35581d24d2685093b09a992e5f49f8277a138c7b901783b0dd93f4076ebf566eaed1a0dacabbea8edf19f07be8da9f33d8c6b5dcdc10f20b0f10845f3744d85f2994f88d4ab4a8a8d2ff3e9d1e9945ce0bc25a7883aa482d407e62d03d77f18490b21006421e960da6eb667b4b7cd107dc016f1b78ac58bd3a58855751410653f05c69951b0364f2a7effdd3a1edb72a6a4be6849ba89782dddb07df4a879c136e330323a3df30fea01822a169289f00d377ba8631ff02b2ff7f08973cff2a52f4e4fdb2146f5895210dda3cff50908beb607bd255f97463ccaa8aa40631fade046bc73207327c68847032be019633d93bda1be66b9d06b1484b62ad9f0bc06fa8305a0731471a793c5578dcfbda885ad14613d17f14464dd8fed1b3318e61f80b54bb717e02f793657f46b1deb647dedff04961572322e0dc615c3ad9d7d7a7f8c72ee4f2cf40727e6c8332b0ebf65bb0e79cf3e25c668a38a555c54f2c877bdb6f80c0d2126cb3e15d00193866f93102ae1d64f1580856b621c120d5b783bd5cf42380981195f6f13c934b99c386b275a9345140e6c17b8ee3085428ee17eab9a7a2281fa2243dc2db4fd4a32476ff3829cb15266429813e92048cea72cd4f276f3e9989d7d8f8f318e3846233eeabb228b33bc8deb4d146d4d8070df685e6e9416c7b2643a5cb5a5514922bbf623afb61259a9332ac03b3002d1f9d1a264af1a10733f726cc35278c648c2955bd9412789804e104a0ca6b597ef0ab5a3d5f878e101935547f16874472a2c5a614fe111b52ad6da3557aa3188fe4058ef5a6a1d78150aa6c3fb73489b94f1059bdf5a855ba632166596654d71a170fae71a5bb23df298addf2f4dc9d413bceb118ab3a023b01ba1e6e4b8b395dedea750d21b262ca3a54ace0b41993150f8b19b7902b473065668586a3ffd0ec7f764ae20a08bf,0x2ce4c48520fb843c34652b9fbb6a6dd279e62146a5e72b250e91fceac0ce6efad0cf37cd04d3f6a401a68cecfc0f0c97b231562c574a49c04b3ad1fa95e83a4fe066168e0885479ac1a6a471b6761d5450aa1fc92e0c9b25c44b4fe4fce96a3a76788e831f1e4e08261037ef78f8284268a378620a7a9eaa76c0862da39508994a9ff999076520edc107795f9aaee9e6d75133ea552d106688a57207f91afdf17cccc13755f8799faaccf1a7e91a560c6f412af6b6be75786b6241cc7a7545ea6be06ac0677c808da7477f53b7f3e0939a23d8f7517adf9ca71c9334ba31aa4fc3e78ae1aa58da2e206695ced2f2a73c5f0e52803cf505b8b6553341bcf5642744f2961bc777bdc4ac6e1797d853325c16584ed1d45f154da53a46972f9b6e434d8b54c1b43b80359804444fd53c4488afd2351e98b67f294d209d9f7b48e8d1302f3e2ea8362d2b7c83952fce1e3b3eaa237784b00de147ece5f5e328f413e95358c2cc4f4b5a2686019f015a9a245778ba3a04ed3dc9b3ca6ead87fad4102ccba844261024c48c5343d1d34c6139bf57697c1daa350186a309fb668cf06a51066f3805f6e8c8fc641f0edc0b9de1590b70b6123c35315a295d27c279ba3b20129f74ff744ea73d59bd4a6154af04c07db7872084b7332f767fc29da8f437c8361388ba5e9e21e785b46148bf87486dc1c7fa691f2e170304551d999c80090834ac1072a50bf4bf47ae66f514ef87da55643349165c233722937d0efd00599f1bb76dcd0ac11ad101fe700e990909d607b491b52e7b380c0ee642bbf41da30eae2f5df92fe5fca762eb5445d627ecc84b669d7caf61c6acc926572f33bc50f1aa59d9b2d287d52fbfd94bdceb5cf5eb5388640e93a7b1f,0x9a0658fa650e54b542b521a33784b3724b68451c206e88c42c9f24d9f9a8446bb42e257b5661c1dfce8030fb218ac48a3c99faf7fa47796245423433c08920725fd8233d4c820e405932658c75becbd52709f1cc11d3773144a0cf1c9ec55529392d950b127e67eb676adbe2d05ae0eec382b6b645b45ae037fc27b0e706e3e027c47c8a31925037771c908cbb97e60a2f2f79b825a72ce358167dc6b24004f685621b3a983b6b334d1e3bb6b80caecd27f37909e0debc911e3bc247d371e7c0b2b220fbd8d9c7b0e10d48d594151956af5f60af2bee38ba17341cc90214c1d77c7dc7e1c353a40c5a801e559882d6942a20137219d89415d34dc1b60fcc0480ea834544838b0a1e42653bb4707cb1c12c550492c6de4293149a717aca17301f6a336e827778e893e00eac32bd2cafbaf2653430a93d5272d813b0028421f46dfd24a8a388e8ad45abe678ccdd8182c7a1607b42b28b9da1f4993746dd71ed1ef9542da6b84204140803c1c8395b2cc25b84b9ab699fffcff10fb8a95239407ca855dbb3e79ccbfd0c1a92a816ece18730a218d072bae38c89e15a489b216ab8ac1071926ac3b34f6cc6d7342f9a8dc7e8f34360c9fcb3037c629a4c1907d91739dc6b48869deb4f22d1d16e52239d05b6cb73e341dc2a82cc7ed46a20529e24a5cf43a20f243c6a114ee1efcd91f10582b2c0663dea3c91fd99ed82d9dc8c34b2514efbf8ac59018932959ad40d34e39db819997bf6cdf03bb0c96bc4611a2dee7be919473d92cb21516ea4126bfadcd418b742d415ce3be1f55667c80556346c431909f62619be8ddc48c277507f2bfeb817be3ba6215888e20ed26207015240b0d53ab208b30118c9fb5d9469bbe1e78f9fca57682d1ac89cbaf7afe6438229a13ddbdf31e734748e437d5ecbca44ac11cfb8c7617a7a6aa3529096f04c4488d6381da2951014bf0cd50ba7f96e5e6685041e337575f4f4dac437ebf4fb31a124930cdbbef9ffe9a8913c8d210b8bfec35ae7826ae982d0cd4e674f5bbb131e2b4e8de71644777242140b6bc22dcdf8fddeb33b2cc6ff2a89cb1fa330bbec394ae08a27645a4ce7fd0e8e6126379eaf351e947c4c590d60d93e5ac96260d814ee9324bcb2b1831a8b794f8a70e482e3e4916c60e04e9a71b7d806d5a72d4451cbe89e294453d260d102e77d6e07326b521a6edf81d4adc7c9d242a64f18051106b85009f723a72b3e470eb19826c581f99a30ad209f6ef63ad03bd776da48d8a2e8e70e06af564f15322feff790b4b4a2d4ebe7303ff,0x1a0352bca4ad053f147c2a3e04e263dd4787648bf2e043930bbcda865d8faca408dee6cdda07dd5c50f3424893fb3a7a5ae8240c845c394edecbc9afc3fb4b566e85b5da7613cd62d209bb7e5e4b41937bed7f3d929f25fe10c121db1fe298b3022b2969e33aa5339e550587c01641fb9e24ac318719f08d5e7a159d9345ba0176a99853ca0c1ff6d4fcd474a35389d58c4294d2a573a32c21df4eacf0424352092718c12c3fb250fba41fc3ccfe15709d8833d93ce489d523368e73febaf9c7be2903a0986787d1e4941dc12449be351477ee3f4e3d63649d6d55553e259062a4c7b5bd75a84bdd2de5ae533fdadd6478356ce7e6892c1da63cf29cce6182dfc955369f5c3186d3dedac357796d2abf9f7e5cced9c7ae898a007a77b756fbb2ccc2bc4a87d192626640dd346a198de70ec05a8b98b18c5efd62fa4f5096d6d8bbadb7c6c5cc4a498d6e172411c5d82bb3cae325f7f720b6f0a79371142f8bae62150e24faf78e228f0806355c6b748f86edf]),(0,[0x451b48fcd8c32d48f5529aea71e44e590386bf3c788d294b3393f5df90ecfbd74f4be3ec1d719b2b8ffdc5c27db689047df15df024b84cc367a8dacab72ff79bd927836cc499e287755b04bcb56a220b1927de3263bfcc61aa06377d028d5fb995070e0eaa3e3070afb2457aa3fe6c8f72249f8022a8ec38bdc63872926dac66c65add54eef4bbf1e1cdbf1b56fbe2f7888b872d9e73e4ebcdc94809750856985dcbffa6691915712a6f2d26ef05a17897637e0d0cdfa40fc1d5533f08a6de992be1a56c14732ed99d0c601b19642f1e296c7245539b94c59bd640dcc13d28c8750366cf8dcf]),(0,[0x20b6645bc5f63ce5ddc1e294b6a7a4596ebf6277842ea4c2595428ddd8755a9c0a8df70833761c66e484eea16affd311afde70afaefaa0a7f4827575f19c427f4daa1a0b8c34e034be3be26139d17b2571c7e6fdcf651b331a0164e0c79be1ee9d003f98f32a0a34b5e5a983b84f23a66d3a18b001667cba80b5cff5c3f800c5d2a8c0effc4825c5db3520781840e1dee8564d77d5d564b04ee9c88cc7ec0c86a0bcf755d3039106f1c0db58cd3f4cf99d2c8afeeda7f791c94f25d7387855a51ce126529797085e1493cd2238573a81378e1ef95eaddd7b78737a2fe93387711b8e7cfcfd78e4b9eaa695248c9f54ba5cf]),(0,[0x6b89a010cb41c35440a290aebc6f3ff67c77aa846b9dc346fdcc98b71a30bd17c3fc62d5682df3046b3e2f856f7933ef98d5eab9bef6f7b61154d9129a9287f054a09c59426d63459916188a2991c402b475819a5e33efedaa5df1729c001b70a9fba1fb2feca33fd128917264ee441d3c2eb4585fe8bd3374b04155efdcfb3f1690aeffdd7028b4c8fb4fcdb23d42dcaf73a7a90449786c402ab9804501a209df1d241ec14acf04290c080abb287ee1a7950e8e208634b62452de199a0d88e49082312af04e11252c0d924cfbc1ed8ceb77d0da062d0d330be94a7a9c22c0a0463e18e8fd85e7b90aa70211f2935d292f2956f]),(0,[0x11c41320bb9b017512f17a43c8f615f16233e1a6e75e8a4d8342f2d1baf059d52ec7987ddf41c6059cb432cf6a124d5df8c90ca8230845d136313c96982457745ceafdcd6a8b02b88222431a80760badb07b149021ec648c99e19d229a418943a2ec3a6c25ec86a83013d60a5bf8e416355095c393ae42e9143e1f1558563ab6cef265f7af4b8c264607af17b1ed66fe901c52494910cd6a90c7d65746cee0c5c198ec9212f30e23a3cf26fac6aabf7df988ea3030a8dfc80cbd16150034e25537c4ec2d351b8cc24a00e6e3c6dcf4a9d3c9d712face59785c42a010f]),(0,[0xe770287cdf05e203d6dbf4ecdc9f526200ec8cc0ce574b2f3f756266ce9d7dbdb2f492ede6ce36321e7a9058bfd6c681943a147a4d7a139b5e44e93a7bb6304885f973cbaf151a586f808bfaa775cc35ff3057516b2ef258358627cbc09263c0035c426dcec9c815d7f723ee5406b22d031fdbb282b38025e804c187047282923c6cdd1a51f208a633047696f5672a7fd408bb3b671f12a539df567fb39060b931847d248b9f19184e3fbb356878f3b3bc069bfa9e6fa8ffa4f43a998060567e55c41dbb7796ae7124960edda229e9251b1384f122fc951dce19cb2068cf304cf19a188714666cb8b49c8006a6561b58c6541a670775cf34ad3f066a2563a0319ba0ec5722a2b7bcc6b56d34007f04e436ea957ef])],
[(0,[0x5b68253c8cce9d812f6ccff07951a3cd2d6cc01fb66988a17723e33b6de45f6ba7cbdf2a45e4e3676404a1c4e8ac7b0c49551de590379362dec88708044a347fba292543569b7cace6c8f3a7a712c4d8e5f9bebf7569497c124802dde778213615e565a5838d3363c243aa34a5cb74972e9eee7a091ab0e93a80af662fb63833e87877204e350e4606e07b67114d1f84f205b78f70e7a4e0db5a05477abb975a78cfd8ef1fa5fbe98b87db6f363535e9f8db4233e07bcc3f93bda5083ed388eb6873752871c8153b02445db97224a342341cc23f153baf84e832cc3f366b4f007a1c2d5b9ea65914b54e4123caf3348f9952e4d998875aaf13819e7e98a5fa69be986de468dd2fb5a3eb6311669ad379ca6ef41c90aafdf2254f8f9a4ba4879fd22a23319b57f7cf60cf65747bcf73a73371333b6bdbb16c9fc0a528a6705fd5afc4a0b76415aa7589fc89a7a3be96da19f7aaced503a2e838dd07824363666cea4bed146e6ed7a2411b937d762f6b89f8102dd979f6a157b53fd0a2b03cebc4de78bc6cafb75d93c2d6629c6380560ce31467099c994265fdba95e7261a871056816665895be6751e5b5a0f9630af62b4407b2ffc339c23840be5d251d1c58f999623c84c1ea45f5122d3fee79a714922aec870d78e39a55480cf71700fbd7ab50f0bd3a2aeb21ce69d00560ba9f20ea9a52f75b21a9f9473e0f3b64716e7bc0d63aaf310015cd0411cc89403d1149f0a613d04fe4927331c3cfafe051d29db8d28aabe438bdb7a5307afb9df2125be3262c2ca467f6da3ebb1f21430d5d85cbff581008982e6c8b1024cb0d6d8e1ccaeb7fbee1f58df04781219b433befe83fd1ae9eb3bb883313401abe22d7f3664b5d30567754443325da8304e31867b874f1a177cda4c3fb871747343e73217a5b6369b16f7299beb236b76046e10b075c41f50bdae621f1abb3cac3f4af028520eecd50575daba67f6548635507564b75faaba2bc7df2058ea962558fdc5b359f2793f2b32a9fbff625e230575f997e60a7ddee203671eff]),(0,[0x105335e998466b0437ce0391d94cfd439ccf2de67315486c1186ceeefcf913632081dc1011181b37503d86e814f0c18832b07de827b28597b5dfa85843f3d6edbd575b9b867d140a37b0a1ba8571aa737caa0f61a6bacb8394068474d76426b01e43bb71e12d15d1795ebf26d99c2c22fdeea18ebffbb47fdd62c5fa530bff370013d0d2720950d2a2d51a7a8410288bf48c58887b25820d4a030cfaf21b0561da3b4c6ee643f40df51184a02edefc931b5035165339b123579848c4c993eac7f0e4fdeb1af03ca278066b305cae031091f159b3c836f4408208df7ef6bdc0cb272e6030776daa0bc85d80de13bf9dcb75bb2f5c55d21afebf8d117ab8790d40323879f01b16f7ebdf2cd9ae4bea1a092807a00652d6fdec18064e5bd456b6df21ca7e4e141800521a415705727ed906b18d2bd7d45363df754b9232808d9af048332b9b98a6e5bb918751a2a16a9ed9c86124794839b47d08a9a1eb9607f1abfa447f9ad3d8203e4467f4df7689a8a8fdeb5c935fe311bb351eff]),(0,[0x3ffc94bfb2ea02785a0efe27b0cc3c6c9df45740b7414fa3b9dece4094552c8f52e02491e0017ffc11df49b67350d722242d01019f4f74b2fc29a6d6657451fd8c0a0d26ad26200f8279d248c8e1a481b52194a3967d7eb6f5f801d08dd2057775865a636aeaff9693a24a57a60e26ac80f8fe737eff3e2a4862bce76717dadeb582601561f41c537b4791ee81cb4be3b95a2734a153cd05fc6c39df09188aa7d07855f234e2f23c6c83127dd2a05144a769324d58a797a92150d24d9c66e735f84a40cb8439b]),(0,[0x1869c2f37c26748ba4aae909817d54886c46aba0ab1cab3040607fd78565ffeefb426f76b64577f3e41a3faed7ceec557876cf41c246bc0947c505713923567761c864deb15852fb5d8f3a1cb1f82ab41eee0272040253ec0905c2c19edfe1e24f4b043ce7e8644b3b06507ebec18cdc10473eeae7b779d5b9d1b4bdcaf59c01ef6b5a16c6f8e5ebdec2909467884ada70818fd469bb2feadf3396fe5e20be33146c978eca437ae9a89e6988ea7c07912b2efb03fca275aceb685440f758ebd20bbf79859b1bce0a0715c3a485d481b1ae31fdb3c36b4c256a57e763e4fb51d1cf077622edcb9d1532e2e1f721889a86d4d67a42ecc03805f7517bb61fca75274372226af8d82d91f6e16f]),(0,[0x1d587df3f3f9fc78df396c34440cec81fc79dfde9922c2de3928ae687930c525fadebdd1e450cc30120384593f66e647f8a4ed98925d85e4897b5a349d8e038decad0f6e1805f1361dbcf06799290f3771e7fe5fb7bcb3ffc60b858c34fc7835796caf23f50a7db6fdecc3a1a80672e0175931ad7eda04c404a17eee13143d27f7ad0bdb853ece4f25d0bab2f8fd746e7ce1fb514ec461ab3710da1b16aed08696eaac256f]),(0,[0xb9d707fc9d519c8361d72a16e44d8d245099228266284ca22a421bb348dfc480f93da2a40e8424f8b0ac3164e613e1862c56aef1718714791ea5ea949a921182a1b7cbdf67de2cb69893d606113fbb8ceaab06704092c96bb63eb0a3558fb7263e1c74f29348ab35d4dc4228fbaf3186488b87ff2621621b57ce157f35ff4dcc2ff427baa5620d3a0f9a2f8f683cf81affa4b1d061521ed37dde4bd25b7bd3dda4bf0752bf3cfb60c798a95d60d10f7a6451a3867cb76302791e8a3e55622e17da6b3a08aac222f])],
[(0,[0xaffb7e752a181c5c2b384b3c18d6c98cd87823dad67dabba6e91afce7f0d37a8f5cc6009c1c9ebce25c03d3578742185da4a369d22984f83aaf6147a8a1009c6b2db5cbcf7c62017373527fb291704b4e952a01f0435ebda2eb2660d5a44d20697cf5daa9b5e309225037a271da7da81870fcea9f7f9c981409354a3402d5918ee2d1e7de75e1163f1979e251ddb78b1f62f6e774a5615a226422050e4eb2b39d9efaeff2a6fab993cffc69c4b6a407aa722964ee00eb50fe61ecb3d1f4505ea2626358d0fccad7ef3e39807bcb748799d3e051f4d18b6c2246b663ac14be9301d765e410c499cc3736222c50c40187acfdae389472a54a9a8ac6580fcc080c4ad8c7e5ddc88e7557ded4ff21ef241cd0bd5e3f26e049781e1f7a81abe960442c6d314996d21e3d41b95dec5fe8f87272be41bba6040834bc44964a57571835641b68f251dac797aa1b826d686b447bfe55c75dc7626ac05a11e93fca0cbe0478c3c0f67480248e41715338a72c513375750e641d24ab21d49eeafa3d15bd3acbbf5c25509ba5852cda9fcce7b2a29062a4409f7ed0de2fcda297f2fbfc26cf5237b75e47fc2392e710d8839af3cb7055ede6206a601f703f733e2252401daaa4d32283846e0669a7df0db93b78d4f1940a3a7b0e2930a6b9fbbc80a43188b2845f34032bc57b1d4bd0da6d116d2d5c3599ab430c61a6f489bd31258cfba9a701e1bee5184a0ead5a13db7ef])]]⟩

def geD : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (1, 4), (0, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]
theorem geOKD : edgesOK 70781333153792 8 geD = true := by decide +kernel

abbrev PD (i : ℕ) : Prop := unitAt 8 15 geD certD i = true
theorem lenD : (units certD 15).length = 147 := by decide +kernel

set_option maxHeartbeats 0 in


theorem allUnits : (∀ i < 71, PA i) ∧ (∀ i < 62, PB i) ∧ (∀ i < 184, PC i) ∧ (∀ i < 147, PD i) := by

  have cA_71 : ∀ i < 71, PA i := by
    iterate 71 refine step ?_ (by decide +kernel)
    exact fun i h => absurd h (Nat.not_lt_zero i)
  have cB_62 : ∀ i < 62, PB i := by
    iterate 62 refine step ?_ (by decide +kernel)
    exact fun i h => absurd h (Nat.not_lt_zero i)
  have cC_184 : ∀ i < 184, PC i := by
    iterate 184 refine step ?_ (by decide +kernel)
    exact fun i h => absurd h (Nat.not_lt_zero i)
  have cD_147 : ∀ i < 147, PD i := by
    iterate 147 refine step ?_ (by decide +kernel)
    exact fun i h => absurd h (Nat.not_lt_zero i)
  exact ⟨cA_71, cB_62, cC_184, cD_147⟩

theorem univA : ∀ H : SimpleGraph (Fin 13), H.CliqueFree 3 → gr 8757838336 7 ⊑ Hᶜ :=
  universal 7 8757838336 13 geA certA geOKA rfl rfl (by rw [lenA]; exact allUnits.1)

theorem univB : ∀ H : SimpleGraph (Fin 13), H.CliqueFree 3 → gr 33688088 7 ⊑ Hᶜ :=
  universal 7 33688088 13 geB certB geOKB rfl rfl (by rw [lenB]; exact allUnits.2.1)

theorem univC : ∀ H : SimpleGraph (Fin 15), H.CliqueFree 3 → gr 36169948434793600 8 ⊑ Hᶜ :=
  universal 8 36169948434793600 15 geC certC geOKC rfl rfl (by rw [lenC]; exact allUnits.2.2.1)

theorem univD : ∀ H : SimpleGraph (Fin 15), H.CliqueFree 3 → gr 70781333153792 8 ⊑ Hᶜ :=
  universal 8 70781333153792 15 geD certD geOKD rfl rfl (by rw [lenD]; exact allUnits.2.2.2)

end E1182Cert

open Finset SimpleGraph
namespace SmallCover.Seven

theorem seven_connected_cut {V : Type*} {G : SimpleGraph V} (h : G.Connected)
    (b : V → Bool) (h0 : ∃ i, b i = false) (h1 : ∃ i, b i = true) :
    ∃ i j, G.Adj i j ∧ b i ≠ b j := by
  classical
  by_contra! hsame
  obtain ⟨u, hu⟩ := h0
  obtain ⟨v, hv⟩ := h1
  have along {i j : V} (w : G.Walk i j) : b i = b j := by
    induction w with
    | nil => rfl
    | cons he _ ih => exact (hsame _ _ he).trans ih
  obtain ⟨w⟩ := h.preconnected u v
  simpa [hu, hv] using along w

/-- Encode the edge set in the triangular positions of the binary expansion. -/
theorem encoding_spec {n : ℕ} (A : SimpleGraph (Fin n)) :
    ∃ x : ℕ, x < 2^n.choose 2 ∧
      (∀ i j : Fin n, i<j → (x.testBit (j.val.choose 2+i.val)=true ↔ A.Adj i j)) ∧
      A.edgeSet.ncard = ((Finset.range (n.choose 2)).filter fun i => x.testBit i).card := by
  let addr (i j : ℕ) := j.choose 2 + i


  have addr_lt_next {i j : ℕ} (h : i < j) : addr i j < (j+1).choose 2 := by
    change j.choose 2 + i < (j+1).choose 2
    rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]
    change j.choose 2+i < j+j.choose 2
    omega

  have addr_inj {i j k l : ℕ} (h : i<j) (h' : k<l) (e : addr i j = addr k l) :
      i=k ∧ j=l := by
    have row : j=l := by
      rcases lt_trichotomy j l with hj | hj | hj
      · have x := (addr_lt_next h).trans_le (Nat.choose_le_choose 2 hj)
        unfold addr at e x
        omega
      · exact hj
      · have x := (addr_lt_next h').trans_le (Nat.choose_le_choose 2 hj)
        unfold addr at e x
        omega
    subst l
    exact ⟨Nat.add_left_cancel e,rfl⟩

  let upperEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
    classical exact univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

  let edgeIndices {n} (G : SimpleGraph (Fin n)) : Finset ℕ :=
    (upperEdges G).image (fun p => addr p.1 p.2)

  let encode {n} (G : SimpleGraph (Fin n)) : ℕ :=
    ∑ a ∈ edgeIndices G, 2 ^ a

  have upperEdges_mem {n} {G : SimpleGraph (Fin n)} {p : Fin n × Fin n} :
      p ∈ upperEdges G ↔ p.1<p.2 ∧ G.Adj p.1 p.2 := by
    classical simp [upperEdges]

  have bit_iff_mem {n} (G : SimpleGraph (Fin n)) (a : ℕ) :
      (encode G).testBit a = true ↔ a ∈ edgeIndices G := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
    simp [encode]

  have encode_bit {n} (G : SimpleGraph (Fin n)) {i j : Fin n} (h : i<j) :
      (encode G).testBit (addr i j) = true ↔ G.Adj i j := by
    rw [bit_iff_mem]
    constructor
    · intro hm
      obtain ⟨⟨a,b⟩, hab, eq⟩ := mem_image.mp hm
      obtain ⟨lo, adj⟩ := upperEdges_mem.mp hab
      obtain ⟨e₁,e₂⟩ := addr_inj lo h eq
      rwa [← Fin.ext e₁, ← Fin.ext e₂]
    · intro hij
      exact mem_image.mpr ⟨(i,j), upperEdges_mem.mpr ⟨h,hij⟩, rfl⟩

  have indices_in_range {n} (G : SimpleGraph (Fin n)) : edgeIndices G ⊆ range (n.choose 2) := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr ((addr_lt_next (upperEdges_mem.mp hp).1).trans_le
      (Nat.choose_le_choose 2 p.2.isLt))

  have encode_lt {n} (G : SimpleGraph (Fin n)) : encode G < 2 ^ n.choose 2 := by
    have h : ∀ t : ℕ, (∑ k ∈ range t, 2 ^ k) + 1 = 2 ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [sum_range_succ, pow_succ]; omega
    have b := Finset.sum_le_sum_of_subset_of_nonneg (indices_in_range G)
      (f := fun k => (2:ℕ)^k) (fun _ _ _ => Nat.zero_le _)
    change (∑ k ∈ edgeIndices G, 2 ^ k) < _
    have := h (n.choose 2)
    omega

  have edgeIndices_card {n} (G : SimpleGraph (Fin n)) : (edgeIndices G).card = (upperEdges G).card := by
    apply card_image_of_injOn
    intro a ha b hb e
    obtain ⟨e₁,e₂⟩ := addr_inj (upperEdges_mem.mp ha).1 (upperEdges_mem.mp hb).1 e
    exact Prod.ext (Fin.ext e₁) (Fin.ext e₂)

  have upperEdges_card {n} (G : SimpleGraph (Fin n)) : (upperEdges G).card = G.edgeSet.ncard := by
    classical
    let f (p : Fin n × Fin n) := s(p.1,p.2)
    have img : (upperEdges G).image f = G.edgeFinset := by
      ext x
      induction x using Sym2.inductionOn with
      | _ a b =>
        constructor
        · intro h
          obtain ⟨p,hp,e⟩ := mem_image.mp h
          rw [← e]
          exact (SimpleGraph.mem_edgeFinset.mpr (upperEdges_mem.mp hp).2)
        · intro h
          have adj : G.Adj a b := by simpa using h
          rcases lt_trichotomy a b with lt|eq|gt
          · exact mem_image.mpr ⟨(a,b), upperEdges_mem.mpr ⟨lt,adj⟩,rfl⟩
          · exact (adj.ne eq).elim
          · exact mem_image.mpr ⟨(b,a), upperEdges_mem.mpr ⟨gt,adj.symm⟩,Sym2.eq_swap⟩
    have inject : Set.InjOn f (upperEdges G : Set _) := by
      rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
      have hab : a < b := (upperEdges_mem.mp ha).1
      have hcd : c < d := (upperEdges_mem.mp hc).1
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact (hab.not_gt hcd).elim
    calc
      _ = ((upperEdges G).image f).card := (card_image_of_injOn inject).symm
      _ = G.edgeFinset.card := congrArg Finset.card img
      _ = G.edgeSet.ncard := by rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]

  have encode_count {n} (G : SimpleGraph (Fin n)) :
      G.edgeSet.ncard = ((range (n.choose 2)).filter (fun i => (encode G).testBit i)).card := by
    have eq : (range (n.choose 2)).filter (fun i => (encode G).testBit i) = edgeIndices G := by
      ext i
      simp only [mem_filter, bit_iff_mem]
      exact ⟨And.right, fun h => ⟨indices_in_range G h,h⟩⟩
    rw [eq, edgeIndices_card, upperEdges_card]
  exact ⟨encode A, encode_lt A, fun _ _ h => encode_bit A h, encode_count A⟩

/-- A bitwise cover of the exact-cardinality layer supplies one mask disjoint from any encoded member. -/
theorem covers_spec (k q z : ℕ) (ms : List ℕ) (hz : z<2^k)
    (hq : ((Finset.range k).filter fun i => z.testBit i=true).card=q) :
    let join (w a b : ℕ) := a % 2^w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun k rec mask =>
      let low := rec mask
      join (2^k) low (if mask.testBit k then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q=0 then 1 else 0) (fun k rec q =>
      join (2^k) (rec q) (if q=0 then 0 else rec (q-1)))
    exactSize k q &&& ms.foldr (fun m acc => free k m ||| acc) 0 = exactSize k q →
      ∃ m ∈ ms, ∀ i < k, z.testBit i=true → m.testBit i=false := by
  intro join free exactSize verified
  have join_bit (width a b i : ℕ) :
      (join width a b).testBit i =
        if i < width then a.testBit i else b.testBit (i-width) := by
    by_cases h : i < width <;> simp [join,h,Nat.not_le.mpr, show (width ≤ i) ↔ ¬ i<width by omega]

  have free_zero (m : ℕ) : free 0 m = 1 := rfl
  have free_succ (k m : ℕ) : free (k+1) m =
      join (2^k) (free k m) (if m.testBit k then 0 else free k m) := rfl

  have size_zero (q : ℕ) : exactSize 0 q = (if q=0 then 1 else 0) := rfl
  have size_succ (k q : ℕ) : exactSize (k+1) q =
      join (2^k) (exactSize k q) (if q=0 then 0 else exactSize k (q-1)) := rfl

  let count (k x : ℕ) := ((Finset.range k).filter (fun i => x.testBit i = true)).card

  have count_succ (k x : ℕ) : count (k+1) x = count k x + (if x.testBit k then 1 else 0) := by
    classical
    by_cases h : x.testBit k <;> simp [count,Finset.range_add_one,Finset.filter_insert,h,Finset.mem_filter]

  have count_high (k t : ℕ) : count k (2^k+t) = count k t := by
    unfold count
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor <;> rintro ⟨hi, bit⟩
    · exact ⟨hi, by rwa [Nat.testBit_two_pow_add_gt hi] at bit⟩
    · exact ⟨hi, by rwa [Nat.testBit_two_pow_add_gt hi]⟩

  have size_correct (k q z : ℕ) (hz : z < 2^k) :
      (exactSize k q).testBit z = true ↔ count k z = q := by
    induction k generalizing q z with
    | zero =>
      have e : z=0 := by simpa using hz
      subst z
      rw [size_zero]
      change ((if q=0 then 1 else 0) : ℕ).testBit 0 = true ↔ 0=q
      cases q <;> simp
    | succ k ih =>
      rw [size_succ,join_bit,count_succ]
      by_cases low : z < 2^k
      · simp only [if_pos low, Nat.testBit_lt_two_pow low, Bool.false_eq_true, if_false, add_zero]
        exact ih _ _ low
      · have span : z < 2^k + 2^k := by simpa only [pow_succ,Nat.mul_two] using hz
        set t := z - 2^k
        have ht : t < 2^k := by dsimp [t]; omega
        have eq : z = 2^k+t := by dsimp [t]; omega
        have bit : z.testBit k = true := by rw [eq,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow ht]; rfl
        rw [if_neg low,bit,if_pos rfl,eq,count_high]
        by_cases hq : q=0
        · simp [hq]
        · rw [if_neg hq,ih _ _ ht]
          omega

  have free_correct (k m z : ℕ) (hz : z < 2^k) :
      (free k m).testBit z = true ↔ ∀ i < k, z.testBit i = true → m.testBit i = false := by
    induction k generalizing z with
    | zero =>
      have e : z=0 := by simpa using hz
      subst z
      rw [free_zero]
      simp
    | succ k ih =>
      rw [free_succ,join_bit]
      by_cases low : z < 2^k
      · rw [if_pos low,ih _ low]
        constructor
        · intro h i hi
          obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
          · exact h i hlt
          · simp [Nat.testBit_lt_two_pow low]
        · exact fun h i hi => h i (Nat.lt_succ_of_lt hi)
      · have span : z < 2^k + 2^k := by simpa only [pow_succ,Nat.mul_two] using hz
        set t := z - 2^k
        have ht : t < 2^k := by dsimp [t]; omega
        have eq : z = 2^k+t := by dsimp [t]; omega
        have bit : z.testBit k = true := by rw [eq,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow ht]; rfl
        rw [if_neg low]
        cases hm : m.testBit k with
        | true => simp only [if_true, Nat.zero_testBit, Bool.false_eq_true, false_iff]
                  exact fun h => by simpa [hm] using h k (by omega) bit
        | false =>
          simp only [Bool.false_eq_true,if_false]
          change (free k m).testBit t = true ↔ _
          rw [ih _ ht]
          constructor
          · intro h i hi hz'
            obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
            · exact h i hlt (by simpa only [eq,Nat.testBit_two_pow_add_gt hlt] using hz')
            · exact hm
          · intro h i hi ht'
            exact h i (Nat.lt_succ_of_lt hi) (by simpa only [eq,Nat.testBit_two_pow_add_gt hi] using ht')

  let union (k : ℕ) (ms : List ℕ) := ms.foldr (fun m rest => free k m ||| rest) 0

  have union_correct (k z : ℕ) (ms : List ℕ) (hz : z < 2^k) :
      (union k ms).testBit z = true ↔
        ∃ m ∈ ms, ∀ i < k, z.testBit i = true → m.testBit i = false := by
    induction ms with
    | nil => simp [union]
    | cons h t ih =>
      change (free k h ||| union k t).testBit z = true ↔ _
      simp [Nat.testBit_or, free_correct k h z hz, ih]

  have covers (k q z : ℕ) (ms : List ℕ) (hz : z < 2^k) (hq : count k z=q)
      (verified : exactSize k q &&& union k ms = exactSize k q) :
      ∃ m ∈ ms, ∀ i < k, z.testBit i = true → m.testBit i = false := by
    apply (union_correct k z ms hz).mp
    have bit := (size_correct k q z hz).mpr hq
    have test := congrArg (fun b : ℕ => b.testBit z) verified
    simpa only [Nat.testBit_and,bit,Bool.true_and] using test
  exact covers k q z ms hz hq verified

end SmallCover.Seven
open Finset SimpleGraph
namespace SmallCover.Seven
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem certified_rows (z : ℕ) (bound : z<2^21)
    (size : ((Finset.range 21).filter fun i => z.testBit i=true).card=11) :
    let addr (i j : ℕ) := j.choose 2+i
    let digit (p : ℕ) (i : Fin 7) : Fin 7 :=
      ⟨p / 7^i.val % 7, Nat.mod_lt _ (by decide)⟩
    let templateIndex (i j : Fin 7) := (min i j).val * 7 + (max i j).val
    let rowOK (r : ℕ × ℕ × ℕ) : Bool :=
      let (t,p,d) := r
      if t=0 then
        decide ((∃ i : Fin 7, p.testBit i=false) ∧ (∃ j : Fin 7, p.testBit j=true) ∧
          ∀ i j : Fin 7, i<j → p.testBit i ≠ p.testBit j → d.testBit (addr i j)=true)
      else
        decide ((t=8757838336 ∨ t=33688088) ∧
          (∀ i j : Fin 7, i<j → digit p i ≠ digit p j) ∧
          ∀ i j : Fin 7, i<j → t.testBit (templateIndex (digit p i) (digit p j))=true →
            d.testBit (addr i j)=true)
    ∃ r : ℕ × ℕ × ℕ, rowOK r = true ∧ ∀ i<21, z.testBit i=true → r.2.2.testBit i=false := by
  intro addr digit templateIndex rowOK
  let block0 : List (ℕ × ℕ × ℕ) := [
    (0,1,33867),
    (0,2,67733),
    (0,3,101598),
    (0,4,135462),
    (0,5,169325),
    (0,6,203187),
    (0,8,270904),
    (0,9,304755),
    (0,10,338605),
    (0,12,406302),
    (0,16,541632),
    (0,17,575371),
    (0,18,609109),
    (0,20,676582),
    (0,24,811512),
    (0,31,1047552),
    (0,32,1080320),
    (0,33,1112139),
    (0,34,1143957),
    (0,36,1207590),
    (0,40,1334840),
    (0,47,1557440),
    (0,48,1589184),
    (0,55,1811000),
    (0,59,1937702),
    (0,61,2001045),
    (0,62,2032715),
    (0,63,2064384),
    (8757838336,518295,592912),
    (8757838336,521991,1189896)]

  let block1 : List (ℕ × ℕ × ℕ) := [
    (8757838336,443451,925760),
    (8757838336,520479,398592),
    (8757838336,95859,16677),
    (8757838336,365877,459016),
    (8757838336,424311,1155200),
    (8757838336,485955,196760),
    (8757838336,220425,34853),
    (8757838336,768861,1053960),
    (8757838336,780927,544912),
    (8757838336,199059,149524),
    (8757838336,785961,151592),
    (33688088,161943,1581856),
    (8757838336,660933,1051268),
    (8757838336,644931,289024),
    (33688088,767733,22722),
    (8757838336,75063,20680),
    (33688088,396495,1836608),
    (8757838336,653151,84994),
    (33688088,44553,797312),
    (8757838336,398469,1836288),
    (8757838336,579573,672264),
    (33688088,778515,11841),
    (8757838336,499725,590853),
    (8757838336,483135,655374),
    (8757838336,330057,410128),
    (8757838336,597585,66242),
    (8757838336,63867,11780),
    (8757838336,436395,1712130),
    (8757838336,463983,1605896),
    (33688088,107091,328112)]

  let block2 : List (ℕ × ℕ × ℕ) := [
    (8757838336,363159,622864),
    (8757838336,661605,1057440),
    (8757838336,488721,394264),
    (8757838336,736227,132642),
    (8757838336,655941,1050661),
    (8757838336,229161,41608),
    (33688088,485763,1247280),
    (8757838336,669999,1050758),
    (8757838336,425265,1642560),
    (8757838336,131343,33301),
    (8757838336,94809,16946),
    (8757838336,616737,525457),
    (8757838336,607323,133131),
    (8757838336,793803,41226),
    (8757838336,435303,1837064),
    (8757838336,791463,139301),
    (33688088,473877,1708576),
    (33688088,111051,557649),
    (8757838336,83415,9285),
    (33688088,37581,414240),
    (33688088,712323,9432),
    (8757838336,131169,131595),
    (33688088,109887,590211),
    (8757838336,797685,528784),
    (8757838336,193899,155968),
    (8757838336,690621,266277),
    (33688088,578103,229700),
    (8757838336,594495,262545),
    (33688088,761391,26705),
    (8757838336,485871,196904)]

  let block3 : List (ℕ × ℕ × ℕ) := [
    (8757838336,60699,21640),
    (33688088,463653,852545),
    (8757838336,432909,1392648),
    (33688088,161199,1574472),
    (33688088,577305,426592),
    (8757838336,781263,545296),
    (33688088,520401,235521),
    (8757838336,99681,4657),
    (33688088,71811,1132804),
    (8757838336,61851,22020),
    (33688088,199407,1189908),
    (8757838336,197025,148483),
    (8757838336,109965,16737),
    (8757838336,95805,16462),
    (8757838336,689649,133133),
    (33688088,752571,9269),
    (8757838336,212001,278673),
    (8757838336,506085,399362),
    (8757838336,575655,296194),
    (8757838336,80223,17434),
    (8757838336,63939,14850),
    (8757838336,399951,1346048),
    (8757838336,766851,1073416),
    (8757838336,310059,575744),
    (33688088,716259,18864),
    (33688088,782145,19780),
    (8757838336,248751,197137),
    (33688088,254397,1085762),
    (8757838336,603513,65836),
    (8757838336,331005,114760)]

  let block4 : List (ℕ × ℕ × ℕ) := [
    (8757838336,435513,1839112),
    (8757838336,716439,33112),
    (33688088,338073,98694),
    (8757838336,716787,262929),
    (8757838336,500409,598036),
    (33688088,200151,1315874),
    (8757838336,107565,1250),
    (33688088,785961,7212),
    (33688088,344967,590424),
    (8757838336,577965,296128),
    (33688088,752955,6201),
    (8757838336,30165,1208),
    (8757838336,443211,827648),
    (8757838336,249579,98580),
    (33688088,167583,1180679),
    (8757838336,660591,1050820),
    (33688088,522009,1662992),
    (8757838336,766179,1067265),
    (8757838336,400653,1377408),
    (8757838336,598989,524844),
    (8757838336,61041,28808),
    (8757838336,570081,1311249),
    (8757838336,631995,536836),
    (33688088,573315,688389),
    (8757838336,170403,44036),
    (33688088,519681,435232),
    (33688088,494289,1261700),
    (8757838336,126513,33504),
    (8757838336,447285,835600),
    (33688088,572199,721072)]

  let block5 : List (ℕ × ℕ × ℕ) := [
    (8757838336,369279,720929),
    (8757838336,800025,147722),
    (8757838336,758241,1054753),
    (33688088,388851,1705218),
    (8757838336,535677,1197057),
    (8757838336,421983,1155074),
    (8757838336,798567,533124),
    (8757838336,199551,39041),
    (8757838336,80013,17449),
    (8757838336,717369,131843),
    (8757838336,432321,1261570),
    (33688088,781047,22280),
    (8757838336,92913,9025),
    (8757838336,365961,458888),
    (8757838336,563907,1573505),
    (8757838336,458865,1638468),
    (33688088,488409,1646736),
    (8757838336,169707,76832),
    (8757838336,648753,546848),
    (33688088,536121,1257488),
    (8757838336,91797,4560),
    (8757838336,503643,331908),
    (33688088,254439,1083585),
    (33688088,107103,295272),
    (33688088,798015,910),
    (33688088,511719,870912),
    (8757838336,288051,1091588),
    (8757838336,640107,273412),
    (8757838336,95817,16534),
    (33688088,774411,26129)]

  let block6 : List (ℕ × ℕ × ℕ) := [
    (8757838336,690531,264211),
    (33688088,584199,229425),
    (33688088,746919,19236),
    (8757838336,315573,352264),
    (8757838336,474315,393304),
    (33688088,584577,360492),
    (33688088,506943,836616),
    (8757838336,499551,561155),
    (33688088,785865,7209),
    (33688088,297627,1099968),
    (8757838336,87681,4280),
    (33688088,785487,13331),
    (33688088,112269,557254),
    (33688088,729435,20615),
    (8757838336,600063,524579),
    (8757838336,560517,1311496),
    (8757838336,109671,16993),
    (8757838336,718791,33050),
    (8757838336,126489,66272),
    (8757838336,74343,5320),
    (33688088,369195,1247235),
    (33688088,340473,590087),
    (8757838336,33105,1302),
    (8757838336,402375,1836048),
    (8757838336,228363,35201),
    (8757838336,331149,213280),
    (8757838336,658947,1056856),
    (8757838336,331143,180512),
    (8757838336,560553,1311504),
    (8757838336,517545,796704)]

  let block7 : List (ℕ × ℕ × ℕ) := [
    (8757838336,82797,10786),
    (33688088,467271,426012),
    (33688088,345831,164680),
    (8757838336,560763,1311392),
    (8757838336,489261,299011),
    (8757838336,714723,524897),
    (8757838336,442023,725056),
    (8757838336,573219,295941),
    (8757838336,484779,589846),
    (33688088,246261,320064),
    (33688088,57555,1132609),
    (8757838336,301749,1138720),
    (8757838336,620949,266388),
    (8757838336,347025,336640),
    (33688088,716271,17768),
    (33688088,263067,1327688),
    (33688088,301749,1123352),
    (8757838336,438447,368642),
    (8757838336,448749,933892),
    (8757838336,555285,1081363),
    (8757838336,465873,1147010),
    (33688088,476733,1385088),
    (33688088,786261,11308),
    (8757838336,607287,66598),
    (8757838336,690327,139313),
    (33688088,107199,393576),
    (8757838336,439707,231488),
    (8757838336,94977,16945),
    (8757838336,248769,164361),
    (8757838336,437541,233488)]

  let block8 : List (ℕ × ℕ × ℕ) := [
    (8757838336,220383,36886),
    (33688088,519699,471056),
    (8757838336,452865,925700),
    (33688088,758241,22787),
    (33688088,781263,20048),
    (8757838336,749367,36160),
    (8757838336,663657,1065736),
    (8757838336,637497,141856),
    (33688088,111399,590040),
    (8757838336,505527,402448),
    (8757838336,88713,4181),
    (8757838336,535131,1582082),
    (8757838336,396495,1705088),
    (33688088,301509,1126448),
    (33688088,340095,655914),
    (8757838336,800661,279074),
    (8757838336,781257,545288),
    (8757838336,537237,1331202),
    (8757838336,210363,140096),
    (33688088,729141,24729),
    (8757838336,312033,578048),
    (33688088,191889,1579268),
    (33688088,305247,616464),
    (8757838336,785193,50181),
    (8757838336,656643,1056818),
    (33688088,800667,748),
    (33688088,200235,1313809),
    (8757838336,432957,1392672),
    (8757838336,109971,16801),
    (33688088,779007,15120)]

  let block9 : List (ℕ × ℕ × ℕ) := [
    (33688088,201117,1182725),
    (8757838336,479607,786626),
    (8757838336,792543,36995),
    (8757838336,660051,1050900),
    (8757838336,650391,550916),
    (8757838336,583809,591881),
    (8757838336,658857,1050122),
    (8757838336,757941,1057825),
    (8757838336,301533,1105936),
    (8757838336,623127,140336),
    (8757838336,444039,921664),
    (33688088,736179,12315),
    (33688088,714015,21258),
    (8757838336,76455,24961),
    (8757838336,329979,344584),
    (33688088,492537,1359944),
    (8757838336,83505,12547),
    (33688088,800373,498),
    (33688088,244203,582152),
    (8757838336,519897,403968),
    (33688088,253809,1090120),
    (8757838336,114285,1549),
    (8757838336,525237,1316096),
    (8757838336,455247,1343506),
    (33688088,782055,21889),
    (33688088,459975,917680),
    (8757838336,767697,1067524),
    (8757838336,559821,1081921),
    (8757838336,316737,184352),
    (8757838336,320895,172068)]

  let block10 : List (ℕ × ℕ × ℕ) := [
    (8757838336,338073,100388),
    (8757838336,458115,1245344),
    (8757838336,198219,90160),
    (8757838336,28437,2627),
    (8757838336,447567,933896),
    (8757838336,427281,1839168),
    (33688088,109005,590473),
    (8757838336,735765,263320),
    (8757838336,535509,1131522),
    (8757838336,225969,49348),
    (8757838336,44535,10000),
    (33688088,537243,1152004),
    (8757838336,713673,524620),
    (33688088,111219,557416),
    (8757838336,572553,335882),
    (8757838336,714939,524690),
    (33688088,76599,1591556),
    (33688088,263919,1196420),
    (33688088,573963,852244),
    (8757838336,25647,2784),
    (8757838336,650427,552962),
    (8757838336,563997,1573636),
    (8757838336,648657,543752),
    (8757838336,695409,266592),
    (8757838336,113739,1306),
    (33688088,301869,1087493),
    (33688088,435303,1446920),
    (8757838336,630735,281344),
    (8757838336,648633,543760),
    (8757838336,533763,1582112)]

  let block11 : List (ℕ × ℕ × ℕ) := [
    (33688088,62343,1591361),
    (8757838336,202953,36920),
    (8757838336,478431,655560),
    (8757838336,179433,52736),
    (8757838336,80565,24617),
    (8757838336,648579,546817),
    (8757838336,782091,548930),
    (33688088,82395,1120304),
    (33688088,503541,1214467),
    (8757838336,83457,9286),
    (33688088,781065,23200),
    (8757838336,381369,689664),
    (8757838336,569157,1114246),
    (8757838336,304839,103432),
    (33688088,729249,18503),
    (8757838336,639333,72712),
    (33688088,797847,909),
    (8757838336,785487,50193),
    (8757838336,757773,1057810),
    (8757838336,516375,661506),
    (8757838336,90369,8610),
    (33688088,575655,622851),
    (8757838336,299109,1123840),
    (33688088,310035,616960),
    (33688088,45531,560320),
    (33688088,728901,24756),
    (8757838336,447225,704520),
    (33688088,578751,852740),
    (8757838336,636483,134276),
    (8757838336,99879,8269)]

  let block12 : List (ℕ × ℕ × ℕ) := [
    (8757838336,388263,1442832),
    (33688088,253797,1122960),
    (33688088,719337,9261),
    (33688088,303189,354432),
    (33688088,250281,300066),
    (8757838336,398175,1705472),
    (33688088,785835,7196),
    (33688088,219453,327881),
    (8757838336,45459,5536),
    (8757838336,579021,606280),
    (33688088,712629,6342),
    (8757838336,663375,1065552),
    (8757838336,179493,153088),
    (8757838336,669945,1049669),
    (8757838336,794937,37058),
    (8757838336,594315,131696),
    (8757838336,523707,1182784),
    (33688088,167415,1115143),
    (33688088,304671,185408),
    (33688088,776391,22050),
    (33688088,109551,787210),
    (8757838336,372045,427012),
    (33688088,779793,7554),
    (33688088,337599,164456),
    (8757838336,75105,18760),
    (8757838336,33141,2147),
    (33688088,774063,19544),
    (8757838336,433167,1458192),
    (8757838336,334797,297488),
    (33688088,800289,497)]

  let block13 : List (ℕ × ℕ × ℕ) := [
    (8757838336,357681,360516),
    (33688088,734037,18755),
    (33688088,262029,1131152),
    (8757838336,170109,39952),
    (33688088,716367,20840),
    (8757838336,654495,287746),
    (8757838336,425307,1706048),
    (8757838336,732567,35137),
    (8757838336,300357,1101828),
    (8757838336,60657,19720),
    (8757838336,623325,267273),
    (8757838336,82161,6410),
    (33688088,571917,819298),
    (8757838336,364377,688644),
    (33688088,583551,360462),
    (8757838336,569199,1179909),
    (33688088,297393,1134976),
    (8757838336,133695,32945),
    (8757838336,513423,804096),
    (33688088,455421,852489),
    (8757838336,108621,16716),
    (8757838336,55155,11332),
    (33688088,800577,881),
    (8757838336,99333,4186),
    (33688088,247119,217472),
    (8757838336,555729,1310748),
    (8757838336,670719,1052976),
    (8757838336,63351,14600),
    (8757838336,643323,144448),
    (33688088,348363,98358)]

  let block14 : List (ℕ × ℕ × ℕ) := [
    (33688088,773589,26788),
    (33688088,306285,812040),
    (8757838336,318213,340480),
    (33688088,504747,930048),
    (33688088,32175,108553),
    (8757838336,170361,46084),
    (33688088,733173,24930),
    (8757838336,620931,266314),
    (8757838336,426705,1613952),
    (8757838336,573225,329731),
    (33688088,460215,819352),
    (8757838336,483591,557082),
    (8757838336,522033,1126408),
    (33688088,339951,557610),
    (33688088,114285,294957),
    (33688088,711315,3665),
    (33688088,790821,350),
    (33688088,486783,1213445),
    (33688088,318717,203777),
    (8757838336,630447,281152),
    (33688088,317457,406530),
    (8757838336,367089,360578),
    (8757838336,658587,1051153),
    (8757838336,741429,35874),
    (33688088,114087,393267),
    (8757838336,63909,13828),
    (8757838336,670323,1049698),
    (33688088,49551,399408),
    (33688088,338775,557354),
    (33688088,775647,26900)]

  let block15 : List (ℕ × ℕ × ℕ) := [
    (33688088,287421,1106440),
    (33688088,307251,609281),
    (8757838336,329253,114820),
    (8757838336,434841,1642497),
    (8757838336,633531,527432),
    (8757838336,330267,344608),
    (8757838336,670635,1050800),
    (8757838336,230673,36998),
    (33688088,757233,28938),
    (8757838336,525723,1188928),
    (8757838336,447315,868360),
    (33688088,57513,1200194),
    (8757838336,64107,14849),
    (33688088,723663,10441),
    (8757838336,670587,1050776),
    (8757838336,220047,36914),
    (33688088,199545,1123337),
    (8757838336,559965,1180420),
    (8757838336,344751,573968),
    (8757838336,186171,77848),
    (8757838336,496701,591424),
    (33688088,340179,590361),
    (8757838336,758235,1053729),
    (8757838336,368271,917516),
    (33688088,307167,676866),
    (8757838336,129093,131717),
    (8757838336,769743,1058306),
    (8757838336,216267,35078),
    (33688088,523335,1624065),
    (33688088,749721,10945)]

  let block16 : List (ℕ × ℕ × ℕ) := [
    (8757838336,575577,329793),
    (8757838336,94107,16549),
    (8757838336,397923,1639936),
    (8757838336,716451,65944),
    (33688088,734919,6187),
    (8757838336,536361,1204240),
    (33688088,106947,328273),
    (8757838336,71661,10309),
    (8757838336,662385,1049928),
    (33688088,752739,9270),
    (33688088,348519,294935),
    (8757838336,583905,591908),
    (8757838336,775785,38017),
    (8757838336,127143,33604),
    (33688088,574677,721444),
    (33688088,572391,622744),
    (8757838336,220419,66595),
    (33688088,465921,458771),
    (8757838336,432831,1261584),
    (33688088,749271,7072),
    (8757838336,65403,21516),
    (8757838336,578103,397632),
    (33688088,746943,18210),
    (8757838336,599979,524435),
    (8757838336,594723,262346),
    (33688088,191775,1578050),
    (33688088,791421,670),
    (8757838336,321021,106516),
    (8757838336,28269,4675),
    (33688088,247143,184640)]

  let block17 : List (ℕ × ℕ × ℕ) := [
    (8757838336,660663,1050177),
    (8757838336,435171,1609736),
    (33688088,762735,26712),
    (33688088,506805,938016),
    (8757838336,793389,264280),
    (33688088,225207,655431),
    (8757838336,76749,21121),
    (8757838336,559239,1179746),
    (8757838336,656133,1050637),
    (33688088,230625,196635),
    (33688088,769791,14362),
    (8757838336,639675,79880),
    (8757838336,454407,1146892),
    (8757838336,558165,1311016),
    (8757838336,569403,1114249),
    (8757838336,383847,361600),
    (33688088,82587,1117208),
    (8757838336,434253,1392641),
    (8757838336,523749,1119296),
    (33688088,727737,20586),
    (8757838336,696831,147784),
    (8757838336,489645,197666),
    (8757838336,131007,32952),
    (33688088,502521,1253396),
    (33688088,288051,1099905),
    (8757838336,397935,1610240),
    (33688088,49953,199686),
    (33688088,402351,1443888),
    (8757838336,26301,1860),
    (8757838336,446949,638992)]

  let block18 : List (ℕ × ℕ × ℕ) := [
    (8757838336,99675,4649),
    (8757838336,785289,151557),
    (8757838336,320571,331816),
    (8757838336,556797,1081358),
    (8757838336,594513,262473),
    (8757838336,309987,610368),
    (8757838336,644883,288832),
    (8757838336,114327,1550),
    (8757838336,321597,102410),
    (8757838336,752907,69136),
    (8757838336,186903,74755),
    (8757838336,357279,229536),
    (8757838336,506019,300033),
    (8757838336,434343,1458180),
    (8757838336,484725,557069),
    (8757838336,643791,88128),
    (33688088,368247,1445908),
    (33688088,32721,307210),
    (8757838336,349377,336160),
    (33688088,574101,819337),
    (8757838336,563901,1573441),
    (8757838336,699825,533028),
    (8757838336,606615,263206),
    (8757838336,782139,549122),
    (33688088,751731,3126),
    (33688088,742143,17706),
    (33688088,363543,1851536),
    (8757838336,320685,297008),
    (8757838336,690615,266275),
    (8757838336,478773,656008)]

  let block19 : List (ℕ × ℕ × ℕ) := [
    (8757838336,76449,24897),
    (33688088,231885,327723),
    (33688088,264015,1097921),
    (8757838336,724635,66597),
    (8757838336,660093,1052836),
    (8757838336,369195,720914),
    (8757838336,439599,233600),
    (33688088,475179,1640708),
    (33688088,301533,1093672),
    (8757838336,478743,655952),
    (8757838336,349665,168480),
    (33688088,245577,312896),
    (8757838336,517257,796680),
    (8757838336,653625,153616),
    (8757838336,364407,721410),
    (8757838336,533505,1579040),
    (33688088,49467,333872),
    (8757838336,180399,40064),
    (8757838336,187119,38946),
    (8757838336,91113,4308),
    (8757838336,489723,165897),
    (33688088,577515,361040),
    (8757838336,25941,2528),
    (33688088,455271,918036),
    (8757838336,640851,79874),
    (8757838336,87705,4216),
    (8757838336,46887,9520),
    (33688088,485469,1378340),
    (8757838336,384015,427264),
    (33688088,223515,655540)]

  let block20 : List (ℕ × ℕ × ℕ) := [
    (33688088,579579,623184),
    (33688088,476523,1450752),
    (8757838336,689979,132122),
    (8757838336,228279,37250),
    (33688088,579381,721568),
    (8757838336,304401,208898),
    (8757838336,82239,5201),
    (8757838336,748335,543264),
    (33688088,475935,1446656),
    (8757838336,180291,72960),
    (8757838336,760125,1057872),
    (8757838336,506001,333825),
    (8757838336,799605,82051),
    (33688088,518871,363528),
    (8757838336,574101,164993),
    (8757838336,446727,737282),
    (8757838336,724335,34857),
    (8757838336,183885,58384),
    (33688088,105087,98691),
    (33688088,712155,9576),
    (33688088,224703,786538),
    (33688088,733257,24785),
    (8757838336,716613,262794),
    (8757838336,446655,638980),
    (8757838336,447237,737296),
    (8757838336,793557,266344),
    (8757838336,657651,1050646),
    (33688088,709203,6932),
    (8757838336,338061,99362),
    (8757838336,637791,268576)]

  let block21 : List (ℕ × ℕ × ℕ) := [
    (33688088,109677,787081),
    (8757838336,499575,657414),
    (33688088,300399,1091601),
    (8757838336,316659,215056),
    (8757838336,648411,546818),
    (8757838336,400233,1443328),
    (8757838336,381999,230656),
    (8757838336,455631,1245202),
    (33688088,153597,1115329),
    (8757838336,537147,1328129),
    (33688088,434691,1452036),
    (8757838336,657597,1049613),
    (8757838336,30495,2571),
    (8757838336,335121,106568),
    (8757838336,642459,273536),
    (8757838336,576495,165056),
    (33688088,45351,596352),
    (8757838336,768525,1053953),
    (8757838336,329031,180289),
    (8757838336,699525,528680),
    (8757838336,734925,66821),
    (33688088,133899,199683),
    (33688088,732567,19017),
    (33688088,774945,19526),
    (33688088,753039,6202),
    (8757838336,615825,528944),
    (8757838336,699051,525393),
    (8757838336,483477,655404),
    (8757838336,467217,1344002),
    (8757838336,47085,5641)]

  let block22 : List (ℕ × ℕ × ℕ) := [
    (8757838336,656007,1052686),
    (8757838336,732489,132482),
    (8757838336,477207,295233),
    (8757838336,773733,71689),
    (8757838336,388599,1246224),
    (8757838336,359451,917584),
    (33688088,359217,1843488),
    (8757838336,109839,16594),
    (8757838336,768693,1051784),
    (33688088,778419,15108),
    (33688088,251151,206896),
    (33688088,113709,196653),
    (8757838336,251595,164116),
    (8757838336,460509,1704096),
    (8757838336,347529,199296),
    (33688088,107175,393648),
    (8757838336,741135,35880),
    (8757838336,613671,263872),
    (8757838336,30375,1574),
    (8757838336,443457,925824),
    (8757838336,792549,69701),
    (8757838336,574107,198721),
    (8757838336,562815,1573640),
    (8757838336,714603,525074),
    (8757838336,533673,1579024),
    (8757838336,47295,3594),
    (8757838336,614973,525445),
    (8757838336,600015,524366),
    (8757838336,670239,1049681),
    (8757838336,615531,532772)]

  let block23 : List (ℕ × ℕ × ℕ) := [
    (8757838336,797847,526984),
    (8757838336,94293,16467),
    (8757838336,555477,1179698),
    (8757838336,516585,600065),
    (8757838336,572727,401425),
    (8757838336,502875,329224),
    (8757838336,580365,802881),
    (8757838336,598947,524828),
    (33688088,748329,18072),
    (8757838336,570165,1311266),
    (8757838336,211413,147589),
    (8757838336,570075,1311241),
    (8757838336,315855,319520),
    (8757838336,791457,139299),
    (8757838336,330021,410120),
    (33688088,396555,1712896),
    (8757838336,645135,290880),
    (8757838336,798555,533058),
    (8757838336,562533,1573456),
    (8757838336,193935,156032),
    (8757838336,774957,75782),
    (8757838336,752937,38408),
    (8757838336,606549,266261),
    (8757838336,750177,272000),
    (8757838336,762741,1073312),
    (8757838336,248541,327976),
    (8757838336,630489,283200),
    (33688088,339939,590388),
    (8757838336,458103,1212512),
    (8757838336,557199,1179782)]

  let block24 : List (ℕ × ℕ × ℕ) := [
    (8757838336,90189,2672),
    (8757838336,217149,35352),
    (8757838336,71511,12422),
    (8757838336,32769,1330),
    (8757838336,400239,1444352),
    (8757838336,424671,1345600),
    (8757838336,182343,80128),
    (8757838336,496341,788672),
    (8757838336,569499,1114276),
    (8757838336,62337,25857),
    (8757838336,212289,278676),
    (8757838336,766641,1073288),
    (8757838336,426783,1646848),
    (8757838336,778191,71872),
    (8757838336,212337,82456),
    (8757838336,516603,566273),
    (33688088,480117,1622145),
    (8757838336,381975,231680),
    (8757838336,637491,140832),
    (8757838336,422193,1220609),
    (8757838336,669987,1049670),
    (8757838336,526077,1197184),
    (8757838336,614523,134016),
    (8757838336,569793,1114288),
    (33688088,107535,196933),
    (33688088,774261,27172),
    (8757838336,494871,657600),
    (8757838336,606297,133176),
    (8757838336,197049,86022),
    (8757838336,639225,138256)]

  let block25 : List (ℕ × ℕ × ℕ) := [
    (8757838336,81411,18454),
    (8757838336,297417,1106048),
    (8757838336,592335,262229),
    (33688088,536145,1224712),
    (33688088,318657,105474),
    (8757838336,750393,273152),
    (8757838336,480117,656001),
    (33688088,74271,1185088),
    (33688088,368835,1450004),
    (8757838336,799653,82054),
    (8757838336,670923,1057297),
    (8757838336,299187,1190400),
    (33688088,45363,562496),
    (8757838336,486789,327811),
    (8757838336,133359,33308),
    (33688088,750177,10080),
    (8757838336,128613,33448),
    (8757838336,455415,1343521),
    (8757838336,569733,1081432),
    (8757838336,774237,272394),
    (8757838336,106905,8804),
    (8757838336,129285,33413),
    (8757838336,94173,16654),
    (8757838336,663159,1065376),
    (8757838336,357009,360544),
    (8757838336,475023,295043),
    (8757838336,799641,49222),
    (8757838336,645141,290944),
    (8757838336,670341,1050788),
    (8757838336,210567,74624)]

  let block26 : List (ℕ × ℕ × ℕ) := [
    (33688088,300333,1126436),
    (8757838336,774405,274441),
    (8757838336,603891,131633),
    (8757838336,210975,35520),
    (8757838336,558369,1310896),
    (8757838336,364869,852225),
    (8757838336,777261,75841),
    (33688088,749295,5984),
    (8757838336,126891,33232),
    (8757838336,761391,1067076),
    (8757838336,793725,73809),
    (8757838336,513171,803968),
    (8757838336,329595,344196),
    (8757838336,556809,1114134),
    (8757838336,716367,131496),
    (8757838336,47151,6690),
    (8757838336,599181,524841),
    (33688088,297465,1197376),
    (8757838336,366417,360962),
    (8757838336,94149,16662),
    (8757838336,477273,393602),
    (33688088,303063,422144),
    (8757838336,796113,41160),
    (8757838336,653199,88066),
    (8757838336,297129,1198592),
    (8757838336,730179,525508),
    (8757838336,533751,1583112),
    (8757838336,517539,795680),
    (8757838336,712251,131440),
    (8757838336,439251,462849)]

  let block27 : List (ℕ × ℕ × ℕ) := [
    (8757838336,583605,659461),
    (8757838336,70947,12376),
    (33688088,251259,176168),
    (8757838336,500481,787480),
    (8757838336,317115,170240),
    (8757838336,30081,1336),
    (8757838336,561543,1081672),
    (8757838336,639591,145416),
    (8757838336,184095,58400),
    (8757838336,447033,704544),
    (8757838336,714891,524498),
    (8757838336,334965,299552),
    (8757838336,437565,233480),
    (8757838336,777387,143426),
    (8757838336,734919,35075),
    (8757838336,616815,528458),
    (8757838336,212361,49688),
    (8757838336,513141,804928),
    (8757838336,182331,46336),
    (33688088,798021,854),
    (8757838336,577515,401984),
    (8757838336,664743,1065537),
    (8757838336,734121,37442),
    (8757838336,525273,1317120),
    (8757838336,614967,526403),
    (33688088,576609,459396),
    (8757838336,695283,264400),
    (8757838336,111609,8866),
    (8757838336,516405,660484),
    (8757838336,690243,73778)]

  let block28 : List (ℕ × ℕ × ℕ) := [
    (8757838336,780459,542978),
    (8757838336,795957,266848),
    (8757838336,592143,262421),
    (8757838336,109005,17036),
    (8757838336,496629,788864),
    (8757838336,381117,624128),
    (8757838336,559929,1180418),
    (8757838336,620697,133680),
    (8757838336,620847,264265),
    (8757838336,573273,329734),
    (8757838336,244455,557472),
    (8757838336,556755,1081357),
    (8757838336,479823,786817),
    (8757838336,746943,541956),
    (8757838336,49911,5396),
    (8757838336,656349,1052716),
    (8757838336,112317,4867),
    (8757838336,213363,81993),
    (8757838336,479991,590594),
    (8757838336,56853,25760),
    (8757838336,200559,45576),
    (8757838336,778107,137536),
    (8757838336,432273,1163266),
    (8757838336,297963,1087744),
    (8757838336,363183,622856),
    (8757838336,558033,1114644),
    (8757838336,366435,426500),
    (8757838336,192411,51520),
    (8757838336,660351,1051009),
    (8757838336,663123,1065312)]

  let block29 : List (ℕ × ℕ × ℕ) := [
    (8757838336,516519,560130),
    (8757838336,251343,98480),
    (8757838336,496425,790848),
    (8757838336,105177,2149),
    (8757838336,670917,1057289),
    (8757838336,92679,8900),
    (8757838336,446973,638984),
    (8757838336,56883,26720),
    (8757838336,434289,1359874),
    (8757838336,483771,786482),
    (8757838336,194397,86656),
    (8757838336,129579,33169),
    (8757838336,696501,147841),
    (8757838336,95769,16531),
    (8757838336,369273,688161),
    (8757838336,620991,264484),
    (8757838336,182163,44160),
    (8757838336,536013,1197064),
    (8757838336,533331,1579009),
    (8757838336,653277,152577),
    (8757838336,321567,165924),
    (8757838336,714555,524882),
    (8757838336,88119,8331),
    (8757838336,790791,133164),
    (8757838336,484767,557070),
    (8757838336,229911,132674),
    (8757838336,624093,70692),
    (8757838336,451599,724993),
    (8757838336,316743,217120),
    (8757838336,463995,1638672)]

  let rows : List (ℕ × ℕ × ℕ) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29

  let forbidden := rows.map (fun r => r.2.2)
  have valid : rows.all rowOK = true := by decide +kernel
  obtain ⟨m,hm,avoid⟩ := covers_spec 21 11 z forbidden bound size (by decide +kernel)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  exact ⟨r, List.all_eq_true.mp valid r hr, avoid⟩

end SmallCover.Seven

open Finset SimpleGraph
namespace SmallCover.Seven
theorem seven_sparse (G : SimpleGraph (Fin 7)) (gc : G.Connected) (size : G.edgeSet.ncard=11) :
    ∃ m ∈ ([8757838336,33688088] : List ℕ), ∃ e : Fin 7 ↪ Fin 7,
      ∀ i j, G.Adj i j → m.testBit ((min (e i) (e j)).val*7+(max (e i) (e j)).val)=false := by
  obtain ⟨z,bound,bits,count⟩ := encoding_spec G
  let addr (i j : ℕ) := j.choose 2+i
  let digit (p : ℕ) (i : Fin 7) : Fin 7 :=
    ⟨p / 7^i.val % 7, Nat.mod_lt _ (by decide)⟩

  let templateIndex (i j : Fin 7) := (min i j).val * 7 + (max i j).val

  let rowOK (r : ℕ × ℕ × ℕ) : Bool :=
    let (t,p,d) := r
    if t=0 then
      decide ((∃ i : Fin 7, p.testBit i=false) ∧ (∃ j : Fin 7, p.testBit j=true) ∧
        ∀ i j : Fin 7, i<j → p.testBit i ≠ p.testBit j → d.testBit (addr i j)=true)
    else
      decide ((t=8757838336 ∨ t=33688088) ∧
        (∀ i j : Fin 7, i<j → digit p i ≠ digit p j) ∧
        ∀ i j : Fin 7, i<j → t.testBit (templateIndex (digit p i) (digit p j))=true →
          d.testBit (addr i j)=true)
  obtain ⟨r,valid,avoid⟩ := certified_rows z bound (count ▸ size)
  change rowOK r = true at valid
  have rank_bound {i j : Fin 7} (h : i < j) : addr i j < 21 := by
    apply Nat.lt_of_lt_of_le _ (Nat.choose_le_choose 2 j.isLt)
    change j.val.choose 2+i.val < (j.val+1).choose 2
    rw [Nat.choose_succ_succ' j.val 1,Nat.choose_one_right]
    change j.val.choose 2 + i.val < j.val + j.val.choose 2
    omega
  obtain ⟨t,p,d⟩ := r
  have absent {i j : Fin 7} (hij : i<j) (hG : G.Adj i j) :
      d.testBit (addr i j) = false :=
    avoid _ (rank_bound hij)
      ((bits i j hij).mpr hG)
  by_cases cut : t=0
  · simp only [rowOK,cut,if_true,decide_eq_true_eq] at valid
    obtain ⟨h0,h1,hmask⟩ := valid
    obtain ⟨i,j,hG,hne⟩ := seven_connected_cut gc (fun k : Fin 7 => p.testBit k) h0 h1
    exfalso
    rcases lt_or_gt_of_ne hG.ne with lt|gt
    · have := hmask i j lt hne
      simp [absent lt hG] at this
    · have := hmask j i gt (Ne.symm hne)
      simp [absent gt hG.symm] at this
  · simp only [rowOK,cut,if_false,decide_eq_true_eq] at valid
    obtain ⟨ht,hinj,hm⟩ := valid
    let e : Fin 7 ↪ Fin 7 := ⟨digit p, by
      intro i j eq
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact hinj i j lt eq
      · exact hinj j i gt eq.symm⟩
    refine ⟨t, by simpa using ht, e, ?_⟩
    have forward {i j : Fin 7} (lt : i<j) (hG : G.Adj i j) :
        t.testBit (templateIndex (e i) (e j)) = false := by
      cases bit : t.testBit (templateIndex (e i) (e j)) with
      | false => rfl
      | true =>
        have h := hm i j lt bit
        simp [absent lt hG] at h
    intro i j hG
    rcases lt_or_gt_of_ne hG.ne with lt|gt
    · exact forward lt hG
    · simpa only [templateIndex,min_comm (e j) (e i),max_comm (e j) (e i)] using
        forward gt hG.symm
end SmallCover.Seven

namespace SmallEight

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem eight_certificate (k : Fin 8) :
    let addr (i j : ℕ) := j.choose 2 + i
    let digit (p : ℕ) (i : Fin 8) : Fin 8 := ⟨p / 8 ^ i.val % 8, Nat.mod_lt _ (by decide)⟩

    let templateIndex (i j : Fin 8) := (min i j).val * 8 + (max i j).val

    let forbidden (k d : ℕ) (i j : Fin 8) : Bool :=
      if j.val=7 then decide (k ≤ i.val) else d.testBit (addr i j)

    let rowOK (k : ℕ) (r : ℕ × ℕ × ℕ) : Bool :=
      let (t,p,d) := r
      if t=0 then
        decide ((∃ i : Fin 8, p.testBit i=false) ∧ (∃ j : Fin 8, p.testBit j=true) ∧
          ∀ i j : Fin 8, i<j → p.testBit i ≠ p.testBit j → forbidden k d i j=true)
      else
        decide ((t=36169948434793600 ∨ t=70781333153792) ∧
          (∀ i j : Fin 8, i<j → digit p i ≠ digit p j) ∧
          ∀ i j : Fin 8, i<j → t.testBit (templateIndex (digit p i) (digit p j))=true →
            forbidden k d i j=true)
    let join (width a b : ℕ) := a % 2^width ||| (b <<< width)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2^u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q=0 then 1 else 0) (fun u rec q =>
      join (2^u) (rec q) (if q=0 then 0 else rec (q-1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK k) = true ∧
      exactSize 21 (11-k.val) &&&
        (rs.map (fun r => r.2.2)).foldr (fun m rest => free 21 m ||| rest) 0 =
          exactSize 21 (11-k.val) := by
  intro addr digit templateIndex forbidden rowOK join free exactSize
  fin_cases k
  · let rs : List (ℕ × ℕ × ℕ) := [
    (0,127,0)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) := [
    (70781333153792,12380179,1561), (70781333153792,9429329,98566), (36169948434793600,13301848,157760), (70781333153792,9042544,1314864), (70781333153792,11063024,659840), (70781333153792,9425969,295616), (36169948434793600,15407427,533538), (36169948434793600,15938601,1130632), (70781333153792,10908051,39937), (70781333153792,11474400,854032), (70781333153792,12527816,8996), (36169948434793600,15926617,1181708), (36169948434793600,13136669,278595), (36169948434793600,15754347,589921), (70781333153792,10347176,12436), (36169948434793600,14765387,2826), (36169948434793600,15420097,53792), (36169948434793600,14500185,394500), (36169948434793600,14435533,1081426), (36169948434793600,13825553,1073409), (36169948434793600,13354509,70728), (70781333153792,9167081,196739), (70781333153792,9954945,688168), (70781333153792,11606000,1384960)] ++ [
    (70781333153792,10429160,2480), (36169948434793600,13719097,525956), (36169948434793600,14753123,16414), (70781333153792,9809345,836608), (70781333153792,10193561,262189), (70781333153792,10907288,88068), (36169948434793600,16321305,197680), (36169948434793600,16419025,405505), (70781333153792,9219056,1581584), (36169948434793600,15264515,1048936), (70781333153792,10908723,44040), (70781333153792,9924761,1212421), (70781333153792,9125697,659522), (36169948434793600,14894187,17569), (36169948434793600,13267688,264388), (70781333153792,9415721,557201), (36169948434793600,13162968,1049474), (70781333153792,9395841,180544), (36169948434793600,14895769,18962), (70781333153792,10057257,75785), (36169948434793600,14054929,1835265), (70781333153792,8968120,811264), (36169948434793600,14428393,1114196), (70781333153792,11764851,360458)] ++ [
    (70781333153792,10342577,5568), (36169948434793600,15419971,149000), (70781333153792,11140360,1185824), (36169948434793600,13721176,529032), (70781333153792,8891120,394000), (36169948434793600,13825665,1073282), (36169948434793600,13253576,74274), (36169948434793600,14506184,559872), (36169948434793600,14887019,9489), (70781333153792,12390707,5190), (70781333153792,12527627,8777), (36169948434793600,13291201,61456), (70781333153792,10973347,34823), (36169948434793600,15933995,1115649), (36169948434793600,12724173,132234), (70781333153792,9133656,606468), (70781333153792,10909360,276512), (70781333153792,9042481,1311768), (36169948434793600,13825112,1067104), (70781333153792,9827377,369664), (36169948434793600,15851857,675841), (70781333153792,11136608,1120384), (36169948434793600,15935297,1187936), (36169948434793600,15224041,33444)] ++ [
    (70781333153792,9954392,917524), (36169948434793600,13741672,67864), (70781333153792,9383745,561410), (36169948434793600,12744333,525388), (36169948434793600,14894313,20620), (70781333153792,10421481,2099), (36169948434793600,15418179,279810), (70781333153792,11476640,722948), (70781333153792,9425297,98752), (36169948434793600,13711992,266769), (70781333153792,11331768,1442336), (70781333153792,9164337,786632), (36169948434793600,16425731,169472), (36169948434793600,12677917,532547), (70781333153792,10833368,84608), (70781333153792,10874640,1054980), (70781333153792,11640496,1265664), (70781333153792,10042312,286864), (70781333153792,9906113,1606152), (70781333153792,12121312,69684), (70781333153792,10235113,403), (36169948434793600,13727560,133472), (70781333153792,9925832,1376292), (70781333153792,9272193,1089576)] ++ [
    (36169948434793600,14038472,1703954), (70781333153792,11148851,1084480), (36169948434793600,13253240,139793), (70781333153792,9140033,397322), (70781333153792,10412752,26660), (36169948434793600,15401827,265222), (70781333153792,10238641,376), (70781333153792,10343473,9920), (36169948434793600,13702717,49165), (36169948434793600,16433305,608258), (36169948434793600,15946777,1575048), (70781333153792,10048248,545312), (36169948434793600,13709437,36945), (70781333153792,9428104,197504), (70781333153792,12455051,13315), (70781333153792,11246851,163938), (70781333153792,12403083,17729), (36169948434793600,13905689,467008), (70781333153792,10324657,5176), (70781333153792,9269617,1085446), (70781333153792,9157960,655524), (36169948434793600,13874497,137480), (70781333153792,11596179,230401), (36169948434793600,13662929,279073)] ++ [
    (36169948434793600,13240297,35092), (70781333153792,11408824,1847296), (70781333153792,11777136,852736), (36169948434793600,13709801,66724), (70781333153792,10865848,1069824), (36169948434793600,14550221,558098), (36169948434793600,13239037,263299), (36169948434793600,12744529,528673), (70781333153792,10422993,8222), (70781333153792,11662728,1452032), (70781333153792,10962371,49736), (36169948434793600,12655069,147467), (70781333153792,12198872,1067152), (36169948434793600,14592193,1126464), (36169948434793600,14562345,198792), (36169948434793600,12738201,279170), (70781333153792,10212377,524881), (36169948434793600,15423681,45824), (36169948434793600,16324931,311330), (36169948434793600,13726041,132868), (70781333153792,9395729,114880), (36169948434793600,12668509,266313), (70781333153792,8891624,197008), (36169948434793600,13733545,68114)] ++ [
    (36169948434793600,13733713,135713), (36169948434793600,13170920,1048788), (36169948434793600,13655705,533122), (36169948434793600,12724985,73840), (70781333153792,12111491,525634), (70781333153792,11739896,1704224), (70781333153792,10301865,18501), (70781333153792,9926161,1146904), (36169948434793600,13353816,267524), (70781333153792,9383465,559233), (70781333153792,10203305,65861), (36169948434793600,16425227,169088), (36169948434793600,13343512,533552), (70781333153792,12219459,1057802), (36169948434793600,15256619,1049225), (70781333153792,9942065,361024), (70781333153792,11003139,33066), (36169948434793600,14139601,1712129), (70781333153792,12429424,29200), (36169948434793600,14485709,559114), (36169948434793600,14435421,1081441), (36169948434793600,13653465,528776), (36169948434793600,16337601,656928), (70781333153792,12534480,16804)] ++ [
    (36169948434793600,14894425,18700), (36169948434793600,14037177,1638418), (36169948434793600,13965560,475137), (70781333153792,9084152,1204480), (70781333153792,10974880,264244), (70781333153792,11241867,294953), (36169948434793600,13979161,853024), (36169948434793600,13727301,37064), (70781333153792,10155201,1057826), (36169948434793600,12671225,67456), (70781333153792,9934736,721424), (70781333153792,8845200,1316880), (36169948434793600,14559769,401488), (36169948434793600,12822873,1052772), (70781333153792,10280144,21124), (36169948434793600,13239933,132233), (36169948434793600,13291033,59424), (36169948434793600,12654845,81931), (36169948434793600,13353501,267329), (70781333153792,11333392,1245444), (70781333153792,9131969,802888), (70781333153792,10833347,50752), (70781333153792,10282216,6320), (70781333153792,10910928,145412)] ++ [
    (70781333153792,10199385,131459), (70781333153792,10442369,16744), (70781333153792,9125480,592132), (70781333153792,12452531,7178), (70781333153792,10197712,262932), (70781333153792,9415784,655508), (70781333153792,10413585,19480), (70781333153792,11069240,401696), (70781333153792,11771011,426050), (70781333153792,10857784,1069344), (70781333153792,11658696,1845248), (70781333153792,10841635,35969), (36169948434793600,12666829,133194), (36169948434793600,13861981,50209), (70781333153792,10006248,72064), (36169948434793600,14895755,17932), (70781333153792,9762704,1253392), (70781333153792,11595395,689154), (70781333153792,12445832,14880), (70781333153792,12132099,136258), (36169948434793600,13250937,37140), (36169948434793600,14428365,1081482), (70781333153792,9407825,98342), (70781333153792,9346232,684032)] ++ [
    (70781333153792,11414984,1662976), (70781333153792,11245955,295016), (70781333153792,9794288,1380384), (70781333153792,11331040,1376400), (70781333153792,9931929,425989), (36169948434793600,13267485,263489), (70781333153792,11644360,1853440), (36169948434793600,14894929,24865), (70781333153792,10333064,18992), (36169948434793600,14054600,1704016), (36169948434793600,14034489,1376324), (36169948434793600,12679261,528457), (36169948434793600,16263961,196720), (70781333153792,12393731,5218), (70781333153792,12174792,551424), (70781333153792,9907912,1638660), (70781333153792,10201793,262922), (70781333153792,10993843,33218), (36169948434793600,13355608,140816), (36169948434793600,13807192,1059080), (36169948434793600,13725789,37441), (70781333153792,11766867,360451), (36169948434793600,14885731,3590), (36169948434793600,16404689,1196289)] ++ [
    (36169948434793600,15362627,155720), (70781333153792,12519563,8235), (70781333153792,11629107,1147912), (36169948434793600,13751752,540946), (70781333153792,12153568,71716), (70781333153792,10025680,274452), (36169948434793600,12667641,67120), (70781333153792,9825872,727040), (70781333153792,12533843,16579), (36169948434793600,12724201,133204), (36169948434793600,13251525,263238), (70781333153792,10840536,76304), (70781333153792,10272080,20644), (36169948434793600,13911513,725000), (70781333153792,11147192,1323520), (70781333153792,9166024,656004), (70781333153792,11631683,1344514), (36169948434793600,16427033,337984), (70781333153792,11003664,262452), (70781333153792,9937816,917648), (70781333153792,10844547,42024), (70781333153792,9748368,1261696), (70781333153792,10296216,10912), (70781333153792,12130552,274720)] ++ [
    (36169948434793600,13717753,525712), (36169948434793600,12743773,525409), (70781333153792,11170355,1084424), (70781333153792,9115624,330368), (70781333153792,9140761,335881), (70781333153792,12424608,26644), (70781333153792,12142200,549408), (70781333153792,9139753,329737), (70781333153792,10234609,794), (70781333153792,11069688,397856), (70781333153792,10071873,148738), (36169948434793600,13124573,266307), (36169948434793600,15422211,267584), (36169948434793600,14428505,1179748), (70781333153792,9117528,201088), (70781333153792,10137288,1067268), (36169948434793600,12722941,67075), (70781333153792,9264689,1097920), (70781333153792,12141507,541768), (70781333153792,12465544,29312), (70781333153792,9270184,1312788), (70781333153792,9425584,394112), (70781333153792,12379171,1177), (36169948434793600,12666745,66852)] ++ [
    (70781333153792,11626104,1843232), (70781333153792,9427985,99008), (70781333153792,11597712,466960), (70781333153792,10895024,547072), (36169948434793600,13259736,278914), (70781333153792,9380840,788624), (70781333153792,11166456,1200160), (70781333153792,11214371,100417), (70781333153792,9425073,164288), (70781333153792,9133593,606273), (36169948434793600,13646801,266785), (36169948434793600,13871704,271632)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) := [
    (70781333153792,9428104,197504), (70781333153792,9131969,802888), (70781333153792,10155201,1057826), (36169948434793600,13240297,35092), (36169948434793600,16419025,405505), (36169948434793600,16392537,1118276), (70781333153792,10333064,18992), (70781333153792,11595395,689154), (36169948434793600,15946777,1575048), (36169948434793600,12744529,528673), (70781333153792,10840515,42504), (36169948434793600,15421987,265408), (36169948434793600,14753123,16414), (36169948434793600,13825553,1073409), (36169948434793600,16263961,196720), (36169948434793600,15231321,33444), (36169948434793600,16418969,337922), (70781333153792,10956547,37186), (70781333153792,9082808,1331712), (70781333153792,9133768,671876), (36169948434793600,13240269,66826), (70781333153792,12457368,14480), (36169948434793600,15926617,1181708), (36169948434793600,15755929,786578)] ++ [
    (70781333153792,9035201,1574464), (70781333153792,10091137,267304), (70781333153792,9781121,1228864), (36169948434793600,12745425,533025), (70781333153792,10201800,262932), (70781333153792,9825928,727040), (36169948434793600,13709801,66724), (70781333153792,11069240,401696), (36169948434793600,13727301,37064), (36169948434793600,16404633,1130626), (36169948434793600,14765387,2826), (36169948434793600,13643497,73812), (70781333153792,9809345,836608), (36169948434793600,16385355,1085458), (36169948434793600,14557928,100868), (36169948434793600,13254213,132184), (36169948434793600,14054929,1835265), (70781333153792,10304385,24680), (36169948434793600,13733713,135713), (70781333153792,10071873,148738), (70781333153792,9272193,1089576), (36169948434793600,14899409,13057), (70781333153792,10833816,84352), (36169948434793600,13251525,263238)] ++ [
    (70781333153792,9268168,1122832), (36169948434793600,14773017,1456), (70781333153792,9166017,655938), (36169948434793600,13291201,61456), (36169948434793600,14036680,1441928), (36169948434793600,14562373,99424), (36169948434793600,14895755,17932), (36169948434793600,13643469,41098), (70781333153792,9925832,1376292), (70781333153792,12132120,137348), (36169948434793600,14571137,606722), (36169948434793600,13170920,1048788), (70781333153792,10155656,1054768), (36169948434793600,14139601,1712129), (70781333153792,9954945,688168), (70781333153792,11069912,330256), (36169948434793600,14562625,200968), (70781333153792,11408824,1847296), (36169948434793600,14885731,3590), (70781333153792,12294275,262250), (36169948434793600,16434201,608264), (70781333153792,10042312,286864), (36169948434793600,16425227,169088), (70781333153792,10304833,20578)] ++ [
    (36169948434793600,14506184,559872), (70781333153792,12365080,2468), (70781333153792,11256728,590224), (36169948434793600,13662929,279073), (36169948434793600,14550669,558092), (70781333153792,11771011,426050), (36169948434793600,16321305,197680), (36169948434793600,13751752,540946), (36169948434793600,13710312,73862), (36169948434793600,13354509,70728), (36169948434793600,13871809,272480), (36169948434793600,13727560,133472), (36169948434793600,13246184,526364), (70781333153792,10907288,88068), (70781333153792,10833347,50752), (70781333153792,9401665,299042), (36169948434793600,12724173,132234), (70781333153792,9906113,1606152), (36169948434793600,16427019,304256), (70781333153792,12137272,152320), (36169948434793600,14435533,1081426), (36169948434793600,13805512,1060994), (36169948434793600,13267688,264388), (70781333153792,11631683,1344514)] ++ [
    (36169948434793600,12724201,133204), (70781333153792,8968120,811264), (36169948434793600,16404689,1196289), (36169948434793600,14500549,106562), (36169948434793600,14895769,18962), (36169948434793600,13661417,82060), (70781333153792,10083969,529728), (70781333153792,11629464,1247248), (36169948434793600,14894425,18700), (70781333153792,11258968,590468), (36169948434793600,15851857,675841), (70781333153792,9116408,402176), (36169948434793600,14898275,3296), (70781333153792,10907267,54274), (70781333153792,9140936,401428), (70781333153792,11003160,65844), (70781333153792,12195267,1057864), (70781333153792,11062744,592512), (36169948434793600,13741672,67864), (36169948434793600,14599368,1101840), (36169948434793600,13759816,135504), (36169948434793600,12666857,132244), (70781333153792,10962371,49736), (70781333153792,9907912,1638660)] ++ [
    (36169948434793600,14550221,558098), (70781333153792,12371331,1864), (36169948434793600,14562345,198792), (70781333153792,10155208,1058852), (36169948434793600,14038472,1703954), (36169948434793600,16275609,328322), (36169948434793600,13353704,265348), (36169948434793600,13268521,35216), (70781333153792,9344440,815104), (70781333153792,11245955,295016), (70781333153792,11074840,198692), (70781333153792,11003139,33066), (70781333153792,9092552,1583232), (70781333153792,12305475,524874), (36169948434793600,16427033,337984), (36169948434793600,13646801,266785), (36169948434793600,12729297,139809), (36169948434793600,15421539,134336), (70781333153792,11760728,1376276), (70781333153792,10057544,143380), (36169948434793600,13359304,83712), (36169948434793600,13712937,66736), (36169948434793600,13805505,1060932), (70781333153792,10964611,49474)] ++ [
    (70781333153792,10312904,21124), (70781333153792,12197507,1053762), (70781333153792,9938817,688648), (36169948434793600,13759529,67976), (70781333153792,11331768,1442336), (70781333153792,10856888,1073696), (36169948434793600,16433305,608258), (70781333153792,9140929,401418), (36169948434793600,12744333,525388), (70781333153792,9395841,180544), (36169948434793600,13160168,1048732), (36169948434793600,16406033,1327617), (36169948434793600,16418059,168976), (36169948434793600,15403801,38960), (70781333153792,10058433,274442), (70781333153792,10857784,1069344), (36169948434793600,13882561,542984), (70781333153792,12130552,274720), (70781333153792,12198872,1067152), (70781333153792,9157953,655458), (70781333153792,9370760,210944), (36169948434793600,13758605,34372), (36169948434793600,13758633,68226), (70781333153792,9140033,397322)] ++ [
    (70781333153792,12393731,5218), (36169948434793600,15421707,70976), (70781333153792,9401672,331812), (70781333153792,9043265,1180706), (36169948434793600,14054600,1704016), (70781333153792,10043208,151684), (70781333153792,10048248,545312), (70781333153792,10995096,66448), (70781333153792,11219768,660224), (36169948434793600,13809089,1069068), (36169948434793600,14435561,1114252), (36169948434793600,12727757,132178), (70781333153792,10833368,84608), (70781333153792,10844547,42024), (70781333153792,11474232,921632), (70781333153792,11626104,1843232), (36169948434793600,13645261,36946), (70781333153792,9039688,1181956), (70781333153792,12527704,8852), (36169948434793600,12743913,526476), (70781333153792,9415560,590384), (70781333153792,9265032,1130880), (70781333153792,10137281,1066242), (70781333153792,11256707,557384)] ++ [
    (70781333153792,10304392,24752), (70781333153792,8840888,1331232), (70781333153792,11607288,1446144), (70781333153792,9368968,342016), (36169948434793600,15231587,131288)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) := [
    (70781333153792,9131969,802888), (36169948434793600,16321305,197680), (36169948434793600,14899409,13057), (36169948434793600,15945881,1575042), (36169948434793600,16386699,1089548), (36169948434793600,16339211,166208), (36169948434793600,16275609,328322), (36169948434793600,15928017,1314849), (70781333153792,10905048,92176), (36169948434793600,14895755,17932), (36169948434793600,14772835,4312), (70781333153792,11223800,672032), (70781333153792,9035201,1574464), (36169948434793600,16425227,169088), (36169948434793600,15231769,33200), (36169948434793600,13761160,270916), (36169948434793600,16418073,202760), (36169948434793600,14599697,1204225), (36169948434793600,16425059,101632), (36169948434793600,14895769,18962), (36169948434793600,15231755,65896), (70781333153792,9364929,320512), (36169948434793600,14898275,3296), (36169948434793600,14054929,1835265)] ++ [
    (36169948434793600,16272025,590354), (70781333153792,9823352,929792), (36169948434793600,14887523,3352), (36169948434793600,16404633,1130626), (36169948434793600,14550669,558092), (36169948434793600,13882897,545281), (36169948434793600,15403801,38960), (70781333153792,9909368,1442560), (36169948434793600,15755929,786578), (36169948434793600,14898443,5456), (36169948434793600,16263947,164008), (36169948434793600,16418969,337922), (70781333153792,11062744,592512), (70781333153792,12195064,1061152), (70781333153792,9264577,1098304), (36169948434793600,13733713,135713), (36169948434793600,15927947,1311756), (36169948434793600,14838481,24865), (36169948434793600,13873293,42052), (36169948434793600,16433305,608258), (36169948434793600,15231587,131288), (36169948434793600,16321123,102424), (36169948434793600,16339043,102592), (36169948434793600,16386769,1187873)] ++ [
    (70781333153792,9103304,1329168), (36169948434793600,16339225,198016), (36169948434793600,14898457,6536), (36169948434793600,16275595,295492), (70781333153792,12195267,1057864), (36169948434793600,14838425,24722), (36169948434793600,13875841,272898), (70781333153792,10955224,74384), (36169948434793600,13862737,151585), (36169948434793600,15755985,786721), (36169948434793600,14571025,672257), (36169948434793600,15945937,1577217), (36169948434793600,13741609,67696), (36169948434793600,14887691,5288), (70781333153792,10890488,160000), (36169948434793600,13354565,134216), (36169948434793600,16425241,202816), (36169948434793600,13825672,1073220), (70781333153792,9809345,836608), (36169948434793600,16263779,98584), (36169948434793600,13647501,41036), (70781333153792,9906113,1606152), (70781333153792,12195288,1058960), (36169948434793600,16404689,1196289)] ++ [
    (36169948434793600,13354509,70728), (70781333153792,10955000,140064), (36169948434793600,10134075,101892), (36169948434793600,13759816,135504), (36169948434793600,10349185,876546), (70781333153792,5161968,813184), (36169948434793600,14141057,1837058), (36169948434793600,14436009,1114258), (70781333153792,5036528,1327760), (36169948434793600,10442369,1647106), (70781333153792,4638704,1329792), (36169948434793600,9116219,527388), (36169948434793600,16418059,168976), (36169948434793600,13354824,70944), (70781333153792,12109272,526992), (70781333153792,9393272,410368), (36169948434793600,16263961,196720), (70781333153792,10840515,42504), (36169948434793600,12730025,264338), (36169948434793600,10048248,205185), (70781333153792,5032944,1581712), (36169948434793600,14562373,99424), (36169948434793600,16433361,675841), (36169948434793600,13753992,541196)] ++ [
    (36169948434793600,12744333,525388), (70781333153792,9268168,1122832), (36169948434793600,16321291,165928), (36169948434793600,14773003,2408), (36169948434793600,13758633,68226), (70781333153792,5151216,813072), (70781333153792,5133240,1331968), (70781333153792,11739896,1704224), (36169948434793600,14599816,1105924), (36169948434793600,15421721,39296), (36169948434793600,10435089,1458689), (36169948434793600,15421539,134336), (36169948434793600,12729997,263244), (70781333153792,5032902,1581640), (70781333153792,5036472,1327904), (70781333153792,10042312,286864), (36169948434793600,13759557,34016), (36169948434793600,13741672,67864), (70781333153792,10840312,143904), (36169948434793600,13713217,132400), (36169948434793600,14040593,1835041), (36169948434793600,13874245,35936), (70781333153792,11736515,1343560), (70781333153792,12198648,1069344)] ++ [
    (70781333153792,5419974,1615360), (70781333153792,5556166,1614400), (70781333153792,10833368,84608), (36169948434793600,13874497,137480), (36169948434793600,13811329,1073170), (36169948434793600,14563969,336386), (36169948434793600,13870696,68880), (70781333153792,12101880,267040)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) := [
    (36169948434793600,13874497,137480), (36169948434793600,13758605,34372), (36169948434793600,16418969,337922), (36169948434793600,16274531,98528), (36169948434793600,13875729,274945), (36169948434793600,16418059,168976), (36169948434793600,13874280,68768), (36169948434793600,16275665,393985), (36169948434793600,14898443,5456), (36169948434793600,14899353,10882), (36169948434793600,10081337,1130636), (36169948434793600,16274699,164176), (36169948434793600,16418955,304132), (36169948434793600,9392593,1577249), (36169948434793600,16275609,328322), (36169948434793600,9395848,1581580), (36169948434793600,10138695,574497), (36169948434793600,10139080,675858), (36169948434793600,10155656,811076), (36169948434793600,9393167,1573970), (36169948434793600,16274713,197000), (70781333153792,5135921,1099968), (36169948434793600,10138744,608289), (36169948434793600,10083969,1327634)] ++ [
    (36169948434793600,16418073,202760), (36169948434793600,10081729,1196300), (36169948434793600,14898457,6536), (36169948434793600,16417891,101408), (36169948434793600,14898275,3296), (36169948434793600,13873489,143617), (36169948434793600,16275595,295492), (70781333153792,5135816,1139328), (36169948434793600,9392313,1575058), (70781333153792,5365185,1836608), (36169948434793600,14899339,9796), (70781333153792,5164936,612608), (36169948434793600,16419025,405505), (70781333153792,5135809,1106496), (36169948434793600,10137743,574476), (70781333153792,5620664,942336), (36169948434793600,4332923,77854), (36169948434793600,4591083,10541), (70781333153792,5422662,1611008), (36169948434793600,10155201,675976), (36169948434793600,5248943,197683), (36169948434793600,5905963,1345585), (70781333153792,5362616,1712896), (70781333153792,6868526,592065)] ++ [
    (36169948434793600,10080399,1097804), (36169948434793600,779037,279939), (36169948434793600,760221,529453), (36169948434793600,5302248,590614), (36169948434793600,5819947,819377), (70781333153792,5649336,1462784), (36169948434793600,4613679,19027), (36169948434793600,4671464,28822), (70781333153792,5652080,1263872), (70781333153792,5620678,843840), (36169948434793600,5279099,393374), (70781333153792,5365192,1837696), (36169948434793600,14899409,13057), (36169948434793600,5250973,172077), (36169948434793600,6232835,1381416), (36169948434793600,5830685,852297), (36169948434793600,10442257,1712641), (36169948434793600,10081400,1130657), (36169948434793600,4476255,1822), (70781333153792,13824083,1153027), (70781333153792,5365633,1705280), (36169948434793600,10141320,811020), (70781333153792,5623345,640128), (36169948434793600,2042649,1316976)] ++ [
    (70781333153792,14140994,688744), (70781333153792,5652038,1230080), (36169948434793600,2042061,1093770), (36169948434793600,4682027,22149), (36169948434793600,779051,280901), (70781333153792,14571074,25960), (36169948434793600,14563857,401921), (36169948434793600,10133599,101640), (70781333153792,6868848,659844), (36169948434793600,4672472,23090), (36169948434793600,10441753,1706120), (36169948434793600,5816573,720979), (70781333153792,6696872,88196), (36169948434793600,9393608,1577234), (70781333153792,13883009,917864), (36169948434793600,1811243,1214981), (36169948434793600,2041963,1123601), (36169948434793600,14562317,164944), (0,16,541632), (70781333153792,5623233,837120), (36169948434793600,5303851,590449), (36169948434793600,14561421,296004), (36169948434793600,9131577,43652), (70781333153792,5133240,1331968)] ++ [
    (36169948434793600,10441795,1639520), (36169948434793600,6000995,1159174), (36169948434793600,13761041,271105), (70781333153792,5133254,1328704), (70781333153792,5651912,1400960), (36169948434793600,10048199,172353), (36169948434793600,5250399,394270), (36169948434793600,13758633,68226), (0,32,1080320), (0,64,2064384), (70781333153792,5136257,1102144), (36169948434793600,9130191,70984), (36169948434793600,9131591,140865), (36169948434793600,10133711,169096), (36169948434793600,9130079,134344), (70781333153792,5135984,1198464), (36169948434793600,10137113,338016), (36169948434793600,9133656,141960), (36169948434793600,10155649,811138), (70781333153792,14141008,721584), (36169948434793600,4483325,2955)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) := [
    (0,32,1080320), (0,64,2064384), (36169948434793600,10126431,101472), (36169948434793600,10155201,675976), (36169948434793600,10135160,338177), (36169948434793600,10129035,304644), (36169948434793600,10137785,608274), (36169948434793600,10137281,405584), (36169948434793600,10134215,169473), (36169948434793600,10141201,811041), (36169948434793600,4476255,1822), (36169948434793600,10126809,203016), (36169948434793600,4255587,262886), (36169948434793600,10155019,574736), (36169948434793600,2042061,1093770), (36169948434793600,4254691,131576), (36169948434793600,2049131,1131681), (36169948434793600,4612335,18765), (36169948434793600,1821393,1712673), (36169948434793600,1820301,1836108), (36169948434793600,5300701,557475), (36169948434793600,10134488,203266), (36169948434793600,2049677,1105996), (36169948434793600,1824977,1458945)] ++ [
    (36169948434793600,2042649,1316976), (36169948434793600,10135055,304258), (36169948434793600,4671464,28822), (36169948434793600,760221,529453), (36169948434793600,6088901,623370), (36169948434793600,4246767,33453), (36169948434793600,780395,150097), (36169948434793600,2041963,1123601), (70781333153792,14037968,1395328), (36169948434793600,5279099,393374), (36169948434793600,4619461,9954), (36169948434793600,1918581,102616), (36169948434793600,10139080,675858), (36169948434793600,10155096,608352), (36169948434793600,4603207,13067), (70781333153792,13824209,1248262), (36169948434793600,10126795,169232), (36169948434793600,1820497,1839393), (36169948434793600,10155656,811076), (70781333153792,13824083,1153027), (36169948434793600,4254187,131925), (36169948434793600,10154123,574980), (36169948434793600,1920233,329380), (36169948434793600,4483325,2955)] ++ [
    (36169948434793600,2053219,1576160), (36169948434793600,10129049,338434), (36169948434793600,4675832,15233), (70781333153792,14034552,1729056), (36169948434793600,10137288,405640), (70781333153792,3075716,185410), (36169948434793600,10137155,304400), (36169948434793600,4615128,25010), (36169948434793600,5816573,720979), (70781333153792,14034888,1663504), (70781333153792,14055048,1257520), (36169948434793600,10133627,101648), (36169948434793600,6081733,361058), (36169948434793600,779037,279939), (36169948434793600,4591083,10541), (36169948434793600,10137176,338184), (36169948434793600,1823843,1163488), (36169948434793600,4602941,9813), (36169948434793600,4246879,33566), (36169948434793600,5302248,590614), (36169948434793600,1812573,1377545), (36169948434793600,10155075,574624), (36169948434793600,10134467,169476), (36169948434793600,4613679,19027)] ++ [
    (36169948434793600,10135489,405572), (36169948434793600,10154193,676353), (70781333153792,14036568,1722500), (70781333153792,3532984,930336), (36169948434793600,10133599,101640), (36169948434793600,10155649,811138), (36169948434793600,5304131,655986), (36169948434793600,10154137,608770), (70781333153792,3078194,306200), (36169948434793600,5802475,426261), (36169948434793600,4590943,12382), (36169948434793600,5300477,557459), (36169948434793600,10133711,169096), (36169948434793600,10139073,675852), (36169948434793600,10137113,338016), (36169948434793600,10129105,406017), (36169948434793600,10141320,811020), (36169948434793600,4684008,28884), (36169948434793600,4684547,22184), (36169948434793600,5279659,197171), (36169948434793600,4614085,18190)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) := [
    (0,64,2064384), (36169948434793600,4613679,19027), (36169948434793600,4589501,5293), (36169948434793600,4676035,14148), (36169948434793600,4615128,25010), (36169948434793600,1975925,101656), (36169948434793600,2042201,1189988), (36169948434793600,1992529,676385), (36169948434793600,2042061,1093770), (36169948434793600,1908067,409630), (36169948434793600,1920233,329380), (36169948434793600,2042649,1316976), (36169948434793600,4483325,2955), (36169948434793600,1992333,574988), (36169948434793600,2041963,1123601), (36169948434793600,1991913,608524), (36169948434793600,1927275,594513), (36169948434793600,1925987,663750), (36169948434793600,2053219,1576160), (36169948434793600,2040605,1088003), (36169948434793600,1993425,811297), (36169948434793600,1918581,102616), (36169948434793600,1991885,574738), (36169948434793600,4677400,15240)] ++ [
    (36169948434793600,1908011,344109), (36169948434793600,1920345,395028), (36169948434793600,1907115,213043), (36169948434793600,1975211,203267), (36169948434793600,4684008,28884), (36169948434793600,4705477,11874), (36169948434793600,2049369,1198348), (36169948434793600,2049131,1131681), (36169948434793600,1992011,675922), (36169948434793600,4476829,8557), (36169948434793600,4674019,7648), (36169948434793600,4675783,14145), (36169948434793600,1918889,198064), (36169948434793600,2049677,1105996), (36169948434793600,4655581,14603), (36169948434793600,4483549,5003), (36169948434793600,1992361,608786), (36169948434793600,1977577,338020), (36169948434793600,4702453,11462), (36169948434793600,4703797,7384), (36169948434793600,4673067,25777), (36169948434793600,4602941,9813), (36169948434793600,4682027,22149), (36169948434793600,2049355,1197330)] ++ [
    (36169948434793600,4683973,28874), (36169948434793600,4591349,3614), (36169948434793600,4483899,2552), (36169948434793600,4676056,15234), (36169948434793600,4603256,13077), (36169948434793600,4683819,26001), (36169948434793600,4671464,28822), (36169948434793600,4591083,10541), (36169948434793600,4684547,22184), (36169948434793600,4619461,9954), (36169948434793600,4655595,13589), (36169948434793600,4614008,21157)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) := [
    (70781333153792,16302314,596419), (70781333153792,15827882,1287189), (70781333153792,15263941,431720), (70781333153792,16307984,680372), (70781333153792,15100442,355849), (70781333153792,15940106,1876184), (70781333153792,15602034,1613062), (70781333153792,14785190,23101), (70781333153792,16188683,1511467), (70781333153792,15684256,478084), (70781333153792,16270989,557939), (70781333153792,14899402,25326), (70781333153792,16131976,1798672), (70781333153792,16032163,1770693), (70781333153792,14858417,16240), (70781333153792,15230796,426334), (70781333153792,15605877,1723459), (70781333153792,15057077,1102275), (70781333153792,15338078,1387564), (70781333153792,15238965,435239), (70781333153792,16114784,997520), (70781333153792,15918658,1889320), (70781333153792,15486289,623526), (70781333153792,14833553,31192)] ++ [
    (70781333153792,15026739,321232), (70781333153792,14752668,11947), (70781333153792,15418179,708968), (70781333153792,16026850,1413143), (70781333153792,15342278,1455880), (70781333153792,15356019,1625474), (70781333153792,15493793,230076), (70781333153792,15486093,721739), (70781333153792,15602090,1612933), (70781333153792,15156778,346825), (70781333153792,15755915,950835), (70781333153792,14837067,29997), (70781333153792,14854028,24154), (70781333153792,15647856,948864), (70781333153792,15665825,239676), (70781333153792,14891660,9722), (70781333153792,14758772,22119), (70781333153792,15081710,220545), (70781333153792,15685761,451424), (70781333153792,15152172,593497), (70781333153792,15226484,819689), (70781333153792,14889644,3927), (70781333153792,16147096,1988628), (70781333153792,15141658,340015)] ++ [
    (70781333153792,14765289,23443), (70781333153792,15534449,1355830), (70781333153792,14763889,29582), (70781333153792,16041494,1680080), (70781333153792,15418200,741808), (70781333153792,16016028,950359), (70781333153792,14723870,11182), (70781333153792,14802186,8162)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

end SmallEight

namespace SmallEight

theorem normalize_last {n : ℕ} (G : SimpleGraph (Fin (n+1))) :
    ∃ (e : Equiv.Perm (Fin (n+1))) (k : Fin (n+1)), e (Fin.last n) = Fin.last n ∧
      ∀ i : Fin n, G.Adj (e i.castSucc) (e (Fin.last n)) ↔ i.val<k.val := by
  classical
  let P (i : Fin n) := G.Adj i.castSucc (Fin.last n)
  let k := Fintype.card {i : Fin n // P i}
  have small : k≤n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (Subtype.val : {i : Fin n // P i} → Fin n) Subtype.val_injective
  let first : {i : Fin n // i.val<k} ≃ Fin k :=
    { toFun := fun i => ⟨i.val.val,i.property⟩
      invFun := fun i => ⟨⟨i.val,i.isLt.trans_le small⟩,i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let front := first.trans (Fintype.equivFin {i : Fin n // P i}).symm
  let f : Equiv.Perm (Fin n) := front.extendSubtype
  have hit (i : Fin n) : P (f i) ↔ i.val<k := by
    constructor
    · intro hx
      by_contra miss
      exact front.extendSubtype_not_mem i miss hx
    · exact front.extendSubtype_mem i
  let e : Equiv.Perm (Fin (n+1)) := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr f (Equiv.refl (Fin 1))).trans finSumFinEquiv)
  have fixed : e (Fin.last n) = Fin.last n := by simp [e]; rfl
  refine ⟨e,⟨k,Nat.lt_succ_of_le small⟩,fixed,?_⟩
  intro i
  have he : e i.castSucc=(f i).castSucc := by simp [e]; rfl
  rw [he,fixed]
  exact hit i

theorem low_bit (x i : ℕ) (hi : i<21) :
    (x % 2^21).testBit i = x.testBit i := by
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

theorem low_count_mask (x : ℕ) (k : Fin 8)
    (norm : ∀ i<7, x.testBit (21+i) = decide (i<k.val))
    (edges : ((Finset.range 28).filter fun i => x.testBit i = true).card=11) :
    ((Finset.range 21).filter (fun i => (x % 2^21).testBit i=true)).card = 11-k.val := by
  let count (k x : ℕ) := ((Finset.range k).filter (fun i => x.testBit i = true)).card
  have count_succ (k x : ℕ) : count (k+1) x = count k x + (if x.testBit k then 1 else 0) := by
    classical
    by_cases h : x.testBit k <;> simp [count,Finset.range_add_one,Finset.filter_insert,h,Finset.mem_filter]
  have tail (t : ℕ) (ht : t≤7) :
      count (21+t) x = count 21 x + min t k.val := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.add_succ,count_succ,ih (by omega),norm _ (by omega)]
      by_cases h : t<k.val
      · simp [h, Nat.min_eq_left (Nat.le_of_lt h),Nat.add_assoc]
      · simp [h,Nat.min_eq_right (Nat.le_of_not_lt h),Nat.min_eq_right (by omega : k.val≤t+1)]
  have allCount : count 28 x=11 := edges
  have allTail := tail 7 (by omega)
  rw [Nat.min_eq_right (by omega : k.val≤7), allCount] at allTail
  have low : count 21 (x % 2^21)=count 21 x := by
    unfold count
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hi : i<21
    · rw [low_bit _ _ hi]
    · simp [hi]
  change count 21 (x % 2^21) = 11-k.val
  omega


theorem row_witness (G : SimpleGraph (Fin 8)) (conn : G.Connected) (k : ℕ)
    (norm : ∀ i : Fin 7, G.Adj i.castSucc (Fin.last 7) ↔ i.val<k)
    (x : ℕ) (bitSpec : ∀ i j : Fin 8, i<j → (x.testBit (j.val.choose 2+i.val)=true ↔ G.Adj i j))
    (r : ℕ × ℕ × ℕ) (avoid : ∀ idx<21, x.testBit idx=true → r.2.2.testBit idx=false) :
    let addr (i j : ℕ) := j.choose 2 + i
    let digit (p : ℕ) (i : Fin 8) : Fin 8 := ⟨p / 8 ^ i.val % 8, Nat.mod_lt _ (by decide)⟩

    let templateIndex (i j : Fin 8) := (min i j).val * 8 + (max i j).val

    let forbidden (k d : ℕ) (i j : Fin 8) : Bool :=
      if j.val=7 then decide (k ≤ i.val) else d.testBit (addr i j)

    let rowOK (k : ℕ) (r : ℕ × ℕ × ℕ) : Bool :=
      let (t,p,d) := r
      if t=0 then
        decide ((∃ i : Fin 8, p.testBit i=false) ∧ (∃ j : Fin 8, p.testBit j=true) ∧
          ∀ i j : Fin 8, i<j → p.testBit i ≠ p.testBit j → forbidden k d i j=true)
      else
        decide ((t=36169948434793600 ∨ t=70781333153792) ∧
          (∀ i j : Fin 8, i<j → digit p i ≠ digit p j) ∧
          ∀ i j : Fin 8, i<j → t.testBit (templateIndex (digit p i) (digit p j))=true →
            forbidden k d i j=true)
    rowOK k r=true → ∃ m ∈ ([36169948434793600,70781333153792] : List ℕ), ∃ e : Fin 8 ↪ Fin 8,
      ∀ i j, G.Adj i j → m.testBit ((min (e i) (e j)).val*8+(max (e i) (e j)).val)=false := by
  intro addr digit templateIndex forbidden rowOK valid
  obtain ⟨t,p,d⟩ := r
  have absent {i j : Fin 8} (hij : i<j) (hG : G.Adj i j) : forbidden k d i j=false := by
    dsimp only [forbidden]
    split
    next h =>
      have hj : j=Fin.last 7 := Fin.ext h
      have hi : i.val<7 := lt_of_lt_of_eq hij h
      have right := (norm ⟨i.val,hi⟩).mp (hj ▸ hG)
      simpa only [decide_eq_false_iff_not,not_le] using right
    next h =>
      have nbound : j.val.choose 2+i.val < (j.val+1).choose 2 := by
        rw [Nat.choose_succ_succ' j.val 1, Nat.choose_one_right]
        change j.val.choose 2+i.val<j.val+j.val.choose 2
        omega
      have low : j.val+1≤7 := by have := j.isLt; omega
      exact avoid _ (nbound.trans_le (Nat.choose_le_choose 2 low))
        ((bitSpec i j hij).mpr hG)
  by_cases cut : t=0
  · simp only [rowOK,cut,if_true,decide_eq_true_eq] at valid
    obtain ⟨h0,h1,hmask⟩ := valid
    obtain ⟨i,j,hG,hne⟩ := SmallCover.Seven.seven_connected_cut conn (fun z : Fin 8 => p.testBit z) h0 h1
    exfalso
    rcases lt_or_gt_of_ne hG.ne with lt|gt
    · have := hmask i j lt hne
      simp [absent lt hG] at this
    · have := hmask j i gt (Ne.symm hne)
      simp [absent gt hG.symm] at this
  · simp only [rowOK,cut,if_false,decide_eq_true_eq] at valid
    obtain ⟨ht,hinj,hm⟩ := valid
    let e : Fin 8 ↪ Fin 8 := ⟨digit p, by
      intro i j eq
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact hinj i j lt eq
      · exact hinj j i gt eq.symm⟩
    refine ⟨t, by simpa using ht, e, ?_⟩
    have forward {i j : Fin 8} (lt : i<j) (hG : G.Adj i j) :
        t.testBit (templateIndex (e i) (e j)) = false := by
      cases bit : t.testBit (templateIndex (e i) (e j)) with
      | false => rfl
      | true =>
        have h := hm i j lt bit
        simp [absent lt hG] at h
    intro i j hG
    rcases lt_or_gt_of_ne hG.ne with lt|gt
    · exact forward lt hG
    · simpa only [templateIndex,min_comm (e j) (e i),max_comm (e j) (e i)] using forward gt hG.symm


theorem eight_sparse (G : SimpleGraph (Fin 8)) (conn : G.Connected) (edges : G.edgeSet.ncard=11) :
    ∃ m ∈ ([36169948434793600,70781333153792] : List ℕ), ∃ e : Fin 8 ↪ Fin 8,
  ∀ i j, G.Adj i j → m.testBit ((min (e i) (e j)).val*8+(max (e i) (e j)).val)=false := by
  obtain ⟨f,k,_,nf⟩ := normalize_last (n:=7) G
  let H := G.comap f
  let iso : H ≃g G := SimpleGraph.Iso.comap f G
  have hconn := iso.connected_iff.mpr conn
  have card : H.edgeSet.ncard=11 := by
    classical
    have h := iso.card_edgeFinset_eq
    simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at h
    exact h.trans edges
  obtain ⟨x,_,bits,edge_count⟩ := SmallCover.Seven.encoding_spec H
  have cutbit (i : ℕ) (hi : i<7) : x.testBit (21+i)=decide (i<k.val) := by
    have hit := (bits _ _ (Fin.castSucc_lt_last (⟨i,hi⟩ : Fin 7))).trans (nf ⟨i,hi⟩)
    change x.testBit (21+i)=true ↔ i<k.val at hit
    by_cases lt : i<k.val <;> simp_all
  have qty : ((Finset.range 28).filter fun i => x.testBit i=true).card=11 :=
    edge_count.symm.trans card
  let z := x % 2^21
  have cnt := low_count_mask x k cutbit qty
  let addr (i j : ℕ) := j.choose 2 + i
  let digit (p : ℕ) (i : Fin 8) : Fin 8 := ⟨p / 8 ^ i.val % 8, Nat.mod_lt _ (by decide)⟩

  let templateIndex (i j : Fin 8) := (min i j).val * 8 + (max i j).val

  let forbidden (k d : ℕ) (i j : Fin 8) : Bool :=
    if j.val=7 then decide (k ≤ i.val) else d.testBit (addr i j)

  let rowOK (k : ℕ) (r : ℕ × ℕ × ℕ) : Bool :=
    let (t,p,d) := r
    if t=0 then
      decide ((∃ i : Fin 8, p.testBit i=false) ∧ (∃ j : Fin 8, p.testBit j=true) ∧
        ∀ i j : Fin 8, i<j → p.testBit i ≠ p.testBit j → forbidden k d i j=true)
    else
      decide ((t=36169948434793600 ∨ t=70781333153792) ∧
        (∀ i j : Fin 8, i<j → digit p i ≠ digit p j) ∧
        ∀ i j : Fin 8, i<j → t.testBit (templateIndex (digit p i) (digit p j))=true →
          forbidden k d i j=true)
  let join (width a b : ℕ) := a % 2^width ||| (b <<< width)
  let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
    let low := rec mask
    join (2^u) low (if mask.testBit u then 0 else low))
  let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q=0 then 1 else 0) (fun u rec q =>
    join (2^u) (rec q) (if q=0 then 0 else rec (q-1)))
  obtain ⟨rs,valid,covered⟩ := eight_certificate k
  let ds := rs.map (fun r => r.2.2)
  have covered' : exactSize 21 (11-k.val) &&& ds.foldr (fun m a => free 21 m ||| a) 0 =
      exactSize 21 (11-k.val) := covered
  obtain ⟨d,hd,avoid⟩ := SmallCover.Seven.covers_spec 21 (11-k.val) z ds
    (Nat.mod_lt _ (by decide)) cnt covered'
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
  have goodr : rowOK k r = true := (List.all_eq_true.mp valid) _ hr
  obtain ⟨m,hm,e,good⟩ := row_witness H hconn k nf x bits r
    (fun i lt h => avoid i lt (by simpa only [z,low_bit _ _ lt] using h)) goodr
  refine ⟨m,hm,f.symm.toEmbedding.trans e,?_⟩
  intro i j hG
  apply good
  change G.Adj (f (f.symm i)) (f (f.symm j))
  simpa using hG

end SmallEight

namespace Erdos1182H1

open SimpleGraph Finset

private def mask0 : ℕ := 822777387642256703234551838076830900798754331299012273175546532
private def mask1 : ℕ := 822764833055638660808762661315316885505752648441781026290401700

/-- Fast pattern-matched adjacency predicate for `B0 = (C 0)ᶜ`. -/
private def adj0 (i j : ℕ) : Bool :=
  match i with
  | 0 => match j with | 1 | 3 | 4 | 6 | 8 | 10 | 12 | 13 => true | _ => false
  | 1 => match j with | 0 | 2 | 3 | 5 | 7 | 10 | 12 | 13 => true | _ => false
  | 2 => match j with | 1 | 5 | 7 | 9 | 10 | 11 | 13 | 14 => true | _ => false
  | 3 => match j with | 0 | 1 | 4 | 6 | 8 | 10 | 12 | 13 => true | _ => false
  | 4 => match j with | 0 | 3 | 6 | 8 | 9 | 11 | 12 | 14 => true | _ => false
  | 5 => match j with | 1 | 2 | 7 | 9 | 10 | 11 | 13 | 14 => true | _ => false
  | 6 => match j with | 0 | 3 | 4 | 8 | 9 | 11 | 12 | 14 => true | _ => false
  | 7 => match j with | 1 | 2 | 5 | 9 | 10 | 11 | 13 | 14 => true | _ => false
  | 8 => match j with | 0 | 3 | 4 | 6 | 9 | 11 | 12 | 14 => true | _ => false
  | 9 => match j with | 2 | 4 | 5 | 6 | 7 | 8 | 11 | 14 => true | _ => false
  | 10 => match j with | 0 | 1 | 2 | 3 | 5 | 7 | 12 | 13 => true | _ => false
  | 11 => match j with | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 14 => true | _ => false
  | 12 => match j with | 0 | 1 | 3 | 4 | 6 | 8 | 10 | 13 => true | _ => false
  | 13 => match j with | 0 | 1 | 2 | 3 | 5 | 7 | 10 | 12 => true | _ => false
  | 14 => match j with | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 11 => true | _ => false
  | _ => false

/-- Fast pattern-matched adjacency predicate for `B1 = (C 1)ᶜ`. -/
private def adj1 (i j : ℕ) : Bool :=
  match i with
  | 0 => match j with | 1 | 3 | 4 | 6 | 9 | 10 | 11 | 12 | 13 | 14 => true | _ => false
  | 1 => match j with | 0 | 2 | 5 | 7 | 9 | 10 | 11 | 12 | 13 | 14 => true | _ => false
  | 2 => match j with | 1 | 3 | 5 | 7 | 8 | 10 | 11 | 13 | 14 => true | _ => false
  | 3 => match j with | 0 | 2 | 4 | 6 | 8 | 10 | 11 | 13 | 14 => true | _ => false
  | 4 => match j with | 0 | 3 | 5 | 6 | 8 | 9 | 11 | 12 | 14 => true | _ => false
  | 5 => match j with | 1 | 2 | 4 | 7 | 8 | 9 | 11 | 12 | 14 => true | _ => false
  | 6 => match j with | 0 | 3 | 4 | 7 | 8 | 9 | 10 | 12 | 13 => true | _ => false
  | 7 => match j with | 1 | 2 | 5 | 6 | 8 | 9 | 10 | 12 | 13 => true | _ => false
  | 8 => match j with | 2 | 3 | 4 | 5 | 6 | 7 | 10 | 12 | 14 => true | _ => false
  | 9 => match j with | 0 | 1 | 4 | 5 | 6 | 7 | 11 | 12 | 13 => true | _ => false
  | 10 => match j with | 0 | 1 | 2 | 3 | 6 | 7 | 8 | 12 | 13 | 14 => true | _ => false
  | 11 => match j with | 0 | 1 | 2 | 3 | 4 | 5 | 9 | 13 | 14 => true | _ => false
  | 12 => match j with | 0 | 1 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 14 => true | _ => false
  | 13 => match j with | 0 | 1 | 2 | 3 | 6 | 7 | 9 | 10 | 11 => true | _ => false
  | 14 => match j with | 0 | 1 | 2 | 3 | 4 | 5 | 8 | 10 | 11 | 12 => true | _ => false
  | _ => false

private def k6List0 : List (List ℕ) :=
  [[0, 1, 3, 10, 12, 13], [0, 3, 4, 6, 8, 12], [1, 2, 5, 7, 10, 13],
   [2, 5, 7, 9, 11, 14], [4, 6, 8, 9, 11, 14]]

private def k5List1 : List (List ℕ) :=
  [[0, 1, 9, 11, 13], [0, 1, 10, 12, 14], [0, 3, 4, 11, 14], [0, 3, 6, 10, 13],
   [0, 4, 6, 9, 12], [1, 2, 5, 11, 14], [1, 2, 7, 10, 13], [1, 5, 7, 9, 12],
   [2, 3, 8, 10, 14], [4, 5, 8, 12, 14], [6, 7, 8, 10, 12]]

private def countAdj (adj : ℕ → ℕ → Bool) (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => (if adj v w then 1 else 0) + countAdj adj v ws

private def edgeCount (adj : ℕ → ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | v :: vs => countAdj adj v vs + edgeCount adj vs

private def checkB0 : ℕ → ℕ → List ℕ → ℕ → Bool
  | _, 0, sel, edges =>
    decide (edges < 21) ||
      (decide (edges ≤ 22) && k6List0.any (fun K => K.all (fun v => sel.contains v)))
  | 0, _ + 1, _, _ => true
  | n + 1, k + 1, sel, edges =>
    checkB0 n (k + 1) sel edges && checkB0 n k (n :: sel) (edges + countAdj adj0 n sel)

private def checkB1 : ℕ → ℕ → List ℕ → Bool
  | _, 0, sel => k5List1.contains sel
  | 0, _ + 1, _ => true
  | n + 1, k + 1, sel =>
    checkB1 n (k + 1) sel &&
      (if sel.all (fun v => adj1 n v) then checkB1 n k (n :: sel) else true)

/- ### Fast kernel-checked finite facts -/

private lemma check_adj0 :
    ∀ i j : Fin 15,
      (i ≠ j ∧ !(mask0.testBit ((min i j).val * 15 + (max i j).val))) ↔
        adj0 i.val j.val = true := by
  decide

private lemma check_adj1 :
    ∀ i j : Fin 15,
      (i ≠ j ∧ !(mask1.testBit ((min i j).val * 15 + (max i j).val))) ↔
        adj1 i.val j.val = true := by
  decide

private lemma adj0_of_ge_left {i j : ℕ} (hi : 15 ≤ i) : adj0 i j = false := by
  unfold adj0
  split <;> first | omega | rfl

private lemma adj0_of_ge_right {i j : ℕ} (hj : 15 ≤ j) : adj0 i j = false := by
  unfold adj0
  split <;> first | rfl | (split <;> first | omega | rfl)

private lemma adj0_symm : ∀ i j : ℕ, adj0 i j = adj0 j i := by
  intro i j
  by_cases hi : i < 15
  · by_cases hj : j < 15
    · have h : ∀ a b : Fin 15, adj0 a.val b.val = adj0 b.val a.val := by decide
      exact h ⟨i, hi⟩ ⟨j, hj⟩
    · rw [adj0_of_ge_right (by omega), adj0_of_ge_left (by omega)]
  · rw [adj0_of_ge_left (by omega), adj0_of_ge_right (by omega)]

private lemma adj0_irrefl : ∀ i : ℕ, adj0 i i = false := by
  intro i
  by_cases hi : i < 15
  · have h : ∀ a : Fin 15, adj0 a.val a.val = false := by decide
    exact h ⟨i, hi⟩
  · exact adj0_of_ge_left (by omega)

private lemma check_k6List0 :
    k6List0.all (fun K =>
      K.length == 6 && K.Nodup && K.all (fun v => decide (v < 15)) &&
        K.all (fun u => K.all (fun w => u == w || adj0 u w))) = true := by
  decide

private lemma check_k5Pairs1 :
    k5List1.all (fun t₁ =>
      k5List1.all (fun t₂ =>
        (t₁ == t₂) || decide (t₁.countP (fun x => t₂.contains x) ≤ 2))) = true := by
  decide

private lemma check_k5Nodup :
    k5List1.all (fun t => decide t.Nodup) = true := by
  decide

private lemma check_B0_dense8 : checkB0 15 8 [] 0 = true := by
  decide +kernel

private lemma check_B1_k5 : checkB1 15 5 [] = true := by
  decide +kernel

/- ### Soundness lemmas for list enumeration -/

private lemma countAdj_eq_card_filter (adj : ℕ → ℕ → Bool) (v : ℕ) (L : List ℕ)
    (hnd : L.Nodup) :
    countAdj adj v L = (L.toFinset.filter (fun w => adj v w = true)).card := by
  induction L with
  | nil => simp [countAdj]
  | cons w ws ih =>
    obtain ⟨hw, hws⟩ := List.nodup_cons.1 hnd
    rw [countAdj, ih hws, List.toFinset_cons, filter_insert]
    have hwnot : w ∉ ws.toFinset := by simpa using hw
    by_cases hadj : adj v w = true
    · rw [if_pos hadj, if_pos hadj, card_insert_of_notMem]
      · omega
      · intro hmem
        exact hwnot (mem_filter.1 hmem).1
    · rw [if_neg hadj, if_neg hadj, zero_add]

private lemma two_mul_edgeCount_eq_degSum (L : List ℕ) (hnd : L.Nodup) :
    2 * edgeCount adj0 L = ∑ v ∈ L.toFinset, (L.toFinset.filter (fun w => adj0 v w = true)).card := by
  induction L with
  | nil => simp [edgeCount]
  | cons v vs ih =>
    obtain ⟨hv, hvs⟩ := List.nodup_cons.1 hnd
    have hvnot : v ∉ vs.toFinset := by simpa using hv
    rw [edgeCount, Nat.mul_add, ih hvs, List.toFinset_cons, sum_insert hvnot]
    have hv_term :
        ((insert v vs.toFinset).filter (fun w => adj0 v w = true)).card = countAdj adj0 v vs := by
      rw [filter_insert, if_neg (by simp [adj0_irrefl]),
        countAdj_eq_card_filter adj0 v vs hvs]
    have hrest :
        ∑ x ∈ vs.toFinset, ((insert v vs.toFinset).filter (fun w => adj0 x w = true)).card =
          countAdj adj0 v vs +
            ∑ x ∈ vs.toFinset, (vs.toFinset.filter (fun w => adj0 x w = true)).card := by
      have hterm : ∀ x ∈ vs.toFinset,
          ((insert v vs.toFinset).filter (fun w => adj0 x w = true)).card =
            (if adj0 x v = true then 1 else 0) +
              (vs.toFinset.filter (fun w => adj0 x w = true)).card := by
        intro x _
        rw [filter_insert]
        by_cases hxv : adj0 x v = true
        · rw [if_pos hxv, if_pos hxv, card_insert_of_notMem]
          · omega
          · intro hmem
            exact hvnot (mem_filter.1 hmem).1
        · rw [if_neg hxv, if_neg hxv, zero_add]
      rw [sum_congr rfl hterm, sum_add_distrib]
      congr 1
      rw [countAdj_eq_card_filter adj0 v vs hvs, card_filter]
      apply sum_congr rfl
      intro x _
      rw [adj0_symm x v]
    rw [hv_term, hrest]
    omega

private lemma checkB0_spec (n : ℕ) : ∀ (k : ℕ) (sel : List ℕ),
    checkB0 n k sel (edgeCount adj0 sel) = true →
    sel.Nodup →
    (∀ w ∈ sel, n ≤ w) →
    ∀ S : Finset (Fin 15), (∀ v ∈ S, v.val < n) → S.card = k →
      ∃ L : List ℕ, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ sel ∨ ∃ v ∈ S, v.val = x) ∧
        (edgeCount adj0 L < 21 ∨
          (edgeCount adj0 L ≤ 22 ∧ ∃ K ∈ k6List0, ∀ v ∈ K, v ∈ L)) := by
  induction n with
  | zero =>
    intro k sel h hnd _ S hS hcard
    cases k with
    | zero =>
      have hSe : S = ∅ := card_eq_zero.1 hcard
      subst hSe
      simp only [checkB0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, List.elem_iff] at h
      refine ⟨sel, hnd, by simp, ?_⟩
      rcases h with hlt | ⟨hle, K, hK, hsub⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨hle, K, hK, hsub⟩
    | succ k =>
      obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < S.card)
      have := hS v hv
      omega
  | succ n ih =>
    intro k sel h hnd hge S hS hcard
    cases k with
    | zero =>
      have hSe : S = ∅ := card_eq_zero.1 hcard
      subst hSe
      simp only [checkB0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, List.elem_iff] at h
      refine ⟨sel, hnd, by simp, ?_⟩
      rcases h with hlt | ⟨hle, K, hK, hsub⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨hle, K, hK, hsub⟩
    | succ k =>
      dsimp [checkB0] at h
      rw [Bool.and_eq_true] at h
      by_cases hn15 : n < 15
      · let v₀ : Fin 15 := ⟨n, hn15⟩
        by_cases hv₀ : v₀ ∈ S
        · let S' := S.erase v₀
          have hS' : ∀ v ∈ S', v.val < n := by
            intro v hv
            obtain ⟨hne, hvS⟩ := mem_erase.1 hv
            have hvlt := hS v hvS
            have hne' : v.val ≠ n := fun heq => hne (Fin.ext heq)
            omega
          have hS'card : S'.card = k := by
            rw [card_erase_of_mem hv₀, hcard]
            omega
          have hn_not_sel : n ∉ sel := fun hmem => by have := hge n hmem; omega
          have hnd' : (n :: sel).Nodup := List.nodup_cons.2 ⟨hn_not_sel, hnd⟩
          have hge' : ∀ w ∈ n :: sel, n ≤ w := by
            intro w hw
            rcases List.mem_cons.1 hw with rfl | hws
            · exact le_rfl
            · have := hge w hws; omega
          have hedge : edgeCount adj0 sel + countAdj adj0 n sel = edgeCount adj0 (n :: sel) := by
            rw [edgeCount, add_comm]
          have h2 := h.2
          rw [hedge] at h2
          obtain ⟨L, hLnd, hLmem, hLprop⟩ := ih k (n :: sel) h2 hnd' hge' S' hS' hS'card
          refine ⟨L, hLnd, fun x => ?_, hLprop⟩
          rw [hLmem]
          constructor
          · rintro (hcons | ⟨v, hv, rfl⟩)
            · rcases List.mem_cons.1 hcons with rfl | hxsel
              · exact Or.inr ⟨v₀, hv₀, rfl⟩
              · exact Or.inl hxsel
            · exact Or.inr ⟨v, mem_of_mem_erase hv, rfl⟩
          · rintro (hxsel | ⟨v, hv, rfl⟩)
            · exact Or.inl (List.mem_cons_of_mem n hxsel)
            · by_cases hveq : v = v₀
              · subst hveq
                exact Or.inl List.mem_cons_self
              · exact Or.inr ⟨v, mem_erase.2 ⟨hveq, hv⟩, rfl⟩
        · have hS' : ∀ v ∈ S, v.val < n := by
            intro v hv
            have hvlt := hS v hv
            have hne' : v.val ≠ n := fun heq => hv₀ (by convert hv using 1; exact Fin.ext heq.symm)
            omega
          have hge' : ∀ w ∈ sel, n ≤ w := fun w hw => by have := hge w hw; omega
          exact ih (k + 1) sel h.1 hnd hge' S hS' hcard
      · have hS' : ∀ v ∈ S, v.val < n := fun v _ => lt_of_lt_of_le v.isLt (by omega)
        have hge' : ∀ w ∈ sel, n ≤ w := fun w hw => by have := hge w hw; omega
        exact ih (k + 1) sel h.1 hnd hge' S hS' hcard

private lemma checkB1_spec (n : ℕ) : ∀ (k : ℕ) (sel : List ℕ),
    checkB1 n k sel = true →
    ∀ S : Finset (Fin 15), (∀ v ∈ S, v.val < n) → S.card = k →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj1 u.val v.val = true) →
      (∀ u ∈ S, ∀ w ∈ sel, adj1 u.val w = true) →
      ∃ L ∈ k5List1, ∀ x, x ∈ L ↔ x ∈ sel ∨ ∃ v ∈ S, v.val = x := by
  induction n with
  | zero =>
    intro k sel h S hS hcard _ _
    cases k with
    | zero =>
      have hSe : S = ∅ := card_eq_zero.1 hcard
      subst hSe
      exact ⟨sel, List.elem_iff.1 h, by simp⟩
    | succ k =>
      obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < S.card)
      have := hS v hv
      omega
  | succ n ih =>
    intro k sel h S hS hcard hclq hcross
    cases k with
    | zero =>
      have hSe : S = ∅ := card_eq_zero.1 hcard
      subst hSe
      exact ⟨sel, List.elem_iff.1 h, by simp⟩
    | succ k =>
      dsimp [checkB1] at h
      rw [Bool.and_eq_true] at h
      by_cases hn15 : n < 15
      · let v₀ : Fin 15 := ⟨n, hn15⟩
        by_cases hv₀ : v₀ ∈ S
        · let S' := S.erase v₀
          have hS' : ∀ v ∈ S', v.val < n := by
            intro v hv
            obtain ⟨hne, hvS⟩ := mem_erase.1 hv
            have hvlt := hS v hvS
            have hne' : v.val ≠ n := fun heq => hne (Fin.ext heq)
            omega
          have hS'card : S'.card = k := by
            rw [card_erase_of_mem hv₀, hcard]
            omega
          have hall_n : sel.all (fun v => adj1 n v) = true :=
            List.all_eq_true.2 fun w hw => hcross v₀ hv₀ w hw
          have h2 : checkB1 n k (n :: sel) = true := by
            simpa [hall_n] using h.2
          have hclq' : ∀ u ∈ S', ∀ v ∈ S', u ≠ v → adj1 u.val v.val = true := fun u hu v hv =>
            hclq u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
          have hcross' : ∀ u ∈ S', ∀ w ∈ n :: sel, adj1 u.val w = true := by
            intro u hu w hw
            rcases List.mem_cons.1 hw with rfl | hws
            · exact hclq u (mem_of_mem_erase hu) v₀ hv₀ (mem_erase.1 hu).1
            · exact hcross u (mem_of_mem_erase hu) w hws
          obtain ⟨L, hLmem, hLiff⟩ := ih k (n :: sel) h2 S' hS' hS'card hclq' hcross'
          refine ⟨L, hLmem, fun x => ?_⟩
          rw [hLiff]
          constructor
          · rintro (hcons | ⟨v, hv, rfl⟩)
            · rcases List.mem_cons.1 hcons with rfl | hxsel
              · exact Or.inr ⟨v₀, hv₀, rfl⟩
              · exact Or.inl hxsel
            · exact Or.inr ⟨v, mem_of_mem_erase hv, rfl⟩
          · rintro (hxsel | ⟨v, hv, rfl⟩)
            · exact Or.inl (List.mem_cons_of_mem n hxsel)
            · by_cases hveq : v = v₀
              · subst hveq
                exact Or.inl List.mem_cons_self
              · exact Or.inr ⟨v, mem_erase.2 ⟨hveq, hv⟩, rfl⟩
        · have hS' : ∀ v ∈ S, v.val < n := by
            intro v hv
            have hvlt := hS v hv
            have hne' : v.val ≠ n := fun heq => hv₀ (by convert hv using 1; exact Fin.ext heq.symm)
            omega
          exact ih (k + 1) sel h.1 S hS' hcard hclq hcross
      · have hS' : ∀ v ∈ S, v.val < n := fun v _ => lt_of_lt_of_le v.isLt (by omega)
        exact ih (k + 1) sel h.1 S hS' hcard hclq hcross

/- ### Main theorem -/


def Cap : Prop :=
  let masks := (![822777387642256703234551838076830900798754331299012273175546532,822764833055638660808762661315316885505752648441781026290401700] : Fin 2 → ℕ)
  let C (a : Fin 2) : SimpleGraph (Fin 15) :=
    { Adj := fun i j => i ≠ j ∧ (masks a).testBit ((min i j).val*15+(max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm,by simpa [min_comm j i,max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  ∀ f : Fin 2 → Fin 8 ↪ Fin 15,
    let D := ⨅ a, (C a)ᶜ.comap (f a)
    D.Connected → D.edgeSet.ncard ≤ 20
theorem main_H1 : Cap := by
  classical
  dsimp only [Cap]
  intro f _
  let masks := (![mask0, mask1] : Fin 2 → ℕ)
  let C (a : Fin 2) : SimpleGraph (Fin 15) :=
    { Adj := fun i j => i ≠ j ∧ (masks a).testBit ((min i j).val * 15 + (max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm, by simpa [min_comm j i, max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  let B0 : SimpleGraph (Fin 15) := (C 0)ᶜ
  let B1 : SimpleGraph (Fin 15) := (C 1)ᶜ
  let G0 : SimpleGraph (Fin 8) := B0.comap (f 0)
  let G1 : SimpleGraph (Fin 8) := B1.comap (f 1)
  let D : SimpleGraph (Fin 8) := ⨅ a, (C a)ᶜ.comap (f a)
  change D.edgeSet.ncard ≤ 20
  have hB0_adj : ∀ i j : Fin 15, B0.Adj i j ↔ adj0 i.val j.val = true := by
    intro i j
    rw [← check_adj0 i j]
    simp only [B0, C, masks, SimpleGraph.compl_adj, Matrix.cons_val_zero, Bool.not_eq_true']
    constructor
    · intro ⟨hne, hnot⟩
      refine ⟨hne, ?_⟩
      cases h : mask0.testBit ((min i j).val * 15 + (max i j).val)
      · rfl
      · exact absurd ⟨hne, h⟩ hnot
    · intro ⟨hne, hfalse⟩
      refine ⟨hne, fun h => ?_⟩
      rw [h.2] at hfalse
      exact Bool.noConfusion hfalse
  have hB1_adj : ∀ i j : Fin 15, B1.Adj i j ↔ adj1 i.val j.val = true := by
    intro i j
    rw [← check_adj1 i j]
    simp only [B1, C, masks, SimpleGraph.compl_adj, Matrix.cons_val_one, Matrix.cons_val_zero,
      Bool.not_eq_true']
    constructor
    · intro ⟨hne, hnot⟩
      refine ⟨hne, ?_⟩
      cases h : mask1.testBit ((min i j).val * 15 + (max i j).val)
      · rfl
      · exact absurd ⟨hne, h⟩ hnot
    · intro ⟨hne, hfalse⟩
      refine ⟨hne, fun h => ?_⟩
      rw [h.2] at hfalse
      exact Bool.noConfusion hfalse
  by_contra hgt
  have hD_ge : 21 ≤ D.edgeFinset.card := by
    have heq : D.edgeSet.ncard = D.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card D.edgeSet]
      congr 1
      ext e
      simp [SimpleGraph.edgeFinset]
    omega
  have hD_le_G0 : D ≤ G0 := iInf_le (fun a => (C a)ᶜ.comap (f a)) 0
  have hD_le_G1 : D ≤ G1 := iInf_le (fun a => (C a)ᶜ.comap (f a)) 1
  have hDe_sub_G0 : D.edgeFinset ⊆ G0.edgeFinset := SimpleGraph.edgeFinset_mono hD_le_G0
  have hG0_ge : 21 ≤ G0.edgeFinset.card := le_trans hD_ge (card_le_card hDe_sub_G0)
  -- Apply checkB0_spec to S0 := univ.map (f 0)
  let S0 : Finset (Fin 15) := univ.map (f 0)
  have hS0_card : S0.card = 8 := by simp [S0]
  obtain ⟨L0, hL0_nd, hL0_mem, hL0_prop⟩ :=
    checkB0_spec 15 8 [] check_B0_dense8 List.nodup_nil (by simp) S0 (fun v _ => v.isLt) hS0_card
  have hL0_toFinset : L0.toFinset = S0.image Fin.val := by
    ext x
    simp only [List.mem_toFinset, mem_image, hL0_mem, List.not_mem_nil, false_or]
  have hedge_G0 : edgeCount adj0 L0 = G0.edgeFinset.card := by
    have h2 : 2 * edgeCount adj0 L0 = 2 * G0.edgeFinset.card := by
      rw [two_mul_edgeCount_eq_degSum L0 hL0_nd, hL0_toFinset, ← G0.sum_degrees_eq_twice_card_edges]
      have hsum_img :
          ∑ x ∈ S0.image Fin.val, ((S0.image Fin.val).filter (fun w => adj0 x w = true)).card =
            ∑ v ∈ S0, (S0.filter (B0.Adj v)).card := by
        rw [sum_image (fun a _ b _ h => Fin.ext h)]
        apply sum_congr rfl
        intro v _
        refine card_bij (fun w hw => ⟨w, ?_⟩) ?_ ?_ ?_
        · obtain ⟨u, _, rfl⟩ := mem_image.1 (mem_filter.1 hw).1
          exact u.isLt
        · intro w hw
          obtain ⟨hwimg, hadj⟩ := mem_filter.1 hw
          obtain ⟨u, huS0, rfl⟩ := mem_image.1 hwimg
          exact mem_filter.2 ⟨huS0, (hB0_adj v u).2 hadj⟩
        · intro w₁ _ w₂ _ h
          exact congrArg Fin.val h
        · intro u hu
          obtain ⟨huS0, hadj⟩ := mem_filter.1 hu
          exact ⟨u.val, mem_filter.2 ⟨mem_image_of_mem _ huS0, (hB0_adj v u).1 hadj⟩, rfl⟩
      rw [hsum_img]
      dsimp [S0]
      rw [sum_map]
      apply sum_congr rfl
      intro u _
      rw [← G0.card_neighborFinset_eq_degree]
      symm
      refine card_bij (fun w _ => f 0 w) ?_ ?_ ?_
      · intro w hw
        have hadj : G0.Adj u w := (G0.mem_neighborFinset u w).1 hw
        exact mem_filter.2 ⟨mem_map.2 ⟨w, mem_univ _, rfl⟩, hadj⟩
      · intro w₁ _ w₂ _ h
        exact (f 0).injective h
      · intro y hy
        obtain ⟨hyS0, hadj⟩ := mem_filter.1 hy
        obtain ⟨w, _, rfl⟩ := mem_map.1 hyS0
        exact ⟨w, (G0.mem_neighborFinset u w).2 hadj, rfl⟩
    omega
  rcases hL0_prop with hlt21 | ⟨hle22, KL, hKL_mem, hKL_sub⟩
  · omega
  have hG0_le : G0.edgeFinset.card ≤ 22 := by omega
  -- Extract 6-clique K in G0 from KL ∈ k6List0
  have hKL_ok := List.all_eq_true.1 check_k6List0 KL hKL_mem
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hKL_ok
  obtain ⟨⟨⟨hKL_len, hKL_nd⟩, hKL_lt⟩, hKL_clq⟩ := hKL_ok
  let K0 : Finset (Fin 15) := univ.filter (fun v => v.val ∈ KL)
  have hK0_card : K0.card = 6 := by
    have hbij : K0.card = KL.toFinset.card := by
      refine card_bij (fun v _ => v.val) ?_ ?_ ?_
      · intro v hv
        exact List.mem_toFinset.2 (mem_filter.1 hv).2
      · intro v₁ _ v₂ _ h
        exact Fin.ext h
      · intro x hx
        have hxKL : x ∈ KL := List.mem_toFinset.1 hx
        exact ⟨⟨x, hKL_lt x hxKL⟩, mem_filter.2 ⟨mem_univ _, hxKL⟩, rfl⟩
    rw [hbij, List.toFinset_card_of_nodup hKL_nd, hKL_len]
  have hK0_sub_S0 : K0 ⊆ S0 := by
    intro v hv
    have hvKL : v.val ∈ KL := (mem_filter.1 hv).2
    have hvL0 : v.val ∈ L0 := hKL_sub v.val hvKL
    have hmem := (hL0_mem v.val).1 hvL0
    simp only [List.not_mem_nil, false_or] at hmem
    obtain ⟨w, hwS0, hwv⟩ := hmem
    exact (Fin.ext hwv) ▸ hwS0
  have hK0_clq : ∀ x ∈ K0, ∀ y ∈ K0, x ≠ y → B0.Adj x y := by
    intro x hx y hy hxy
    have hxKL : x.val ∈ KL := (mem_filter.1 hx).2
    have hyKL : y.val ∈ KL := (mem_filter.1 hy).2
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    exact (hB0_adj x y).2 ((hKL_clq x.val hxKL y.val hyKL).resolve_left hne)
  let K : Finset (Fin 8) := univ.filter (fun u => f 0 u ∈ K0)
  have hK_map : K.map (f 0) = K0 := by
    ext v
    simp only [K, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hv
      obtain ⟨u, _, rfl⟩ := mem_map.1 (hK0_sub_S0 hv)
      exact ⟨u, hv, rfl⟩
  have hK_card : K.card = 6 := by
    have := card_map (s := K) (f 0)
    rw [hK_map, hK0_card] at this
    exact this.symm
  have hK_clq : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G0.Adj x y := fun x hx y hy hxy =>
    hK0_clq (f 0 x) (mem_filter.1 hx).2 (f 0 y) (mem_filter.1 hy).2
      ((f 0).injective.ne hxy)
  -- Find distinct u, v ∈ K such that K.erase u and K.erase v are both cliques in D
  have hdiff_le : (G0.edgeFinset \ D.edgeFinset).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card hDe_sub_G0
    omega
  have hexists_uv : ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧
      (∀ x ∈ K.erase u, ∀ y ∈ K.erase u, x ≠ y → D.Adj x y) ∧
      (∀ x ∈ K.erase v, ∀ y ∈ K.erase v, x ≠ y → D.Adj x y) := by
    have hK_two : ∃ u ∈ K, ∃ v ∈ K, u ≠ v := by
      obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < K.card)
      obtain ⟨v, hv⟩ := card_pos.1
        (by rw [card_erase_of_mem hu]; omega : 0 < (K.erase u).card)
      exact ⟨u, hu, v, (mem_erase.1 hv).2, (mem_erase.1 hv).1.symm⟩
    by_cases h0 : (G0.edgeFinset \ D.edgeFinset).card = 0
    · have hempty : G0.edgeFinset \ D.edgeFinset = ∅ := card_eq_zero.1 h0
      have hall : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → D.Adj x y := by
        intro x hx y hy hxy
        have hG0e : s(x, y) ∈ G0.edgeFinset := SimpleGraph.mem_edgeFinset.2 (hK_clq x hx y hy hxy)
        by_contra hnotD
        have hmem : s(x, y) ∈ G0.edgeFinset \ D.edgeFinset :=
          mem_sdiff.2 ⟨hG0e, fun hD => hnotD (SimpleGraph.mem_edgeFinset.1 hD)⟩
        rw [hempty] at hmem
        exact notMem_empty _ hmem
      obtain ⟨u, hu, v, hv, huv⟩ := hK_two
      exact ⟨u, hu, v, hv, huv,
        fun x hx y hy hxy => hall x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy,
        fun x hx y hy hxy => hall x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy⟩
    · have h1 : (G0.edgeFinset \ D.edgeFinset).card = 1 := by omega
      obtain ⟨e₀, he₀⟩ := card_eq_one.1 h1
      induction e₀ using Sym2.ind with
      | _ p q =>
        have hpq_mem : s(p, q) ∈ G0.edgeFinset := by
          have : s(p, q) ∈ G0.edgeFinset \ D.edgeFinset := by
            rw [he₀]; exact mem_singleton_self _
          exact (mem_sdiff.1 this).1
        have hpq_ne : p ≠ q := G0.ne_of_adj (SimpleGraph.mem_edgeFinset.1 hpq_mem)
        have hD_of_ne : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → s(x, y) ≠ s(p, q) → D.Adj x y := by
          intro x hx y hy hxy hne
          have hG0e : s(x, y) ∈ G0.edgeFinset := SimpleGraph.mem_edgeFinset.2 (hK_clq x hx y hy hxy)
          by_contra hnotD
          have hmem : s(x, y) ∈ G0.edgeFinset \ D.edgeFinset :=
            mem_sdiff.2 ⟨hG0e, fun hD => hnotD (SimpleGraph.mem_edgeFinset.1 hD)⟩
          rw [he₀, mem_singleton] at hmem
          exact hne hmem
        by_cases hboth : p ∈ K ∧ q ∈ K
        · refine ⟨p, hboth.1, q, hboth.2, hpq_ne, ?_, ?_⟩
          · intro x hx y hy hxy
            refine hD_of_ne x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy ?_
            intro heq
            have hp_in : p ∈ s(x, y) := heq ▸ Sym2.mem_mk_left p q
            rcases Sym2.mem_iff.1 hp_in with rfl | rfl
            · exact (mem_erase.1 hx).1 rfl
            · exact (mem_erase.1 hy).1 rfl
          · intro x hx y hy hxy
            refine hD_of_ne x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy ?_
            intro heq
            have hq_in : q ∈ s(x, y) := heq ▸ Sym2.mem_mk_right p q
            rcases Sym2.mem_iff.1 hq_in with rfl | rfl
            · exact (mem_erase.1 hx).1 rfl
            · exact (mem_erase.1 hy).1 rfl
        · obtain ⟨u, hu, v, hv, huv⟩ := hK_two
          have hall : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → D.Adj x y := by
            intro x hx y hy hxy
            refine hD_of_ne x hx y hy hxy ?_
            intro heq
            have hp_in : p ∈ s(x, y) := heq ▸ Sym2.mem_mk_left p q
            have hq_in : q ∈ s(x, y) := heq ▸ Sym2.mem_mk_right p q
            have hpK : p ∈ K := by rcases Sym2.mem_iff.1 hp_in with rfl | rfl <;> assumption
            have hqK : q ∈ K := by rcases Sym2.mem_iff.1 hq_in with rfl | rfl <;> assumption
            exact hboth ⟨hpK, hqK⟩
          exact ⟨u, hu, v, hv, huv,
            fun x hx y hy hxy => hall x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy,
            fun x hx y hy hxy => hall x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy⟩
  obtain ⟨u, huK, v, hvK, huv, hclq_u, hclq_v⟩ := hexists_uv
  -- Map the two 5-cliques into B1 via f 1
  let T1 : Finset (Fin 15) := (K.erase u).map (f 1)
  let T2 : Finset (Fin 15) := (K.erase v).map (f 1)
  have hT1_card : T1.card = 5 := by
    rw [card_map, card_erase_of_mem huK, hK_card]
  have hT2_card : T2.card = 5 := by
    rw [card_map, card_erase_of_mem hvK, hK_card]
  have hT1_clq : ∀ x ∈ T1, ∀ y ∈ T1, x ≠ y → adj1 x.val y.val = true := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    exact (hB1_adj _ _).1 (hD_le_G1 (hclq_u a ha b hb fun h => hxy (congrArg (f 1) h)))
  have hT2_clq : ∀ x ∈ T2, ∀ y ∈ T2, x ≠ y → adj1 x.val y.val = true := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    exact (hB1_adj _ _).1 (hD_le_G1 (hclq_v a ha b hb fun h => hxy (congrArg (f 1) h)))
  obtain ⟨L1, hL1_mem, hL1_iff⟩ :=
    checkB1_spec 15 5 [] check_B1_k5 T1 (fun w _ => w.isLt) hT1_card hT1_clq (by simp)
  obtain ⟨L2, hL2_mem, hL2_iff⟩ :=
    checkB1_spec 15 5 [] check_B1_k5 T2 (fun w _ => w.isLt) hT2_card hT2_clq (by simp)
  have hL1_ne_L2 : L1 ≠ L2 := by
    intro heq
    have hv_in : (f 1 v).val ∈ L1 :=
      (hL1_iff _).2 (Or.inr ⟨f 1 v, mem_map.2 ⟨v, mem_erase.2 ⟨huv.symm, hvK⟩, rfl⟩, rfl⟩)
    rw [heq] at hv_in
    rcases (hL2_iff _).1 hv_in with hnil | ⟨w, hwT2, hwval⟩
    · simp at hnil
    · have hw_eq : w = f 1 v := Fin.ext hwval
      subst hw_eq
      obtain ⟨z, hz, hzv⟩ := mem_map.1 hwT2
      have hzv' : z = v := (f 1).injective hzv
      exact (mem_erase.1 hz).1 hzv'
  have hpair := List.all_eq_true.1 (List.all_eq_true.1 check_k5Pairs1 L1 hL1_mem) L2 hL2_mem
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hpair
  have hcount_le : L1.countP (fun x => L2.contains x) ≤ 2 := hpair.resolve_left hL1_ne_L2
  have hL1_nd : L1.Nodup := of_decide_eq_true (List.all_eq_true.1 check_k5Nodup L1 hL1_mem)
  -- Meanwhile ((K.erase u).erase v).map (f 1) has size 4 and embeds into L1 ∩ L2
  let I4 : Finset (Fin 15) := ((K.erase u).erase v).map (f 1)
  have hI4_card : I4.card = 4 := by
    have hv_in_Ku : v ∈ K.erase u := mem_erase.2 ⟨huv.symm, hvK⟩
    rw [card_map, card_erase_of_mem hv_in_Ku, card_erase_of_mem huK, hK_card]
  have hI4_le : I4.card ≤ L1.countP (fun x => L2.contains x) := by
    have hcount_eq : L1.countP (fun x => L2.contains x) =
        (L1.filter (fun x => L2.contains x)).toFinset.card := by
      rw [List.countP_eq_length_filter, List.toFinset_card_of_nodup (hL1_nd.filter _)]
    rw [hcount_eq]
    refine card_le_card_of_injOn Fin.val ?_ (fun a _ b _ h => Fin.ext h)
    intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_map.1 hw
    have hz_u : z ∈ K.erase u := mem_of_mem_erase hz
    have hz_v : z ∈ K.erase v :=
      mem_erase.2 ⟨(mem_erase.1 hz).1, mem_of_mem_erase hz_u⟩
    have h1 : (f 1 z).val ∈ L1 :=
      (hL1_iff _).2 (Or.inr ⟨f 1 z, mem_map.2 ⟨z, hz_u, rfl⟩, rfl⟩)
    have h2 : (f 1 z).val ∈ L2 :=
      (hL2_iff _).2 (Or.inr ⟨f 1 z, mem_map.2 ⟨z, hz_v, rfl⟩, rfl⟩)
    exact List.mem_toFinset.2 (List.mem_filter.2 ⟨h1, List.elem_iff.2 h2⟩)
  omega

end Erdos1182H1

namespace Table78
open Erdos1182 E1182Cert
private lemma edgeNumber {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _

private lemma split_obstruction {n m : ℕ} (hn : 1 ≤ n) (hm : m < 2 * n - 1)
    {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    let R : SimpleGraph (Fin m) :=
      { Adj := fun i j => ¬ (i.val < n - 1 ↔ j.val < n - 1)
        symm := ⟨fun _ _ h k => h k.symm⟩
        loopless := ⟨fun _ h => h Iff.rfl⟩ }
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ R ∨ G ⊑ Rᶜ) := by
  intro R
  classical
  rintro (h | h)
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h
    have h01 : ¬ ((e 0).val < n - 1 ↔ (e 1).val < n - 1) := he (show (0 : Fin 3) ≠ 1 by decide)
    have h02 : ¬ ((e 0).val < n - 1 ↔ (e 2).val < n - 1) := he (show (0 : Fin 3) ≠ 2 by decide)
    have h12 : ¬ ((e 1).val < n - 1 ↔ (e 2).val < n - 1) := he (show (1 : Fin 3) ≠ 2 by decide)
    tauto
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h
    have step {i j : Fin n} (hij : G.Adj i j) : ((e i).val < n - 1 ↔ (e j).val < n - 1) :=
      not_not.mp ((he hij : Rᶜ.Adj (e i) (e j)).2)
    have path {i j : Fin n} (w : G.Walk i j) : ((e i).val < n - 1 ↔ (e j).val < n - 1) := by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (step h).trans ih
    have same (i j : Fin n) : ((e i).val < n - 1 ↔ (e j).val < n - 1) :=
      (hG.preconnected i j).elim path
    let g (i : Fin n) : Fin (n - 1) :=
      ⟨if (e i).val < n - 1 then (e i).val else (e i).val - (n - 1), by
        have := (e i).isLt
        split <;> omega⟩
    have hg : Function.Injective g := by
      intro i j hij
      apply e.injective
      apply Fin.ext
      have hh := congrArg Fin.val hij
      change (if (e i).val < n - 1 then (e i).val else (e i).val - (n - 1)) =
        (if (e j).val < n - 1 then (e j).val else (e j).val - (n - 1)) at hh
      by_cases hi : (e i).val < n - 1
      · simpa [hi, (same i j).mp hi] using hh
      · have hj : ¬ (e j).val < n - 1 := fun hj => hi ((same i j).mpr hj)
        simp only [if_neg hi, if_neg hj] at hh
        omega
    have hcard := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin] at hcard
    omega

private lemma good_iff {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    IsTriangleGood G ↔ ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 → G ⊑ Cᶜ := by
  classical
  let S : Set ℕ := {m | ∀ C : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ C ∨ G ⊑ Cᶜ}
  change sInf S = 2 * n - 1 ↔ _
  constructor
  · intro h C ht
    have hne : S.Nonempty := by
      by_contra hs
      rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty] at h
      omega
    have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    exact (hmem C).resolve_left (by
      simpa only [← completeGraph_eq_top, ← not_cliqueFree_iff_top_isContained] using not_not_intro ht)
  · intro h
    have hm : 2 * n - 1 ∈ S := by
      intro C
      by_cases ht : C.CliqueFree 3
      · exact Or.inr (h C ht)
      · exact Or.inl (by
          simpa only [completeGraph_eq_top] using (not_cliqueFree_iff_top_isContained 3).mp ht)
    apply le_antisymm (Nat.sInf_le hm)
    by_contra! hlt
    have hmem : sInf S ∈ S := Nat.sInf_mem ⟨_, hm⟩
    let R : SimpleGraph (Fin (sInf S)) :=
      { Adj := fun i j => ¬ (i.val < n - 1 ↔ j.val < n - 1)
        symm := ⟨fun _ _ h k => h k.symm⟩
        loopless := ⟨fun _ h => h Iff.rfl⟩ }
    exact split_obstruction (by omega) hlt hG (hmem R)

private lemma forces_copy {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (good : IsTriangleGood G) (C : SimpleGraph (Fin (2 * n - 1))) (ht : C.CliqueFree 3) :
    G ⊑ Cᶜ := by
  classical
  let S : Set ℕ := {m | ∀ B : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ B ∨ G ⊑ Bᶜ}
  change sInf S = 2 * n - 1 at good
  have hne : S.Nonempty := by
    by_contra hs
    rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty] at good
    omega
  have hit := Nat.sInf_mem hne
  rw [good] at hit
  exact (hit C).resolve_left (by
    simpa only [← completeGraph_eq_top, ← not_cliqueFree_iff_top_isContained] using not_not_intro ht)
private lemma f_le_of_blocked {n q : ℕ} (hn : 2 ≤ n)
    (h : ∀ G : SimpleGraph (Fin n), G.Connected → q < G.edgeSet.ncard →
      ∃ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 ∧ ¬ G ⊑ Cᶜ) :
    f n ≤ q := by
  unfold f
  apply csSup_le'
  rintro k ⟨G, gc, rfl, good⟩
  by_contra! hlt
  obtain ⟨C, tr, no⟩ := h G gc hlt
  exact no (forces_copy hn G good C tr)

private lemma le_f_of_good {n q : ℕ} (G : SimpleGraph (Fin n)) (gc : G.Connected)
    (size : G.edgeSet.ncard = q) (good : IsTriangleGood G) : q ≤ f n := by
  classical
  unfold f
  apply le_csSup
  · refine ⟨n.choose 2, ?_⟩
    rintro k ⟨H, _, rfl, _⟩
    rw [edgeNumber]
    have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := H)
    simpa only [Fintype.card_fin] using h
  · exact ⟨G, gc, size, good⟩

private lemma triangle_free_of_all {h : ℕ} (C : SimpleGraph (Fin h))
    (ht : ∀ i j k, C.Adj i j → C.Adj i k → ¬ C.Adj j k) : C.CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact ht a b c hab hac hbc

lemma enlarge {n q : ℕ} (G : SimpleGraph (Fin n)) (lo : G.edgeSet.ncard≤q) (hi : q≤n.choose 2) :
    ∃ D : SimpleGraph (Fin n), G≤D ∧ D.edgeSet.ncard=q := by
  classical
  obtain ⟨W,hG,hT,hq⟩ := Finset.exists_subsuperset_card_eq (edgeFinset_mono (show G≤⊤ from le_top))
    ((Set.ncard_eq_toFinset_card' _ : G.edgeSet.ncard=G.edgeFinset.card) ▸ lo)
    (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]; exact hi)
  let D := fromEdgeSet (W : Set (Sym2 (Fin n)))
  have eD : D.edgeSet = (W : Set (Sym2 (Fin n))) := by
    rw [show D.edgeSet=_ from edgeSet_fromEdgeSet (W : Set (Sym2 (Fin n)))]
    ext e
    refine ⟨And.left,fun he => ⟨he,?_⟩⟩
    exact (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hT he))
  refine ⟨D,edgeSet_subset_edgeSet.mp ?_,by simpa [eD] using hq⟩
  rw [eD]
  exact fun e he => hG (SimpleGraph.mem_edgeFinset.mpr he)
lemma common {n h r q : ℕ} (C : Fin r → SimpleGraph (Fin h)) (tri : ∀ a, (C a).CliqueFree 3)
    (cap : ∀ f : Fin r → Fin n ↪ Fin h,
      let D := ⨅ a, (C a)ᶜ.comap (f a)
      D.Connected → D.edgeSet.ncard ≤ q)
    (G : SimpleGraph (Fin n)) (gc : G.Connected) (ge : q < G.edgeSet.ncard) :
    ∃ B : SimpleGraph (Fin h), B.CliqueFree 3 ∧ ¬ G ⊑ Bᶜ := by
  classical
  by_contra! no
  let e (a) : G.Copy (C a)ᶜ := Classical.choice (no (C a) (tri a))
  let f (a) := (e a).toEmbedding
  let D := ⨅ a, (C a)ᶜ.comap (f a)
  have sub : G ≤ D := le_iInf fun a i j hij => (e a).toHom.map_rel' hij
  have ecount := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono sub)
  exact (Nat.not_le_of_lt ge) (ecount.trans (cap f (SimpleGraph.Connected.mono sub gc)))

lemma lower {n a b : ℕ} (hn : 2 ≤ n) (hq : 11 ≤ n.choose 2)
    (place : ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard = 11 →
      ∃ m ∈ [a,b], ∃ e : Fin n ↪ Fin n, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val*n+(max (e i) (e j)).val) = false)
    (ha : ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 → gr a n ⊑ Cᶜ)
    (hb : ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 → gr b n ⊑ Cᶜ) : 11 ≤ F n := by
  apply le_F hq
  intro G gc hG
  obtain ⟨D, sub, eq⟩ := enlarge G hG hq
  obtain ⟨m,hm,e,he⟩ := place D (Connected.mono sub gc) eq
  apply (good_iff hn gc).2
  intro C hc
  have h : G ⊑ gr m n := isContained_iff_exists_le_comap.mpr
    ⟨e, fun i j hij => ⟨e.injective.ne hij.ne, he i j (sub hij)⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact h.trans (ha C hc)
  · exact h.trans (hb C hc)

lemma dense {n m q : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hu : ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 → gr m n ⊑ Cᶜ)
    (paths : ∀ i j, i = j ∨ (gr m n).Adj i j ∨ ∃ k, (gr m n).Adj i k ∧ (gr m n).Adj k j)
    (size : (gr m n).edgeSet.ncard = q) : q ≤ f n := by
  have gc : (gr m n).Connected := by
    refine ⟨fun i j => ?_⟩
    rcases paths i j with rfl|h|⟨k,h,l⟩
    · exact Reachable.refl _
    · exact h.reachable
    · exact h.reachable.trans l.reachable
  exact le_f_of_good _ gc size ((good_iff hn gc).2 hu)

set_option maxHeartbeats 4000000 in
theorem cap8 : f 8 ≤ 20 := by
  apply f_le_of_blocked (by decide)

  let masks := (![Erdos1182H1.mask0, Erdos1182H1.mask1] : Fin 2 → ℕ)
  let C (a : Fin 2) : SimpleGraph (Fin 15) :=
    { Adj := fun i j => i ≠ j ∧ (masks a).testBit ((min i j).val * 15 + (max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm, by simpa [min_comm j i, max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }

  apply common C _ Erdos1182H1.main_H1
  intro a
  apply triangle_free_of_all
  dsimp [C, masks, Erdos1182H1.mask0, Erdos1182H1.mask1]
  fin_cases a <;> decide +kernel
end Table78
open Table78 E1182Cert in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1.H2 := by
  refine ⟨lower (by decide) (by decide) SmallCover.Seven.seven_sparse univA univB,
    dense (m := 8757838336) (by decide) univA ?_ ?_,
    lower (by decide) (by decide) SmallEight.eight_sparse univC univD,
    le_antisymm cap8 (dense (m := 36169948434793600) (by decide) univC ?_ ?_)⟩
  · unfold gr; decide
  · letI : DecidableRel (gr 8757838336 7).Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (8757838336 : ℕ).testBit ((min i j).val*7+(max i j).val) = false))
    rw [edgeNumber]; decide
  · unfold gr; decide
  · letI : DecidableRel (gr 36169948434793600 8).Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (36169948434793600 : ℕ).testBit ((min i j).val*8+(max i j).val) = false))
    rw [edgeNumber]; decide
