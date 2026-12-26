import OMAStatements.S_mo_434670
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_434670

deriving instance Countable for Fm

theorem join (r : ℕ → ℕ → ℕ) : ∃ R, ∀ n, Red (r n) R := by
  refine ⟨fun k => r (Nat.unpair k).1 (Nat.unpair k).2, fun n => ?_⟩
  have hp : Nat.Primrec (fun k => Nat.pair n k) :=
    Nat.Primrec.pair (Nat.Primrec.const n) Nat.Primrec.id
  have h := Nat.RecursiveIn.comp (Nat.RecursiveIn.oracle
    (O := {fun k => Part.some (r (Nat.unpair k).1 (Nat.unpair k).2)}) _ rfl) hp.recursiveIn
  refine RecursiveIn.iff_nat.2 (h.of_eq fun k => ?_)
  simp

theorem red_trans {x y z : ℕ → ℕ} (h : Red x y) (h' : Red y z) : Red x z :=
  TuringReducible.trans h h'

theorem join2 (a b : ℕ → ℕ) : ∃ R, Red a R ∧ Red b R := by
  obtain ⟨R, h⟩ := join (fun n => if n = 0 then a else b)
  exact ⟨R, by simpa using h 0, by simpa using h 1⟩

/-- Definable predicates over M. -/
def Df (M : Set ZFSet.{0}) (P : (ℕ → ZFSet.{0}) → Prop) : Prop :=
  ∃ p : Fm, ∀ v, (∀ n, v n ∈ M) → (Sat M p v ↔ P v)

variable {M : Set ZFSet.{0}} {P Q : (ℕ → ZFSet.{0}) → Prop}

theorem cons_mem {x : ZFSet.{0}} {v : ℕ → ZFSet.{0}} (hx : x ∈ M) (hv : ∀ n, v n ∈ M) :
    ∀ n, cons x v n ∈ M := by
  intro n; cases n with
  | zero => exact hx
  | succ n => exact hv n

theorem Df.mem (i j : ℕ) : Df M (fun v => v i ∈ v j) := ⟨.mem i j, fun _ _ => Iff.rfl⟩
theorem Df.eq (i j : ℕ) : Df M (fun v => v i = v j) := ⟨.eq i j, fun _ _ => Iff.rfl⟩
theorem Df.not (h : Df M P) : Df M (fun v => ¬ P v) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.neg p, fun v hv => not_congr (hp v hv)⟩
theorem Df.and (h : Df M P) (h' : Df M Q) : Df M (fun v => P v ∧ Q v) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨.and p q, fun v hv => and_congr (hp v hv) (hq v hv)⟩
theorem Df.all (h : Df M P) : Df M (fun v => ∀ x ∈ M, P (cons x v)) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.all p, fun v hv => forall₂_congr fun x hx => hp _ (cons_mem hx hv)⟩
theorem Df.congr (h : Df M P) (h' : ∀ v, (∀ n, v n ∈ M) → (P v ↔ Q v)) : Df M Q := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v hv => (hp v hv).trans (h' v hv)⟩
theorem Df.or (h : Df M P) (h' : Df M Q) : Df M (fun v => P v ∨ Q v) :=
  (h.not.and h'.not).not.congr fun v _ => by tauto
theorem Df.iff (h : Df M P) (h' : Df M Q) : Df M (fun v => (P v ↔ Q v)) :=
  ((h.and h').or (h.not.and h'.not)).congr fun v _ => by tauto
theorem Df.ex (h : Df M P) : Df M (fun v => ∃ x ∈ M, P (cons x v)) :=
  h.not.all.not.congr fun v _ => by push Not; rfl

theorem Df.upair (hM : InnerZF M) (i j k : ℕ) :
    Df M (fun v => v i = ({v j, v k} : ZFSet.{0})) := by
  refine (Df.all ((Df.mem 0 (i+1)).iff ((Df.eq 0 (j+1)).or (Df.eq 0 (k+1))))).congr ?_
  intro v hv
  change (∀ x ∈ M, (x ∈ v i ↔ (x = v j ∨ x = v k))) ↔ _
  constructor
  · intro h
    ext x
    rw [ZFSet.mem_pair]
    constructor
    · intro hx
      exact (h x (hM.trans _ (hv i) _ hx)).1 hx
    · rintro hx
      refine (h x ?_).2 hx
      rcases hx with rfl | rfl
      · exact hv j
      · exact hv k
  · intro h x _
    rw [h, ZFSet.mem_pair]

theorem pair_def' (x y : ZFSet.{0}) : ZFSet.pair x y = {{x, x}, {x, y}} := by
  rw [ZFSet.pair_eq_singleton]; rfl

theorem pair_memM (hM : InnerZF M) {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) :
    ZFSet.pair x y ∈ M := by
  rw [pair_def']
  exact hM.pair _ (hM.pair _ hx _ hx) _ (hM.pair _ hx _ hy)

theorem Df.pair (hM : InnerZF M) (i j k : ℕ) :
    Df M (fun v => v i = ZFSet.pair (v j) (v k)) := by
  refine (Df.ex (Df.ex ((Df.upair hM 1 (j+2) (j+2)).and ((Df.upair hM 0 (j+2) (k+2)).and
    (Df.upair hM (i+2) 1 0))))).congr ?_
  intro v hv
  change (∃ x ∈ M, ∃ y ∈ M, x = {v j, v j} ∧ y = {v j, v k} ∧ v i = {x, y}) ↔ _
  rw [pair_def']
  constructor
  · rintro ⟨x, _, y, _, rfl, rfl, h⟩
    exact h
  · intro h
    exact ⟨_, hM.pair _ (hv j) _ (hv j), _, hM.pair _ (hv j) _ (hv k), rfl, rfl, h⟩

theorem Df.pairmem (hM : InnerZF M) (i j k : ℕ) :
    Df M (fun v => ZFSet.pair (v j) (v k) ∈ v i) := by
  refine (Df.ex ((Df.pair hM 0 (j+1) (k+1)).and (Df.mem 0 (i+1)))).congr ?_
  intro v hv
  change (∃ x ∈ M, x = ZFSet.pair (v j) (v k) ∧ x ∈ v i) ↔ _
  constructor
  · rintro ⟨x, _, rfl, h⟩
    exact h
  · intro h
    exact ⟨_, pair_memM hM (hv j) (hv k), rfl, h⟩

noncomputable abbrev o (n : ℕ) : ZFSet.{0} := (n : Ordinal.{0}).toZFSet

theorem o_inj {m n : ℕ} (h : o m = o n) : m = n := by
  have := Ordinal.toZFSet_injective h
  exact_mod_cast this

def R (a b c : ℕ → ℕ) (w z : ZFSet.{0}) : Prop :=
  ∃ k B, z = ZFSet.pair (ZFSet.pair (o (a k)) B) (o (c k)) ∧
    w = ZFSet.pair (ZFSet.pair (o (a k)) B) (o (b k))

theorem pair_sub (hM : InnerZF M) {x y : ZFSet.{0}} (h : ZFSet.pair x y ∈ M) :
    x ∈ M ∧ y ∈ M := by
  rw [pair_def'] at h
  have h2 := hM.trans _ h {x, y} (by simp)
  exact ⟨hM.trans _ h2 _ (by simp), hM.trans _ h2 _ (by simp)⟩

theorem Df.R (hM : InnerZF M) (ho : ∀ n, o n ∈ M) (a b c : ℕ → ℕ) (ga gb gc : ZFSet.{0})
    (ha : ∀ z, z ∈ ga ↔ ∃ n : ℕ, z = ZFSet.pair (o n) (o (a n)))
    (hb : ∀ z, z ∈ gb ↔ ∃ n : ℕ, z = ZFSet.pair (o n) (o (b n)))
    (hc : ∀ z, z ∈ gc ↔ ∃ n : ℕ, z = ZFSet.pair (o n) (o (c n))) :
    ∃ p : Fm, ∀ v, (∀ n, v n ∈ M) → v 2 = ga → v 3 = gb → v 4 = gc →
      (Sat M p v ↔ R a b c (v 0) (v 1)) := by
  obtain ⟨p, hp⟩ := Df.ex (Df.ex (Df.ex (Df.ex (Df.ex (Df.ex
    ((Df.pairmem hM 8 5 4).and ((Df.pairmem hM 9 5 3).and ((Df.pairmem hM 10 5 2).and
    ((Df.pair hM 0 4 1).and ((Df.pair hM 7 0 2).and (Df.pair hM 6 0 3)))))))))))
  refine ⟨p, fun v hv h2 h3 h4 => (hp v hv).trans ?_⟩
  change (∃ k ∈ M, ∃ l ∈ M, ∃ n ∈ M, ∃ m ∈ M, ∃ B ∈ M, ∃ q ∈ M,
    ZFSet.pair k l ∈ v 2 ∧ ZFSet.pair k n ∈ v 3 ∧ ZFSet.pair k m ∈ v 4 ∧
    q = ZFSet.pair l B ∧ v 1 = ZFSet.pair q m ∧ v 0 = ZFSet.pair q n) ↔ _
  rw [h2, h3, h4]
  constructor
  · rintro ⟨k, _, l, _, n, _, m, _, B, _, q, _, h1, h2, h3, rfl, h5, h6⟩
    obtain ⟨k1, e1⟩ := (ha _).1 h1
    obtain ⟨k2, e2⟩ := (hb _).1 h2
    obtain ⟨k3, e3⟩ := (hc _).1 h3
    obtain ⟨d1, rfl⟩ := ZFSet.pair_injective e1
    obtain ⟨d2, rfl⟩ := ZFSet.pair_injective e2
    obtain ⟨d3, rfl⟩ := ZFSet.pair_injective e3
    obtain rfl := o_inj (d1.symm.trans d2)
    obtain rfl := o_inj (d1.symm.trans d3)
    exact ⟨k1, B, h5, h6⟩
  · rintro ⟨k, B, h5, h6⟩
    have hq := (pair_sub hM (h5 ▸ hv 1)).1
    exact ⟨o k, ho _, o (a k), ho _, o (b k), ho _, o (c k), ho _, B, (pair_sub hM hq).2, _, hq,
      (ha _).2 ⟨k, rfl⟩, (hb _).2 ⟨k, rfl⟩, (hc _).2 ⟨k, rfl⟩, rfl, h5, h6⟩

theorem key {A A' K : Set ZFSet.{0}} {s : ℕ → ℕ} (a b c : ℕ → ℕ) (hK : Inner A s K)
    (ha : Has K a) (hb : Has K b) (hc : Has K c)
    (h1 : ∀ z, z ∈ A' ↔ ∃ w ∈ A, R a b c w z)
    (h2 : ∀ k k', a k = a k' → c k = c k' → b k = b k') : Inner A' s K := by
  refine ⟨hK.zf, hK.ord, hK.real, fun x hx => ?_⟩
  have hM := hK.zf
  have ho : ∀ n, o n ∈ K := fun n => hK.ord _
  obtain ⟨ga, hga, ha⟩ := ha
  obtain ⟨gb, hgb, hb⟩ := hb
  obtain ⟨gc, hgc, hc⟩ := hc
  obtain ⟨p, hp⟩ := Df.R hM ho a b c ga gb gc ha hb hc
  let V : ZFSet.{0} → ℕ → ZFSet.{0} := fun d => cons ga (cons gb (cons gc (fun _ => d)))
  have hV : ∀ d ∈ K, ∀ n, V d n ∈ K := fun d hd =>
    cons_mem hga (cons_mem hgb (cons_mem hgc fun _ => hd))
  have hs : ∀ d ∈ K, ∀ z ∈ K, ∀ w ∈ K, (Sat K p (cons w (cons z (V d))) ↔ R a b c w z) :=
    fun d hd z hz w hw => hp _ (cons_mem hw (cons_mem hz (hV d hd))) rfl rfl rfl
  have huniq : ∀ z w w', R a b c w z → R a b c w' z → w = w' := by
    rintro z w w' ⟨k, B, rfl, rfl⟩ ⟨k', B', e, rfl⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_injective e
    obtain ⟨e3, rfl⟩ := ZFSet.pair_injective e1
    rw [e3, h2 k k' (o_inj e3) (o_inj e2)]
  have hRK : ∀ z ∈ K, ∀ w, R a b c w z → w ∈ K := by
    rintro z hz w ⟨k, B, rfl, rfl⟩
    exact pair_memM hM (pair_sub hM hz).1 (ho _)
  obtain ⟨x0, hx0, hx0'⟩ := hM.sep (.neg (.all (.neg p))) (V ga) (hV ga hga) x hx
  obtain ⟨e, he, hee⟩ := hM.coll p (V ga) (hV ga hga) x0 hx0 (by
    intro z hz
    have h := ((hx0' z).1 hz).2
    change ¬ ∀ w ∈ K, ¬ Sat K p (cons w (cons z (V ga))) at h
    push Not at h
    exact h)
  obtain ⟨d, hd, hdd⟩ := hK.amen e he
  obtain ⟨y, hy, hyy⟩ := hM.sep (.neg (.all (.neg (.and (.mem 0 5) p)))) (V d) (hV d hd) x hx
  refine ⟨y, hy, fun z => (hyy z).trans (and_congr_right fun hz => ?_)⟩
  have hzK := hM.trans _ hx _ hz
  change (¬ ∀ w ∈ K, ¬ (w ∈ d ∧ Sat K p (cons w (cons z (V d))))) ↔ _
  rw [h1]
  push Not
  constructor
  · rintro ⟨w, hw, hwd, hq⟩
    exact ⟨w, ((hdd w).1 hwd).2, (hs d hd z hzK w hw).1 hq⟩
  · rintro ⟨w, hwA, hq⟩
    have hw := hRK z hzK w hq
    have hz0 : z ∈ x0 := by
      refine (hx0' z).2 ⟨hz, ?_⟩
      change ¬ ∀ w ∈ K, ¬ Sat K p (cons w (cons z (V ga)))
      exact fun h => h w hw ((hs ga hga z hzK w hw).2 hq)
    obtain ⟨w', hw', hq'⟩ := hee z hz0
    have := huniq z w w' hq ((hs ga hga z hzK w' (hM.trans _ he _ hw')).1 hq')
    subst this
    exact ⟨w, hw, (hdd w).2 ⟨hw', hwA⟩, (hs d hd z hzK w hw).2 hq⟩

theorem step {S : ℕ → Type} (sat : (l : ℕ) → ZFSet.{0} → S l → Prop)
    (i i' : (l : ℕ) → S l → ℕ) (hi : ∀ l, Function.Injective (i l))
    (hi' : ∀ l, Function.Injective (i' l)) :
    ∃ r, ∀ s, Red r s → ∀ K, Inner (Code sat i) s K → Inner (Code sat i') s K := by
  rcases isEmpty_or_nonempty (Σ l, S l) with hE | hN
  · refine ⟨id, fun s _ K hK => ?_⟩
    have h : Code sat i = Code sat i' := by
      ext z
      constructor <;> rintro ⟨l, B, f, _⟩ <;> exact (hE.false ⟨l, f⟩).elim
    rwa [← h]
  · have : ∀ l, Countable (S l) := fun l => (hi l).countable
    obtain ⟨e, he⟩ := exists_surjective_nat (Σ l, S l)
    let a : ℕ → ℕ := fun k => (e k).1
    let b : ℕ → ℕ := fun k => i _ (e k).2
    let c : ℕ → ℕ := fun k => i' _ (e k).2
    obtain ⟨r1, ha, hb⟩ := join2 a b
    obtain ⟨r, hr, hc⟩ := join2 r1 c
    refine ⟨r, fun s hs K hK => ?_⟩
    refine key a b c hK (hK.real _ (red_trans ha (red_trans hr hs)))
      (hK.real _ (red_trans hb (red_trans hr hs))) (hK.real _ (red_trans hc hs)) ?_ ?_
    · intro z
      constructor
      · rintro ⟨l, B, f, hf, rfl⟩
        obtain ⟨k, hk⟩ := he ⟨l, f⟩
        have hak : a k = l := by change (e k).1 = _; rw [hk]
        have hbk : b k = i l f := by change i (e k).1 (e k).2 = _; rw [hk]
        have hck : c k = i' l f := by change i' (e k).1 (e k).2 = _; rw [hk]
        refine ⟨_, ⟨l, B, f, hf, rfl⟩, k, B, ?_, ?_⟩
        · rw [hak, hck]
        · rw [hak, hbk]
      · rintro ⟨w, ⟨l, B, f, hf, rfl⟩, k, B', rfl, h⟩
        obtain ⟨h1, h2⟩ := ZFSet.pair_injective h
        obtain ⟨h3, rfl⟩ := ZFSet.pair_injective h1
        have h3 := o_inj h3
        have h2 := o_inj h2
        simp only [a, b, c] at h3 h2 ⊢
        generalize e k = q at h3 h2 ⊢
        obtain ⟨l', f'⟩ := q
        dsimp only at h3 h2 ⊢
        subst h3
        obtain rfl := hi _ h2
        exact ⟨l, B, f, hf, rfl⟩
    · intro k k' h1 h2
      simp only [a, b, c] at h1 h2 ⊢
      generalize e k = q at h1 h2 ⊢
      generalize e k' = q' at h1 h2 ⊢
      obtain ⟨l, f⟩ := q
      obtain ⟨l', f'⟩ := q'
      dsimp only at h1 h2 ⊢
      subst h1
      rw [hi' _ h2]

theorem mod_ne (A : Set ZFSet.{0}) (s : ℕ → ℕ) : (Mod A s).Nonempty :=
  ⟨(0 : Ordinal.{0}).toZFSet, fun _ hK => hK.ord 0⟩

theorem iimt_sub {A A' : Set ZFSet.{0}} (h : ∃ r, ∀ s, Red r s → Mod A s = Mod A' s) :
    IIMT A ⊆ IIMT A' := by
  rintro p ⟨r, hr⟩
  obtain ⟨r', hr'⟩ := h
  obtain ⟨t, h1, h2⟩ := join2 r r'
  exact ⟨t, fun s hs => hr' s (red_trans h2 hs) ▸ hr s (red_trans h1 hs)⟩

theorem cone (A : Set ZFSet.{0}) : ∃ r, ∀ s, Red r s → ∀ p ∈ IIMT A, Valid (Mod A s) p := by
  classical
  haveI : Nonempty Fm := ⟨.eq 0 0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Fm
  obtain ⟨t, ht⟩ := join (fun n => if h : e n ∈ IIMT A then h.choose else id)
  refine ⟨t, fun s hs p hp => ?_⟩
  obtain ⟨n, rfl⟩ := he p
  have h := ht n
  rw [dif_pos hp] at h
  exact hp.choose_spec s (red_trans h hs)

end OMA_Helpers

open OMA_Helpers OMA.S_mo_434670 in
theorem OMA.solution : type_of% @OMA.S_mo_434670.main := by
  intro S sat
  refine ⟨fun i i' hi hi' => ?_, fun i => ⟨cone _, fun p hp => ?_, ?_⟩⟩
  · have hm : ∃ r, ∀ s, Red r s → Mod (Code sat i) s = Mod (Code sat i') s := by
      obtain ⟨r1, h1⟩ := step sat i i' hi hi'
      obtain ⟨r2, h2⟩ := step sat i' i hi' hi
      obtain ⟨r, h3, h4⟩ := join2 r1 r2
      refine ⟨r, fun s hs => Set.Subset.antisymm ?_ ?_⟩
      · exact fun x hx K hK => hx K (h2 s (red_trans h4 hs) K hK)
      · exact fun x hx K hK => hx K (h1 s (red_trans h3 hs) K hK)
    refine ⟨hm, Set.Subset.antisymm (iimt_sub hm) (iimt_sub ?_)⟩
    obtain ⟨r, hr⟩ := hm
    exact ⟨r, fun s hs => (hr s hs).symm⟩
  · obtain ⟨r, hr⟩ := cone (Code sat i)
    exact ⟨r, fun s hs => hp _ (mod_ne _ _) (hr s hs)⟩
  · rintro p ⟨h1, h2⟩
    obtain ⟨r, hr⟩ := cone (Code sat i)
    have hs := hr r (TuringReducible.refl _)
    obtain ⟨x, hx⟩ := mod_ne (Code sat i) r
    exact hs _ h2 (fun _ => x) (fun _ => hx) (hs _ h1 (fun _ => x) (fun _ => hx))
