import OMAStatements.S_mo_444550
import Mathlib

namespace OMA_Helpers
open ZFSet OMA.S_mo_444550
universe u

lemma upd_odd (s : ℕ → ZFSet.{u}) (i : ℕ) (x : ZFSet.{u}) :
    (fun j => Function.update s (2 * i + 1) x (2 * j + 1)) =
      Function.update (fun j => s (2 * j + 1)) i x := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne (by omega)]

lemma upd_even (s : ℕ → ZFSet.{u}) (i : ℕ) (x : ZFSet.{u}) :
    (fun j => {y | y ∈ Function.update s (2 * i + 2) x (2 * j + 2)}) =
      Function.update (fun j => {y | y ∈ s (2 * j + 2)}) i {y | y ∈ x} := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne (by omega)]

lemma upd_odd' (s : ℕ → ZFSet.{u}) (i : ℕ) (x : ZFSet.{u}) :
    (fun j => Function.update s (2 * i + 2) x (2 * j + 1)) = fun j => s (2 * j + 1) := by
  funext j
  rw [Function.update_of_ne (by omega)]

lemma upd_even' (s : ℕ → ZFSet.{u}) (i : ℕ) (x : ZFSet.{u}) :
    (fun j => {y | y ∈ Function.update s (2 * i + 1) x (2 * j + 2)}) =
      fun j => {y | y ∈ s (2 * j + 2)} := by
  funext j
  rw [Function.update_of_ne (by omega)]

lemma sat_sub (a : Ordinal.{u}) (s : ℕ → ZFSet.{u}) (S : ℕ → Set ZFSet.{u}) (i j : ℕ)
    (h : s i ∈ V_ a) : Sat a s S (Fm.sub i j) ↔ s i ⊆ s j := by
  have h1 : i ≠ i + j + 1 := by omega
  have h2 : j ≠ i + j + 1 := by omega
  simp only [Fm.sub, Sat, Function.update_self, Function.update_of_ne h1,
    Function.update_of_ne h2, not_and, not_not]
  constructor
  · intro H z hz
    refine H z ?_ hz
    rw [mem_vonNeumann] at h ⊢
    exact (rank_lt_of_mem hz).trans h
  · intro H z _ hz
    exact H hz

lemma sat_rel (a b : Ordinal.{u}) (hb : b < a) (p : Fm) :
    ∀ (s : ℕ → ZFSet.{u}) (S : ℕ → Set ZFSet.{u}), s 0 = V_ b →
      (Sat a s S p.rel ↔
        Sat b (fun j => s (2 * j + 1)) (fun j => {y | y ∈ s (2 * j + 2)}) p) := by
  induction p with
  | mem i j => intro s S h; simp [Fm.rel, Sat]
  | eq i j => intro s S h; simp [Fm.rel, Sat]
  | cls i j => intro s S h; simp [Fm.rel, Sat]
  | lev i => intro s S h; simp [Fm.rel, Sat]
  | neg p ih => intro s S h; simp only [Fm.rel, Sat]; rw [ih s S h]
  | and p q ih1 ih2 => intro s S h; simp only [Fm.rel, Sat]; rw [ih1 s S h, ih2 s S h]
  | all i p ih =>
    intro s S h
    have h0 : (0 : ℕ) ≠ 2 * i + 1 := by omega
    have key : ∀ x, Sat a (Function.update s (2 * i + 1) x) S p.rel ↔
        Sat b (Function.update (fun j => s (2 * j + 1)) i x)
          (fun j => {y | y ∈ s (2 * j + 2)}) p := by
      intro x
      rw [ih _ S (by rw [Function.update_of_ne h0, h]), upd_odd, upd_even']
    simp only [Fm.rel, Sat, Function.update_self, Function.update_of_ne h0, h, not_and, not_not,
      key]
    constructor
    · intro H x hx
      refine H x ?_ hx
      rw [mem_vonNeumann] at hx ⊢
      exact hx.trans hb
    · intro H x _ hx
      exact H x hx
  | allC i p ih =>
    intro s S h
    have h0 : (0 : ℕ) ≠ 2 * i + 2 := by omega
    have key : ∀ x, Sat a (Function.update s (2 * i + 2) x) S p.rel ↔
        Sat b (fun j => s (2 * j + 1))
          (Function.update (fun j => {y | y ∈ s (2 * j + 2)}) i {y | y ∈ x}) p := by
      intro x
      rw [ih _ S (by rw [Function.update_of_ne h0, h]), upd_odd', upd_even]
    simp only [Fm.rel, Sat, not_and, not_not, key]
    constructor
    · intro H X hX
      have hx : {y | y ∈ ZFSet.sep (fun y => y ∈ X) (V_ b)} = X := by
        ext y
        simp only [Set.mem_setOf_eq, ZFSet.mem_sep]
        exact ⟨fun h => h.2, fun h => ⟨hX y h, h⟩⟩
      have hs : ZFSet.sep (fun y => y ∈ X) (V_ b) ⊆ V_ b := fun y hy => (ZFSet.mem_sep.1 hy).1
      have hm : ZFSet.sep (fun y => y ∈ X) (V_ b) ∈ V_ a := by
        rw [mem_vonNeumann]
        exact (subset_vonNeumann.1 hs).trans_lt hb
      have := H _ hm
      rw [sat_sub _ _ _ _ _ (by rw [Function.update_self]; exact hm), Function.update_self,
        Function.update_of_ne h0, h, hx] at this
      exact this hs
    · intro H x hx hsub
      rw [sat_sub _ _ _ _ _ (by rw [Function.update_self]; exact hx), Function.update_self,
        Function.update_of_ne h0, h] at hsub
      exact H _ (fun y hy => hsub hy)

lemma sat_prime (p : Fm) (hp : Sentence.{u} p) (a : Ordinal.{u}) (s : ℕ → ZFSet.{u})
    (S : ℕ → Set ZFSet.{u}) :
    Sat a s S p.prime ↔ ∀ c < a, ∃ b, c < b ∧ b < a ∧ Holds b p := by
  have h10 : (1 : ℕ) ≠ 0 := by omega
  simp only [Fm.prime, Sat, Function.update_self, Function.update_of_ne h10, not_forall, not_not]
  constructor
  · intro H c hc
    obtain ⟨x, hx, ⟨b, rfl⟩, hcb, hr⟩ := H (V_ c) (by rw [mem_vonNeumann, rank_vonNeumann]; exact hc)
    rw [mem_vonNeumann, rank_vonNeumann] at hx hcb
    rw [sat_rel a b hx p _ _ (by rw [Function.update_self])] at hr
    exact ⟨b, hcb, hx, (hp _ _ _ _ _).1 hr⟩
  · intro H x hx
    rw [mem_vonNeumann] at hx
    obtain ⟨b, h1, h2, h3⟩ := H _ hx
    refine ⟨V_ b, by rw [mem_vonNeumann, rank_vonNeumann]; exact h2, ⟨b, rfl⟩,
      by rw [mem_vonNeumann]; exact h1, ?_⟩
    rw [sat_rel a b h2 p _ _ (by rw [Function.update_self])]
    exact (hp _ _ _ _ _).1 h3

lemma sent_prime (p : Fm) (hp : Sentence.{u} p) : Sentence.{u} p.prime := by
  intro a s t S T
  rw [sat_prime p hp, sat_prime p hp]

lemma fo_rel (p : Fm) : p.rel.FirstOrder := by
  induction p <;> simp_all [Fm.rel, Fm.FirstOrder, Fm.sub]

lemma refl_unb (p : Fm) (hp : Sentence.{u} p) (a : Ordinal.{u}) (hr : Refl a) (h : Holds a p) :
    ∀ c < a, ∃ b, c < b ∧ b < a ∧ Holds b p := by
  intro c hc
  obtain ⟨b, h1, h2, h3⟩ := hr p (V_ c) (by rw [mem_vonNeumann, rank_vonNeumann]; exact hc) ∅
    (by simp) ((hp _ _ _ _ _).1 h)
  rw [mem_vonNeumann, rank_vonNeumann] at h2
  exact ⟨b, h2, h1, (hp _ _ _ _ _).1 h3⟩

lemma sent_iter (p : Fm) (hp : Sentence.{u} p) (n : ℕ) : Sentence.{u} (Fm.prime^[n] p) := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact sent_prime _ ih

lemma holds_iter (p : Fm) (hp : Sentence.{u} p) (a : Ordinal.{u}) (hr : Refl a) (h : Holds a p)
    (n : ℕ) : Holds a (Fm.prime^[n] p) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (sat_prime _ (sent_iter p hp n) a _ _).2 (refl_unb _ (sent_iter p hp n) a hr ih)

lemma conj (p : Fm) (hp : Sentence.{u} p) (n : ℕ) :
    ∃ q : Fm, Sentence.{u} q ∧
      ∀ a : Ordinal.{u}, Holds a q ↔ ∀ m ≤ n, Holds a (Fm.prime^[m] p) := by
  induction n with
  | zero => exact ⟨p, hp, fun a => by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, h⟩ := ih
    refine ⟨.and q (Fm.prime^[n+1] p), ?_, ?_⟩
    · intro a s t S T
      exact and_congr (hq a s t S T) (sent_iter p hp (n+1) a s t S T)
    · intro a
      have : Holds a (.and q (Fm.prime^[n+1] p)) ↔ Holds a q ∧ Holds a (Fm.prime^[n+1] p) := Iff.rfl
      rw [this, h]
      constructor
      · rintro ⟨h1, h2⟩ m hm
        rcases Nat.lt_or_ge n m with h3 | h3
        · obtain rfl : m = n + 1 := by omega
          exact h2
        · exact h1 m h3
      · exact fun H => ⟨fun m hm => H m (by omega), H _ le_rfl⟩

lemma part2 (p : Fm) (hp : Sentence.{u} p) (a : Ordinal.{u}) (hr : Refl a) (h : Holds a p)
    (n : ℕ) : ∀ c < a, ∃ b, c < b ∧ b < a ∧ ∀ m ≤ n, Holds b (Fm.prime^[m] p) := by
  obtain ⟨q, hq, H⟩ := conj p hp n
  intro c hc
  obtain ⟨b, h1, h2, h3⟩ := refl_unb q hq a hr ((H a).2 fun m _ => holds_iter p hp a hr h m) c hc
  exact ⟨b, h1, h2, (H b).1 h3⟩

lemma least (P : Ordinal.{u} → Prop) (h : ∃ a, P a) : ∃ a, P a ∧ ∀ b < a, ¬ P b := by
  obtain ⟨a, h1, h2⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{u})) {a | P a} h
  exact ⟨a, h1, fun b hb hP => h2 b hP hb⟩

end OMA_Helpers

open OMA_Helpers OMA.S_mo_444550 in
theorem OMA.solution : type_of% @OMA.S_mo_444550.main := by
  intro p hp
  refine ⟨⟨sent_prime p hp, ?_, fun a => sat_prime p hp a _ _⟩,
    fun a hr h n => ⟨holds_iter p hp a hr h n, part2 p hp a hr h n⟩, ?_, ?_⟩
  · simp [Fm.prime, Fm.FirstOrder, fo_rel]
  · intro a ha hr h
    obtain ⟨b, h1, h2, h3⟩ := part2 p hp a hr h 1 0 ha
    obtain ⟨d, ⟨hd0, hd⟩, hmin⟩ := least (fun b => 0 < b ∧ Holds b p.prime) ⟨b, h1, h3 1 le_rfl⟩
    refine ⟨d, hd0, ?_, hd, ?_⟩
    · exact (not_lt.1 fun hbd => hmin b hbd ⟨h1, h3 1 le_rfl⟩).trans_lt h2
    · rintro ⟨h4, h5⟩
      obtain ⟨e, he1, he2, he3⟩ := part2 p hp d h5 h4 1 0 hd0
      exact hmin e he2 ⟨he1, he3 1 le_rfl⟩
  · intro h
    obtain ⟨a, ⟨ha, hpa⟩, hmin⟩ := least _ h
    have key : ¬ ∀ c < a, ∃ b, c < b ∧ b < a ∧ Holds b p := by
      intro H
      obtain ⟨b, h1, h2, h3⟩ := H 0 ha
      exact hmin b h2 ⟨h1, h3⟩
    exact ⟨a, ha, hpa, fun H => key ((sat_prime p hp a _ _).1 H),
      fun H => key (refl_unb p hp a H hpa)⟩
