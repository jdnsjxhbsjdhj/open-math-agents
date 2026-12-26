import OMAStatements.S_mo_370121

open OMA.S_mo_370121

namespace OMA.P370121

variable {V : Type} {E : V → V → Prop}

/-! ### Definable predicates -/

def D (E : V → V → Prop) (P : (ℕ → V) → Prop) : Prop := ∃ p, ∀ v, Sat E p v ↔ P v

lemma D_congr {P Q : (ℕ → V) → Prop} (h : D E P) (hPQ : ∀ v, P v ↔ Q v) : D E Q := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v => (hp v).trans (hPQ v)⟩

lemma D_mem (i j : ℕ) : D E fun v => E (v i) (v j) := ⟨.mem i j, fun _ => Iff.rfl⟩
lemma D_eq (i j : ℕ) : D E fun v => v i = v j := ⟨.eq i j, fun _ => Iff.rfl⟩
lemma D_not {P : (ℕ → V) → Prop} (h : D E P) : D E fun v => ¬ P v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.neg p, fun v => not_congr (hp v)⟩
lemma D_and {P Q : (ℕ → V) → Prop} (h : D E P) (h' : D E Q) : D E fun v => P v ∧ Q v := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨.and p q, fun v => and_congr (hp v) (hq v)⟩
lemma D_or {P Q : (ℕ → V) → Prop} (h : D E P) (h' : D E Q) : D E fun v => P v ∨ Q v :=
  D_congr (D_not (D_and (D_not h) (D_not h'))) fun v => by tauto
lemma D_imp {P Q : (ℕ → V) → Prop} (h : D E P) (h' : D E Q) : D E fun v => P v → Q v :=
  D_congr (D_not (D_and h (D_not h'))) fun v => by tauto
lemma D_iff {P Q : (ℕ → V) → Prop} (h : D E P) (h' : D E Q) : D E fun v => (P v ↔ Q v) :=
  D_congr (D_and (D_imp h h') (D_imp h' h)) fun v => by tauto
lemma D_all {P : V → (ℕ → V) → Prop} (h : D E fun v => P (v 0) fun n => v (n + 1)) :
    D E fun v => ∀ x, P x v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.all p, fun v => forall_congr' fun x => hp (cons x v)⟩
lemma D_ex {P : V → (ℕ → V) → Prop} (h : D E fun v => P (v 0) fun n => v (n + 1)) :
    D E fun v => ∃ x, P x v :=
  D_congr (D_not (D_all (P := fun x v => ¬ P x v) (D_not h))) fun v => by
    simp only [not_forall, not_not]

lemma D_Trans (a : ℕ) : D E fun v => Trans E (v a) := by
  unfold OMA.S_mo_370121.Trans
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
lemma D_IsOrd (a : ℕ) : D E fun v => IsOrd E (v a) := by
  unfold IsOrd
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
lemma D_IsUp (a b c : ℕ) : D E fun v => IsUp E (v a) (v b) (v c) := by
  unfold IsUp
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
lemma D_IsPair (a b c : ℕ) : D E fun v => IsPair E (v a) (v b) (v c) := by
  unfold IsPair
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex
lemma D_App (a b c : ℕ) : D E fun v => App E (v a) (v b) (v c) := by
  unfold App
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex
lemma D_IsFun (a b c : ℕ) : D E fun v => IsFun E (v a) (v b) (v c) := by
  unfold IsFun
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex
lemma D_IsInj (a : ℕ) : D E fun v => IsInj E (v a) := by
  unfold IsInj
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
lemma D_IsInductive (a : ℕ) : D E fun v => IsInductive E (v a) := by
  unfold IsInductive
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex
lemma D_IsOmega (a : ℕ) : D E fun v => IsOmega E (v a) := by
  unfold IsOmega
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
lemma D_AgreeOff (a b c d : ℕ) : D E fun v => AgreeOff E (v a) (v b) (v c) (v d) := by
  unfold AgreeOff
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
lemma D_IsClosedFam (a b c : ℕ) : D E fun v => IsClosedFam E (v a) (v b) (v c) := by
  unfold IsClosedFam
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_AgreeOff _ _ _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex
lemma D_IsDef (a b c : ℕ) : D E fun v => IsDef E (v a) (v b) (v c) := by
  unfold IsDef
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_IsClosedFam _ _ _
    | exact D_AgreeOff _ _ _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
lemma D_IsElemOn (a b c : ℕ) : D E fun v => IsElemOn E (v a) (v b) (v c) := by
  unfold IsElemOn
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_IsDef _ _ _
    | exact D_IsClosedFam _ _ _
    | exact D_AgreeOff _ _ _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_iff
    | apply D_imp
    | apply D_all
lemma D_IsElem (a b : ℕ) : D E fun v => IsElem E (v a) (v b) := by
  unfold IsElem
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_IsElemOn _ _ _
    | exact D_IsDef _ _ _
    | exact D_IsClosedFam _ _ _
    | exact D_AgreeOff _ _ _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex
lemma D_IsCrit (a b : ℕ) : D E fun v => IsCrit E (v a) (v b) := by
  unfold IsCrit
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_IsElem _ _
    | exact D_IsElemOn _ _ _
    | exact D_IsDef _ _ _
    | exact D_IsClosedFam _ _ _
    | exact D_AgreeOff _ _ _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex

/-- The critical point is only required to be below `k`. -/
def Proto (E : V → V → Prop) (k : V) : Prop :=
  IsOrd E k ∧ ∀ M, Trans E M → E k M → ∃ j c, IsElem E M j ∧ IsCrit E j c ∧ E c k

lemma D_Proto (a : ℕ) : D E fun v => Proto E (v a) := by
  unfold Proto
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_IsCrit _ _
    | exact D_IsElem _ _
    | exact D_IsElemOn _ _ _
    | exact D_IsDef _ _ _
    | exact D_IsClosedFam _ _ _
    | exact D_AgreeOff _ _ _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex

/-! ### Sets -/

lemma sep (H : IsZF E) (P : V → (ℕ → V) → Prop) (hP : D E fun v => P (v 0) fun n => v (n + 1))
    (a : V) (v : ℕ → V) : ∃ c, ∀ x, E x c ↔ E x a ∧ P x v := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨c, hc⟩ := H.separation p v a
  exact ⟨c, fun x => (hc x).trans (and_congr_right fun _ => hp (cons x v))⟩

lemma repl (H : IsZF E) (P : V → V → (ℕ → V) → Prop)
    (hP : D E fun v => P (v 0) (v 1) fun n => v (n + 2)) (a : V) (v : ℕ → V)
    (h : ∀ x, E x a → ∃! y, P x y v) : ∃ c, ∀ y, E y c ↔ ∃ x, E x a ∧ P x y v := by
  obtain ⟨p, hp⟩ := hP
  have hp' : ∀ x y, Sat E p (cons x (cons y v)) ↔ P x y v := fun x y => hp (cons x (cons y v))
  obtain ⟨c, hc⟩ := H.replacement p v a (by simpa only [hp'] using h)
  exact ⟨c, fun y => by simpa only [hp'] using hc y⟩

noncomputable def up (H : IsZF E) (a b : V) : V := (H.pair a b).choose

lemma mem_up (H : IsZF E) {a b x : V} : E x (up H a b) ↔ x = a ∨ x = b :=
  (H.pair a b).choose_spec x

noncomputable def un (H : IsZF E) (a b : V) : V := (H.union (up H a b)).choose

lemma mem_un (H : IsZF E) {a b x : V} : E x (un H a b) ↔ E x a ∨ E x b := by
  refine ((H.union (up H a b)).choose_spec x).trans ?_
  constructor
  · rintro ⟨y, hy, hx⟩
    rcases (mem_up H).1 hy with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (h | h)
    · exact ⟨a, (mem_up H).2 (Or.inl rfl), h⟩
    · exact ⟨b, (mem_up H).2 (Or.inr rfl), h⟩

noncomputable def pow (H : IsZF E) (a : V) : V := (H.power a).choose

lemma mem_pow (H : IsZF E) {a x : V} : E x (pow H a) ↔ ∀ y, E y x → E y a :=
  (H.power a).choose_spec x

noncomputable def op (H : IsZF E) (a b : V) : V := up H (up H a a) (up H a b)

lemma isUp_iff (H : IsZF E) {z a b : V} : IsUp E z a b ↔ z = up H a b := by
  constructor
  · intro hz
    exact H.ext _ _ fun x => (hz x).trans (mem_up H).symm
  · rintro rfl
    exact fun x => mem_up H

lemma isPair_iff (H : IsZF E) {p a b : V} : IsPair E p a b ↔ p = op H a b := by
  unfold IsPair
  simp only [isUp_iff H]
  constructor
  · rintro ⟨s, t, rfl, rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨_, _, rfl, rfl, rfl⟩

lemma op_inj (H : IsZF E) {a b c d : V} (he : op H a b = op H c d) : a = c ∧ b = d := by
  have mem : ∀ z, (z = up H a a ∨ z = up H a b) ↔ (z = up H c c ∨ z = up H c d) := fun z => by
    rw [← mem_up H, ← mem_up H]
    unfold op at he
    rw [he]
  have hac : a = c := by
    have h1 : E c (up H a a) := by
      rcases (mem _).1 (Or.inl rfl) with h1 | h1 <;> rw [h1] <;> exact (mem_up H).2 (Or.inl rfl)
    rcases (mem_up H).1 h1 with h | h <;> exact h.symm
  subst hac
  refine ⟨rfl, ?_⟩
  have h1 : b = a ∨ b = d := by
    have hb : E b (up H a b) := (mem_up H).2 (Or.inr rfl)
    rcases (mem _).1 (Or.inr rfl) with e | e
    · rw [e] at hb
      exact Or.inl (((mem_up H).1 hb).elim id id)
    · rw [e] at hb
      exact (mem_up H).1 hb
  have h2 : d = a ∨ d = b := by
    have hb : E d (up H a d) := (mem_up H).2 (Or.inr rfl)
    rcases (mem _).2 (Or.inr rfl) with e | e
    · rw [e] at hb
      exact Or.inl (((mem_up H).1 hb).elim id id)
    · rw [e] at hb
      exact (mem_up H).1 hb
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact h1.trans h2.symm
    · exact h2.symm
  · exact h1

lemma app_iff (H : IsZF E) {f x y : V} : App E f x y ↔ E (op H x y) f := by
  unfold App
  simp only [isPair_iff H]
  constructor
  · rintro ⟨_, h, rfl⟩
    exact h
  · intro h
    exact ⟨_, h, rfl⟩

lemma ex_rel (H : IsZF E) (Q : V → V → (ℕ → V) → Prop)
    (hQ : D E fun v => Q (v 1) (v 0) fun n => v (n + 5)) (A B : V) (v : ℕ → V) :
    ∃ r, (∀ p, E p r → ∃ x y, E x A ∧ E y B ∧ IsPair E p x y) ∧
      ∀ x y, App E r x y ↔ E x A ∧ E y B ∧ Q x y v := by
  obtain ⟨r, hr⟩ : ∃ r, ∀ p, E p r ↔ E p (pow H (pow H (un H A B))) ∧
      ∃ x y, E x A ∧ E y B ∧ IsPair E p x y ∧ Q x y v :=
    sep H (fun p v => ∃ x y, E x (v 0) ∧ E y (v 1) ∧ IsPair E p x y ∧ Q x y fun n => v (n + 2))
      (D_ex (D_ex (D_and (D_mem _ _) (D_and (D_mem _ _) (D_and (D_IsPair _ _ _) hQ)))))
      (pow H (pow H (un H A B))) (cons A (cons B v))
  refine ⟨r, fun p hp => ?_, fun x y => ?_⟩
  · obtain ⟨x, y, hx, hy, h, -⟩ := ((hr p).1 hp).2
    exact ⟨x, y, hx, hy, h⟩
  · rw [app_iff H, hr]
    constructor
    · rintro ⟨-, x', y', hx, hy, hp, hq⟩
      obtain ⟨rfl, rfl⟩ := op_inj H ((isPair_iff H).1 hp)
      exact ⟨hx, hy, hq⟩
    · rintro ⟨hx, hy, hq⟩
      refine ⟨?_, x, y, hx, hy, (isPair_iff H).2 rfl, hq⟩
      rw [mem_pow H]
      intro z hz
      rw [mem_pow H]
      intro u hu
      rw [mem_un H]
      rcases (mem_up H).1 hz with rfl | rfl
      · rcases (mem_up H).1 hu with rfl | rfl <;> exact Or.inl hx
      · rcases (mem_up H).1 hu with rfl | rfl
        · exact Or.inl hx
        · exact Or.inr hy

/-! ### Foundation and ordinals -/

lemma min (H : IsZF E) (P : V → (ℕ → V) → Prop) (hP : D E fun v => P (v 0) fun n => v (n + 1))
    (a : V) (v : ℕ → V) (h : ∃ x, E x a ∧ P x v) :
    ∃ x, E x a ∧ P x v ∧ ∀ y, E y x → E y a → ¬ P y v := by
  obtain ⟨c, hc⟩ := sep H P hP a v
  obtain ⟨x, hx, hm⟩ := H.found c (h.imp fun x hx => (hc x).2 hx)
  exact ⟨x, ((hc x).1 hx).1, ((hc x).1 hx).2, fun y hy hya hPy => hm y hy ((hc y).2 ⟨hya, hPy⟩)⟩

lemma cyc4 (H : IsZF E) {a b c d : V} (h1 : E a b) (h2 : E b c) (h3 : E c d) (h4 : E d a) :
    False := by
  have hm : ∀ x, E x (un H (up H a b) (up H c d)) ↔ (x = a ∨ x = b) ∨ (x = c ∨ x = d) := fun x => by
    rw [mem_un H, mem_up H, mem_up H]
  obtain ⟨x, hx, hmin⟩ := H.found (un H (up H a b) (up H c d)) ⟨a, (hm a).2 (Or.inl (Or.inl rfl))⟩
  rcases (hm x).1 hx with (rfl | rfl) | (rfl | rfl)
  · exact hmin d h4 ((hm d).2 (Or.inr (Or.inr rfl)))
  · exact hmin a h1 ((hm a).2 (Or.inl (Or.inl rfl)))
  · exact hmin b h2 ((hm b).2 (Or.inl (Or.inr rfl)))
  · exact hmin c h3 ((hm c).2 (Or.inr (Or.inl rfl)))

lemma cyc3 (H : IsZF E) {a b c : V} (h1 : E a b) (h2 : E b c) (h3 : E c a) : False := by
  have hm : ∀ x, E x (un H (up H a b) (up H c c)) ↔ (x = a ∨ x = b) ∨ (x = c ∨ x = c) := fun x => by
    rw [mem_un H, mem_up H, mem_up H]
  obtain ⟨x, hx, hmin⟩ := H.found (un H (up H a b) (up H c c)) ⟨a, (hm a).2 (Or.inl (Or.inl rfl))⟩
  rcases (hm x).1 hx with (rfl | rfl) | (rfl | rfl)
  · exact hmin c h3 ((hm c).2 (Or.inr (Or.inr rfl)))
  · exact hmin a h1 ((hm a).2 (Or.inl (Or.inl rfl)))
  · exact hmin b h2 ((hm b).2 (Or.inl (Or.inr rfl)))
  · exact hmin b h2 ((hm b).2 (Or.inl (Or.inr rfl)))

lemma asymm (H : IsZF E) {a b : V} (h1 : E a b) (h2 : E b a) : False := cyc4 H h1 h2 h1 h2
lemma irrefl (H : IsZF E) {a : V} (h1 : E a a) : False := cyc4 H h1 h1 h1 h1

lemma ord_mem {a b : V} (ha : IsOrd E a) (hb : E b a) : IsOrd E b :=
  ⟨ha.2 b hb, fun y hy => ha.2 y (ha.1 b hb y hy)⟩

lemma trans_succ (H : IsZF E) {a : V} (ha : Trans E a) : Trans E (un H a (up H a a)) := by
  intro y hy z hz
  rw [mem_un H, mem_up H] at hy ⊢
  rcases hy with hy | rfl | rfl
  · exact Or.inl (ha y hy z hz)
  · exact Or.inl hz
  · exact Or.inl hz

lemma mem_succ (H : IsZF E) {a x : V} : E x (un H a (up H a a)) ↔ E x a ∨ x = a := by
  rw [mem_un H, mem_up H, or_self]

lemma ord_succ (H : IsZF E) {a : V} (ha : IsOrd E a) : IsOrd E (un H a (up H a a)) := by
  refine ⟨trans_succ H ha.1, fun y hy => ?_⟩
  rcases (mem_succ H).1 hy with h | rfl
  · exact ha.2 y h
  · exact ha.1

lemma tri (H : IsZF E) {a b : V} (ha : IsOrd E a) (hb : IsOrd E b) : E a b ∨ a = b ∨ E b a := by
  by_contra hcon
  obtain ⟨x, hx, ⟨z, hz, hxz⟩, hxm⟩ : ∃ x, E x (un H a (up H a a)) ∧
      (∃ z, E z (un H b (up H b b)) ∧ ¬ (E x z ∨ x = z ∨ E z x)) ∧
      ∀ y, E y x → E y (un H a (up H a a)) →
        ¬ ∃ z, E z (un H b (up H b b)) ∧ ¬ (E y z ∨ y = z ∨ E z y) :=
    min H (fun x v => ∃ z, E z (v 0) ∧ ¬ (E x z ∨ x = z ∨ E z x)) (by
    repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_Proto _
    | exact D_IsCrit _ _
    | exact D_IsElem _ _
    | exact D_IsElemOn _ _ _
    | exact D_IsDef _ _ _
    | exact D_IsClosedFam _ _ _
    | exact D_AgreeOff _ _ _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex) _
      (cons (un H b (up H b b)) fun _ => b)
      ⟨a, (mem_succ H).2 (Or.inr rfl), b, (mem_succ H).2 (Or.inr rfl), hcon⟩
  obtain ⟨y, hy, hxy, hym⟩ : ∃ y, E y (un H b (up H b b)) ∧ ¬ (E x y ∨ x = y ∨ E y x) ∧
      ∀ z, E z y → E z (un H b (up H b b)) → ¬ ¬ (E x z ∨ x = z ∨ E z x) :=
    min H (fun y v => ¬ (E (v 0) y ∨ v 0 = y ∨ E y (v 0))) (by
    repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_Proto _
    | exact D_IsCrit _ _
    | exact D_IsElem _ _
    | exact D_IsElemOn _ _ _
    | exact D_IsDef _ _ _
    | exact D_IsClosedFam _ _ _
    | exact D_AgreeOff _ _ _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_or
    | apply D_not) _ (cons x fun _ => x)
      ⟨z, hz, hxz⟩
  apply hxy
  refine Or.inr (Or.inl (H.ext _ _ fun u => ⟨fun hu => ?_, fun hu => ?_⟩))
  · have h1 := hxm u hu (trans_succ H ha.1 x hx u hu)
    by_contra huy
    refine h1 ⟨y, hy, ?_⟩
    rintro (h | rfl | h)
    · exact huy h
    · exact hxy (Or.inr (Or.inr hu))
    · refine hxy (Or.inr (Or.inr ?_))
      exact (ord_mem (ord_succ H ha) hx).1 u hu y h
  · have h1 := not_not.1 (hym u hu (trans_succ H hb.1 y hy u hu))
    rcases h1 with h | rfl | h
    · refine absurd (Or.inl ?_) hxy
      exact (ord_mem (ord_succ H hb) hy).1 u hu x h
    · exact absurd (Or.inl hu) hxy
    · exact h

/-! ### Functions -/

open Classical in
noncomputable def ap (E : V → V → Prop) (s i : V) : V :=
  if h : ∃ y, App E s i y then h.choose else s

lemma app_ap {s i A B : V} (hs : IsFun E s A B) (hi : E i A) : App E s i (ap E s i) := by
  obtain ⟨y, hy, -⟩ := hs.2 i hi
  have h : ∃ y, App E s i y := ⟨y, hy⟩
  unfold ap
  rw [dif_pos h]
  exact h.choose_spec

lemma fun_mem (H : IsZF E) {s x y A B : V} (hs : IsFun E s A B) (h : App E s x y) :
    E x A ∧ E y B := by
  obtain ⟨x', y', hx, hy, hp⟩ := hs.1 _ ((app_iff H).1 h)
  obtain ⟨rfl, rfl⟩ := op_inj H ((isPair_iff H).1 hp)
  exact ⟨hx, hy⟩

lemma ap_eq (H : IsZF E) {s x y A B : V} (hs : IsFun E s A B) (h : App E s x y) : ap E s x = y := by
  obtain ⟨hx, -⟩ := fun_mem H hs h
  obtain ⟨z, -, hz⟩ := hs.2 x hx
  rw [hz y h, hz _ (app_ap hs hx)]

lemma ap_mem (H : IsZF E) {s i A B : V} (hs : IsFun E s A B) (hi : E i A) : E (ap E s i) B :=
  (fun_mem H hs (app_ap hs hi)).2

lemma mkfun (H : IsZF E) (Q : V → V → (ℕ → V) → Prop)
    (hQ : D E fun v => Q (v 1) (v 0) fun n => v (n + 5)) (A B : V) (v : ℕ → V)
    (h : ∀ x, E x A → ∃ y, E y B ∧ Q x y v ∧ ∀ z, E z B → Q x z v → z = y) :
    ∃ f, IsFun E f A B ∧ ∀ x y, App E f x y ↔ E x A ∧ E y B ∧ Q x y v := by
  obtain ⟨r, hr, hr'⟩ := ex_rel H Q hQ A B v
  refine ⟨r, ⟨hr, fun x hx => ?_⟩, hr'⟩
  obtain ⟨y, hy, hxy, hu⟩ := h x hx
  refine ⟨y, (hr' x y).2 ⟨hx, hy, hxy⟩, fun z hz => ?_⟩
  obtain ⟨-, hzB, hzQ⟩ := (hr' x z).1 hz
  exact hu z hzB hzQ


/-! ### Definable sets of assignments -/

lemma ex_funspace (H : IsZF E) (w M : V) : ∃ F, ∀ s, E s F ↔ IsFun E s w M := by
  obtain ⟨F, hF⟩ : ∃ F, ∀ s, E s F ↔ E s (pow H (pow H (pow H (un H w M)))) ∧ IsFun E s w M :=
    sep H (fun s v => IsFun E s (v 0) (v 1)) (D_IsFun _ _ _) _ (cons w (cons M fun _ => M))
  refine ⟨F, fun s => (hF s).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
  rw [mem_pow H]
  intro p hp
  obtain ⟨x, y, hx, hy, hxy⟩ := h.1 p hp
  rw [isPair_iff H] at hxy
  subst hxy
  rw [mem_pow H]
  intro z hz
  rw [mem_pow H]
  intro u hu
  rw [mem_un H]
  rcases (mem_up H).1 hz with rfl | rfl
  · rcases (mem_up H).1 hu with rfl | rfl <;> exact Or.inl hx
  · rcases (mem_up H).1 hu with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hy

/-- `Q` defines a definable set of assignments. -/
def DefP (E : V → V → Prop) (w M : V) (Q : V → Prop) : Prop :=
  ∃ r, IsDef E w M r ∧ ∀ s, E s r ↔ IsFun E s w M ∧ Q s

lemma dp_congr {w M : V} {Q Q' : V → Prop} (h : DefP E w M Q)
    (hQ : ∀ s, IsFun E s w M → (Q s ↔ Q' s)) : DefP E w M Q' := by
  obtain ⟨r, hr, hr'⟩ := h
  exact ⟨r, hr, fun s => (hr' s).trans (and_congr_right (hQ s))⟩

lemma app2 (H : IsZF E) {w M s i j : V} (hs : IsFun E s w M) (hi : E i w) (hj : E j w) :
    (∃ x y, App E s i x ∧ App E s j y ∧ E x y) ↔ E (ap E s i) (ap E s j) := by
  constructor
  · rintro ⟨x, y, h1, h2, h3⟩
    rwa [ap_eq H hs h1, ap_eq H hs h2]
  · intro h
    exact ⟨_, _, app_ap hs hi, app_ap hs hj, h⟩

lemma app2_eq (H : IsZF E) {w M s i j : V} (hs : IsFun E s w M) (hi : E i w) (hj : E j w) :
    (∃ x, App E s i x ∧ App E s j x) ↔ ap E s i = ap E s j := by
  constructor
  · rintro ⟨x, h1, h2⟩
    rw [ap_eq H hs h1, ap_eq H hs h2]
  · intro h
    refine ⟨_, app_ap hs hi, ?_⟩
    rw [h]
    exact app_ap hs hj

lemma dp_mem (H : IsZF E) {w M i j : V} (hi : E i w) (hj : E j w) :
    DefP E w M fun s => E (ap E s i) (ap E s j) := by
  obtain ⟨F, hF⟩ := ex_funspace H w M
  obtain ⟨r, hr⟩ : ∃ r, ∀ s, E s r ↔ E s F ∧ ∃ x y, App E s i x ∧ App E s j y ∧ E x y :=
    sep H (fun s v => ∃ x y, App E s (v 0) x ∧ App E s (v 1) y ∧ E x y) (by
    repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_Proto _
    | exact D_IsCrit _ _
    | exact D_IsElem _ _
    | exact D_IsElemOn _ _ _
    | exact D_IsDef _ _ _
    | exact D_IsClosedFam _ _ _
    | exact D_AgreeOff _ _ _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex) _
      (cons i (cons j fun _ => j))
  refine ⟨r, fun G hG => hG.1 i j r hi hj fun s => by rw [hr, hF], fun s => ?_⟩
  rw [hr, hF]
  exact and_congr_right fun hs => app2 H hs hi hj

lemma dp_eq (H : IsZF E) {w M i j : V} (hi : E i w) (hj : E j w) :
    DefP E w M fun s => ap E s i = ap E s j := by
  obtain ⟨F, hF⟩ := ex_funspace H w M
  obtain ⟨r, hr⟩ : ∃ r, ∀ s, E s r ↔ E s F ∧ ∃ x, App E s i x ∧ App E s j x :=
    sep H (fun s v => ∃ x, App E s (v 0) x ∧ App E s (v 1) x) (by
    repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_Proto _
    | exact D_IsCrit _ _
    | exact D_IsElem _ _
    | exact D_IsElemOn _ _ _
    | exact D_IsDef _ _ _
    | exact D_IsClosedFam _ _ _
    | exact D_AgreeOff _ _ _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex) _
      (cons i (cons j fun _ => j))
  refine ⟨r, fun G hG => hG.2.1 i j r hi hj fun s => by rw [hr, hF], fun s => ?_⟩
  rw [hr, hF]
  exact and_congr_right fun hs => app2_eq H hs hi hj

lemma dp_not (H : IsZF E) {w M : V} {Q : V → Prop} (h : DefP E w M Q) :
    DefP E w M fun s => ¬ Q s := by
  obtain ⟨F, hF⟩ := ex_funspace H w M
  obtain ⟨q, hq, hq'⟩ := h
  obtain ⟨r, hr⟩ : ∃ r, ∀ s, E s r ↔ E s F ∧ ¬ E s q :=
    sep H (fun s v => ¬ E s (v 0)) (D_not (D_mem _ _)) _ (cons q fun _ => q)
  refine ⟨r, fun G hG => hG.2.2.1 q r (hq G hG) fun s => by rw [hr, hF], fun s => ?_⟩
  rw [hr, hF, hq']
  tauto

lemma dp_and (H : IsZF E) {w M : V} {Q Q' : V → Prop} (h : DefP E w M Q) (h' : DefP E w M Q') :
    DefP E w M fun s => Q s ∧ Q' s := by
  obtain ⟨q, hq, hq'⟩ := h
  obtain ⟨p, hp, hp'⟩ := h'
  obtain ⟨r, hr⟩ : ∃ r, ∀ s, E s r ↔ E s q ∧ E s p :=
    sep H (fun s v => E s (v 0)) (D_mem _ _) _ (cons p fun _ => p)
  refine ⟨r, fun G hG => hG.2.2.2.1 q p r (hq G hG) (hp G hG) hr, fun s => ?_⟩
  rw [hr, hq', hp']
  tauto

lemma dp_ex (H : IsZF E) {w M i : V} (hi : E i w) {Q : V → Prop} (h : DefP E w M Q) :
    DefP E w M fun s => ∃ t, IsFun E t w M ∧ Q t ∧ AgreeOff E w i s t := by
  obtain ⟨F, hF⟩ := ex_funspace H w M
  obtain ⟨q, hq, hq'⟩ := h
  obtain ⟨r, hr⟩ : ∃ r, ∀ s, E s r ↔ E s F ∧ ∃ t, E t q ∧ AgreeOff E w i s t :=
    sep H (fun s v => ∃ t, E t (v 0) ∧ AgreeOff E (v 1) (v 2) s t)
      (D_ex (D_and (D_mem _ _) (D_AgreeOff _ _ _ _))) _ (cons q (cons w (cons i fun _ => q)))
  refine ⟨r, fun G hG => hG.2.2.2.2 i q r hi (hq G hG) fun s => by rw [hr, hF], fun s => ?_⟩
  rw [hr, hF]
  refine and_congr_right fun _ => exists_congr fun t => ?_
  rw [hq', and_assoc]

lemma agree_ap (H : IsZF E) {w M M' k s t i : V} (hs : IsFun E s w M) (ht : IsFun E t w M')
    (h : AgreeOff E w k s t) (hi : E i w) (hk : ¬ i = k) : ap E t i = ap E s i :=
  ap_eq H ht ((h i hi hk _).1 (app_ap hs hi))

lemma ex_upd (H : IsZF E) {w M s k a : V} (hs : IsFun E s w M) (hk : E k w) (ha : E a M) :
    ∃ t, IsFun E t w M ∧ ap E t k = a ∧ AgreeOff E w k s t := by
  obtain ⟨t, ht, ht'⟩ : ∃ t, IsFun E t w M ∧ ∀ x y, App E t x y ↔ E x w ∧ E y M ∧
      ((x = k ∧ y = a) ∨ (¬ x = k ∧ App E s x y)) :=
    mkfun H (fun x y v => (x = v 0 ∧ y = v 1) ∨ (¬ x = v 0 ∧ App E (v 2) x y))
      (D_or (D_and (D_eq _ _) (D_eq _ _)) (D_and (D_not (D_eq _ _)) (D_App _ _ _))) w M
      (cons k (cons a (cons s fun _ => s))) (fun x hx => by
        change ∃ y, E y M ∧ ((x = k ∧ y = a) ∨ (¬ x = k ∧ App E s x y)) ∧
          ∀ z, E z M → ((x = k ∧ z = a) ∨ (¬ x = k ∧ App E s x z)) → z = y
        by_cases h : x = k
        · refine ⟨a, ha, Or.inl ⟨h, rfl⟩, ?_⟩
          rintro z - (⟨-, hz⟩ | ⟨hz, -⟩)
          · exact hz
          · exact absurd h hz
        · refine ⟨ap E s x, ap_mem H hs hx, Or.inr ⟨h, app_ap hs hx⟩, ?_⟩
          rintro z - (⟨hz, -⟩ | ⟨-, hz⟩)
          · exact absurd hz h
          · exact (ap_eq H hs hz).symm)
  refine ⟨t, ht, ap_eq H ht ((ht' k a).2 ⟨hk, ha, Or.inl ⟨rfl, rfl⟩⟩), fun i hi hik x => ?_⟩
  rw [ht']
  constructor
  · intro h
    exact ⟨hi, (fun_mem H hs h).2, Or.inr ⟨hik, h⟩⟩
  · rintro ⟨-, -, (⟨h, -⟩ | ⟨-, h⟩)⟩
    · exact absurd h hik
    · exact h

lemma ex_const (H : IsZF E) (w : V) {M a : V} (ha : E a M) :
    ∃ s, IsFun E s w M ∧ ∀ i, E i w → ap E s i = a := by
  obtain ⟨t, ht, ht'⟩ : ∃ t, IsFun E t w M ∧ ∀ x y, App E t x y ↔ E x w ∧ E y M ∧ y = a :=
    mkfun H (fun x y v => y = v 0) (D_eq _ _) w M (cons a fun _ => a)
      (fun x hx => ⟨a, ha, rfl, fun z _ hz => hz⟩)
  exact ⟨t, ht, fun i hi => ap_eq H ht ((ht' i a).2 ⟨hi, ha, rfl⟩)⟩

/-- There are at least two variables. -/
def Two (E : V → V → Prop) (w : V) : Prop := ∃ a b, E a w ∧ E b w ∧ ¬ a = b

lemma two_of_omega {w : V} (hw : IsOmega E w) : Two E w := by
  obtain ⟨⟨e, he, he'⟩, h⟩ := hw.1
  obtain ⟨y, hy, hy'⟩ := h e he
  refine ⟨e, y, he, hy, ?_⟩
  rintro rfl
  exact he' e ((hy' e).2 (Or.inr rfl))

lemma fresh {w : V} (hw : Two E w) (i : V) : ∃ k, E k w ∧ ¬ i = k := by
  obtain ⟨a, b, ha, hb, hab⟩ := hw
  by_cases h : i = a
  · exact ⟨b, hb, fun h' => hab (h.symm.trans h')⟩
  · exact ⟨a, ha, h⟩

/-- `R` is a definable predicate on `M`, in every variable. -/
def Def1 (E : V → V → Prop) (w M : V) (R : V → Prop) : Prop :=
  ∀ i, E i w → DefP E w M fun s => R (ap E s i)

lemma d1_congr (H : IsZF E) {w M : V} {R R' : V → Prop} (h : Def1 E w M R)
    (hR : ∀ x, E x M → (R x ↔ R' x)) : Def1 E w M R' :=
  fun i hi => dp_congr (h i hi) fun _ hs => hR _ (ap_mem H hs hi)

lemma d1_not (H : IsZF E) {w M : V} {R : V → Prop} (h : Def1 E w M R) :
    Def1 E w M fun x => ¬ R x := fun i hi => dp_not H (h i hi)

lemma d1_and (H : IsZF E) {w M : V} {R R' : V → Prop} (h : Def1 E w M R) (h' : Def1 E w M R') :
    Def1 E w M fun x => R x ∧ R' x := fun i hi => dp_and H (h i hi) (h' i hi)

lemma d1_true (H : IsZF E) (w M : V) : Def1 E w M fun _ => True := fun i hi =>
  dp_congr (dp_eq H hi hi) fun _ _ => by simp

lemma d1_in (H : IsZF E) {w M : V} (hw : Two E w) {R : V → Prop} (h : Def1 E w M R) :
    Def1 E w M fun x => ∃ z, E z M ∧ R z ∧ E x z := by
  intro i hi
  obtain ⟨k, hk, hik⟩ := fresh hw i
  refine dp_congr (dp_ex H hk (dp_and H (dp_mem H hi hk) (h k hk))) fun s hs => ?_
  constructor
  · rintro ⟨t, ht, ⟨h1, h2⟩, hag⟩
    rw [agree_ap H hs ht hag hi hik] at h1
    exact ⟨_, ap_mem H ht hk, h2, h1⟩
  · rintro ⟨z, hz, h1, h2⟩
    obtain ⟨t, ht, htk, hag⟩ := ex_upd H hs hk hz
    refine ⟨t, ht, ⟨?_, ?_⟩, hag⟩
    · rw [agree_ap H hs ht hag hi hik, htk]
      exact h2
    · rw [htk]
      exact h1

lemma d1_mem (H : IsZF E) {w M a : V} (hw : Two E w) (ha : E a M) (h : Def1 E w M (· = a)) :
    Def1 E w M (E · a) := by
  refine d1_congr H (d1_in H hw h) fun x _ => ⟨?_, fun hx => ⟨a, ha, rfl, hx⟩⟩
  rintro ⟨_, -, rfl, hx⟩
  exact hx

/-- An element which is the only one that does not belong to an element is definable. -/
lemma d1_top (H : IsZF E) {w M P : V} (hw : Two E w)
    (h1 : ∀ x, E x M → ¬ x = P → ∃ z, E z M ∧ E x z) (h2 : ∀ z, E z M → ¬ E P z) :
    Def1 E w M (· = P) := by
  refine d1_congr H (d1_not H (d1_in H hw (d1_true H w M))) fun x hx => ⟨fun h => ?_, ?_⟩
  · by_contra hne
    obtain ⟨z, hz, hxz⟩ := h1 x hx hne
    exact h ⟨z, hz, trivial, hxz⟩
  · rintro rfl ⟨z, hz, -, hxz⟩
    exact h2 z hz hxz

/-! ### Elementary embeddings -/

lemma pres (H : IsZF E) {w M j : V} (hj : IsElemOn E w M j) {Q : V → Prop} (hQ : DefP E w M Q)
    {s t : V} (hs : IsFun E s w M) (ht : IsFun E t w M)
    (h : ∀ i, E i w → ap E t i = ap E j (ap E s i)) : Q s ↔ Q t := by
  obtain ⟨r, hr, hr'⟩ := hQ
  have := hj.2 r hr s t hs ht fun i x y hi hx hy => by
    have h1 := app_ap ht hi
    rw [h i hi, ap_eq H hs hx, ap_eq H hj.1 hy] at h1
    exact h1
  rw [hr', hr'] at this
  exact ⟨fun h => (this.1 ⟨hs, h⟩).2, fun h => (this.2 ⟨ht, h⟩).2⟩

lemma pres1 (H : IsZF E) {w M j : V} (hw : Two E w) (hj : IsElemOn E w M j) {R : V → Prop}
    (hR : Def1 E w M R) {x : V} (hx : E x M) : R x ↔ R (ap E j x) := by
  obtain ⟨i, -, hi, -⟩ := hw
  obtain ⟨s, hs, hs'⟩ := ex_const H w hx
  obtain ⟨t, ht, ht'⟩ := ex_const H w (ap_mem H hj.1 hx)
  have := pres H hj (hR i hi) hs ht fun k hk => by rw [ht' k hk, hs' k hk]
  simpa only [hs' i hi, ht' i hi] using this

lemma fixed (H : IsZF E) {w M j a : V} (hw : Two E w) (hj : IsElemOn E w M j) (ha : E a M)
    (h : Def1 E w M (· = a)) : ap E j a = a := (pres1 H hw hj h ha).1 rfl

lemma ex_two (H : IsZF E) {w M j x y : V} (hw : Two E w) (hj : IsFun E j M M) (hx : E x M)
    (hy : E y M) : ∃ i k s t, E i w ∧ E k w ∧ IsFun E s w M ∧ IsFun E t w M ∧
      ap E s i = x ∧ ap E s k = y ∧ ap E t i = ap E j x ∧ ap E t k = ap E j y ∧
      ∀ l, E l w → ap E t l = ap E j (ap E s l) := by
  obtain ⟨i, k, hi, hk, hik⟩ := hw
  obtain ⟨s, hs, hs'⟩ := ex_const H w hx
  obtain ⟨t, ht, ht'⟩ := ex_const H w (ap_mem H hj hx)
  obtain ⟨s1, hs1, hsk, hsa⟩ := ex_upd H hs hk hy
  obtain ⟨t1, ht1, htk, hta⟩ := ex_upd H ht hk (ap_mem H hj hy)
  have h1 : ∀ l, E l w → ¬ l = k → ap E s1 l = x := fun l hl hlk => by
    rw [agree_ap H hs hs1 hsa hl hlk, hs' l hl]
  have h2 : ∀ l, E l w → ¬ l = k → ap E t1 l = ap E j x := fun l hl hlk => by
    rw [agree_ap H ht ht1 hta hl hlk, ht' l hl]
  refine ⟨i, k, s1, t1, hi, hk, hs1, ht1, h1 i hi hik, hsk, h2 i hi hik, htk, fun l hl => ?_⟩
  by_cases hlk : l = k
  · rw [hlk, htk, hsk]
  · rw [h1 l hl hlk, h2 l hl hlk]

lemma pres_mem (H : IsZF E) {w M j x y : V} (hw : Two E w) (hj : IsElemOn E w M j) (hx : E x M)
    (hy : E y M) : E x y ↔ E (ap E j x) (ap E j y) := by
  obtain ⟨i, k, s, t, hi, hk, hs, ht, h1, h2, h3, h4, h⟩ := ex_two H hw hj.1 hx hy
  have := pres H hj (dp_mem H hi hk) hs ht h
  rwa [h1, h2, h3, h4] at this

lemma pres_inj (H : IsZF E) {w M j x y : V} (hw : Two E w) (hj : IsElemOn E w M j) (hx : E x M)
    (hy : E y M) (hxy : ap E j x = ap E j y) : x = y := by
  obtain ⟨i, k, s, t, hi, hk, hs, ht, h1, h2, h3, h4, h⟩ := ex_two H hw hj.1 hx hy
  have := pres H hj (dp_eq H hi hk) hs ht h
  rw [h1, h2, h3, h4] at this
  exact this.2 hxy

lemma fun_mono {s w N M : V} (h : ∀ x, E x N → E x M) (hs : IsFun E s w N) : IsFun E s w M :=
  ⟨fun p hp => by
    obtain ⟨x, y, hx, hy, hp⟩ := hs.1 p hp
    exact ⟨x, y, hx, h y hy, hp⟩, hs.2⟩

/-- The family of the sets of assignments into `N` that are definable in `M`. -/
lemma rel_closed (H : IsZF E) {w M N : V} (hw : Two E w) (hNM : E N M)
    (hsub : ∀ x, E x N → E x M) (hN : Def1 E w M (· = N)) :
    ∃ G, IsClosedFam E w N G ∧ ∀ r, E r G → ∃ Q, DefP E w M Q ∧
      ∀ s, IsFun E s w N → (E s r ↔ Q s) := by
  obtain ⟨F, hF⟩ := ex_funspace H w N
  obtain ⟨G, hG⟩ : ∃ G, ∀ r, E r G ↔ E r (pow H F) ∧ ∃ R, IsDef E w M R ∧
      (∀ s, E s R → IsFun E s w M) ∧ ∀ s, IsFun E s w N → (E s r ↔ E s R) :=
    sep H (fun r v => ∃ R, IsDef E (v 0) (v 1) R ∧
      (∀ s, E s R → IsFun E s (v 0) (v 1)) ∧ ∀ s, IsFun E s (v 0) (v 2) → (E s r ↔ E s R))
      (by
    repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_Proto _
    | exact D_IsCrit _ _
    | exact D_IsElem _ _
    | exact D_IsElemOn _ _ _
    | exact D_IsDef _ _ _
    | exact D_IsClosedFam _ _ _
    | exact D_AgreeOff _ _ _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex) _ (cons w (cons M (cons N fun _ => N)))
  have conv : ∀ r, E r G ↔ (∀ s, E s r → IsFun E s w N) ∧ ∃ Q, DefP E w M Q ∧
      ∀ s, IsFun E s w N → (E s r ↔ Q s) := by
    intro r
    rw [hG, mem_pow H]
    simp only [hF]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨R, hR, hR', h⟩
      exact ⟨fun s => E s R, ⟨R, hR, fun s => ⟨fun hs => ⟨hR' s hs, hs⟩, fun hs => hs.2⟩⟩, h⟩
    · rintro ⟨Q, ⟨R, hR, hR'⟩, h⟩
      refine ⟨R, hR, fun s hs => ((hR' s).1 hs).1, fun s hs => ?_⟩
      rw [h s hs, hR']
      exact ⟨fun h => ⟨fun_mono hsub hs, h⟩, fun h => h.2⟩
  refine ⟨G, ⟨?_, ?_, ?_, ?_, ?_⟩, fun r hr => ((conv r).1 hr).2⟩
  · intro i j r hi hj hr
    refine (conv r).2 ⟨fun s hs => ((hr s).1 hs).1, _, dp_mem H hi hj, fun s hs => ?_⟩
    rw [hr, app2 H hs hi hj]
    exact and_iff_right hs
  · intro i j r hi hj hr
    refine (conv r).2 ⟨fun s hs => ((hr s).1 hs).1, _, dp_eq H hi hj, fun s hs => ?_⟩
    rw [hr, app2_eq H hs hi hj]
    exact and_iff_right hs
  · intro q r hq hr
    obtain ⟨-, Q, hQ, h⟩ := (conv q).1 hq
    refine (conv r).2 ⟨fun s hs => ((hr s).1 hs).1, _, dp_not H hQ, fun s hs => ?_⟩
    rw [hr, h s hs]
    exact and_iff_right hs
  · intro q q' r hq hq' hr
    obtain ⟨h0, Q, hQ, h⟩ := (conv q).1 hq
    obtain ⟨-, Q', hQ', h'⟩ := (conv q').1 hq'
    refine (conv r).2 ⟨fun s hs => h0 s ((hr s).1 hs).1, _, dp_and H hQ hQ', fun s hs => ?_⟩
    rw [hr, h s hs, h' s hs]
  · intro i q r hi hq hr
    obtain ⟨h0, Q, hQ, h⟩ := (conv q).1 hq
    refine (conv r).2 ⟨fun s hs => ((hr s).1 hs).1, _,
      dp_ex H hi (dp_and H hQ (d1_mem H hw hNM hN i hi)), fun s hs => ?_⟩
    rw [hr, and_iff_right hs]
    constructor
    · rintro ⟨t, htq, hag⟩
      have ht := h0 t htq
      exact ⟨t, fun_mono hsub ht, ⟨(h t ht).1 htq, ap_mem H ht hi⟩, hag⟩
    · rintro ⟨t, ht, ⟨h1, h2⟩, hag⟩
      have ht' : IsFun E t w N := by
        refine ⟨fun p hp => ?_, ht.2⟩
        obtain ⟨x, y, hx, hy, hxy⟩ := ht.1 p hp
        refine ⟨x, y, hx, ?_, hxy⟩
        have happ : App E t x y := ⟨p, hp, hxy⟩
        by_cases hxi : x = i
        · subst hxi
          rwa [ap_eq H ht happ] at h2
        · exact (fun_mem H hs ((hag x hx hxi y).2 happ)).2
      exact ⟨t, (h t ht').2 h1, hag⟩

lemma restrict (H : IsZF E) {w M N j : V} (hw : Two E w) (hj : IsElemOn E w M j) (hNM : E N M)
    (hsub : ∀ x, E x N → E x M) (hN : Def1 E w M (· = N)) :
    ∃ i, IsElemOn E w N i ∧ ∀ x, E x N → ap E i x = ap E j x := by
  have hjN := fixed H hw hj hNM hN
  have hmap : ∀ x, E x N → E (ap E j x) N := fun x hx => by
    have := (pres_mem H hw hj (hsub x hx) hNM).1 hx
    rwa [hjN] at this
  obtain ⟨i, hi, hi'⟩ : ∃ i, IsFun E i N N ∧ ∀ x y, App E i x y ↔ E x N ∧ E y N ∧ App E j x y :=
    mkfun H (fun x y v => App E (v 0) x y) (D_App _ _ _) N N (cons j fun _ => j)
      (fun x hx => ⟨ap E j x, hmap x hx, app_ap hj.1 (hsub x hx), fun z _ hz =>
        (ap_eq H hj.1 hz).symm⟩)
  have hag : ∀ x, E x N → ap E i x = ap E j x := fun x hx =>
    ap_eq H hi ((hi' _ _).2 ⟨hx, hmap x hx, app_ap hj.1 (hsub x hx)⟩)
  refine ⟨i, ⟨hi, fun r hr s t hs ht hst => ?_⟩, hag⟩
  obtain ⟨G, hG, hG'⟩ := rel_closed H hw hNM hsub hN
  obtain ⟨Q, hQ, h⟩ := hG' r (hr G hG)
  rw [h s hs, h t ht]
  refine pres H hj hQ (fun_mono hsub hs) (fun_mono hsub ht) fun l hl => ?_
  rw [← hag _ (ap_mem H hs hl)]
  exact ap_eq H ht (hst l _ _ hl (app_ap hs hl) (app_ap hi (ap_mem H hs hl)))


/-! ### Berkeley cardinals -/

lemma crit_restrict (H : IsZF E) {M N j i c : V} (hj : IsFun E j M M) (hi : IsFun E i N N)
    (hN : Trans E N) (hag : ∀ x, E x N → ap E i x = ap E j x) (hcN : E c N) (hc : IsCrit E j c) :
    IsCrit E i c := by
  obtain ⟨ho, ⟨d, hd, hne⟩, hf⟩ := hc
  refine ⟨ho, ⟨ap E i c, app_ap hi hcN, ?_⟩, fun x hx => ?_⟩
  · rw [hag c hcN, ap_eq H hj hd]
    exact hne
  · have hxN := hN c hcN x hx
    have h1 := app_ap hi hxN
    rwa [hag x hxN, ap_eq H hj (hf x hx)] at h1

lemma key (H : IsZF E) {M N k : V} (hM : Trans E M) (hN : Trans E N) (hk : Proto E k)
    (hkM : E k M ∨ E k N ∨ k = M ∨ k = N) : ∃ w K j c, IsOmega E w ∧ IsElemOn E w K j ∧
      E M K ∧ E N K ∧ (∀ x, E x M → E x K) ∧ (∀ x, E x N → E x K) ∧
      Def1 E w K (· = M) ∧ Def1 E w K (· = N) ∧ IsCrit E j c ∧ E c k := by
  obtain ⟨Q, hQ⟩ : ∃ Q, ∀ x, E x Q ↔ x = M ∨ x = N := H.pair M N
  obtain ⟨P, hP⟩ : ∃ P, ∀ x, E x P ↔ x = M ∨ x = Q := H.pair M Q
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, E x K ↔ (E x M ∨ E x N) ∨ ((x = M ∨ x = N) ∨ (x = Q ∨ x = P)) :=
    ⟨un H (un H M N) (un H Q (up H Q P)), fun x => by
      rw [mem_un H, mem_un H, mem_un H, hQ, mem_up H]⟩
  have hMQ : E M Q := (hQ M).2 (Or.inl rfl)
  have hNQ : E N Q := (hQ N).2 (Or.inr rfl)
  have hMP : E M P := (hP M).2 (Or.inl rfl)
  have hQP : E Q P := (hP Q).2 (Or.inr rfl)
  have hMK : E M K := (hK M).2 (Or.inr (Or.inl (Or.inl rfl)))
  have hNK : E N K := (hK N).2 (Or.inr (Or.inl (Or.inr rfl)))
  have hQK : E Q K := (hK Q).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hPK : E P K := (hK P).2 (Or.inr (Or.inr (Or.inr rfl)))
  have hsM : ∀ x, E x M → E x K := fun x hx => (hK x).2 (Or.inl (Or.inl hx))
  have hsN : ∀ x, E x N → E x K := fun x hx => (hK x).2 (Or.inl (Or.inr hx))
  have hKT : Trans E K := by
    intro y hy z hz
    rcases (hK y).1 hy with (h | h) | ((h | h) | (h | h))
    · exact hsM z (hM y h z hz)
    · exact hsN z (hN y h z hz)
    · rw [h] at hz
      exact hsM z hz
    · rw [h] at hz
      exact hsN z hz
    · rw [h, hQ] at hz
      exact (hK z).2 (Or.inr (Or.inl hz))
    · rw [h, hP] at hz
      rcases hz with h | h <;> rw [h]
      · exact hMK
      · exact hQK
  have hkK : E k K := by
    rcases hkM with h | h | h | h
    · exact hsM k h
    · exact hsN k h
    · rw [h]
      exact hMK
    · rw [h]
      exact hNK
  obtain ⟨j, c, ⟨w, hw, hj⟩, hc, hck⟩ := hk.2 K hKT hkK
  have tw := two_of_omega hw
  have hPM : ¬ E P M := fun h => asymm H hMP h
  have hPN : ¬ E P N := fun h => cyc3 H hNQ hQP h
  have dP : Def1 E w K (· = P) := by
    refine d1_top H tw (fun x hx hne => ?_) fun z hz hPz => ?_
    · rcases (hK x).1 hx with (h | h) | ((h | h) | (h | h))
      · exact ⟨M, hMK, h⟩
      · exact ⟨N, hNK, h⟩
      · exact ⟨Q, hQK, (hQ x).2 (Or.inl h)⟩
      · exact ⟨Q, hQK, (hQ x).2 (Or.inr h)⟩
      · exact ⟨P, hPK, (hP x).2 (Or.inr h)⟩
      · exact absurd h hne
    · rcases (hK z).1 hz with (h | h) | ((h | h) | (h | h))
      · exact hPM (hM z h P hPz)
      · exact hPN (hN z h P hPz)
      · rw [h] at hPz
        exact hPM hPz
      · rw [h] at hPz
        exact hPN hPz
      · rw [h, hQ] at hPz
        rcases hPz with h | h
        · rw [h] at hQP
          exact asymm H hMQ hQP
        · rw [h] at hQP
          exact asymm H hNQ hQP
      · rw [h] at hPz
        exact irrefl H hPz
  have dinP := d1_mem H tw hPK dP
  have dM : Def1 E w K (· = M) := by
    refine d1_congr H (d1_and H dinP (d1_in H tw dinP)) fun x _ => ⟨?_, ?_⟩
    · rintro ⟨hxP, z, -, hzP, hxz⟩
      rcases (hP x).1 hxP with h | h
      · exact h
      · exfalso
        rw [h] at hxz
        rcases (hP z).1 hzP with h' | h' <;> rw [h'] at hxz
        · exact asymm H hMQ hxz
        · exact irrefl H hxz
    · intro h
      rw [h]
      exact ⟨hMP, Q, hQK, hQP, hMQ⟩
  have dQ : Def1 E w K (· = Q) := by
    refine d1_congr H (d1_and H dinP (d1_not H dM)) fun x _ => ⟨?_, ?_⟩
    · rintro ⟨hxP, hne⟩
      exact ((hP x).1 hxP).resolve_left hne
    · intro h
      rw [h]
      refine ⟨hQP, fun h' => ?_⟩
      rw [h'] at hMQ
      exact irrefl H hMQ
  have dN : Def1 E w K (· = N) := by
    by_cases hNM : N = M
    · rw [hNM]
      exact dM
    · refine d1_congr H (d1_and H (d1_mem H tw hQK dQ) (d1_not H dM)) fun x _ => ⟨?_, ?_⟩
      · rintro ⟨hxQ, hne⟩
        exact ((hQ x).1 hxQ).resolve_left hne
      · intro h
        rw [h]
        exact ⟨hNQ, hNM⟩
  exact ⟨w, K, j, c, hw, hj, hMK, hNK, hsM, hsN, dM, dN, hc, hck⟩

/-- Every cardinal above `d` is hyper-Berkeley. -/
lemma hyper_above (H : IsZF E) {d k : V} (hd : Proto E d) (hk : IsCard E k) (hdk : E d k) :
    IsHyperBerkeley E k := by
  refine ⟨hk, fun M hM hkM => ?_⟩
  have hdM := hM k hkM d hdk
  obtain ⟨w, K, j, c, hw, hj, hMK, hNK, hsM, -, dM, dN, hc, hcd⟩ := key H hM hd.1.1 hd (Or.inl hdM)
  have tw := two_of_omega hw
  obtain ⟨i, hi, hag⟩ := restrict H tw hj hMK hsM dM
  refine ⟨i, c, d, ⟨w, hw, hi⟩, crit_restrict H hj.1 hi.1 hM hag (hM d hdM c hcd) hc, hcd, hdk, ?_⟩
  have h1 := app_ap hi.1 hdM
  rwa [hag d hdM, fixed H tw hj hNK dN] at h1

lemma least (H : IsZF E) {k : V} (hk : Proto E k) :
    ∃ d, Proto E d ∧ ∀ x, E x d → ¬ Proto E x := by
  by_cases h : ∃ x, E x k ∧ Proto E x
  · obtain ⟨d, hdk, hd, hm⟩ : ∃ x, E x k ∧ Proto E x ∧ ∀ y, E y x → E y k → ¬ Proto E y :=
      min H (fun x _ => Proto E x) (D_Proto 0) k (fun _ => k) h
    exact ⟨d, hd, fun x hx => hm x hx (hk.1.1 d hdk x hx)⟩
  · exact ⟨k, hk, fun x hx hP => h ⟨x, hx, hP⟩⟩

lemma least_above (H : IsZF E) {d M a : V} (hd : Proto E d) (hmin : ∀ x, E x d → ¬ Proto E x)
    (hM : Trans E M) (hdM : E d M) (had : E a d) :
    ∃ j c, IsElem E M j ∧ IsCrit E j c ∧ E a c ∧ E c d := by
  have ha := ord_mem hd.1 had
  rcases tri H (ord_succ H ha) hd.1 with h | h | h
  · obtain ⟨N, hN, haN, hNj⟩ : ∃ N, Trans E N ∧ E (un H a (up H a a)) N ∧
        ∀ j c, IsElem E N j → IsCrit E j c → ¬ E c (un H a (up H a a)) := by
      by_contra hcon
      refine hmin _ h ⟨ord_succ H ha, fun N hN haN => ?_⟩
      by_contra h2
      exact hcon ⟨N, hN, haN, fun j c h3 h4 h5 => h2 ⟨j, c, h3, h4, h5⟩⟩
    obtain ⟨w, K, j, c, hw, hj, hMK, hNK, hsM, hsN, dM, dN, hc, hcd⟩ := key H hM hN hd (Or.inl hdM)
    have tw := two_of_omega hw
    obtain ⟨i, hi, hag⟩ := restrict H tw hj hMK hsM dM
    obtain ⟨i', hi', hag'⟩ := restrict H tw hj hNK hsN dN
    have hnot : ¬ E c (un H a (up H a a)) := fun hca =>
      hNj i' c ⟨w, hw, hi'⟩ (crit_restrict H hj.1 hi'.1 hN hag' (hN _ haN c hca) hc) hca
    refine ⟨i, c, ⟨w, hw, hi⟩, crit_restrict H hj.1 hi.1 hM hag (hM d hdM c hcd) hc, ?_, hcd⟩
    rcases tri H hc.1 ha with h1 | h1 | h1
    · exact absurd ((mem_succ H).2 (Or.inl h1)) hnot
    · exact absurd ((mem_succ H).2 (Or.inr h1)) hnot
    · exact h1
  · exfalso
    refine hmin a had ⟨ha, fun N hN haN => ?_⟩
    obtain ⟨w, K, j, c, hw, hj, hMK, hNK, hsM, hsN, dM, dN, hc, hcd⟩ :=
      key H hN hd.1.1 hd (Or.inr (Or.inr (Or.inr rfl)))
    have tw := two_of_omega hw
    obtain ⟨i, hi, hag⟩ := restrict H tw hj hMK hsM dM
    have hmd : ∀ x, E x d → E x a ∨ x = a := fun x hx => (mem_succ H).1 (by rw [h]; exact hx)
    rcases hmd c hcd with hca | hca
    · exact ⟨i, c, ⟨w, hw, hi⟩, crit_restrict H hj.1 hi.1 hN hag (hN a haN c hca) hc, hca⟩
    · exfalso
      rw [hca] at hc
      have haK := hsN a had
      have hb := (pres_mem H tw hj haK hNK).1 had
      rw [fixed H tw hj hNK dN] at hb
      rcases hmd _ hb with hba | hba
      · have h1 := ap_eq H hj.1 (hc.2.2 _ hba)
        have h2 := pres_inj H tw hj (hsN _ hb) haK h1
        rw [h2] at hba
        exact irrefl H hba
      · obtain ⟨e, he, hne⟩ := hc.2.1
        exact hne ((ap_eq H hj.1 he).symm.trans hba)
  · exfalso
    rcases (mem_succ H).1 h with h1 | h1
    · exact asymm H h1 had
    · rw [h1] at had
      exact irrefl H had

lemma least_card (H : IsZF E) {d : V} (hd : Proto E d) (hmin : ∀ x, E x d → ¬ Proto E x) :
    IsCard E d := by
  refine ⟨hd.1, fun m g hm hg hinj => hmin m hm ⟨ord_mem hd.1 hm, fun M hM hmM => ?_⟩⟩
  have hdT := hd.1.1
  have hmd : ∀ y, E y m → E y d := hdT m hm
  obtain ⟨T, hT⟩ : ∃ T, ∀ u, E u T ↔ ∃ x y, App E g x y ∧ IsUp E u y d := by
    obtain ⟨T, hT⟩ : ∃ T, ∀ u, E u T ↔ E u (pow H (un H d (up H d d))) ∧
        ∃ x y, App E g x y ∧ IsUp E u y d :=
      sep H (fun u v => ∃ x y, App E (v 0) x y ∧ IsUp E u y (v 1))
        (D_ex (D_ex (D_and (D_App _ _ _) (D_IsUp _ _ _)))) _ (cons g (cons d fun _ => d))
    refine ⟨T, fun u => (hT u).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
    obtain ⟨x, y, hxy, hu⟩ := h
    rw [mem_pow H]
    intro z hz
    rw [mem_succ H]
    rcases (hu z).1 hz with h | h
    · rw [h]
      exact Or.inl (hmd y (fun_mem H hg hxy).2)
    · exact Or.inr h
  obtain ⟨f, hf⟩ : ∃ f, ∀ e, E e f ↔ ∃ x y u, App E g x y ∧ IsUp E u y d ∧ IsUp E e x u := by
    obtain ⟨f, hf⟩ : ∃ f, ∀ e, E e f ↔ E e (pow H (un H d T)) ∧
        ∃ x y u, App E g x y ∧ IsUp E u y d ∧ IsUp E e x u :=
      sep H (fun e v => ∃ x y u, App E (v 0) x y ∧ IsUp E u y (v 1) ∧ IsUp E e x u)
        (D_ex (D_ex (D_ex (D_and (D_App _ _ _) (D_and (D_IsUp _ _ _) (D_IsUp _ _ _)))))) _
        (cons g (cons d fun _ => d))
    refine ⟨f, fun u => (hf u).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
    obtain ⟨x, y, u', hxy, hu, he⟩ := h
    rw [mem_pow H]
    intro z hz
    rw [mem_un H]
    rcases (he z).1 hz with h | h
    · rw [h]
      exact Or.inl (fun_mem H hg hxy).1
    · rw [h]
      exact Or.inr ((hT _).2 ⟨x, y, hxy, hu⟩)
  obtain ⟨N, hN⟩ : ∃ N, ∀ x, E x N ↔ (E x d ∨ x = d) ∨ ((E x T ∨ E x f) ∨ x = f) :=
    ⟨un H (un H d (up H d d)) (un H (un H T f) (up H f f)), fun x => by
      rw [mem_un H, mem_succ H, mem_un H, mem_un H, mem_up H, or_self]⟩
  have hdN : E d N := (hN d).2 (Or.inl (Or.inr rfl))
  have hfN : E f N := (hN f).2 (Or.inr (Or.inr rfl))
  have hsd : ∀ x, E x d → E x N := fun x hx => (hN x).2 (Or.inl (Or.inl hx))
  have hsT : ∀ x, E x T → E x N := fun x hx => (hN x).2 (Or.inr (Or.inl (Or.inl hx)))
  have hsf : ∀ x, E x f → E x N := fun x hx => (hN x).2 (Or.inr (Or.inl (Or.inr hx)))
  have hNT : Trans E N := by
    intro y hy z hz
    rcases (hN y).1 hy with (h | h) | ((h | h) | h)
    · exact hsd z (hdT y h z hz)
    · rw [h] at hz
      exact hsd z hz
    · obtain ⟨x, y', hxy, hu⟩ := (hT y).1 h
      rcases (hu z).1 hz with h' | h' <;> rw [h']
      · exact hsd _ (hmd _ (fun_mem H hg hxy).2)
      · exact hdN
    · obtain ⟨x, y', u, hxy, hu, he⟩ := (hf y).1 h
      rcases (he z).1 hz with h' | h' <;> rw [h']
      · exact hsd _ (fun_mem H hg hxy).1
      · exact hsT _ ((hT u).2 ⟨x, y', hxy, hu⟩)
    · rw [h] at hz
      exact hsf z hz
  -- a sample element of `f`
  obtain ⟨u0, hu0⟩ : ∃ u, IsUp E u (ap E g m) d := H.pair _ _
  obtain ⟨e0, he0⟩ : ∃ e, IsUp E e m u0 := H.pair _ _
  have hg0 := app_ap hg hm
  have hu0T : E u0 T := (hT u0).2 ⟨_, _, hg0, hu0⟩
  have he0f : E e0 f := (hf e0).2 ⟨_, _, _, hg0, hu0, he0⟩
  have hdu0 : E d u0 := (hu0 d).2 (Or.inr rfl)
  have hu0e0 : E u0 e0 := (he0 u0).2 (Or.inr rfl)
  have hfd : ¬ E f d := fun h => cyc4 H hdu0 hu0e0 he0f h
  have hfd' : ¬ f = d := fun h => by
    rw [h] at he0f
    exact cyc3 H hdu0 hu0e0 he0f
  obtain ⟨w, K, j, c, hw, hj, hMK, hNK, hsM, hsN, dM, dN, hc, hcd⟩ :=
    key H hM hNT hd (Or.inr (Or.inl hdN))
  have tw := two_of_omega hw
  obtain ⟨i, hi, hag⟩ := restrict H tw hj hNK hsN dN
  have hci : IsCrit E i c := crit_restrict H hj.1 hi.1 hNT hag (hsd c hcd) hc
  have df : Def1 E w N (· = f) := by
    refine d1_top H tw (fun x hx hne => ?_) fun z hz hfz => ?_
    · rcases (hN x).1 hx with (h | h) | ((h | h) | h)
      · exact ⟨d, hdN, h⟩
      · rw [h]
        exact ⟨u0, hsT _ hu0T, hdu0⟩
      · obtain ⟨x', y', hxy, hu⟩ := (hT x).1 h
        obtain ⟨e, he⟩ : ∃ e, IsUp E e x' x := H.pair _ _
        exact ⟨e, hsf e ((hf e).2 ⟨x', y', x, hxy, hu, he⟩), (he x).2 (Or.inr rfl)⟩
      · exact ⟨f, hfN, h⟩
      · exact absurd h hne
    · rcases (hN z).1 hz with (h | h) | ((h | h) | h)
      · exact hfd (hdT z h f hfz)
      · rw [h] at hfz
        exact hfd hfz
      · obtain ⟨x', y', hxy, hu⟩ := (hT z).1 h
        rcases (hu f).1 hfz with h' | h'
        · refine hfd ?_
          rw [h']
          exact hmd _ (fun_mem H hg hxy).2
        · exact hfd' h'
      · exact asymm H hfz h
      · rw [h] at hfz
        exact irrefl H hfz
  have dU := d1_in H tw (d1_in H tw (d1_mem H tw hfN df))
  have hU : ∀ x, (∃ z, E z N ∧ (∃ z', E z' N ∧ E z' f ∧ E z z') ∧ E x z) → E x d ∨ x = d := by
    rintro x ⟨z, -, ⟨z', -, hz', hzz⟩, hxz⟩
    obtain ⟨x', y', u, hxy, hu, he⟩ := (hf z').1 hz'
    rcases (he z).1 hzz with h | h
    · rw [h] at hxz
      exact Or.inl (hdT x' (fun_mem H hg hxy).1 x hxz)
    · rw [h] at hxz
      rcases (hu x).1 hxz with h' | h'
      · rw [h']
        exact Or.inl (hmd _ (fun_mem H hg hxy).2)
      · exact Or.inr h'
  have hUd : ∃ z, E z N ∧ (∃ z', E z' N ∧ E z' f ∧ E z z') ∧ E d z :=
    ⟨u0, hsT _ hu0T, ⟨e0, hsf _ he0f, he0f, hu0e0⟩, hdu0⟩
  have dd : Def1 E w N (· = d) := by
    refine d1_congr H (d1_and H dU (d1_not H (d1_in H tw dU))) fun x _ => ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩
      rcases hU x h1 with h | h
      · exact absurd ⟨d, hdN, hUd, h⟩ h2
      · exact h
    · intro h
      rw [h]
      refine ⟨hUd, ?_⟩
      rintro ⟨z, -, hz, hdz⟩
      rcases hU z hz with h | h
      · exact asymm H hdz h
      · rw [h] at hdz
        exact irrefl H hdz
  have hif := fixed H tw hi hfN df
  have hid := fixed H tw hi hdN dd
  have hcm : E c m := by
    by_contra hcm
    have hsub : ∀ y, E y m → E y c := by
      rcases tri H hc.1 (ord_mem hd.1 hm) with h | h | h
      · exact absurd h hcm
      · rw [h]
        exact fun _ h => h
      · exact hc.1.1 m h
    have hgc := app_ap hg hcd
    have hym := ap_mem H hg hcd
    have hiy : ap E i (ap E g c) = ap E g c := ap_eq H hi.1 (hci.2.2 _ (hsub _ hym))
    obtain ⟨u, hu⟩ : ∃ u, IsUp E u (ap E g c) d := H.pair _ _
    obtain ⟨e, he⟩ : ∃ e, IsUp E e c u := H.pair _ _
    have hef : E e f := (hf e).2 ⟨_, _, _, hgc, hu, he⟩
    have huN : E u N := hsT u ((hT u).2 ⟨_, _, hgc, hu⟩)
    have h1 := (pres_mem H tw hi (hsf e hef) hfN).1 hef
    rw [hif] at h1
    obtain ⟨x', y', u', hg', hu', he'⟩ := (hf _).1 h1
    have h2 := (pres_mem H tw hi huN (hsf e hef)).1 ((he u).2 (Or.inr rfl))
    have h3 := (pres_mem H tw hi hdN huN).1 ((hu d).2 (Or.inr rfl))
    have h4 := (pres_mem H tw hi (hsd _ (hmd _ hym)) huN).1 ((hu _).2 (Or.inl rfl))
    have h5 := (pres_mem H tw hi (hsd c hcd) (hsf e hef)).1 ((he c).2 (Or.inl rfl))
    have h6 := (pres_mem H tw hi (hsd c hcd) hdN).1 hcd
    rw [hid] at h3 h6
    rw [hiy] at h4
    have hx'd := (fun_mem H hg hg').1
    rcases (he' _).1 h2 with h | h
    · rw [h] at h3
      exact asymm H h3 hx'd
    · rw [h] at h4
      rcases (hu' _).1 h4 with h' | h'
      · rw [← h'] at hg'
        have hx' := hinj _ _ _ hg' hgc
        rcases (he' _).1 h5 with h'' | h''
        · obtain ⟨b, hb, hne⟩ := hci.2.1
          exact hne ((ap_eq H hi.1 hb).symm.trans (h''.trans hx'))
        · rw [h''] at h6
          exact asymm H h6 ((hu' d).2 (Or.inr rfl))
      · have h7 := hmd _ hym
        rw [h'] at h7
        exact irrefl H h7
  obtain ⟨i', hi', hag'⟩ := restrict H tw hj hMK hsM dM
  exact ⟨i', c, ⟨w, hw, hi'⟩, crit_restrict H hj.1 hi'.1 hM hag' (hM m hmM c hcm) hc, hcm⟩

/-! ### Larger cardinals -/

/-- `R` is the well-order of a subset of `d` that is induced by an injection from `a` to `d`. -/
def Code (E : V → V → Prop) (d R a : V) : Prop :=
  IsOrd E a ∧ ∃ f, IsFun E f a d ∧ IsInj E f ∧ ∀ p, E p R ↔ ∃ b c x y, E b a ∧ E c a ∧
    (E b c ∨ b = c) ∧ App E f b x ∧ App E f c y ∧ IsPair E p x y

lemma D_Code (a b c : ℕ) : D E fun v => Code E (v a) (v b) (v c) := by
  unfold Code
  repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_Proto _
    | exact D_IsCrit _ _
    | exact D_IsElem _ _
    | exact D_IsElemOn _ _ _
    | exact D_IsDef _ _ _
    | exact D_IsClosedFam _ _ _
    | exact D_AgreeOff _ _ _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex

lemma inj_ap {f a d x x' : V} (hf : IsFun E f a d) (hfi : IsInj E f) (hx : E x a) (hx' : E x' a)
    (h : ap E f x = ap E f x') : x = x' := by
  have h2 := app_ap hf hx'
  rw [← h] at h2
  exact hfi _ _ _ (app_ap hf hx) h2

lemma code_rel (H : IsZF E) {a b d f g R : V} (hf : IsFun E f a d) (hg : IsFun E g b d)
    (hfR : ∀ p, E p R ↔ ∃ b c x y, E b a ∧ E c a ∧
      (E b c ∨ b = c) ∧ App E f b x ∧ App E f c y ∧ IsPair E p x y)
    (hgR : ∀ p, E p R ↔ ∃ b' c x y, E b' b ∧ E c b ∧
      (E b' c ∨ b' = c) ∧ App E g b' x ∧ App E g c y ∧ IsPair E p x y)
    {x x' : V} (hx : E x a) (hx' : E x' a) (h : E x x' ∨ x = x') :
    ∃ y y', E y b ∧ E y' b ∧ (E y y' ∨ y = y') ∧ ap E g y = ap E f x ∧ ap E g y' = ap E f x' := by
  obtain ⟨y, y', u, u', hy, hy', hyy, h1, h2, h3⟩ := (hgR (op H (ap E f x) (ap E f x'))).1
    ((hfR _).2 ⟨x, x', _, _, hx, hx', h, app_ap hf hx, app_ap hf hx', (isPair_iff H).2 rfl⟩)
  obtain ⟨e1, e2⟩ := op_inj H ((isPair_iff H).1 h3)
  exact ⟨y, y', hy, hy', hyy, (ap_eq H hg h1).trans e1.symm, (ap_eq H hg h2).trans e2.symm⟩

lemma code_sub (H : IsZF E) {a b d R : V} (h1 : Code E d R a) (h2 : Code E d R b) :
    ∀ x, E x a → E x b := by
  obtain ⟨ha, f, hf, hfi, hfR⟩ := h1
  obtain ⟨hb, g, hg, hgi, hgR⟩ := h2
  have claim : ∀ x, E x a → ∀ y, E y b → ap E g y = ap E f x → x = y := by
    by_contra hcon
    have hex : ∃ x, E x a ∧ ∃ y, E y b ∧ (∃ z, App E f x z ∧ App E g y z) ∧ ¬ x = y := by
      by_contra h
      refine hcon fun x hx y hy hxy => ?_
      by_contra hne
      refine h ⟨x, hx, y, hy, ⟨_, app_ap hf hx, ?_⟩, hne⟩
      rw [← hxy]
      exact app_ap hg hy
    obtain ⟨x, hx, ⟨y, hy, ⟨z, hz1, hz2⟩, hne⟩, hm⟩ : ∃ x, E x a ∧
        (∃ y, E y b ∧ (∃ z, App E f x z ∧ App E g y z) ∧ ¬ x = y) ∧ ∀ x', E x' x → E x' a →
          ¬ ∃ y, E y b ∧ (∃ z, App E f x' z ∧ App E g y z) ∧ ¬ x' = y :=
      min H (fun x v => ∃ y, E y (v 0) ∧ (∃ z, App E (v 1) x z ∧ App E (v 2) y z) ∧ ¬ x = y)
        (D_ex (D_and (D_mem _ _) (D_and (D_ex (D_and (D_App _ _ _) (D_App _ _ _)))
          (D_not (D_eq _ _))))) a (cons b (cons f (cons g fun _ => g))) hex
    have hxy : ap E g y = ap E f x := (ap_eq H hg hz2).trans (ap_eq H hf hz1).symm
    have hm' : ∀ x', E x' x → ∀ y', E y' b → ap E g y' = ap E f x' → x' = y' := by
      intro x' hx' y' hy' h
      by_contra hne'
      have hxa := ha.1 x hx x' hx'
      refine hm x' hx' hxa ⟨y', hy', ⟨_, app_ap hf hxa, ?_⟩, hne'⟩
      rw [← h]
      exact app_ap hg hy'
    refine hne (H.ext _ _ fun u => ⟨fun hu => ?_, fun hu => ?_⟩)
    · have hua := ha.1 x hx u hu
      obtain ⟨y1, y2, hy1, hy2, hyy, e1, e2⟩ := code_rel H hf hg hfR hgR hua hx (Or.inl hu)
      have h3 : y2 = y := inj_ap hg hgi hy2 hy (e2.trans hxy.symm)
      have h4 := hm' u hu y1 hy1 e1
      rw [h3, ← h4] at hyy
      rcases hyy with h | h
      · exact h
      · exfalso
        rw [h4.symm.trans h, hxy] at e1
        have h5 := inj_ap hf hfi hx hua e1
        rw [h5] at hu
        exact irrefl H hu
    · have hub := hb.1 y hy u hu
      obtain ⟨x1, x2, hx1, hx2, hxx, e1, e2⟩ := code_rel H hg hf hgR hfR hub hy (Or.inl hu)
      have h3 : x2 = x := inj_ap hf hfi hx2 hx (e2.trans hxy)
      rw [h3] at hxx
      rcases hxx with h | h
      · have h4 := hm' x1 h u hub e1.symm
        rwa [h4] at h
      · exfalso
        rw [h, ← hxy] at e1
        have h5 := inj_ap hg hgi hy hub e1
        rw [h5] at hu
        exact irrefl H hu
  intro x hx
  obtain ⟨y, -, hy, -, -, e, -⟩ := code_rel H hf hg hfR hgR hx hx (Or.inr rfl)
  rw [claim x hx y hy e]
  exact hy

/-- Hartogs' theorem: above every ordinal there is a cardinal. -/
lemma hartogs (H : IsZF E) {d : V} (hd : IsOrd E d) : ∃ k, IsCard E k ∧ E d k := by
  obtain ⟨S, -, hS⟩ := ex_rel H (fun _ _ _ => True) (D_congr (D_eq 0 0) fun _ => by simp) d d
    fun _ => d
  have code_in : ∀ a R, Code E d R a → E R (pow H S) := by
    rintro a R ⟨-, f, hf, -, hR⟩
    rw [mem_pow H]
    intro p hp
    obtain ⟨b, c, x, y, -, -, -, h1, h2, h3⟩ := (hR p).1 hp
    rw [(isPair_iff H).1 h3, ← app_iff H]
    exact (hS x y).2 ⟨(fun_mem H hf h1).2, (fun_mem H hf h2).2, trivial⟩
  have ex_code : ∀ a f, IsOrd E a → IsFun E f a d → IsInj E f → ∃ R, Code E d R a := by
    intro a f ha hf hfi
    obtain ⟨R, hR⟩ : ∃ R, ∀ p, E p R ↔ E p S ∧ ∃ b c x y, E b a ∧ E c a ∧
        (E b c ∨ b = c) ∧ App E f b x ∧ App E f c y ∧ IsPair E p x y :=
      sep H (fun p v => ∃ b c x y, E b (v 0) ∧ E c (v 0) ∧
        (E b c ∨ b = c) ∧ App E (v 1) b x ∧ App E (v 1) c y ∧ IsPair E p x y) (by
    repeat' first
    | exact D_mem _ _
    | exact D_eq _ _
    | exact D_Code _ _ _
    | exact D_Proto _
    | exact D_IsCrit _ _
    | exact D_IsElem _ _
    | exact D_IsElemOn _ _ _
    | exact D_IsDef _ _ _
    | exact D_IsClosedFam _ _ _
    | exact D_AgreeOff _ _ _ _
    | exact D_IsOmega _
    | exact D_IsInductive _
    | exact D_IsInj _
    | exact D_IsFun _ _ _
    | exact D_App _ _ _
    | exact D_IsPair _ _ _
    | exact D_IsUp _ _ _
    | exact D_IsOrd _
    | exact D_Trans _
    | apply D_and
    | apply D_or
    | apply D_iff
    | apply D_not
    | apply D_imp
    | apply D_all
    | apply D_ex) _
        (cons a (cons f fun _ => f))
    refine ⟨R, ha, f, hf, hfi, fun p => (hR p).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
    obtain ⟨b, c, x, y, -, -, -, h1, h2, h3⟩ := h
    rw [(isPair_iff H).1 h3, ← app_iff H]
    exact (hS x y).2 ⟨(fun_mem H hf h1).2, (fun_mem H hf h2).2, trivial⟩
  obtain ⟨R0, hR0⟩ : ∃ R0, ∀ R, E R R0 ↔ E R (pow H S) ∧ ∃ a, Code E d R a :=
    sep H (fun R v => ∃ a, Code E (v 0) R a) (D_ex (D_Code _ _ _)) _ (fun _ => d)
  obtain ⟨k, hk⟩ : ∃ k, ∀ a, E a k ↔ ∃ R, E R R0 ∧ Code E d R a :=
    repl H (fun R a v => Code E (v 0) R a) (D_Code _ _ _) R0 (fun _ => d) (fun R hR => by
      obtain ⟨a, ha⟩ := ((hR0 R).1 hR).2
      exact ⟨a, ha, fun b hb => H.ext _ _ fun x => ⟨code_sub H hb ha x, code_sub H ha hb x⟩⟩)
  have hk' : ∀ a, E a k ↔ IsOrd E a ∧ ∃ f, IsFun E f a d ∧ IsInj E f := by
    intro a
    rw [hk]
    constructor
    · rintro ⟨R, -, ha, f, hf, hfi, -⟩
      exact ⟨ha, f, hf, hfi⟩
    · rintro ⟨ha, f, hf, hfi⟩
      obtain ⟨R, hR⟩ := ex_code a f ha hf hfi
      exact ⟨R, (hR0 R).2 ⟨code_in a R hR, a, hR⟩, hR⟩
  have hko : IsOrd E k := by
    refine ⟨fun a ha x hx => ?_, fun a ha => ((hk' a).1 ha).1.1⟩
    obtain ⟨hao, f, hf, hfi⟩ := (hk' a).1 ha
    obtain ⟨g, hg, hg'⟩ : ∃ g, IsFun E g x d ∧ ∀ u y, App E g u y ↔ E u x ∧ E y d ∧ App E f u y :=
      mkfun H (fun u y v => App E (v 0) u y) (D_App _ _ _) x d (cons f fun _ => f) (fun u hu =>
        have hua := hao.1 x hx u hu
        ⟨ap E f u, ap_mem H hf hua, app_ap hf hua, fun z _ hz => (ap_eq H hf hz).symm⟩)
    refine (hk' x).2 ⟨ord_mem hao hx, g, hg, fun u u' y h h' => ?_⟩
    exact hfi u u' y ((hg' u y).1 h).2.2 ((hg' u' y).1 h').2.2
  refine ⟨k, ⟨hko, fun a g hak hg hgi => ?_⟩, ?_⟩
  · obtain ⟨hao, f, hf, hfi⟩ := (hk' a).1 hak
    obtain ⟨h, hh, hh'⟩ : ∃ h, IsFun E h k d ∧ ∀ u y, App E h u y ↔ E u k ∧ E y d ∧
        ∃ z, App E g u z ∧ App E f z y :=
      mkfun H (fun u y v => ∃ z, App E (v 0) u z ∧ App E (v 1) z y)
        (D_ex (D_and (D_App _ _ _) (D_App _ _ _))) k d (cons g (cons f fun _ => f)) (fun u hu => by
          have h1 := ap_mem H hg hu
          refine ⟨ap E f (ap E g u), ap_mem H hf h1, ⟨_, app_ap hg hu, app_ap hf h1⟩, ?_⟩
          rintro z - ⟨y, hy, hyz⟩
          have h2 : ap E g u = y := ap_eq H hg hy
          rw [h2]
          exact (ap_eq H hf hyz).symm)
    refine irrefl H ((hk' k).2 ⟨hko, h, hh, fun u u' y h1 h2 => ?_⟩)
    obtain ⟨-, -, z, hz, hzy⟩ := (hh' u y).1 h1
    obtain ⟨-, -, z', hz', hzy'⟩ := (hh' u' y).1 h2
    rw [← hfi z z' y hzy hzy'] at hz'
    exact hgi u u' z hz hz'
  · obtain ⟨f, hf, hf'⟩ : ∃ f, IsFun E f d d ∧ ∀ u y, App E f u y ↔ E u d ∧ E y d ∧ y = u :=
      mkfun H (fun u y _ => y = u) (D_eq _ _) d d (fun _ => d)
        (fun u hu => ⟨u, hu, rfl, fun z _ hz => hz⟩)
    refine (hk' d).2 ⟨hd, f, hf, fun u u' y h h' => ?_⟩
    exact ((hf' u y).1 h).2.2.symm.trans ((hf' u' y).1 h').2.2

/-! ### The main theorem -/

lemma proto_of_hyper {k : V} (hk : IsHyperBerkeley E k) : Proto E k := by
  refine ⟨hk.1.1, fun M hM hkM => ?_⟩
  obtain ⟨j, c, l, hj, hc, hcl, hlk, -⟩ := hk.2 M hM hkM
  exact ⟨j, c, hj, hc, hk.1.1.1 l hlk c hcl⟩

lemma proto_of_berkeley {k : V} (hk : IsBerkeley E k) : Proto E k := by
  refine ⟨hk.1.1, fun M hM hkM => ?_⟩
  obtain ⟨a, ha⟩ := hk.2.1
  obtain ⟨j, c, hj, hc, -, hck⟩ := hk.2.2 M hM hkM a ha
  exact ⟨j, c, hj, hc, hck⟩

lemma proto_of_club {k : V} (hk : IsClubBerkeley E k) : Proto E k := by
  refine ⟨hk.1.1.1, fun M hM hkM => ?_⟩
  exact hk.2 k ⟨fun _ h => h, hk.1.2.2.1, fun _ h _ _ => h⟩ M hM hkM

lemma ex_berkeley (H : IsZF E) {k : V} (hk : Proto E k) (hne : ∀ k, Proto E k → ∃ x, E x k) :
    ∃ d, IsBerkeley E d := by
  obtain ⟨d, hd, hmin⟩ := least H hk
  exact ⟨d, least_card H hd hmin, hne d hd, fun M hM hdM a ha => least_above H hd hmin hM hdM ha⟩

lemma proto_ne (H : IsZF E) (k : V) (hk : Proto E k) : ∃ x, E x k := by
  obtain ⟨j, c, -, -, hc⟩ := hk.2 _ (trans_succ H hk.1.1) ((mem_succ H).2 (Or.inr rfl))
  exact ⟨c, hc⟩

lemma ex_hyper (H : IsZF E) {k : V} (hk : Proto E k) : ∃ d, IsHyperBerkeley E d := by
  obtain ⟨d, hd, hkd⟩ := hartogs H hk.1
  exact ⟨d, hyper_above H hk hd hkd⟩

lemma equiv (H : IsZF E) : (∃ k, IsHyperBerkeley E k) ↔ ∃ k, IsBerkeley E k :=
  ⟨fun ⟨_, hk⟩ => ex_berkeley H (proto_of_hyper hk) (proto_ne H),
    fun ⟨_, hk⟩ => ex_hyper H (proto_of_berkeley hk)⟩

end OMA.P370121

theorem OMA.solution : type_of% @OMA.S_mo_370121.main := by
  refine ⟨fun V E H => ⟨OMA.P370121.equiv H, fun k l hk hl hkl =>
    OMA.P370121.hyper_above H (OMA.P370121.proto_of_berkeley hk) hl hkl,
    fun ⟨k, hk⟩ => OMA.P370121.ex_hyper H (OMA.P370121.proto_of_club hk)⟩, ?_⟩
  exact ⟨fun ⟨V, E, H, h⟩ => ⟨V, E, H, (OMA.P370121.equiv H).1 h⟩,
    fun ⟨V, E, H, h⟩ => ⟨V, E, H, (OMA.P370121.equiv H).2 h⟩⟩

