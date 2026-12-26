import OMAStatements.S_mo_290292
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_290292 Function

def fimp (a b : Fm) : Fm := .neg (.and a (.neg b))
def fex (i : ℕ) (a : Fm) : Fm := .neg (.all i (.neg a))
def fo (a b : Fm) : Fm := fimp (.neg a) b
def fiff (a b : Fm) : Fm := .and (fimp a b) (fimp b a)

section
variable {M : Type} {E : M → M → Prop}

@[simp] lemma sat_mem (i j e) : Sat E (.mem i j) e ↔ E (e i) (e j) := Iff.rfl
@[simp] lemma sat_eq (i j e) : Sat E (.eq i j) e ↔ e i = e j := Iff.rfl
@[simp] lemma sat_neg (a e) : Sat E (.neg a) e ↔ ¬ Sat E a e := Iff.rfl
@[simp] lemma sat_and (a b e) : Sat E (.and a b) e ↔ Sat E a e ∧ Sat E b e := Iff.rfl
@[simp] lemma sat_all (i a e) : Sat E (.all i a) e ↔ ∀ x, Sat E a (update e i x) := Iff.rfl
@[simp] lemma sat_fimp (a b e) : Sat E (fimp a b) e ↔ (Sat E a e → Sat E b e) := by
  simp [fimp]
@[simp] lemma sat_fex (i a e) : Sat E (fex i a) e ↔ ∃ x, Sat E a (update e i x) := by
  simp [fex]
@[simp] lemma sat_fo (a b e) : Sat E (fo a b) e ↔ (Sat E a e ∨ Sat E b e) := by
  simp only [fo, sat_fimp, sat_neg]; tauto
@[simp] lemma sat_fiff (a b e) : Sat E (fiff a b) e ↔ (Sat E a e ↔ Sat E b e) := by
  simp only [fiff, sat_fimp, sat_and]; tauto

def fP (x y p k : ℕ) : Fm := .all k (fiff (.mem k p) (fo (.eq k x) (.eq k y)))
lemma sat_fP {x y p k : ℕ} (e) (hx : x ≠ k) (hy : y ≠ k) (hp : p ≠ k) :
    Sat E (fP x y p k) e ↔ IsP E (e x) (e y) (e p) := by
  simp [fP, IsP, hx, hy, hp]

def fOP (x y z k : ℕ) : Fm := fex k (fex (k+1) (.and (fP x x k (k+2))
  (.and (fP x y (k+1) (k+2)) (fP k (k+1) z (k+2)))))
@[simp] lemma sat_fOP {x y z k : ℕ} (e) (hx : x < k) (hy : y < k) (hz : z < k) :
    Sat E (fOP x y z k) e ↔ OP E (e x) (e y) (e z) := by
  have a1 : x ≠ k := by omega
  have a2 : x ≠ k+1 := by omega
  have a3 : x ≠ k+2 := by omega
  have b1 : y ≠ k := by omega
  have b2 : y ≠ k+1 := by omega
  have b3 : y ≠ k+2 := by omega
  have c1 : z ≠ k := by omega
  have c2 : z ≠ k+1 := by omega
  have c3 : z ≠ k+2 := by omega
  simp [fOP, OP, sat_fP, *]

def fIn (r x y k : ℕ) : Fm := fex k (.and (fOP x y k (k+1)) (.mem k r))
@[simp] lemma sat_fIn {r x y k : ℕ} (e) (hr : r < k) (hx : x < k) (hy : y < k) :
    Sat E (fIn r x y k) e ↔ In E (e r) (e x) (e y) := by
  have a1 : x ≠ k := by omega
  have b1 : y ≠ k := by omega
  have c1 : r ≠ k := by omega
  have a2 : x < k+1 := by omega
  have b2 : y < k+1 := by omega
  simp [fIn, In, *]

def W (E : M → M → Prop) (u q : M) : Prop :=
  (∀ x, In E q x x ↔ E x u) ∧
  (∀ x y z, E x u → E y u → E z u → In E q x y → In E q y z → In E q x z) ∧
  (∀ x y, E x u → E y u → In E q x y → In E q y x → x = y) ∧
  (∀ x y, E x u → E y u → In E q x y ∨ In E q y x) ∧
  ∀ s, (∃ x, E x s) → (∀ x, E x s → E x u) → ∃ x, E x s ∧ ∀ y, E y s → In E q x y

def fW (u q k : ℕ) : Fm :=
  .and (.all k (fiff (fIn q k k (k+4)) (.mem k u))) <|
  .and (.all k (.all (k+1) (.all (k+2) (fimp (.mem k u) (fimp (.mem (k+1) u) (fimp (.mem (k+2) u)
    (fimp (fIn q k (k+1) (k+4)) (fimp (fIn q (k+1) (k+2) (k+4)) (fIn q k (k+2) (k+4)))))))))) <|
  .and (.all k (.all (k+1) (fimp (.mem k u) (fimp (.mem (k+1) u)
    (fimp (fIn q k (k+1) (k+4)) (fimp (fIn q (k+1) k (k+4)) (.eq k (k+1)))))))) <|
  .and (.all k (.all (k+1) (fimp (.mem k u) (fimp (.mem (k+1) u)
    (fo (fIn q k (k+1) (k+4)) (fIn q (k+1) k (k+4))))))) <|
  .all (k+3) (fimp (fex k (.mem k (k+3))) (fimp (.all k (fimp (.mem k (k+3)) (.mem k u)))
    (fex k (.and (.mem k (k+3)) (.all (k+1) (fimp (.mem (k+1) (k+3)) (fIn q k (k+1) (k+4))))))))

@[simp] lemma sat_fW {u q k : ℕ} (e) (hu : u < k) (hq : q < k) :
    Sat E (fW u q k) e ↔ W E (e u) (e q) := by
  have a1 : u ≠ k := by omega
  have a2 : u ≠ k+1 := by omega
  have a3 : u ≠ k+2 := by omega
  have a4 : u ≠ k+3 := by omega
  have b1 : q ≠ k := by omega
  have b2 : q ≠ k+1 := by omega
  have b3 : q ≠ k+2 := by omega
  have b4 : q ≠ k+3 := by omega
  have b5 : q < k+4 := by omega
  simp [fW, W, *]

lemma op_inj {x y x' y' z : M} (h : OP E x y z) (h' : OP E x' y' z) : x = x' ∧ y = y' := by
  obtain ⟨u, w, hu, hw, hz⟩ := h
  obtain ⟨u', w', hu', hw', hz'⟩ := h'
  unfold IsP at *
  have e1 := (hz u').1 ((hz' u').2 (Or.inl rfl))
  have e2 := (hz w').1 ((hz' w').2 (Or.inr rfl))
  have e3 := (hz' w).1 ((hz w).2 (Or.inr rfl))
  have hx : x = x' := by
    rcases e1 with e | e
    · subst e
      have := (hu' x).1 ((hu x).2 (Or.inl rfl)); tauto
    · subst e
      have := (hu' x).1 ((hw x).2 (Or.inl rfl)); tauto
  subst hx
  refine ⟨rfl, ?_⟩
  have y1 := (hw y).2 (Or.inr rfl)
  have y2 := (hw' y').2 (Or.inr rfl)
  have y3 := hw y'
  have y4 := hw' y
  have y5 := hu y'
  have y6 := hu' y
  rcases e3 with e | e
  · subst e
    rcases e2 with e | e
    · subst e; grind
    · subst e; grind
  · subst e; grind

lemma op_ex (h : ZF E) (x y : M) : ∃ z, OP E x y z := by
  obtain ⟨u, hu⟩ := h.pairing x x
  obtain ⟨w, hw⟩ := h.pairing x y
  obtain ⟨z, hz⟩ := h.pairing u w
  exact ⟨z, u, w, hu, hw, hz⟩

lemma op_sub {x y z u : M} (h : OP E x y z) (hx : E x u) (hy : E y u) :
    ∀ a, E a z → ∀ t, E t a → E t u := by
  obtain ⟨p, w, hp, hw, hz⟩ := h
  intro a ha t ht
  rcases (hz a).1 ha with e | e
  · subst e
    rcases (hp t).1 ht with e | e <;> subst e <;> assumption
  · subst e
    rcases (hw t).1 ht with e | e <;> subst e <;> assumption

lemma rel_ex (h : ZF E) (U : M) (P : M → M → Prop) (φ : Fm) (e : ℕ → M) (hU : e 3 = U)
    (hP : ∀ z x y, Sat E φ (update (update (update e 2 z) 0 x) 1 y) ↔ P x y) :
    ∃ R, (∀ x y, E x U → E y U → (In E R x y ↔ P x y)) ∧
      ∀ z, E z R → ∃ x y, E x U ∧ E y U ∧ OP E x y z := by
  obtain ⟨A, hA⟩ := h.power U
  obtain ⟨B, hB⟩ := h.power A
  obtain ⟨R, hR⟩ := h.separation (fex 0 (fex 1 (.and (.mem 0 3) (.and (.mem 1 3)
    (.and (fOP 0 1 2 10) φ))))) e 2 B
  simp only [sat_fex, sat_and, hP] at hR
  simp [hU] at hR
  refine ⟨R, fun x y hx hy => ⟨?_, fun hp => ?_⟩, fun z hz => ?_⟩
  · rintro ⟨z, hz, hzR⟩
    obtain ⟨-, x', -, y', -, hz', hp⟩ := (hR z).1 hzR
    obtain ⟨rfl, rfl⟩ := op_inj hz hz'
    exact hp
  · obtain ⟨z, hz⟩ := op_ex h x y
    refine ⟨z, hz, (hR z).2 ⟨(hB z).2 fun a ha => (hA a).2 (op_sub hz hx hy a ha), ?_⟩⟩
    exact ⟨x, hx, y, hy, hz, hp⟩
  · obtain ⟨-, x', h1, y', h2, hz', hp⟩ := (hR z).1 hz
    exact ⟨x', y', h1, h2, hz'⟩

lemma wo_mk (h : ZF E) (U : M) (P : M → M → Prop) (φ : Fm) (e : ℕ → M) (hU : e 3 = U)
    (hP : ∀ z x y, Sat E φ (update (update (update e 2 z) 0 x) 1 y) ↔ P x y)
    (h1 : ∀ x, E x U → ¬ P x x)
    (h2 : ∀ x y z, E x U → E y U → E z U → P x y → P y z → P x z)
    (h3 : ∀ x y, E x U → E y U → P x y ∨ x = y ∨ P y x)
    (h4 : ∀ s, (∃ x, E x s) → (∀ x, E x s → E x U) → ∃ x, E x s ∧ ∀ y, E y s → ¬ P y x) :
    WellOrderable E U := by
  obtain ⟨R, hR, -⟩ := rel_ex h U P φ e hU hP
  refine ⟨R, fun x hx => by rw [hR x x hx hx]; exact h1 x hx, ?_, ?_, ?_⟩
  · intro x y z hx hy hz
    rw [hR x y hx hy, hR y z hy hz, hR x z hx hz]; exact h2 x y z hx hy hz
  · intro x y hx hy
    rw [hR x y hx hy, hR y x hy hx]; exact h3 x y hx hy
  · intro s hs hsU
    obtain ⟨x, hx, hm⟩ := h4 s hs hsU
    exact ⟨x, hx, fun y hy => by rw [hR y x (hsU y hy) (hsU x hx)]; exact hm y hy⟩

lemma wo_of_W (h : ZF E) {u q : M} (hW : W E u q) : WellOrderable E u := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := hW
  refine wo_mk h u (fun x y => In E q x y ∧ x ≠ y) (.and (fIn 4 0 1 10) (.neg (.eq 0 1)))
    (fun n => if n = 3 then u else q) (by simp) (by intros; simp) (by simp) ?_ ?_ ?_
  · rintro x y z hx hy hz ⟨a, b⟩ ⟨c, d⟩
    refine ⟨w2 x y z hx hy hz a c, ?_⟩
    rintro rfl
    exact b (w3 _ _ hx hy a c)
  · intro x y hx hy
    have := w4 x y hx hy
    by_cases hxy : x = y
    · simp [hxy]
    · have := Ne.symm hxy
      tauto
  · intro s hs hsu
    obtain ⟨x, hx, hm⟩ := w5 s hs hsu
    exact ⟨x, hx, fun y hy hc => hc.2 (w3 _ _ (hsu y hy) (hsu x hx) hc.1 (hm y hy))⟩

/-- A reflexive well-order from a strict one. -/
lemma W_of_wo (h : ZF E) {u : M} (hu : WellOrderable E u) :
    ∃ q, W E u q ∧ ∀ z, E z q → ∃ x y, E x u ∧ E y u ∧ OP E x y z := by
  obtain ⟨r, r1, r2, r3, r4⟩ := hu
  obtain ⟨q, hq, hz⟩ := rel_ex h u (fun x y => x = y ∨ In E r x y) (fo (.eq 0 1) (fIn 4 0 1 10))
    (fun n => if n = 3 then u else r) (by simp) (by intros; simp)
  refine ⟨q, ⟨fun x => ⟨?_, fun hx => (hq x x hx hx).2 (Or.inl rfl)⟩, ?_, ?_, ?_, ?_⟩, hz⟩
  · rintro ⟨z, h1, h2⟩
    obtain ⟨x', y', hx', -, h3⟩ := hz z h2
    rw [(op_inj h1 h3).1]; exact hx'
  · intro x y z hx hy hz
    rw [hq x y hx hy, hq y z hy hz, hq x z hx hz]
    rintro (rfl | a) (rfl | b)
    · exact Or.inl rfl
    · exact Or.inr b
    · exact Or.inr a
    · exact Or.inr (r2 x y z hx hy hz a b)
  · intro x y hx hy
    rw [hq x y hx hy, hq y x hy hx]
    rintro (a | a) (b | b)
    · exact a
    · exact a
    · exact b.symm
    · exact absurd (r2 x y x hx hy hx a b) (r1 x hx)
  · intro x y hx hy
    rw [hq x y hx hy, hq y x hy hx]
    have := r3 x y hx hy
    tauto
  · intro s hs hsu
    obtain ⟨x, hx, hm⟩ := r4 s hs hsu
    refine ⟨x, hx, fun y hy => (hq x y (hsu x hx) (hsu y hy)).2 ?_⟩
    have := r3 x y (hsu x hx) (hsu y hy)
    have := hm y hy
    tauto

lemma orbit_ex (h : ZF E) {N J w : M} (hw : E w N)
    (hN : ∀ x y, E x N → In E J x y → E y N) :
    ∃ O, Orbit E J w O ∧ ∀ x, E x O → E x N := by
  obtain ⟨O, hO⟩ := h.separation (.all 3 (fimp (.mem 1 3) (fimp (.all 4 (.all 5 (fimp (.mem 4 3)
    (fimp (fIn 2 4 5 10) (.mem 5 3))))) (.mem 0 3)))) (fun n => if n = 1 then w else J) 0 N
  simp at hO
  refine ⟨O, ⟨(hO w).2 ⟨hw, fun A a _ => a⟩, ?_, ?_⟩, fun x hx => ((hO x).1 hx).1⟩
  · intro x y hx hxy
    obtain ⟨a, b⟩ := (hO x).1 hx
    exact (hO y).2 ⟨hN x y a hxy, fun A c d => d x y (b A c d) hxy⟩
  · intro A a b x hx
    exact ((hO x).1 hx).2 A a b

lemma ind (h : ZF E) {J w O : M} (hO : Orbit E J w O) (P : M → Prop) (φ : Fm) (e : ℕ → M)
    (hP : ∀ x, Sat E φ (update e 0 x) ↔ P x) (hb : P w)
    (hs : ∀ x y, E x O → In E J x y → P x → P y) : ∀ x, E x O → P x := by
  obtain ⟨A, hA⟩ := h.separation φ e 0 O
  simp only [hP] at hA
  intro x hx
  refine ((hA x).1 (hO.2.2 A ((hA w).2 ⟨hO.1, hb⟩) ?_ x hx)).2
  intro x y hx hxy
  obtain ⟨a, b⟩ := (hA x).1 hx
  exact (hA y).2 ⟨hO.2.1 x y a hxy, hs x y a hxy b⟩

lemma pred (h : ZF E) {J w O : M} (hO : Orbit E J w O) :
    ∀ x, E x O → x = w ∨ ∃ y, E y O ∧ In E J y x := by
  refine ind h hO _ (fo (.eq 0 1) (fex 4 (.and (.mem 4 2) (fIn 3 4 0 10))))
    (fun n => if n = 1 then w else if n = 2 then O else J) (by intro x; simp) (Or.inl rfl) ?_
  intro x y hx hxy _
  exact Or.inr ⟨x, hx, hxy⟩

lemma irr (h : ZF E) (a : M) : ¬ E a a := by
  intro ha
  obtain ⟨p, hp⟩ := h.pairing a a
  obtain ⟨x, hx, hm⟩ := h.foundation p ⟨a, (hp a).2 (Or.inl rfl)⟩
  have : x = a := by have := (hp x).1 hx; tauto
  subst this
  exact hm x ha hx

def Tr (E : M → M → Prop) (a : M) : Prop := ∀ x, E x a → ∀ y, E y x → E y a

lemma W_dom (h : ZF E) {a b q : M} (h1 : W E a q) (h2 : W E b q) : a = b :=
  h.ext _ _ fun x => (h1.1 x).symm.trans (h2.1 x)

def L (E : M → M → Prop) (O x a : M) : Prop := E a O ∧ E x a ∧ ∀ b, E b O → E b a → ¬ E x b

def fL (x a : ℕ) : Fm :=
  .and (.mem a 4) (.and (.mem x a) (.all 8 (fimp (.mem 8 4) (fimp (.mem 8 a) (.neg (.mem x 8))))))

theorem core (h : ZF E) {N J v q0 : M} (f : M → M)
    (hfN : ∀ x, E x N → E (f x) N)
    (hJ : ∀ x y, E x N → (In E J x y ↔ y = f x))
    (hmem : ∀ x y, E x N → E y N → (E (f x) (f y) ↔ E x y))
    (hT : ∀ x, E x N → Tr E x → Tr E (f x))
    (hW : ∀ x q, E x N → E q N → (W E (f x) (f q) ↔ W E x q))
    (hv : E v N) (hvT : Tr E v) (hvf : E v (f v)) (hq : E q0 N) (hWv : W E v q0) :
    ∃ O U, Orbit E J v O ∧ (∀ x, E x U ↔ ∃ y, E y O ∧ E x y) ∧ WellOrderable E U := by
  have hN : ∀ x y, E x N → In E J x y → E y N := by
    intro x y hx hxy
    rw [(hJ x y hx).1 hxy]; exact hfN x hx
  obtain ⟨O, hO, hON⟩ := orbit_ex h hv hN
  obtain ⟨Q, hQ, hQN⟩ := orbit_ex h hq hN
  have sO : ∀ x, E x O → E (f x) O := fun x hx => hO.2.1 x _ hx ((hJ x _ (hON x hx)).2 rfl)
  have sQ : ∀ x, E x Q → E (f x) Q := fun x hx => hQ.2.1 x _ hx ((hJ x _ (hQN x hx)).2 rfl)
  have pO : ∀ x, E x O → x = v ∨ ∃ y, E y O ∧ x = f y := by
    intro x hx
    rcases pred h hO x hx with a | ⟨y, a, b⟩
    · exact Or.inl a
    · exact Or.inr ⟨y, a, (hJ _ _ (hON y a)).1 b⟩
  have pQ : ∀ x, E x Q → x = q0 ∨ ∃ y, E y Q ∧ x = f y := by
    intro x hx
    rcases pred h hQ x hx with a | ⟨y, a, b⟩
    · exact Or.inl a
    · exact Or.inr ⟨y, a, (hJ _ _ (hQN y a)).1 b⟩
  have h1 : ∀ a, E a O → Tr E a := by
    refine ind h hO _ (.all 1 (fimp (.mem 1 0) (.all 2 (fimp (.mem 2 1) (.mem 2 0)))))
      (fun _ => v) (by intro x; simp [Tr]) hvT ?_
    intro x y hx hxy hp
    rw [(hJ x y (hON x hx)).1 hxy]; exact hT x (hON x hx) hp
  have h2' : ∀ a, E a O → ∃ b, In E J a b ∧ E a b := by
    refine ind h hO _ (fex 1 (.and (fIn 2 0 1 10) (.mem 0 1)))
      (fun _ => J) (by intro x; simp) ⟨f v, (hJ _ _ hv).2 rfl, hvf⟩ ?_
    rintro x y hx hxy ⟨b, hb, hxb⟩
    have hx' := hON x hx
    have e1 := (hJ x y hx').1 hxy
    have e2 := (hJ x b hx').1 hb
    subst e1; subst e2
    exact ⟨f (f x), (hJ _ _ (hfN x hx')).2 rfl, (hmem _ _ hx' (hfN x hx')).2 hxb⟩
  have h2 : ∀ a, E a O → E a (f a) := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := h2' a ha
    rwa [(hJ a b (hON a ha)).1 hb] at hab
  have h3 : ∀ a, E a O → a = v ∨ E v a := by
    refine ind h hO _ (fo (.eq 0 1) (.mem 1 0)) (fun _ => v) (by intro x; simp) (Or.inl rfl) ?_
    intro x y hx hxy hp
    rw [(hJ x y (hON x hx)).1 hxy]
    rcases hp with e | e
    · rw [e]; exact Or.inr hvf
    · exact Or.inr (h1 _ (sO x hx) x (h2 x hx) v e)
  have hvs : ∀ a, E a O → v ≠ f a := by
    intro a ha e
    have h4 : E v (f a) := by
      rcases h3 a ha with e | e
      · rw [e]; exact hvf
      · exact h1 _ (sO a ha) a (h2 a ha) v e
    rw [← e] at h4
    exact irr h v h4
  have h5 : ∀ a, E a O → ∀ b, E b O → E a b ∨ a = b ∨ E b a := by
    refine ind h hO _ (.all 1 (fimp (.mem 1 2) (fo (.mem 0 1) (fo (.eq 0 1) (.mem 1 0)))))
      (fun _ => O) (by intro x; simp) ?_ ?_
    · intro b hb
      rcases h3 b hb with e | e
      · exact Or.inr (Or.inl e.symm)
      · exact Or.inl e
    · intro x y hx hxy hp b hb
      rw [(hJ x y (hON x hx)).1 hxy]
      rcases pO b hb with e | ⟨c, hc, e⟩
      · subst e
        rcases h3 _ (sO x hx) with e | e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
      · subst e
        rw [hmem _ _ (hON x hx) (hON c hc), hmem _ _ (hON c hc) (hON x hx)]
        rcases hp c hc with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl (by rw [e]))
        · exact Or.inr (Or.inr e)
  have h6 : ∀ q, E q Q → ∃ a, E a O ∧ W E a q := by
    refine ind h hQ _ (fex 1 (.and (.mem 1 2) (fW 1 0 10)))
      (fun _ => O) (by intro x; simp) ⟨v, hO.1, hWv⟩ ?_
    rintro x y hx hxy ⟨a, ha, hp⟩
    rw [(hJ x y (hQN x hx)).1 hxy]
    exact ⟨f a, sO a ha, (hW _ _ (hON a ha) (hQN x hx)).2 hp⟩
  have h7 : ∀ a, E a O → ∃ q, E q Q ∧ W E a q := by
    refine ind h hO _ (fex 1 (.and (.mem 1 2) (fW 0 1 10)))
      (fun _ => Q) (by intro x; simp) ⟨q0, hQ.1, hWv⟩ ?_
    rintro x y hx hxy ⟨a, ha, hp⟩
    rw [(hJ x y (hON x hx)).1 hxy]
    exact ⟨f a, sQ a ha, (hW _ _ (hON x hx) (hQN a ha)).2 hp⟩
  have hbase : ∀ q, E q Q → W E v q → q = q0 := by
    intro q hq' hw
    rcases pQ q hq' with e | ⟨r, hr, e⟩
    · exact e
    · subst e
      obtain ⟨a, ha, hp⟩ := h6 r hr
      exact absurd (W_dom h hw ((hW _ _ (hON a ha) (hQN r hr)).2 hp)) (hvs a ha)
  have h8 : ∀ a, E a O → ∀ q r, E q Q → E r Q → W E a q → W E a r → q = r := by
    refine ind h hO _ (.all 1 (.all 2 (fimp (.mem 1 3) (fimp (.mem 2 3) (fimp (fW 0 1 10)
      (fimp (fW 0 2 10) (.eq 1 2))))))) (fun _ => Q) (by intro x; simp) ?_ ?_
    · intro q r hq' hr a b
      rw [hbase q hq' a, hbase r hr b]
    · intro x y hx hxy hp q r hq' hr a b
      rw [(hJ x y (hON x hx)).1 hxy] at a b
      rcases pQ q hq' with e | ⟨q1, hq1, e⟩
      · subst e; exact absurd (W_dom h hWv a) (hvs x hx)
      rcases pQ r hr with e' | ⟨r1, hr1, e'⟩
      · subst e'; exact absurd (W_dom h hWv b) (hvs x hx)
      subst e; subst e'
      rw [hW _ _ (hON x hx) (hQN _ hq1)] at a
      rw [hW _ _ (hON x hx) (hQN _ hr1)] at b
      rw [hp q1 r1 hq1 hr1 a b]
  obtain ⟨U, hU⟩ := h.union O
  have Lex : ∀ x, E x U → ∃ a, L E O x a := by
    intro x hx
    obtain ⟨S, hS⟩ := h.separation (.mem 1 0) (fun _ => x) 0 O
    simp at hS
    obtain ⟨z, hz, hxz⟩ := (hU x).1 hx
    obtain ⟨a, ha, hm⟩ := h.foundation S ⟨z, (hS z).2 ⟨hz, hxz⟩⟩
    exact ⟨a, ((hS a).1 ha).1, ((hS a).1 ha).2, fun b hb hba hxb => hm b hba ((hS b).2 ⟨hb, hxb⟩)⟩
  have Lun : ∀ x a b, L E O x a → L E O x b → a = b := by
    rintro x a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    rcases h5 a a1 b b1 with e | e | e
    · exact absurd a2 (b3 a a1 e)
    · exact e
    · exact absurd b2 (a3 b b1 e)
  refine ⟨O, U, hO, hU, ?_⟩
  refine wo_mk h U (fun x y => ∃ a b, L E O x a ∧ L E O y b ∧ (E a b ∨ (a = b ∧ x ≠ y ∧
      ∃ q, E q Q ∧ W E a q ∧ In E q x y)))
    (fex 6 (fex 7 (.and (fL 0 6) (.and (fL 1 7) (fo (.mem 6 7) (.and (.eq 6 7)
      (.and (.neg (.eq 0 1)) (fex 9 (.and (.mem 9 5) (.and (fW 6 9 20) (fIn 9 0 1 20)))))))))))
    (fun n => if n = 3 then U else if n = 4 then O else Q) (by simp)
    (by intros; simp [fL, L]) ?_ ?_ ?_ ?_
  · rintro x hx ⟨a, b, ha, hb, e | e⟩
    · rw [Lun x a b ha hb] at e; exact irr h b e
    · exact e.2.1 rfl
  · rintro x y z hx hy hz ⟨a, b, ha, hb, e⟩ ⟨b', c, hb', hc, e'⟩
    have := Lun y b b' hb hb'
    subst this
    refine ⟨a, c, ha, hc, ?_⟩
    rcases e with e | ⟨rfl, n1, q, q1, q2, q3⟩
    · rcases e' with e' | ⟨rfl, -⟩
      · exact Or.inl (h1 c hc.1 b e' a e)
      · exact Or.inl e
    · rcases e' with e' | ⟨rfl, n2, r, r1, r2, r3⟩
      · exact Or.inl e'
      · have := h8 a ha.1 q r q1 r1 q2 r2
        subst this
        refine Or.inr ⟨rfl, ?_, q, q1, q2, q2.2.1 x y z ha.2.1 hb.2.1 hc.2.1 q3 r3⟩
        rintro rfl
        exact n1 (q2.2.2.1 _ _ ha.2.1 hb.2.1 q3 r3)
  · intro x y hx hy
    obtain ⟨a, ha⟩ := Lex x hx
    obtain ⟨b, hb⟩ := Lex y hy
    by_cases hxy : x = y
    · exact Or.inr (Or.inl hxy)
    rcases h5 a ha.1 b hb.1 with e | e | e
    · exact Or.inl ⟨a, b, ha, hb, Or.inl e⟩
    · subst e
      obtain ⟨q, q1, q2⟩ := h7 a ha.1
      rcases q2.2.2.2.1 x y ha.2.1 hb.2.1 with t | t
      · exact Or.inl ⟨a, a, ha, hb, Or.inr ⟨rfl, hxy, q, q1, q2, t⟩⟩
      · exact Or.inr (Or.inr ⟨a, a, hb, ha, Or.inr ⟨rfl, Ne.symm hxy, q, q1, q2, t⟩⟩)
    · exact Or.inr (Or.inr ⟨b, a, hb, ha, Or.inl e⟩)
  · rintro s ⟨x0, hx0⟩ hsU
    obtain ⟨S, hS⟩ := h.separation (fex 1 (.and (.mem 1 2) (.mem 1 0))) (fun _ => s) 0 O
    simp at hS
    obtain ⟨z, hz, hxz⟩ := (hU x0).1 (hsU x0 hx0)
    obtain ⟨a, ha, hm⟩ := h.foundation S ⟨z, (hS z).2 ⟨hz, x0, hx0, hxz⟩⟩
    obtain ⟨haO, x1, hx1, hx1a⟩ := (hS a).1 ha
    obtain ⟨t, ht⟩ := h.separation (.mem 0 1) (fun _ => a) 0 s
    simp at ht
    obtain ⟨q, q1, q2⟩ := h7 a haO
    obtain ⟨x, hx, hl⟩ := q2.2.2.2.2 t ⟨x1, (ht x1).2 ⟨hx1, hx1a⟩⟩ (fun x hx => ((ht x).1 hx).2)
    obtain ⟨hxs, hxa⟩ := (ht x).1 hx
    have hLx : L E O x a := ⟨haO, hxa, fun b hb hba hxb => hm b hba ((hS b).2 ⟨hb, x, hxs, hxb⟩)⟩
    refine ⟨x, hxs, ?_⟩
    rintro y hy ⟨b, a', hb, ha', e⟩
    have := Lun x a a' hLx ha'
    subst this
    rcases e with e | ⟨rfl, n, r, r1, r2, r3⟩
    · exact hm b e ((hS b).2 ⟨hb.1, y, hy, hb.2.1⟩)
    · have := h8 b haO q r q1 r1 q2 r2
      subst this
      exact n (q2.2.2.1 _ _ hb.2.1 hxa r3 (hl y ((ht y).2 ⟨hy, hb.2.1⟩)))

/-- The structure on the elements of N. -/
abbrev RN (E : M → M → Prop) (N : M) := OMA.S_mo_290292.Rel E N

section
variable {N : M} (hTN : ∀ x, E x N → ∀ y, E y x → E y N)
include hTN

lemma isP_abs (x y p : {x // E x N}) : IsP (RN E N) x y p ↔ IsP E x.1 y.1 p.1 := by
  constructor
  · intro H q
    constructor
    · intro hq
      have := (H ⟨q, hTN _ p.2 q hq⟩).1 hq
      simpa [Subtype.ext_iff] using this
    · rintro (e | e)
      · subst e; exact (H x).2 (Or.inl rfl)
      · subst e; exact (H y).2 (Or.inr rfl)
  · intro H q
    have := H q.1
    simpa [Subtype.ext_iff, OMA.S_mo_290292.Rel] using this

lemma in_abs (r x y : {x // E x N}) : In (RN E N) r x y ↔ In E r.1 x.1 y.1 := by
  constructor
  · rintro ⟨z, ⟨u, w, a, b, c⟩, hz⟩
    rw [isP_abs hTN] at a b c
    exact ⟨z.1, ⟨u.1, w.1, a, b, c⟩, hz⟩
  · rintro ⟨z, ⟨u, w, a, b, c⟩, hz⟩
    have zN := hTN _ r.2 z hz
    have uN := hTN _ zN u ((c u).2 (Or.inl rfl))
    have wN := hTN _ zN w ((c w).2 (Or.inr rfl))
    exact ⟨⟨z, zN⟩, ⟨⟨u, uN⟩, ⟨w, wN⟩, (isP_abs hTN _ _ _).2 a, (isP_abs hTN _ _ _).2 b,
      (isP_abs hTN _ _ _).2 c⟩, hz⟩

lemma W_abs (hsub : ∀ x y, E x N → (∀ z, E z y → E z x) → E y N) (u q : {x // E x N}) :
    W (RN E N) u q ↔ W E u.1 q.1 := by
  have m : ∀ x, E x u.1 → E x N := hTN _ u.2
  constructor
  · rintro ⟨w1, w2, w3, w4, w5⟩
    simp only [in_abs hTN] at w1 w2 w3 w4 w5
    refine ⟨fun x => ⟨fun hx => ?_, fun hx => (w1 ⟨x, m x hx⟩).2 hx⟩, ?_, ?_, ?_, ?_⟩
    · have xN : E x N := by
        obtain ⟨z, ⟨p, w, a, b, c⟩, hz⟩ := hx
        exact hTN _ (hTN _ (hTN _ q.2 z hz) p ((c p).2 (Or.inl rfl))) x ((a x).2 (Or.inl rfl))
      exact (w1 ⟨x, xN⟩).1 hx
    · intro x y z hx hy hz
      exact w2 ⟨x, m x hx⟩ ⟨y, m y hy⟩ ⟨z, m z hz⟩ hx hy hz
    · intro x y hx hy a b
      exact congrArg Subtype.val (w3 ⟨x, m x hx⟩ ⟨y, m y hy⟩ hx hy a b)
    · intro x y hx hy
      exact w4 ⟨x, m x hx⟩ ⟨y, m y hy⟩ hx hy
    · rintro s ⟨x, hx⟩ hs
      obtain ⟨y, hy, hm⟩ := w5 ⟨s, hsub _ _ u.2 hs⟩ ⟨⟨x, m x (hs x hx)⟩, hx⟩ (fun z hz => hs z.1 hz)
      exact ⟨y.1, hy, fun z hz => hm ⟨z, m z (hs z hz)⟩ hz⟩
  · rintro ⟨w1, w2, w3, w4, w5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [in_abs hTN]
    · exact fun x => w1 x.1
    · exact fun x y z => w2 x.1 y.1 z.1
    · exact fun x y hx hy a b => Subtype.ext (w3 x.1 y.1 hx hy a b)
    · exact fun x y => w4 x.1 y.1
    · rintro s ⟨x, hx⟩ hs
      have hs' : ∀ z, E z s.1 → E z u.1 := fun z hz => hs ⟨z, hTN _ s.2 z hz⟩ hz
      obtain ⟨y, hy, hm⟩ := w5 s.1 ⟨x.1, hx⟩ hs'
      exact ⟨⟨y, hTN _ s.2 y hy⟩, hy, fun z hz => hm z.1 hz⟩

lemma Tr_abs (u : {x // E x N}) : Tr (RN E N) u ↔ Tr E u.1 := by
  constructor
  · intro H x hx y hy
    have xN := hTN _ u.2 x hx
    exact H ⟨x, xN⟩ hx ⟨y, hTN _ xN y hy⟩ hy
  · exact fun H x hx y hy => H x.1 hx y.1 hy
end
end
end OMA_Helpers

open OMA.S_mo_290292 OMA_Helpers Function in
theorem OMA.solution : type_of% @OMA.S_mo_290292.main := by
  intro M E h N J j hTN hsub hJ hj v hvT hvC hvj hvW
  have eW : ∀ u q, W E (j u).1 (j q).1 ↔ W E u.1 q.1 := by
    intro u q
    have := hj (fW 0 1 10) (fun n => if n = 0 then u else q)
    rw [sat_fW _ (by norm_num) (by norm_num), sat_fW _ (by norm_num) (by norm_num)] at this
    exact (W_abs hTN hsub (j u) (j q)).symm.trans (this.trans (W_abs hTN hsub u q))
  have eT : ∀ u, Tr E u.1 → Tr E (j u).1 := by
    intro u hu
    have := hj (.all 1 (fimp (.mem 1 0) (.all 2 (fimp (.mem 2 1) (.mem 2 0))))) (fun _ => u)
    simp only [sat_all, sat_fimp, sat_mem] at this
    exact (Tr_abs hTN (j u)).1 (this.2 ((Tr_abs hTN u).2 hu))
  have eM : ∀ u w, E (j u).1 (j w).1 ↔ E u.1 w.1 := by
    intro u w
    exact hj (.mem 0 1) (fun n => if n = 0 then u else w)
  have eQ : ∃ q, W (RN E N) v q := by
    have := hj (.all 1 (fimp (.mem 1 0) (fex 2 (fW 1 2 10)))) (fun _ => v)
    simp only [sat_all, sat_fimp, sat_mem, sat_fex] at this
    have h2 := this.2 (by
      intro u hu
      have hu' : E u.1 v.1 := hu
      obtain ⟨q, hq, hz⟩ := W_of_wo h (hvW u.1 hu')
      have qN : E q N := by
        refine hsub v.1 q v.2 fun z hzq => ?_
        obtain ⟨x, y, hx, hy, hp⟩ := hz z hzq
        exact hvC u.1 z hu' (op_sub hp hx hy)
      refine ⟨⟨q, qN⟩, ?_⟩
      rw [sat_fW _ (by norm_num) (by norm_num)]
      exact (W_abs hTN hsub u ⟨q, qN⟩).2 hq) v hvj
    obtain ⟨q, hq⟩ := h2
    rw [sat_fW _ (by norm_num) (by norm_num)] at hq
    exact ⟨q, hq⟩
  obtain ⟨q0, hq0⟩ := eQ
  rw [W_abs hTN hsub] at hq0
  refine ⟨wo_of_W h hq0, ?_⟩
  classical
  let f : M → M := fun x => if hx : E x N then (j ⟨x, hx⟩).1 else x
  have hf : ∀ x (hx : E x N), f x = (j ⟨x, hx⟩).1 := fun x hx => dif_pos hx
  refine core h (N := N) (q0 := q0.1) f ?_ ?_ ?_ ?_ ?_ v.2 hvT ?_ q0.2 hq0
  · intro x hx; rw [hf x hx]; exact (j _).2
  · intro x y hx
    rw [hJ, hf x hx]
    constructor
    · rintro ⟨_, hy, e⟩; rw [e]
    · rintro rfl; exact ⟨hx, (j _).2, rfl⟩
  · intro x y hx hy; rw [hf x hx, hf y hy]; exact eM _ _
  · intro x hx; rw [hf x hx]; exact eT ⟨x, hx⟩
  · intro x y hx hy; rw [hf x hx, hf y hy]; exact eW ⟨x, hx⟩ ⟨y, hy⟩
  · rw [hf v.1 v.2]; exact hvj
