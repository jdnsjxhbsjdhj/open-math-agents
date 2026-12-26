import OMAStatements.S_mo_384933

namespace OMA.P_mo_384933

open OMA.S_mo_384933

open ZFSet

/-! ### Predicates with bounded quantifiers -/

abbrev Ct : Type 1 := ℕ → ZFSet.{0}

def D (P : Ct → Prop) : Prop := ∃ φ, Bounded φ ∧ ∀ v, Sat φ v ↔ P v

lemma D.congr {P Q : Ct → Prop} (h : D P) (h' : ∀ v, P v ↔ Q v) : D Q := by
  obtain ⟨φ, h0, hφ⟩ := h; exact ⟨φ, h0, fun v => (hφ v).trans (h' v)⟩
lemma D.not {P : Ct → Prop} (h : D P) : D fun v => ¬ P v := by
  obtain ⟨φ, h0, hφ⟩ := h; exact ⟨.neg φ, h0, fun v => not_congr (hφ v)⟩
lemma D.and {P Q : Ct → Prop} (h : D P) (h' : D Q) : D fun v => P v ∧ Q v := by
  obtain ⟨φ, h0, hφ⟩ := h; obtain ⟨ψ, h1, hψ⟩ := h'; exact ⟨.and φ ψ, ⟨h0, h1⟩, fun v => and_congr (hφ v) (hψ v)⟩
lemma D.or {P Q : Ct → Prop} (h : D P) (h' : D Q) : D fun v => P v ∨ Q v :=
  (h.not.and h'.not).not.congr fun v => by tauto
lemma D.imp {P Q : Ct → Prop} (h : D P) (h' : D Q) : D fun v => P v → Q v :=
  (h.and h'.not).not.congr fun v => by tauto
lemma D.ball {P : ZFSet.{0} → Ct → Prop} (i : ℕ) (h : D fun w => P (w 0) fun n => w (n + 1)) : D fun v => ∀ a ∈ v i, P a v := by
  obtain ⟨φ, h0, hφ⟩ := h; exact ⟨.ball i φ, h0, fun v => forall_congr' fun a => forall_congr' fun _ => hφ (cons a v)⟩
lemma D.bex {P : ZFSet.{0} → Ct → Prop} (i : ℕ) (h : D fun w => P (w 0) fun n => w (n + 1)) : D fun v => ∃ a ∈ v i, P a v :=
  (D.ball (P := fun a v => ¬ P a v) i h.not).not.congr fun v => by push Not; rfl
lemma D.mem (i j : ℕ) : D fun v => v i ∈ v j := ⟨.mem i j, trivial, fun _ => Iff.rfl⟩
lemma D.eq (i j : ℕ) : D fun v => v i = v j := ⟨.eq i j, trivial, fun _ => Iff.rfl⟩

/-! ### Renaming of variables -/

def lift (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => r i + 1
def ren : (ℕ → ℕ) → Fm → Fm
  | r, .mem i j => .mem (r i) (r j)
  | r, .eq i j => .eq (r i) (r j)
  | r, .neg φ => .neg (ren r φ)
  | r, .and φ ψ => .and (ren r φ) (ren r ψ)
  | r, .ball i φ => .ball (r i) (ren (lift r) φ)
  | r, .all φ => .all (ren (lift r) φ)

lemma cons_lift (r : ℕ → ℕ) (a : ZFSet.{0}) (v : Ct) : (fun i => cons a v (lift r i)) = cons a fun i => v (r i) := by
  funext i; cases i <;> rfl
lemma sat_ren : ∀ (φ : Fm) (r : ℕ → ℕ) (v : Ct), Sat (ren r φ) v ↔ Sat φ fun i => v (r i) := by
  intro φ
  induction φ with
  | mem i j => exact fun r v => Iff.rfl
  | eq i j => exact fun r v => Iff.rfl
  | neg φ ih => exact fun r v => not_congr (ih r v)
  | and φ ψ ih ih' => exact fun r v => and_congr (ih r v) (ih' r v)
  | ball i φ ih => exact fun r v => forall_congr' fun a => forall_congr' fun _ => by rw [ih, cons_lift]
  | all φ ih => exact fun r v => forall_congr' fun a => forall_congr' fun _ => by rw [ih, cons_lift]
lemma bounded_ren : ∀ (φ : Fm) (r : ℕ → ℕ), Bounded φ → Bounded (ren r φ) := by
  intro φ
  induction φ with
  | mem i j => exact fun r h => h
  | eq i j => exact fun r h => h
  | neg φ ih => exact fun r h => ih r h
  | and φ ψ ih ih' => exact fun r h => ⟨ih r h.1, ih' r h.2⟩
  | ball i φ ih => exact fun r h => ih _ h
  | all φ ih => exact fun r h => h
lemma ren_ex (k : ℕ) : ∀ (r : ℕ → ℕ) (φ : Fm), ∃ r', ren r (ex^[k] φ) = ex^[k] (ren r' φ) := by
  induction k with
  | zero => exact fun r φ => ⟨r, rfl⟩
  | succ k ih =>
    intro r φ
    obtain ⟨r', h⟩ := ih (lift r) φ
    refine ⟨r', ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h]; rfl
lemma sigma_ren : ∀ (n : ℕ) (φ : Fm) (r : ℕ → ℕ), IsSigma n φ → IsSigma n (ren r φ) := by
  intro n
  induction n with
  | zero => exact fun φ r h => bounded_ren φ r h
  | succ n ih =>
    rintro _ r ⟨k, ψ, h, rfl⟩
    obtain ⟨r', h'⟩ := ren_ex k r (.neg ψ)
    exact ⟨k, ren r' ψ, ih _ _ h, h'⟩

lemma D.ren {P : Ct → Prop} (h : D P) (r : ℕ → ℕ) : D fun v => P fun i => v (r i) := by
  obtain ⟨φ, h0, hφ⟩ := h
  exact ⟨_, bounded_ren φ r h0, fun v => (sat_ren φ r v).trans (hφ _)⟩

/-! ### Predicates in the Levy hierarchy over H(omega_2) -/

abbrev H : Set ZFSet.{0} := Hered (Cardinal.aleph 1)

def SG (n : ℕ) (P : Ct → Prop) : Prop := ∃ φ, IsSigma n φ ∧ ∀ v : Ct, (∀ i, v i ∈ H) → (Sat φ v ↔ P v)

lemma cons_mem {a : ZFSet.{0}} {v : Ct} (ha : a ∈ H) (hv : ∀ i, v i ∈ H) : ∀ i, cons a v i ∈ H
  | 0 => ha
  | i + 1 => hv i

lemma SG.congr {n : ℕ} {P Q : Ct → Prop} (h : SG n P) (h' : ∀ v : Ct, (∀ i, v i ∈ H) → (P v ↔ Q v)) : SG n Q := by
  obtain ⟨φ, h0, hφ⟩ := h; exact ⟨φ, h0, fun v hv => (hφ v hv).trans (h' v hv)⟩
lemma SG.ren {n : ℕ} {P : Ct → Prop} (h : SG n P) (r : ℕ → ℕ) : SG n fun v => P fun i => v (r i) := by
  obtain ⟨φ, h0, hφ⟩ := h
  exact ⟨_, sigma_ren n φ r h0, fun v hv => (sat_ren φ r v).trans (hφ _ fun i => hv _)⟩
lemma SG.of_D {P : Ct → Prop} (h : D P) : SG 0 P := by
  obtain ⟨φ, h0, hφ⟩ := h; exact ⟨φ, h0, fun v _ => hφ v⟩
lemma SG.neg {n : ℕ} {P : Ct → Prop} (h : SG n P) : SG (n + 1) fun v => ¬ P v := by
  obtain ⟨φ, h0, hφ⟩ := h; exact ⟨.neg φ, ⟨0, φ, h0, rfl⟩, fun v hv => not_congr (hφ v hv)⟩
lemma sat_ex (φ : Fm) (v : Ct) : Sat (ex φ) v ↔ ∃ a ∈ H, Sat φ (cons a v) := by
  simp only [ex, Sat]; push Not; rfl
lemma SG.ex {n : ℕ} {P : ZFSet.{0} → Ct → Prop} (h : SG (n + 1) fun w => P (w 0) fun n => w (n + 1)) :
    SG (n + 1) fun v => ∃ a ∈ H, P a v := by
  obtain ⟨φ, ⟨k, ψ, h1, rfl⟩, hφ⟩ := h
  refine ⟨OMA.S_mo_384933.ex (OMA.S_mo_384933.ex^[k] (.neg ψ)), ⟨k + 1, ψ, h1, by rw [Function.iterate_succ_apply']⟩, fun v hv => ?_⟩
  rw [sat_ex]
  exact exists_congr fun a => and_congr_right fun ha => hφ _ (cons_mem ha hv)

lemma sat_cons_eta (φ : Fm) (w : Ct) : Sat φ (cons (w 0) fun n => w (n + 1)) ↔ Sat φ w := by
  rw [show cons (w 0) (fun n => w (n + 1)) = w by funext i; cases i <;> rfl]

lemma sg_bounded : ∀ (n : ℕ) (P Q : Ct → Prop), SG n P → D Q → SG n (fun v => Q v ∧ P v) ∧ SG n (fun v => Q v → P v) := by
  intro n
  induction n with
  | zero =>
    rintro P Q ⟨φ, h0, hφ⟩ ⟨ψ, h1, hψ⟩
    refine ⟨⟨.and ψ φ, ⟨h1, h0⟩, fun v hv => and_congr (hψ v) (hφ v hv)⟩, ⟨.neg (.and ψ (.neg φ)), ⟨h1, h0⟩, fun v hv => ?_⟩⟩
    simp only [Sat, hψ, hφ v hv]; tauto
  | succ n ih =>
    rintro P Q ⟨_, ⟨k, ψ, h1, rfl⟩, hφ⟩ hQ
    suffices h : ∀ k, ∀ Q, D Q → SG (n + 1) (fun v => Q v ∧ Sat (ex^[k] (.neg ψ)) v) ∧ SG (n + 1) (fun v => Q v → Sat (ex^[k] (.neg ψ)) v) from
      ⟨(h k Q hQ).1.congr fun v hv => by rw [hφ v hv], (h k Q hQ).2.congr fun v hv => by rw [hφ v hv]⟩
    clear hφ hQ Q
    intro k
    induction k with
    | zero =>
      intro Q hQ
      have h2 := ih (Sat ψ) Q ⟨ψ, h1, fun _ _ => Iff.rfl⟩ hQ
      exact ⟨h2.2.neg.congr fun v _ => by simp only [Function.iterate_zero, id, Sat]; tauto,
        h2.1.neg.congr fun v _ => by simp only [Function.iterate_zero, id, Sat]; tauto⟩
    | succ k ih' =>
      intro Q hQ
      have h2 := ih' _ (hQ.ren fun i => i + 1)
      have h3 := SG.ex (P := fun a v => Q v ∧ Sat (OMA.S_mo_384933.ex^[k] (.neg ψ)) (cons a v))
        (h2.1.congr fun w _ => by rw [sat_cons_eta])
      have h4 := SG.ex (P := fun a v => Q v → Sat (OMA.S_mo_384933.ex^[k] (.neg ψ)) (cons a v))
        (h2.2.congr fun w _ => by rw [sat_cons_eta])
      constructor
      · refine h3.congr fun v _ => ?_
        rw [Function.iterate_succ_apply', sat_ex]
        exact ⟨fun ⟨a, ha, h5, h6⟩ => ⟨h5, a, ha, h6⟩, fun ⟨h5, a, ha, h6⟩ => ⟨a, ha, h5, h6⟩⟩
      · refine h4.congr fun v hv => ?_
        rw [Function.iterate_succ_apply', sat_ex]
        by_cases h5 : Q v
        · simp only [h5, true_implies]
        · exact ⟨fun _ h6 => absurd h6 h5, fun _ => ⟨v 0, hv 0, fun h6 => absurd h6 h5⟩⟩
lemma SG.dand {n : ℕ} {P Q : Ct → Prop} (hQ : D Q) (h : SG n P) : SG n fun v => Q v ∧ P v := (sg_bounded n P Q h hQ).1
lemma SG.dimp {n : ℕ} {P Q : Ct → Prop} (hQ : D Q) (h : SG n P) : SG n fun v => Q v → P v := (sg_bounded n P Q h hQ).2
lemma SG.one {P : Ct → Prop} (h : D P) : SG 1 P := (SG.of_D h.not).neg.congr fun v _ => not_not

/-! ### Pairs -/

lemma D.sub (i j : ℕ) : D fun v => v i ⊆ v j := D.ball i (P := fun a v => a ∈ v j) (D.mem 0 (j + 1))
lemma D.emp (i : ℕ) : D fun v => v i = ∅ :=
  (D.ball i (P := fun a _ => ¬ a = a) (D.eq 0 0).not).congr fun v => by simp [ZFSet.eq_empty]
lemma D.sing (k i : ℕ) : D fun v => v k = {v i} :=
  ((D.mem i k).and (D.ball k (P := fun a v => a = v i) (D.eq 0 (i + 1)))).congr fun v => by
    constructor
    · rintro ⟨h1, h2⟩; ext a; rw [mem_singleton]; exact ⟨h2 a, by rintro rfl; exact h1⟩
    · intro h; rw [h]; simp
lemma D.upair (k i j : ℕ) : D fun v => v k = {v i, v j} :=
  ((D.mem i k).and ((D.mem j k).and (D.ball k (P := fun a v => a = v i ∨ a = v j) ((D.eq 0 (i + 1)).or (D.eq 0 (j + 1)))))).congr
    fun v => by
      constructor
      · rintro ⟨h1, h2, h3⟩; ext a; rw [mem_pair]
        exact ⟨h3 a, by rintro (rfl | rfl); exacts [h1, h2]⟩
      · intro h; rw [h]; simp
lemma D.pair (k i j : ℕ) : D fun v => v k = pair (v i) (v j) :=
  ((D.bex k (P := fun a v => a = {v i}) (D.sing 0 (i + 1))).and ((D.bex k (P := fun a v => a = {v i, v j}) (D.upair 0 (i + 1) (j + 1))).and
    (D.ball k (P := fun a v => a = {v i} ∨ a = {v i, v j}) ((D.sing 0 (i + 1)).or (D.upair 0 (i + 1) (j + 1)))))).congr fun v => by
      constructor
      · rintro ⟨⟨a, h1, rfl⟩, ⟨b, h2, rfl⟩, h3⟩; ext c; rw [ZFSet.pair, mem_pair]
        exact ⟨h3 c, by rintro (rfl | rfl); exacts [h1, h2]⟩
      · intro h; rw [h]; simp [ZFSet.pair]
lemma D.expair {P : ZFSet.{0} → ZFSet.{0} → Ct → Prop} (i : ℕ) (h : D fun w => P (w 1) (w 0) fun n => w (n + 2)) :
    D fun v => ∃ a b, v i = ZFSet.pair a b ∧ P a b v := by
  refine (D.bex i (P := fun c v => ∃ a ∈ c, ∃ b ∈ c, v i = ZFSet.pair a b ∧ P a b v) (D.bex 0 (P := fun a v => ∃ b ∈ v 0, v (i + 1) =
    ZFSet.pair a b ∧ P a b fun n => v (n + 1)) (D.bex 1 (P := fun b v => v (i + 2) = ZFSet.pair (v 0) b ∧ P (v 0) b fun n => v (n + 2))
      ((D.pair (i + 3) 1 0).and ((h.ren fun n => if n < 2 then n else n + 1).congr fun v => ?_))))).congr fun v => ?_
  · refine Eq.to_iff ?_
    congr 1
  · constructor
    · rintro ⟨c, _, a, _, b, _, h⟩; exact ⟨a, b, h⟩
    · rintro ⟨a, b, h1, h2⟩
      exact ⟨{a, b}, by rw [h1]; simp [ZFSet.pair], a, by simp, b, by simp, h1, h2⟩
lemma D.allpair {P : ZFSet.{0} → ZFSet.{0} → Ct → Prop} (i : ℕ) (h : D fun w => P (w 1) (w 0) fun n => w (n + 2)) :
    D fun v => ∀ a b, v i = ZFSet.pair a b → P a b v :=
  (D.expair (P := fun a b v => ¬ P a b v) i h.not).not.congr fun v => by push Not; rfl
lemma D.pairmem (i j k : ℕ) : D fun v => ZFSet.pair (v i) (v j) ∈ v k :=
  (D.bex k (P := fun a v => a = ZFSet.pair (v i) (v j)) (D.pair 0 (i + 1) (j + 1))).congr fun v => by simp
lemma D.ins (k i j : ℕ) : D fun v => v k = insert (v i) (v j) :=
  ((D.mem i k).and ((D.sub j k).and (D.ball k (P := fun a v => a = v i ∨ a ∈ v j) ((D.eq 0 (i + 1)).or (D.mem 0 (j + 1)))))).congr
    fun v => by
      constructor
      · rintro ⟨h1, h2, h3⟩; ext a; rw [mem_insert_iff]
        exact ⟨h3 a, by rintro (rfl | h); exacts [h1, h2 h]⟩
      · intro h; rw [h]
        exact ⟨mem_insert _ _, fun a ha => mem_insert_of_mem _ ha, fun a ha => mem_insert_iff.1 ha⟩
lemma D.insp (k i j l : ℕ) : D fun v => v k = insert (ZFSet.pair (v i) (v j)) (v l) :=
  ((D.pairmem i j k).and ((D.sub l k).and (D.ball k (P := fun a v => a = ZFSet.pair (v i) (v j) ∨ a ∈ v l)
    ((D.pair 0 (i + 1) (j + 1)).or (D.mem 0 (l + 1)))))).congr fun v => by
      constructor
      · rintro ⟨h1, h2, h3⟩; ext a; rw [mem_insert_iff]
        exact ⟨h3 a, by rintro (rfl | h); exacts [h1, h2 h]⟩
      · intro h; rw [h]
        exact ⟨mem_insert _ _, fun a ha => mem_insert_of_mem _ ha, fun a ha => mem_insert_iff.1 ha⟩

/-! ### The formulas -/

def Phi (Om Ev Th X U : ZFSet.{0}) : Prop :=
  (∀ t ∈ Th, ∀ P s, t = pair P s → ∀ Q c, s = pair Q c → ∀ a b, c = pair a b → P ⊆ X → Q ⊆ U →
    ∀ t' ∈ U, ∀ a' α, t' = pair a' α → a' = a → ∀ t'' ∈ U, ∀ b' β, t'' = pair b' β → b' = b → β ∈ α) ∧
  ∀ t ∈ U, ∀ i α, t = pair i α → i ∈ Ev → α ∈ Om

def Psi (Om Ev Th X W E : ZFSet.{0}) : Prop :=
  (∃ e ∈ E, ∃ n s, e = pair n s ∧ ∃ u r, s = pair u r ∧ n = ∅ ∧ u = ∅) ∧
  ∀ e ∈ E, ∀ n s, e = pair n s → ∀ u r, s = pair u r → Phi Om Ev Th X u →
    ∀ α ∈ W, ∃ e' ∈ E, ∃ n' s', e' = pair n' s' ∧ ∃ u' r', s' = pair u' r' ∧
      r' ∈ r ∧ n' = insert n n ∧ u' = insert (pair n α) u

lemma D.phi (o e t x u : ℕ) : D fun v => Phi (v o) (v e) (v t) (v x) (v u) :=
  (D.ball t (D.allpair 0 (D.allpair 0 (D.allpair 0 ((D.sub 5 (x + 7)).imp ((D.sub 3 (u + 7)).imp
    (D.ball (u + 7) (D.allpair 0 ((D.eq 1 4).imp (D.ball (u + 10) (D.allpair 0 ((D.eq 1 6).imp (D.mem 0 3))))))))))))).and
  (D.ball u (D.allpair 0 ((D.mem 1 (e + 3)).imp (D.mem 0 (o + 3)))))

lemma D.psi (o e t x w E : ℕ) : D fun v => Psi (v o) (v e) (v t) (v x) (v w) (v E) :=
  (D.bex E (D.expair 0 (D.expair 0 ((D.emp 3).and (D.emp 1))))).and
  (D.ball E (D.allpair 0 (D.allpair 0 ((D.phi (o + 5) (e + 5) (t + 5) (x + 5) 1).imp (D.ball (w + 5)
    (D.bex (E + 6) (D.expair 0 (D.expair 0 ((D.mem 0 6).and ((D.ins 3 9 9).and (D.insp 1 9 5 7)))))))))))

/-- j is a real with the even part x, where T is the graph of doubling. -/
def Ext (Om T x j : ZFSet.{0}) : Prop :=
  (∀ t ∈ j, ∃ n ∈ Om, ∃ m ∈ Om, t = pair n m) ∧ (∀ n ∈ Om, ∃ m ∈ Om, pair n m ∈ j) ∧
  (∀ n ∈ Om, ∀ m ∈ Om, ∀ m' ∈ Om, pair n m ∈ j → pair n m' ∈ j → m = m') ∧
  ∀ t ∈ T, ∀ n k, t = pair n k → ∀ m ∈ Om, pair n m ∈ x → pair k m ∈ j

lemma D.ext (o t x j : ℕ) : D fun v => Ext (v o) (v t) (v x) (v j) :=
  (D.ball j (D.bex (o + 1) (D.bex (o + 2) (D.pair 2 1 0)))).and ((D.ball o (D.bex (o + 1) (D.pairmem 1 0 (j + 2)))).and
  ((D.ball o (D.ball (o + 1) (D.ball (o + 2) ((D.pairmem 2 1 (j + 3)).imp ((D.pairmem 2 0 (j + 3)).imp (D.eq 1 0)))))).and
  (D.ball t (D.allpair 0 (D.ball (o + 3) ((D.pairmem 2 0 (x + 4)).imp (D.pairmem 1 0 (j + 4))))))))

/-- w is not an ordinal or f shows that w is countable. -/
def Small (Om w f : ZFSet.{0}) : Prop :=
  ¬ ((∀ a ∈ w, a ⊆ w) ∧ ∀ a ∈ w, ∀ b ∈ a, b ⊆ a) ∨
  ((∀ t ∈ f, ∀ n a, t = pair n a → ∀ t' ∈ f, ∀ n' a', t' = pair n' a' → n = n' → a = a') ∧ ∀ a ∈ w, ∃ n ∈ Om, pair n a ∈ f)

lemma D.small (o w f : ℕ) : D fun v => Small (v o) (v w) (v f) :=
  ((D.ball w (D.sub 0 (w + 1))).and (D.ball w (D.ball 0 (D.sub 0 1)))).not.or
  ((D.ball f (D.allpair 0 (D.ball (f + 3) (D.allpair 0 ((D.eq 4 1).imp (D.eq 3 0)))))).and
    (D.ball w (D.bex (o + 1) (D.pairmem 0 1 (f + 2)))))

open ZFSet Cardinal

/-! ### Hereditarily small sets -/

lemma hered_iff {k : Cardinal.{0}} {a : ZFSet.{0}} : a ∈ Hered k ↔ a.card ≤ k ∧ ∀ b ∈ a, b ∈ Hered k := hereditarily_iff
lemma range_mem {k : Cardinal.{0}} {α : Type} (f : α → ZFSet.{0}) (hα : #α ≤ k) (hf : ∀ a, f a ∈ Hered k) :
    ZFSet.range f ∈ Hered k := by
  refine hered_iff.2 ⟨?_, fun b hb => ?_⟩
  · have h := lift_card_range_le (f := f)
    rw [lift_id, lift_id] at h
    exact h.trans hα
  · obtain ⟨a, rfl⟩ := mem_range.1 hb; exact hf a
lemma empty_mem (k : Cardinal.{0}) : (∅ : ZFSet.{0}) ∈ Hered k := hered_iff.2 ⟨by simp, fun b hb => absurd hb (notMem_empty b)⟩
lemma ins_mem {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) {a b : ZFSet.{0}} (ha : a ∈ Hered k) (hb : b ∈ Hered k) : insert a b ∈ Hered k := by
  refine hered_iff.2 ⟨card_insert_le.trans (add_le_of_le hk (hered_iff.1 hb).1 (one_le_aleph0.trans hk)), fun c hc => ?_⟩
  rcases mem_insert_iff.1 hc with rfl | h
  exacts [ha, (hered_iff.1 hb).2 c h]
lemma sing_mem {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) {a : ZFSet.{0}} (ha : a ∈ Hered k) : ({a} : ZFSet.{0}) ∈ Hered k := by
  rw [← insert_empty_eq]; exact ins_mem hk ha (empty_mem k)
lemma pair_mem {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) {a b : ZFSet.{0}} (ha : a ∈ Hered k) (hb : b ∈ Hered k) : pair a b ∈ Hered k :=
  ins_mem hk (sing_mem hk ha) (sing_mem hk (ins_mem hk ha (sing_mem hk hb)))
lemma hered_mono {k l : Cardinal.{0}} (h : k ≤ l) {a : ZFSet.{0}} : a ∈ Hered k → a ∈ Hered l := by
  induction a using ZFSet.inductionOn with
  | _ a ih => exact fun ha => hered_iff.2 ⟨(hered_iff.1 ha).1.trans h, fun b hb => ih b hb ((hered_iff.1 ha).2 b hb)⟩

/-! ### Numerals and codes -/

lemma num_eq (n : ℕ) : num n = (n : Ordinal.{0}).toZFSet := by
  induction n with
  | zero => simp [num]
  | succ n ih => rw [num, ih, Nat.cast_succ, Ordinal.toZFSet_add_one]
lemma num_inj {n m : ℕ} : num n = num m ↔ n = m := by
  rw [num_eq, num_eq, Ordinal.toZFSet_injective.eq_iff, Nat.cast_inj]
lemma num_mem {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) (n : ℕ) : num n ∈ Hered k := by
  induction n with
  | zero => exact empty_mem k
  | succ n ih => exact ins_mem hk ih ih

noncomputable def Om : ZFSet.{0} := ZFSet.range num
noncomputable def Ev : ZFSet.{0} := ZFSet.range fun n => num (2 * n)

def pf {A : Type} (h : ℕ → A) (n : ℕ) : List A := (List.range n).map h
lemma pf_succ {A : Type} (h : ℕ → A) (n : ℕ) : pf h (n + 1) = pf h n ++ [h n] := by simp [pf, List.range_succ]
lemma pf_len {A : Type} (h : ℕ → A) (n : ℕ) : (pf h n).length = n := by simp [pf]
lemma pf_get {A : Type} (h : ℕ → A) (n j : ℕ) (hj : j < n) : (pf h n)[j]? = some (h j) := by simp [pf, hj]
lemma pf_inj {A : Type} {h h' : ℕ → A} {n m : ℕ} (e : pf h n = pf h' m) : n = m ∧ ∀ j < n, h j = h' j := by
  have e1 : n = m := by rw [← pf_len h n, e, pf_len]
  subst e1
  exact ⟨rfl, fun j hj => by have := pf_get h n j hj; rw [e, pf_get h' n j hj] at this; exact (Option.some.inj this).symm⟩
lemma pf_congr {A : Type} {h h' : ℕ → A} {n : ℕ} (e : ∀ j < n, h j = h' j) : pf h n = pf h' n :=
  List.map_congr_left fun j hj => e j (List.mem_range.1 hj)
lemma pf_surj {A : Type} (a : A) (l : List A) : ∃ h, l = pf h l.length := by
  refine ⟨fun j => l.getD j a, List.ext_getElem? fun j => ?_⟩
  by_cases hj : j < l.length
  · rw [pf_get _ _ _ hj]; simp [hj]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [pf_len]; omega)]

noncomputable def encP (x : R) (n : ℕ) : ZFSet.{0} := ZFSet.range fun j : Fin n => pair (num j) (num (x j))
noncomputable def encE (z : R) (n : ℕ) : ZFSet.{0} := ZFSet.range fun j : Fin n => pair (num (2 * j)) (num (z j))
noncomputable def U (h : ℕ → ZFSet.{0}) (n : ℕ) : ZFSet.{0} := ZFSet.range fun j : Fin n => pair (num j) (h j)
def cd (w : R) (n : ℕ) : ℕ := Encodable.encode (pf w n)

lemma mem_enc {x : R} {n m : ℕ} : pair (num n) (num m) ∈ enc x ↔ x n = m := by
  simp only [enc, mem_range, pair_inj, num_inj]
  exact ⟨by rintro ⟨_, rfl, rfl⟩; rfl, fun h => ⟨n, rfl, h⟩⟩
lemma mem_U {h : ℕ → ZFSet.{0}} {n i : ℕ} {a : ZFSet.{0}} : pair (num i) a ∈ U h n ↔ i < n ∧ a = h i := by
  simp only [U, mem_range, pair_inj, num_inj]
  exact ⟨by rintro ⟨j, rfl, rfl⟩; exact ⟨j.2, rfl⟩, fun ⟨h1, h2⟩ => ⟨⟨i, h1⟩, rfl, h2.symm⟩⟩
lemma U_congr {h h' : ℕ → ZFSet.{0}} {n : ℕ} (e : ∀ j < n, h j = h' j) : U h n = U h' n :=
  congrArg ZFSet.range (funext fun j : Fin n => by rw [e j j.2])
lemma U_succ (h : ℕ → ZFSet.{0}) (n : ℕ) : U h (n + 1) = insert (pair (num n) (h n)) (U h n) := by
  ext a
  simp only [U, mem_insert_iff, mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 j.2 with h1 | h1
    · exact Or.inr ⟨⟨j, h1⟩, rfl⟩
    · exact Or.inl (by rw [h1])
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨⟨n, n.lt_succ_self⟩, rfl⟩
    · exact ⟨⟨j, j.2.trans n.lt_succ_self⟩, rfl⟩
lemma encP_sub {x y : R} {n : ℕ} : encP x n ⊆ enc y ↔ ∀ j < n, x j = y j := by
  constructor
  · intro h j hj
    exact (mem_enc.1 (h (mem_range.2 ⟨⟨j, hj⟩, rfl⟩))).symm
  · intro h a ha
    obtain ⟨j, rfl⟩ := mem_range.1 ha
    exact mem_enc.2 (h j j.2).symm
lemma encE_sub {z : R} {h : ℕ → ZFSet.{0}} {n m : ℕ} : encE z n ⊆ U h m ↔ ∀ j < n, 2 * j < m ∧ num (z j) = h (2 * j) := by
  constructor
  · intro h j hj
    exact mem_U.1 (h (mem_range.2 ⟨⟨j, hj⟩, rfl⟩))
  · intro h a ha
    obtain ⟨j, rfl⟩ := mem_range.1 ha
    exact mem_U.2 (h j j.2)

/-! ### The table of finite conditions -/

noncomputable def tt (x z w : R) (n : ℕ) : ZFSet.{0} :=
  pair (encP x (n + 1)) (pair (encE z (n + 1)) (pair (num (2 * cd w n + 1)) (num (2 * cd w (n + 1) + 1))))
def ThS (O : Set R) : Set ZFSet.{0} := {t | ∃ x z w n, t = tt x z w n ∧ join (join x z) w ∉ O}

lemma tt_congr {x z w x' z' w' : R} {n : ℕ} (h1 : ∀ j < n + 1, x j = x' j) (h2 : ∀ j < n + 1, z j = z' j) (h3 : ∀ j < n + 1, w j = w' j) :
    tt x z w n = tt x' z' w' n := by
  have e1 : encP x (n + 1) = encP x' (n + 1) := congrArg ZFSet.range (funext fun j => by rw [h1 j j.2])
  have e2 : encE z (n + 1) = encE z' (n + 1) := congrArg ZFSet.range (funext fun j => by rw [h2 j j.2])
  rw [tt, tt, e1, e2, cd, cd, cd, cd, pf_congr h3, pf_congr fun j hj => h3 j (by omega)]

instance (O : Set R) : Countable (ThS O) := by
  let gd : List ℕ → R := fun l j => l.getD j 0
  have h : ThS O ⊆ Set.range fun q : (List ℕ × List ℕ) × (List ℕ × ℕ) => tt (gd q.1.1) (gd q.1.2) (gd q.2.1) q.2.2 := by
    rintro _ ⟨x, z, w, n, rfl, -⟩
    have e : ∀ x : R, ∀ j < n + 1, gd (pf x (n + 1)) j = x j := fun x j hj => by simp [gd, pf_get _ _ _ hj]
    exact ⟨((pf x (n + 1), pf z (n + 1)), (pf w (n + 1), n)), tt_congr (e x) (e z) (e w)⟩
  exact ((Set.countable_range _).mono h).to_subtype

noncomputable def Th (O : Set R) : ZFSet.{0} := ZFSet.range (Subtype.val : ThS O → ZFSet.{0})
lemma mem_Th {O : Set R} {t : ZFSet.{0}} : t ∈ Th O ↔ ∃ x z w n, t = tt x z w n ∧ join (join x z) w ∉ O := by
  rw [Th, mem_range]; simp [ThS]

def Con (O : Set R) (x : R) (h : ℕ → ZFSet.{0}) (n : ℕ) : Prop :=
  (∀ x' z' w' m, join (join x' z') w' ∉ O → (∀ j < m + 1, x' j = x j) → (∀ j < m + 1, 2 * j < n ∧ num (z' j) = h (2 * j)) →
    2 * cd w' m + 1 < n → 2 * cd w' (m + 1) + 1 < n → h (2 * cd w' (m + 1) + 1) ∈ h (2 * cd w' m + 1)) ∧
  ∀ j, 2 * j < n → ∃ k, h (2 * j) = num k

lemma phi_iff {O : Set R} {x : R} {h : ℕ → ZFSet.{0}} {n : ℕ} : Phi Om Ev (Th O) (enc x) (U h n) ↔ Con O x h n := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro x' z' w' m h3 h4 h5 h6 h7
      exact h1 _ (mem_Th.2 ⟨x', z', w', m, rfl, h3⟩) _ _ rfl _ _ rfl _ _ rfl (encP_sub.2 h4) (encE_sub.2 h5)
        _ (mem_U.2 ⟨h6, rfl⟩) _ _ rfl rfl _ (mem_U.2 ⟨h7, rfl⟩) _ _ rfl rfl
    · intro j hj
      obtain ⟨k, hk⟩ := mem_range.1 (h2 _ (mem_U.2 ⟨hj, rfl⟩) _ _ rfl (mem_range.2 ⟨j, rfl⟩))
      exact ⟨k, hk.symm⟩
  · rintro ⟨h1, h2⟩
    constructor
    · intro t ht P s h3 Q c h4 a b h5 h6 h7 t' h8 a' α h9 h10 t'' h11 b' β h12 h13
      obtain ⟨x', z', w', m, rfl, h14⟩ := mem_Th.1 ht
      obtain ⟨rfl, rfl⟩ := pair_inj.1 h3
      obtain ⟨rfl, rfl⟩ := pair_inj.1 h4
      obtain ⟨rfl, rfl⟩ := pair_inj.1 h5
      subst h9 h10 h12 h13
      obtain ⟨h15, rfl⟩ := mem_U.1 h8
      obtain ⟨h16, rfl⟩ := mem_U.1 h11
      exact h1 x' z' w' m h14 (encP_sub.1 h6) (encE_sub.1 h7) h15 h16
    · rintro t ht i α rfl hi
      obtain ⟨j, rfl⟩ := mem_range.1 hi
      obtain ⟨hj, rfl⟩ := mem_U.1 ht
      obtain ⟨k, hk⟩ := h2 j hj
      rw [hk]; exact mem_range.2 ⟨k, rfl⟩

/-! ### Infinite descending sequences and limits -/

lemma desc {A : Type} (Bad : (ℕ → A) → ℕ → Prop) (hs : ∀ h n, Bad h n → ∃ h', (∀ j < n, h' j = h j) ∧ Bad h' (n + 1))
    (h0 : ℕ → A) (n0 : ℕ) (hb : Bad h0 n0) : ∃ g : ℕ → A, ∀ k, ∃ h', (∀ j < n0 + k, h' j = g j) ∧ Bad h' (n0 + k) := by
  choose s h1 h2 using hs
  let F : (k : ℕ) → {h : ℕ → A // Bad h (n0 + k)} := fun k => Nat.rec ⟨h0, hb⟩ (fun k p => ⟨s p.1 _ p.2, h2 _ _ p.2⟩) k
  have a1 : ∀ k, ∀ j < n0 + k, (F (k + 1)).1 j = (F k).1 j := fun k j hj => h1 _ _ (F k).2 j hj
  have a2 : ∀ i k, ∀ j < n0 + k, (F (k + i)).1 j = (F k).1 j := by
    intro i
    induction i with
    | zero => exact fun k j _ => rfl
    | succ i ih => exact fun k j hj => (a1 (k + i) j (by omega)).trans (ih k j hj)
  refine ⟨fun j => (F (j + 1)).1 j, fun k => ⟨(F k).1, fun j hj => ?_, (F k).2⟩⟩
  have e1 := a2 (j + 1) k j hj
  have e2 := a2 k (j + 1) j (by omega)
  rw [show j + 1 + k = k + (j + 1) by omega] at e2
  exact e1.symm.trans e2

lemma lim {O : Set R} (hO : IsOpen O) {u : R} (s : ℕ → R) (h1 : ∀ k, s k ∉ O) (h2 : ∀ k, ∀ j < k, s k j = u j) : u ∉ O := by
  have h3 : Filter.Tendsto s Filter.atTop (nhds u) := by
    refine tendsto_pi_nhds.2 fun j => tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop j] with k hk
    exact (h2 k j hk).symm
  exact hO.isClosed_compl.mem_of_tendsto h3 (Filter.Eventually.of_forall h1)

lemma join_agree {x y x' y' : R} {n : ℕ} (h1 : ∀ j < n, x j = x' j) (h2 : ∀ j < n, y j = y' j) : ∀ j < n, join x y j = join x' y' j := by
  intro j hj
  simp only [join]
  split_ifs
  · exact h1 _ (by omega)
  · exact h2 _ (by omega)

/-! ### If there is a branch, there is no rank function -/

def Rl (O : Set R) (x z : R) (ρ' ρ : List ℕ) : Prop := ∃ w n, ρ' = pf w (n + 1) ∧ ρ = pf w n ∧ ∃ x' z' : R,
  (∀ j < n + 1, x' j = x j) ∧ (∀ j < n + 1, z' j = z j) ∧ join (join x' z') w ∉ O

lemma rl_wf {O : Set R} (hO : IsOpen O) {x z : R} (h : ∀ w, join (join x z) w ∈ O) : WellFounded (Rl O x z) := by
  by_contra hw
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ¬ Acc (Rl O x z) ρ := by
    by_contra h1; push Not at h1; exact hw ⟨h1⟩
  have child : ∀ w n, ¬ Acc (Rl O x z) (pf w n) → ∃ w', (∀ j < n, w' j = w j) ∧ ¬ Acc (Rl O x z) (pf w' (n + 1)) ∧ ∃ x' z' : R,
      (∀ j < n + 1, x' j = x j) ∧ (∀ j < n + 1, z' j = z j) ∧ join (join x' z') w' ∉ O := by
    intro w n h1
    have h2 : ∃ ρ', Rl O x z ρ' (pf w n) ∧ ¬ Acc (Rl O x z) ρ' := by
      by_contra h3; push Not at h3; exact h1 ⟨_, h3⟩
    obtain ⟨_, ⟨w', m, rfl, h3, h4⟩, h5⟩ := h2
    obtain ⟨rfl, h6⟩ := pf_inj h3
    exact ⟨w', fun j hj => (h6 j hj).symm, h5, h4⟩
  obtain ⟨w0, hw0⟩ := pf_surj 0 ρ
  rw [hw0] at hρ
  obtain ⟨g, hg⟩ := desc (fun w n => ¬ Acc (Rl O x z) (pf w n)) (fun w n h1 => by
    obtain ⟨w', h2, h3, -⟩ := child w n h1; exact ⟨w', h2, h3⟩) w0 _ hρ
  have h1 : ∀ k, ∃ s : R, s ∉ O ∧ ∀ j < k, s j = join (join x z) g j := by
    intro k
    obtain ⟨w', h2, h3⟩ := hg k
    obtain ⟨w'', h4, -, x', z', h5, h6, h7⟩ := child _ _ h3
    exact ⟨_, h7, join_agree (join_agree (fun j hj => h5 j (by omega)) fun j hj => h6 j (by omega)) fun j hj =>
      (h4 j (by omega)).trans (h2 j (by omega))⟩
  choose s h2 h3 using h1
  exact lim hO s h2 h3 (h g)

lemma rank_lt {A : Type} [Countable A] {r : A → A → Prop} (hr : WellFounded r) (f : A → Ordinal.{0})
    (hf : ∀ a, f a = ⨆ b : {b // r b a}, Order.succ (f b.1)) (a : A) : f a < Ordinal.omega 1 := by
  induction a using hr.induction with
  | _ a ih =>
    rw [hf a]
    exact Ordinal.iSup_lt_omega_one fun b => (Cardinal.isSuccLimit_omega 1).succ_lt (ih b.1 b.2)

lemma ex_rank {A : Type} [Countable A] {r : A → A → Prop} (hr : WellFounded r) :
    ∃ f : A → Ordinal.{0}, (∀ a, f a < Ordinal.omega 1) ∧ ∀ a b, r b a → f b < f a := by
  let f : A → Ordinal.{0} := hr.fix fun a ih => ⨆ b : {b // r b a}, Order.succ (ih b.1 b.2)
  have hf : ∀ a, f a = ⨆ b : {b // r b a}, Order.succ (f b.1) := fun a => hr.fix_eq _ a
  refine ⟨f, rank_lt hr f hf, fun a b h => ?_⟩
  rw [hf a]
  exact (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun b : {b // r b a} => Order.succ (f b.1)) ⟨b, h⟩)

lemma sound {O : Set R} (hO : IsOpen O) {x : R} (hx : ∃ z, ∀ w, join (join x z) w ∈ O) {W E : ZFSet.{0}} (hW : omega1 ⊆ W)
    (h : Psi Om Ev (Th O) (enc x) W E) : False := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨f, f1, f2⟩ := ex_rank (rl_wf hO hz)
  let h' : ℕ → ZFSet.{0} := fun m => if m % 2 = 0 then num (z (m / 2)) else
    ((Encodable.decode (α := List ℕ) (m / 2)).elim 0 f).toZFSet
  have e1 : ∀ j, h' (2 * j) = num (z j) := fun j => by simp [h']
  have e2 : ∀ w n, h' (2 * cd w n + 1) = (f (pf w n)).toZFSet := fun w n => by
    have a1 : (2 * cd w n + 1) % 2 ≠ 0 := by omega
    have a2 : (2 * cd w n + 1) / 2 = cd w n := by omega
    have a3 : Encodable.decode (α := List ℕ) (cd w n) = some (pf w n) := Encodable.encodek _
    simp only [h', if_neg a1, a2, a3, Option.elim]
  have e3 : ∀ m, h' m ∈ W := by
    intro m
    refine hW (Ordinal.mem_toZFSet_iff.2 ?_)
    simp only [h']
    split_ifs
    · exact ⟨_, (Ordinal.natCast_lt_omega0 _).trans (by rw [← Ordinal.omega_zero]; exact Ordinal.omega_lt_omega.2 zero_lt_one), (num_eq _).symm⟩
    · refine ⟨_, ?_, rfl⟩
      cases Encodable.decode (α := List ℕ) (m / 2) with
      | none => exact Ordinal.omega_pos 1
      | some ρ => exact f1 ρ
  have hc : ∀ n, Phi Om Ev (Th O) (enc x) (U h' n) := fun n => phi_iff.2 ⟨fun x' z' w' m h1 h2 h3 _ _ => by
    rw [e2, e2, Ordinal.toZFSet_mem_toZFSet_iff]
    exact f2 _ _ ⟨w', m, rfl, rfl, x', z', h2, fun j hj => num_inj.1 ((h3 j hj).2.trans (e1 j)), h1⟩, fun j _ => ⟨_, e1 j⟩⟩
  have key : ∀ r : ZFSet.{0}, ∀ n, pair (num n) (pair (U h' n) r) ∈ E → False := by
    intro r
    induction r using ZFSet.inductionOn with
    | _ r ih =>
      intro n hn
      obtain ⟨e', h1, n', s', rfl, u', r', rfl, h2, rfl, rfl⟩ := h.2 _ hn _ _ rfl _ _ rfl (hc n) _ (e3 n)
      refine ih r' h2 (n + 1) ?_
      rw [U_succ]; exact h1
  obtain ⟨e, h1, n, s, rfl, u, r, rfl, rfl, rfl⟩ := h.1
  refine key r 0 ?_
  have : U h' 0 = ∅ := by ext a; simp [U]
  rw [this]; exact h1

/-! ### If there is no branch, there is a rank function -/

lemma complete {O : Set R} {x : R} (hx : ∀ z, ∃ w, join (join x z) w ∉ O) {W : ZFSet.{0}} (hW : omega1 ⊆ W) (hW' : W ∈ H) :
    ∃ E ∈ H, Psi Om Ev (Th O) (enc x) W E := by
  let A : Type := Shrink.{0} W
  let o : A → ZFSet.{0} := fun a => ((equivShrink W).symm a).1
  have ho : ∀ a, o a ∈ W := fun a => ((equivShrink W).symm a).2
  have hs : ∀ a ∈ W, ∃ b, o b = a := fun a ha => ⟨equivShrink W ⟨a, ha⟩, by simp [o]⟩
  have hA : #A ≤ ℵ₁ := (hered_iff.1 hW').1
  have hk : ℵ₀ ≤ ℵ₁ := aleph0_le_aleph 1
  obtain ⟨a0, -⟩ : ∃ a0 : A, True := by
    obtain ⟨b, -⟩ := hs ∅ (hW (Ordinal.mem_toZFSet_iff.2 ⟨0, Ordinal.omega_pos 1, by simp⟩)); exact ⟨b, trivial⟩
  let V : List A → ZFSet.{0} := fun l => U (fun j => o (l.getD j a0)) l.length
  have hV : ∀ (h : ℕ → A) n, V (pf h n) = U (fun j => o (h j)) n := by
    intro h n
    simp only [V, pf_len]
    exact U_congr fun j hj => by simp [pf_get _ _ _ hj]
  let Rr : List A → List A → Prop := fun l' l => (∃ a, l' = l ++ [a]) ∧ Phi Om Ev (Th O) (enc x) (V l)
  have hwf : WellFounded Rr := by
    by_contra hw
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ¬ Acc Rr ρ := by
      by_contra h1; push Not at h1; exact hw ⟨h1⟩
    have child : ∀ (h : ℕ → A) n, ¬ Acc Rr (pf h n) → (∃ h', (∀ j < n, h' j = h j) ∧ ¬ Acc Rr (pf h' (n + 1))) ∧
        Phi Om Ev (Th O) (enc x) (U (fun j => o (h j)) n) := by
      intro h n h1
      have h2 : ∃ ρ', Rr ρ' (pf h n) ∧ ¬ Acc Rr ρ' := by
        by_contra h3; push Not at h3; exact h1 ⟨_, h3⟩
      obtain ⟨_, ⟨⟨a, rfl⟩, h4⟩, h5⟩ := h2
      refine ⟨⟨fun j => if j < n then h j else a, fun j hj => if_pos hj, ?_⟩, by rwa [hV] at h4⟩
      rw [pf_succ, if_neg (lt_irrefl n), pf_congr (h' := h) fun j hj => if_pos hj]
      exact h5
    obtain ⟨h0, hh⟩ := pf_surj a0 ρ
    rw [hh] at hρ
    obtain ⟨g, hg⟩ := desc (fun h n => ¬ Acc Rr (pf h n)) (fun h n h1 => (child h n h1).1) h0 _ hρ
    have h1 : ∀ k, Con O x (fun j => o (g j)) (ρ.length + k) := by
      intro k
      obtain ⟨h', h2, h3⟩ := hg k
      have h4 := (child _ _ h3).2
      rw [U_congr (h' := fun j => o (g j)) fun j hj => by rw [h2 j hj]] at h4
      exact phi_iff.1 h4
    have h2 : ∀ j, ∃ k, o (g (2 * j)) = num k := fun j => (h1 (2 * j + 1)).2 j (by omega)
    choose z hz using h2
    obtain ⟨w, hw'⟩ := hx z
    have h3 : ∀ n, o (g (2 * cd w (n + 1) + 1)) ∈ o (g (2 * cd w n + 1)) := fun n =>
      (h1 (2 * cd w (n + 1) + 2 * cd w n + 2 * n + 2)).1 x z w n hw' (fun _ _ => rfl) (fun j hj => ⟨by omega, (hz j).symm⟩)
        (by omega) (by omega)
    have h4 : ∀ a : ZFSet.{0}, ∀ n, o (g (2 * cd w n + 1)) = a → False := by
      intro a
      induction a using ZFSet.inductionOn with
      | _ a ih => rintro n rfl; exact ih _ (h3 n) (n + 1) rfl
    exact h4 _ 0 rfl
  let rr : List A → ZFSet.{0} := hwf.fix fun l ih => ZFSet.range fun a : {_a : A // Phi Om Ev (Th O) (enc x) (V l)} => ih (l ++ [a.1]) ⟨⟨a.1, rfl⟩, a.2⟩
  have hrr : ∀ l, rr l = ZFSet.range fun a : {_a : A // Phi Om Ev (Th O) (enc x) (V l)} => rr (l ++ [a.1]) := fun l => hwf.fix_eq _ l
  have hrH : ∀ l, rr l ∈ H := by
    intro l
    induction l using hwf.induction with
    | _ l ih => rw [hrr l]; exact range_mem _ ((mk_subtype_le _).trans hA) fun a => ih _ ⟨⟨a.1, rfl⟩, a.2⟩
  have hVH : ∀ l, V l ∈ H := fun l => range_mem _ ((mk_le_aleph0).trans hk) fun j => pair_mem hk (num_mem hk _) ((hered_iff.1 hW').2 _ (ho _))
  refine ⟨ZFSet.range fun l : List A => pair (num l.length) (pair (V l) (rr l)), range_mem _ ?_ fun l =>
    pair_mem hk (num_mem hk _) (pair_mem hk (hVH l) (hrH l)), ?_, ?_⟩
  · exact (mk_list_le_max A).trans (max_le hk hA)
  · refine ⟨_, mem_range.2 ⟨[], rfl⟩, _, _, rfl, _, _, rfl, rfl, ?_⟩
    ext a; simp [V, U]
  · intro e he n s h1 u r h2 h3 α hα
    obtain ⟨l, rfl⟩ := mem_range.1 he
    obtain ⟨rfl, rfl⟩ := pair_inj.1 h1
    obtain ⟨rfl, rfl⟩ := pair_inj.1 h2
    obtain ⟨a, rfl⟩ := hs α hα
    refine ⟨_, mem_range.2 ⟨l ++ [a], rfl⟩, _, _, rfl, _, _, rfl, ?_, ?_, ?_⟩
    · rw [hrr l]; exact mem_range.2 ⟨⟨a, h3⟩, rfl⟩
    · simp [num]
    · obtain ⟨h, hh⟩ := pf_surj a0 l
      have e1 : l ++ [a] = pf (fun j => if j < l.length then h j else a) (l.length + 1) := by
        rw [pf_succ, if_neg (lt_irrefl _), pf_congr (h' := h) fun j hj => if_pos hj, ← hh]
      have e2 : V l = U (fun j => o (h j)) l.length := by
        conv_lhs => rw [hh]
        rw [hV]
      rw [e1, hV, U_succ, e2, if_neg (lt_irrefl _)]
      congr 1
      exact U_congr fun j hj => by simp only [if_pos hj]

open ZFSet Cardinal

/-! ### Reals as sets -/

noncomputable def Dbl : ZFSet.{0} := ZFSet.range fun n => pair (num n) (num (2 * n))

lemma mem_Om {a : ZFSet.{0}} : a ∈ Om ↔ ∃ n, num n = a := mem_range
lemma join_even (x y : R) (n : ℕ) : join x y (2 * n) = x n := by simp [join]
lemma join_odd (x y : R) (n : ℕ) : join x y (2 * n + 1) = y n := by
  have e1 : (2 * n + 1) % 2 ≠ 0 := by omega
  have e2 : (2 * n + 1) / 2 = n := by omega
  simp only [join, if_neg e1, e2]

lemma ext_iff' {x : R} {j : ZFSet.{0}} : Ext Om Dbl (enc x) j ↔ ∃ y, j = enc (join x y) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 : ∀ n, ∃ m, pair (num n) (num m) ∈ j := fun n => by
      obtain ⟨m, hm, h⟩ := h2 _ (mem_Om.2 ⟨n, rfl⟩)
      obtain ⟨m, rfl⟩ := mem_Om.1 hm; exact ⟨m, h⟩
    choose u hu using h5
    have h6 : ∀ n m, pair (num n) (num m) ∈ j → u n = m := fun n m h =>
      num_inj.1 (h3 _ (mem_Om.2 ⟨n, rfl⟩) _ (mem_Om.2 ⟨_, rfl⟩) _ (mem_Om.2 ⟨_, rfl⟩) (hu n) h)
    have h7 : j = enc u := by
      ext t
      constructor
      · intro ht
        obtain ⟨n, hn, m, hm, rfl⟩ := h1 t ht
        obtain ⟨n, rfl⟩ := mem_Om.1 hn
        obtain ⟨m, rfl⟩ := mem_Om.1 hm
        exact mem_enc.2 (h6 n m ht)
      · intro ht
        obtain ⟨n, rfl⟩ := mem_range.1 ht; exact hu n
    refine ⟨fun n => u (2 * n + 1), ?_⟩
    rw [h7]
    congr 1
    funext n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [join_even]
      exact h6 _ _ (h4 _ (mem_range.2 ⟨k, rfl⟩) _ _ rfl _ (mem_Om.2 ⟨_, rfl⟩) (mem_enc.2 rfl))
    · rw [join_odd]
  · rintro ⟨y, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨n, rfl⟩ := mem_range.1 ht
      exact ⟨_, mem_Om.2 ⟨n, rfl⟩, _, mem_Om.2 ⟨_, rfl⟩, rfl⟩
    · intro n hn
      obtain ⟨n, rfl⟩ := mem_Om.1 hn
      exact ⟨_, mem_Om.2 ⟨_, rfl⟩, mem_enc.2 rfl⟩
    · intro n hn m hm m' hm' h1 h2
      obtain ⟨n, rfl⟩ := mem_Om.1 hn
      obtain ⟨m, rfl⟩ := mem_Om.1 hm
      obtain ⟨m', rfl⟩ := mem_Om.1 hm'
      rw [← mem_enc.1 h1, mem_enc.1 h2]
    · intro t ht n k h1 m hm h2
      obtain ⟨i, rfl⟩ := mem_range.1 ht
      obtain ⟨rfl, rfl⟩ := pair_inj.1 h1
      obtain ⟨m, rfl⟩ := mem_Om.1 hm
      exact mem_enc.2 ((join_even x y i).trans (mem_enc.1 h2))

abbrev HC : Set ZFSet.{0} := Hered ℵ₀
lemma hc_sub {a : ZFSet.{0}} (h : a ∈ HC) : a ∈ H := hered_mono (aleph0_le_aleph 1) h
lemma ctb {α : Type} [Countable α] (f : α → ZFSet.{0}) (hf : ∀ a, f a ∈ HC) : ZFSet.range f ∈ HC := range_mem f mk_le_aleph0 hf
lemma num_hc (n : ℕ) : num n ∈ HC := num_mem le_rfl n
lemma pair_hc {a b : ZFSet.{0}} (ha : a ∈ HC) (hb : b ∈ HC) : pair a b ∈ HC := pair_mem le_rfl ha hb
lemma om_hc : Om ∈ HC := ctb _ num_hc
lemma ev_hc : Ev ∈ HC := ctb _ fun _ => num_hc _
lemma dbl_hc : Dbl ∈ HC := ctb _ fun _ => pair_hc (num_hc _) (num_hc _)
lemma enc_hc (x : R) : enc x ∈ HC := ctb _ fun _ => pair_hc (num_hc _) (num_hc _)
lemma th_hc (O : Set R) : Th O ∈ HC := by
  refine hered_iff.2 ⟨?_, fun b hb => ?_⟩
  · have h := lift_card_range_le (f := (Subtype.val : ThS O → ZFSet.{0}))
    have h2 : Cardinal.lift.{0} #(ThS O) ≤ ℵ₀ := by rw [lift_le_aleph0]; exact mk_le_aleph0
    exact lift_le_aleph0.1 (h.trans h2)
  · obtain ⟨x, z, w, n, rfl, -⟩ := mem_Th.1 hb
    exact pair_hc (ctb _ fun _ => pair_hc (num_hc _) (num_hc _)) (pair_hc (ctb _ fun _ => pair_hc (num_hc _) (num_hc _))
      (pair_hc (num_hc _) (num_hc _)))

/-! ### The constant omega_1 -/

lemma om1_ord : IsOrdinal omega1 := isOrdinal_toZFSet _
lemma om1_mem : omega1 ∈ H := by
  have h : ∀ o : Ordinal.{0}, o ≤ Ordinal.omega 1 → o.toZFSet ∈ H := by
    intro o
    induction o using WellFoundedLT.induction with
    | _ o ih =>
      intro ho
      refine hered_iff.2 ⟨?_, fun b hb => ?_⟩
      · rw [Ordinal.card_toZFSet, ← Ordinal.card_omega 1]; exact Ordinal.card_le_card ho
      · obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hb; exact ih a ha (ha.le.trans ho)
  exact h _ le_rfl

lemma om1_good (f : ZFSet.{0}) : ¬ Small Om omega1 f := by
  rintro (h | ⟨h1, h2⟩)
  · exact h ⟨fun a ha => om1_ord.subset_of_mem ha, fun a ha b hb => (om1_ord.mem ha).subset_of_mem hb⟩
  · have h3 : ∀ a : omega1, ∃ n, pair (num n) a.1 ∈ f := fun a => by
      obtain ⟨n, hn, h⟩ := h2 a.1 a.2
      obtain ⟨n, rfl⟩ := mem_Om.1 hn; exact ⟨n, h⟩
    choose g hg using h3
    have h4 : Function.Injective g := fun a b e =>
      Subtype.ext (h1 _ (hg a) _ _ rfl _ (hg b) _ _ rfl (by rw [e]))
    have h5 : Countable omega1 := h4.countable
    have h6 := mk_le_aleph0 (α := omega1)
    rw [cardinalMk_coe_sort, lift_le_aleph0, omega1, Ordinal.card_toZFSet, Ordinal.card_omega] at h6
    exact absurd h6 (not_le.2 aleph0_lt_aleph_one)

lemma good_sup {W : ZFSet.{0}} (h : ∀ f ∈ H, ¬ Small Om W f) : omega1 ⊆ W := by
  have h1 : (∀ a ∈ W, a ⊆ W) ∧ ∀ a ∈ W, ∀ b ∈ a, b ⊆ a := by
    by_contra h2; exact h ∅ (empty_mem _) (Or.inl h2)
  have h2 : IsOrdinal W := ⟨fun a ha => h1.1 a ha, fun hy hz hw => h1.2 _ hw _ hz hy⟩
  rw [← h2.toZFSet_rank_eq, omega1, Ordinal.toZFSet_subset_toZFSet_iff]
  by_contra h3
  have h4 : W.rank.card ≤ ℵ₀ := by
    have h5 := not_le.1 h3
    rw [← Order.lt_succ_iff, succ_aleph0]
    exact Cardinal.lt_ord.1 (by rwa [ord_aleph])
  rw [← Ordinal.card_toZFSet, h2.toZFSet_rank_eq] at h4
  have h5 : Countable (Shrink.{0} W) := mk_le_aleph0_iff.1 h4
  have h6 : Countable W := (equivShrink W).injective.countable
  by_cases h7 : Nonempty W
  · obtain ⟨g, hg⟩ := exists_surjective_nat W
    have h8 : ∀ a ∈ W, a.card ≤ ℵ₀ := fun a ha => (card_mono (h1.1 a ha)).trans h4
    have h9 : ∀ a, a ∈ W → a ∈ HC := by
      intro a
      induction a using ZFSet.inductionOn with
      | _ a ih => exact fun ha => hered_iff.2 ⟨h8 a ha, fun b hb => ih b hb (h1.1 a ha hb)⟩
    refine h (ZFSet.range fun n => pair (num n) (g n).1) (hc_sub (ctb _ fun n => pair_hc (num_hc _) (h9 _ (g n).2))) (Or.inr ⟨?_, ?_⟩)
    · intro t ht n a h10 t' ht' n' a' h11 e
      obtain ⟨i, rfl⟩ := mem_range.1 ht
      obtain ⟨i', rfl⟩ := mem_range.1 ht'
      obtain ⟨rfl, rfl⟩ := pair_inj.1 h10
      obtain ⟨rfl, rfl⟩ := pair_inj.1 h11
      rw [num_inj.1 e]
    · intro a ha
      obtain ⟨n, hn⟩ := hg ⟨a, ha⟩
      exact ⟨_, mem_Om.2 ⟨n, rfl⟩, mem_range.2 ⟨n, by rw [hn]⟩⟩
  · refine h ∅ (empty_mem _) (Or.inr ⟨fun t ht => absurd ht (notMem_empty t), fun a ha => absurd ⟨⟨a, ha⟩⟩ h7⟩)

/-! ### The first level -/

/-- The definition of a Sigma^1_3 set with a set W that contains omega_1. -/
def Q (Om Ev Th Db X W : ZFSet.{0}) : Prop := ∃ j ∈ H, Ext Om Db X j ∧ ∃ E ∈ H, Psi Om Ev Th j W E

lemma q_iff {A : Set R} (hA : Proj 3 A) : ∃ O : Set R, ∀ x, ∀ W ∈ H, omega1 ⊆ W → (x ∈ A ↔ Q Om Ev (Th O) Dbl (enc x) W) := by
  obtain ⟨B, ⟨C, ⟨O, hO, hC⟩, hB⟩, hA⟩ := hA
  refine ⟨O, fun x W hW hW' => ?_⟩
  have h1 : ∀ u, u ∉ B ↔ ∃ E ∈ H, Psi Om Ev (Th O) (enc u) W E := by
    intro u
    have e : u ∈ B ↔ ∃ z, ∀ w, join (join u z) w ∈ O := by simp only [hB, hC]; push Not; rfl
    constructor
    · intro hu
      rw [e] at hu; push Not at hu
      exact complete hu hW' hW
    · rintro ⟨E, -, hE⟩ hu
      exact sound hO (e.1 hu) hW' hE
  rw [hA]
  simp only [h1]
  constructor
  · rintro ⟨y, E, hE, h2⟩
    exact ⟨_, hc_sub (enc_hc _), ext_iff'.2 ⟨y, rfl⟩, E, hE, h2⟩
  · rintro ⟨j, -, h2, E, hE, h3⟩
    obtain ⟨y, rfl⟩ := ext_iff'.1 h2
    exact ⟨y, E, hE, h3⟩

lemma sg_q (o e t d x w : ℕ) : SG 1 fun v => Q (v o) (v e) (v t) (v d) (v x) (v w) :=
  SG.ex (P := fun j v => Ext (v o) (v d) (v x) j ∧ ∃ E ∈ H, Psi (v o) (v e) (v t) j (v w) E)
    (SG.dand (D.ext (o + 1) (d + 1) (x + 1) 0) (SG.ex (P := fun E v => Psi (v (o + 1)) (v (e + 1)) (v (t + 1)) (v 0) (v (w + 1)) E)
      (SG.one (D.psi (o + 2) (e + 2) (t + 2) 1 (w + 2) 0))))

/-! ### The induction -/

/-- The set A is defined with the parameters w. -/
def Df (n : ℕ) (w : Ct) (A : Set R) : Prop := ∃ P, SG n P ∧ ∀ x, x ∈ A ↔ P (cons (enc x) w)

lemma quant {m : ℕ} {A B : Set R} {w w' : Ct} (hAB : ∀ x, x ∈ A ↔ ∃ y, join x y ∉ B) (h : Df (m + 1) w Bᶜ) (r : ℕ → ℕ)
    (hr : ∀ i, w' (r i) = w i) {a b : ℕ} (ha : w' a = Om) (hb : w' b = Dbl) : Df (m + 1) w' A := by
  obtain ⟨P, hP, h1⟩ := h
  refine ⟨fun v => ∃ j ∈ H, Ext (v (a + 1)) (v (b + 1)) (v 0) j ∧ P (cons j fun i => v (r i + 1)), ?_, fun x => ?_⟩
  · refine SG.ex (P := fun j v => Ext (v (a + 1)) (v (b + 1)) (v 0) j ∧ P (cons j fun i => v (r i + 1)))
      (SG.dand (D.ext (a + 2) (b + 2) 1 0) ((hP.ren fun i => Nat.casesOn i 0 fun i => r i + 2).congr fun v _ => ?_))
    refine Eq.to_iff (congrArg _ ?_)
    funext i; cases i <;> rfl
  · have e1 : (fun i => cons (enc x) w' (r i + 1)) = w := funext hr
    have e2 : cons (enc x) w' (a + 1) = Om := ha
    have e3 : cons (enc x) w' (b + 1) = Dbl := hb
    simp only [e1, e2, e3]
    rw [hAB]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨_, hc_sub (enc_hc _), ext_iff'.2 ⟨y, rfl⟩, (h1 _).1 hy⟩
    · rintro ⟨j, -, h2, h3⟩
      obtain ⟨y, rfl⟩ := ext_iff'.1 h2
      exact ⟨y, (h1 _).2 h3⟩

lemma Df.compl {n : ℕ} {w : Ct} {A : Set R} (h : Df n w A) : Df (n + 1) w Aᶜ := by
  obtain ⟨P, hP, h1⟩ := h
  exact ⟨_, hP.neg, fun x => not_congr (h1 x)⟩

lemma cons_hc {a : ZFSet.{0}} {p : Ct} (ha : a ∈ HC) (hp : ∀ i, p i ∈ HC) : ∀ i, cons a p i ∈ HC
  | 0 => ha
  | i + 1 => hp i

lemma lev1 : ∀ (n : ℕ) (A : Set R), Proj (n + 3) A → ∃ p : Ct, (∀ i, p i ∈ HC) ∧ Df (n + 1) (cons omega1 p) A := by
  intro n
  induction n with
  | zero =>
    intro A hA
    obtain ⟨O, hO⟩ := q_iff hA
    exact ⟨cons Om (cons Ev (cons (Th O) (cons Dbl fun _ => ∅))), cons_hc om_hc (cons_hc ev_hc (cons_hc (th_hc O) (cons_hc dbl_hc fun _ => empty_mem _))),
      _, sg_q 2 3 4 5 0 1, fun x => hO x _ om1_mem fun _ h => h⟩
  | succ n ih =>
    rintro A ⟨B, hB, hA⟩
    obtain ⟨p, hp, h⟩ := ih B hB
    refine ⟨cons Om (cons Dbl p), cons_hc om_hc (cons_hc dbl_hc hp), quant hA h.compl (fun i => Nat.casesOn i 0 fun i => i + 3) ?_
      (a := 1) (b := 2) rfl rfl⟩
    intro i; cases i <;> rfl

lemma lev2 : ∀ (n : ℕ) (A : Set R), Proj (n + 4) A → ∃ p : Ct, (∀ i, p i ∈ HC) ∧ Df (n + 2) p A := by
  intro n
  induction n with
  | zero =>
    rintro A ⟨B, hB, hA⟩
    obtain ⟨O, hO⟩ := q_iff hB
    refine ⟨cons Om (cons Ev (cons (Th O) (cons Dbl fun _ => ∅))), cons_hc om_hc (cons_hc ev_hc (cons_hc (th_hc O) (cons_hc dbl_hc fun _ => empty_mem _))),
      quant hA (m := 1) ?_ id (fun _ => rfl) (a := 0) (b := 3) rfl rfl⟩
    refine ⟨fun v => ∃ W ∈ H, ¬ ∃ f ∈ H, ¬ Small (v 1) W f → Q (v 1) (v 2) (v 3) (v 4) (v 0) W, ?_, fun x => ?_⟩
    · exact SG.ex (P := fun W v => ¬ ∃ f ∈ H, ¬ Small (v 1) W f → Q (v 1) (v 2) (v 3) (v 4) (v 0) W)
        (SG.neg (SG.ex (P := fun f v => ¬ Small (v 2) (v 0) f → Q (v 2) (v 3) (v 4) (v 5) (v 1) (v 0))
          (SG.dimp (D.small 3 1 0).not (sg_q 3 4 5 6 2 1))))
    · change x ∉ B ↔ ∃ W ∈ H, ¬ ∃ f ∈ H, ¬ Small Om W f → Q Om Ev (Th O) Dbl (enc x) W
      constructor
      · intro hx
        refine ⟨omega1, om1_mem, ?_⟩
        rintro ⟨f, -, hf⟩
        exact hx ((hO x _ om1_mem fun _ h => h).2 (hf (om1_good f)))
      · rintro ⟨W, hW, h⟩ hx
        push Not at h
        have h1 : omega1 ⊆ W := good_sup fun f hf => (h f hf).1
        exact (h ∅ (empty_mem _)).2 ((hO x W hW h1).1 hx)
  | succ n ih =>
    rintro A ⟨B, hB, hA⟩
    obtain ⟨p, hp, h⟩ := ih B hB
    exact ⟨cons Om (cons Dbl p), cons_hc om_hc (cons_hc dbl_hc hp), quant hA h.compl (fun i => i + 2) (fun _ => rfl)
      (a := 0) (b := 1) rfl rfl⟩

theorem main : ∀ (n : ℕ) (A : Set R), 1 ≤ n → Proj (n + 2) A →
    (∃ (φ : Fm) (p : ℕ → ZFSet.{0}), IsSigma n φ ∧ (∀ i, p i ∈ Hered Cardinal.aleph0) ∧
      ∀ x, x ∈ A ↔ Sat φ (cons (enc x) (cons omega1 p))) ∧
    (2 ≤ n → ∃ (φ : Fm) (p : ℕ → ZFSet.{0}), IsSigma n φ ∧ (∀ i, p i ∈ Hered Cardinal.aleph0) ∧
      ∀ x, x ∈ A ↔ Sat φ (cons (enc x) p)) := by
  intro n A hn hA
  constructor
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨p, hp, P, ⟨φ, h1, h2⟩, h3⟩ := lev1 n A hA
    exact ⟨φ, p, h1, hp, fun x => (h3 x).trans (h2 _ (cons_mem (hc_sub (enc_hc x)) (cons_mem om1_mem fun i => hc_sub (hp i)))).symm⟩
  · intro hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨p, hp, P, ⟨φ, h1, h2⟩, h3⟩ := lev2 n A hA
    exact ⟨φ, p, h1, hp, fun x => (h3 x).trans (h2 _ (cons_mem (hc_sub (enc_hc x)) fun i => hc_sub (hp i))).symm⟩

end OMA.P_mo_384933

theorem OMA.solution : type_of% @OMA.S_mo_384933.main := by
  exact OMA.P_mo_384933.main
