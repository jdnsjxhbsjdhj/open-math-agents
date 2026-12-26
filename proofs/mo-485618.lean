import OMAStatements.S_mo_485618

/-!
Source: https://mathoverflow.net/questions/485618
Credit: @Kay0k1

Craig's trick, and the arithmetic definition of the halting problem with Goedel's beta function.
-/

namespace OMA.P_mo_485618

open OMA.S_mo_485618 FirstOrder FirstOrder.Language

/-! ### The numbering is injective -/

lemma codeTerm_inj {n : ℕ} (t : Arith.Term (Empty ⊕ Fin n)) : ∀ s, codeTerm t = codeTerm s → t = s := by
  induction t with
  | var x =>
    intro s h
    rcases x with x | i
    · exact x.elim
    cases s with
    | var y =>
      rcases y with y | j
      · exact y.elim
      · simp only [codeTerm, Nat.pair_eq_pair, true_and] at h
        rw [Fin.ext h]
    | func f ts =>
      cases f <;> simp [codeTerm, symbol, Nat.pair_eq_pair] at h
  | func f ts ih =>
    intro s h
    cases s with
    | var y =>
      rcases y with y | j
      · exact y.elim
      · cases f <;> simp [codeTerm, symbol, Nat.pair_eq_pair] at h
    | func g us =>
      simp only [codeTerm, Nat.pair_eq_pair] at h
      obtain ⟨h1, h2⟩ := h
      have h3 := Encodable.encode_injective h2
      cases f <;> cases g <;> simp only [symbol] at h1 <;> first
        | (exfalso; omega)
        | (congr 1
           funext i
           exact ih i _ (congr_fun (List.ofFn_injective h3) i))

lemma code_inj {n : ℕ} (φ : Arith.BoundedFormula Empty n) : ∀ ψ, code φ = code ψ → φ = ψ := by
  induction φ with
  | falsum =>
    intro ψ h
    cases ψ with
    | falsum => rfl
    | rel r _ => exact Empty.elim r
    | _ => simp [code, Nat.pair_eq_pair] at h
  | equal t s =>
    intro ψ h
    cases ψ with
    | equal t' s' =>
      simp only [code, Nat.pair_eq_pair, true_and] at h
      rw [codeTerm_inj _ _ h.1, codeTerm_inj _ _ h.2]
    | rel r _ => exact Empty.elim r
    | _ => simp [code, Nat.pair_eq_pair] at h
  | rel r _ => exact Empty.elim r
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | imp ψ₁ ψ₂ =>
      simp only [code, Nat.pair_eq_pair, true_and] at h
      rw [ih₁ _ h.1, ih₂ _ h.2]
    | rel r _ => exact Empty.elim r
    | _ => simp [code, Nat.pair_eq_pair] at h
  | all φ ih =>
    intro ψ h
    cases ψ with
    | all ψ =>
      simp only [code, Nat.pair_eq_pair, true_and] at h
      rw [ih _ h]
    | rel r _ => exact Empty.elim r
    | _ => simp [code, Nat.pair_eq_pair] at h

/-! ### Numerals -/

def fZero : Arith.Functions 0 := ArithFn.zero
def fOne : Arith.Functions 0 := ArithFn.one
def fAdd : Arith.Functions 2 := ArithFn.add
def fMul : Arith.Functions 2 := ArithFn.mul

def tZero {α : Type} : Arith.Term α := Term.func fZero Fin.elim0
def tOne {α : Type} : Arith.Term α := Term.func fOne Fin.elim0
def tAdd {α : Type} (s t : Arith.Term α) : Arith.Term α := Term.func fAdd ![s, t]
def tMul {α : Type} (s t : Arith.Term α) : Arith.Term α := Term.func fMul ![s, t]

lemma r_zero {α : Type} (v : α → ℕ) : (tZero : Arith.Term α).realize v = 0 := rfl
lemma r_one {α : Type} (v : α → ℕ) : (tOne : Arith.Term α).realize v = 1 := rfl
lemma r_add {α : Type} (s t : Arith.Term α) (v : α → ℕ) : (tAdd s t).realize v = s.realize v + t.realize v := rfl
lemma r_mul {α : Type} (s t : Arith.Term α) (v : α → ℕ) : (tMul s t).realize v = s.realize v * t.realize v := rfl

def num {α : Type} : ℕ → Arith.Term α
  | 0 => tZero
  | k + 1 => tAdd (num k) tOne

lemma r_num {α : Type} (k : ℕ) (v : α → ℕ) : (num k : Arith.Term α).realize v = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [num, r_add, ih, r_one]

/-- Numbers of the numerals. -/
def cn (k : ℕ) : ℕ :=
  Nat.rec (Nat.pair 1 (Encodable.encode ([] : List ℕ)))
    (fun _ c => Nat.pair 3 (Encodable.encode [c, Nat.pair 2 (Encodable.encode ([] : List ℕ))])) k

lemma code_num {n : ℕ} (k : ℕ) : codeTerm (num k : Arith.Term (Empty ⊕ Fin n)) = cn k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : codeTerm (num (k + 1) : Arith.Term (Empty ⊕ Fin n)) =
        Nat.pair 3 (Encodable.encode [codeTerm (num k : Arith.Term (Empty ⊕ Fin n)),
          codeTerm (tOne : Arith.Term (Empty ⊕ Fin n))]) := rfl
    rw [h, ih]
    rfl

lemma cn_primrec : Primrec cn := by
  refine Primrec.nat_rec₁ _ ?_
  refine Primrec₂.natPair.comp (Primrec.const 3) (Primrec.encode.comp ?_)
  exact Primrec.list_cons.comp Primrec.snd (Primrec.const _)

lemma le_cn (k : ℕ) : k ≤ cn k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h : cn (k + 1) = Nat.pair 3 (Encodable.encode [cn k, Nat.pair 2 (Encodable.encode ([] : List ℕ))]) := rfl
    rw [h, Encodable.encode_list_cons]
    refine le_trans ?_ (Nat.right_le_pair _ _)
    exact Nat.succ_le_succ (ih.trans (Nat.left_le_pair _ _))

/-! ### Craig's trick -/

lemma exists_steps (p : ℕ → Prop) (hp : REPred p) : ∃ e : Nat.Partrec.Code, ∀ c, p c ↔ ∃ k, (e.evaln k c).isSome := by
  have h1 : Partrec fun c : ℕ => (Part.assert (p c) fun _ => Part.some ()).map fun _ => 0 :=
    Partrec.map hp (Computable.const 0).to₂
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 h1)
  refine ⟨e, fun c => ?_⟩
  have h2 : p c ↔ (e.eval c).Dom := by
    rw [he]
    simp [Part.assert]
  rw [h2, Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hy
    exact ⟨k, Option.isSome_iff_exists.2 ⟨y, hk⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hk
    exact ⟨y, Nat.Partrec.Code.evaln_sound hy⟩

/-- The sentence `k = k` for a numeral. -/
def pad (k : ℕ) : Arith.Sentence := BoundedFormula.equal (num k) (num k)

/-- Its number. -/
def cp (k : ℕ) : ℕ := Nat.pair 1 (Nat.pair (cn k) (cn k))

lemma code_pad (k : ℕ) : code (pad k) = cp k := by
  unfold pad cp
  rw [code, code_num]

lemma cp_primrec : Primrec cp :=
  Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp cn_primrec cn_primrec)

lemma le_cp (k : ℕ) : k ≤ cp k :=
  (le_cn k).trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))

lemma pair_mono {a b c d : ℕ} (h : a ≤ c) (h' : b ≤ d) : Nat.pair a b ≤ Nat.pair c d := by
  rcases h.eq_or_lt with rfl | h
  · rcases h'.eq_or_lt with rfl | h'
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right _ h').le
  · rcases h'.eq_or_lt with rfl | h'
    · exact (Nat.pair_lt_pair_left _ h).le
    · exact ((Nat.pair_lt_pair_left _ h).trans (Nat.pair_lt_pair_right _ h')).le

lemma craig (T : Arith.Theory) (hT : ∀ φ : Arith.Sentence, T ⊨ᵇ φ → φ ∈ T) (he : Enumerable T) :
    ∃ T₀ : Arith.Theory, DecidableAxioms T₀ ∧ ∀ φ : Arith.Sentence, φ ∈ T ↔ T₀ ⊨ᵇ φ := by
  obtain ⟨e, he⟩ := exists_steps _ he
  let A : Arith.Theory := {ψ | ∃ k, ∃ φ ∈ T, (e.evaln k (code φ)).isSome ∧ ψ = BoundedFormula.imp (pad k) φ}
  refine ⟨A, ?_, fun φ => ?_⟩
  · have h1 : PrimrecRel fun m c : ℕ => c = Nat.pair 2 (Nat.pair (cp m.unpair.1) m.unpair.2) ∧
        (e.evaln m.unpair.1 m.unpair.2).isSome = true := by
      have u1 : Primrec fun x : ℕ × ℕ => x.1.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
      have u2 : Primrec fun x : ℕ × ℕ => x.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
      refine PrimrecPred.and ?_ ?_
      · exact Primrec.eq.comp Primrec.snd (Primrec₂.natPair.comp (Primrec.const 2)
          (Primrec₂.natPair.comp (cp_primrec.comp u1) u2))
      · refine Primrec.eq.comp (Primrec.option_isSome.comp ?_) (Primrec.const true)
        exact Nat.Partrec.Code.primrec_evaln.comp ((u1.pair (Primrec.const e)).pair u2)
    have h2 : PrimrecPred fun c : ℕ => ∃ m < c + 1, c = Nat.pair 2 (Nat.pair (cp m.unpair.1) m.unpair.2) ∧
        (e.evaln m.unpair.1 m.unpair.2).isSome = true := h1.exists_lt.comp Primrec.succ Primrec.id
    have h3 : ∀ c : ℕ, (∃ m < c + 1, c = Nat.pair 2 (Nat.pair (cp m.unpair.1) m.unpair.2) ∧
        (e.evaln m.unpair.1 m.unpair.2).isSome = true) ↔ ∃ φ ∈ A, code φ = c := by
      intro c
      constructor
      · rintro ⟨m, -, hc, hs⟩
        obtain ⟨φ, hφ, hφ'⟩ := (he m.unpair.2).2 ⟨_, hs⟩
        refine ⟨BoundedFormula.imp (pad m.unpair.1) φ, ⟨m.unpair.1, φ, hφ, by rw [hφ']; exact hs, rfl⟩, ?_⟩
        rw [code, code_pad, hφ', hc]
      · rintro ⟨_, ⟨k, φ, hφ, hs, rfl⟩, hc⟩
        rw [code, code_pad] at hc
        refine ⟨Nat.pair k (code φ), ?_, ?_⟩
        · rw [← hc]
          exact Nat.lt_succ_of_le ((pair_mono (le_cp k) le_rfl).trans (Nat.right_le_pair _ _))
        · rw [Nat.unpair_pair]
          exact ⟨hc.symm, hs⟩
    obtain ⟨d, hd⟩ := h2.of_eq h3
    exact ⟨d, hd.to_comp⟩
  · constructor
    · intro hφ
      rw [Theory.models_sentence_iff]
      intro N
      obtain ⟨k, hk⟩ := (he (code φ)).1 ⟨φ, hφ, rfl⟩
      have h1 : N ⊨ (BoundedFormula.imp (pad k) φ : Arith.Sentence) :=
        Theory.realize_sentence_of_mem A ⟨k, φ, hφ, hk, rfl⟩
      exact h1 rfl
    · intro hφ
      refine hT φ ?_
      rw [Theory.models_sentence_iff] at hφ ⊢
      intro N
      have : N ⊨ A := by
        rw [Theory.model_iff]
        rintro _ ⟨k, ψ, hψ, -, rfl⟩
        exact fun _ => Theory.realize_sentence_of_mem T hψ
      exact hφ (Theory.ModelType.of A N)

/-! ### Definable relations of natural numbers -/

def Df {α : Type} (P : (α → ℕ) → Prop) : Prop := ∃ φ : Arith.Formula α, ∀ v, φ.Realize v ↔ P v
def Tm {α : Type} (f : (α → ℕ) → ℕ) : Prop := ∃ t : Arith.Term α, ∀ v, t.realize v = f v

section
variable {α : Type}

lemma Tm.v (a : α) : Tm fun v : α → ℕ => v a := ⟨Term.var a, fun _ => rfl⟩
lemma Tm.one : Tm fun _ : α → ℕ => 1 := ⟨tOne, fun _ => rfl⟩
lemma Tm.zero : Tm fun _ : α → ℕ => 0 := ⟨tZero, fun _ => rfl⟩
lemma Tm.add {f g : (α → ℕ) → ℕ} (hf : Tm f) (hg : Tm g) : Tm fun v => f v + g v := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  exact ⟨tAdd s t, fun v => by rw [r_add, hs, ht]⟩
lemma Tm.mul {f g : (α → ℕ) → ℕ} (hf : Tm f) (hg : Tm g) : Tm fun v => f v * g v := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  exact ⟨tMul s t, fun v => by rw [r_mul, hs, ht]⟩

lemma Df.congr {P Q : (α → ℕ) → Prop} (h : Df P) (e : ∀ v, Q v ↔ P v) : Df Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun v => (hφ v).trans (e v).symm⟩
lemma Df.eq {f g : (α → ℕ) → ℕ} (hf : Tm f) (hg : Tm g) : Df fun v => f v = g v := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  exact ⟨Term.equal s t, fun v => by rw [Formula.realize_equal, hs, ht]⟩
lemma Df.imp {P Q : (α → ℕ) → Prop} (hP : Df P) (hQ : Df Q) : Df fun v => P v → Q v := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨BoundedFormula.imp φ ψ, fun v => imp_congr (hφ v) (hψ v)⟩
lemma Df.no {P : (α → ℕ) → Prop} (hP : Df P) : Df fun v => ¬ P v := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨BoundedFormula.imp φ BoundedFormula.falsum, fun v => imp_congr (hφ v) Iff.rfl⟩
lemma Df.and {P Q : (α → ℕ) → Prop} (hP : Df P) (hQ : Df Q) : Df fun v => P v ∧ Q v :=
  (hP.imp hQ.no).no.congr fun v => by tauto
lemma Df.or {P Q : (α → ℕ) → Prop} (hP : Df P) (hQ : Df Q) : Df fun v => P v ∨ Q v :=
  (hP.no.imp hQ).congr fun v => by tauto

lemma Df.subst {β : Type} {P : (β → ℕ) → Prop} (h : Df P) (g : β → α) : Df fun v : α → ℕ => P fun b => v (g b) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.relabel g, fun v => by rw [Formula.realize_relabel, hφ]; rfl⟩

lemma Df.ex {P : (α → ℕ) → ℕ → Prop} (h : Df fun v : Option α → ℕ => P (fun a => v (some a)) (v none)) :
    Df fun v => ∃ x, P v x := by
  obtain ⟨φ, hφ⟩ := h
  let g : Option α → α ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl
  refine ⟨(φ.relabel g).iExs Unit, fun v => ?_⟩
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨i, hi⟩
    rw [Formula.realize_relabel, hφ] at hi
    exact ⟨i (), hi⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun _ => x, ?_⟩
    rw [Formula.realize_relabel, hφ]
    exact hx

lemma Df.all {P : (α → ℕ) → ℕ → Prop} (h : Df fun v : Option α → ℕ => P (fun a => v (some a)) (v none)) :
    Df fun v => ∀ x, P v x :=
  (Df.ex (P := fun v x => ¬ P v x) h.no).no.congr fun v => by push Not; rfl

lemma dLt (a b : α) : Df fun v : α → ℕ => v a < v b := by
  refine (Df.ex (P := fun v d => v a + d + 1 = v b)
    (Df.eq (((Tm.v (some a)).add (Tm.v none)).add Tm.one) (Tm.v (some b)))).congr fun v => ?_
  constructor
  · intro h; exact ⟨v b - v a - 1, by omega⟩
  · rintro ⟨d, hd⟩; omega

lemma dPair (a b c : α) : Df fun v : α → ℕ => Nat.pair (v a) (v b) = v c := by
  refine (Df.or ((dLt a b).and (Df.eq (((Tm.v b).mul (Tm.v b)).add (Tm.v a)) (Tm.v c)))
    ((dLt a b).no.and (Df.eq ((((Tm.v a).mul (Tm.v a)).add (Tm.v a)).add (Tm.v b)) (Tm.v c)))).congr fun v => ?_
  unfold Nat.pair
  split_ifs with h <;> simp [h]

lemma beta_iff (m i x : ℕ) : Nat.beta m i = x ↔ ∃ p r y, Nat.pair p r = m ∧ p = ((i + 1) * r + 1) * y + x ∧
    ∃ d, x + d = (i + 1) * r := by
  constructor
  · rintro rfl
    refine ⟨m.unpair.1, m.unpair.2, m.unpair.1 / ((i + 1) * m.unpair.2 + 1), Nat.pair_unpair m, (Nat.div_add_mod _ _).symm, ?_⟩
    have : m.unpair.1 % ((i + 1) * m.unpair.2 + 1) < (i + 1) * m.unpair.2 + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    exact ⟨(i + 1) * m.unpair.2 - Nat.beta m i, by unfold Nat.beta; omega⟩
  · rintro ⟨p, r, y, rfl, rfl, d, hd⟩
    unfold Nat.beta
    rw [Nat.unpair_pair]
    simp only
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

lemma dBeta (m i x : α) : Df fun v : α → ℕ => Nat.beta (v m) (v i) = v x := by
  refine Df.congr ?_ fun v => beta_iff _ _ _
  refine Df.ex (Df.ex (Df.ex (Df.and (dPair _ _ _) (Df.and ?_ (Df.ex ?_)))))
  · exact Df.eq (Tm.v _) (((((Tm.v _).add Tm.one).mul (Tm.v _)).add Tm.one).mul (Tm.v _) |>.add (Tm.v _))
  · exact Df.eq ((Tm.v _).add (Tm.v _)) (((Tm.v _).add Tm.one).mul (Tm.v _))

end

/-- The graph of a partial function is definable. -/
def Gr (f : ℕ →. ℕ) : Prop := Df fun v : Fin 2 → ℕ => v 1 ∈ f (v 0)

lemma Gr.mem {f : ℕ →. ℕ} (h : Gr f) {α : Type} (a b : α) : Df fun v : α → ℕ => v b ∈ f (v a) :=
  h.subst ![a, b]

lemma mem_pair (f g : ℕ →. ℕ) (n b : ℕ) : b ∈ (Nat.pair <$> f n <*> g n) ↔
    ∃ x y, Nat.pair x y = b ∧ x ∈ f n ∧ y ∈ g n := by
  simp only [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
    exact ⟨x, y, rfl, hx, hy⟩
  · rintro ⟨x, y, rfl, hx, hy⟩
    exact ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩

lemma mem_rec (f g : ℕ →. ℕ) (a n : ℕ) : ∀ b,
    b ∈ (Nat.rec (f a) (fun y IH => do let i ← IH; g (Nat.pair a (Nat.pair y i))) n : Part ℕ) ↔
      ∃ s : ℕ → ℕ, s 0 ∈ f a ∧ (∀ y, y < n → s (y + 1) ∈ g (Nat.pair a (Nat.pair y (s y)))) ∧ s n = b := by
  induction n with
  | zero =>
    intro b
    constructor
    · intro h; exact ⟨fun _ => b, h, fun y hy => absurd hy (by omega), rfl⟩
    · rintro ⟨s, h, -, rfl⟩; exact h
  | succ n ih =>
    intro b
    change b ∈ Part.bind _ _ ↔ _
    rw [Part.mem_bind_iff]
    constructor
    · rintro ⟨i, hi, hb⟩
      obtain ⟨s, h0, h1, rfl⟩ := (ih i).1 hi
      refine ⟨fun k => if k ≤ n then s k else b, by simpa using h0, fun y hy => ?_, by simp⟩
      by_cases hyn : y < n
      · simp only [show y + 1 ≤ n by omega, show y ≤ n by omega, if_true]
        exact h1 y hyn
      · obtain rfl : y = n := by omega
        simp only [show ¬ y + 1 ≤ y by omega, le_refl, if_true, if_false]
        exact hb
    · rintro ⟨s, h0, h1, rfl⟩
      exact ⟨s n, (ih _).2 ⟨s, h0, fun y hy => h1 y (by omega), rfl⟩, h1 n (by omega)⟩

lemma exists_beta (s : ℕ → ℕ) (n : ℕ) : ∃ m, ∀ k ≤ n, Nat.beta m k = s k := by
  refine ⟨Nat.unbeta ((List.range (n + 1)).map s), fun k hk => ?_⟩
  have := Nat.beta_unbeta_coe ((List.range (n + 1)).map s) ⟨k, by simp; omega⟩
  simpa using this

lemma graph (f : ℕ →. ℕ) (hf : Nat.Partrec f) : Gr f := by
  induction hf with
  | zero =>
    refine (Df.eq (Tm.v 1) Tm.zero).congr fun v => ?_
    exact Part.mem_some_iff
  | succ =>
    refine (Df.eq (Tm.v 1) ((Tm.v 0).add Tm.one)).congr fun v => ?_
    exact Part.mem_some_iff
  | left =>
    refine Df.congr (Df.ex (P := fun v y => Nat.pair (v 1) y = v 0) (dPair _ _ _)) fun v => ?_
    refine Part.mem_some_iff.trans ⟨fun h => ⟨(v 0).unpair.2, by rw [h, Nat.pair_unpair]⟩, ?_⟩
    rintro ⟨y, hy⟩
    simp only [← hy, Nat.unpair_pair]
  | right =>
    refine Df.congr (Df.ex (P := fun v y => Nat.pair y (v 1) = v 0) (dPair _ _ _)) fun v => ?_
    refine Part.mem_some_iff.trans ⟨fun h => ⟨(v 0).unpair.1, by rw [h, Nat.pair_unpair]⟩, ?_⟩
    rintro ⟨y, hy⟩
    simp only [← hy, Nat.unpair_pair]
  | @pair f g _ _ hf hg =>
    refine Df.congr ?_ fun v => mem_pair f g _ _
    exact Df.ex (Df.ex (Df.and (dPair _ _ _) (Df.and (hf.mem _ _) (hg.mem _ _))))
  | @comp f g _ _ hf hg =>
    refine Df.congr (Q := fun v : Fin 2 → ℕ => v 1 ∈ (g (v 0) >>= f)) ?_ fun v => Part.mem_bind_iff
    exact Df.ex (Df.and (hg.mem _ _) (hf.mem _ _))
  | @prec f g _ _ hf hg =>
    refine Df.congr (P := fun v : Fin 2 → ℕ => ∃ a n m, Nat.pair a n = v 0 ∧
      (∃ o x, o = 0 ∧ Nat.beta m o = x ∧ x ∈ f a) ∧
      (∀ y, y < n → ∃ y' x x' w w', y' = y + 1 ∧ Nat.beta m y = x ∧ Nat.beta m y' = x' ∧ Nat.pair y x = w ∧
        Nat.pair a w = w' ∧ x' ∈ g w') ∧ Nat.beta m n = v 1) ?_ fun v => ?_
    · refine Df.ex (Df.ex (Df.ex (Df.and (dPair _ _ _) (Df.and ?_ (Df.and ?_ (dBeta _ _ _))))))
      · exact Df.ex (Df.ex (Df.and (Df.eq (Tm.v _) Tm.zero) (Df.and (dBeta _ _ _) (hf.mem _ _))))
      · refine Df.all (Df.imp (dLt _ _) (Df.ex (Df.ex (Df.ex (Df.ex (Df.ex (Df.and ?_ (Df.and ?_ (Df.and ?_ (Df.and ?_
          (Df.and ?_ ?_)))))))))))
        · exact Df.eq (Tm.v _) ((Tm.v _).add Tm.one)
        · exact dBeta _ _ _
        · exact dBeta _ _ _
        · exact dPair _ _ _
        · exact dPair _ _ _
        · exact hg.mem _ _
    · refine (mem_rec f g (v 0).unpair.1 (v 0).unpair.2 (v 1)).trans ⟨?_, ?_⟩
      · rintro ⟨s, h0, h1, h2⟩
        obtain ⟨m, hm⟩ := exists_beta s (v 0).unpair.2
        refine ⟨_, _, m, Nat.pair_unpair _, ⟨0, _, rfl, hm 0 (Nat.zero_le _), h0⟩, fun y hy => ?_, (hm _ le_rfl).trans h2⟩
        exact ⟨_, _, _, _, _, rfl, hm y hy.le, hm (y + 1) hy, rfl, rfl, h1 y hy⟩
      · rintro ⟨a, n, m, h, ⟨o, x, rfl, rfl, hx⟩, h1, h2⟩
        rw [← h, Nat.unpair_pair]
        refine ⟨fun k => Nat.beta m k, hx, fun y hy => ?_, h2⟩
        obtain ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h3⟩ := h1 y hy
        exact h3
  | @rfind f _ hf =>
    refine Df.congr (P := fun v : Fin 2 → ℕ => (∃ w z, Nat.pair (v 0) (v 1) = w ∧ z = 0 ∧ z ∈ f w) ∧
      ∀ m, m < v 1 → ∃ w z, Nat.pair (v 0) m = w ∧ ¬ z = 0 ∧ z ∈ f w) ?_ fun v => ?_
    · refine Df.and ?_ (Df.all (Df.imp (dLt _ _) ?_))
      · exact Df.ex (Df.ex (Df.and (dPair _ _ _) (Df.and (Df.eq (Tm.v _) Tm.zero) (hf.mem _ _))))
      · exact Df.ex (Df.ex (Df.and (dPair _ _ _) (Df.and (Df.eq (Tm.v _) Tm.zero).no (hf.mem _ _))))
    · refine Nat.mem_rfind.trans (and_congr ?_ (forall_congr' fun m => imp_congr Iff.rfl ?_))
      · rw [Part.map_eq_map, Part.mem_map_iff]
        constructor
        · rintro ⟨z, hz, h⟩
          exact ⟨_, z, rfl, by simpa using h, hz⟩
        · rintro ⟨_, z, rfl, h, hz⟩
          exact ⟨z, hz, by simpa using h⟩
      · rw [Part.map_eq_map, Part.mem_map_iff]
        constructor
        · rintro ⟨z, hz, h⟩
          exact ⟨_, z, rfl, by simpa using h, hz⟩
        · rintro ⟨_, z, rfl, h, hz⟩
          exact ⟨z, hz, by simpa using h⟩

/-! ### A true sentence outside of the theory -/

lemma halting_formula : ∃ ψ : Arith.BoundedFormula Empty 1, ∀ (v : Empty → ℕ) (x : Fin 1 → ℕ),
    ψ.Realize v x ↔ ((Denumerable.ofNat Nat.Partrec.Code (x 0)).eval 0).Dom := by
  have h1 : Partrec fun e : ℕ => (Denumerable.ofNat Nat.Partrec.Code e).eval 0 :=
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)
  have h2 := graph _ (Partrec.nat_iff.1 h1)
  have h3 : Df fun v : Fin 1 → ℕ => ∃ y, y ∈ (Denumerable.ofNat Nat.Partrec.Code (v 0)).eval 0 :=
    Df.ex (h2.mem (some 0) none)
  obtain ⟨φ, hφ⟩ := h3
  refine ⟨BoundedFormula.relabel Sum.inr φ, fun v x => ?_⟩
  refine (Formula.realize_relabel_sumInr φ).trans ((hφ x).trans Part.dom_iff_mem.symm)

/-- The sentence which says that the program with number `e` does not halt. -/
def S (ψ : Arith.BoundedFormula Empty 1) (e : ℕ) : Arith.Sentence :=
  BoundedFormula.all (BoundedFormula.imp (BoundedFormula.equal (Term.var (Sum.inr 0)) (num e))
    (BoundedFormula.imp ψ BoundedFormula.falsum))

lemma S_true (ψ : Arith.BoundedFormula Empty 1) (e : ℕ) : ℕ ⊨ S ψ e ↔ ¬ ψ.Realize (default : Empty → ℕ) fun _ => e := by
  have h1 : ℕ ⊨ S ψ e ↔ ∀ x : ℕ, x = e → ¬ ψ.Realize (default : Empty → ℕ) (Fin.snoc default x) := by
    refine forall_congr' fun x => imp_congr ?_ ⟨fun h h' => h (by convert h'), fun h h' => h (by convert h')⟩
    change Term.realize _ _ = Term.realize _ _ ↔ _
    rw [r_num]
    rfl
  rw [h1]
  have h2 : ∀ x : ℕ, (Fin.snoc (default : Fin 0 → ℕ) x : Fin 1 → ℕ) = fun _ => x := by
    intro x
    funext i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    first | rfl | simp [Fin.snoc]
  constructor
  · intro h; rw [← h2]; exact h e rfl
  · rintro h x rfl; rw [h2]; exact h

lemma open_sentence (T : Arith.Theory) (he : Enumerable T) (htrue : ∀ φ ∈ T, ℕ ⊨ φ) :
    ∃ φ : Arith.Sentence, ℕ ⊨ φ ∧ φ ∉ T := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ⟩ := halting_formula
  let k : ℕ := code (BoundedFormula.imp ψ BoundedFormula.falsum)
  let h : Nat.Partrec.Code → ℕ := fun c =>
    Nat.pair 3 (Nat.pair 2 (Nat.pair (Nat.pair 1 (Nat.pair (Nat.pair 0 0) (cn (Encodable.encode c)))) k))
  have hh : ∀ c, code (S ψ (Encodable.encode c)) = h c := by
    intro c
    have h1 : code (S ψ (Encodable.encode c)) = Nat.pair 3 (Nat.pair 2 (Nat.pair (Nat.pair 1 (Nat.pair (Nat.pair 0 0)
        (codeTerm (num (Encodable.encode c) : Arith.Term (Empty ⊕ Fin 1))))) k)) := rfl
    rw [h1, code_num]
  have hc : Computable h := by
    refine Primrec.to_comp ?_
    exact Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp (Primrec.const _)
        (cn_primrec.comp Primrec.encode))) (Primrec.const k)))
  have h1 : REPred fun c : Nat.Partrec.Code => ∃ φ ∈ T, code φ = h c := Partrec.comp he hc
  refine ComputablePred.halting_problem_not_re 0 (h1.of_eq fun c => ?_)
  have h2 : ℕ ⊨ S ψ (Encodable.encode c) ↔ ¬ (c.eval 0).Dom := by
    rw [S_true, hψ, Denumerable.ofNat_encode]
  rw [← h2, ← hh]
  constructor
  · rintro ⟨φ, hφ, h3⟩
    rw [← code_inj _ _ h3]
    exact htrue φ hφ
  · intro h3
    exact ⟨_, hcon _ h3, rfl⟩

theorem mainT : type_of% @OMA.S_mo_485618.main := by
  refine ⟨fun φ ψ h => code_inj φ ψ h, fun T hT he => ⟨craig T hT he, fun htrue => ?_⟩⟩
  obtain ⟨φ, h1, h2⟩ := open_sentence T he htrue
  refine ⟨φ, h1, h2, fun h3 => ?_⟩
  exact (Formula.realize_not.1 (htrue _ h3)) h1

end OMA.P_mo_485618

theorem OMA.solution : type_of% @OMA.S_mo_485618.main :=
  OMA.P_mo_485618.mainT
