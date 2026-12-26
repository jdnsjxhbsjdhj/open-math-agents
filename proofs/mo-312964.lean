import OMAStatements.S_mo_312964

/-!
# Transferring the quantifier exactly-kappa-many to exactly-mu-many

Source: https://mathoverflow.net/questions/312964
Credit: @Kay0k1

The complete theory of an expansion of the ordinals up to the successor of kappa, together with
all their subsets, is transferred.  The resulting model is well-founded and yields an elementary
embedding with a normal measure on kappa, which moves kappa to mu.
-/

open Cardinal Ordinal

universe w

namespace OMA.P_mo_312964

open OMA.S_mo_312964

section Syntax

variable {κ : Cardinal.{w}} {R : ℕ → Type w} {ν : Cardinal.{w}} {M : Type w}
  {I : ∀ n, R n → Set (Fin n → M)}

def fand (hκ : ℵ₀ < κ) (a b : Fm κ R) : Fm κ R :=
  .conj (ULift Bool) ((Cardinal.lt_aleph0_of_finite _).trans hκ) (fun i => cond i.down a b)

def fimp (hκ : ℵ₀ < κ) (a b : Fm κ R) : Fm κ R := .neg (fand hκ a (.neg b))

def fiff (hκ : ℵ₀ < κ) (a b : Fm κ R) : Fm κ R := fand hκ (fimp hκ a b) (fimp hκ b a)

def fall (x : ℕ) (a : Fm κ R) : Fm κ R := .neg (.ex {x} (.neg a))

def fex (x : ℕ) (a : Fm κ R) : Fm κ R := .ex {x} a

@[simp] lemma sat_neg (a : Fm κ R) (v : ℕ → M) : Sat ν I (.neg a) v ↔ ¬ Sat ν I a v := Iff.rfl

@[simp] lemma sat_eq (x y : ℕ) (v : ℕ → M) : Sat ν I (.eq x y : Fm κ R) v ↔ v x = v y := Iff.rfl

@[simp] lemma sat_conj (ι : Type w) (h : #ι < κ) (f : ι → Fm κ R) (v : ℕ → M) :
    Sat ν I (.conj ι h f) v ↔ ∀ i, Sat ν I (f i) v := Iff.rfl

@[simp] lemma sat_q (x : ℕ) (a : Fm κ R) (v : ℕ → M) :
    Sat ν I (.q x a) v ↔ #{c : M // Sat ν I a (Function.update v x c)} = ν := Iff.rfl

@[simp] lemma sat_and (hκ : ℵ₀ < κ) (a b : Fm κ R) (v : ℕ → M) :
    Sat ν I (fand hκ a b) v ↔ Sat ν I a v ∧ Sat ν I b v := by
  constructor
  · intro h
    exact ⟨h ⟨true⟩, h ⟨false⟩⟩
  · rintro ⟨ha, hb⟩ ⟨i⟩
    cases i
    · exact hb
    · exact ha

@[simp] lemma sat_imp (hκ : ℵ₀ < κ) (a b : Fm κ R) (v : ℕ → M) :
    Sat ν I (fimp hκ a b) v ↔ (Sat ν I a v → Sat ν I b v) := by
  simp [fimp]

@[simp] lemma sat_iff (hκ : ℵ₀ < κ) (a b : Fm κ R) (v : ℕ → M) :
    Sat ν I (fiff hκ a b) v ↔ (Sat ν I a v ↔ Sat ν I b v) := by
  simp [fiff, iff_def]

@[simp] lemma sat_ex1 (x : ℕ) (a : Fm κ R) (v : ℕ → M) :
    Sat ν I (fex x a) v ↔ ∃ c, Sat ν I a (Function.update v x c) := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w x, ?_⟩
    have : Function.update v x (w x) = w := by
      funext y
      by_cases hy : y = x
      · subst hy; simp
      · rw [Function.update_of_ne hy]
        exact (hw y (by simpa using hy)).symm
    rwa [this]
  · rintro ⟨c, h⟩
    refine ⟨Function.update v x c, fun y hy => ?_, h⟩
    exact Function.update_of_ne (by simpa using hy) _ _

@[simp] lemma sat_all (x : ℕ) (a : Fm κ R) (v : ℕ → M) :
    Sat ν I (fall x a) v ↔ ∀ c, Sat ν I a (Function.update v x c) := by
  have : Sat ν I (fall x a) v ↔ ¬ Sat ν I (fex x (.neg a)) v := Iff.rfl
  rw [this, sat_ex1]
  simp

end Syntax

lemma typein_eq_ord {W : Type w} [LinearOrder W] [WellFoundedLT W] (t : W) (c : Cardinal.{w})
    (h1 : #{b : W // b < t} = c) (h2 : ∀ b, b < t → #{a : W // a < b} < c) :
    typein (α := W) (· < ·) t = c.ord := by
  have hcard : ∀ s : W, (typein (α := W) (· < ·) s).card = #{b : W // b < s} :=
    fun s => Ordinal.card_typein (r := (· < ·)) s
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨b, hb⟩ := Ordinal.typein_surj (α := W) (· < ·) (hlt.trans (typein_lt_type _ t))
    have hbt : b < t := by
      rw [← typein_lt_typein (α := W) (· < ·), hb]
      exact hlt
    have := h2 b hbt
    rw [← hcard, hb, card_ord] at this
    exact lt_irrefl _ this
  · rw [ord_le, hcard, h1]

lemma power_lt_of_measure {κ : Cardinal.{w}} {T : Type w} (hT : #T = κ) (U : Ultrafilter T)
    (hnp : ∀ a, {a} ∉ U)
    (hc : ∀ (ι : Type w), #ι < κ → ∀ A : ι → Set T, (∀ i, A i ∈ U) → (⋂ i, A i) ∈ U)
    (L : Type w) (hL : #L < κ) : 2 ^ #L < κ := by
  by_contra h
  rw [not_lt, ← mk_set, ← hT] at h
  obtain ⟨f⟩ := h
  have hb : ∀ l : L, ∃ b : Prop, {i | (l ∈ f i) = b} ∈ U := by
    intro l
    by_cases h : {i | l ∈ f i} ∈ U
    · exact ⟨True, by simpa using h⟩
    · refine ⟨False, ?_⟩
      have := Ultrafilter.compl_mem_iff_notMem.mpr h
      simpa [Set.compl_def] using this
  choose b hb using hb
  have hmem := hc L hL _ hb
  obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem hmem
  apply hnp i
  refine Filter.mem_of_superset hmem (fun k hk => ?_)
  apply f.injective
  ext l
  have h1 := Set.mem_iInter.mp hk l
  have h2 := Set.mem_iInter.mp hi l
  simp only [Set.mem_setOf_eq] at h1 h2
  rw [h1, h2]

theorem proof_main :
    ∀ κ μ : Cardinal.{w}, Cardinal.aleph0 < κ → κ.IsRegular → μ ≠ κ → Transfer κ μ →
      κ < μ ∧ 2 ^ κ < μ ∧
      (∃ U : Ultrafilter κ.ord.ToType,
        (∀ a, {a} ∉ U) ∧
        (∀ (ι : Type w), Cardinal.mk ι < κ → ∀ A : ι → Set κ.ord.ToType,
          (∀ i, A i ∈ U) → (⋂ i, A i) ∈ U) ∧
        (∀ f : κ.ord.ToType → κ.ord.ToType, {a | f a < a} ∈ U → ∃ b, {a | f a = b} ∈ U)) ∧
      (∃ J : Ordinal.{w} → Ordinal.{w},
        StrictMonoOn J (Set.Iic (Order.succ κ).ord) ∧
        (∀ a < κ.ord, J a = a) ∧
        J κ.ord = μ.ord ∧
        J (Order.succ κ).ord = (Order.succ μ).ord) := by
  intro κ μ hκ hreg hμ htr
  have hκ0 : ℵ₀ ≤ κ := hκ.le
  have hsκ : ℵ₀ ≤ Order.succ κ := hκ0.trans (Order.le_succ κ)
  -- the source ordinals: all ordinals up to and including the successor of kappa
  let top0 : Ordinal.{w} := (Order.succ κ).ord
  obtain ⟨X, instX, wfX, htypeX⟩ : ∃ (X : Type w) (_ : LinearOrder X) (_ : WellFoundedLT X),
      type (α := X) (· < ·) = Order.succ top0 :=
    ⟨(Order.succ top0).ToType, inferInstance, inferInstance, type_toType _⟩
  have hκtop : κ.ord < top0 := ord_lt_ord.mpr (Order.lt_succ κ)
  have hex : ∀ o, o ≤ top0 → ∃ x : X, typein (α := X) (· < ·) x = o := by
    intro o ho
    apply Ordinal.typein_surj
    rw [htypeX]
    exact Order.lt_succ_iff.mpr ho
  obtain ⟨kap, hkap⟩ := hex κ.ord hκtop.le
  obtain ⟨top, htop⟩ := hex top0 le_rfl
  have hkaptop : kap < top := by
    rw [← typein_lt_typein (α := X) (· < ·), hkap, htop]
    exact hκtop
  have hcardX : ∀ x : X, #{a : X // a < x} = (typein (α := X) (· < ·) x).card :=
    fun x => (Ordinal.card_typein (r := ((· < ·) : X → X → Prop)) x).symm
  have hKcard : #{a : X // a < kap} = κ := by rw [hcardX, hkap, card_ord]
  have htopcard : #{a : X // a < top} = Order.succ κ := by rw [hcardX, htop]; exact card_ord _
  have hbelowkap : ∀ y : X, y < kap → #{a : X // a < y} < κ := by
    intro y hy
    rw [hcardX, ← lt_ord, ← hkap]
    exact (typein_lt_typein _).mpr hy
  have hbelowtop : ∀ y : X, y < top → #{a : X // a < y} ≤ κ := by
    intro y hy
    rw [hcardX, ← Order.lt_succ_iff, ← lt_ord]
    change _ < top0
    rw [← htop]
    exact (typein_lt_typein _).mpr hy
  -- the structure and its complete theory
  let M : Type w := X ⊕ Set X
  let Rl : ℕ → Type w := fun n => Set (Fin n → M)
  let I0 : ∀ n, Rl n → Set (Fin n → M) := fun _ r => r
  let T : Set (Fm κ Rl) := {φ | ∀ v : ℕ → M, Sat κ I0 φ v}
  have hsat : Satisfiable κ T := ⟨M, ⟨Sum.inl kap⟩, I0, fun φ hφ => hφ⟩
  obtain ⟨N, ⟨n0⟩, IN, hN⟩ := htr Rl T hsat
  have elem : ∀ φ : Fm κ Rl, (∀ v : ℕ → M, Sat κ I0 φ v) → ∀ v : ℕ → N, Sat μ IN φ v :=
    fun φ h => hN φ h
  let v0 : ℕ → N := fun _ => n0
  -- atoms
  let U1 : Set M → ℕ → Fm κ Rl := fun S x => .rel (n := 1) {f | f 0 ∈ S} ![x]
  let B : (M → M → Prop) → ℕ → ℕ → Fm κ Rl :=
    fun r x y => .rel (n := 2) {f | r (f 0) (f 1)} ![x, y]
  let C : (M → M → M → Prop) → ℕ → ℕ → ℕ → Fm κ Rl :=
    fun r x y z => .rel (n := 3) {f | r (f 0) (f 1) (f 2)} ![x, y, z]
  let P : Set M → N → Prop := fun S a => ![a] ∈ IN 1 {f | f 0 ∈ S}
  let B' : (M → M → Prop) → N → N → Prop := fun r a b => ![a, b] ∈ IN 2 {f | r (f 0) (f 1)}
  let C' : (M → M → M → Prop) → N → N → N → Prop :=
    fun r a b c => ![a, b, c] ∈ IN 3 {f | r (f 0) (f 1) (f 2)}
  have hv1 : ∀ {A : Type w} (w : ℕ → A) (x : ℕ), (fun i => w (![x] i)) = ![w x] := by
    intro A w x
    funext i
    fin_cases i
    rfl
  have hv2 : ∀ {A : Type w} (w : ℕ → A) (x y : ℕ), (fun i => w (![x, y] i)) = ![w x, w y] := by
    intro A w x y
    funext i
    fin_cases i <;> rfl
  have hv3 : ∀ {A : Type w} (w : ℕ → A) (x y z : ℕ),
      (fun i => w (![x, y, z] i)) = ![w x, w y, w z] := by
    intro A w x y z
    funext i
    fin_cases i <;> rfl
  have sU : ∀ S x (w : ℕ → N), Sat μ IN (U1 S x) w ↔ P S (w x) := by
    intro S x w
    change (fun i => w (![x] i)) ∈ _ ↔ _
    rw [hv1]
  have sB : ∀ r x y (w : ℕ → N), Sat μ IN (B r x y) w ↔ B' r (w x) (w y) := by
    intro r x y w
    change (fun i => w (![x, y] i)) ∈ _ ↔ _
    rw [hv2]
  have sC : ∀ r x y z (w : ℕ → N), Sat μ IN (C r x y z) w ↔ C' r (w x) (w y) (w z) := by
    intro r x y z w
    change (fun i => w (![x, y, z] i)) ∈ _ ↔ _
    rw [hv3]
  have mU : ∀ S x (w : ℕ → M), Sat κ I0 (U1 S x) w ↔ w x ∈ S := fun S x w => Iff.rfl
  have mB : ∀ r x y (w : ℕ → M), Sat κ I0 (B r x y) w ↔ r (w x) (w y) := fun r x y w => Iff.rfl
  have mC : ∀ r x y z (w : ℕ → M), Sat κ I0 (C r x y z) w ↔ r (w x) (w y) (w z) :=
    fun r x y z w => Iff.rfl
  -- names and the embedding
  have hname : ∀ m : M, ∃ a : N, P {m} a ∧ ∀ b, P {m} b → b = a := by
    intro m
    have h1 := elem (fex 0 (U1 {m} 0)) (fun v => by
      rw [sat_ex1]
      exact ⟨m, by rw [mU]; simp⟩) v0
    have h2 := elem (fall 0 (fall 1 (fimp hκ (U1 {m} 0) (fimp hκ (U1 {m} 1) (.eq 0 1)))))
      (fun v => by
        simp only [sat_all, sat_imp, mU, sat_eq]
        intro a b ha hb
        simp [Function.update_apply] at ha hb ⊢
        rw [ha, hb]) v0
    simp only [sat_ex1, sU, Function.update_self] at h1
    simp only [sat_all, sat_imp, sU, sat_eq] at h2
    obtain ⟨a, ha⟩ := h1
    refine ⟨a, ha, fun b hb => ?_⟩
    have := h2 b a
    simp [Function.update_apply] at this
    exact this hb ha
  choose j hj huniq using hname
  have jP : ∀ S m, P S (j m) ↔ m ∈ S := by
    intro S m
    by_cases hm : m ∈ S
    · have h := elem (fall 0 (fimp hκ (U1 {m} 0) (U1 S 0))) (fun v => by
        simp only [sat_all, sat_imp, mU, Function.update_self]
        intro c hc
        rw [Set.mem_singleton_iff.mp hc]
        exact hm) v0
      simp only [sat_all, sat_imp, sU, Function.update_self] at h
      exact iff_of_true (h _ (hj m)) hm
    · have h := elem (fall 0 (fimp hκ (U1 {m} 0) (.neg (U1 S 0)))) (fun v => by
        simp only [sat_all, sat_imp, sat_neg, mU, Function.update_self]
        intro c hc
        rw [Set.mem_singleton_iff.mp hc]
        exact hm) v0
      simp only [sat_all, sat_imp, sat_neg, sU, Function.update_self] at h
      exact iff_of_false (h _ (hj m)) hm
  have jB : ∀ r a b, B' r (j a) (j b) ↔ r a b := by
    intro r a b
    by_cases hr : r a b
    · have h := elem (fall 0 (fall 1 (fimp hκ (U1 {a} 0) (fimp hκ (U1 {b} 1) (B r 0 1)))))
        (fun v => by
          simp only [sat_all, sat_imp, mU, mB]
          intro x y hx hy
          simp [Function.update_apply] at hx hy ⊢
          rw [hx, hy]; exact hr) v0
      simp only [sat_all, sat_imp, sU, sB] at h
      have := h (j a) (j b)
      simp [Function.update_apply] at this
      exact iff_of_true (this (hj a) (hj b)) hr
    · have h := elem (fall 0 (fall 1 (fimp hκ (U1 {a} 0) (fimp hκ (U1 {b} 1) (.neg (B r 0 1))))))
        (fun v => by
          simp only [sat_all, sat_imp, sat_neg, mU, mB]
          intro x y hx hy
          simp [Function.update_apply] at hx hy ⊢
          rw [hx, hy]; exact hr) v0
      simp only [sat_all, sat_imp, sat_neg, sU, sB] at h
      have := h (j a) (j b)
      simp [Function.update_apply] at this
      exact iff_of_false (this (hj a) (hj b)) hr
  have jinj : Function.Injective j := by
    intro a b h
    have h1 : P {a} (j b) := h ▸ hj a
    rw [jP] at h1
    exact (Set.mem_singleton_iff.mp h1).symm
  -- the order
  let Ord : Set M := Set.range Sum.inl
  let Lt : M → M → Prop := fun x y => ∃ a b : X, x = Sum.inl a ∧ y = Sum.inl b ∧ a < b
  have Ltl : ∀ a b : X, Lt (Sum.inl a) (Sum.inl b) ↔ a < b := by
    intro a b
    constructor
    · rintro ⟨a', b', ha, hb, h⟩
      rw [Sum.inl_injective ha, Sum.inl_injective hb]
      exact h
    · intro h
      exact ⟨a, b, rfl, rfl, h⟩
  have Ltr : ∀ (x : M) (b : X), Lt x (Sum.inl b) → ∃ a, x = Sum.inl a ∧ a < b := by
    rintro x b ⟨a, b', ha, hb, h⟩
    rw [← Sum.inl_injective hb] at h
    exact ⟨a, ha, h⟩
  let lt : N → N → Prop := B' Lt
  have ltdom : ∀ a b, lt a b → P Ord a ∧ P Ord b := by
    have h := elem (fall 0 (fall 1 (fimp hκ (B Lt 0 1) (fand hκ (U1 Ord 0) (U1 Ord 1)))))
      (fun v => by
        simp only [sat_all, sat_imp, sat_and, mU, mB]
        rintro x y ⟨a, b, ha, hb, -⟩
        exact ⟨⟨a, ha.symm⟩, ⟨b, hb.symm⟩⟩) v0
    simp only [sat_all, sat_imp, sat_and, sU, sB] at h
    intro a b hab
    have := h a b
    simp [Function.update_apply] at this
    exact this hab
  have lttrans : ∀ a b c, lt a b → lt b c → lt a c := by
    have h := elem (fall 0 (fall 1 (fall 2 (fimp hκ (B Lt 0 1) (fimp hκ (B Lt 1 2) (B Lt 0 2))))))
      (fun v => by
        simp only [sat_all, sat_imp, mB]
        rintro x y z ⟨a, b, ha, hb, h1⟩ ⟨b', c, hb', hc, h2⟩
        simp [Function.update_apply] at ha hb hb' hc ⊢
        have : b = b' := Sum.inl_injective (hb.symm.trans hb')
        subst this
        rw [ha, hc, Ltl]
        exact h1.trans h2) v0
    simp only [sat_all, sat_imp, sB] at h
    intro a b c h1 h2
    have := h a b c
    simp [Function.update_apply] at this
    exact this h1 h2
  have lttri : ∀ a b, P Ord a → P Ord b → lt a b ∨ a = b ∨ lt b a := by
    have h := elem (fall 0 (fall 1 (fimp hκ (U1 Ord 0) (fimp hκ (U1 Ord 1)
      (fimp hκ (.neg (B Lt 0 1)) (fimp hκ (.neg (.eq 0 1)) (B Lt 1 0)))))))
      (fun v => by
        simp only [sat_all, sat_imp, sat_neg, sat_eq, mU, mB]
        intro x y hx hy h1 h2
        simp [Function.update_apply] at hx hy h1 h2 ⊢
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        rw [Ltl] at h1 ⊢
        have : a ≠ b := fun e => h2 (by rw [e])
        exact lt_of_le_of_ne (not_lt.mp h1) this.symm) v0
    simp only [sat_all, sat_imp, sat_neg, sat_eq, sU, sB] at h
    intro a b ha hb
    have := h a b
    simp [Function.update_apply] at this
    by_cases h1 : lt a b
    · exact Or.inl h1
    by_cases h2 : a = b
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (this ha hb h1 h2))
  have ltwf : WellFounded lt := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨f, hf⟩ => ?_⟩
    have hω : #(ULift.{w} ℕ) < κ := by simpa using hκ
    have h := elem (.neg (.ex Set.univ (.conj (ULift.{w} ℕ) hω (fun n => B Lt (n.down + 1) n.down))))
      (fun v => by
        rw [sat_neg]
        rintro ⟨w, -, hw⟩
        have hw' : ∀ n : ℕ, Lt (w (n + 1)) (w n) := fun n => hw ⟨n⟩
        have hin : ∀ n, ∃ a : X, w n = Sum.inl a := fun n => by
          obtain ⟨_, b, _, hb, _⟩ := hw' n
          exact ⟨b, hb⟩
        choose g hg using hin
        have hg' : ∀ n, g (n + 1) < g n := fun n => by
          have := hw' n
          rwa [hg, hg, Ltl] at this
        have hwf : WellFounded ((· < ·) : X → X → Prop) := wellFounded_lt
        rw [wellFounded_iff_isEmpty_descending_chain] at hwf
        exact hwf.false ⟨g, hg'⟩) v0
    apply h
    refine ⟨f, fun y hy => absurd (Set.mem_univ y) hy, fun n => ?_⟩
    rw [sB]
    exact hf n.down
  let W : Type w := {a : N // P Ord a}
  letI ltW : LT W := ⟨fun a b => lt a.1 b.1⟩
  haveI : IsStrictTotalOrder W (· < ·) :=
    { irrefl := fun a h => ltwf.asymmetric _ _ h h
      trans := fun a b c h1 h2 => lttrans _ _ _ h1 h2
      trichotomous := fun a b h1 h2 => by
        rcases lttri a.1 b.1 a.2 b.2 with h | h | h
        · exact absurd h h1
        · exact Subtype.ext h
        · exact absurd h h2 }
  letI loW : LinearOrder W := by
    classical
    exact linearOrderOfSTO (· < ·)
  haveI wfW : WellFoundedLT W := ⟨InvImage.wf Subtype.val ltwf⟩
  have jOrd : ∀ x : X, P Ord (j (Sum.inl x)) := fun x => (jP _ _).mpr ⟨x, rfl⟩
  let jW : X → W := fun x => ⟨j (Sum.inl x), jOrd x⟩
  have jlt : ∀ x y : X, x < y → jW x < jW y := fun x y h => (jB Lt _ _).mpr ((Ltl _ _).mpr h)
  have jWinj : Function.Injective jW := fun a b h =>
    Sum.inl_injective (jinj (congrArg Subtype.val h))
  have predN : ∀ t : W, #{b : W // b < t} = #{a : N // lt a t.1} := by
    intro t
    apply Cardinal.mk_congr
    exact
      { toFun := fun b => ⟨b.1.1, b.2⟩
        invFun := fun a => ⟨⟨a.1, (ltdom _ _ a.2).1⟩, a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  -- the image of kappa has exactly mu predecessors
  let Kset : Set M := {x | Lt x (Sum.inl kap)}
  have MK : ∀ y : X, #{c : M // Lt c (Sum.inl y)} = #{a : X // a < y} := by
    intro y
    symm
    apply Cardinal.mk_congr
    refine Equiv.ofBijective (fun a => ⟨Sum.inl a.1, (Ltl _ _).mpr a.2⟩) ⟨?_, ?_⟩
    · intro a b h
      exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
    · rintro ⟨c, hc⟩
      obtain ⟨a, rfl, ha⟩ := Ltr _ _ hc
      exact ⟨⟨a, ha⟩, rfl⟩
  have KN : #{a : N // P Kset a} = μ := by
    have h := elem (.q 0 (U1 Kset 0)) (fun v => by
      rw [sat_q]
      simp only [mU, Function.update_self]
      exact (MK kap).trans hKcard) v0
    rw [sat_q] at h
    simpa only [sU, Function.update_self] using h
  have Kiff : ∀ a, P Kset a ↔ lt a (j (Sum.inl kap)) := by
    have h := elem (fall 0 (fall 1 (fimp hκ (U1 {Sum.inl kap} 1)
      (fiff hκ (U1 Kset 0) (B Lt 0 1))))) (fun v => by
        simp only [sat_all, sat_imp, sat_iff, mU, mB]
        intro x y hy
        simp [Function.update_apply] at hy ⊢
        rw [hy]
        rfl) v0
    simp only [sat_all, sat_imp, sat_iff, sU, sB] at h
    intro a
    have := h a (j (Sum.inl kap))
    simp [Function.update_apply] at this
    exact this (hj _)
  have KNlt : #{a : N // lt a (j (Sum.inl kap))} = μ := by
    rw [← KN]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun a => (Kiff a).symm)
  have hsmall : ∀ y, lt y (j (Sum.inl kap)) → #{a : N // lt a y} < μ := by
    intro y hy
    have h := elem (fall 1 (fimp hκ (U1 Kset 1) (.neg (.q 0 (B Lt 0 1))))) (fun v => by
      simp only [sat_all, sat_imp, sat_neg, sat_q, mU, mB, Function.update_self]
      intro c hc
      obtain ⟨y', rfl, hy'⟩ := Ltr _ _ hc
      simp [Function.update_apply]
      rw [MK]
      exact (hbelowkap _ hy').ne) v0
    simp only [sat_all, sat_imp, sat_neg, sat_q, sU, sB, Function.update_self] at h
    have h' := h y ((Kiff y).mpr hy)
    simp [Function.update_apply] at h'
    refine lt_of_le_of_ne ?_ h'
    rw [← KNlt]
    exact Cardinal.mk_subtype_mono (fun a ha => lttrans _ _ _ ha hy)
  have hκμ : κ < μ := by
    refine lt_of_le_of_ne ?_ (Ne.symm hμ)
    rw [← hKcard, ← KNlt]
    refine Cardinal.mk_le_of_injective (f := fun a => ⟨j (Sum.inl a.1),
      (jB Lt _ _).mpr ((Ltl _ _).mpr a.2)⟩) (fun a b h => ?_)
    exact Subtype.ext (Sum.inl_injective (jinj (congrArg Subtype.val h)))
  have hμ0 : ℵ₀ ≤ μ := hκ0.trans hκμ.le
  have typekap : typein (α := W) (· < ·) (jW kap) = μ.ord := by
    apply typein_eq_ord
    · rw [predN]; exact KNlt
    · intro b hb
      rw [predN]; exact hsmall _ hb
  -- the image of the successor of kappa
  have hg : ∀ y : X, y < top → ∃ g : {a : X // a < y} → {a : X // a < kap},
      Function.Injective g := by
    intro y hy
    have : #{a : X // a < y} ≤ #{a : X // a < kap} := hKcard ▸ hbelowtop y hy
    obtain ⟨f⟩ := this
    exact ⟨f, f.injective⟩
  choose g hginj using hg
  let G : M → M → M → Prop := fun y a c => ∃ (y' a' : X) (hy : y' < top) (ha : a' < y'),
    y = Sum.inl y' ∧ a = Sum.inl a' ∧ c = Sum.inl (g y' hy ⟨a', ha⟩).1
  have predTop : ∀ y, lt y (j (Sum.inl top)) → #{a : N // lt a y} ≤ μ := by
    have h := elem (fall 0 (fall 4 (fimp hκ (U1 {Sum.inl top} 4) (fimp hκ (B Lt 0 4)
      (fand hκ
        (fall 1 (fimp hκ (B Lt 1 0) (fex 3 (fand hκ (U1 Kset 3) (C G 0 1 3)))))
        (fall 1 (fall 2 (fall 3 (fimp hκ (C G 0 1 3) (fimp hκ (C G 0 2 3) (.eq 1 2)))))))))))
      (fun v => by
        simp only [sat_all, sat_imp, sat_and, sat_ex1, sat_eq, mU, mB, mC]
        intro y t ht hyt
        simp [Function.update_apply] at ht hyt ⊢
        subst ht
        obtain ⟨y', rfl, hy'⟩ := Ltr _ _ hyt
        constructor
        · intro a ha
          obtain ⟨a', rfl, ha'⟩ := Ltr _ _ ha
          exact ⟨Sum.inl (g y' hy' ⟨a', ha'⟩).1, (Ltl _ _).mpr (g y' hy' ⟨a', ha'⟩).2,
            y', a', hy', ha', rfl, rfl, rfl⟩
        · rintro a b c ⟨y1, a1, h1, h1', e1, rfl, e3⟩ ⟨y2, a2, h2, h2', f1, rfl, f3⟩
          obtain rfl := Sum.inl_injective e1
          obtain rfl := Sum.inl_injective f1
          have := hginj y' h1 (Subtype.ext (Sum.inl_injective (e3.symm.trans f3)))
          rw [Subtype.ext_iff] at this
          exact congrArg Sum.inl this) v0
    simp only [sat_all, sat_imp, sat_and, sat_ex1, sat_eq, sU, sB, sC] at h
    intro y hy
    have h' := h y (j (Sum.inl top))
    simp [Function.update_apply] at h'
    obtain ⟨h1, h2⟩ := h' (hj _) hy
    choose c hc1 hc2 using h1
    rw [← KN]
    refine Cardinal.mk_le_of_injective (f := fun a => ⟨c a.1 a.2, hc1 a.1 a.2⟩) (fun a b e => ?_)
    have e' : c a.1 a.2 = c b.1 b.2 := congrArg Subtype.val e
    exact Subtype.ext (h2 a.1 b.1 (c b.1 b.2) (e' ▸ hc2 a.1 a.2) (hc2 b.1 b.2))
  have topne : #{a : N // lt a (j (Sum.inl top))} ≠ μ := by
    have h := elem (fall 1 (fimp hκ (U1 {Sum.inl top} 1) (.neg (.q 0 (B Lt 0 1))))) (fun v => by
      simp only [sat_all, sat_imp, sat_neg, sat_q, mU, mB, Function.update_self]
      intro c hc
      rw [Set.mem_singleton_iff.mp hc]
      simp [Function.update_apply]
      rw [MK, htopcard]
      exact (Order.lt_succ κ).ne') v0
    simp only [sat_all, sat_imp, sat_neg, sat_q, sU, sB, Function.update_self] at h
    have h' := h (j (Sum.inl top)) (hj _)
    simpa [Function.update_apply] using h'
  have topgt : μ < #{a : N // lt a (j (Sum.inl top))} := by
    refine lt_of_le_of_ne ?_ topne.symm
    rw [← KNlt]
    exact Cardinal.mk_subtype_mono
      (fun a ha => lttrans _ _ _ ha ((jB Lt _ _).mpr ((Ltl _ _).mpr hkaptop)))
  have typetop : typein (α := W) (· < ·) (jW top) = (Order.succ μ).ord := by
    apply typein_eq_ord
    · rw [predN]
      apply le_antisymm
      · by_contra hlt
        rw [not_le] at hlt
        -- an initial segment of size larger than mu would contradict predTop
        have hty : (Order.succ μ).ord < typein (α := W) (· < ·) (jW top) := by
          rw [← not_le]
          intro hle
          have h3 := Ordinal.card_le_card hle
          rw [card_ord, Ordinal.card_typein (r := ((· < ·) : W → W → Prop)), predN] at h3
          exact absurd hlt (not_lt.mpr h3)
        obtain ⟨b, hb⟩ := Ordinal.typein_surj (α := W) (· < ·) (hty.trans (typein_lt_type _ _))
        have hbt : b < jW top := by
          rw [← typein_lt_typein (α := W) (· < ·), hb]
          exact hty
        have h1 := predTop b.1 hbt
        rw [← predN, ← Ordinal.card_typein (r := (· < ·)), hb, card_ord] at h1
        exact absurd h1 (not_le.mpr (Order.lt_succ μ))
      · exact Order.succ_le_of_lt topgt
    · intro b hb
      rw [predN, Order.lt_succ_iff]
      exact predTop _ hb
  -- initial segments below kappa are not moved
  have hbelow : ∀ a : X, a < kap → ∀ b : N, lt b (j (Sum.inl a)) →
      ∃ c, c < a ∧ b = j (Sum.inl c) := by
    intro a ha b hb
    have h := elem (fall 0 (fall 1 (fimp hκ (U1 {Sum.inl a} 1) (fimp hκ (B Lt 0 1)
      (.neg (.conj {c : X // c < a} (hbelowkap a ha)
        (fun c => .neg (U1 {Sum.inl c.1} 0)))))))) (fun v => by
        simp only [sat_all, sat_imp, sat_neg, sat_conj, mU, mB]
        intro x y hy hxy hall
        simp [Function.update_apply] at hy hxy hall
        subst hy
        obtain ⟨c, rfl, hc⟩ := Ltr _ _ hxy
        exact hall c hc rfl) v0
    simp only [sat_all, sat_imp, sat_neg, sat_conj, sU, sB] at h
    have h' := h b (j (Sum.inl a))
    simp [Function.update_apply] at h'
    obtain ⟨c, hc, hP⟩ := h' (hj _) hb
    exact ⟨c, hc, huniq _ _ hP⟩
  have fixed : ∀ a : X, a < kap →
      typein (α := W) (· < ·) (jW a) = typein (α := X) (· < ·) a := by
    intro a
    induction a using WellFoundedLT.induction with
    | _ a ih =>
      intro ha
      apply le_antisymm
      · apply le_of_forall_lt
        intro o ho
        obtain ⟨b, hb⟩ := Ordinal.typein_surj (α := W) (· < ·) (ho.trans (typein_lt_type _ _))
        have hbt : b < jW a := by
          rw [← typein_lt_typein (α := W) (· < ·), hb]
          exact ho
        obtain ⟨c, hc, e⟩ := hbelow a ha b.1 hbt
        have : b = jW c := Subtype.ext e
        rw [← hb, this, ih c hc (hc.trans ha)]
        exact (typein_lt_typein _).mpr hc
      · apply le_of_forall_lt
        intro o ho
        obtain ⟨c, hc'⟩ := Ordinal.typein_surj (α := X) (· < ·) (ho.trans (typein_lt_type _ _))
        have hc : c < a := by
          rw [← typein_lt_typein (α := X) (· < ·), hc']
          exact ho
        rw [← hc', ← ih c hc (hc.trans ha)]
        exact (typein_lt_typein _).mpr (jlt _ _ hc)
  -- the critical point
  have hcrit : ∃ d : W, lt d.1 (j (Sum.inl kap)) ∧ ∀ c : X, c < kap → d ≠ jW c := by
    by_contra hcon
    push Not at hcon
    have : #{a : N // lt a (j (Sum.inl kap))} ≤ #{a : X // a < kap} := by
      have hs : ∀ a : {a : N // lt a (j (Sum.inl kap))},
          ∃ c : {a : X // a < kap}, a.1 = j (Sum.inl c.1) := by
        intro a
        obtain ⟨c, hc, e⟩ := hcon ⟨a.1, (ltdom _ _ a.2).1⟩ a.2
        exact ⟨⟨c, hc⟩, congrArg Subtype.val e⟩
      choose s hs using hs
      refine Cardinal.mk_le_of_injective (f := s) (fun a b e => Subtype.ext ?_)
      rw [hs a, hs b, e]
    rw [KNlt, hKcard] at this
    exact absurd this (not_le.mpr hκμ)
  obtain ⟨d, hd⟩ := (wfW.wf).has_min
    {d : W | lt d.1 (j (Sum.inl kap)) ∧ ∀ c : X, c < kap → d ≠ jW c} hcrit
  obtain ⟨⟨hdk, hdne⟩, hdmin⟩ := hd
  have belowd : ∀ x : N, lt x d.1 → ∃ c, c < kap ∧ x = j (Sum.inl c) := by
    intro x hx
    by_contra hcon
    push Not at hcon
    refine hdmin ⟨x, (ltdom _ _ hx).1⟩ ⟨lttrans _ _ _ hx hdk, fun c hc e => ?_⟩ hx
    exact hcon c hc (congrArg Subtype.val e)
  have dabove : ∀ c : X, c < kap → lt (j (Sum.inl c)) d.1 := by
    intro c hc
    rcases lttri _ _ (jOrd c) d.2 with h | h | h
    · exact h
    · exact absurd (Subtype.ext h.symm) (hdne c hc)
    · obtain ⟨c', hc', e⟩ := hbelow c hc _ h
      exact absurd (Subtype.ext e) (hdne c' (hc'.trans hc))
  -- the normal measure
  have htypeK : type (α := {a : X // a < kap}) (· < ·) = type (α := κ.ord.ToType) (· < ·) := by
    rw [type_toType]
    exact hkap
  obtain ⟨e0⟩ := type_eq.mp htypeK.symm
  have elt : ∀ a b : κ.ord.ToType, (e0 a).1 < (e0 b).1 ↔ a < b := fun a b => e0.map_rel_iff
  let em : κ.ord.ToType → M := fun a => Sum.inl (e0 a).1
  have eminj : Function.Injective em := fun a b h =>
    e0.injective (Subtype.ext (Sum.inl_injective h))
  have emK : ∀ a, em a ∈ Kset := fun a => (Ltl _ _).mpr (e0 a).2
  have Kem : ∀ x ∈ Kset, ∃ a, x = em a := by
    intro x hx
    obtain ⟨c, rfl, hc⟩ := Ltr _ _ hx
    refine ⟨e0.symm ⟨c, hc⟩, ?_⟩
    change _ = Sum.inl (e0 (e0.symm ⟨c, hc⟩)).1
    rw [e0.apply_symm_apply]
  have jemlt : ∀ a, lt (j (em a)) d.1 := fun a => dabove _ (e0 a).2
  have dK : P Kset d.1 := (Kiff _).mpr hdk
  have dem : ∀ a, d.1 ≠ j (em a) := fun a h => hdne _ (e0 a).2 (Subtype.ext h)
  let Code : Set κ.ord.ToType → Set M := fun A => em '' A
  have memCode : ∀ A a, em a ∈ Code A ↔ a ∈ A := fun A a => eminj.mem_set_image
  have dsub : ∀ A A' : Set κ.ord.ToType, A ⊆ A' → P (Code A) d.1 → P (Code A') d.1 := by
    intro A A' hAA
    have h := elem (fall 0 (fimp hκ (U1 (Code A) 0) (U1 (Code A') 0))) (fun v => by
      simp only [sat_all, sat_imp, mU, Function.update_self]
      intro c hc
      exact Set.image_mono hAA hc) v0
    simp only [sat_all, sat_imp, sU, Function.update_self] at h
    exact h d.1
  have dcompl : ∀ A : Set κ.ord.ToType, P (Code Aᶜ) d.1 ↔ ¬ P (Code A) d.1 := by
    intro A
    have h := elem (fall 0 (fimp hκ (U1 Kset 0)
      (fiff hκ (U1 (Code Aᶜ) 0) (.neg (U1 (Code A) 0))))) (fun v => by
        simp only [sat_all, sat_imp, sat_iff, sat_neg, mU, Function.update_self]
        intro c hc
        obtain ⟨a, rfl⟩ := Kem c hc
        rw [memCode, memCode]
        rfl) v0
    simp only [sat_all, sat_imp, sat_iff, sat_neg, sU, Function.update_self] at h
    exact h d.1 dK
  have diInter : ∀ (ι : Type w), #ι < κ → ∀ A : ι → Set κ.ord.ToType,
      (∀ i, P (Code (A i)) d.1) → P (Code (⋂ i, A i)) d.1 := by
    intro ι hι A hA
    have h := elem (fall 0 (fimp hκ (U1 Kset 0) (fimp hκ
      (.conj ι hι (fun i => U1 (Code (A i)) 0)) (U1 (Code (⋂ i, A i)) 0)))) (fun v => by
        simp only [sat_all, sat_imp, sat_conj, mU, Function.update_self]
        intro c hc hall
        obtain ⟨a, rfl⟩ := Kem c hc
        rw [memCode, Set.mem_iInter]
        exact fun i => (memCode _ _).mp (hall i)) v0
    simp only [sat_all, sat_imp, sat_conj, sU, Function.update_self] at h
    exact h d.1 dK hA
  have duniv : P (Code Set.univ) d.1 := by
    have h := elem (fall 0 (fimp hκ (U1 Kset 0) (U1 (Code Set.univ) 0))) (fun v => by
      simp only [sat_all, sat_imp, mU, Function.update_self]
      intro c hc
      obtain ⟨a, rfl⟩ := Kem c hc
      exact (memCode _ _).mpr trivial) v0
    simp only [sat_all, sat_imp, sU, Function.update_self] at h
    exact h d.1 dK
  have dinter : ∀ A A' : Set κ.ord.ToType, P (Code A) d.1 → P (Code A') d.1 →
      P (Code (A ∩ A')) d.1 := by
    intro A A' h1 h2
    have h := diInter (ULift Bool) ((Cardinal.lt_aleph0_of_finite _).trans hκ)
      (fun i => cond i.down A A') (fun ⟨i⟩ => by cases i <;> assumption)
    refine dsub _ _ (fun a ha => ?_) h
    rw [Set.mem_iInter] at ha
    exact ⟨ha ⟨true⟩, ha ⟨false⟩⟩
  let F : Filter κ.ord.ToType :=
    { sets := {A | P (Code A) d.1}
      univ_sets := duniv
      sets_of_superset := fun h hs => dsub _ _ hs h
      inter_sets := fun h1 h2 => dinter _ _ h1 h2 }
  let U : Ultrafilter κ.ord.ToType := Ultrafilter.ofComplNotMemIff F (fun s => by
    change ¬ P (Code sᶜ) d.1 ↔ P (Code s) d.1
    rw [dcompl, not_not])
  have memU : ∀ A, A ∈ U ↔ P (Code A) d.1 := fun A => Iff.rfl
  have Unp : ∀ a, {a} ∉ U := by
    intro a ha
    rw [memU] at ha
    have : Code {a} = {em a} := Set.image_singleton
    rw [this] at ha
    exact dem a (huniq _ _ ha)
  have Ucomp : ∀ (ι : Type w), #ι < κ → ∀ A : ι → Set κ.ord.ToType,
      (∀ i, A i ∈ U) → (⋂ i, A i) ∈ U := diInter
  have Unormal : ∀ f : κ.ord.ToType → κ.ord.ToType, {a | f a < a} ∈ U →
      ∃ b, {a | f a = b} ∈ U := by
    intro f hf
    rw [memU] at hf
    let Fr : M → M → Prop := fun x y => ∃ a, x = em a ∧ y = em (f a)
    have s1 := elem (fall 0 (fimp hκ (U1 Kset 0) (fex 1 (B Fr 0 1)))) (fun v => by
      simp only [sat_all, sat_imp, sat_ex1, mU, mB, Function.update_self]
      intro c hc
      obtain ⟨a, rfl⟩ := Kem c hc
      exact ⟨em (f a), by simp [Function.update_apply]; exact ⟨a, rfl, rfl⟩⟩) v0
    have s2 := elem (fall 0 (fall 1 (fimp hκ (U1 (Code {a | f a < a}) 0)
      (fimp hκ (B Fr 0 1) (B Lt 1 0))))) (fun v => by
      simp only [sat_all, sat_imp, mU, mB]
      intro x y hx hxy
      simp [Function.update_apply] at hx hxy ⊢
      obtain ⟨a, rfl, rfl⟩ := hxy
      exact (Ltl _ _).mpr ((elt _ _).mpr ((memCode {a | f a < a} a).mp hx))) v0
    simp only [sat_all, sat_imp, sat_ex1, sU, sB, Function.update_self] at s1 s2
    obtain ⟨y, hy⟩ := s1 d.1 dK
    simp [Function.update_apply] at hy
    have h2 := s2 d.1 y
    simp [Function.update_apply] at h2
    obtain ⟨c, hc, rfl⟩ := belowd y (h2 hf hy)
    let b := e0.symm ⟨c, hc⟩
    have hb : em b = Sum.inl c := by
      change Sum.inl (e0 (e0.symm ⟨c, hc⟩)).1 = _
      rw [e0.apply_symm_apply]
    refine ⟨b, (memU _).mpr ?_⟩
    have s3 := elem (fall 0 (fall 1 (fimp hκ (U1 {em b} 1)
      (fimp hκ (B Fr 0 1) (U1 (Code {a | f a = b}) 0))))) (fun v => by
      simp only [sat_all, sat_imp, mU, mB]
      intro x y hy' hxy
      simp [Function.update_apply] at hy' hxy ⊢
      obtain ⟨a, rfl, rfl⟩ := hxy
      exact (memCode _ _).mpr (eminj hy')) v0
    simp only [sat_all, sat_imp, sU, sB] at s3
    have h3 := s3 d.1 (j (Sum.inl c))
    simp [Function.update_apply] at h3
    exact h3 (hb ▸ hj _) hy
  -- kappa is a strong limit, and therefore two to the kappa is below mu
  have hstrong : ∀ y : X, y < kap → 2 ^ #{a : X // a < y} < κ := fun y hy =>
    power_lt_of_measure (mk_ord_toType κ) U Unp Ucomp _ (hbelowkap y hy)
  have hcode : ∀ y : X, y < kap → ∃ z : X, z < kap ∧
      ∃ h : {A : Set X // A ⊆ Set.Iio y} → {a : X // a < z}, Function.Injective h := by
    intro y hy
    have h2 := hstrong y hy
    have h3 : (2 ^ #{a : X // a < y} : Cardinal).ord < κ.ord := ord_lt_ord.mpr h2
    obtain ⟨z, hz⟩ := hex _ (h3.trans hκtop).le
    refine ⟨z, ?_, ?_⟩
    · rw [← typein_lt_typein (α := X) (· < ·), hz, hkap]
      exact h3
    · have : #{A : Set X // A ⊆ Set.Iio y} ≤ #{a : X // a < z} := by
        rw [hcardX z, hz, card_ord]
        exact (Cardinal.mk_powerset (Set.Iio y)).le
      obtain ⟨f⟩ := this
      exact ⟨f, f.injective⟩
  choose zf hzf code codeinj using hcode
  let Sb : M → M → Prop := fun a y => ∃ (A : Set X) (y' : X),
    a = Sum.inr A ∧ y = Sum.inl y' ∧ A ⊆ Set.Iio y'
  let Mem : M → M → Prop := fun z a => ∃ (z' : X) (A : Set X),
    z = Sum.inl z' ∧ a = Sum.inr A ∧ z' ∈ A
  let H : M → M → M → Prop := fun y a c => ∃ (y' : X) (hy : y' < kap) (A : Set X)
    (hA : A ⊆ Set.Iio y'), y = Sum.inl y' ∧ a = Sum.inr A ∧ c = Sum.inl (code y' hy ⟨A, hA⟩).1
  have s1 := elem (fall 1 (fimp hκ (U1 Kset 1) (fex 2 (fand hκ (U1 Kset 2) (fand hκ
      (fall 3 (fimp hκ (B Sb 3 1) (fex 4 (fand hκ (B Lt 4 2) (C H 1 3 4)))))
      (fall 3 (fall 4 (fall 5 (fimp hκ (C H 1 3 5) (fimp hκ (C H 1 4 5) (.eq 3 4)))))))))))
    (fun v => by
      simp only [sat_all, sat_imp, sat_and, sat_ex1, sat_eq, mU, mB, mC, Function.update_self]
      intro y hy
      obtain ⟨y', rfl, hy'⟩ := Ltr _ _ hy
      refine ⟨Sum.inl (zf y' hy'), ?_⟩
      simp [Function.update_apply]
      refine ⟨(Ltl _ _).mpr (hzf y' hy'), ?_, ?_⟩
      · rintro a ⟨A, y1, rfl, e, hA⟩
        obtain rfl := Sum.inl_injective e
        exact ⟨Sum.inl (code y' hy' ⟨A, hA⟩).1, (Ltl _ _).mpr (code y' hy' ⟨A, hA⟩).2,
          y', hy', A, hA, rfl, rfl, rfl⟩
      · rintro a b c ⟨y1, h1, A, hA, e1, rfl, e3⟩ ⟨y2, h2, A2, hA2, f1, rfl, f3⟩
        obtain rfl := Sum.inl_injective e1
        obtain rfl := Sum.inl_injective f1
        have := codeinj y' h1 (Subtype.ext (Sum.inl_injective (e3.symm.trans f3)))
        rw [Subtype.ext_iff] at this
        exact congrArg Sum.inr this) v0
  let Sets : Set M := Set.range Sum.inr
  have s2 := elem (fall 0 (fall 1 (fimp hκ (U1 Sets 0) (fimp hκ (U1 Ord 1)
      (fex 2 (fand hκ (B Sb 2 1)
        (fall 3 (fimp hκ (B Lt 3 1) (fiff hκ (B Mem 3 2) (B Mem 3 0))))))))))
    (fun v => by
      simp only [sat_all, sat_imp, sat_iff, sat_and, sat_ex1, mU, mB]
      intro a y ha hy
      simp [Function.update_apply] at ha hy ⊢
      obtain ⟨A, rfl⟩ := ha
      obtain ⟨y', rfl⟩ := hy
      refine ⟨Sum.inr (A ∩ Set.Iio y'), ⟨_, y', rfl, rfl, Set.inter_subset_right⟩, ?_⟩
      intro z hz
      obtain ⟨z', rfl, hz'⟩ := Ltr _ _ hz
      constructor
      · rintro ⟨z1, A1, e1, e2, hm⟩
        obtain rfl := Sum.inl_injective e1
        obtain rfl := Sum.inr_injective e2
        exact ⟨_, _, rfl, rfl, hm.1⟩
      · rintro ⟨z1, A1, e1, e2, hm⟩
        obtain rfl := Sum.inl_injective e1
        obtain rfl := Sum.inr_injective e2
        exact ⟨_, _, rfl, rfl, hm, hz'⟩) v0
  simp only [sat_all, sat_imp, sat_iff, sat_and, sat_ex1, sat_eq, sU, sB, sC,
    Function.update_self] at s1 s2
  have h2κ : 2 ^ κ < μ := by
    obtain ⟨z, hz⟩ := s1 d.1 dK
    simp [Function.update_apply] at hz
    obtain ⟨hzK, hzc, hzi⟩ := hz
    let big : Set κ.ord.ToType → Set X := fun A => (fun a => (e0 a).1) '' A
    have bigmem : ∀ A a, (e0 a).1 ∈ big A ↔ a ∈ A := fun A a =>
      Function.Injective.mem_set_image (f := fun a => (e0 a).1)
        (fun x y h => e0.injective (Subtype.ext h))
    have hb : ∀ A : Set κ.ord.ToType, ∃ b, B' Sb b d.1 ∧
        ∀ a, B' Mem (j (em a)) b ↔ a ∈ A := by
      intro A
      have h := s2 (j (Sum.inr (big A))) d.1
      simp [Function.update_apply] at h
      obtain ⟨b, hb1, hb2⟩ := h ((jP _ _).mpr ⟨_, rfl⟩) d.2
      refine ⟨b, hb1, fun a => ?_⟩
      rw [hb2 _ (jemlt a), jB]
      constructor
      · rintro ⟨z1, A1, e1, e2, hm⟩
        obtain rfl := Sum.inl_injective e1
        obtain rfl := Sum.inr_injective e2
        exact (bigmem _ _).mp hm
      · intro ha
        exact ⟨_, _, rfl, rfl, (bigmem _ _).mpr ha⟩
    choose bf hbf1 hbf2 using hb
    choose cf hcf1 hcf2 using fun A => hzc (bf A) (hbf1 A)
    have hle : #(Set κ.ord.ToType) ≤ #{c : N // lt c z} := by
      refine Cardinal.mk_le_of_injective (f := fun A => ⟨cf A, hcf1 A⟩) (fun A A' e => ?_)
      have e' : cf A = cf A' := congrArg Subtype.val e
      have hbb : bf A = bf A' := hzi (bf A) (bf A') (cf A') (e' ▸ hcf2 A) (hcf2 A')
      ext a
      rw [← hbf2 A a, ← hbf2 A' a, hbb]
    rw [mk_set, mk_ord_toType] at hle
    exact hle.trans_lt (hsmall z ((Kiff z).mp hzK))
  -- assemble the map on ordinals
  have hJ : ∀ o, o ≤ top0 → ∃ x : X, typein (α := X) (· < ·) x = o := hex
  choose pt hpt using hJ
  classical
  let J : Ordinal.{w} → Ordinal.{w} := fun o =>
    if h : o ≤ top0 then typein (α := W) (· < ·) (jW (pt o h)) else 0
  have Jdef : ∀ o (h : o ≤ top0), J o = typein (α := W) (· < ·) (jW (pt o h)) :=
    fun o h => dif_pos h
  have ptlt : ∀ a b (ha : a ≤ top0) (hb : b ≤ top0), a < b → pt a ha < pt b hb := by
    intro a b ha hb hab
    rw [← typein_lt_typein (α := X) (· < ·), hpt, hpt]
    exact hab
  have pteq : ∀ a (ha : a ≤ top0) (x : X), typein (α := X) (· < ·) x = a → pt a ha = x := by
    intro a ha x hx
    exact typein_injective (α := X) (· < ·) ((hpt a ha).trans hx.symm)
  refine ⟨hκμ, h2κ, ⟨U, Unp, Ucomp, Unormal⟩, J, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Jdef a ha, Jdef b hb]
    exact (typein_lt_typein _).mpr (jlt _ _ (ptlt a b ha hb hab))
  · intro a ha
    have ha' : a ≤ top0 := (ha.trans hκtop).le
    rw [Jdef a ha', fixed, hpt]
    rw [← typein_lt_typein (α := X) (· < ·), hpt, hkap]
    exact ha
  · rw [Jdef _ hκtop.le, pteq _ _ kap hkap, typekap]
  · change J top0 = _
    rw [Jdef _ le_rfl, pteq _ _ top htop, typetop]

end OMA.P_mo_312964

theorem OMA.solution : type_of% @OMA.S_mo_312964.main :=
  OMA.P_mo_312964.proof_main
