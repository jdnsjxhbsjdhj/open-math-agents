import OMAStatements.S_mo_467859

namespace OMA.P_mo_467859

open OMA.S_mo_467859

/-! ### Relative computability of total functions -/

def Rec (y f : R) : Prop := Nat.RecursiveIn {fun n => Part.some (y n)} (fun n => Part.some (f n))

lemma tle_iff {x y : R} : Tle x y ↔ Rec y x := RecursiveIn.iff_nat

lemma Rec.prim {y f : R} (h : Nat.Primrec f) : Rec y f := h.recursiveIn
lemma Rec.self (y : R) : Rec y y := .oracle _ rfl
lemma Rec.comp {y f g : R} (hf : Rec y f) (hg : Rec y g) : Rec y fun n => f (g n) :=
  (Nat.RecursiveIn.comp hf hg).of_eq fun n => by simp
lemma Rec.pair {y f g : R} (hf : Rec y f) (hg : Rec y g) : Rec y fun n => Nat.pair (f n) (g n) :=
  (Nat.RecursiveIn.pair hf hg).of_eq fun n => by simp [Seq.seq]
lemma Rec.trans {x y z : R} (h : Rec y x) (h' : Rec z y) : Rec z x :=
  Nat.RecursiveIn.subst h (by rintro g rfl; exact h')

/-- Composition with a primitive recursive function of two variables. -/
lemma Rec.prim2 {y f g : R} {p : ℕ → ℕ → ℕ} (hp : Primrec₂ p) (hf : Rec y f) (hg : Rec y g) :
    Rec y fun n => p (f n) (g n) :=
  (Rec.comp (.prim (Primrec₂.unpaired'.2 hp)) (hf.pair hg)).of_eq fun n => by simp [Nat.unpaired]

lemma tle_refl (x : R) : Tle x x := tle_iff.2 (.self x)
lemma tle_trans {x y z : R} (h : Tle x y) (h' : Tle y z) : Tle x z := tle_iff.2 ((tle_iff.1 h).trans (tle_iff.1 h'))

lemma tle_shift {x : R} {p : ℕ → ℕ} (hp : Primrec p) : Tle (fun n => x (p n)) x :=
  tle_iff.2 ((Rec.self x).comp (.prim (Primrec.nat_iff.1 hp)))

lemma join_even (x y : R) (n : ℕ) : join x y (2 * n) = x n := by simp [join]
lemma join_odd (x y : R) (n : ℕ) : join x y (2 * n + 1) = y n := by
  simp only [join, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]; simp

lemma join_inj {x y x' y' : R} (h : join x y = join x' y') : x = x' ∧ y = y' :=
  ⟨funext fun n => by rw [← join_even x y, h, join_even], funext fun n => by rw [← join_odd x y, h, join_odd]⟩

lemma tle_join_left (x y : R) : Tle x (join x y) := by
  have := tle_shift (x := join x y) (p := fun n => 2 * n) (Primrec.nat_mul.comp (.const 2) .id)
  simpa only [join_even] using this
lemma tle_join_right (x y : R) : Tle y (join x y) := by
  have := tle_shift (x := join x y) (p := fun n => 2 * n + 1) (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id))
  simpa only [join_odd] using this

lemma join_tle {x y z : R} (hx : Tle x z) (hy : Tle y z) : Tle (join x y) z := by
  have h1 : Primrec fun n : ℕ => n / 2 := Primrec.nat_div.comp .id (.const 2)
  have h2 : Primrec fun n : ℕ => n % 2 := Primrec.nat_mod.comp .id (.const 2)
  have hx' := (tle_iff.1 hx).comp (.prim (Primrec.nat_iff.1 h1))
  have hy' := (tle_iff.1 hy).comp (.prim (Primrec.nat_iff.1 h1))
  have h3 : Primrec₂ fun (n q : ℕ) => if n = 0 then q.unpair.1 else q.unpair.2 :=
    Primrec.ite (Primrec.eq.comp .fst (.const 0)) (Primrec.fst.comp (Primrec.unpair.comp .snd))
      (Primrec.snd.comp (Primrec.unpair.comp .snd))
  refine tle_iff.2 ((Rec.prim2 h3 (.prim (Primrec.nat_iff.1 h2)) (hx'.pair hy')).of_eq fun n => ?_)
  simp [join]

lemma rec_pre (y : R) : Rec y (pre y) := by
  have h1 : Rec y fun p => Nat.pair p.unpair.2.unpair.2 (y p.unpair.2.unpair.1) + 1 := by
    have a1 : Primrec fun p : ℕ => p.unpair.2.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
    have a2 : Primrec fun p : ℕ => p.unpair.2.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
    exact Rec.comp (.prim (Primrec.nat_iff.1 Primrec.succ))
      ((Rec.prim (Primrec.nat_iff.1 a1)).pair ((Rec.self y).comp (.prim (Primrec.nat_iff.1 a2))))
  have h0 : Rec y fun _ => 0 := .prim (Primrec.nat_iff.1 (.const 0))
  have h2 := Nat.RecursiveIn.prec h0 h1
  have h3 : Rec y fun p => pre y p.unpair.2 := by
    refine h2.of_eq fun p => ?_
    simp only
    induction p.unpair.2 with
    | zero => rfl
    | succ n ih => simp only [ih, pre]; simp
  have h4 : Primrec fun n : ℕ => Nat.pair 0 n := Primrec₂.natPair.comp (.const 0) .id
  exact (h3.comp (.prim (Primrec.nat_iff.1 h4))).of_eq fun n => by simp

lemma playI_tle {s y z : R} (hs : Tle s z) (hy : Tle y z) : Tle (playI s y) z :=
  tle_iff.2 ((tle_iff.1 hs).comp ((rec_pre y).trans (tle_iff.1 hy)))
lemma playII_tle {s y z : R} (hs : Tle s z) (hy : Tle y z) : Tle (playII s y) z :=
  tle_iff.2 ((tle_iff.1 hs).comp (((rec_pre y).trans (tle_iff.1 hy)).comp (.prim (Primrec.nat_iff.1 Primrec.succ))))

def cns (e : ℕ) (x : R) : R := fun n => if n = 0 then e else x (n - 1)
def tl (x : R) : R := fun n => x (n + 1)

lemma tl_cns (e : ℕ) (x : R) : tl (cns e x) = x := by funext n; simp [tl, cns]
lemma tl_tle (x : R) : Tle (tl x) x := tle_shift Primrec.succ
lemma cns_tle (e : ℕ) (x : R) : Tle (cns e x) x := by
  have h1 : Primrec fun n : ℕ => n - 1 := Primrec.pred
  have h3 : Primrec₂ fun (n q : ℕ) => if n = 0 then e else q :=
    Primrec.ite (Primrec.eq.comp .fst (.const 0)) (.const e) .snd
  exact tle_iff.2 (Rec.prim2 h3 (.prim (Primrec.nat_iff.1 .id)) ((Rec.self x).comp (.prim (Primrec.nat_iff.1 h1))))

/-! ### Oracle programs -/

inductive OC : Type
  | zero | succ | left | right | oracle
  | pair (c d : OC) | comp (c d : OC) | prec (c d : OC) | rfind (c : OC)

def ev (y : R) : OC → ℕ →. ℕ
  | .zero => fun _ => Part.some 0
  | .succ => fun n => Part.some (n + 1)
  | .left => fun n => Part.some n.unpair.1
  | .right => fun n => Part.some n.unpair.2
  | .oracle => fun n => Part.some (y n)
  | .pair c d => fun n => (ev y c n).bind fun a => (ev y d n).map fun b => Nat.pair a b
  | .comp c d => fun n => (ev y d n).bind (ev y c)
  | .prec c d => fun p => p.unpair.2.rec (ev y c p.unpair.1)
      fun m IH => IH.bind fun i => ev y d (Nat.pair p.unpair.1 (Nat.pair m i))
  | .rfind c => fun a => Nat.rfind fun n => (ev y c (Nat.pair a n)).map fun m => decide (m = 0)

lemma ev_ex {y : R} {f : ℕ →. ℕ} (h : Nat.RecursiveIn {fun n => Part.some (y n)} f) : ∃ c, ev y c = f := by
  induction h with
  | zero => exact ⟨.zero, rfl⟩
  | succ => exact ⟨.succ, rfl⟩
  | left => exact ⟨.left, rfl⟩
  | right => exact ⟨.right, rfl⟩
  | oracle g hg => exact ⟨.oracle, hg.symm⟩
  | pair _ _ h1 h2 =>
    obtain ⟨c, rfl⟩ := h1; obtain ⟨d, rfl⟩ := h2
    refine ⟨.pair c d, funext fun n => ?_⟩
    simp [ev, Seq.seq, Part.bind_map]
  | comp _ _ h1 h2 =>
    obtain ⟨c, rfl⟩ := h1; obtain ⟨d, rfl⟩ := h2
    exact ⟨.comp c d, rfl⟩
  | prec _ _ h1 h2 =>
    obtain ⟨c, rfl⟩ := h1; obtain ⟨d, rfl⟩ := h2
    exact ⟨.prec c d, rfl⟩
  | rfind _ h1 =>
    obtain ⟨c, rfl⟩ := h1
    exact ⟨.rfind c, rfl⟩

lemma ev_rec (y : R) (c : OC) : Nat.RecursiveIn {fun n => Part.some (y n)} (ev y c) := by
  induction c with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle => exact .oracle _ rfl
  | pair c d h1 h2 =>
    refine (Nat.RecursiveIn.pair h1 h2).of_eq fun n => ?_
    simp [ev, Seq.seq, Part.bind_map]
  | comp c d h1 h2 => exact .comp h1 h2
  | prec c d h1 h2 => exact .prec h1 h2
  | rfind c h1 => exact .rfind h1

instance : Countable OC := by
  let c : OC → List ℕ := fun p => OC.rec [0] [1] [2] [3] [4] (fun _ _ l l' => 5 :: l.length :: (l ++ l'))
    (fun _ _ l l' => 6 :: l.length :: (l ++ l')) (fun _ _ l l' => 7 :: l.length :: (l ++ l')) (fun _ l => 8 :: l) p
  have hc : Function.Injective c := by
    intro p
    induction p with
    | zero => intro q h; cases q <;> simp_all [c]
    | succ => intro q h; cases q <;> simp_all [c]
    | left => intro q h; cases q <;> simp_all [c]
    | right => intro q h; cases q <;> simp_all [c]
    | oracle => intro q h; cases q <;> simp_all [c]
    | pair p p' h1 h2 =>
      intro q h; cases q with
      | pair q q' =>
        simp only [c, List.cons.injEq, true_and] at h
        obtain ⟨h5, h6⟩ := List.append_inj h.2 h.1
        rw [h1 h5, h2 h6]
      | _ => simp [c] at h
    | comp p p' h1 h2 =>
      intro q h; cases q with
      | comp q q' =>
        simp only [c, List.cons.injEq, true_and] at h
        obtain ⟨h5, h6⟩ := List.append_inj h.2 h.1
        rw [h1 h5, h2 h6]
      | _ => simp [c] at h
    | prec p p' h1 h2 =>
      intro q h; cases q with
      | prec q q' =>
        simp only [c, List.cons.injEq, true_and] at h
        obtain ⟨h5, h6⟩ := List.append_inj h.2 h.1
        rw [h1 h5, h2 h6]
      | _ => simp [c] at h
    | rfind p ih =>
      intro q h; cases q with
      | rfind q => simp only [c, List.cons.injEq, true_and] at h; rw [ih h]
      | _ => simp [c] at h
  exact hc.countable

instance : Nonempty OC := ⟨.zero⟩

/-- An enumeration of the programs. -/
noncomputable def pg : ℕ → OC := (exists_surjective_nat OC).choose
lemma pg_surj : Function.Surjective pg := (exists_surjective_nat OC).choose_spec

/-- The e-th total functional: if the e-th program with the oracle y is not total, the value is y. -/
noncomputable def Phi (e : ℕ) (y : R) : R := by
  classical
  exact if h : ∃ x : R, ∀ n, x n ∈ ev y (pg e) n then h.choose else y

lemma Phi_eq {e : ℕ} {y x : R} (h : ∀ n, x n ∈ ev y (pg e) n) : Phi e y = x := by
  have h1 : ∃ x : R, ∀ n, x n ∈ ev y (pg e) n := ⟨x, h⟩
  simp only [Phi, dif_pos h1]
  exact funext fun n => Part.mem_unique (h1.choose_spec n) (h n)

lemma Phi_tle (e : ℕ) (y : R) : Tle (Phi e y) y := by
  by_cases h : ∃ x : R, ∀ n, x n ∈ ev y (pg e) n
  · obtain ⟨x, hx⟩ := h
    rw [Phi_eq hx]
    exact tle_iff.2 ((ev_rec y (pg e)).of_eq_tot hx)
  · simp only [Phi, dif_neg h]; exact tle_refl y

lemma exists_Phi {x y : R} (h : Tle x y) : ∃ e, Phi e y = x := by
  obtain ⟨c, hc⟩ := ev_ex (tle_iff.1 h)
  obtain ⟨e, rfl⟩ := pg_surj c
  exact ⟨e, Phi_eq fun n => by rw [hc]; exact Part.mem_some _⟩

lemma tle_iff_Phi {x y : R} : Tle x y ↔ ∃ e, Phi e y = x := ⟨exists_Phi, by rintro ⟨e, rfl⟩; exact Phi_tle e y⟩

/-! ### Borel sets -/

lemma meas_digit (n m : ℕ) : MeasurableSet {y : R | y n = m} :=
  measurable_pi_apply (X := fun _ : ℕ => ℕ) n (measurableSet_singleton m)

lemma meas_ev (c : OC) : ∀ n m : ℕ, MeasurableSet {y : R | m ∈ ev y c n} := by
  induction c with
  | zero => intro n m; simp only [ev]; exact MeasurableSet.const _
  | succ => intro n m; simp only [ev]; exact MeasurableSet.const _
  | left => intro n m; simp only [ev]; exact MeasurableSet.const _
  | right => intro n m; simp only [ev]; exact MeasurableSet.const _
  | oracle =>
    intro n m
    simp only [ev, Part.mem_some_iff, eq_comm (a := m)]
    exact meas_digit n m
  | pair c d h1 h2 =>
    intro n m
    have : {y : R | m ∈ ev y (.pair c d) n} = ⋃ a : ℕ, ⋃ b : ℕ, {y | a ∈ ev y c n} ∩ {y | b ∈ ev y d n} ∩ {_y | Nat.pair a b = m} := by
      ext y; simp [ev, and_assoc]
    rw [this]
    exact .iUnion fun a => .iUnion fun b => ((h1 n a).inter (h2 n b)).inter (.const _)
  | comp c d h1 h2 =>
    intro n m
    have : {y : R | m ∈ ev y (.comp c d) n} = ⋃ a : ℕ, {y | a ∈ ev y d n} ∩ {y | m ∈ ev y c a} := by
      ext y; simp only [ev, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]; exact Part.mem_bind_iff
    rw [this]
    exact .iUnion fun a => (h2 n a).inter (h1 a m)
  | prec c d h1 h2 =>
    intro p
    simp only [ev]
    induction p.unpair.2 with
    | zero => intro m; exact h1 _ m
    | succ k ih =>
      intro m
      have : {y : R | m ∈ (Nat.rec (ev y c p.unpair.1) (fun m IH => IH.bind fun i => ev y d (Nat.pair p.unpair.1 (Nat.pair m i)))
          (k + 1) : Part ℕ)} = ⋃ i : ℕ, {y | i ∈ (Nat.rec (ev y c p.unpair.1) (fun m IH => IH.bind fun i =>
          ev y d (Nat.pair p.unpair.1 (Nat.pair m i))) k : Part ℕ)} ∩ {y | m ∈ ev y d (Nat.pair p.unpair.1 (Nat.pair k i))} := by
        ext y; simp
      rw [this]
      exact .iUnion fun i => (ih i).inter (h2 _ m)
  | rfind c h1 =>
    intro n m
    have : {y : R | m ∈ ev y (.rfind c) n} = {y | 0 ∈ ev y c (Nat.pair n m)} ∩
        ⋂ k : ℕ, {y | k < m → ∃ v, v ≠ 0 ∧ v ∈ ev y c (Nat.pair n k)} := by
      ext y
      simp only [ev, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      refine (Nat.mem_rfind (p := fun k => (ev y c (Nat.pair n k)).map fun m => decide (m = 0))).trans ?_
      refine and_congr (by simp) (forall_congr' fun k => ?_)
      refine imp_congr_right fun _ => ?_
      simp [and_comm]
    rw [this]
    refine (h1 _ 0).inter (.iInter fun k => ?_)
    by_cases hk : k < m
    · have : {y : R | k < m → ∃ v, v ≠ 0 ∧ v ∈ ev y c (Nat.pair n k)} = ⋃ v : ℕ, {_y | v ≠ 0} ∩ {y | v ∈ ev y c (Nat.pair n k)} := by
        ext y; simp [hk]
      rw [this]
      exact .iUnion fun v => (MeasurableSet.const _).inter (h1 _ v)
    · have : {y : R | k < m → ∃ v, v ≠ 0 ∧ v ∈ ev y c (Nat.pair n k)} = Set.univ := by
        ext y; simp [hk]
      rw [this]; exact .univ

lemma meas_Phi (e : ℕ) : Measurable (Phi e) := by
  refine measurable_pi_iff.2 fun n => measurable_to_countable' fun m => ?_
  have h1 : MeasurableSet {y : R | ∃ x : R, ∀ n, x n ∈ ev y (pg e) n} := by
    have : {y : R | ∃ x : R, ∀ n, x n ∈ ev y (pg e) n} = ⋂ n : ℕ, ⋃ m : ℕ, {y | m ∈ ev y (pg e) n} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]; exact ⟨fun ⟨x, h⟩ n => ⟨x n, h n⟩, fun h => Classical.skolem.1 h⟩
    rw [this]
    exact .iInter fun n => .iUnion fun m => meas_ev _ _ _
  have h2 : (fun y : R => Phi e y n) ⁻¹' {m} = ({y : R | ∃ x : R, ∀ n, x n ∈ ev y (pg e) n} ∩ {y | m ∈ ev y (pg e) n}) ∪
      ({y : R | ∃ x : R, ∀ n, x n ∈ ev y (pg e) n}ᶜ ∩ {y | y n = m}) := by
    ext y
    by_cases h : ∃ x : R, ∀ n, x n ∈ ev y (pg e) n
    · have h' := h
      obtain ⟨x, hx⟩ := h'
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, h, true_and,
        Set.mem_compl_iff, not_true_eq_false, false_and, or_false, Phi_eq hx]
      exact ⟨fun h => h ▸ hx n, fun h => Part.mem_unique (hx n) h⟩
    · have h3 : Phi e y = y := by simp only [Phi, dif_neg h]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, h, false_and,
        Set.mem_compl_iff, not_false_eq_true, true_and, false_or, h3]
  rw [h2]
  exact (h1.inter (meas_ev _ _ _)).union (h1.compl.inter (meas_digit n m))

/-! ### Degrees -/

lemma deg_eq {x y : R} : deg x = deg y ↔ Tle x y ∧ Tle y x := Quotient.eq (r := tset)

lemma dle_deg {x y : R} : Dle (deg x) (deg y) ↔ Tle x y := by
  constructor
  · rintro ⟨x', y', h1, h2, h⟩
    exact tle_trans (deg_eq.1 h1).2 (tle_trans h (deg_eq.1 h2).1)
  · intro h; exact ⟨x, y, rfl, rfl, h⟩

lemma deg_surj (d : Deg) : ∃ x, deg x = d := Quotient.exists_rep d

lemma dle_refl (a : Deg) : Dle a a := by obtain ⟨x, rfl⟩ := deg_surj a; exact dle_deg.2 (tle_refl x)
lemma dle_trans {a b c : Deg} (h : Dle a b) (h' : Dle b c) : Dle a c := by
  obtain ⟨x, rfl⟩ := deg_surj a; obtain ⟨y, rfl⟩ := deg_surj b; obtain ⟨z, rfl⟩ := deg_surj c
  exact dle_deg.2 (tle_trans (dle_deg.1 h) (dle_deg.1 h'))
lemma dle_antisymm {a b : Deg} (h : Dle a b) (h' : Dle b a) : a = b := by
  obtain ⟨x, rfl⟩ := deg_surj a; obtain ⟨y, rfl⟩ := deg_surj b
  exact deg_eq.2 ⟨dle_deg.1 h, dle_deg.1 h'⟩
lemma dle_ub (a b : Deg) : ∃ c, Dle a c ∧ Dle b c := by
  obtain ⟨x, rfl⟩ := deg_surj a; obtain ⟨y, rfl⟩ := deg_surj b
  exact ⟨deg (join x y), dle_deg.2 (tle_join_left x y), dle_deg.2 (tle_join_right x y)⟩

lemma leC_refl (f : Deg → Deg) : LeC f f := ⟨deg 0, fun _ _ => dle_refl _⟩
lemma leC_trans {f g h : Deg → Deg} (h1 : LeC f g) (h2 : LeC g h) : LeC f h := by
  obtain ⟨b, hb⟩ := h1; obtain ⟨c, hc⟩ := h2; obtain ⟨d, h3, h4⟩ := dle_ub b c
  exact ⟨d, fun x hx => dle_trans (hb x (dle_trans h3 hx)) (hc x (dle_trans h4 hx))⟩

/-! ### Predicates in the model -/

abbrev Ctx : Type := ℕ → R

def cols (x : R) : Ctx := fun i n => x (Nat.pair i n)
def flat (v : Ctx) : R := fun m => v m.unpair.1 m.unpair.2
def cons (x : R) (v : Ctx) : Ctx
  | 0 => x
  | n + 1 => v n

lemma cols_flat (v : Ctx) : cols (flat v) = v := by funext i n; simp [cols, flat]

lemma cont_cols : Continuous cols := continuous_pi fun i => continuous_pi fun n => continuous_apply (Nat.pair i n)
lemma cont_flat : Continuous flat := continuous_pi fun m => (continuous_apply m.unpair.2).comp (continuous_apply m.unpair.1)

lemma cont_join {T : Type} [TopologicalSpace T] {f g : T → R} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => join (f t) (g t) := by
  refine continuous_pi fun n => ?_
  by_cases h : n % 2 = 0
  · simp only [join, if_pos h]; exact (continuous_apply _).comp hf
  · simp only [join, if_neg h]; exact (continuous_apply _).comp hg

section Pred
variable (Gam : Set (Set R))

def GP (P : Ctx → Prop) : Prop := {x | P (cols x)} ∈ Gam

variable {Gam} (hG : Model Gam)
include hG

lemma GP.borel {P : Ctx → Prop} (h : MeasurableSet {v | P v}) : GP Gam P :=
  hG.borel _ (cont_cols.measurable h)
lemma GP.not {P : Ctx → Prop} (h : GP Gam P) : GP Gam fun v => ¬ P v := hG.compl _ h
lemma GP.and {P Q : Ctx → Prop} (h : GP Gam P) (h' : GP Gam Q) : GP Gam fun v => P v ∧ Q v := hG.inter _ h _ h'
omit hG in
lemma GP.congr {P Q : Ctx → Prop} (h : GP Gam P) (h' : ∀ v, P v ↔ Q v) : GP Gam Q := by
  rwa [GP, show {x | Q (cols x)} = {x | P (cols x)} from Set.ext fun x => (h' _).symm]
lemma GP.or {P Q : Ctx → Prop} (h : GP Gam P) (h' : GP Gam Q) : GP Gam fun v => P v ∨ Q v :=
  (((h.not hG).and hG (h'.not hG)).not hG).congr fun v => by tauto
lemma GP.imp {P Q : Ctx → Prop} (h : GP Gam P) (h' : GP Gam Q) : GP Gam fun v => P v → Q v :=
  ((h.and hG (h'.not hG)).not hG).congr fun v => by tauto
lemma GP.comap {P : Ctx → Prop} (h : GP Gam P) {s : Ctx → Ctx} (hs : Continuous s) : GP Gam fun v => P (s v) := by
  have := hG.preimage _ h (fun x => flat (s (cols x))) (cont_flat.comp (hs.comp cont_cols))
  have h2 : (fun x => flat (s (cols x))) ⁻¹' {x | P (cols x)} = {x | P (s (cols x))} := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, cols_flat]
  rwa [h2] at this
lemma GP.ex {P : R → Ctx → Prop} (h : GP Gam fun w => P (w 0) fun n => w (n + 1)) : GP Gam fun v => ∃ x, P x v := by
  have h1 : Continuous fun z : R => flat (cons (fun n => z (2 * n + 1)) (cols fun n => z (2 * n))) := by
    refine cont_flat.comp (continuous_pi fun i => ?_)
    cases i with
    | zero => exact continuous_pi fun n => continuous_apply _
    | succ i => exact continuous_pi fun n => continuous_apply _
  have h2 := hG.proj _ (hG.preimage _ h _ h1)
  have h3 : {x : R | ∃ y, join x y ∈ (fun z : R => flat (cons (fun n => z (2 * n + 1)) (cols fun n => z (2 * n)))) ⁻¹'
      {x | (fun w : Ctx => P (w 0) fun n => w (n + 1)) (cols x)}} = {x | ∃ y, P y (cols x)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, cols_flat, join_even, join_odd]
    rfl
  rwa [h3] at h2
lemma GP.all {P : R → Ctx → Prop} (h : GP Gam fun w => P (w 0) fun n => w (n + 1)) : GP Gam fun v => ∀ x, P x v :=
  ((GP.ex hG (P := fun x v => ¬ P x v) (h.not hG)).not hG).congr fun v => by push Not; rfl

lemma GP.le (i j : ℕ) : GP Gam fun v => Tle (v i) (v j) := by
  refine GP.borel hG ?_
  have : {v : Ctx | Tle (v i) (v j)} = ⋃ e : ℕ, {v | Phi e (v j) = v i} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, tle_iff_Phi]
  rw [this]
  exact .iUnion fun e => measurableSet_eq_fun ((meas_Phi e).comp (measurable_pi_apply j)) (measurable_pi_apply i)

lemma GP.fn {F : R → R} (hF : InR Gam F) (i j : ℕ) : GP Gam fun v => v i = F (v j) := by
  have h1 := hG.preimage _ hF (fun x => join (cols x j) (cols x i))
    (cont_join ((continuous_apply j).comp cont_cols) ((continuous_apply i).comp cont_cols))
  refine Eq.mp ?_ h1
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, h⟩ => by obtain ⟨rfl, h2⟩ := join_inj h; exact h2, fun h => ⟨_, by rw [← h]⟩⟩

lemma GP.fd {f : Deg → Deg} (hf : InD Gam f) (i j : ℕ) : GP Gam fun v => deg (v i) = f (deg (v j)) := by
  have h1 := hG.preimage _ hf (fun x => join (cols x j) (cols x i))
    (cont_join ((continuous_apply j).comp cont_cols) ((continuous_apply i).comp cont_cols))
  refine Eq.mp ?_ h1
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, z, h, h3⟩ => by obtain ⟨rfl, rfl⟩ := join_inj h; exact h3, fun h => ⟨_, _, rfl, h⟩⟩

lemma GP.rel {P : R → R → Prop} (h : GP Gam fun v => P (v 0) (v 1)) : {z | ∃ x y, z = join x y ∧ P x y} ∈ Gam := by
  have h1 : Continuous fun z : R => flat (cons (fun n => z (2 * n)) fun _ => fun n => z (2 * n + 1)) := by
    refine cont_flat.comp (continuous_pi fun i => ?_)
    cases i with
    | zero => exact continuous_pi fun n => continuous_apply _
    | succ i => exact continuous_pi fun n => continuous_apply _
  have h2 := hG.preimage _ h _ h1
  refine Eq.mp ?_ h2
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, cols_flat]
  constructor
  · intro h
    refine ⟨_, _, ?_, h⟩
    funext n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [join_even]; rfl
    · rw [join_odd]; rfl
  · rintro ⟨x, y, rfl, h⟩
    have e1 : (fun n => join x y (2 * n)) = x := funext fun n => join_even x y n
    have e2 : (fun n => join x y (2 * n + 1)) = y := funext fun n => join_odd x y n
    have h' : P (fun n => join x y (2 * n)) (fun n => join x y (2 * n + 1)) := by rw [e1, e2]; exact h
    exact h'

lemma GP.phi (i j k : ℕ) (n : ℕ) : GP Gam fun v => Phi (v i n) (v j) = v k := by
  refine GP.borel hG ?_
  have : {v : Ctx | Phi (v i n) (v j) = v k} = ⋃ e : ℕ, {v | v i n = e} ∩ {v | Phi e (v j) = v k} := by
    ext v; simp
  rw [this]
  refine .iUnion fun e => .inter ?_ (measurableSet_eq_fun ((meas_Phi e).comp (measurable_pi_apply j)) (measurable_pi_apply k))
  exact ((measurable_pi_apply (X := fun _ : ℕ => ℕ) n).comp (measurable_pi_apply i)) (measurableSet_singleton e)

end Pred

lemma cont_pre {T : Type} [TopologicalSpace T] {f : T → R} (hf : Continuous f) (n : ℕ) : Continuous fun t => pre (f t) n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h1 : Continuous fun p : ℕ × ℕ => Nat.pair p.1 p.2 + 1 := continuous_of_discreteTopology
    exact h1.comp (ih.prodMk ((continuous_apply n).comp hf))

lemma cont_playI {T : Type} [TopologicalSpace T] {f g : T → R} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => playI (f t) (g t) := by
  refine continuous_pi fun n => ?_
  have h1 : Continuous fun p : R × ℕ => p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨x, k⟩ => ?_
    have h2 : ContinuousAt (fun p : R × ℕ => p.1 k) (x, k) := ((continuous_apply k).comp continuous_fst).continuousAt
    refine h2.congr ?_
    have h3 : ∀ᶠ p : R × ℕ in nhds (x, k), p.2 = k := by
      have : (Prod.snd ⁻¹' {k} : Set (R × ℕ)) ∈ nhds (x, k) :=
        ((isOpen_discrete {k}).preimage continuous_snd).mem_nhds rfl
      exact this
    exact h3.mono fun p hp => by simp only [hp]
  exact h1.comp (hf.prodMk (cont_pre hg n))

/-! ### Coding functions below a uniformized one -/

section Game
variable {Gam : Set (Set R)} (hG : Model Gam) (hdet : ∀ A ∈ Gam, Determined A) {H : R → R} (hH : InR Gam H)

/-- The function on reals that is coded by r. -/
noncomputable def Psi (H : R → R) (r y : R) : R := Phi (playI r y 0) (H (tl (playI r y)))

/-- r codes the function g on a cone. -/
def Cod (H : R → R) (r : R) (g : Deg → Deg) : Prop := ∃ b, ∀ y, Dle b (deg y) → deg (Psi H r y) = g (deg y)

include hG hdet hH in
/-- Martin's game argument: if H uniformizes h on a cone, each g below h is coded by a real. -/
lemma coded {h g : Deg → Deg} (hu : ∃ b, ∀ x, Dle b (deg x) → deg (H x) = h (deg x)) (hg : InD Gam g) (hle : LeC g h) :
    ∃ r, Cod H r g := by
  obtain ⟨b1, hb1⟩ := hu
  obtain ⟨b2, hb2⟩ := hle
  obtain ⟨b, h1, h2⟩ := dle_ub b1 b2
  obtain ⟨b0, rfl⟩ := deg_surj b
  let A : Set R := {z | ∃ x y, z = join x y ∧ (Tle y (tl x) ∧ deg (Phi (x 0) (H (tl x))) = g (deg (tl x)))}
  have hA : A ∈ Gam := by
    refine GP.rel hG (P := fun x y => Tle y (tl x) ∧ deg (Phi (x 0) (H (tl x))) = g (deg (tl x))) ?_
    have hs : Continuous fun v : Ctx => cons (tl (v 0)) v := by
      refine continuous_pi fun i => ?_
      cases i with
      | zero => exact continuous_pi fun n => (continuous_apply (n + 1)).comp (continuous_apply 0)
      | succ i => exact continuous_apply i
    have h3 : GP Gam fun v => ∃ w u, w = H (v 0) ∧ Phi (v 1 0) w = u ∧ deg u = g (deg (v 0)) :=
      GP.ex hG (GP.ex hG ((GP.fn hG hH 1 2).and hG ((GP.phi hG 3 1 0 0).and hG (GP.fd hG hg 0 2))))
    refine (((GP.le hG 2 0).and hG h3).comap hG hs).congr fun v => ?_
    refine and_congr Iff.rfl ⟨?_, fun h => ⟨_, _, rfl, rfl, h⟩⟩
    rintro ⟨w, u, rfl, rfl, h⟩; exact h
  rcases hdet A hA with ⟨r, hr⟩ | ⟨s, hs⟩
  · refine ⟨r, deg r, fun y hy => ?_⟩
    obtain ⟨x', y', h3, h4, h5⟩ := hr y
    obtain ⟨rfl, rfl⟩ := join_inj h3
    have h6 : Tle (tl (playI r y)) y := tle_trans (tl_tle _) (playI_tle (dle_deg.1 hy) (tle_refl y))
    have h7 : deg (tl (playI r y)) = deg y := deg_eq.2 ⟨h6, h4⟩
    rw [Psi, h5, h7]
  · exfalso
    let x0 := join s b0
    have h3 : Dle (deg b0) (deg x0) := dle_deg.2 (tle_join_right _ _)
    have h4 : Dle (g (deg x0)) (deg (H x0)) := by
      rw [hb1 _ (dle_trans h1 h3)]; exact hb2 _ (dle_trans h2 h3)
    obtain ⟨z, hz⟩ := deg_surj (g (deg x0))
    rw [← hz, dle_deg] at h4
    obtain ⟨e, he⟩ := exists_Phi h4
    refine hs (cns e x0) ⟨_, _, rfl, ?_, ?_⟩
    · rw [tl_cns]
      exact playII_tle (tle_join_left _ _) (cns_tle _ _)
    · rw [tl_cns, show cns e x0 0 = e from rfl, he, hz]

/-- r codes a function on degrees that is not constant on a cone. -/
def Good (H : R → R) (r : R) : Prop :=
  (∃ b, ∀ x y, Tle b x → Tle b y → Tle x y → Tle y x → Tle (Psi H r x) (Psi H r y)) ∧
    ¬ ∃ b c, ∀ y, Tle b y → Tle (Psi H r y) c ∧ Tle c (Psi H r y)

def EE (H : R → R) (r s : R) : Prop := ∃ b, ∀ y, Tle b y → Tle (Psi H r y) (Psi H s y)

include hG hH in
lemma GP.psi (i j k : ℕ) : GP Gam fun v => v i = Psi H (v j) (v k) := by
  have hs : Continuous fun v : Ctx => cons (playI (v j) (v k)) (cons (tl (playI (v j) (v k))) v) := by
    refine continuous_pi fun i => ?_
    rcases i with _ | _ | i
    · exact cont_playI (continuous_apply j) (continuous_apply k)
    · exact continuous_pi fun n => (continuous_apply (n + 1)).comp (cont_playI (continuous_apply j) (continuous_apply k))
    · exact continuous_apply i
  have h1 : GP Gam fun v => ∃ w, w = H (v 1) ∧ Phi (v 0 0) w = v (i + 2) :=
    GP.ex hG ((GP.fn hG hH 0 2).and hG (GP.phi hG 1 0 (i + 3) 0))
  refine (h1.comap hG hs).congr fun v => ⟨?_, fun h => ⟨_, rfl, h.symm⟩⟩
  rintro ⟨w, rfl, h⟩; exact h.symm

include hG hH in
lemma GP.good (i : ℕ) : GP Gam fun v => Good H (v i) := by
  have h1 : GP Gam fun v => ∃ b, ∀ x y, Tle b x → Tle b y → Tle x y → Tle y x →
      ∀ p q, p = Psi H (v i) x → q = Psi H (v i) y → Tle p q :=
    GP.ex hG (GP.all hG (GP.all hG ((GP.le hG 2 1).imp hG ((GP.le hG 2 0).imp hG ((GP.le hG 1 0).imp hG ((GP.le hG 0 1).imp hG
      (GP.all hG (GP.all hG ((GP.psi hG hH 1 (i + 5) 3).imp hG ((GP.psi hG hH 0 (i + 5) 2).imp hG (GP.le hG 1 0)))))))))))
  have h2 : GP Gam fun v => ¬ ∃ b c, ∀ y, Tle b y → ∀ p, p = Psi H (v i) y → Tle p c ∧ Tle c p :=
    (GP.ex hG (GP.ex hG (GP.all hG ((GP.le hG 2 0).imp hG (GP.all hG ((GP.psi hG hH 0 (i + 4) 1).imp hG
      ((GP.le hG 0 2).and hG (GP.le hG 2 0)))))))).not hG
  refine (h1.and hG h2).congr fun v => ?_
  simp only [forall_eq, Good, forall_eq_apply_imp_iff]

include hG hH in
lemma GP.ee (i j : ℕ) : GP Gam fun v => EE H (v i) (v j) := by
  have h1 : GP Gam fun v => ∃ b, ∀ y, Tle b y → ∀ p q, p = Psi H (v i) y → q = Psi H (v j) y → Tle p q :=
    GP.ex hG (GP.all hG ((GP.le hG 1 0).imp hG (GP.all hG (GP.all hG ((GP.psi hG hH 1 (i + 4) 2).imp hG
      ((GP.psi hG hH 0 (j + 4) 2).imp hG (GP.le hG 1 0)))))))
  refine h1.congr fun v => ?_
  simp only [forall_eq, EE, forall_eq_apply_imp_iff]

/-- The function on degrees with the code r. -/
noncomputable def fr (H : R → R) (r : R) (d : Deg) : Deg := by
  classical
  exact if h : ∃ x, deg x = d ∧ ∀ y, deg y = d → deg (Psi H r y) = deg (Psi H r x) then deg (Psi H r h.choose) else d

lemma fr_cod {r : R} (hr : Good H r) : Cod H r (fr H r) := by
  obtain ⟨⟨b, hb⟩, -⟩ := hr
  refine ⟨deg b, fun y hy => ?_⟩
  have h1 : ∀ x z, deg x = deg y → deg z = deg y → deg (Psi H r x) = deg (Psi H r z) := by
    intro x z hx hz
    have h3 := dle_deg.1 (hx ▸ hy); have h4 := dle_deg.1 (hz ▸ hy)
    obtain ⟨h5, h6⟩ := deg_eq.1 (hx.trans hz.symm)
    exact deg_eq.2 ⟨hb _ _ h3 h4 h5 h6, hb _ _ h4 h3 h6 h5⟩
  have h2 : ∃ x, deg x = deg y ∧ ∀ y', deg y' = deg y → deg (Psi H r y') = deg (Psi H r x) := ⟨y, rfl, fun z hz => h1 z y hz rfl⟩
  rw [fr, dif_pos h2]
  exact h1 _ _ rfl h2.choose_spec.1

lemma good_of_cod {r : R} {g : Deg → Deg} (hg : g ∈ Fun Gam) (h : Cod H r g) : Good H r := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b0, rfl⟩ := deg_surj b
  refine ⟨⟨b0, fun x y hx hy h1 h2 => ?_⟩, ?_⟩
  · have h3 := deg_eq.2 ⟨h1, h2⟩
    exact (deg_eq.1 ((hb x (dle_deg.2 hx)).trans ((congrArg g h3).trans (hb y (dle_deg.2 hy)).symm))).1
  · rintro ⟨b1, c, h1⟩
    obtain ⟨b2, h2, h3⟩ := dle_ub (deg b0) (deg b1)
    refine hg.2 ⟨b2, deg c, fun d hd => ?_⟩
    obtain ⟨y, rfl⟩ := deg_surj d
    rw [← hb y (dle_trans h2 hd)]
    exact deg_eq.2 (h1 y (dle_deg.1 (dle_trans h3 hd)))

include hG hH in
lemma fr_fun {r : R} (hr : Good H r) : fr H r ∈ Fun Gam := by
  constructor
  · -- the graph is in the model
    have h1 : GP Gam fun v => (∃ x, (Tle x (v 0) ∧ Tle (v 0) x) ∧ (∀ y, (Tle y (v 0) ∧ Tle (v 0) y) →
          ∀ p q, p = Psi H (v 2) y → q = Psi H (v 2) x → (Tle p q ∧ Tle q p)) ∧
            ∀ q, q = Psi H (v 2) x → (Tle (v 1) q ∧ Tle q (v 1))) ∨
        ((¬ ∃ x, (Tle x (v 0) ∧ Tle (v 0) x) ∧ ∀ y, (Tle y (v 0) ∧ Tle (v 0) y) →
          ∀ p q, p = Psi H (v 2) y → q = Psi H (v 2) x → (Tle p q ∧ Tle q p)) ∧ (Tle (v 1) (v 0) ∧ Tle (v 0) (v 1))) :=
      have a (n m : ℕ) : GP Gam fun v => Tle (v n) (v m) ∧ Tle (v m) (v n) := (GP.le hG n m).and hG (GP.le hG m n)
      have c : GP Gam fun v => ∀ y, (Tle y (v 1) ∧ Tle (v 1) y) →
          ∀ p q, p = Psi H (v 3) y → q = Psi H (v 3) (v 0) → (Tle p q ∧ Tle q p) :=
        GP.all hG ((a 0 2).imp hG (GP.all hG (GP.all hG ((GP.psi hG hH 1 6 2).imp hG ((GP.psi hG hH 0 6 3).imp hG (a 1 0))))))
      GP.or hG (GP.ex hG ((a 0 1).and hG (c.and hG (GP.all hG ((GP.psi hG hH 0 4 1).imp hG (a 3 0))))))
        (((GP.ex hG ((a 0 1).and hG c)).not hG).and hG (a 1 0))
    have hs : Continuous fun v : Ctx => cons (v 0) (cons (v 1) fun _ => r) := by
      refine continuous_pi fun i => ?_
      rcases i with _ | _ | i
      · exact continuous_apply 0
      · exact continuous_apply 1
      · exact continuous_const
    refine GP.rel hG (P := fun x y => deg y = fr H r (deg x)) ((h1.comap hG hs).congr fun v => ?_)
    simp only [forall_eq, forall_eq_apply_imp_iff, cons, ← deg_eq]
    by_cases h2 : ∃ x, deg x = deg (v 0) ∧ ∀ y, deg y = deg (v 0) → deg (Psi H r y) = deg (Psi H r x)
    · simp only [fr, h2, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨x, -, h4, h5⟩
        rw [h5]; exact (h4 _ h2.choose_spec.1).symm
      · intro h; exact ⟨_, h2.choose_spec.1, h2.choose_spec.2, h⟩
    · simp only [fr, h2, not_false_eq_true, true_and]
      constructor
      · rintro (⟨x, h3, h4, -⟩ | h)
        · exact absurd ⟨x, h3, h4⟩ h2
        · exact h
      · exact Or.inr
  · rintro ⟨b, c, h⟩
    obtain ⟨b1, h1⟩ := fr_cod hr
    obtain ⟨b2, h2, h3⟩ := dle_ub b b1
    obtain ⟨b0, rfl⟩ := deg_surj b2
    obtain ⟨c0, rfl⟩ := deg_surj c
    refine hr.2 ⟨b0, c0, fun y hy => ?_⟩
    have hy' := dle_deg.2 hy
    exact deg_eq.1 ((h1 y (dle_trans h3 hy')).trans (h _ (dle_trans h2 hy')))

lemma ee_iff {r s : R} {g g' : Deg → Deg} (h : Cod H r g) (h' : Cod H s g') : EE H r s ↔ LeC g g' := by
  obtain ⟨b1, h1⟩ := h
  obtain ⟨b2, h2⟩ := h'
  obtain ⟨b, h3, h4⟩ := dle_ub b1 b2
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨d, h5, h6⟩ := dle_ub b (deg c)
    refine ⟨d, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := deg_surj x
    rw [← h1 y (dle_trans h3 (dle_trans h5 hx)), ← h2 y (dle_trans h4 (dle_trans h5 hx))]
    exact dle_deg.2 (hc y (dle_deg.1 (dle_trans h6 hx)))
  · rintro ⟨c, hc⟩
    obtain ⟨d, h5, h6⟩ := dle_ub b c
    obtain ⟨d0, rfl⟩ := deg_surj d
    refine ⟨d0, fun y hy => ?_⟩
    have hy' := dle_deg.2 hy
    rw [← dle_deg, h1 y (dle_trans h3 (dle_trans h5 hy')), h2 y (dle_trans h4 (dle_trans h5 hy'))]
    exact hc _ (dle_trans h6 hy')

lemma ltC_congr {g g' k k' : Deg → Deg} {r s : R} (h1 : Cod H r g) (h2 : Cod H r g') (h3 : Cod H s k) (h4 : Cod H s k')
    (h : LtC g k) : LtC g' k' :=
  ⟨(ee_iff h2 h4).1 ((ee_iff h1 h3).2 h.1), fun h5 => h.2 ((ee_iff h3 h1).1 ((ee_iff h4 h2).2 h5))⟩

include hG hdet hH in
/-- A function of rank at least Theta is not below a uniformized function. -/
theorem no_unif (hM : Martin Gam) {f h : Deg → Deg} (hf : f ∈ Fun Gam) (hr : RankTheta Gam f)
    (hu : ∃ b, ∀ x, Dle b (deg x) → deg (H x) = h (deg x)) : ¬ LeC f h := by
  intro hfh
  let E : R → R → Prop := fun r s => ¬ Good H r ∨ (Good H s ∧ EE H r s)
  have hE : {z | ∃ x y, z = join x y ∧ E x y} ∈ Gam :=
    GP.rel hG (GP.or hG ((GP.good hG hH 0).not hG) ((GP.good hG hH 1).and hG (GP.ee hG hH 0 1)))
  have hle : ∀ {r s}, Good H r → Good H s → (EE H r s ↔ LeC (fr H r) (fr H s)) := fun hr hs => ee_iff (fr_cod hr) (fr_cod hs)
  have hpwo : IsPwo E := by
    refine ⟨fun r s => ?_, fun r s t h1 h2 => ?_, ?_⟩
    · by_cases h1 : Good H r
      · by_cases h2 : Good H s
        · rcases hM.1 _ (fr_fun hG hH h1) _ (fr_fun hG hH h2) with h3 | h3
          · exact Or.inl (Or.inr ⟨h2, (hle h1 h2).2 h3⟩)
          · exact Or.inr (Or.inr ⟨h1, (hle h2 h1).2 h3⟩)
        · exact Or.inr (Or.inl h2)
      · exact Or.inl (Or.inl h1)
    · by_cases h3 : Good H r
      · obtain ⟨h4, h5⟩ := h1.resolve_left (not_not.2 h3)
        obtain ⟨h6, h7⟩ := h2.resolve_left (not_not.2 h4)
        exact Or.inr ⟨h6, (hle h3 h6).2 (leC_trans ((hle h3 h4).1 h5) ((hle h4 h6).1 h7))⟩
      · exact Or.inl h3
    · have h1 : ∀ s, ¬ Good H s → Acc (fun x y => E x y ∧ ¬ E y x) s := fun s hs =>
        ⟨s, fun r h => absurd (Or.inl hs) h.2⟩
      have h2 : ∀ g : Fun Gam, ∀ s, Good H s → fr H s = g.1 → Acc (fun x y => E x y ∧ ¬ E y x) s := by
        intro g
        induction g using hM.2.induction with
        | _ g ih =>
          intro s hs hsg
          refine ⟨s, fun r h => ?_⟩
          by_cases hr : Good H r
          · refine ih ⟨fr H r, fr_fun hG hH hr⟩ ⟨?_, fun h3 => ?_⟩ r hr rfl
            · rw [← hsg]; exact (hle hr hs).1 (h.1.resolve_left (not_not.2 hr)).2
            · rw [← hsg] at h3; exact h.2 (Or.inr ⟨hr, (hle hs hr).2 h3⟩)
          · exact h1 r hr
      exact ⟨fun s => by
        by_cases hs : Good H s
        · exact h2 ⟨fr H s, fr_fun hG hH hs⟩ s hs rfl
        · exact h1 s hs⟩
  obtain ⟨u, hu1, hu2⟩ := hr E hE hpwo
  have hcode : ∀ g ∈ Fun Gam, LeC g h → ∃ r, Cod H r g := fun g hg hgh => coded hG hdet hH hu hg.1 hgh
  obtain ⟨r0, hr0⟩ := hcode f hf hfh
  have hnext : ∀ r, ∃ s, Cod H s (u r) := fun r => hcode _ (hu1 r).1 (leC_trans (hu1 r).2.1 hfh)
  choose n hn using hnext
  have hng : ∀ r, Good H (n r) := fun r => good_of_cod (hu1 r).1 (hn r)
  -- an infinite descending sequence
  have key : ∀ g : Fun Gam, ∀ r, Good H r → u r = g.1 → LtC (u r) (fr H r) → False := by
    intro g
    induction g using hM.2.induction with
    | _ g ih =>
      intro r hr hrg h1
      have h2 : LtC (fr H (n r)) (fr H r) := ltC_congr (hn r) (fr_cod (hng r)) (fr_cod hr) (fr_cod hr) h1
      have h3 : LtC (u (n r)) (u r) := by
        refine hu2 _ _ (Or.inr ⟨hr, (hle (hng r) hr).2 h2.1⟩) fun h4 => h2.2 ((hle hr (hng r)).1 (h4.resolve_left (not_not.2 hr)).2)
      exact ih ⟨u (n r), (hu1 _).1⟩ (by rw [← hrg]; exact h3) (n r) (hng r) rfl
        (ltC_congr (hn (n r)) (hn (n r)) (hn r) (fr_cod (hng r)) h3)
  have hg0 := good_of_cod hf hr0
  exact key ⟨u r0, (hu1 r0).1⟩ r0 hg0 rfl (ltC_congr (hn r0) (hn r0) hr0 (fr_cod hg0) (hu1 r0).2)

end Game

/-! ### Making a function on reals degree invariant -/

/-- An enumeration of the reals computable from r which translates uniformly between equivalent reals. -/
noncomputable def Lam : ℕ → R → R
  | 0, r => r
  | n + 1, r => Lam n.unpair.2 (Phi n.unpair.1 r)
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

lemma lam_zero (r : R) : Lam 0 r = r := by rw [Lam]
lemma lam_succ (d l : ℕ) (r : R) : Lam (Nat.pair d l + 1) r = Lam l (Phi d r) := by rw [Lam]; simp

lemma meas_Lam : ∀ n, Measurable (Lam n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [show Lam 0 = id from funext lam_zero]; exact measurable_id
    | succ n =>
      have h : Lam (n + 1) = Lam n.unpair.2 ∘ Phi n.unpair.1 := by funext r; rw [Lam]; rfl
      rw [h]
      exact (ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le n))).comp (meas_Phi _)

/-- The join of r and all values of F at the reals computable from r. -/
noncomputable def Ghat (F : R → R) (r : R) : R := join r fun n => F (Lam n.unpair.1 r) n.unpair.2

lemma le_ghat (F : R → R) (r : R) : Tle r (Ghat F r) := tle_join_left _ _

lemma val_le_ghat (F : R → R) (r : R) : Tle (F r) (Ghat F r) := by
  have h : Tle (fun n => (fun n => F (Lam n.unpair.1 r) n.unpair.2) (Nat.pair 0 n)) (fun n => F (Lam n.unpair.1 r) n.unpair.2) :=
    tle_shift (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id)
  have h2 : (fun n => (fun n => F (Lam n.unpair.1 r) n.unpair.2) (Nat.pair 0 n)) = F r := by
    funext n; simp [lam_zero]
  rw [h2] at h
  exact tle_trans h (tle_join_right _ _)

lemma ghat_mono (F : R → R) {r s : R} (h : Tle r s) : Tle (Ghat F r) (Ghat F s) := by
  obtain ⟨d, hd⟩ := exists_Phi h
  refine join_tle (tle_trans h (le_ghat F s)) (tle_trans ?_ (tle_join_right s _))
  have h1 : Tle (fun n => (fun n => F (Lam n.unpair.1 s) n.unpair.2) (Nat.pair (Nat.pair d n.unpair.1 + 1) n.unpair.2))
      (fun n => F (Lam n.unpair.1 s) n.unpair.2) :=
    tle_shift (Primrec₂.natPair.comp
      (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const d) (Primrec.fst.comp Primrec.unpair)))
      (Primrec.snd.comp Primrec.unpair))
  have h2 : (fun n : ℕ => (fun n : ℕ => F (Lam n.unpair.1 s) n.unpair.2) (Nat.pair (Nat.pair d n.unpair.1 + 1) n.unpair.2)) =
      fun n : ℕ => F (Lam n.unpair.1 r) n.unpair.2 := by
    funext n
    simp only [Nat.unpair_pair, lam_succ, hd]
  rwa [h2] at h1

section
variable {Gam : Set (Set R)} (hG : Model Gam)
include hG

lemma ghat_in {F : R → R} (hF : InR Gam F) : InR Gam (Ghat F) := by
  have m1 (i n : ℕ) : Measurable fun v : Ctx => v i n :=
    (measurable_pi_apply (X := fun _ : ℕ => ℕ) n).comp (measurable_pi_apply i)
  have h1 : GP Gam fun v => ∀ n, v 1 (2 * n) = v 0 n := by
    refine GP.borel hG ?_
    rw [Set.ofPred_forall]
    exact .iInter fun n => measurableSet_eq_fun (m1 _ _) (m1 _ _)
  -- the variables are q, p, t, x, y
  have h2 : GP Gam fun v => v 1 = Lam (v 2 0) (v 3) := by
    refine GP.borel hG ?_
    have : {v : Ctx | v 1 = Lam (v 2 0) (v 3)} = ⋃ e : ℕ, {v | v 2 0 = e} ∩ {v | v 1 = Lam e (v 3)} := by
      ext v; simp
    rw [this]
    exact .iUnion fun e => .inter (m1 2 0 (measurableSet_singleton e))
      (measurableSet_eq_fun (measurable_pi_apply 1) ((meas_Lam e).comp (measurable_pi_apply 3)))
  have h3 : GP Gam fun v => ∀ k, v 4 (2 * Nat.pair (v 2 0) k + 1) = v 0 k := by
    refine GP.borel hG ?_
    have : {v : Ctx | ∀ k, v 4 (2 * Nat.pair (v 2 0) k + 1) = v 0 k} =
        ⋃ e : ℕ, {v | v 2 0 = e} ∩ ⋂ k, {v | v 4 (2 * Nat.pair e k + 1) = v 0 k} := by
      ext v; simp
    rw [this]
    exact .iUnion fun e => .inter (m1 2 0 (measurableSet_singleton e))
      (.iInter fun k => measurableSet_eq_fun (m1 _ _) (m1 _ _))
  have h4 : GP Gam fun v => (∀ n, v 1 (2 * n) = v 0 n) ∧ ∀ t p q : R, p = Lam (t 0) (v 0) → q = F p →
      ∀ k, v 1 (2 * Nat.pair (t 0) k + 1) = q k :=
    h1.and hG (GP.all hG (GP.all hG (GP.all hG (h2.imp hG ((GP.fn hG hF 0 1).imp hG h3)))))
  have h5 := GP.rel hG (P := fun x y => (∀ n, y (2 * n) = x n) ∧ ∀ t p q : R, p = Lam (t 0) x → q = F p →
      ∀ k, y (2 * Nat.pair (t 0) k + 1) = q k) h4
  refine Eq.mp ?_ h5
  rw [InR]
  congr 1
  ext z
  constructor
  · rintro ⟨x, y, rfl, h6, h7⟩
    refine ⟨x, congrArg _ ?_⟩
    funext n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [h6, Ghat, join_even]
    · rw [Ghat, join_odd]
      have := h7 (fun _ => k.unpair.1) _ _ rfl rfl k.unpair.2
      rwa [Nat.pair_unpair] at this
  · rintro ⟨x, rfl⟩
    refine ⟨x, _, rfl, fun n => by rw [Ghat, join_even], ?_⟩
    rintro t _ _ rfl rfl k
    rw [Ghat, join_odd, Nat.unpair_pair]

/-- The function on degrees induced by Ghat. -/
noncomputable def hh (F : R → R) (d : Deg) : Deg := deg (Ghat F (deg_surj d).choose)

omit hG in
lemma hh_deg (F : R → R) (x : R) : hh F (deg x) = deg (Ghat F x) := by
  obtain ⟨h1, h2⟩ := deg_eq.1 (deg_surj (deg x)).choose_spec
  exact deg_eq.2 ⟨ghat_mono F h1, ghat_mono F h2⟩

omit hG in
/-- There is no greatest degree. -/
lemma no_top (c : R) : ∃ x, ¬ Tle x c := by
  by_contra h
  push Not at h
  have h1 : Function.Surjective fun e : ℕ => Phi e c := fun x => exists_Phi (h x)
  have h2 : Countable R := h1.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat R
  obtain ⟨n, hn⟩ := hg fun n => g n n + 1
  have := congrFun hn n
  omega

lemma hh_fun {F : R → R} (hF : InR Gam F) : hh F ∈ Fun Gam := by
  constructor
  · have h1 : GP Gam fun v => ∃ w, w = Ghat F (v 0) ∧ (Tle (v 1) w ∧ Tle w (v 1)) :=
      GP.ex hG ((GP.fn hG (ghat_in hG hF) 0 1).and hG ((GP.le hG 2 0).and hG (GP.le hG 0 2)))
    refine GP.rel hG (P := fun x y => deg y = hh F (deg x)) (h1.congr fun v => ?_)
    rw [hh_deg, deg_eq]
    simp only [exists_eq_left]
  · rintro ⟨b, c, h⟩
    obtain ⟨c0, rfl⟩ := deg_surj c
    obtain ⟨x, hx⟩ := no_top c0
    obtain ⟨d, h1, h2⟩ := dle_ub b (deg x)
    obtain ⟨y, rfl⟩ := deg_surj d
    have h3 := h _ h1
    rw [hh_deg, deg_eq] at h3
    exact hx (tle_trans (dle_deg.1 h2) (tle_trans (le_ghat F y) h3.1))

end

theorem main : ∀ Gam : Set (Set R), Model Gam → (∀ A ∈ Gam, Determined A) → Martin Gam →
    ∀ f ∈ Fun Gam, RankTheta Gam f →
      (∀ F : R → R, InR Gam F → ∃ b, ∀ x, Dle b (deg x) → Dle (deg (F x)) (f (deg x))) ∧
      ¬ ∃ F : R → R, InR Gam F ∧ ∃ b, ∀ x, Dle b (deg x) → deg (F x) = f (deg x) := by
  intro Gam hG hdet hM f hf hr
  constructor
  · intro F hF
    have h1 : ¬ LeC f (hh F) := no_unif hG hdet (ghat_in hG hF) hM hf hr ⟨deg 0, fun x _ => (hh_deg F x).symm⟩
    obtain ⟨b, hb⟩ := (hM.1 f hf _ (hh_fun hG hF)).resolve_left h1
    refine ⟨b, fun x hx => dle_trans ?_ (hb _ hx)⟩
    rw [hh_deg]
    exact dle_deg.2 (val_le_ghat F x)
  · rintro ⟨F, hF, hu⟩
    exact no_unif hG hdet hF hM hf hr hu (leC_refl f)

end OMA.P_mo_467859

theorem OMA.solution : type_of% @OMA.S_mo_467859.main := by
  exact OMA.P_mo_467859.main
