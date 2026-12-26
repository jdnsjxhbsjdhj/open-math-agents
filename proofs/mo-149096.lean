import OMAStatements.S_mo_149096

/-!
Each member of the family is determined by a subset of size nu bounded in rho; the powers theta^nu are
computed from SCH by induction on theta.
-/

open OMA.S_mo_149096 Cardinal Order

namespace P149096

universe u

lemma cardT (c : Cardinal.{u}) : #(T c) = c := by simp [T]

lemma card_Iio (c : Cardinal.{u}) (a : T c) : #(Set.Iio a) < c := by
  have h1 := Ordinal.typein_lt_type (α := T c) (· < ·) a
  rw [Ordinal.type_toType, Cardinal.lt_ord, Ordinal.card_typein] at h1
  exact h1

lemma sum_bound {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (X : T c → Type u) (h : ∀ a, #(X a) ≤ c) :
    #(Σ a, X a) ≤ c := by
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => c) h).trans ?_
  rw [sum_const', cardT, mul_eq_self hc]

/-- A well-ordered set with all proper initial segments of size below nu has size at most nu. -/
lemma small_of_segments {rho nu : Cardinal.{u}} (A : Set (T rho))
    (h : ∀ x ∈ A, #(A ∩ Set.Iio x : Set (T rho)) < nu) : #A ≤ nu := by
  have h1 : ∀ x : A, Ordinal.typein (α := A) (· < ·) x < nu.ord := by
    intro x
    rw [Cardinal.lt_ord, Ordinal.card_typein]
    refine lt_of_le_of_lt ?_ (h x.1 x.2)
    refine mk_le_of_injective
      (f := fun y : {y : A // y < x} => (⟨y.1.1, y.1.2, y.2⟩ : (A ∩ Set.Iio x.1 : Set (T rho)))) ?_
    intro y y' hy
    have h2 : (y.1.1 : T rho) = y'.1.1 := by injection hy
    exact Subtype.ext (Subtype.ext h2)
  rw [← cardT nu]
  refine mk_le_of_injective (f := fun x : A => (Ordinal.ToType.mk
    ⟨Ordinal.typein (α := A) (· < ·) x, h1 x⟩ : T nu)) ?_
  intro x y hxy
  exact Ordinal.typein_injective (α := A) (· < ·)
    (congrArg Subtype.val (Ordinal.ToType.mk.injective hxy))

lemma family_power {nu rho : Cardinal.{u}} (hnu : ℵ₀ ≤ nu) (h : nu < rho) (hF : Family nu rho) :
    ∃ theta < rho, rho < theta ^ nu := by
  by_contra hcon
  push Not at hcon
  obtain ⟨A, hA, hd⟩ := hF
  have h1 : ∀ i, ∃ x : T rho, ∃ g : T nu → Set.Iio x, Function.Injective g ∧ ∀ t, (g t : T rho) ∈ A i := by
    intro i
    have : ¬ ∀ x ∈ A i, #(A i ∩ Set.Iio x : Set (T rho)) < nu := fun hh =>
      absurd (small_of_segments (A i) hh) (by rw [hA i]; exact not_le_of_gt h)
    push Not at this
    obtain ⟨x, -, hx⟩ := this
    rw [← cardT nu] at hx
    obtain ⟨e⟩ := hx
    refine ⟨x, fun t => ⟨(e t).1, (e t).2.2⟩, ?_, fun t => (e t).2.1⟩
    intro t t' ht
    have h2 : ((e t).1 : T rho) = (e t').1 := by injection ht
    exact e.injective (Subtype.ext h2)
  choose x g hg hgA using h1
  have hinj : Function.Injective fun i => (⟨x i, g i⟩ : Σ a : T rho, (T nu → Set.Iio a)) := by
    intro i j hij
    by_contra hne
    have h2 : ∀ t, ∃ t', ((g i t : Set.Iio (x i)) : T rho) = g j t' := by
      have : ∀ (p q : Σ a : T rho, (T nu → Set.Iio a)), p = q → ∀ t, ((p.2 t : T rho)) = q.2 t := by
        rintro p _ rfl t; rfl
      exact fun t => ⟨t, this _ _ hij t⟩
    refine absurd (hd i j hne) (not_lt_of_ge ?_)
    rw [← cardT nu]
    refine mk_le_of_injective (f := fun t => (⟨g i t, hgA i t, by
      obtain ⟨t', ht'⟩ := h2 t
      rw [ht']; exact hgA j t'⟩ : (A i ∩ A j : Set (T rho)))) ?_
    intro t t' ht
    have h5 : ((g i t).1 : T rho) = (g i t').1 := by injection ht
    exact hg i (Subtype.ext h5)
  have h3 := mk_le_of_injective hinj
  rw [cardT] at h3
  have h4 := h3.trans (sum_bound (hnu.trans h.le) _ fun a => by
    rw [← power_def, cardT]
    exact hcon _ (card_Iio rho a))
  exact absurd (succ_le_iff.mp h4) (lt_irrefl _)

lemma noMax {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (x : T c) : ∃ y, x < y := by
  have h := (Cardinal.isSuccLimit_ord hc).succ_lt (Set.mem_Iio.mp (Ordinal.ToType.mk.symm x).2)
  refine ⟨Ordinal.ToType.mk ⟨Order.succ (Ordinal.ToType.mk.symm x).1, h⟩, ?_⟩
  rw [← OrderIso.symm_apply_lt]
  exact Order.lt_succ (Ordinal.ToType.mk.symm x).1

/-- Under SCH, theta^nu is at most the maximum of 2^nu and theta^+. -/
lemma sch_power (hS : SCH.{u}) {nu : Cardinal.{u}} (hnu : ℵ₀ ≤ nu) (theta : Cardinal.{u}) :
    theta ^ nu ≤ max (2 ^ nu) (succ theta) := by
  induction theta using WellFoundedLT.induction with
  | _ theta ih =>
  rcases le_or_gt theta (2 ^ nu) with hle | hlt
  · refine le_trans ?_ (le_max_left _ _)
    refine (power_le_power_right hle).trans ?_
    rw [← power_mul, mul_eq_self hnu]
  · have hnt : nu < theta := (cantor nu).trans hlt
    have h0 : ℵ₀ ≤ theta := hnu.trans hnt.le
    have ih' : ∀ d < theta, d ^ nu ≤ theta := fun d hd =>
      (ih d hd).trans (max_le hlt.le (succ_le_of_lt hd))
    refine le_trans ?_ (le_max_right _ _)
    rcases lt_or_ge nu theta.ord.cof with hc | hc
    · refine le_trans ?_ (le_succ theta)
      have hb : ∀ g : T nu → T theta, ∃ a, ∀ t, g t < a := by
        intro g
        have : ¬ IsCofinal (Set.range g) := by
          intro h
          have h1 := (Order.cof_le h).trans mk_range_le
          rw [Ordinal.cof_toType, cardT] at h1
          exact absurd hc (not_lt_of_ge h1)
        rw [not_isCofinal_iff] at this
        obtain ⟨a, ha⟩ := this
        exact ⟨a, fun t => ha _ ⟨t, rfl⟩⟩
      choose a ha using hb
      have h1 : #(T nu → T theta) ≤ #(Σ a : T theta, (T nu → Set.Iio a)) := by
        refine mk_le_of_injective (f := fun g => ⟨a g, fun t => ⟨g t, ha g t⟩⟩) ?_
        intro g g' h
        have : ∀ (p q : Σ a : T theta, (T nu → Set.Iio a)), p = q → ∀ t, ((p.2 t : T theta)) = q.2 t := by
          rintro p _ rfl t; rfl
        exact funext fun t => this _ _ h t
      rw [← power_def, cardT, cardT] at h1
      refine h1.trans (sum_bound h0 _ fun a => ?_)
      rw [← power_def, cardT]
      exact ih' _ (card_Iio _ a)
    · have hsing : theta.IsSingular := ⟨h0, (hc.trans_lt hnt).ne⟩
      rw [← hS theta hsing ((power_le_power_left two_ne_zero hc).trans_lt hlt)]
      obtain ⟨S, hSc, hScard⟩ := Order.exists_cof_eq (T theta)
      rw [Ordinal.cof_toType] at hScard
      classical
      have h1 : #(T nu → T theta) ≤ #(S → Σ a : T theta, (T nu → Option (Set.Iio a))) := by
        refine mk_le_of_injective (f := fun g s => ⟨s.1, fun t =>
          if h : g t < s.1 then some ⟨g t, h⟩ else none⟩) ?_
        intro g g' h
        funext t
        obtain ⟨y, hy⟩ := noMax h0 (g t)
        obtain ⟨s, hs, hys⟩ := hSc y
        have h2 := congrFun h ⟨s, hs⟩
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
        have h3 := congrFun h2 t
        have h4 : g t < s := hy.trans_le hys
        rw [dif_pos h4] at h3
        by_cases h5 : g' t < s
        · rw [dif_pos h5] at h3
          exact congrArg Subtype.val (Option.some.inj h3)
        · rw [dif_neg h5] at h3
          exact absurd h3 (by simp)
      rw [← power_def, cardT, cardT, ← power_def, hScard] at h1
      refine h1.trans (power_le_power_right (sum_bound h0 _ fun a => ?_))
      rw [← power_def, cardT, mk_option]
      exact ih' _ (add_lt_of_lt h0 (card_Iio _ a) (one_lt_aleph0.trans_le h0))

lemma beth_mono (nu : Cardinal.{u}) : Monotone (bethFrom nu) :=
  monotone_nat_of_le_succ fun n => (cantor (bethFrom nu n)).le

lemma swh_of (n : ℕ) (h : ∀ nu rho : Cardinal.{u}, ℵ₀ ≤ nu → bethFrom nu n < rho →
    ∀ theta < rho, theta ^ nu ≤ rho) : SWH.{u} n := by
  rintro ⟨nu, rho, hnu, -, h1, -, hF⟩
  obtain ⟨theta, ht, hlt⟩ := family_power hnu ((beth_mono nu (Nat.zero_le n)).trans_lt h1) hF
  exact absurd (h nu rho hnu h1 theta ht) (not_le_of_gt hlt)

lemma sch_swh (hS : SCH.{u}) (n : ℕ) (hn : 1 ≤ n) : SWH.{u} n := by
  refine swh_of n fun nu rho hnu h theta ht => ?_
  have h1 : 2 ^ nu < rho := (beth_mono nu hn).trans_lt h
  exact (sch_power hS hnu theta).trans (max_le h1.le (succ_le_of_lt ht))

lemma gch_sch (hG : GCH.{u}) : SCH.{u} := by
  intro l hl _
  apply le_antisymm
  · rw [← hG l hl.aleph0_le, ← power_self_eq hl.aleph0_le]
    exact power_le_power_left hl.pos.ne' (Ordinal.cof_ord_le l)
  · exact succ_le_of_lt (lt_power_cof_ord hl.aleph0_le)

lemma gch_swh (hG : GCH.{u}) (n : ℕ) : SWH.{u} n := by
  refine swh_of n fun nu rho hnu h theta ht => ?_
  have h1 : nu < rho := (beth_mono nu (Nat.zero_le n)).trans_lt h
  refine (sch_power (gch_sch hG) hnu theta).trans (max_le ?_ (succ_le_of_lt ht))
  rw [hG nu hnu]
  exact succ_le_of_lt h1

lemma pp_le (l : Cardinal.{u}) : pp l ≤ l ^ l.ord.cof := by
  refine csSup_le' ?_
  rintro t ⟨J, c, F, hJ, -, hc, hF, -, -, f, hf, -⟩
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨j, hj⟩ := (hf a b h).exists
      rw [hab] at hj; exact lt_irrefl _ hj
    · obtain ⟨j, hj⟩ := (hf b a h).exists
      rw [hab] at hj; exact lt_irrefl _ hj
  have h1 := mk_le_of_injective hinj
  rw [cardT, mk_pi] at h1
  refine h1.trans ((prod_le_prod _ (fun _ => l) fun j => ?_).trans ?_)
  · rw [cardT]; exact (hc j).2.le
  · rw [prod_const, lift_id, lift_id, hJ]

lemma unique {kappa l l' : Cardinal.{u}} (h : l < kappa) (h' : l' < kappa) (hp : kappa ≤ succ l)
    (hp' : kappa ≤ succ l') : l = l' := by
  apply Order.succ_injective
  rw [le_antisymm (succ_le_of_lt h) hp, le_antisymm (succ_le_of_lt h') hp']

lemma gch_pph (hG : GCH.{u}) (mu : Cardinal.{u}) (hmu : 1 ≤ mu) : PPH mu := by
  intro kappa _
  refine le_trans ?_ (one_le_lift_iff.mpr hmu)
  rw [Cardinal.le_one_iff_subsingleton]
  have key : ∀ l : Cardinal.{u}, l.IsSingular → pp l ≤ succ l := by
    intro l hl
    refine (pp_le l).trans ?_
    rw [← hG l hl.aleph0_le, ← power_self_eq hl.aleph0_le]
    exact power_le_power_left hl.pos.ne' (Ordinal.cof_ord_le l)
  exact ⟨fun ⟨l, h1, h2, h3⟩ ⟨l', h1', h2', h3'⟩ =>
    Subtype.ext (unique h1 h1' (h3.trans (key l h2)) (h3'.trans (key l' h2')))⟩

end P149096

open P149096 in
theorem OMA.solution : type_of% @OMA.S_mo_149096.main := by
  refine ⟨fun nu rho hnu h hF => family_power hnu h hF, ?_, ?_, ?_⟩
  · rintro n h ⟨nu, rho, h1, h2, h3, h4, h5⟩
    exact h ⟨nu, rho, h1, h2, (beth_mono nu (Nat.le_succ n)).trans_lt h3, h4, h5⟩
  · intro hS
    refine ⟨sch_swh hS, fun kappa _ => ?_⟩
    rintro l ⟨h1, h2, h3, h4⟩ l' ⟨h1', h2', h3', h4'⟩
    refine unique h1 h1' ?_ ?_
    · rw [← hS l h2 h3]; exact h4.trans (pp_le l)
    · rw [← hS l' h2' h3']; exact h4'.trans (pp_le l')
  · intro hG
    exact ⟨gch_swh hG, gch_pph hG, fun n mu hmu => ⟨fun _ => gch_pph hG mu hmu, fun _ => gch_swh hG n⟩⟩
