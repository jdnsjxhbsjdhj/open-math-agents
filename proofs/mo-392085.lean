import OMAStatements.S_mo_392085

namespace OMA.P_mo_392085

open OMA.S_mo_392085

/-! ### Order types -/

lemma otp_set {S : Set Or} {b : Or} (hS : ∀ x ∈ S, x < b) : otp S ∈ {r | ∃ h : Or → Or, StrictMonoOn h S ∧ ∀ x ∈ S, h x < r} :=
  csInf_mem ⟨b, id, strictMonoOn_id, hS⟩

lemma otp_le {S : Set Or} {r : Or} (h : Or → Or) (h1 : StrictMonoOn h S) (h2 : ∀ x ∈ S, h x < r) : otp S ≤ r :=
  csInf_le' ⟨h, h1, h2⟩

lemma otp_lt {S : Set Or} {b : Or} (hS : ∀ x ∈ S, x < b) {x : Or} (hx : x ∈ S) : otp (S ∩ Set.Iio x) < otp S := by
  obtain ⟨h, h1, h2⟩ := otp_set hS
  exact (otp_le h (h1.mono Set.inter_subset_left) fun y hy => h1 hy.1 hx hy.2).trans_lt (h2 x hx)

lemma otp_surj {S : Set Or} {b : Or} (hS : ∀ x ∈ S, x < b) {t : Or} (ht : t < otp S) :
    ∃ x ∈ S, otp (S ∩ Set.Iio x) = t := by
  by_contra hcon
  push Not at hcon
  have mono : StrictMonoOn (fun x => otp (S ∩ Set.Iio x)) S := by
    intro x hx y hy hxy
    have h := otp_lt (S := S ∩ Set.Iio y) (b := b) (fun z hz => hS z hz.1) (x := x) ⟨hx, hxy⟩
    have : S ∩ Set.Iio y ∩ Set.Iio x = S ∩ Set.Iio x := by
      ext z; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, lt_trans h.2 hxy⟩, h.2⟩⟩
    rwa [this] at h
  by_cases hex : ∃ x ∈ S, t < otp (S ∩ Set.Iio x)
  · let P : Set Or := {x | x ∈ S ∧ t < otp (S ∩ Set.Iio x)}
    have hP : P.Nonempty := hex
    have hx : sInf P ∈ P := csInf_mem hP
    refine absurd hx.2 (not_lt.2 (otp_le _ (mono.mono Set.inter_subset_left) fun y hy => ?_))
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hcon y hy.1)
    exact absurd (csInf_le' (s := P) ⟨hy.1, h⟩) (not_le.2 hy.2)
  · push Not at hex
    exact absurd ht (not_lt.2 (otp_le _ mono fun y hy => lt_of_le_of_ne (hex y hy) (hcon y hy)))

/-! ### Ultrapowers -/

section
variable {g : Or} {U : Set (Set Or)} (hU : IsNormal g U)
include hU

lemma U_nonempty {X : Set Or} (h : X ∈ U) : X.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  exact hU.empty (hne ▸ h)

lemma U_iInter (X : ℕ → Set Or) (hX : ∀ n, X n ∈ U) : (⋂ n, X n) ∈ U := by
  classical
  by_contra hcon
  have h1 := (hU.ultra _).resolve_left hcon
  have h2 := hU.inter _ h1 _ (hU.tail _ hU.uncountable)
  have h3 : ∀ a ∈ (⋂ n, X n)ᶜ ∩ Set.Ioi Ordinal.omega0, ∃ n, a ∉ X n := by
    intro a ha
    simpa using ha.1
  let h : Or → Or := fun a => if h : ∃ n, a ∉ X n then ((Nat.find h : ℕ) : Or) else 0
  obtain ⟨x, hx⟩ := hU.normal _ h2 h (by
    intro a ha
    simp only [h, dif_pos (h3 a ha)]
    exact (Ordinal.nat_lt_omega0 _).trans ha.2)
  obtain ⟨a, ha, hax⟩ := U_nonempty hU hx
  have h4 : h a = ((Nat.find (h3 a ha) : ℕ) : Or) := dif_pos (h3 a ha)
  obtain ⟨c, ⟨hc, hcx⟩, hc'⟩ := U_nonempty hU (hU.inter _ hx _ (hX (Nat.find (h3 a ha))))
  have h5 : h c = ((Nat.find (h3 c hc) : ℕ) : Or) := dif_pos (h3 c hc)
  have h6 : Nat.find (h3 c hc) = Nat.find (h3 a ha) := by
    have := h5.symm.trans (hcx.trans (hax.symm.trans h4))
    exact_mod_cast this
  exact Nat.find_spec (h3 c hc) (h6 ▸ hc')

lemma Lt_wf (Fn : Set (Or → Or)) : WellFounded (Lt U Fn) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨a, ha⟩ := U_nonempty hU (U_iInter hU (fun n => {a | f (n + 1) a < f n a}) fun n => (hf n).2.2)
  rw [Set.mem_iInter] at ha
  exact (wellFounded_iff_isEmpty_descending_chain.1 (wellFounded_lt (α := Or))).false ⟨fun n => f n a, ha⟩

lemma val_eq (Fn : Set (Or → Or)) (f : Or → Or) : val U Fn f = ((Lt_wf hU Fn).apply f).rank := dif_pos (Lt_wf hU Fn)

lemma val_lt {Fn : Set (Or → Or)} {f f' : Or → Or} (h : Lt U Fn f f') : val U Fn f < val U Fn f' := by
  rw [val_eq hU, val_eq hU]; exact Acc.rank_lt_of_rel ((Lt_wf hU Fn).apply f') h

lemma val_le {Fn : Set (Or → Or)} {f : Or → Or} {r : Ordinal.{1}} (h : ∀ f', Lt U Fn f' f → val U Fn f' < r) :
    val U Fn f ≤ r := by
  rw [val_eq hU, Acc.rank_eq]
  refine Ordinal.iSup_le fun ⟨f', hf'⟩ => ?_
  have := h f' hf'
  rw [val_eq hU] at this
  exact Order.succ_le_of_lt this

lemma eq_or (f f' : Or → Or) : {a | f a < f' a} ∈ U ∨ {a | f a = f' a} ∈ U ∨ {a | f' a < f a} ∈ U := by
  rcases hU.ultra {a | f a < f' a} with h | h
  · exact Or.inl h
  rcases hU.ultra {a | f a = f' a} with h' | h'
  · exact Or.inr (Or.inl h')
  · refine Or.inr (Or.inr (hU.up _ (hU.inter _ h _ h') _ ?_))
    rintro a ⟨h1, h2⟩
    exact lt_of_le_of_ne (not_lt.1 (show ¬ f a < f' a from h1)) fun h => h2 h.symm

/-- Values only depend on the function modulo U. -/
lemma val_congr {Fn : Set (Or → Or)} {f f' : Or → Or} (hf : f ∈ Fn) (hf' : f' ∈ Fn) (h : {a | f a = f' a} ∈ U) :
    val U Fn f = val U Fn f' := by
  have key : ∀ {f f'}, f ∈ Fn → f' ∈ Fn → {a | f a = f' a} ∈ U → val U Fn f ≤ val U Fn f' := by
    intro f f' _ hf' h
    refine val_le hU fun k hk => val_lt hU ⟨hk.1, hf', hU.up _ (hU.inter _ hk.2.2 _ h) _ ?_⟩
    rintro a ⟨h1, h2⟩
    exact lt_of_lt_of_eq h1 h2
  refine le_antisymm (key hf hf' h) (key hf' hf (hU.up _ h _ fun a ha => Eq.symm ha))

/-- With fewer functions the values are at most as large. -/
lemma val_mono {Fn : Set (Or → Or)} (f : Or → Or) : val U Fn f ≤ val U Set.univ f := by
  refine (Lt_wf hU Fn).induction (C := fun f => val U Fn f ≤ val U Set.univ f) f fun f ih => ?_
  exact val_le hU fun k hk => (ih k hk).trans_lt (val_lt hU ⟨trivial, trivial, hk.2.2⟩)

lemma lt_of_val {f f' : Or → Or} (h : val U Set.univ f < val U Set.univ f') : {a | f a < f' a} ∈ U := by
  rcases eq_or hU f f' with h1 | h1 | h1
  · exact h1
  · rw [val_congr hU (Set.mem_univ _) (Set.mem_univ _) h1] at h; exact absurd h (lt_irrefl _)
  · exact absurd (val_lt hU (Fn := Set.univ) ⟨trivial, trivial, h1⟩) (not_lt.2 h.le)

lemma eq_of_val {f f' : Or → Or} (h : val U Set.univ f = val U Set.univ f') : {a | f a = f' a} ∈ U := by
  rcases eq_or hU f f' with h1 | h1 | h1
  · exact absurd (val_lt hU (Fn := Set.univ) ⟨trivial, trivial, h1⟩) (by rw [h]; exact lt_irrefl _)
  · exact h1
  · exact absurd (val_lt hU (Fn := Set.univ) ⟨trivial, trivial, h1⟩) (by rw [h]; exact lt_irrefl _)

/-- The canonical function of c represents c. -/
lemma val_canon {b : Or} {e : Or → Or} (he : Set.InjOn e (Set.Iio b)) (heg : ∀ x < b, e x < g)
    {Fn : Set (Or → Or)} (hFn : ∀ c ≤ b, canon e c ∈ Fn) : ∀ c ≤ b, val U Fn (canon e c) = Ordinal.lift.{1} c := by
  have bd : ∀ c a, ∀ x ∈ {x | x < c ∧ e x < a}, x < c := fun c a x hx => hx.1
  have cut : ∀ c a x, x < c → {x | x < c ∧ e x < a} ∩ Set.Iio x = {y | y < x ∧ e y < a} := by
    intro c a x hx
    ext y
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hx, h.2⟩, h.1⟩⟩
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro hc
    refine le_antisymm (val_le hU fun k hk => ?_) ?_
    · -- k is equal to a canonical function modulo U
      have h1 : ∀ a ∈ {a | k a < canon e c a}, ∃ x, x < c ∧ e x < a ∧ canon e x a = k a := by
        intro a ha
        obtain ⟨x, hx, h⟩ := otp_surj (bd c a) ha
        rw [cut c a x hx.1] at h
        exact ⟨x, hx.1, hx.2, h⟩
      classical
      let h : Or → Or := fun a => if ha : ∃ x, x < c ∧ e x < a ∧ canon e x a = k a then e ha.choose else 0
      obtain ⟨y, hy⟩ := hU.normal _ hk.2.2 h (by
        intro a ha
        simp only [h, dif_pos (h1 a ha)]
        exact (h1 a ha).choose_spec.2.1)
      obtain ⟨a0, ha0, hay0⟩ := U_nonempty hU hy
      have s0 := (h1 a0 ha0).choose_spec
      set x := (h1 a0 ha0).choose with hx
      have e0 : e x = y := by rw [← hay0]; simp only [h, dif_pos (h1 a0 ha0)]; rfl
      have h2 : {a | k a = canon e x a} ∈ U := by
        refine hU.up _ hy _ ?_
        rintro a ⟨ha, hay⟩
        have s := (h1 a ha).choose_spec
        have e1 : e (h1 a ha).choose = y := by rw [← hay]; simp only [h, dif_pos (h1 a ha)]
        have : (h1 a ha).choose = x := he (s.1.trans_le hc) (s0.1.trans_le hc) (e1.trans e0.symm)
        rw [this] at s
        exact s.2.2.symm
      rw [val_congr hU hk.1 (hFn x (s0.1.le.trans hc)) h2, ih x s0.1 (s0.1.le.trans hc)]
      exact Ordinal.lift_lt.2 s0.1
    · refine le_of_forall_lt fun r hr => ?_
      obtain ⟨x, rfl⟩ := Ordinal.mem_range_lift_of_le hr.le
      have hx : x < c := Ordinal.lift_lt.1 hr
      rw [← ih x hx (hx.le.trans hc)]
      refine val_lt hU ⟨hFn x (hx.le.trans hc), hFn c hc, hU.up _ (hU.tail _ (heg x (hx.trans_le hc))) _ ?_⟩
      intro a ha
      have := otp_lt (bd c a) (x := x) ⟨hx, ha⟩
      rwa [cut c a x hx] at this

end

theorem main :
    ∀ (d : Or) (o : Or → Or) (U : Or → Or → Set (Set Or)), (∀ g < d, ∀ b < o g, IsNormal g (U g b)) →
      Coherent d o U (fun _ => Set.univ) (fun _ => Set.univ) →
      ∀ W : Set ZFSet.{0}, InnerModel W d o →
        (∀ g < d, ∀ b < o g, ∃ e, FnIn W b e ∧ Set.InjOn e (Set.Iio b) ∧ ∀ x < b, e x < g) →
        Coherent d o U (fun g => {f | FnIn W g f}) fun g => {X | SetIn W g X} := by
  intro d o U hN hC W hW hs g hg b hb
  have hU := hN g hg b hb
  obtain ⟨c1, c2⟩ := hC g hg b hb
  have can : ∀ b' < b, ∃ f, FnIn W g f ∧ val (U g b) {f | FnIn W g f} f = Ordinal.lift.{1} b' ∧
      val (U g b) Set.univ f = Ordinal.lift.{1} b' := by
    intro b' hb'
    obtain ⟨e, h1, h2, h3⟩ := hs g hg b' (hb'.trans hb)
    exact ⟨canon e b', hW.recursion g hg b' e h1 h2 h3 b' le_rfl,
      val_canon hU h2 h3 (fun c hc => hW.recursion g hg b' e h1 h2 h3 c hc) b' le_rfl,
      val_canon hU h2 h3 (fun c _ => Set.mem_univ _) b' le_rfl⟩
  refine ⟨le_antisymm ((val_mono hU o).trans c1.le) (le_of_forall_lt fun r hr => ?_), fun b' hb' => ?_⟩
  · obtain ⟨x, rfl⟩ := Ordinal.mem_range_lift_of_le hr.le
    obtain ⟨f, f1, f2, f3⟩ := can x (Ordinal.lift_lt.1 hr)
    rw [← f2]
    exact val_lt hU ⟨f1, hW.order g hg, lt_of_val hU (by rw [f3, c1]; exact hr)⟩
  · obtain ⟨f, f1, f2, f3⟩ := can b' hb'
    obtain ⟨k, _, k1, k2⟩ := c2 b' hb'
    have hk := eq_of_val hU (k1.trans f3.symm)
    refine ⟨f, f1, f2, fun X _ => (k2 X trivial).trans ⟨fun h => ?_, fun h => ?_⟩⟩
    · refine hU.up _ (hU.inter _ h _ hk) _ ?_
      rintro a ⟨h1, h2⟩
      have h2 : k a = f a := h2
      change X ∩ Set.Iio a ∈ U a (f a)
      rw [← h2]; exact h1
    · refine hU.up _ (hU.inter _ h _ hk) _ ?_
      rintro a ⟨h1, h2⟩
      have h2 : k a = f a := h2
      change X ∩ Set.Iio a ∈ U a (k a)
      rw [h2]; exact h1

end OMA.P_mo_392085

theorem OMA.solution : type_of% @OMA.S_mo_392085.main := by
  exact OMA.P_mo_392085.main
