import OMAStatements.S_mo_495983

open OMA.S_mo_495983 ZFSet Ordinal

namespace P495983

universe u

section collection
variable {M : Type u} {E : M → M → Prop}

def ren (ρ : ℕ → ℕ) : D0 → D0
  | .mem i j => .mem (ρ i) (ρ j)
  | .eq i j => .eq (ρ i) (ρ j)
  | .neg φ => .neg (ren ρ φ)
  | .and φ ψ => .and (ren ρ φ) (ren ρ ψ)
  | .all i j φ => .all (ρ i) (ρ j) (ren ρ φ)

theorem sat_ren (ρ : ℕ → ℕ) (hρ : Function.Injective ρ) (φ : D0) :
    ∀ v : ℕ → M, (ren ρ φ).sat E v ↔ φ.sat E (v ∘ ρ) := by
  induction φ with
  | mem i j => intro v; rfl
  | eq i j => intro v; rfl
  | neg φ ih => intro v; exact not_congr (ih v)
  | and φ ψ ih1 ih2 => intro v; exact and_congr (ih1 v) (ih2 v)
  | all i j φ ih =>
    intro v
    refine forall_congr' fun x => imp_congr Iff.rfl ?_
    rw [ih, Function.update_comp_eq_of_injective _ hρ]

/-- Bounded existential quantifier. -/
def ex (i j : ℕ) (φ : D0) : D0 := .neg (.all i j (.neg φ))

theorem sat_ex (i j : ℕ) (φ : D0) (v : ℕ → M) :
    (ex i j φ).sat E v ↔ ∃ x, E x (v j) ∧ φ.sat E (Function.update v i x) := by
  simp [ex, D0.sat]

def shift (v : ℕ → M) : ℕ → M
  | 0 => v 0
  | n + 1 => v n

def r1 : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + 2

def r2 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => n + 3

theorem r1_inj : Function.Injective r1 := by
  intro a b h
  rcases a with _ | a <;> rcases b with _ | b <;> simp [r1] at h ⊢ <;> omega

theorem r2_inj : Function.Injective r2 := by
  intro a b h
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [r2] at h ⊢ <;> omega

theorem val1 (v : ℕ → M) (x w y z : M) :
    (Function.update (Function.update (Function.update (Function.update (shift v) 0 x) 1 w) 2 y) 3 z)
      ∘ r1 = Function.update (Function.update (Function.update v 0 x) 1 y) 2 z := by
  funext n
  rcases n with _ | _ | _ | n <;> simp [Function.update, r1, shift]

theorem val2 (v : ℕ → M) (x y z : M) :
    (Function.update (Function.update (Function.update (shift v) 0 x) 1 y) 2 z) ∘ r2 =
      Function.update (Function.update v 0 x) 1 y := by
  funext n
  rcases n with _ | _ | n <;> simp [Function.update, r2, shift]

theorem coll_iff (hp : Pairing E) (hu : OMA.S_mo_495983.Union E) :
    D0Collection E ↔ S1Collection E := by
  constructor
  · intro H φ v a h
    have key : ∀ x w, (ex 2 1 (ex 3 1 (ren r1 φ))).sat E
        (Function.update (Function.update (shift v) 0 x) 1 w) ↔
        ∃ y, E y w ∧ ∃ z, E z w ∧ φ.sat E
          (Function.update (Function.update (Function.update v 0 x) 1 y) 2 z) := by
      intro x w
      simp only [sat_ex, sat_ren r1 r1_inj, val1]
      simp [Function.update]
    obtain ⟨b, hb⟩ := H (ex 2 1 (ex 3 1 (ren r1 φ))) (shift v) a (by
      intro x hx
      obtain ⟨y, z, hyz⟩ := h x hx
      obtain ⟨w, hw⟩ := hp y z
      exact ⟨w, (key x w).2 ⟨y, (hw y).2 (Or.inl rfl), z, (hw z).2 (Or.inr rfl), hyz⟩⟩)
    obtain ⟨c, hc⟩ := hu b
    refine ⟨c, fun x hx => ?_⟩
    obtain ⟨w, hwb, hw⟩ := hb x hx
    obtain ⟨y, hy, z, -, hyz⟩ := (key x w).1 hw
    exact ⟨y, (hc y).2 ⟨w, hwb, hy⟩, z, hyz⟩
  · intro H φ v a h
    have key : ∀ x y z, (ren r2 φ).sat E
        (Function.update (Function.update (Function.update (shift v) 0 x) 1 y) 2 z) ↔
        φ.sat E (Function.update (Function.update v 0 x) 1 y) := by
      intro x y z
      rw [sat_ren r2 r2_inj, val2]
    obtain ⟨b, hb⟩ := H (ren r2 φ) (shift v) a (by
      intro x hx
      obtain ⟨y, hy⟩ := h x hx
      exact ⟨y, y, (key x y y).2 hy⟩)
    refine ⟨b, fun x hx => ?_⟩
    obtain ⟨y, hy, z, hz⟩ := hb x hx
    exact ⟨y, hy, (key x y z).1 hz⟩

end collection

section model

theorem lim : Order.IsSuccLimit (ω + ω) := isSuccLimit_add ω isSuccLimit_omega0

theorem om_lt : ω < ω + ω := lt_add_of_pos_right ω omega0_pos

theorem mem_H {x y : ZFSet.{0}} (h : x ∈ y) (hy : y.rank < ω + ω) : x.rank < ω + ω :=
  (rank_lt_of_mem h).trans hy

theorem h_ext : Extensionality H.E := by
  intro a b h
  apply Subtype.ext
  ext x
  constructor
  · intro hx; exact (h ⟨x, mem_H hx a.2⟩).1 hx
  · intro hx; exact (h ⟨x, mem_H hx b.2⟩).2 hx

theorem h_pair : Pairing H.E := by
  intro a b
  refine ⟨⟨{a.1, b.1}, ?_⟩, fun x => ?_⟩
  · rw [rank_pair]
    exact max_lt (lim.succ_lt a.2) (lim.succ_lt b.2)
  · exact mem_pair.trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

theorem h_union : OMA.S_mo_495983.Union H.E := by
  intro a
  refine ⟨⟨⋃₀ a.1, (rank_sUnion_le _).trans_lt a.2⟩, fun x => ?_⟩
  refine mem_sUnion.trans ⟨?_, ?_⟩
  · rintro ⟨z, hz, hx⟩
    exact ⟨⟨z, mem_H hz a.2⟩, hz, hx⟩
  · rintro ⟨z, hz, hx⟩
    exact ⟨z.1, hz, hx⟩

theorem h_pow : PowerSet H.E := by
  intro a
  refine ⟨⟨powerset a.1, ?_⟩, fun x => ?_⟩
  · rw [rank_powerset]; exact lim.succ_lt a.2
  · refine mem_powerset.trans ⟨fun h z hz => h hz, fun h z hz => ?_⟩
    exact h ⟨z, mem_H hz x.2⟩ hz

theorem h_sep : FullSeparation H.E := by
  intro P a
  let Q : ZFSet.{0} → Prop := fun x => ∃ h : x.rank < ω + ω, P ⟨x, h⟩
  refine ⟨⟨ZFSet.sep Q a.1, (rank_mono sep_subset).trans_lt a.2⟩, fun x => ?_⟩
  refine (mem_sep (p := Q) (x := a.1) (y := x.1)).trans (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨x.2, h⟩

theorem h_found : FullFoundation H.E := by
  intro P h x
  obtain ⟨x, hx⟩ := x
  induction x using ZFSet.inductionOn with
  | h x ih => exact h _ fun y hy => ih y.1 hy y.2

/-- The set of hereditarily finite sets as an element of H. -/
noncomputable def W : H := ⟨V_ ω, by rw [rank_vonNeumann]; exact om_lt⟩

theorem h_inf : Infinity H.E := by
  refine ⟨W, ⟨⟨∅, by rw [rank_empty]; exact omega0_pos.trans om_lt⟩, ?_, ?_⟩, ?_⟩
  · exact mem_vonNeumann.2 (by rw [rank_empty]; exact omega0_pos)
  · intro x hx; exact notMem_empty _ hx
  · intro x hx
    have hr : x.1.rank < ω := mem_vonNeumann.1 hx
    have hs : (insert x.1 x.1).rank < ω := by
      rw [rank_insert]
      exact max_lt (isSuccLimit_omega0.succ_lt hr) hr
    refine ⟨⟨insert x.1 x.1, hs.trans om_lt⟩, mem_vonNeumann.2 hs, fun z => ?_⟩
    refine mem_insert_iff.trans ⟨?_, ?_⟩
    · rintro (h | h)
      · exact Or.inr (Subtype.ext h)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (congrArg Subtype.val h)

/-- The formula: some e in Y contains x, and every e in Y contains p and, for each z in e that lies in p
and each z' in z, has an element of Y containing z' as an element.  The variables are x = 0, Y = 1, p = 2. -/
def chi : D0 :=
  .and (ex 3 1 (.mem 0 3)) (.all 3 1 (.and (.mem 2 3) (.all 4 3 (.neg (.and (.mem 4 2)
    (.neg (.all 5 4 (ex 6 3 (.and (.mem 6 1) (.mem 5 6))))))))))

theorem sat_chi (v : ℕ → H) (x Y : H) :
    chi.sat H.E (Function.update (Function.update v 0 x) 1 Y) ↔
      (∃ e, H.E e Y ∧ H.E x e) ∧ ∀ e, H.E e Y → H.E (v 2) e ∧ ∀ z, H.E z e → H.E z (v 2) →
        ∀ z', H.E z' z → ∃ e', H.E e' e ∧ H.E e' Y ∧ H.E z' e' := by
  simp [chi, D0.sat, sat_ex, Function.update]

/-- The recursion g(x) = {x, V_ω} ∪ {g(y) : y ∈ x}. -/
noncomputable def g : ZFSet.{0} → ZFSet.{0} :=
  mem_wf.fix fun x ih => insert x (insert (V_ ω) (range fun y : Shrink.{0} {y // y ∈ x} =>
    ih ((equivShrink _).symm y).1 ((equivShrink _).symm y).2))

theorem g_eq (x : ZFSet.{0}) : g x = insert x (insert (V_ ω)
    (range fun y : Shrink.{0} {y // y ∈ x} => g ((equivShrink _).symm y).1)) := by
  rw [g, mem_wf.fix_eq]

theorem mem_g {x z : ZFSet.{0}} : z ∈ g x ↔ z = x ∨ z = V_ ω ∨ ∃ y ∈ x, z = g y := by
  rw [g_eq, mem_insert_iff, mem_insert_iff, mem_range]
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨i, rfl⟩
    exact ⟨_, ((equivShrink _).symm i).2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨equivShrink _ ⟨y, hy⟩, by simp⟩

theorem rank_g (x : ZFSet.{0}) (hx : x.rank < ω) : (g x).rank ≤ ω + 1 + x.rank := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    rw [rank_le_iff]
    intro y hy
    have h1 : ω < ω + 1 + x.rank :=
      (lt_add_of_pos_right ω one_pos).trans_le le_self_add
    rcases mem_g.1 hy with rfl | rfl | ⟨z, hz, rfl⟩
    · exact hx.trans h1
    · rwa [rank_vonNeumann]
    · have hr := rank_lt_of_mem hz
      exact (ih z hz (hr.trans hx)).trans_lt (by gcongr)

theorem om_lt_g (x : ZFSet.{0}) : ω < (g x).rank := by
  have := rank_lt_of_mem (mem_g.2 (Or.inr (Or.inl rfl)) : V_ ω ∈ g x)
  rwa [rank_vonNeumann] at this

/-- The image of a set under g. -/
noncomputable def img (a : ZFSet.{0}) : ZFSet.{0} :=
  range fun y : Shrink.{0} {y // y ∈ a} => g ((equivShrink _).symm y).1

theorem mem_img {a z : ZFSet.{0}} : z ∈ img a ↔ ∃ y ∈ a, z = g y := by
  rw [img, mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ((equivShrink _).symm i).2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨equivShrink _ ⟨y, hy⟩, by simp⟩

/-- The witness attached to x. -/
noncomputable def wit (x : ZFSet.{0}) : ZFSet.{0} := img (V_ (x.rank + 1))

theorem mem_wit {x z : ZFSet.{0}} : z ∈ wit x ↔ ∃ y, y.rank ≤ x.rank ∧ z = g y := by
  rw [wit, mem_img]
  simp only [mem_vonNeumann, Order.lt_add_one_iff]

theorem rank_wit (x : ZFSet.{0}) (hx : x.rank < ω) : (wit x).rank < ω + ω := by
  have h : (wit x).rank ≤ ω + (1 + x.rank + 1) := by
    rw [rank_le_iff]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_wit.1 hz
    refine (rank_g y (hy.trans_lt hx)).trans_lt ?_
    rw [← add_assoc, ← add_assoc, Order.lt_add_one_iff]
    gcongr
  refine h.trans_lt ?_
  gcongr
  obtain ⟨n, hn⟩ := lt_omega0.1 hx
  rw [hn]
  exact_mod_cast natCast_lt_omega0 (1 + n + 1)

theorem lower {Y : H} (hY : ∀ e, H.E e Y → H.E W e ∧ ∀ z, H.E z e → H.E z W →
      ∀ z', H.E z' z → ∃ e', H.E e' e ∧ H.E e' Y ∧ H.E z' e') (z : ZFSet.{0}) :
    ∀ e : H, H.E e Y → z ∈ e.1 → z.rank < ω → ω + z.rank ≤ e.1.rank := by
  induction z using ZFSet.inductionOn with
  | h z ih =>
    intro e he hz hr
    by_contra hlt
    rw [not_le] at hlt
    have h0 : ω ≤ e.1.rank := by
      have := rank_lt_of_mem (hY e he).1
      rw [W, rank_vonNeumann] at this
      exact this.le
    obtain ⟨β, hβ⟩ := exists_add_of_le h0
    rw [hβ] at hlt
    have hb : β < z.rank := lt_of_add_lt_add_left hlt
    obtain ⟨z', hz', hz'r⟩ := lt_rank_iff.1 hb
    have hzH : z.rank < ω + ω := hr.trans om_lt
    obtain ⟨e', he', he'Y, hze⟩ := (hY e he).2 ⟨z, hzH⟩ hz (mem_vonNeumann.2 hr)
      ⟨z', mem_H hz' hzH⟩ hz'
    have h1 := ih z' hz' e' he'Y hze ((rank_lt_of_mem hz').trans hr)
    have h2 := rank_lt_of_mem he'
    rw [hβ] at h2
    have h3 : ω + β ≤ ω + z'.rank := by gcongr
    exact absurd (h3.trans h1) (not_le.2 h2)

theorem no_coll : ¬ D0Collection H.E := by
  intro H0
  obtain ⟨b, hb⟩ := H0 chi (fun _ => W) W (by
    intro x hx
    have hr : x.1.rank < ω := mem_vonNeumann.1 hx
    refine ⟨⟨wit x.1, rank_wit _ hr⟩, ?_⟩
    refine (sat_chi _ _ _).2 ?_
    refine ⟨⟨⟨g x.1, mem_H (mem_wit.2 ⟨_, le_rfl, rfl⟩) (rank_wit _ hr)⟩,
      mem_wit.2 ⟨_, le_rfl, rfl⟩, mem_g.2 (Or.inl rfl)⟩, ?_⟩
    rintro ⟨e, heH⟩ he
    obtain ⟨y, hy, rfl⟩ := mem_wit.1 he
    refine ⟨mem_g.2 (Or.inr (Or.inl rfl)), ?_⟩
    rintro ⟨z, hzH⟩ hz hzW z' hz'
    have hzr : z.rank < ω := mem_vonNeumann.1 hzW
    rcases mem_g.1 hz with h | h | ⟨t, -, h⟩
    · change z = y at h
      subst h
      have hin : g z'.1 ∈ g z := mem_g.2 (Or.inr (Or.inr ⟨z'.1, hz', rfl⟩))
      exact ⟨⟨g z'.1, mem_H hin heH⟩, hin,
        mem_wit.2 ⟨_, (rank_lt_of_mem hz').le.trans hy, rfl⟩, mem_g.2 (Or.inl rfl)⟩
    · change z = _ at h
      rw [h, rank_vonNeumann] at hzr
      exact absurd hzr (lt_irrefl _)
    · change z = _ at h
      rw [h] at hzr
      exact absurd hzr (not_lt.2 (om_lt_g t).le))
  have main : ∀ x : H, H.E x W → ω + x.1.rank < b.1.rank := by
    intro x hx
    obtain ⟨Y, hYb, hY⟩ := hb x hx
    obtain ⟨⟨e, heY, hxe⟩, h2⟩ := (sat_chi _ _ _).1 hY
    exact ((lower h2 x.1 e heY hxe (mem_vonNeumann.1 hx)).trans_lt (rank_lt_of_mem heY)).trans
      (rank_lt_of_mem hYb)
  have h0 : ω ≤ b.1.rank := by
    have := main ⟨∅, by rw [rank_empty]; exact omega0_pos.trans om_lt⟩
      (mem_vonNeumann.2 (by rw [rank_empty]; exact omega0_pos))
    exact le_self_add.trans this.le
  obtain ⟨β, hβ⟩ := exists_add_of_le h0
  have hb2 := b.2
  rw [hβ] at hb2
  have hβω : β < ω := lt_of_add_lt_add_left hb2
  have := main ⟨V_ β, by rw [rank_vonNeumann]; exact hβω.trans om_lt⟩
    (mem_vonNeumann.2 (by rw [rank_vonNeumann]; exact hβω))
  rw [hβ, rank_vonNeumann] at this
  exact lt_irrefl _ this

end model

end P495983

open P495983 in
theorem OMA.solution : type_of% @OMA.S_mo_495983.main := by
  refine ⟨fun M E hp hu => coll_iff hp hu,
    ⟨h_ext, h_pair, h_union, h_inf, h_pow, h_sep, h_found⟩, no_coll, ?_⟩
  rw [← coll_iff h_pair h_union]
  exact no_coll
