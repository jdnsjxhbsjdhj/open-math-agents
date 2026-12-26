import OMAStatements.S_mo_353428

/-!
Source: https://mathoverflow.net/questions/353428
Credit: @Kay0k1

The axioms proposed in the post force full class Separation and class Replacement on the well-founded sets.
-/

open OMA.S_mo_353428 in
theorem OMA.solution : type_of% @OMA.S_mo_353428.main := by
  intro C m ext hEmpty hPair hSlice hPow hUnion hAdj hTag hGraph hImage hFibre hFibres hGraph2 size
  have wfOf : ∀ z, (∀ a, m a z → WF m a) → WF m z := by
    rintro z h ⟨d, ⟨w, hwz, hwd⟩, hd⟩
    obtain ⟨n, hnd, hnw⟩ := hd w hwd
    exact h w hwz ⟨d, ⟨n, hnw, hnd⟩, hd⟩
  have wfEl : ∀ x, WF m x → ∀ a, m a x → WF m a := by
    rintro x hx a hax ⟨d, ⟨w, hwa, hwd⟩, hd⟩
    obtain ⟨e, he⟩ := hAdj d a
    have hae : m a e := (he a).2 ⟨⟨x, hax⟩, Or.inr rfl⟩
    refine hx ⟨e, ⟨a, hax, hae⟩, fun u hu => ?_⟩
    rcases ((he u).1 hu).2 with hud | rfl
    · obtain ⟨n, hnd, hnu⟩ := hd u hud
      exact ⟨n, (he n).2 ⟨⟨u, hnu⟩, Or.inl hnd⟩, hnu⟩
    · exact ⟨w, (he w).2 ⟨⟨u, hwa⟩, Or.inl hwd⟩, hwa⟩
  have mkPair : ∀ a b, IsSet m a → IsSet m b → ∃ q, IsSet m q ∧ Pair m q a b := by
    intro a b ha hb
    obtain ⟨s, hs, hs'⟩ := hPair a a ha ha
    obtain ⟨t, ht, ht'⟩ := hPair a b ha hb
    obtain ⟨q, hq, hq'⟩ := hPair s t hs ht
    refine ⟨q, hq, fun w => ?_⟩
    rw [hq' w]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl hs'
      · exact Or.inr ht'
    · rintro (h | h)
      · exact Or.inl (ext _ _ fun z => (h z).trans (hs' z).symm)
      · exact Or.inr (ext _ _ fun z => (h z).trans (ht' z).symm)
  have pairInj : ∀ q a b c d, IsSet m a → IsSet m b → IsSet m c → IsSet m d →
      Pair m q a b → Pair m q c d → a = c ∧ b = d := by
    intro q a b c d ha hb hc hd h1 h2
    obtain ⟨sa, _, hsa⟩ := hPair a a ha ha
    obtain ⟨sab, _, hsab⟩ := hPair a b ha hb
    obtain ⟨sc, _, hsc⟩ := hPair c c hc hc
    obtain ⟨scd, _, hscd⟩ := hPair c d hc hd
    have hac : a = c := by
      have hq : m sa q := (h1 sa).2 (Or.inl hsa)
      rcases (h2 sa).1 hq with h | h
      · have : c ∈ {w | m w sa} := (h c).2 (Or.inl rfl)
        rcases (hsa c).1 this with e | e <;> exact e.symm
      · have : c ∈ {w | m w sa} := (h c).2 (Or.inl rfl)
        rcases (hsa c).1 this with e | e <;> exact e.symm
    subst hac
    refine ⟨rfl, ?_⟩
    have key : ∀ u v su suv, Upair m su a a → Upair m suv a u → Pair m q a u →
        Pair m q a v → Upair m su a a → m v suv → v = a ∨ v = u :=
      fun u v su suv _ h _ _ _ hv => (h v).1 hv
    have hbd : b = a ∨ b = d := by
      have hq : m sab q := (h1 sab).2 (Or.inr hsab)
      have hb' : m b sab := (hsab b).2 (Or.inr rfl)
      rcases (h2 sab).1 hq with h | h
      · rcases (h b).1 hb' with e | e <;> exact Or.inl e
      · exact (h b).1 hb'
    have hdb : d = a ∨ d = b := by
      have hq : m scd q := (h2 scd).2 (Or.inr hscd)
      have hd' : m d scd := (hscd d).2 (Or.inr rfl)
      rcases (h1 scd).1 hq with h | h
      · rcases (h d).1 hd' with e | e <;> exact Or.inl e
      · exact (h d).1 hd'
    rcases hbd with h | h
    · rcases hdb with h' | h'
      · rw [h, h']
      · exact h'.symm
    · exact h
  have wfPair : ∀ a b p, IsSet m a → WF m a → IsSet m b → WF m b → Upair m p a b → WF m p := by
    intro a b p _ ha _ hb hp
    refine wfOf p fun w hw => ?_
    rcases (hp w).1 hw with rfl | rfl
    · exact ha
    · exact hb
  have wfKPair : ∀ a b q, IsSet m a → WF m a → IsSet m b → WF m b → Pair m q a b → WF m q := by
    intro a b q ha wa hb wb hq
    refine wfOf q fun w hw => ?_
    rcases (hq w).1 hw with h | h
    · exact wfPair a a w ha wa ha wa h
    · exact wfPair a b w ha wa hb wb h
  have sep : ∀ x, IsSet m x → WF m x → ∀ z, (∀ w, m w z → m w x) → IsSet m z ∧ WF m z := by
    intro x hx wx z hz
    have wz : WF m z := wfOf z fun a ha => wfEl x wx a (hz a ha)
    refine ⟨?_, wz⟩
    obtain ⟨o, ho, hoe⟩ := hEmpty
    have wo : WF m o := wfOf o fun a ha => absurd ha (hoe a)
    obtain ⟨i, hi, hie⟩ := hPair o o ho ho
    have wi : WF m i := wfPair o o i ho wo ho wo hie
    have hoi : o ≠ i := by
      intro h
      exact hoe o (h ▸ (hie o).2 (Or.inl rfl))
    have elSet : ∀ a, m a x → IsSet m a := fun a ha => ⟨x, ha⟩
    obtain ⟨T, hT⟩ := hTag x z o i
    have tagged : ∀ a, m a x → ∃ t q, IsSet m t ∧ Pair m q a t ∧ m q T := by
      intro a ha
      by_cases haz : m a z
      · obtain ⟨q, hq, hq'⟩ := mkPair a o (elSet a ha) ho
        exact ⟨o, q, ho, hq', (hT q).2 ⟨hq, a, Or.inl ⟨haz, hq'⟩⟩⟩
      · obtain ⟨q, hq, hq'⟩ := mkPair a i (elSet a ha) hi
        exact ⟨i, q, hi, hq', (hT q).2 ⟨hq, a, Or.inr ⟨ha, haz, hq'⟩⟩⟩
    have shape : ∀ q, m q T → ∃ a t, m a x ∧ IsSet m t ∧ WF m t ∧ Pair m q a t ∧
        (t = o → m a z) ∧ (t = i → ¬ m a z) := by
      intro q hq
      obtain ⟨_, a, h | h⟩ := (hT q).1 hq
      · exact ⟨a, o, hz a h.1, ho, wo, h.2, fun _ => h.1, fun e => absurd e hoi⟩
      · exact ⟨a, i, h.1, hi, wi, h.2.2, fun e => absurd e.symm hoi, fun _ => h.2.1⟩
    have wT : WF m T := by
      refine wfOf T fun q hq => ?_
      obtain ⟨a, t, ha, ht, wt, hp, _⟩ := shape q hq
      exact wfKPair a t q (elSet a ha) (wfEl x wx a ha) ht wt hp
    obtain ⟨G, hG⟩ := hGraph x T
    have gRel : ∀ a q, IsSet m a → IsSet m q → Rel m G a q →
        m a x ∧ m q T ∧ ∃ t, IsSet m t ∧ Pair m q a t := by
      rintro a q sa sq ⟨p, hp, hpair⟩
      obtain ⟨_, c, d, hc, hd, ht, hpcd⟩ := (hG p).1 hp
      obtain ⟨h1, h2⟩ := pairInj p a q c d sa sq (elSet c hc) ⟨T, hd⟩ hpair hpcd
      rw [h1, h2]
      exact ⟨hc, hd, ht⟩
    have mkRel : ∀ a q, m a x → m q T → (∃ t, IsSet m t ∧ Pair m q a t) → Rel m G a q := by
      intro a q ha hq ht
      obtain ⟨p, sp, hp⟩ := mkPair a q (elSet a ha) ⟨T, hq⟩
      exact ⟨p, (hG p).2 ⟨sp, a, q, ha, hq, ht, hp⟩, hp⟩
    have same : ∀ q c a t, m q T → IsSet m c → IsSet m t → Pair m q c t → m a x →
        (∃ s, IsSet m s ∧ Pair m q a s) → a = c := by
      rintro q c a t _ sc st h ha ⟨s, ss, h'⟩
      exact (pairInj q a s c t (elSet a ha) ss sc st h' h).1
    have bij : Bij m G x T := by
      constructor
      · intro a ha
        obtain ⟨t, q, st, hp, hq⟩ := tagged a ha
        refine ⟨q, hq, mkRel a q ha hq ⟨t, st, hp⟩, fun c hc hr => ?_⟩
        obtain ⟨_, _, t', st', hp'⟩ := gRel a c (elSet a ha) ⟨T, hc⟩ hr
        obtain ⟨b, u, hb, su, _, hbu, hu1, hu2⟩ := shape c hc
        have hab : a = b := (pairInj c a t' b u (elSet a ha) st' (elSet b hb) su hp' hbu).1
        rw [← hab] at hbu
        by_cases haz : m a z
        · have eu : u = o := by
            obtain ⟨_, e, h | h⟩ := (hT c).1 hc
            · exact (pairInj c a u e o (elSet a ha) su (elSet e (hz e h.1)) ho hbu h.2).2
            · have := pairInj c a u e i (elSet a ha) su (elSet e h.1) hi hbu h.2.2
              exact absurd (this.1 ▸ haz) h.2.1
          have et : t = o := by
            obtain ⟨_, e, h | h⟩ := (hT q).1 hq
            · exact (pairInj q a t e o (elSet a ha) st (elSet e (hz e h.1)) ho hp h.2).2
            · have := pairInj q a t e i (elSet a ha) st (elSet e h.1) hi hp h.2.2
              exact absurd (this.1 ▸ haz) h.2.1
          apply ext
          intro w
          rw [hbu w, hp w, eu, et]
        · have eu : u = i := by
            obtain ⟨_, e, h | h⟩ := (hT c).1 hc
            · have := pairInj c a u e o (elSet a ha) su (elSet e (hz e h.1)) ho hbu h.2
              exact absurd (this.1.symm ▸ h.1) haz
            · exact (pairInj c a u e i (elSet a ha) su (elSet e h.1) hi hbu h.2.2).2
          have et : t = i := by
            obtain ⟨_, e, h | h⟩ := (hT q).1 hq
            · have := pairInj q a t e o (elSet a ha) st (elSet e (hz e h.1)) ho hp h.2
              exact absurd (this.1.symm ▸ h.1) haz
            · exact (pairInj q a t e i (elSet a ha) st (elSet e h.1) hi hp h.2.2).2
          apply ext
          intro w
          rw [hbu w, hp w, eu, et]
      · intro q hq
        obtain ⟨a, t, ha, st, _, hp, _⟩ := shape q hq
        refine ⟨a, ha, mkRel a q ha hq ⟨t, st, hp⟩, fun c hc hr => ?_⟩
        obtain ⟨_, _, ht⟩ := gRel c q (elSet c hc) ⟨T, hq⟩ hr
        exact same q a c t hq (elSet a ha) st hp hc ht
    have sT : IsSet m T := size x T G wx wT hx bij
    obtain ⟨s, ss, hs⟩ := hSlice T o sT ho
    have : z = s := by
      apply ext
      intro a
      rw [hs a]
      constructor
      · intro haz
        have ha := hz a haz
        obtain ⟨q, sq, hq⟩ := mkPair a o (elSet a ha) ho
        exact ⟨elSet a ha, q, (hT q).2 ⟨sq, a, Or.inl ⟨haz, hq⟩⟩, hq⟩
      · rintro ⟨sa, q, hq, hp⟩
        obtain ⟨c, t, hc, st, _, hct, hto, _⟩ := shape q hq
        obtain ⟨h1, h2⟩ := pairInj q a o c t sa ho (elSet c hc) st hp hct
        exact h1 ▸ hto h2.symm
    exact this ▸ ss
  have pow : ∀ x, IsSet m x → WF m x →
      ∃ P, IsSet m P ∧ WF m P ∧ ∀ y, m y P ↔ ∀ w, m w y → m w x := by
    intro x hx wx
    obtain ⟨P, sP, hP⟩ := hPow x hx
    have h : ∀ y, m y P ↔ ∀ w, m w y → m w x := fun y =>
      ⟨fun hy => ((hP y).1 hy).2, fun hy => (hP y).2 ⟨(sep x hx wx y hy).1, hy⟩⟩
    exact ⟨P, sP, wfOf P fun y hy => (sep x hx wx y ((h y).1 hy)).2, h⟩
  refine ⟨sep, ?_, pow, ?_, ?_, wfEl, ?_⟩
  · intro x F hx wx fn
    obtain ⟨Y, hY⟩ := hImage x F
    have elSet : ∀ a, m a x → IsSet m a := fun a ha => ⟨x, ha⟩
    have wY : WF m Y := by
      refine wfOf Y fun b hb => ?_
      obtain ⟨sb, a, ha, hr⟩ := (hY b).1 hb
      obtain ⟨c, _, wc, _, un⟩ := fn a ha
      exact un b sb hr ▸ wc
    have fib : ∀ b, ∃ s, IsSet m s ∧ ∀ a, m a s ↔ m a x ∧ Rel m F a b := by
      intro b
      obtain ⟨s, hs⟩ := hFibre x F b
      have h : ∀ a, m a s ↔ m a x ∧ Rel m F a b := fun a =>
        ⟨fun h => ((hs a).1 h).2, fun h => (hs a).2 ⟨elSet a h.1, h⟩⟩
      exact ⟨s, (sep x hx wx s fun a ha => ((h a).1 ha).1).1, h⟩
    obtain ⟨Q, hQ⟩ := hFibres x F Y
    obtain ⟨P, sP, wP, hP⟩ := pow x hx wx
    have QP : ∀ s, m s Q → m s P := by
      intro s hs
      obtain ⟨_, b, _, h⟩ := (hQ s).1 hs
      exact (hP s).2 fun a ha => ((h a).1 ha).1
    obtain ⟨sQ, wQ⟩ := sep P sP wP Q QP
    obtain ⟨H, hH⟩ := hGraph2 x F Q Y
    have hRel : ∀ s b, IsSet m s → IsSet m b → Rel m H s b →
        m s Q ∧ m b Y ∧ ∀ a, m a s ↔ m a x ∧ Rel m F a b := by
      rintro s b ss sb ⟨p, hp, hpair⟩
      obtain ⟨_, s', b', hs', hb', h, hp'⟩ := (hH p).1 hp
      obtain ⟨h1, h2⟩ := pairInj p s b s' b' ss sb ⟨Q, hs'⟩ ⟨Y, hb'⟩ hpair hp'
      rw [h1, h2]
      exact ⟨hs', hb', h⟩
    have mkRel : ∀ s b, m s Q → m b Y → (∀ a, m a s ↔ m a x ∧ Rel m F a b) → Rel m H s b := by
      intro s b hs hb h
      obtain ⟨p, sp, hp⟩ := mkPair s b ⟨Q, hs⟩ ⟨Y, hb⟩
      exact ⟨p, (hH p).2 ⟨sp, s, b, hs, hb, h, hp⟩, hp⟩
    have bij : Bij m H Q Y := by
      constructor
      · intro s hs
        obtain ⟨ss, b, hb, h⟩ := (hQ s).1 hs
        refine ⟨b, hb, mkRel s b hs hb h, fun c hc hr => ?_⟩
        obtain ⟨_, _, h'⟩ := hRel s c ss ⟨Y, hc⟩ hr
        obtain ⟨sb, a, ha, hab⟩ := (hY b).1 hb
        have hac := ((h' a).1 ((h a).2 ⟨ha, hab⟩)).2
        obtain ⟨d, _, _, _, un⟩ := fn a ha
        exact (un c ⟨Y, hc⟩ hac).trans (un b sb hab).symm
      · intro b hb
        obtain ⟨s, ss, h⟩ := fib b
        have hs : m s Q := (hQ s).2 ⟨ss, b, hb, h⟩
        refine ⟨s, hs, mkRel s b hs hb h, fun c hc hr => ?_⟩
        obtain ⟨_, _, h'⟩ := hRel c b ⟨Q, hc⟩ ⟨Y, hb⟩ hr
        exact ext _ _ fun a => (h' a).trans (h a).symm
    exact ⟨Y, size Q Y H wQ wY sQ bij, wY, hY⟩
  · intro x hx wx
    obtain ⟨u, su, hu⟩ := hUnion x hx
    refine ⟨u, su, wfOf u fun w hw => ?_, hu⟩
    obtain ⟨y, hy, hwy⟩ := (hu w).1 hw
    exact wfEl y (wfEl x wx y hy) w hwy
  · intro a b ha wa hb wb
    obtain ⟨p, sp, hp⟩ := hPair a b ha hb
    exact ⟨p, sp, wfPair a b p ha wa hb wb hp, hp⟩
  · rintro x wx ⟨a, ha⟩
    by_contra h
    apply wx
    refine ⟨x, ⟨a, ha, ha⟩, fun u hu => ?_⟩
    by_contra hn
    exact h ⟨u, hu, fun w hw hwx => hn ⟨w, hwx, hw⟩⟩
