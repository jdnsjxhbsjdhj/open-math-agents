import OMAStatements.S_mo_380789
import Mathlib

open FirstOrder OMA.S_mo_380789 in
theorem OMA.solution : type_of% @OMA.S_mo_380789.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L P Q N N' M M' _ _ F F' G H val val' j jN hG hH hF
    have key : (∀ p ∈ G, j p ∈ H) → ∃! e : M ↪ₑ[L] M', ∀ t, e (val t) = val' (jN t) := by
      intro h
      have up : ∀ (n : ℕ) (f : L.Formula (Fin n)) (t : Fin n → N),
          f.Realize (val ∘ t) → f.Realize (val' ∘ (jN ∘ t)) := by
        intro n f t hf
        obtain ⟨p, hp, hpf⟩ := (hG.2 n f t).1 hf
        exact (hH.2 n f _).2 ⟨j p, h p hp, hF _ _ _ _ hpf⟩
      have iff : ∀ (n : ℕ) (f : L.Formula (Fin n)) (t : Fin n → N),
          f.Realize (val' ∘ (jN ∘ t)) ↔ f.Realize (val ∘ t) := by
        intro n f t
        refine ⟨fun hf => ?_, up n f t⟩
        by_contra hc
        have := up n f.not t (Language.Formula.realize_not.2 hc)
        exact Language.Formula.realize_not.1 this hf
      have wd : ∀ s t, val s = val t → val' (jN s) = val' (jN t) := by
        intro s t hst
        have := up 2 (Language.Term.equal (Language.Term.var 0) (Language.Term.var 1)) ![s, t]
          (by simpa [Language.Formula.realize_equal] using hst)
        simpa [Language.Formula.realize_equal] using this
      choose nm hnm using hG.1
      have he : ∀ t, val' (jN (nm (val t))) = val' (jN t) := fun t => wd _ _ (hnm _)
      refine ⟨⟨fun x => val' (jN (nm x)), ?_⟩, he, ?_⟩
      · intro n f x
        have := iff n f (nm ∘ x)
        have hx : val ∘ (nm ∘ x) = x := by
          funext i
          exact hnm _
        rw [hx] at this
        exact this
      · intro e' h'
        ext x
        have := h' (nm x)
        rw [hnm] at this
        exact this
    refine ⟨key, ?_⟩
    intro g c c' hc hg hg'
    refine ⟨fun h => (key h).exists, ?_⟩
    rintro ⟨e, he⟩ p hp
    have h1 := (e.map_formula g (fun _ => val (c p))).2 ((hg p).2 hp)
    have h2 : (e ∘ fun _ : Fin 1 => val (c p)) = fun _ => val' (c' (j p)) := by
      funext i
      simp [he, hc]
    rw [h2] at h1
    exact (hg' _).1 h1
  · intro P Q _ _ j hP hQ hj
    refine ⟨?_, ?_⟩
    · rintro ⟨p, q⟩
      obtain ⟨a, b, ha, hb, hab⟩ := hP p
      by_cases h : q ≤ j a
      · refine ⟨(b, q), ⟨hb, le_rfl⟩, ?_⟩
        rintro ⟨c, hc1, hc2⟩
        exact hj a b hab ⟨c, le_trans hc1 h, hc2⟩
      · obtain ⟨c, hc, hi⟩ := hQ _ _ h
        exact ⟨(a, c), ⟨ha, hc⟩, hi⟩
    · rintro K hK ⟨d, hd, hi⟩
      refine ⟨d.1, ⟨d.2, hd⟩, ?_⟩
      rintro ⟨r, hr⟩
      obtain ⟨c, _, h1, h2⟩ := hK.2 _ hd _ hr
      exact hi ⟨c.2, h1.2, h2.2⟩
  · intro P I X _ Small j hj hS hU
    refine ⟨fun p => ⟨⟨{t | j p t.2.1 = some t.2.2}, ?_, ?_, ?_⟩, ?_⟩,
      ⟨{t | j t.1 t.2.1 = some t.2.2}, ?_, ?_, ?_⟩, ?_⟩
    · intro _ _ _ _ h _
      exact h
    · intro _ i x y h1 h2
      exact Option.some.inj (h1.symm.trans h2)
    · exact ⟨_, hU, fun _ i x h => ⟨p, x, h⟩⟩
    · intro _ _ _
      exact Iff.rfl
    · intro p q i x h hq
      exact hj q p hq i x h
    · intro _ i x y h1 h2
      exact Option.some.inj (h1.symm.trans h2)
    · exact ⟨_, hU, fun p i x h => ⟨p, x, h⟩⟩
    · rintro K hK ⟨p0, h0⟩ p ⟨q, hq⟩ q' hq'
      obtain ⟨c, hc, h1, h2⟩ := hK.2 _ h0 _ hq
      refine hK.1 c hc _ ⟨h2.1, ?_⟩
      intro r hr i x hx
      exact h1.2 r hr i x (hj r p (le_trans hr h2.1) i x ((hq' r i x).1 hx))
