import OMAStatements.S_mo_314171
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_314171

def imp (p q : Fm) : Fm := .neg (.and p (.neg q))

theorem sat_imp {M : Type} (E : M → M → Prop) (v : ℕ → M) (p q : Fm) :
    Sat E v (imp p q) ↔ (Sat E v p → Sat E v q) := by
  simp only [imp, Sat]; tauto

def ordF : Fm :=
  .and (.all (imp (.mem 0 1) (.all (imp (.mem 0 1) (.mem 0 2)))))
    (.all (imp (.mem 0 1) (.all (imp (.mem 0 1) (.all (imp (.mem 0 1) (.mem 0 2)))))))

theorem sat_ordF {M : Type} (E : M → M → Prop) (v : ℕ → M) (x : M) :
    Sat E (cons x v) ordF ↔ Ord E x := by
  simp only [ordF, Sat, sat_imp]
  exact Iff.rfl

theorem ord_mem {M : Type} {E : M → M → Prop} {x y : M} (h : Ord E x) (hy : E y x) : Ord E y :=
  ⟨fun z hz w hw => h.2 y hy z hz w hw, fun z hz => h.2 z (h.1 y hy z hz)⟩

theorem not_self {M : Type} {E : M → M → Prop} (h : IsZF E) (c : M) : ¬ E c c := by
  intro hc
  obtain ⟨s, hs⟩ := h.pair c c
  obtain ⟨y, hy, hy2⟩ := h.foundation s ⟨c, (hs c).2 (Or.inl rfl)⟩
  have : y = c := by simpa using (hs y).1 hy
  subst this
  exact hy2 y hc hy

theorem omega_ex {M : Type} {E : M → M → Prop} (h : IsZF E) : ∃ I, ∀ t, Nat' E t → E t I := by
  obtain ⟨I, ⟨e, heI, he⟩, hI⟩ := h.infinity
  refine ⟨I, fun t ht => ?_⟩
  have step : ∀ y, (y = t ∨ E y t) → (∀ k, E k y → E k I) → E y I := by
    intro y hy hk
    rcases ht.2 y hy with h0 | ⟨k, hk'⟩
    · have : y = e := h.ext _ _ fun z => ⟨fun hz => (h0 z hz).elim, fun hz => (he z hz).elim⟩
      exact this ▸ heI
    · obtain ⟨s, hs, hs2⟩ := hI k (hk k ((hk' k).2 (Or.inr rfl)))
      have : y = s := h.ext _ _ fun z => (hk' z).trans (hs2 z).symm
      exact this ▸ hs
  refine step t (Or.inl rfl) ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk, hkI⟩ := hcon
  obtain ⟨d, hd⟩ := h.separation (.neg (.mem 0 1)) (fun _ => I) t
  have hd' : ∀ x, E x d ↔ E x t ∧ ¬ E x I := hd
  obtain ⟨y, hy, hmin⟩ := h.foundation d ⟨k, (hd' k).2 ⟨hk, hkI⟩⟩
  obtain ⟨hyt, hyI⟩ := (hd' y).1 hy
  refine hyI (step y (Or.inr hyt) fun k hk => ?_)
  by_contra hkI
  exact hmin k hk ((hd' k).2 ⟨ht.1.1 y hyt k hk, hkI⟩)

theorem not_named {M : Type} {E : M → M → Prop} (hne : Nonempty M) (h : IsZF E) (phi : Fm)
    (hf : Functional E phi) : ¬ AllNamed E phi := by
  intro hn
  obtain ⟨m⟩ := hne
  let v : ℕ → M := fun _ => m
  obtain ⟨I, hI⟩ := omega_ex h
  obtain ⟨N, hN⟩ := h.separation (.neg (.all (.neg (.and ordF phi)))) v I
  have hN' : ∀ x, E x N ↔ E x I ∧ ∃ y, Ord E y ∧ Sat E (cons y (cons x v)) phi := by
    intro x
    rw [hN x]
    simp only [Sat, sat_ordF, not_forall, not_not]
  obtain ⟨b, hb⟩ := h.replacement (.and ordF phi) v N (fun x hx => by
    obtain ⟨y, hy⟩ := ((hN' x).1 hx).2
    exact ⟨y, (sat_ordF E _ y).2 hy.1, hy.2⟩)
  obtain ⟨c, hc⟩ := h.separation ordF v b
  have hc' : ∀ x, E x c ↔ Ord E x := by
    intro x
    rw [hc x, sat_ordF]
    refine ⟨fun h => h.2, fun hx => ⟨?_, hx⟩⟩
    obtain ⟨t, ht, hs⟩ := hn v x hx
    obtain ⟨y, hy, hy1, hy2⟩ := hb t ((hN' t).2 ⟨hI t ht, x, hx, hs⟩)
    exact hf v t x y ht hx ((sat_ordF E _ y).1 hy1) hs hy2 ▸ hy
  exact not_self h c ((hc' c).2 ⟨fun y hy z hz => (hc' z).2 (ord_mem ((hc' y).1 hy) hz),
    fun y hy => ((hc' y).1 hy).1⟩)

theorem rec_le (D : ℕ → Prop) (r : ℕ → ℕ → Prop) (hD : ComputablePred D)
    (hr : ComputablePred (fun p : ℕ × ℕ => r p.1 p.2))
    (hw : IsWellOrder {n // D n} (fun a b => r a.1 b.1)) (o : Ordinal.{0})
    (ho : o ≤ Ordinal.type (fun a b : {n // D n} => r a.1 b.1)) : Recursive o := by
  rcases ho.eq_or_lt with rfl | hlt
  · exact ⟨D, r, hD, hr, hw, rfl⟩
  obtain ⟨d, hd⟩ := Ordinal.typein_surj _ hlt
  have hD' : ComputablePred (fun n => D n ∧ r n d.1) := by
    obtain ⟨f, hf, hf'⟩ := ComputablePred.computable_iff.1 hD
    obtain ⟨g, hg, hg'⟩ := ComputablePred.computable_iff.1 hr
    refine ComputablePred.computable_iff.2 ⟨fun n => f n && g (n, d.1), ?_, ?_⟩
    · exact Primrec.and.to_comp.comp hf (hg.comp (Computable.id.pair (Computable.const _)))
    · funext n
      have h1 := congrFun hf' n
      have h2 := congrFun hg' (n, d.1)
      simp only at h1 h2
      simp [h1, h2]
  let e : (fun a b : {n // D n ∧ r n d.1} => r a.1 b.1) ≃r
      Subrel (fun a b : {n // D n} => r a.1 b.1) (fun x => r x.1 d.1) :=
    { toFun := fun a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩
      invFun := fun a => ⟨a.1.1, a.1.2, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hwo : IsWellOrder _ (fun a b : {n // D n ∧ r n d.1} => r a.1 b.1) :=
    e.toRelEmbedding.isWellOrder
  refine ⟨_, r, hD', hr, hwo, ?_⟩
  rw [← hd, ← Ordinal.type_subrel]
  exact Ordinal.type_eq.2 ⟨e⟩

end OMA_Helpers

open OMA.S_mo_314171 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_314171.main := by
  refine ⟨fun T phi hT => ?_, ?_⟩
  · have key : ∀ (M : Type) (E : M → M → Prop), Nonempty M → Models E T → ¬ AllNamed E phi :=
      fun M E hM hE => not_named hM (hT M E hM hE).1 phi (hT M E hM hE).2
    exact ⟨key, fun C hC p hp => hC p hp fun M E hM hE hA => (key M E hM hE hA).elim⟩
  · intro M E has phi hf hn num hnum D r hD hr hw hdom hord a ha
    have hex : ∀ b : {b // E b a}, ∃ n, Sat E (cons b.1 (cons (num n) (fun _ => a))) phi := by
      intro b
      obtain ⟨t, ht, hs⟩ := hn (fun _ => a) b.1 (ord_mem ha b.2)
      obtain ⟨n, rfl⟩ := (hnum t).1 ht
      exact ⟨n, hs⟩
    choose g hg using hex
    have hO : ∀ b : {b // E b a}, Ord E b.1 := fun b => ord_mem ha b.2
    have hgD : ∀ b, D (g b) := fun b => hdom _ _ _ (hO b) (hg b)
    have hinj : ∀ b c, g b = g c → b = c := fun b c h =>
      Subtype.ext (hf (fun _ => a) (num (g c)) b.1 c.1 ((hnum _).2 ⟨_, rfl⟩) (hO b) (hO c)
        (h ▸ hg b) (hg c))
    have hmono : ∀ b c, r (g b) (g c) → E b.1 c.1 := fun b c h =>
      hord _ _ _ _ _ (hgD b) (hgD c) h (hO b) (hO c) (hg b) (hg c)
    let e : (fun b c : {b // E b a} => E b.1 c.1) ↪r (fun a b : {n // D n} => r a.1 b.1) :=
      { toFun := fun b => ⟨g b, hgD b⟩
        inj' := fun b c h => hinj b c (congrArg Subtype.val h)
        map_rel_iff' := by
          intro b c
          refine ⟨hmono b c, fun h => ?_⟩
          rcases trichotomous_of (fun a b : {n // D n} => r a.1 b.1) ⟨g b, hgD b⟩ ⟨g c, hgD c⟩
            with h1 | h1 | h1
          · exact h1
          · have := hinj b c (congrArg Subtype.val h1)
            subst this
            exact (has _ _ h h).elim
          · exact (has _ _ h (hmono c b h1)).elim }
    have hwo : IsWellOrder _ (fun b c : {b // E b a} => E b.1 c.1) := e.isWellOrder
    exact ⟨hwo, rec_le D r hD hr hw _ (Ordinal.type_le_iff'.2 ⟨e⟩)⟩
