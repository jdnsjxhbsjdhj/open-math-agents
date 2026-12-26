import OMAStatements.S_mo_351134
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_351134 Ordinal Set
universe u w

section
variable {B : Type w} [CompleteBooleanAlgebra B]

lemma ot_eq (x : Ordinal.{u} → B) (b a : Ordinal.{u}) :
    otGe x b a = ⨅ c : Set.Iio b, ⨆ d : Set.Iio a, x d.1 ⊓ otGe x c.1 d.1 := by
  rw [otGe]

lemma ot_mono {x y : Ordinal.{u} → B} (b : Ordinal.{u}) : ∀ a, (∀ d < a, x d ≤ y d) →
    otGe x b a ≤ otGe y b a := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro a h
    rw [ot_eq, ot_eq]
    refine iInf_mono fun c => iSup_mono fun d => inf_le_inf (h _ d.2) ?_
    exact ih c.1 c.2 d.1 fun e he => h e (he.trans d.2)

lemma h_mono {x y : Ordinal.{u} → B} (a : Ordinal.{u}) (hxy : ∀ d ≤ a, x d ≤ y d) :
    h x a ≤ h y a :=
  inf_le_inf (hxy a le_rfl) (ot_mono a a fun d hd => hxy d hd.le)

lemma hn_mono (n : ℕ) {x y : Ordinal.{u} → B} : ∀ a : Ordinal.{u}, (∀ d ≤ a, x d ≤ y d) →
    (h^[n] x) a ≤ (h^[n] y) a := by
  induction n with
  | zero => intro a hh; exact hh a le_rfl
  | succ n ih =>
    intro a hh
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h_mono a fun d hd => ih d fun e he => hh e (he.trans hd)

lemma hn_le (n : ℕ) (x : Ordinal.{u} → B) (a : Ordinal.{u}) : (h^[n] x) a ≤ x a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact inf_le_left.trans ih

lemma ex_of {x : Ordinal.{u} → B} {v : B} {c c' a : Ordinal.{u}} (hv : v ⊓ otGe x c a ≠ ⊥)
    (hc : c' < c) : ∃ d < a, v ⊓ (x d ⊓ otGe x c' d) ≠ ⊥ := by
  by_contra hcon
  push Not at hcon
  apply hv
  rw [eq_bot_iff, ot_eq]
  refine (inf_le_inf_left v (iInf_le _ ⟨c', hc⟩)).trans ?_
  rw [inf_iSup_eq]
  exact iSup_le fun d => (hcon d.1 d.2).le

lemma rank {x : Ordinal.{u} → B} {v : B} {a : Ordinal.{u}} (g : Ordinal.{u} → Ordinal.{u})
    (hg : ∀ d < a, ∀ d' < d, v ⊓ x d ⊓ x d' ≠ ⊥ → g d' < g d) :
    ∀ c, ∀ d < a, v ⊓ x d ⊓ otGe x c d ≠ ⊥ → c ≤ g d := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro d hd hne
    by_contra hlt
    push Not at hlt
    obtain ⟨d', hd', h'⟩ := ex_of hne hlt
    have h1 : g d ≤ g d' := ih _ hlt d' (hd'.trans hd) (ne_bot_of_le_ne_bot h' (by
      rw [← inf_assoc]
      exact inf_le_inf_right _ (inf_le_inf_right _ inf_le_left)))
    have h2 := hg d hd d' hd' (ne_bot_of_le_ne_bot h' (inf_le_inf_left _ inf_le_left))
    exact absurd h1 (not_le.2 h2)

lemma mono_eq {S : Ordinal.{u} → B} {k : Ordinal.{u}} {f : Finset Ordinal.{u} → Bool} {m : ℕ}
    {i : Bool} {v : B} (hv : v ≤ mono S k f m i) (t : Finset Ordinal.{u}) (ht : t.card = m)
    (hk : ∀ a ∈ t, a < k) (hne : v ⊓ (⨅ a ∈ t, S a) ≠ ⊥) : f t = i := by
  by_contra hcon
  apply hne
  rw [eq_bot_iff]
  refine (inf_le_inf_right _ (hv.trans (iInf_le _ ⟨t, ht, hk, hcon⟩))).trans ?_
  simp

lemma hom_ex {S : Ordinal.{u} → B} {k : Ordinal.{u}} {f : Finset Ordinal.{u} → Bool} {v : B}
    (hv : hom S k f ⊓ v ≠ ⊥) (m : ℕ) : ∃ i, mono S k f m i ⊓ v ≠ ⊥ := by
  by_contra hcon
  push Not at hcon
  apply hv
  rw [eq_bot_iff]
  refine (inf_le_inf_right _ (iInf_le _ m)).trans ?_
  rw [iSup_inf_eq]
  exact iSup_le fun i => (hcon i).le

lemma addTop_self (S : Ordinal.{u} → B) (k : Ordinal.{u}) : addTop S k k = ⊤ := by simp [addTop]
lemma addTop_lt (S : Ordinal.{u} → B) {k a : Ordinal.{u}} (h : a < k) : addTop S k a = S a := by
  simp [addTop, h, h.ne]

/-- combined colouring -/
noncomputable def comb (F : Ordinal.{u} → Finset Ordinal.{u} → Bool) (t : Finset Ordinal.{u}) :
    Bool := F (t.sup id) (t.erase (t.sup id))

lemma hom_comb (S : Ordinal.{u} → B) {k d : Ordinal.{u}} (hd : d < k)
    (F : Ordinal.{u} → Finset Ordinal.{u} → Bool) :
    hom S k (comb F) ⊓ S d ≤ hom S d (F d) := by
  refine le_iInf fun m => ?_
  refine (inf_le_inf_right _ (iInf_le _ (m+1))).trans ?_
  rw [iSup_inf_eq]
  refine iSup_mono fun i => ?_
  refine le_iInf fun ⟨t, ht, htd, hne⟩ => ?_
  have hnot : d ∉ t := fun h => lt_irrefl _ (htd d h)
  have hsup : (insert d t).sup id = d := by
    rw [Finset.sup_insert]
    exact sup_eq_left.2 (Finset.sup_le fun a ha => (htd a ha).le)
  have hF : comb F (insert d t) = F d t := by
    unfold comb
    rw [hsup, Finset.erase_insert hnot]
  have h1 : mono S k (comb F) (m+1) i ≤ (⨅ a ∈ insert d t, S a)ᶜ :=
    iInf_le (fun t : {t : Finset Ordinal.{u} // t.card = m+1 ∧ (∀ a ∈ t, a < k) ∧ comb F t ≠ i} =>
      (⨅ a ∈ t.1, S a)ᶜ) ⟨insert d t, by rw [Finset.card_insert_of_notMem hnot, ht], by
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hd
        · exact (htd a ha).trans hd, by rw [hF]; exact hne⟩
  rw [Finset.iInf_insert] at h1
  refine (inf_le_inf_right _ h1).trans ?_
  rw [le_compl_iff_disjoint_right, disjoint_iff, inf_assoc]
  exact compl_inf_eq_bot

end

/-- general version -/
def VR (P : ∀ B : Type u, CompleteBooleanAlgebra B → Prop) (n : ℕ) (k : Ordinal.{u}) : Prop :=
  ∀ f : Finset Ordinal.{u} → Bool, ∃ (B : Type u) (I : CompleteBooleanAlgebra B)
    (S : Ordinal.{u} → B), P B I ∧ hom S k f ⊓ (h^[n] (addTop S k)) k ≠ ⊥

variable {P : ∀ B : Type u, CompleteBooleanAlgebra B → Prop}

lemma step (n : ℕ) (k : Ordinal.{u}) (hk : InfCard k) (H : VR P (n+1) k) (b : Ordinal.{u})
    (hb : b < k) : ∃ a, b < a ∧ a < k ∧ VR P n a := by
  by_contra hcon
  push Not at hcon
  have : ∀ a, ∃ f : Finset Ordinal.{u} → Bool, b < a → a < k →
      ∀ (B : Type u) (I : CompleteBooleanAlgebra B) (S : Ordinal.{u} → B), P B I →
        hom S a f ⊓ (h^[n] (addTop S a)) a = ⊥ := by
    intro a
    by_cases h1 : b < a ∧ a < k
    · have := hcon a h1.1 h1.2
      unfold VR at this
      push Not at this
      obtain ⟨f, hf⟩ := this
      exact ⟨f, fun _ _ => hf⟩
    · exact ⟨fun _ => true, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose F hF using this
  obtain ⟨B, I, S, hP, hne⟩ := H (comb F)
  have hlim : Order.IsSuccLimit k := by
    rw [← hk.2]
    apply Cardinal.isSuccLimit_ord
    rw [← Ordinal.card_omega0]
    exact Ordinal.card_le_card hk.1
  have hb1 : Order.succ b < k := hlim.succ_lt hb
  rw [Function.iterate_succ_apply'] at hne
  unfold h at hne
  rw [← inf_assoc] at hne
  obtain ⟨d, hd, hne⟩ := ex_of hne hb1
  have hbd : b < d := by
    rw [← Order.succ_le_iff]
    refine rank (x := (h^[n] (addTop S k))) (v := ⊤) (a := k) id (fun _ _ _ h _ => h) _ d hd
      (ne_bot_of_le_ne_bot hne ?_)
    rw [top_inf_eq]; exact inf_le_right
  apply hne
  rw [eq_bot_iff, ← hF d hbd hd B I S hP]
  have e1 : (h^[n] (addTop S k)) d ≤ S d := by
    have := hn_le n (addTop S k) d
    rwa [addTop_lt S hd] at this
  have e2 : (h^[n] (addTop S k)) d ≤ (h^[n] (addTop S d)) d := by
    refine hn_mono n d fun e he => ?_
    rcases he.eq_or_lt with rfl | he
    · rw [addTop_self]; exact le_top
    · rw [addTop_lt S he, addTop_lt S (he.trans hd)]
  refine le_inf ?_ ?_
  · exact (inf_le_inf inf_le_left (inf_le_left.trans e1)).trans (hom_comb S hd F)
  · exact inf_le_right.trans (inf_le_left.trans e2)

lemma hn_ot {B : Type w} [CompleteBooleanAlgebra B] (S : Ordinal.{u} → B) (n : ℕ)
    (a : Ordinal.{u}) : (h^[n+1] (addTop S a)) a ≤ otGe S a a := by
  rw [Function.iterate_succ_apply']
  refine inf_le_right.trans (ot_mono a a fun d hd => ?_)
  have := hn_le n (addTop S a) d
  rwa [addTop_lt S hd] at this

lemma vr_ot {n : ℕ} (hn : 1 ≤ n) {a : Ordinal.{u}} (H : VR P n a)
    (f : Finset Ordinal.{u} → Bool) (m : ℕ) : ∃ (B : Type u) (_ : CompleteBooleanAlgebra B)
    (S : Ordinal.{u} → B) (i : Bool), mono S a f m i ⊓ otGe S a a ≠ ⊥ := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨B, I, S, -, hne⟩ := H f
  obtain ⟨i, hi⟩ := hom_ex (ne_bot_of_le_ne_bot hne (inf_le_inf_left _ (hn_ot S n a))) m
  exact ⟨B, I, S, i, hi⟩

lemma vr_inf {n : ℕ} (hn : 1 ≤ n) {a : Ordinal.{u}} (h2 : 1 < a) (H : VR P n a) : ω ≤ a := by
  by_contra hfin
  push Not at hfin
  obtain ⟨N, rfl⟩ := Ordinal.lt_omega0.1 hfin
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by
    have : 1 < N := by exact_mod_cast h2
    omega⟩
  obtain ⟨B, I, S, i, hne⟩ := vr_ot hn H (fun t => decide ((0 : Ordinal.{u}) ∈ t)) 1
  set v := mono S ((M+2 : ℕ) : Ordinal.{u}) (fun t => decide ((0 : Ordinal.{u}) ∈ t)) 1 i with hv
  have key : ∃ e : ℕ, e < 2 ∧ v ⊓ S (e : Ordinal.{u}) = ⊥ := by
    by_contra hc
    push Not at hc
    have h0 := mono_eq hv.le {((0:ℕ) : Ordinal.{u})} (by simp) (by
      intro a ha; rw [Finset.mem_singleton.1 ha]; exact_mod_cast (by omega : 0 < M+2))
      (by simpa using hc 0 (by omega))
    have h1 := mono_eq hv.le {((1:ℕ) : Ordinal.{u})} (by simp) (by
      intro a ha; rw [Finset.mem_singleton.1 ha]; exact_mod_cast (by omega : 1 < M+2))
      (by simpa using hc 1 (by omega))
    rw [← h1] at h0
    simp at h0
  obtain ⟨e, he, hSe⟩ := key
  obtain ⟨d, hd, hne'⟩ := ex_of (c' := ((M+1 : ℕ) : Ordinal.{u})) hne (by exact_mod_cast (by omega))
  have hvd : v ⊓ S d ≠ ⊥ := ne_bot_of_le_ne_bot hne' (inf_le_inf_left _ inf_le_left)
  have nat_of : ∀ d < ((M+2 : ℕ) : Ordinal.{u}), ∃ q : ℕ, d = q := fun d hd =>
    Ordinal.lt_omega0.1 (hd.trans (Ordinal.natCast_lt_omega0 _))
  classical
  have r := rank (x := S) (v := v) (a := ((M+2 : ℕ) : Ordinal.{u}))
    (fun d => if d ≤ (e : Ordinal.{u}) then d else Ordinal.pred d) (by
      intro d hd d' hd' hh
      obtain ⟨q, rfl⟩ := nat_of d hd
      obtain ⟨q', rfl⟩ := nat_of d' (hd'.trans hd)
      have hq : q' < q := by exact_mod_cast hd'
      have n2 : q' ≠ e := by
        rintro rfl
        apply hh
        rw [eq_bot_iff, ← hSe]
        exact inf_le_inf_right _ inf_le_left
      obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
      have hp : Ordinal.pred ((p+1 : ℕ) : Ordinal.{u}) = p := by
        rw [Nat.cast_succ]; simp
      by_cases c1 : q' ≤ e <;> by_cases c2 : p + 1 ≤ e
      · simp only [Nat.cast_le, c1, c2, if_true]; exact_mod_cast hq
      · simp only [Nat.cast_le, c1, c2, if_true, if_false, hp]
        exact_mod_cast (by omega : q' < p)
      · omega
      · obtain ⟨p', rfl⟩ : ∃ p, q' = p + 1 := ⟨q' - 1, by omega⟩
        have hp' : Ordinal.pred ((p'+1 : ℕ) : Ordinal.{u}) = p' := by
          rw [Nat.cast_succ]; simp
        simp only [Nat.cast_le, c1, c2, if_false, hp, hp']
        exact_mod_cast (by omega : p' < p)) _ d hd (by rwa [inf_assoc])
  obtain ⟨q, rfl⟩ := nat_of d hd
  have hq : q < M + 2 := by exact_mod_cast hd
  have hqe : q ≠ e := by rintro rfl; exact hvd hSe
  by_cases c : q ≤ e
  · simp only [Nat.cast_le, c, if_true] at r
    omega
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have hp : Ordinal.pred ((p+1 : ℕ) : Ordinal.{u}) = p := by
      rw [Nat.cast_succ]; simp
    simp only [Nat.cast_le, c, if_false, hp] at r
    omega

lemma vr_card {n : ℕ} (hn : 1 ≤ n) {a : Ordinal.{u}} (h2 : 1 < a) (H : VR P n a) :
    InfCard a := by
  have hω := vr_inf hn h2 H
  refine ⟨hω, ?_⟩
  by_contra hcard
  have hlt : a.card.ord < a := lt_of_le_of_ne (Cardinal.ord_card_le a) hcard
  set c := a.card.ord with hc
  have : Nonempty (Set.Iio a ≃ Set.Iio c) := by
    rw [← Cardinal.eq, Ordinal.mk_Iio_ordinal, Ordinal.mk_Iio_ordinal, hc, Cardinal.card_ord]
  obtain ⟨E⟩ := this
  classical
  let g : Ordinal.{u} → Ordinal.{u} := fun d => if hd : d < a then (E ⟨d, hd⟩).1 else 0
  have gc : ∀ d < a, g d < c := fun d hd => by
    simp only [g, hd, dif_pos]; exact (E ⟨d, hd⟩).2
  have ginj : ∀ d < a, ∀ d' < a, g d = g d' → d = d' := fun d hd d' hd' he => by
    simp only [g, hd, hd', dif_pos] at he
    exact congrArg Subtype.val (E.injective (Subtype.ext he))
  obtain ⟨B, I, S, i, hne⟩ := vr_ot hn H
    (fun t => decide (∀ x ∈ t, ∀ y ∈ t, x < y → g x < g y)) 2
  set v := mono S a (fun t => decide (∀ x ∈ t, ∀ y ∈ t, x < y → g x < g y)) 2 i with hv
  have pair : ∀ d < a, ∀ d' < d, v ⊓ S d ⊓ S d' ≠ ⊥ → (decide (g d' < g d)) = i := by
    intro d hd d' hd' hh
    have := mono_eq hv.le {d', d} (Finset.card_pair hd'.ne) (by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hd'.trans hd
      · rwa [Finset.mem_singleton.1 ha]) (by
        rw [Finset.iInf_insert, Finset.iInf_singleton, inf_comm (S d'), ← inf_assoc]; exact hh)
    rw [← this]
    simp [hd', hd'.not_gt]
  cases i with
  | true =>
    obtain ⟨d, hd, hne'⟩ := ex_of hne hlt
    have := rank (x := S) (v := v) (a := a) g (fun d hd d' hd' hh => by
      simpa using pair d hd d' hd' hh) c d hd (by rwa [inf_assoc])
    exact absurd (gc d hd) (not_lt.2 this)
  | false =>
    have dec : ∀ d < a, ∀ d' < d, v ⊓ S d ⊓ S d' ≠ ⊥ → g d < g d' := by
      intro d hd d' hd' hh
      have h3 : g d ≤ g d' := by simpa using pair d hd d' hd' hh
      exact lt_of_le_of_ne h3 fun he => hd'.ne' (ginj d hd d' (hd'.trans hd) he)
    have anti : ∀ b c : Ordinal.{u}, b ≤ c → ∀ d, otGe S c d ≤ otGe S b d := by
      intro b c hbc d
      rw [ot_eq, ot_eq]
      exact le_iInf fun e => iInf_le_of_le ⟨e.1, lt_of_lt_of_le e.2 hbc⟩ le_rfl
    have hex : ∃ d, d ≤ a ∧ v ⊓ otGe S ω d ≠ ⊥ :=
      ⟨a, le_rfl, ne_bot_of_le_ne_bot hne (inf_le_inf_left _ (anti _ _ hω a))⟩
    obtain ⟨d, ⟨hda, hd⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{u}))
      {d | d ≤ a ∧ v ⊓ otGe S ω d ≠ ⊥} hex
    set z := v ⊓ otGe S ω d with hz
    have desc : ∀ γ : Ordinal.{u}, ∀ x < d, g x = γ → z ⊓ S x = ⊥ := by
      intro γ
      induction γ using WellFoundedLT.induction with
      | ind γ ih =>
        rintro x hx rfl
        by_contra hzx
        have hbot : v ⊓ otGe S ω x = ⊥ := by
          by_contra h; exact hmin x ⟨hx.le.trans hda, h⟩ hx
        have : ∃ c < (ω : Ordinal.{u}),
            z ⊓ S x ⊓ (⨆ e : Set.Iio x, S e.1 ⊓ otGe S c e.1)ᶜ ≠ ⊥ := by
          by_contra hcon
          push Not at hcon
          apply hzx
          rw [eq_bot_iff, ← hbot]
          refine le_inf (inf_le_left.trans inf_le_left) ?_
          rw [ot_eq]
          refine le_iInf fun c => ?_
          have := hcon c.1 c.2
          rwa [← disjoint_iff, disjoint_compl_right_iff] at this
        obtain ⟨c', hc', h4⟩ := this
        have h5 : z ⊓ S x ⊓ (⨆ e : Set.Iio x, S e.1 ⊓ otGe S c' e.1)ᶜ ⊓ otGe S ω d ≠ ⊥ := by
          rwa [inf_eq_left.2]
          exact inf_le_left.trans (inf_le_left.trans inf_le_right)
        obtain ⟨y, hy, h6⟩ := ex_of h5 (Ordinal.isSuccLimit_omega0.succ_lt hc')
        have hxy : x < y := by
          by_contra hyx
          push Not at hyx
          apply h6
          have h7 : otGe S (Order.succ c') y ≤ ⨆ e : Set.Iio x, S e.1 ⊓ otGe S c' e.1 := by
            rw [ot_eq]
            refine (iInf_le _ ⟨c', Order.lt_succ c'⟩).trans ?_
            exact iSup_le fun e => le_iSup (fun e : Set.Iio x => S e.1 ⊓ otGe S c' e.1)
              ⟨e.1, lt_of_lt_of_le e.2 hyx⟩
          rw [eq_bot_iff]
          refine (inf_le_inf inf_le_right (inf_le_right.trans h7)).trans ?_
          simp
        have h8 : z ⊓ S y ⊓ S x ≠ ⊥ := ne_bot_of_le_ne_bot h6
          (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
            (inf_le_right.trans inf_le_left))
            (inf_le_left.trans (inf_le_left.trans inf_le_right)))
        have h9 := dec y (lt_of_lt_of_le hy hda) x hxy (ne_bot_of_le_ne_bot h8
          (inf_le_inf_right _ (inf_le_inf_right _ inf_le_left)))
        exact ne_bot_of_le_ne_bot h8 inf_le_left (ih _ h9 y hy rfl)
    have hd' : z ⊓ otGe S ω d ≠ ⊥ := by rwa [inf_eq_left.2 inf_le_right]
    obtain ⟨y, hy, h6⟩ := ex_of hd' Ordinal.omega0_pos
    exact ne_bot_of_le_ne_bot h6 (inf_le_inf_left _ inf_le_left) (desc _ y hy rfl)

lemma full (n : ℕ) (k : Ordinal.{u}) (hn : 1 ≤ n) (hk : InfCard k) (H : VR P (n+1) k)
    (b : Ordinal.{u}) (hb : b < k) : ∃ a, b < a ∧ a < k ∧ InfCard a ∧ VR P n a := by
  have h1 : (1 : Ordinal.{u}) < k := lt_of_lt_of_le Ordinal.one_lt_omega0 hk.1
  obtain ⟨a, ha, hak, hV⟩ := step n k hk H (max b 1) (max_lt hb h1)
  exact ⟨a, (le_max_left _ _).trans_lt ha, hak, vr_card hn ((le_max_right _ _).trans_lt ha) hV, hV⟩

section two
variable {B : Type w} [CompleteBooleanAlgebra B]

lemma hSet_iff (h2 : ∀ x : B, x = ⊥ ∨ x = ⊤) (hn : (⊥ : B) ≠ ⊤) (x : Ordinal.{u} → B) :
    hSet {d | x d = ⊤} = {d | h x d = ⊤} := by
  have htop : ∀ y : B, y ≠ ⊥ ↔ y = ⊤ := fun y =>
    ⟨fun h => (h2 y).resolve_left h, fun h => h ▸ hn.symm⟩
  ext a
  simp only [hSet, Set.mem_setOf_eq, h, inf_eq_top_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨e⟩
    have main : ∀ c : Ordinal.{u}, ∀ b, (∀ c' < c, ∃ hc : c' < a, (e.symm ⟨c', hc⟩).1 < b) →
        otGe x c b = ⊤ := by
      intro c
      induction c using WellFoundedLT.induction with
      | ind c ih =>
        intro b hb
        rw [ot_eq, iInf_eq_top]
        rintro ⟨c', hc'⟩
        obtain ⟨hca, hlt⟩ := hb c' hc'
        rw [eq_top_iff]
        refine le_iSup_of_le ⟨(e.symm ⟨c', hca⟩).1, hlt⟩ ?_
        have hx : x (e.symm ⟨c', hca⟩).1 = ⊤ := (e.symm ⟨c', hca⟩).2.1
        rw [hx, top_inf_eq, ih c' hc']
        intro c'' hc''
        have hh : c'' < a := lt_trans hc'' hca
        exact ⟨hh, e.symm.strictMono (show (⟨c'', hh⟩ : Set.Iio a) < ⟨c', hca⟩ from hc'')⟩
    exact main a a fun c' hc' => ⟨hc', (e.symm ⟨c', hc'⟩).2.2⟩
  · intro hot
    let X := ({d | x d = ⊤} ∩ Set.Iio a : Set Ordinal.{u})
    let j : ((· < ·) : X → X → Prop) ↪r ((· < ·) : Set.Iio a → Set.Iio a → Prop) :=
      ⟨⟨fun d => ⟨d.1, d.2.2⟩, fun d d' h => Subtype.ext (congrArg (fun z => z.1) h)⟩, Iff.rfl⟩
    let e := j.collapse
    classical
    let g : Ordinal.{u} → Ordinal.{u} := fun d => if hd : d ∈ X then (e ⟨d, hd⟩).1 else 0
    have r := rank (x := x) (v := ⊤) (a := a) g (by
      intro d hd d' hd' hh
      rw [htop, inf_eq_top_iff, inf_eq_top_iff] at hh
      have m1 : d ∈ X := ⟨hh.1.2, hd⟩
      have m2 : d' ∈ X := ⟨hh.2, hd'.trans hd⟩
      simp only [g, m1, m2, dif_pos]
      exact e.map_rel_iff.2 (show (⟨d', m2⟩ : X) < ⟨d, m1⟩ from hd'))
    have surj : Function.Surjective e := by
      rintro ⟨c, hc⟩
      obtain ⟨d, hd, hh⟩ := ex_of (v := ⊤) (x := x) (a := a) (c := a)
        (by rw [htop, hot, top_inf_eq]) hc
      have hle := r c d hd (by rwa [inf_assoc])
      rw [htop, inf_eq_top_iff, inf_eq_top_iff] at hh
      have m1 : d ∈ X := ⟨hh.2.1, hd⟩
      simp only [g, m1, dif_pos] at hle
      rcases hle.eq_or_lt with he | hl
      · exact ⟨_, Subtype.ext he.symm⟩
      · exact e.mem_range_of_rel (a := ⟨d, m1⟩) (b := ⟨c, hc⟩) hl
    exact ⟨⟨Equiv.ofBijective e ⟨e.injective, surj⟩, by
      intro p q
      have := e.map_rel_iff (a := q) (b := p)
      exact not_lt.symm.trans ((not_congr this).trans not_lt)⟩⟩

lemma hSetn_iff (h2 : ∀ x : B, x = ⊥ ∨ x = ⊤) (hn : (⊥ : B) ≠ ⊤) (n : ℕ) (x : Ordinal.{u} → B) :
    hSet^[n] {d | x d = ⊤} = {d | (h^[n] x) d = ⊤} := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hSet_iff h2 hn]

lemma two_iff (h2 : ∀ x : B, x = ⊥ ∨ x = ⊤) (hn : (⊥ : B) ≠ ⊤) (n : ℕ) (k : Ordinal.{u})
    (f : Finset Ordinal.{u} → Bool) (S : Ordinal.{u} → B) (s : Set Ordinal.{u})
    (hs : s = {d | d < k ∧ S d = ⊤}) :
    hom S k f ⊓ (h^[n] (addTop S k)) k ≠ ⊥ ↔
    ((∀ m : ℕ, ∃ i, ∀ t : Finset Ordinal.{u}, t.card = m → (∀ a ∈ t, a ∈ s) → f t = i) ∧
    k ∈ hSet^[n] (s ∪ {k})) := by
  have htop : ∀ y : B, y ≠ ⊥ ↔ y = ⊤ := fun y =>
    ⟨fun h => (h2 y).resolve_left h, fun h => h ▸ hn.symm⟩
  have e1 : s ∪ {k} = {d | addTop S k d = ⊤} := by
    subst hs
    ext d
    rcases lt_trichotomy d k with h | rfl | h
    · simp [addTop_lt S h, h, h.ne]
    · simp [addTop_self]
    · simp [addTop, h.ne', h.not_gt, hn]
  rw [htop, inf_eq_top_iff, e1, hSetn_iff h2 hn]
  refine and_congr ?_ Iff.rfl
  unfold hom
  rw [iInf_eq_top]
  refine forall_congr' fun m => ?_
  have e2 : (⨆ i, mono S k f m i) = ⊤ ↔ ∃ i, mono S k f m i = ⊤ := by
    rw [← htop, ne_eq, iSup_eq_bot, not_forall]
    exact exists_congr fun i => htop _
  rw [e2]
  refine exists_congr fun i => ?_
  unfold mono
  rw [iInf_eq_top]
  subst hs
  constructor
  · intro H t ht hts
    by_contra hc
    have := H ⟨t, ht, fun a ha => (hts a ha).1, hc⟩
    rw [compl_eq_top] at this
    apply hn
    rw [← this]
    simp only [iInf_eq_top]
    exact fun a ha => (hts a ha).2
  · rintro H ⟨t, ht, htk, hne⟩
    rw [compl_eq_top]
    by_contra hc
    rw [← ne_eq, htop] at hc
    simp only [iInf_eq_top] at hc
    exact hne (H t ht fun a ha => ⟨htk a ha, hc a ha⟩)

end two

/-- two valued algebras -/
def Two (B : Type u) (I : CompleteBooleanAlgebra B) : Prop :=
  (∀ x : B, x = ⊥ ∨ x = ⊤) ∧ (⊥ : B) ≠ ⊤

lemma ramsey_iff (n : ℕ) (k : Ordinal.{u}) : Ramsey n k ↔ VR Two n k := by
  classical
  constructor
  · intro H f
    obtain ⟨s, hs, hh⟩ := H f
    have h2 : Two (Set PUnit.{u+1}) inferInstance :=
      ⟨fun x => Set.eq_empty_or_nonempty x |>.imp id fun ⟨y, hy⟩ =>
        Set.eq_univ_of_forall fun z => by cases y; cases z; exact hy,
        fun h => by
          have : PUnit.unit ∈ (⊥ : Set PUnit.{u+1}) := by rw [h]; trivial
          exact this⟩
    refine ⟨Set PUnit.{u+1}, inferInstance, fun d => if d ∈ s then ⊤ else ⊥, h2, ?_⟩
    refine (two_iff h2.1 h2.2 n k f _ s ?_).2 hh
    ext d
    by_cases hd : d ∈ s
    · simpa [hd] using hs hd
    · simp only [hd, Set.mem_setOf_eq, if_false, false_iff]
      exact fun h => h2.2 h.2
  · intro H f
    obtain ⟨B, I, S, h2, hh⟩ := H f
    exact ⟨{d | d < k ∧ S d = ⊤}, fun d hd => hd.1, (two_iff h2.1 h2.2 n k f S _ rfl).1 hh⟩

lemma vramsey_iff (n : ℕ) (k : Ordinal.{u}) : VRamsey n k ↔ VR (fun _ _ => True) n k := by
  simp [VRamsey, VR]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_351134 in
theorem OMA.solution : type_of% @OMA.S_mo_351134.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k hn hk H b hb
    simp only [vramsey_iff] at H ⊢
    exact full n k hn hk H b hb
  · intro n k hn hk H b hb
    simp only [ramsey_iff] at H ⊢
    exact full n k hn hk H b hb
  · refine fun n k => ⟨fun H f => ?_, fun H f => ?_⟩
    · obtain ⟨B, I, S, -, hh⟩ := (ramsey_iff n k).1 H f
      exact ⟨B, I, S, hh⟩
    · obtain ⟨B, I, S, hh⟩ := H f
      refine ⟨B, I, S, ne_bot_of_le_ne_bot hh (inf_le_inf_left _ ?_)⟩
      rw [Function.iterate_succ_apply']
      exact inf_le_left
