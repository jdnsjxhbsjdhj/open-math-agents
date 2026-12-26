import OMAStatements.S_mo_306590
import Mathlib
open OMA.S_mo_306590
namespace OMA_Helpers

theorem exists_generic {P : Type} [PartialOrder P] (Dn : Set (Set P)) (hc : Dn.Countable) (p0 : P) :
    ∃ G, IsGeneric Dn G ∧ p0 ∈ G := by
  obtain ⟨f, hf⟩ := (hc.insert Set.univ).exists_eq_range (Set.insert_nonempty _ _)
  have step : ∀ (n : ℕ) (p : P), ∃ q ≤ p, (∀ p, ∃ q ≤ p, q ∈ f n) → q ∈ f n := by
    intro n p
    by_cases h : ∀ p, ∃ q ≤ p, q ∈ f n
    · obtain ⟨q, hq, hq'⟩ := h p
      exact ⟨q, hq, fun _ => hq'⟩
    · exact ⟨p, le_rfl, fun h' => (h h').elim⟩
  choose g hg hg' using step
  let s : ℕ → P := fun n => Nat.rec p0 (fun n p => g n p) n
  have hs : Antitone s := antitone_nat_of_succ_le fun n => hg n (s n)
  refine ⟨{q | ∃ n, s n ≤ q}, ⟨⟨p0, 0, le_rfl⟩, ?_, ?_, ?_⟩, ⟨0, le_rfl⟩⟩
  · rintro p ⟨n, hn⟩ q hq
    exact ⟨n, hn.trans hq⟩
  · rintro p ⟨n, hn⟩ q ⟨m, hm⟩
    exact ⟨s (max n m), ⟨_, le_rfl⟩, (hs (le_max_left _ _)).trans hn,
      (hs (le_max_right _ _)).trans hm⟩
  · intro D hD hd
    have : D ∈ Set.range f := hf ▸ Set.mem_insert_of_mem _ hD
    obtain ⟨n, rfl⟩ := this
    exact ⟨s (n+1), ⟨n+1, le_refl (s (n+1))⟩, hg' n (s n) hd⟩

theorem image_generic {P : Type} [PartialOrder P] {Dn En : Set (Set P)} (e : P ≃o P)
    (h : ∀ D ∈ Dn, e ⁻¹' D ∈ En) {G : Set P} (hG : IsGeneric En G) : IsGeneric Dn (e '' G) := by
  refine ⟨hG.nonempty.image e, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ q hq
    exact ⟨e.symm q, hG.up p hp _ ((e.le_symm_apply).mpr hq), e.apply_symm_apply q⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, h1, h2⟩ := hG.dir p hp q hq
    exact ⟨e r, ⟨r, hr, rfl⟩, e.monotone h1, e.monotone h2⟩
  · intro D hD hd
    obtain ⟨p, hp, hp'⟩ := hG.meets _ (h D hD) (fun p => by
      obtain ⟨q, hq, hq'⟩ := hd (e p)
      exact ⟨e.symm q, (e.symm_apply_le).mpr hq, by simpa using hq'⟩)
    exact ⟨e p, ⟨p, hp, rfl⟩, hp'⟩

theorem part1 {P : Type} [PartialOrder P] {Dn : Set (Set P)} {Au : Set (P ≃o P)}
    {Sn : Set (Set P → Prop)} (hc : Dn.Countable) (hS : Semantics Dn Au Sn) (hA : Homogeneous Au)
    {G H : Set P} (hG : IsGeneric Dn G) (hH : IsGeneric Dn H) : ∀ φ ∈ Sn, φ G ↔ φ H := by
  have key : ∀ G H : Set P, IsGeneric Dn G → IsGeneric Dn H → ∀ φ ∈ Sn, φ G → φ H := by
    intro G H hG hH φ hφ h1
    by_contra h2
    obtain ⟨p, _, hp⟩ := hS.truth φ hφ G hG h1
    obtain ⟨q, _, hq⟩ := hS.truth _ (hS.neg φ hφ) H hH h2
    obtain ⟨e, he, r, hr1, hr2⟩ := hA p q
    obtain ⟨K, hK, hrK⟩ := exists_generic Dn hc (e.symm r)
    have hK' := image_generic e (hS.pres e he) hK
    refine hq _ hK' (hK'.up r ⟨_, hrK, e.apply_symm_apply r⟩ q hr2) ?_
    exact (hS.inv φ hφ e he K hK).mpr (hp K hK (hK.up _ hrK p ((e.symm_apply_le).mpr hr1)))
  exact fun φ hφ => ⟨key G H hG hH φ hφ, key H G hH hG φ hφ⟩

def fl (z : ℕ → Bool) (p : List Bool) : List Bool := p.mapIdx (fun i b => b ^^ z i)

theorem fl_fl (z : ℕ → Bool) (p : List Bool) : fl z (fl z p) = p := by
  apply List.ext_getElem <;> simp [fl]

theorem fl_mono (z : ℕ → Bool) {p q : List Bool} (h : p <+: q) : fl z p <+: fl z q := by
  obtain ⟨t, rfl⟩ := h
  unfold fl
  rw [List.mapIdx_append]
  exact List.prefix_append _ _

theorem fl_rel (z : ℕ → Bool) {p q : List Bool} (h : fl z p <+: fl z q) : p <+: q := by
  have := fl_mono z h
  rwa [fl_fl, fl_fl] at this

theorem app_len (p : List Bool) (n : ℕ) :
    n < (List.append p (List.replicate (n+1) false)).length := by
  simp only [List.append_eq, List.length_append, List.length_replicate]
  omega

def flip (z : ℕ → Bool) : Coh ≃o Coh where
  toFun := fl z
  invFun := fl z
  left_inv := fl_fl z
  right_inv := fl_fl z
  map_rel_iff' := ⟨fun h => fl_rel z h, fun h => fl_mono z h⟩

theorem fl_map (z x : ℕ → Bool) (n : ℕ) :
    fl z ((List.range n).map x) = (List.range n).map fun i => x i ^^ z i := by
  apply List.ext_getElem <;> simp [fl]

theorem pre (l : List Bool) (x : ℕ → Bool) (n : ℕ) (hn : l.length ≤ n)
    (h : ∀ i (hi : i < l.length), l[i] = x i) : l <+: (List.range n).map x := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · simp [hn]
  · intro i h1 h2
    simp [h i h1]

theorem homog : Homogeneous Flips := by
  intro p q
  let a : List Bool := p
  let b : List Bool := q
  let s : Finset ℕ := (Finset.range (a.length + b.length)).filter
    (fun i => a.getD i false ≠ b.getD i false)
  refine ⟨flip (fun i => decide (i ∈ s)), ⟨s, fun x n => ?_⟩,
    (List.range (a.length + b.length)).map (fun i => b.getD i false), ?_, ?_⟩
  · refine (fl_map _ x n).trans (List.map_congr_left fun i _ => ?_)
    by_cases h : i ∈ s <;> simp [h]
  · refine pre (fl _ a) _ _ (by simp [fl]) ?_
    intro i hi
    have hi' : i < a.length := by simpa [fl] using hi
    have h3 : i < a.length + b.length := by omega
    have h4 : a.getD i false = a[i] := by simp [hi']
    have h5 : (i ∈ s) ↔ a[i] ≠ b.getD i false := by
      simp only [s, Finset.mem_filter, Finset.mem_range, h3, true_and, h4]
    simp only [fl, List.getElem_mapIdx, h5]
    cases a[i] <;> cases b.getD i false <;> rfl
  · refine pre b _ _ (by simp) ?_
    intro i hi
    simp [hi]

theorem to_real {En : Set (Set Coh)} {K : Set Coh} (hK : IsGeneric En K)
    (hl : ∀ n : ℕ, ∃ p ∈ K, n < List.length (α := Bool) p) : ∃ x, K = initial x := by
  choose c hc hc' using hl
  let x : ℕ → Bool := fun n => (show List Bool from c n)[n]'(hc' n)
  have h1 : ∀ p : List Bool, p ∈ K → ∀ i (hi : i < p.length), p[i] = x i := by
    intro p hp i hi
    obtain ⟨r, _, h1, h2⟩ := hK.dir p hp (c i) (hc i)
    have h1' : p <+: (show List Bool from r) := h1
    have h2' : (show List Bool from c i) <+: (show List Bool from r) := h2
    exact (h1'.getElem hi).trans (h2'.getElem (hc' i)).symm
  refine ⟨x, Set.ext fun p => ⟨fun hp => ⟨List.length (α := Bool) p, ?_⟩, ?_⟩⟩
  · have := pre p x _ le_rfl (h1 p hp)
    exact this.eq_of_length (by simp)
  · rintro ⟨n, rfl⟩
    refine hK.up (c n) (hc n) _ ?_
    refine pre ((List.range n).map x) x _ ?_ ?_ |>.trans (l₂ := (List.range (List.length (α := Bool) (c n))).map x) ?_
    · simpa using (hc' n).le
    · intro i hi
      simp
    · have := pre (c n) x _ le_rfl (h1 _ (hc n))
      rw [← this.eq_of_length (by simp)]
      exact List.prefix_refl (α := Bool) _

theorem part3 (Dn : Set (Set Coh)) (hc : Dn.Countable) (z : ℕ → Bool) : ∃ x y : ℕ → Bool,
    IsGeneric Dn (initial x) ∧ IsGeneric Dn (initial y) ∧ (∀ n, (x n ^^ y n) = z n) := by
  let L : ℕ → Set Coh := fun n => {p | n < List.length (α := Bool) p}
  let En : Set (Set Coh) := Dn ∪ (fun D => flip z ⁻¹' D) '' Dn ∪ Set.range L
  have hE : En.Countable := (hc.union (hc.image _)).union (Set.countable_range L)
  obtain ⟨K, hK, _⟩ := exists_generic En hE (show Coh from ([] : List Bool))
  obtain ⟨x, rfl⟩ := to_real hK (fun n => hK.meets (L n) (Or.inr ⟨n, rfl⟩) (fun p =>
    ⟨List.append (α := Bool) p (List.replicate (n+1) false), List.prefix_append (α := Bool) _ _,
      app_len p n⟩))
  refine ⟨x, fun i => x i ^^ z i, ⟨hK.nonempty, hK.up, hK.dir, fun D hD =>
    hK.meets D (Or.inl (Or.inl hD))⟩, ?_, fun n => by simp⟩
  have := image_generic (Dn := Dn) (flip z) (fun D hD => Or.inl (Or.inr ⟨D, hD, rfl⟩)) hK
  convert this using 1
  ext p
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, fl_map z x n⟩
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, fl_map z x n⟩

theorem bool_comb {W : Type} {Th : Set (W → Prop)} (hT : (fun _ => True) ∈ Th)
    (hn : ∀ φ ∈ Th, (fun w => ¬ φ w) ∈ Th)
    (ha : ∀ φ ∈ Th, ∀ ψ ∈ Th, (fun w => φ w ∧ ψ w) ∈ Th) (F : Set (W → Prop)) (hF : F.Finite) :
    F ⊆ Th → ∀ Q : Set (W → Prop) → Prop, (fun w => Q {φ | φ ∈ F ∧ φ w}) ∈ Th := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    intro _ Q
    by_cases h : Q ∅
    · simpa [h] using hT
    · simpa [h] using hn _ hT
  | @insert a F _ _ ih =>
    intro hs Q
    have h0 : a ∈ Th := hs (Set.mem_insert _ _)
    have ih := ih fun _ h => hs (Set.mem_insert_of_mem _ h)
    have h1 := hn _ (ha _ h0 _ (hn _ (ih fun S => Q (insert a S))))
    have h2 := hn _ (ha _ (hn _ h0) _ (hn _ (ih Q)))
    convert ha _ h1 _ h2 using 1
    funext w
    by_cases h : a w
    · have : {φ | φ ∈ insert a F ∧ φ w} = insert a {φ | φ ∈ F ∧ φ w} := by
        ext φ
        constructor
        · rintro ⟨h3 | h3, h4⟩
          · exact Or.inl h3
          · exact Or.inr ⟨h3, h4⟩
        · rintro (h3 | h3)
          · exact ⟨Or.inl h3, h3 ▸ h⟩
          · exact ⟨Or.inr h3.1, h3.2⟩
      refine (congrArg Q this).trans ?_
      simp [h]
    · have : {φ | φ ∈ insert a F ∧ φ w} = {φ | φ ∈ F ∧ φ w} := by
        ext φ
        constructor
        · rintro ⟨h3 | h3, h4⟩
          · exact (h (h3 ▸ h4)).elim
          · exact ⟨h3, h4⟩
        · exact fun h3 => ⟨Or.inr h3.1, h3.2⟩
      refine (congrArg Q this).trans ?_
      simp [h]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_306590.main := by
  refine ⟨?_, ?_, ⟨homog, ?_⟩, ?_⟩
  · intro P _ Dn Au Sn hc hS hA G H hG hH
    exact part1 hc hS hA hG hH
  · intro W _ Th h M N
    obtain ⟨P, _, Dn, Au, Sn, w, G, H, hc, hS, hA, hT, hG, hH, hM, hN⟩ := h M N
    exact ⟨w G, hM, w H, hN, fun φ hφ => part1 hc hS hA hG hH _ (hT φ hφ)⟩
  · intro Dn Sn hc hS z
    obtain ⟨x, y, hx, hy, h⟩ := part3 Dn hc z
    exact ⟨x, y, hx, hy, h, part1 hc hS homog hx hy⟩
  · intro W _ Th hT hn ha M N
    constructor
    · rintro h ⟨φ, hφ, h1, h2⟩
      obtain ⟨M', hM, N', hN, h3⟩ := h {φ} (Set.finite_singleton φ) (by simpa using hφ)
      exact h2 N' hN ((h3 φ rfl).mp (h1 M' hM))
    · intro h F hF hs
      by_contra hcon
      refine h ⟨_, bool_comb hT hn ha F hF hs
        (fun S => ∃ M' ≥ M, S = {φ | φ ∈ F ∧ φ M'}), fun M' hM => ⟨M', hM, rfl⟩, ?_⟩
      rintro N' hN ⟨M', hM, he⟩
      refine hcon ⟨M', hM, N', hN, fun φ hφ => ?_⟩
      have := Set.ext_iff.mp he φ
      simp only [Set.mem_setOf_eq, hφ, true_and] at this
      exact this.symm
