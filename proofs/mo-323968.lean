import OMAStatements.S_mo_323968
import Mathlib

open OMA.S_mo_323968

namespace OMA_Helpers

lemma foldl_succ {X : Type} (op : X → X → X) (x : X) (y : ℕ → X) (n : ℕ) :
    ((List.range (n+1)).map y).foldl op x = op (((List.range n).map y).foldl op x) (y n) := by
  simp [List.range_succ]

lemma nilp_of_measure {X : Type} (op : X → X → X) (e : X) (m : X → ℕ)
    (h : ∀ x y, x ≠ e → op x y ≠ e → m (op x y) < m x) (x : X) (y : ℕ → X) :
    ∃ n, ((List.range n).map y).foldl op x = e := by
  by_contra hc
  push Not at hc
  have key : ∀ n, m (((List.range n).map y).foldl op x) + n ≤ m x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := hc (n+1)
      rw [foldl_succ] at h2 ⊢
      have h1 := h _ (y n) (hc n) h2
      omega
  have := key (m x + 1)
  omega

lemma crit_iff {X : Type} (op : X → X → X) (e : X) (R : X → X → Prop)
    (h1 : ∀ x y, R x y → op x (op x y) = e) (h2 : ∀ x y, ¬ R x y → ¬ R x (op x y))
    (h3 : ∀ x, R x e) (x y : X) : CritLE op e x y ↔ R x y := by
  constructor
  · rintro ⟨n, hn⟩
    by_contra hR
    have : ∀ n, ¬ R x ((op x)^[n] y) := by
      intro n
      induction n with
      | zero => simpa using hR
      | succ n ih => rw [Function.iterate_succ_apply']; exact h2 _ _ ih
    exact this n (hn ▸ h3 x)
  · intro h
    exact ⟨2, h1 x y h⟩

lemma laver_chain (n : ℕ) : Laver (chainOp n) (Fin.last n) := by
  have hc := crit_iff (chainOp n) (Fin.last n) (fun x y => x ≤ y)
    (by intro x y h; simp [chainOp, h, Fin.le_last])
    (by intro x y h; rw [chainOp, if_neg h]; exact h)
    (fun x => Fin.le_last x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    have := x.isLt
    have := y.isLt
    have := z.isLt
    simp only [chainOp]
    split_ifs <;> simp only [Fin.le_def, Fin.ext_iff, Fin.val_last] at * <;> omega
  · intro x
    have := x.isLt
    simp only [chainOp]
    split_ifs <;> simp only [Fin.le_def, Fin.ext_iff, Fin.val_last] at * <;> omega
  · intro x; simp [chainOp, Fin.le_last]
  · apply nilp_of_measure _ _ (fun x => x.val)
    intro x y _ h
    by_cases hxy : x ≤ y
    · simp [chainOp, hxy] at h
    · simp only [chainOp, hxy, if_false]; exact not_le.mp hxy
  · intro x y; simp only [hc]; exact le_total x y
  · intro x y z; simp only [hc]; exact le_trans
  · intro z x y; simp only [hc]
    intro h
    by_cases h1 : z ≤ y
    · simp [chainOp, h1, Fin.le_last]
    · have h2 : ¬ z ≤ x := fun h3 => h1 (h3.trans h)
      simpa [chainOp, h1, h2] using h

def tab (x y : Fin 4) : Fin 4 :=
  (![![1,3,1,3], ![2,3,2,3], ![3,3,3,3], ![0,1,2,3]] : Fin 4 → Fin 4 → Fin 4) x y

def cr : Fin 4 → ℕ := ![0,1,0,2]

lemma laver_tab : Laver tab 3 := by
  have hc := crit_iff tab 3 (fun x y => cr x ≤ cr y) (by decide) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · exact nilp_of_measure _ _ (fun x => 4 - x.val) (by decide)
  · simp only [hc]; decide
  · simp only [hc]; decide
  · simp only [hc]; decide

lemma reach {X : Type} {op : X → X → X} {e : X} (h : Laver op e) (s y : ℕ → X)
    (hs : ∀ n, s (n+1) = op (s n) (y n)) (i : ℕ) : ∃ n, i ≤ n ∧ s n = e := by
  obtain ⟨n, hn⟩ := h.nilp (s i) (fun k => y (i+k))
  have key : ∀ k, ((List.range k).map (fun k => y (i+k))).foldl op (s i) = s (i+k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [foldl_succ, ih, ← add_assoc, hs]
  exact ⟨i+n, by omega, by rw [← key, hn]⟩

lemma laver_emb {X Y : Type} {op : X → X → X} {e : X} {op' : Y → Y → Y} {e' : Y} {f : X → Y}
    (hf : IsEmb op e op' e' f) (h : Laver op' e') : Laver op e := by
  obtain ⟨hi, he, hm⟩ := hf
  have hc : ∀ x y, CritLE op e x y ↔ CritLE op' e' (f x) (f y) := by
    intro x y
    have hs : Function.Semiconj f (op x) (op' (f x)) := fun z => hm x z
    refine exists_congr fun n => ?_
    rw [← (hs.iterate_right n) y, ← he, hi.eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; apply hi; simp only [hm]; exact h.ld _ _ _
  · intro x; apply hi; rw [hm, he, h.one_op]
  · intro x; apply hi; rw [hm, he, h.op_one]
  · intro x y
    obtain ⟨n, hn⟩ := h.nilp (f x) (fun k => f (y k))
    refine ⟨n, hi ?_⟩
    rw [he, ← hn]
    clear hn
    induction n with
    | zero => simp
    | succ n ih => rw [foldl_succ, foldl_succ, hm, ih]
  · intro x y; simp only [hc]; exact h.crit_total _ _
  · intro x y z; simp only [hc]; exact h.crit_trans _ _ _
  · intro x y z; simp only [hc, hm]; exact h.crit_left _ _ _

open Classical in
noncomputable def opP {X Y : Type} (op : X → X → X) (e : X) (op' : Y → Y → Y) (e' : Y)
    (p q : X × Y) : X × Y := (op p.1 q.1, if p.1 = e then op' p.2 q.2 else e')

lemma crit_e {X : Type} {op : X → X → X} {e : X} (h : Laver op e) (y : X) :
    CritLE op e e y ↔ y = e := by
  constructor
  · rintro ⟨n, hn⟩
    have : op e = id := funext h.one_op
    simpa [this] using hn
  · rintro rfl; exact ⟨0, rfl⟩

section
variable {X Y : Type} {op : X → X → X} {e : X} {op' : Y → Y → Y} {e' : Y}

lemma critP1 (h : Laver op e) (p q : X × Y) (hp : p.1 = e) :
    CritLE (opP op e op' e') (e, e') p q ↔ q.1 = e ∧ CritLE op' e' p.2 q.2 := by
  have key : ∀ n, (opP op e op' e' p)^[n] q = (q.1, (op' p.2)^[n] q.2) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp [opP, hp, h.one_op]
  simp only [CritLE, key, Prod.mk.injEq, exists_and_left]

lemma critP2 (h : Laver op e) (p q : X × Y) (hp : p.1 ≠ e) :
    CritLE (opP op e op' e') (e, e') p q ↔ CritLE op e p.1 q.1 := by
  have key : ∀ n, ((opP op e op' e' p)^[n] q).1 = (op p.1)^[n] q.1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rfl
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← key, hn]⟩
  · rintro ⟨n, hn⟩
    refine ⟨n+1, ?_⟩
    rw [Function.iterate_succ_apply']
    simp [opP, key, hn, hp, h.op_one]

lemma opP_snd (p q : X × Y) (hp : p.1 ≠ e) : (opP op e op' e' p q).2 = e' := by
  simp [opP, hp]

lemma laverP (h : Laver op e) (h' : Laver op' e') : Laver (opP op e op' e') (e, e') := by
  have hr : ∀ x, CritLE op e x e := fun x => ⟨0, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨c, c'⟩
    by_cases ha : a = e
    · subst ha
      by_cases hb : b = a
      · subst hb; simp [opP, h.one_op, h'.ld a' b' c']
      · simp [opP, h.one_op, hb, h'.op_one]
    · refine Prod.ext (h.ld a b c) ?_
      rw [opP_snd (a, a') _ ha]
      by_cases hb : (opP op e op' e' (a, a') (b, b')).1 = e
      · rw [opP, if_pos hb, opP_snd (a, a') _ ha, opP_snd (a, a') _ ha, h'.op_one]
      · rw [opP_snd _ _ hb]
  · rintro ⟨a, a'⟩; simp [opP, h.one_op, h'.one_op]
  · rintro ⟨a, a'⟩; simp [opP, h.op_one, h'.op_one]
  · intro x y
    set s : ℕ → X × Y := fun n => ((List.range n).map y).foldl (opP op e op' e') x with hsdef
    have hs : ∀ n, s (n+1) = opP op e op' e' (s n) (y n) := fun n => foldl_succ _ _ _ _
    change ∃ n, s n = (e, e')
    by_cases ha : ∀ i, (s i).1 = e
    · obtain ⟨n, -, hn⟩ := reach h' (fun n => (s n).2) (fun n => (y n).2)
        (fun n => by simp only [hs, opP, ha, if_true]) 0
      exact ⟨n, Prod.ext (ha n) hn⟩
    · push Not at ha
      obtain ⟨i, hi⟩ := ha
      have hex := reach h (fun n => (s n).1) (fun n => (y n).1) (fun n => by simp only [hs, opP]) i
      classical
      obtain ⟨h1, h2⟩ := Nat.find_spec hex
      have h3 := fun m => Nat.find_min hex (m := m)
      generalize Nat.find hex = n at h1 h2 h3
      have hne : n ≠ i := by rintro rfl; exact hi h2
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
      have h4 : (s m).1 ≠ e := fun h5 => h3 m (by omega) ⟨by omega, h5⟩
      refine ⟨m+1, Prod.ext h2 ?_⟩
      simp only [hs, opP, h4, if_false]
  · intro x y
    by_cases hx : x.1 = e <;> by_cases hy : y.1 = e
    · rw [critP1 h _ _ hx, critP1 h _ _ hy]
      simpa [hx, hy] using h'.crit_total _ _
    · right; rw [critP2 h _ _ hy, hx]; exact hr _
    · left; rw [critP2 h _ _ hx, hy]; exact hr _
    · rw [critP2 h _ _ hx, critP2 h _ _ hy]; exact h.crit_total _ _
  · intro x y z hxy hyz
    by_cases hx : x.1 = e
    · rw [critP1 h _ _ hx] at hxy ⊢
      rw [critP1 h _ _ hxy.1] at hyz
      exact ⟨hyz.1, h'.crit_trans _ _ _ hxy.2 hyz.2⟩
    · rw [critP2 h _ _ hx] at hxy ⊢
      by_cases hy : y.1 = e
      · rw [critP1 h _ _ hy] at hyz
        rw [hyz.1]; exact hr _
      · rw [critP2 h _ _ hy] at hyz
        exact h.crit_trans _ _ _ hxy hyz
  · intro z x y hxy
    by_cases hz : z.1 = e
    · have hh : ∀ w, opP op e op' e' z w = (w.1, op' z.2 w.2) := by
        intro w; simp [opP, hz, h.one_op]
      rw [hh, hh]
      by_cases hx : x.1 = e
      · rw [critP1 h _ _ hx] at hxy
        exact (critP1 h (x.1, op' z.2 x.2) _ hx).2 ⟨hxy.1, h'.crit_left _ _ _ hxy.2⟩
      · rw [critP2 h _ _ hx] at hxy
        exact (critP2 h (x.1, op' z.2 x.2) _ hx).2 hxy
    · have hh : ∀ w, opP op e op' e' z w = (op z.1 w.1, e') := by
        intro w; simp [opP, hz]
      have h0 : CritLE op e x.1 y.1 := by
        by_cases hx : x.1 = e
        · rw [critP1 h _ _ hx] at hxy
          rw [hxy.1]; exact hr _
        · rwa [critP2 h _ _ hx] at hxy
      have h1 := h.crit_left z.1 _ _ h0
      rw [hh, hh]
      by_cases hx : op z.1 x.1 = e
      · rw [hx, crit_e h] at h1
        exact (critP1 h (op z.1 x.1, e') _ hx).2 ⟨h1, 0, rfl⟩
      · exact (critP2 h (op z.1 x.1, e') _ hx).2 h1

end

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_323968.main := by
  refine ⟨fun X Y op e op' e' f hf h => laver_emb hf h, ?_, ?_, laver_chain, ?_⟩
  · intro X Y _ _ op e op' e' h h'
    have hP := laverP h h'
    have hcl : ∀ p q : {p : X × Y // p.1 = e ∨ p.2 = e'},
        (opP op e op' e' p.1 q.1).1 = e ∨ (opP op e op' e' p.1 q.1).2 = e' := by
      rintro ⟨⟨a, a'⟩, hp⟩ ⟨⟨b, b'⟩, hq⟩
      by_cases ha : a = e
      · rcases hq with hq | hq <;> simp only at hq <;> simp [opP, ha, hq, h.op_one, h'.op_one]
      · simp [opP, ha]
    refine ⟨{p : X × Y // p.1 = e ∨ p.2 = e'}, fun p q => ⟨opP op e op' e' p.1 q.1, hcl p q⟩,
      ⟨(e, e'), Or.inl rfl⟩, fun x => ⟨(x, e'), Or.inr rfl⟩, fun y => ⟨(e, y), Or.inl rfl⟩,
      inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact laver_emb (f := Subtype.val) ⟨Subtype.val_injective, rfl, fun _ _ => rfl⟩ hP
    · refine ⟨fun a b hab => by simpa using hab, rfl, fun a b => ?_⟩
      simp [opP, h'.op_one]
    · refine ⟨fun a b hab => by simpa using hab, rfl, fun a b => ?_⟩
      simp [opP, h.op_one]
    · rintro ⟨⟨a, a'⟩, hp | hp⟩
      · right; exact ⟨a', by simp only at hp; simp [hp]⟩
      · left; exact ⟨a, by simp only at hp; simp [hp]⟩
    · intro x y hxy
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at hxy ⊢
      exact ⟨hxy.1, trivial⟩
    · intro x y hx
      simp [opP, hx, h.op_one]
  · intro Z op e x y h hxy hyx
    rcases h.crit_total x y with ⟨n, hn⟩ | ⟨n, hn⟩
    · right; rwa [Function.iterate_fixed hxy] at hn
    · left; rwa [Function.iterate_fixed hyx] at hn
  · refine ⟨Fin 4, Fin 5, tab, 3, chainOp 4, Fin.last 4, inferInstance, inferInstance,
      laver_tab, laver_chain 4, ?_, ?_⟩
    · rintro ⟨f, hi, he, hm⟩
      have h1 := hm 0 0
      have h2 : chainOp 4 (f 0) (f 0) = Fin.last 4 := by simp [chainOp]
      rw [h2, ← he] at h1
      exact absurd (hi h1) (by decide)
    · rintro ⟨f, hi, -, -⟩
      have := Fintype.card_le_of_injective f hi
      simp at this
