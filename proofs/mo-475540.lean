import OMAStatements.S_mo_475540

/-!
# Excluded middle in constructive mathematics over an arbitrary model of computation

Source: https://mathoverflow.net/questions/475540
Credit: @Kay0k1
-/

namespace Mo475540

open OMA.S_mo_475540 Cardinal

universe u

section

variable {A : Type u} (M : Machine A)

/-- The function `f` is computed by a program. -/
def Rep (f : A → Option A) : Prop := ∃ e, ∀ x, M.app e x = f x

lemma rep_const (a : A) : Rep M fun _ => some a := by
  obtain ⟨b, -, hb⟩ := M.K_app a
  exact ⟨b, hb⟩

lemma rep_app (a : A) : Rep M (M.app a) := ⟨a, fun _ => rfl⟩

lemma rep_comp {f g : A → Option A} (hf : Rep M f) (hg : Rep M g) :
    Rep M fun x => (f x).bind fun u => (g x).bind fun v => M.app u v := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  obtain ⟨c, d, -, -, h⟩ := M.S_app a b
  exact ⟨d, fun x => by rw [h x, ha x, hb x]⟩

lemma mem_neg (P : Prop) (q : A) : q ∈ M.imp (truth P) ∅ ↔ ¬ P := by
  constructor
  · intro h hP
    obtain ⟨b, -, hb⟩ := h q hP
    exact hb
  · intro h a ha
    exact absurd ha h

lemma dec_of_lem {X : Type u} {c : X → A} {P : X → Prop} {r : A} (hr : r ∈ M.LEM c P) :
    ∃ d, ∀ x, (P x → M.app d (c x) = some M.K) ∧ (¬ P x → M.app d (c x) = some M.F) := by
  obtain ⟨d, hd⟩ := rep_comp M (rep_app M r) (rep_const M M.K)
  beta_reduce at hd
  refine ⟨d, fun x => ?_⟩
  obtain ⟨p, hp, t, q, ht, -, h⟩ := hr x
  have h1 : M.app d (c x) = some t := by
    rw [hd, hp]
    simpa using ht
  rw [h1]
  rcases h with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
  · exact ⟨fun _ => rfl, fun hn => absurd hq hn⟩
  · exact ⟨fun hP => absurd hP ((mem_neg M _ _).1 hq), fun _ => rfl⟩

lemma lem_of_dec {X : Type u} {c : X → A} {P : X → Prop} {d : A}
    (hd : ∀ x, (P x → M.app d (c x) = some M.K) ∧ (¬ P x → M.app d (c x) = some M.F)) :
    (M.LEM c P).Nonempty := by
  obtain ⟨r, hr⟩ := rep_comp M (rep_const M M.K) (rep_app M d)
  beta_reduce at hr
  refine ⟨r, fun x => ?_⟩
  by_cases hP : P x
  · obtain ⟨b, hb, hb'⟩ := M.K_app M.K
    refine ⟨b, ?_, M.K, M.K, hb' _, hb' _, Or.inl ⟨rfl, hP⟩⟩
    rw [hr, (hd x).1 hP]
    simpa using hb
  · obtain ⟨b, hb, hb'⟩ := M.K_app M.F
    refine ⟨b, ?_, M.F, M.F, hb' _, hb' _, Or.inr ⟨rfl, (mem_neg M _ _).2 hP⟩⟩
    rw [hr, (hd x).2 hP]
    simpa using hb

lemma diag : M.LEM id (fun a => M.app a a = some M.F) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun r hr => ?_
  obtain ⟨d, hd⟩ := dec_of_lem M hr
  by_cases h : M.app d d = some M.F
  · have h1 : M.app d d = some M.K := (hd d).1 h
    rw [h] at h1
    exact M.K_ne_F (Option.some.inj h1).symm
  · exact h ((hd d).2 h)

lemma halting {u v : A} (huv : M.app u v = none) :
    M.LEM id (fun a => ∃ b, M.app a a = some b) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun r hr => ?_
  obtain ⟨d, hd⟩ := dec_of_lem M hr
  obtain ⟨e, he⟩ := rep_comp M (rep_comp M (rep_comp M (rep_app M d) (rep_const M u))
    (rep_const M M.K)) (rep_const M v)
  beta_reduce at he
  by_cases h : ∃ b, M.app e e = some b
  · have h1 : M.app d e = some M.K := (hd e).1 h
    obtain ⟨b, hb, hb'⟩ := M.K_app u
    obtain ⟨w, hw⟩ := h
    rw [he, h1] at hw
    simp [hb, hb', huv] at hw
  · have h1 : M.app d e = some M.F := (hd e).2 h
    obtain ⟨b, hb, hb'⟩ := M.F_app u
    obtain ⟨w, hw, -⟩ := M.K_app v
    refine h ⟨w, ?_⟩
    rw [he, h1]
    simp [hb, hb', hw]

lemma count {X : Type u} (c : X → A) (h : #A < 2 ^ #X) : ∃ P : X → Prop, M.LEM c P = ∅ := by
  by_contra hc
  push Not at hc
  choose r hr using hc
  choose d hd using fun P => dec_of_lem M (hr P)
  have hinj : Function.Injective fun P : Set X => d P := by
    intro P Q hPQ
    have hPQ' : d P = d Q := hPQ
    ext x
    by_contra hne
    have h1 := hd P x
    have h2 := hd Q x
    rw [hPQ'] at h1
    by_cases hP : P x
    · have hQ : ¬ Q x := fun hQ => hne ⟨fun _ => hQ, fun _ => hP⟩
      exact M.K_ne_F (Option.some.inj ((h1.1 hP).symm.trans (h2.2 hQ)))
    · have hQ : Q x := by
        by_contra hQ
        exact hne ⟨fun h => absurd h hP, fun h => absurd h hQ⟩
      exact M.K_ne_F (Option.some.inj ((h2.1 hQ).symm.trans (h1.2 hP)))
  have := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_set] at this
  exact absurd this (not_le.2 h)

end

/-! ### A model in which every function on `X` is computable -/

/-- The points of the graph model over `X`. -/
inductive Pt (X : Type u) : Type u
  | base : Pt X
  | at (x : X) : Pt X
  | node (l : List (Pt X)) (y : Pt X) : Pt X

section

variable {X : Type u}

/-- The finite set of members of a list. -/
def fs (l : List (Pt X)) : Set (Pt X) := {z | z ∈ l}

def ap (a b : Set (Pt X)) : Set (Pt X) := {y | ∃ l, fs l ⊆ b ∧ Pt.node l y ∈ a}

def lam (f : Set (Pt X) → Set (Pt X)) : Set (Pt X) := {w | ∃ l y, w = Pt.node l y ∧ y ∈ f (fs l)}

def C1 (f : Set (Pt X) → Set (Pt X)) : Prop :=
  ∀ a, ∀ y ∈ f a, ∃ l, fs l ⊆ a ∧ ∀ a', fs l ⊆ a' → y ∈ f a'

def C2 (f : Set (Pt X) → Set (Pt X) → Set (Pt X)) : Prop :=
  ∀ a b, ∀ y ∈ f a b, ∃ l m, fs l ⊆ a ∧ fs m ⊆ b ∧ ∀ a' b', fs l ⊆ a' → fs m ⊆ b' → y ∈ f a' b'

def C3 (f : Set (Pt X) → Set (Pt X) → Set (Pt X) → Set (Pt X)) : Prop :=
  ∀ a b c, ∀ y ∈ f a b c, ∃ l m n, fs l ⊆ a ∧ fs m ⊆ b ∧ fs n ⊆ c ∧
    ∀ a' b' c', fs l ⊆ a' → fs m ⊆ b' → fs n ⊆ c' → y ∈ f a' b' c'

lemma ap_lam {f : Set (Pt X) → Set (Pt X)} (hf : C1 f) (b : Set (Pt X)) : ap (lam f) b = f b := by
  ext y
  constructor
  · rintro ⟨l, hl, l', y', h, hy⟩
    injection h with h1 h2
    subst h1 h2
    obtain ⟨m, hm, h⟩ := hf _ _ hy
    exact h b (hm.trans hl)
  · intro hy
    obtain ⟨l, hl, h⟩ := hf _ _ hy
    exact ⟨l, hl, l, y, rfl, h _ subset_rfl⟩

lemma C2.c1 {f : Set (Pt X) → Set (Pt X) → Set (Pt X)} (hf : C2 f) (a : Set (Pt X)) :
    C1 (f a) := by
  intro b y hy
  obtain ⟨l, m, hl, hm, h⟩ := hf a b y hy
  exact ⟨m, hm, fun b' hb' => h a b' hl hb'⟩

lemma C3.c2 {f : Set (Pt X) → Set (Pt X) → Set (Pt X) → Set (Pt X)} (hf : C3 f)
    (a : Set (Pt X)) : C2 (f a) := by
  intro b c y hy
  obtain ⟨l, m, n, hl, hm, hn, h⟩ := hf a b c y hy
  exact ⟨m, n, hm, hn, fun b' c' hb' hc' => h a b' c' hl hb' hc'⟩

lemma C2.lam {f : Set (Pt X) → Set (Pt X) → Set (Pt X)} (hf : C2 f) :
    C1 fun a => lam (f a) := by
  rintro a w ⟨n, y, rfl, hy⟩
  obtain ⟨l, m, hl, hm, h⟩ := hf a _ y hy
  exact ⟨l, hl, fun a' ha' => ⟨n, y, rfl, h a' _ ha' hm⟩⟩

lemma C3.lam {f : Set (Pt X) → Set (Pt X) → Set (Pt X) → Set (Pt X)} (hf : C3 f) :
    C2 fun a b => lam (f a b) := by
  rintro a b w ⟨n, y, rfl, hy⟩
  obtain ⟨l, m, k, hl, hm, hk, h⟩ := hf a b _ y hy
  exact ⟨l, m, hl, hm, fun a' b' ha' hb' => ⟨n, y, rfl, h a' b' _ ha' hb' hk⟩⟩

lemma fst_c2 : C2 fun a _ : Set (Pt X) => a := by
  intro a b y hy
  refine ⟨[y], [], ?_, ?_, fun a' b' ha' _ => ha' (List.mem_singleton.2 rfl)⟩
  · intro z hz
    exact List.mem_singleton.1 hz ▸ hy
  · intro z hz
    exact absurd hz List.not_mem_nil

lemma snd_c2 : C2 fun _ b : Set (Pt X) => b := by
  intro a b y hy
  refine ⟨[], [y], ?_, ?_, fun a' b' _ hb' => hb' (List.mem_singleton.2 rfl)⟩
  · intro z hz
    exact absurd hz List.not_mem_nil
  · intro z hz
    exact List.mem_singleton.1 hz ▸ hy

lemma s_c3 : C3 fun a b x : Set (Pt X) => ap (ap a x) (ap b x) := by
  rintro a b x y ⟨l, hl, m0, hm0, hy⟩
  have h1 : ∀ z, ∃ m, z ∈ l → fs m ⊆ x ∧ Pt.node m z ∈ b := fun z => by
    by_cases hz : z ∈ l
    · obtain ⟨m, hm⟩ := hl hz
      exact ⟨m, fun _ => hm⟩
    · exact ⟨[], fun h => absurd h hz⟩
  choose m hm using h1
  refine ⟨[Pt.node m0 (Pt.node l y)], l.map fun z => Pt.node (m z) z, m0 ++ l.flatMap m,
    ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact List.mem_singleton.1 hz ▸ hy
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
    exact (hm z hz).2
  · intro w hw
    rcases List.mem_append.1 hw with h | h
    · exact hm0 h
    · obtain ⟨z, hz, hwz⟩ := List.mem_flatMap.1 h
      exact (hm z hz).1 hwz
  · intro a' b' x' ha' hb' hx'
    refine ⟨l, fun z hz => ⟨m z, fun w hw => hx' ?_, hb' ?_⟩, m0, fun w hw => hx' ?_,
      ha' (List.mem_singleton.2 rfl)⟩
    · exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨z, hz, hw⟩))
    · exact List.mem_map.2 ⟨z, hz, rfl⟩
    · exact List.mem_append.2 (Or.inl hw)

variable (X) in
/-- The graph model. -/
def graph : Machine (Set (Pt X)) where
  app a b := some (ap a b)
  K := lam fun a => lam fun _ => a
  F := lam fun _ => lam fun b => b
  S := lam fun a => lam fun b => lam fun x => ap (ap a x) (ap b x)
  K_ne_F := by
    intro h
    have h1 : ap (ap (lam fun a => lam fun _ => a) {Pt.base}) (∅ : Set (Pt X)) = {Pt.base} := by
      rw [ap_lam (C2.lam fst_c2), ap_lam (fst_c2.c1 _)]
    rw [h, ap_lam (C2.lam snd_c2), ap_lam (snd_c2.c1 ∅)] at h1
    exact Set.singleton_ne_empty _ h1.symm
  K_app a := ⟨_, rfl, fun c => by rw [ap_lam (C2.lam fst_c2), ap_lam (fst_c2.c1 _)]⟩
  F_app a := ⟨_, rfl, fun c => by rw [ap_lam (C2.lam snd_c2), ap_lam (snd_c2.c1 ∅)]⟩
  S_app a b := ⟨_, _, rfl, rfl, fun x => by
    rw [ap_lam (C2.lam s_c3.lam), ap_lam (s_c3.lam.c1 _), ap_lam ((s_c3.c2 _).c1 _)]
    rfl⟩

lemma graph_all (f : X → Set (Pt X)) :
    ∃ e, ∀ x, (graph X).app e {Pt.at x} = some (f x) := by
  have hc : C1 fun b : Set (Pt X) => {w | ∃ x, Pt.at x ∈ b ∧ w ∈ f x} := by
    rintro b w ⟨x, hx, hw⟩
    refine ⟨[Pt.at x], ?_, fun b' hb' => ⟨x, hb' (List.mem_singleton.2 rfl), hw⟩⟩
    intro z hz
    exact List.mem_singleton.1 hz ▸ hx
  refine ⟨lam fun b => {w | ∃ x, Pt.at x ∈ b ∧ w ∈ f x}, fun x => ?_⟩
  change some (ap _ _) = _
  rw [ap_lam hc]
  congr 1
  ext w
  constructor
  · rintro ⟨x', hx', hw⟩
    have h : Pt.at x' = Pt.at x := hx'
    injection h with h
    exact h ▸ hw
  · exact fun hw => ⟨x, rfl, hw⟩

end

end Mo475540

open OMA.S_mo_475540 Mo475540 in
theorem OMA.solution : type_of% @OMA.S_mo_475540.main := by
  refine ⟨fun A M => ⟨⟨_, diag M, fun r a ha => ?_⟩, ?_, fun X c P => ⟨?_, ?_⟩, fun X c h =>
    count M c h⟩, fun X => ⟨_, graph X, fun x => {Pt.at x}, ?_, graph_all, fun P => ?_⟩⟩
  · rw [diag M] at ha
    exact absurd ha (Set.notMem_empty a)
  · rintro ⟨u, v, h⟩
    exact halting M h
  · rintro ⟨r, hr⟩
    exact dec_of_lem M hr
  · rintro ⟨d, hd⟩
    exact lem_of_dec M hd
  · intro x y h
    have h' : Pt.at x = Pt.at y := Set.singleton_injective h
    injection h'
  · classical
    obtain ⟨d, hd⟩ := graph_all fun x => if P x then (graph X).K else (graph X).F
    refine lem_of_dec (graph X) (d := d) fun x => ⟨fun h => ?_, fun h => ?_⟩
    · rw [hd, if_pos h]
    · rw [hd, if_neg h]
