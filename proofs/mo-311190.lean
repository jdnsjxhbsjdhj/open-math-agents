import OMAStatements.S_mo_311190
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_311190 TopologicalSpace

theorem cont_row (i : ℕ) : Continuous (fun y : N => row y i) :=
  continuous_pi fun k => continuous_apply (Nat.pair i k)

/-- Code a sequence of reals by one real. -/
def code (f : ℕ → N) : N := fun j => f (Nat.unpair j).1 (Nat.unpair j).2

theorem row_code (f : ℕ → N) (i : ℕ) : row (code f) i = f i := by
  funext k
  simp [row, code]

theorem pre : ∀ (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
    Continuous f → ∀ A : Set Y, Sig n Y A → Sig n X {x | f x ∈ A}
  | 0, X, Y, _, _, f, hf, A, ⟨B, hB, hA⟩ => by
    refine ⟨{p | (f p.1, p.2) ∈ B}, hB.preimage (by fun_prop), ?_⟩
    subst hA; rfl
  | n + 1, X, Y, _, _, f, hf, A, ⟨B, hB, hA⟩ => by
    refine ⟨{p | (f p.1, p.2) ∈ B}, ?_, ?_⟩
    · exact pre n (fun p : X × N => (f p.1, p.2)) (by fun_prop) _ hB
    · subst hA; rfl

theorem closed0 {X : Type} [TopologicalSpace X] {A : Set X} (h : IsClosed A) : Sig 0 X A :=
  ⟨{p | p.1 ∈ A}, h.preimage continuous_fst, by ext x; simp⟩

theorem proj (n : ℕ) {X : Type} [TopologicalSpace X] (p : X → N → Prop)
    (h : Sig n (X × N) {q | p q.1 q.2}) : Sig n X {x | ∃ y, p x y} := by
  have key : ∀ B : Set ((X × N) × N), {q : X × N | p q.1 q.2} = {q | ∃ y, (q, y) ∈ B} →
      {x | ∃ y, p x y} = {x | ∃ w, (x, w) ∈ {q : X × N | ((q.1, row q.2 0), row q.2 1) ∈ B}} := by
    intro B hB
    have hB' : ∀ x y, p x y ↔ ∃ z, ((x, y), z) ∈ B := fun x y => by
      have := Set.ext_iff.1 hB (x, y)
      simpa using this
    ext x
    simp only [Set.mem_setOf_eq, hB']
    constructor
    · rintro ⟨y, z, h⟩
      refine ⟨code (fun i => if i = 0 then y else z), ?_⟩
      simpa [row_code] using h
    · rintro ⟨w, h⟩
      exact ⟨_, _, h⟩
  have c0 := cont_row 0
  have c1 := cont_row 1
  have hc : Continuous (fun q : X × N => ((q.1, row q.2 0), row q.2 1)) :=
    (continuous_fst.prodMk (c0.comp continuous_snd)).prodMk (c1.comp continuous_snd)
  cases n with
  | zero =>
    obtain ⟨B, hB, hA⟩ := h
    exact ⟨_, hB.preimage hc, key B hA⟩
  | succ n =>
    obtain ⟨B, hB, hA⟩ := h
    exact ⟨_, pre n _ hc _ hB, key B hA⟩

theorem glue : ∀ (n : ℕ) {X : Type} [TopologicalSpace X] (f : X → ℕ), Continuous f →
    ∀ A : ℕ → Set X, (∀ i, Sig n X (A i)) → Sig n X {x | x ∈ A (f x)}
  | 0, X, _, f, hf, A, h => by
    choose B hB hA using h
    refine ⟨{p | p ∈ B (f p.1)}, ?_, ?_⟩
    · have : {p : X × N | p ∈ B (f p.1)} = ⋂ i, ({p | f p.1 ≠ i} ∪ B i) := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union]
        constructor
        · intro h i
          by_cases hi : f p.1 = i
          · subst hi; exact Or.inr h
          · exact Or.inl hi
        · intro h
          exact (h (f p.1)).resolve_left (fun h => h rfl)
      rw [this]
      refine isClosed_iInter fun i => IsClosed.union ?_ (hB i)
      exact (isClosed_discrete {j : ℕ | j ≠ i}).preimage (hf.comp continuous_fst)
    · ext x
      have := Set.ext_iff.1 (hA (f x)) x
      simpa using this
  | n + 1, X, _, f, hf, A, h => by
    choose B hB hA using h
    refine ⟨{p | p ∈ B (f p.1)}, ?_, ?_⟩
    · exact glue n (fun p : X × N => f p.1) (hf.comp continuous_fst) (fun i => (B i)ᶜ) hB
    · ext x
      have := Set.ext_iff.1 (hA (f x)) x
      simpa using this

theorem ex (n : ℕ) {X : Type} [TopologicalSpace X] (p : ℕ → X → Prop)
    (h : ∀ i, Sig n X {x | p i x}) : Sig n X {x | ∃ i, p i x} := by
  have h1 : Sig n X {x | ∃ w : N, p (w 0) x} := by
    apply proj
    exact glue n (fun q : X × N => q.2 0) (by fun_prop) (fun i => {q | p i q.1})
      (fun i => pre n _ continuous_fst _ (h i))
  convert h1 using 3 with x
  exact ⟨fun ⟨i, hi⟩ => ⟨fun _ => i, hi⟩, fun ⟨w, hw⟩ => ⟨_, hw⟩⟩

theorem all (n : ℕ) {X : Type} [TopologicalSpace X] (p : ℕ → X → Prop)
    (h : ∀ i, Sig n X {x | p i x}) : Sig n X {x | ∀ i, p i x} := by
  have key : ∀ B : ℕ → Set (X × N), (∀ i, {x | p i x} = {x | ∃ y, (x, y) ∈ B i}) →
      {x | ∀ i, p i x} = {x | ∃ w, (x, w) ∈ {q : X × N | ∀ i, (q.1, row q.2 i) ∈ B i}} := by
    intro B hB
    have hB' : ∀ i x, p i x ↔ ∃ y, (x, y) ∈ B i := fun i x => Set.ext_iff.1 (hB i) x
    ext x
    simp only [Set.mem_setOf_eq, hB']
    constructor
    · intro h
      choose y hy using h
      exact ⟨code y, fun i => by rw [row_code]; exact hy i⟩
    · rintro ⟨w, h⟩ i
      exact ⟨_, h i⟩
  have hc : ∀ i, Continuous (fun q : X × N => (q.1, row q.2 i)) := fun i =>
    continuous_fst.prodMk ((cont_row i).comp continuous_snd)
  cases n with
  | zero =>
    choose B hB hA using h
    refine ⟨_, ?_, key B hA⟩
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i => (hB i).preimage (hc i)
  | succ n =>
    choose B hB hA using h
    refine ⟨_, ?_, key B hA⟩
    have := ex n (fun i (q : X × N) => (q.1, row q.2 i) ∈ (B i)ᶜ)
      (fun i => pre n _ (hc i) _ (hB i))
    convert this using 1
    ext q
    simp

theorem and' (n : ℕ) {X : Type} [TopologicalSpace X] {p q : X → Prop}
    (hp : Sig n X {x | p x}) (hq : Sig n X {x | q x}) : Sig n X {x | p x ∧ q x} := by
  have := all n (fun i x => if i = 0 then p x else q x) (fun i => by
    by_cases hi : i = 0 <;> simpa [hi])
  convert this using 3 with x
  exact ⟨fun h i => by split_ifs; exacts [h.1, h.2],
    fun h => ⟨by simpa using h 0, by simpa using h 1⟩⟩

theorem or' (n : ℕ) {X : Type} [TopologicalSpace X] {p q : X → Prop}
    (hp : Sig n X {x | p x}) (hq : Sig n X {x | q x}) : Sig n X {x | p x ∨ q x} := by
  have := ex n (fun i x => if i = 0 then p x else q x) (fun i => by
    by_cases hi : i = 0 <;> simpa [hi])
  convert this using 3 with x
  constructor
  · rintro (h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  · rintro ⟨i, h⟩
    split_ifs at h
    exacts [Or.inl h, Or.inr h]

theorem pi_succ (n : ℕ) {X : Type} [TopologicalSpace X] {A : Set X} (h : Sig n X Aᶜ) :
    Sig (n + 1) X A :=
  ⟨{p | p.1 ∈ A}, pre n _ continuous_fst _ h, by ext x; simp⟩

theorem open0 {X : Type} [TopologicalSpace X] [MetrizableSpace X] {A : Set X} (h : IsOpen A) :
    Sig 0 X A := by
  letI := metrizableSpaceMetric X
  obtain ⟨F, hF, -, hU, -⟩ := h.exists_iUnion_isClosed
  have := ex 0 (fun i x => x ∈ F i) (fun i => closed0 (hF i))
  rw [← hU]
  convert this using 1
  ext x; simp

theorem succ : ∀ (n : ℕ) {X : Type} [TopologicalSpace X] [MetrizableSpace X] {A : Set X},
    Sig n X A → Sig (n + 1) X A
  | 0, _, _, _, _, ⟨B, hB, hA⟩ => ⟨B, open0 hB.isOpen_compl, hA⟩
  | n + 1, _, _, _, _, ⟨B, hB, hA⟩ => ⟨B, succ n hB, hA⟩

theorem mono {m n : ℕ} (h : m ≤ n) {X : Type} [TopologicalSpace X] [MetrizableSpace X]
    {A : Set X} (hA : Sig m X A) : Sig n X A := by
  induction h with
  | refl => exact hA
  | step _ ih => exact succ _ ih

theorem univ_closed (X : Type) [TopologicalSpace X] [SecondCountableTopology X] :
    ∃ U : Set (N × X), IsClosed U ∧ ∀ A : Set X, IsClosed A → ∃ a, ∀ x, x ∈ A ↔ (a, x) ∈ U := by
  classical
  obtain ⟨b, hbc, -, hb⟩ := exists_countable_basis X
  obtain ⟨e, he⟩ := (hbc.insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  have heo : ∀ i, IsOpen (e i) := fun i => by
    have : e i ∈ insert ∅ b := he ▸ Set.mem_range_self i
    rcases this with h | h
    · rw [h]; exact isOpen_empty
    · exact hb.isOpen h
  refine ⟨{p | ∀ i, p.1 i = 0 ∨ p.2 ∈ (e i)ᶜ}, ?_, ?_⟩
  · rw [Set.setOf_forall]
    refine isClosed_iInter fun i => IsClosed.union ?_ ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact (heo i).isClosed_compl.preimage continuous_snd
  · intro A hA
    refine ⟨fun i => if e i ⊆ Aᶜ then 1 else 0, fun x => ?_⟩
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hx i
      by_cases h : e i ⊆ Aᶜ
      · exact Or.inr fun hxe => h hxe hx
      · simp [h]
    · intro h
      by_contra hx
      obtain ⟨u, hu, hxu, hs⟩ := hb.exists_subset_of_mem_open (show x ∈ Aᶜ from hx) hA.isOpen_compl
      obtain ⟨i, rfl⟩ : u ∈ Set.range e := he ▸ Set.mem_insert_of_mem _ hu
      rcases h i with h | h
      · simp [hs] at h
      · exact h hxu

theorem univ : ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [SecondCountableTopology X],
    ∃ U : Set (N × X), Sig n (N × X) U ∧ ∀ A : Set X, Sig n X A → ∃ a, ∀ x, x ∈ A ↔ (a, x) ∈ U
  | 0, X, _, _ => by
    obtain ⟨U, hU, h⟩ := univ_closed (X × N)
    refine ⟨{p | ∃ y, (p.1, (p.2, y)) ∈ U},
      ⟨{q | (q.1.1, (q.1.2, q.2)) ∈ U}, hU.preimage (by fun_prop), rfl⟩, ?_⟩
    rintro A ⟨B, hB, rfl⟩
    obtain ⟨a, ha⟩ := h B hB
    exact ⟨a, fun x => exists_congr fun y => ha (x, y)⟩
  | n + 1, X, _, _ => by
    obtain ⟨U, hU, h⟩ := univ n (X × N)
    refine ⟨{p | ∃ y, (p.1, (p.2, y)) ∈ Uᶜ},
      ⟨{q | (q.1.1, (q.1.2, q.2)) ∈ Uᶜ}, ?_, rfl⟩, ?_⟩
    · have := pre n (fun q : (N × X) × N => (q.1.1, (q.1.2, q.2))) (by fun_prop) _ hU
      convert this using 1
      ext q; simp
    · rintro A ⟨B, hB, rfl⟩
      obtain ⟨a, ha⟩ := h _ hB
      exact ⟨a, fun x => exists_congr fun y => by
        have := ha (x, y)
        rw [Set.mem_compl_iff] at this ⊢
        tauto⟩

theorem not_sep (Γ : Set N → Prop) (U : Set (N × N))
    (hU : ∀ A, Γ A → ∃ a, ∀ x, x ∈ A ↔ (a, x) ∈ U)
    (hd : ∀ i, Γ {x | (row x i, x) ∈ U}) (hr : Reduction Γ) : ¬ Separation Γ := by
  intro hs
  obtain ⟨A', B', hA', hB', hA, hB, hun, hdis⟩ := hr _ _ (hd 0) (hd 1)
  obtain ⟨D, hD, hDc, hAD, hDB⟩ := hs A' B' hA' hB' hdis
  obtain ⟨a, ha⟩ := hU _ hDc
  obtain ⟨b, hb⟩ := hU _ hD
  let x := code (fun i => if i = 0 then a else b)
  have h0 : row x 0 = a := by simp [x, row_code]
  have h1 : row x 1 = b := by simp [x, row_code]
  have hu := Set.ext_iff.1 hun x
  have ha := ha x
  have hb := hb x
  have hA := @hA x
  have hB := @hB x
  have hAD := @hAD x
  have hDB : x ∈ D → x ∉ B' := fun h h' => Set.disjoint_left.1 hDB h h'
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_compl_iff, h0, h1] at hu ha hb hA hB
  tauto

theorem sep (Γ Γ' : Set N → Prop) (h : ∀ A, Γ' A ↔ Γ Aᶜ) (hr : Reduction Γ) :
    Separation Γ' := by
  intro A B hA hB hAB
  obtain ⟨A', B', hA', hB', hAs, hBs, hun, hdis⟩ := hr _ _ ((h A).1 hA) ((h B).1 hB)
  have key : B'ᶜ = A' := by
    ext x
    have h1 := Set.ext_iff.1 hun x
    have h2 : x ∈ A → x ∉ B := fun h h' => Set.disjoint_left.1 hAB h h'
    have h3 : x ∈ A' → x ∉ B' := fun h h' => Set.disjoint_left.1 hdis h h'
    simp only [Set.mem_union, Set.mem_compl_iff] at h1 ⊢
    tauto
  refine ⟨B', (h _).2 (key ▸ hA'), (h _).2 (by rwa [compl_compl]), ?_, ?_⟩
  · intro x hx
    by_contra hx'
    exact hAs (key ▸ hx' : x ∈ A') hx
  · exact Set.disjoint_left.2 fun x hx hx' => hBs hx hx'

theorem partSig (n : ℕ) (hr : Reduction (SigN n)) : Separation (PiN n) ∧ ¬ Separation (SigN n) := by
  refine ⟨sep _ _ (fun A => Iff.rfl) hr, ?_⟩
  obtain ⟨U, hU, h⟩ := univ n N
  exact not_sep _ U h (fun i => pre n _ ((cont_row i).prodMk continuous_id) _ hU) hr

theorem partPi (n : ℕ) (hr : Reduction (PiN n)) : Separation (SigN n) ∧ ¬ Separation (PiN n) := by
  refine ⟨sep _ _ (fun A => by simp [SigN, PiN]) hr, ?_⟩
  obtain ⟨U, hU, h⟩ := univ n N
  refine not_sep _ Uᶜ ?_ (fun i => ?_) hr
  · intro A hA
    obtain ⟨a, ha⟩ := h _ hA
    exact ⟨a, fun x => by
      have := ha x
      rw [Set.mem_compl_iff] at this ⊢
      tauto⟩
  · have := pre n _ ((cont_row i).prodMk continuous_id) _ hU
    unfold PiN
    convert this using 1
    ext x; simp

theorem red (m : ℕ) (r : N → N → Prop) (hg : GoodOrder m r) (k : ℕ) (hm : m ≤ k + 1) :
    Reduction (SigN (k + 1)) := by
  obtain ⟨hw, hen, hG⟩ := hg
  replace hG := mono hm hG
  rintro A B ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
  have cr : ∀ i, Continuous (fun q : (N × N) × N => row q.2 i) := fun i =>
    (cont_row i).comp continuous_snd
  have hG' : Sig (k + 1) ((N × N) × N)
      {q | ∀ z, (r z q.1.2 ∨ z = q.1.2) ↔ ∃ i, row q.2 i = z} :=
    pre (k + 1) (fun q : (N × N) × N => (q.1.2, q.2)) (by fun_prop) _ hG
  have h1 : ∀ R : Set (N × N), Sig k (N × N) Rᶜ →
      Sig (k + 1) ((N × N) × N) {q | q.1 ∈ R} := fun R hR =>
    pre (k + 1) (fun q : (N × N) × N => q.1) (by fun_prop) _ (pi_succ k hR)
  have h2 : ∀ R : Set (N × N), Sig k (N × N) Rᶜ → ∀ i,
      Sig (k + 1) ((N × N) × N) {q | (q.1.1, row q.2 i) ∉ R} := fun R hR i =>
    pre (k + 1) (fun q : (N × N) × N => (q.1.1, row q.2 i))
      ((continuous_fst.comp continuous_fst).prodMk (cr i)) _ (succ k hR)
  refine ⟨{x | ∃ y w, (∀ z, (r z y ∨ z = y) ↔ ∃ i, row w i = z) ∧ (x, y) ∈ P ∧
      ∀ i, row w i = y ∨ (x, row w i) ∉ Q},
    {x | ∃ y w, (∀ z, (r z y ∨ z = y) ↔ ∃ i, row w i = z) ∧ (x, y) ∈ Q ∧
      ∀ i, (x, row w i) ∉ P}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine proj (k + 1) _ (proj (k + 1) (X := N × N) (fun q w => _) ?_)
    refine and' _ hG' (and' _ (h1 P hP) (all _ _ fun i => or' _ ?_ (h2 Q hQ i)))
    exact mono (Nat.zero_le _) (closed0 (isClosed_eq (cr i) (by fun_prop)))
  · refine proj (k + 1) _ (proj (k + 1) (X := N × N) (fun q w => _) ?_)
    exact and' _ hG' (and' _ (h1 Q hQ) (all _ _ fun i => h2 P hP i))
  · rintro x ⟨y, w, -, h, -⟩
    exact ⟨y, h⟩
  · rintro x ⟨y, w, -, h, -⟩
    exact ⟨y, h⟩
  · apply Set.Subset.antisymm
    · rintro x (⟨y, w, -, h, -⟩ | ⟨y, w, -, h, -⟩)
      · exact Or.inl ⟨y, h⟩
      · exact Or.inr ⟨y, h⟩
    · intro x hx
      have hne : {y | (x, y) ∈ P ∨ (x, y) ∈ Q}.Nonempty := by
        rcases hx with ⟨y, h⟩ | ⟨y, h⟩
        · exact ⟨y, Or.inl h⟩
        · exact ⟨y, Or.inr h⟩
      obtain ⟨y, hy, hmin⟩ := hw.wf.has_min _ hne
      obtain ⟨w, hw'⟩ := hen y
      by_cases hyP : (x, y) ∈ P
      · refine Or.inl ⟨y, w, hw', hyP, fun i => ?_⟩
        rcases (hw' (row w i)).2 ⟨i, rfl⟩ with h | h
        · exact Or.inr fun h' => hmin _ (Or.inr h') h
        · exact Or.inl h
      · refine Or.inr ⟨y, w, hw', hy.resolve_left hyP, fun i => ?_⟩
        rcases (hw' (row w i)).2 ⟨i, rfl⟩ with h | h
        · exact fun h' => hmin _ (Or.inl h') h
        · rwa [h]
  · refine Set.disjoint_left.2 ?_
    rintro x ⟨y, w, hw1, hyP, h1⟩ ⟨y', w', hw2, hyQ, h2⟩
    have hlt : r y' y := by
      rcases trichotomous_of r y y' with h | h | h
      · obtain ⟨i, hi⟩ := (hw2 y).1 (Or.inl h)
        exact absurd hyP (hi ▸ h2 i)
      · obtain ⟨i, hi⟩ := (hw2 y).1 (Or.inr h)
        exact absurd hyP (hi ▸ h2 i)
      · exact h
    obtain ⟨i, hi⟩ := (hw1 y').1 (Or.inl hlt)
    rcases h1 i with h | h
    · rw [hi] at h
      subst h
      exact irrefl_of r _ hlt
    · rw [hi] at h
      exact h hyQ

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_311190.main := by
  refine ⟨OMA_Helpers.partSig, OMA_Helpers.partPi, fun m r hg n hm hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := OMA_Helpers.red m r hg k hm
  exact ⟨h, OMA_Helpers.partSig _ h⟩
