import OMAReductions.R_mo_194281_R1_H2_R1

/-!
Source https://mathoverflow.net/questions/194281
Statement by @DerDomme, first split by @EN1AK, collision problem by @qixingyiguan.
Proof for @mjkang-estrella.

For each coordinate i, look up the unique member of D containing the point
with coordinate i changed to top. Stop at the first i for which that member
contains the original point. This search stops on the entire required part
of the space. Record the boxes seen, and also the finite coordinate values
at failed tests. Each resulting record describes a basic box.
-/

namespace FaceSearch

open Set OMA.S_mo_194281

abbrev Point := ℕ → WithTop ℕ

-- Compare isBasic_inter in the proof for countable covers.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c5f4a3d638e07b42c7b407a5bf4812a2de5bd6/proofs/mo-194281.R1.H1.lean (via LTS Wiki)
lemma basicInter {U V : Set (WithTop ℕ)} (hu : IsBasic U) (hv : IsBasic V)
    {t : WithTop ℕ} (ht : t ∈ U ∩ V) : IsBasic (U ∩ V) := by
  rcases hu with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have h := ht.2
    rw [mem_singleton_iff.mp ht.1] at h
    exact Or.inl ⟨a, inter_eq_left.mpr (singleton_subset_iff.mpr h)⟩
  rcases hv with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have h := ht.1
    rw [mem_singleton_iff.mp ht.2] at h
    exact Or.inl ⟨b, inter_eq_right.mpr (singleton_subset_iff.mpr h)⟩
  · refine Or.inr ⟨max a b, ?_⟩
    ext y
    cases y with
    | top => simp
    | coe k => simp only [mem_inter_iff, mem_ofPred_eq, Nat.cast_withTop, WithTop.coe_le_coe, max_le_iff]

lemma boxInter {B C : Set Point} {x : Point} (hb : IsBasicBox B) (hc : IsBasicBox C)
    (hx : x ∈ B) (hy : x ∈ C) : IsBasicBox (B ∩ C) := by
  obtain ⟨U, hu, rfl⟩ := hb
  obtain ⟨V, hv, rfl⟩ := hc
  refine ⟨fun i => U i ∩ V i, fun i => basicInter (hu i) (hv i)
    (t := x i) ⟨hx i trivial, hy i trivial⟩, ?_⟩
  ext y
  simp [Set.mem_pi, forall_and]

lemma cylinder {B : Set Point} (hb : IsBasicBox B) {x : Point} {i : ℕ}
    (hx : Function.update x i ⊤ ∈ B) {S : Set (WithTop ℕ)} (hs : IsBasic S) :
    IsBasicBox {y : Point | y i ∈ S ∧ Function.update y i ⊤ ∈ B} := by
  obtain ⟨U, hu, rfl⟩ := hb
  have ht : ⊤ ∈ U i := by simpa using hx i trivial
  refine ⟨Function.update U i S, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · simpa [h] using hs
    · simpa [Function.update_of_ne h] using hu j
  · ext y
    constructor
    · rintro ⟨hy, h⟩ j hj
      by_cases e : j = i
      · simpa [e] using hy
      · simpa [Function.update_of_ne e] using h j hj
    · intro h
      refine ⟨by simpa using h i trivial, ?_⟩
      intro j hj
      by_cases e : j = i
      · simpa [e] using ht
      · simpa [Function.update_of_ne e] using h j hj

variable (F : Point → ℕ → Set Point)

def prefixCell (x : Point) (n : ℕ) : Set Point :=
  {y | ∀ i < n, y i = x i ∧ F y i = F x i}

def stops (x : Point) (n : ℕ) : Prop := x ∈ F x n ∧ ∀ i < n, x ∉ F x i

def piece (x : Point) (n : ℕ) : Set Point :=
  (F x n ∩ {y | F y n = F x n}) ∩ prefixCell F x n

lemma prefixSelf (x : Point) (n : ℕ) : x ∈ prefixCell F x n :=
  fun _ _ => ⟨rfl, rfl⟩

variable (hf : ∀ x i, IsBasicBox (F x i))
  (hit : ∀ x i, Function.update x i ⊤ ∈ F x i)
  (test : ∀ x y i, F y i = F x i ↔ Function.update y i ⊤ ∈ F x i)

include hf hit test in
lemma prefixBasic (x : Point) (n : ℕ) (h : ∀ i < n, x ∉ F x i) :
    IsBasicBox (prefixCell F x n) := by
  induction n with
  | zero =>
    exact ⟨fun _ => {v | (↑(0 : ℕ) : WithTop ℕ) ≤ v}, fun _ => Or.inr ⟨0, rfl⟩,
      by ext y; simp [prefixCell]⟩
  | succ n ih =>
    have hn : x n ≠ ⊤ := by
      intro e
      apply h n (by omega)
      simpa [← e] using hit x n
    have hs : IsBasic {x n} := Or.inl ⟨(x n).untop hn, congrArg (fun t : WithTop ℕ => ({t} : Set (WithTop ℕ))) (WithTop.coe_untop (x n) hn).symm⟩
    have eq : prefixCell F x (n+1) = prefixCell F x n ∩
        {y : Point | y n ∈ ({x n} : Set (WithTop ℕ)) ∧ Function.update y n ⊤ ∈ F x n} := by
      ext y
      simp only [prefixCell, mem_ofPred_eq, Nat.forall_lt_succ_right, mem_inter_iff,
        mem_singleton_iff, test]
    rw [eq]
    exact boxInter (ih (fun i hi => h i (by omega))) (cylinder (hf x n) (hit x n) hs)
      (prefixSelf F x n) ⟨rfl, hit x n⟩

include hf hit test in
lemma pieceBasic {x : Point} {n : ℕ} (h : stops F x n) : IsBasicBox (piece F x n) := by
  have hc : IsBasicBox {y | F y n = F x n} := by
    have he : {y | F y n = F x n} =
        {y : Point | y n ∈ (univ : Set (WithTop ℕ)) ∧ Function.update y n ⊤ ∈ F x n} := by
      ext y
      simp [test]
    rw [he]
    exact cylinder (hf x n) (hit x n) (Or.inr ⟨0, by ext; simp⟩)
  exact boxInter (boxInter (hf x n) hc h.1 rfl) (prefixBasic F hf hit test x n h.2)
    ⟨h.1, rfl⟩ (prefixSelf F x n)

include hf hit in
lemma transfer {x y : Point} {n : ℕ} (h : stops F x n) (hy : y ∈ piece F x n) :
    stops F y n ∧ F x n = F y n ∧ piece F x n = piece F y n := by
  have he : F y n = F x n := hy.1.2
  have hp : ∀ i < n, y i = x i ∧ F y i = F x i := hy.2
  refine ⟨⟨he.symm ▸ hy.1.1, ?_⟩, he.symm, ?_⟩
  · intro i hi hyi
    obtain ⟨hval, hbox⟩ := hp i hi
    rw [hbox] at hyi
    apply h.2 i hi
    have hxi := hit x i
    obtain ⟨U, _, hu⟩ := hf x i
    rw [hu] at hxi hyi ⊢
    intro j hj
    by_cases e : j = i
    · subst j
      rw [← hval]
      exact hyi i hj
    · simpa [Function.update_of_ne e] using hxi j hj
  · unfold piece
    rw [he]
    have hpre : prefixCell F x n = prefixCell F y n := by
      ext z
      exact forall_congr' fun i => forall_congr' fun hi => by rw [(hp i hi).1, (hp i hi).2]
    rw [hpre]

lemma uniqueStop {x : Point} {m n : ℕ} (hm : stops F x m) (hn : stops F x n) : m = n :=
  le_antisymm (le_of_not_gt fun e => hm.2 n e hn.1) (le_of_not_gt fun e => hn.2 m e hm.1)

end FaceSearch

open Set FaceSearch

theorem OMA.solution : OMA.R_mo_194281_R1_H2_R1.H2 := by
  classical
  intro D basic cover sep
  have existsBox (x : Point) (i : ℕ) :
      ∃ B ∈ D, Function.update x i ⊤ ∈ B :=
    mem_sUnion.mp (cover _ ⟨i, Function.update_self ..⟩)
  choose F hD hit using existsBox
  have hf := fun x i => basic _ (hD x i)
  have test : ∀ x y i, F y i = F x i ↔ Function.update y i ⊤ ∈ F x i := by
    intro x y i
    refine ⟨fun he => he ▸ hit y i, fun hy => ?_⟩
    by_contra ne
    exact (sep _ (hD y i) _ (hD x i) ne).2 _ ⟨hit y i, hy⟩ i (Function.update_self ..)
  let E : Set Point → Set (Set Point) :=
    fun B => {U | ∃ x n, stops F x n ∧ F x n = B ∧ piece F x n = U}
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · rintro _ _ _ ⟨x, n, hs, rfl, rfl⟩
    exact ⟨pieceBasic F hf hit test hs, fun _ h => h.1.1⟩
  · intro B hb x hx hxTop
    obtain ⟨k, hk⟩ := hxTop
    have hex : ∃ n, x ∈ F x n := by
      refine ⟨k, ?_⟩
      simpa [← hk] using hit x k
    let n := Nat.find hex
    have hs : stops F x n := ⟨Nat.find_spec hex, fun _ hi => Nat.find_min hex hi⟩
    have he : F x n = B := by
      by_contra ne
      exact (sep _ (hD x n) _ hb ne).2 x ⟨hs.1, hx⟩ k hk
    exact mem_sUnion.mpr ⟨piece F x n, ⟨x, n, hs, he, rfl⟩, ⟨hs.1, rfl⟩, prefixSelf F x n⟩
  · rintro B _ _ ⟨x, n, hs, _, rfl⟩ _ ⟨y, m, ht, _, rfl⟩ ne
    refine disjoint_left.mpr fun z hz hz' => ne ?_
    obtain ⟨sn, _, en⟩ := transfer F hf hit hs hz
    obtain ⟨sm, _, em⟩ := transfer F hf hit ht hz'
    rw [en, em, uniqueStop F sn sm]
  · intro A _ B _ ne z _
    by_cases ha : z ∈ ⋃₀ E A
    · right
      intro hb
      obtain ⟨_, ⟨x, n, hs, ea, rfl⟩, hx⟩ := mem_sUnion.mp ha
      obtain ⟨_, ⟨y, m, ht, eb, rfl⟩, hy⟩ := mem_sUnion.mp hb
      obtain ⟨sn, en, _⟩ := transfer F hf hit hs hx
      obtain ⟨sm, em, _⟩ := transfer F hf hit ht hy
      exact ne (by rw [← ea, ← eb, en, em, uniqueStop F sn sm])
    · exact Or.inl ha
