import OMAStatements.S_mo_115479

theorem OMA.solution : type_of% @OMA.S_mo_115479.main := by
  grind

namespace OMA.S_mo_115479.Tests

variable {n : ℕ}

private def diff (i j : Fin n) : Test n :=
  fun r => (if r = i then 1 else 0) - (if r = j then 1 else 0)

private theorem diff_ne {i j : Fin n} (hij : i ≠ j) : diff i j ≠ 0 := by
  intro h
  have he := congrFun h i
  simp [diff, hij] at he

private theorem mem_diff (u : Row n) (i j : Fin n) : u ∈ zeros (diff i j) ↔ u i = u j := by
  simp [zeros, diff, sub_mul, Finset.sum_sub_distrib, ite_mul, sub_eq_zero]
  unfold signs
  cases u i <;> cases u j <;> norm_num

private theorem sep_range (M : Fin n → Row n) :
    Separates (Set.range M) ↔ Function.Injective (fun i r => M r i) := by
  constructor
  · intro h i j e
    apply h
    rintro _ ⟨r,rfl⟩
    exact congrFun e r
  · intro h i j e
    exact h (funext fun r => e _ (Set.mem_range_self r))

/-- Select at most n rows spanning S over the rationals, padding by repetitions.
An integer form vanishes on this square input exactly when it vanishes on S. -/
private theorem sample {S : Set (Row n)} (hs : S.Nonempty) :
    ∃ M : Fin n → Row n, Set.range M ⊆ S ∧
      ∀ k : Test n, Set.range M ⊆ zeros k → S ⊆ zeros k := by
  classical
  let V := signs '' S
  let d := Module.finrank ℚ (Submodule.span ℚ V)
  have hd : d ≤ n := by
    simpa [Module.finrank_pi] using (Submodule.span ℚ V).finrank_le
  obtain ⟨f,hf,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ V
  choose g hg he using (show ∀ i : Fin d, ∃ u ∈ S, signs u = f i from hf)
  obtain ⟨u,hu⟩ := hs
  let M := fun i : Fin n => if h : i.val < d then g ⟨i.val,h⟩ else u
  refine ⟨M, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    unfold M
    split
    · apply hg
    exact hu
  intro k hk v hv
  have hmem : signs v ∈ Submodule.span ℚ (Set.range f) := by
    rw [hspan]
    exact Submodule.subset_span ⟨v,hv,rfl⟩
  change (∑ i, (k i : ℚ) * signs v i) = 0
  refine Submodule.span_induction (p := fun w _ => ∑ i, (k i : ℚ) * w i = 0) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨i,rfl⟩
    rw [← he i]
    have hm : M (Fin.castLE hd i) = g i := by simp [M]
    exact hk ⟨_,hm⟩
  · simp
  · intro x y _ _ hx hy
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  · intro c x _ hx
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (↑(k _) : ℚ) c, ← Finset.mul_sum,
      hx, mul_zero]

private theorem extend_section {S : Set (Row n)} (hs : S.Nonempty)
    (k : Test n) (hk : k ≠ 0) (h : S ⊆ zeros k) :
    ∃ U, Section U ∧ S ⊆ U := by
  classical
  let P := {U : Set (Row n) | S ⊆ U ∧ ∃ l : Test n, l ≠ 0 ∧ zeros l = U}
  obtain ⟨U,⟨hu,hw⟩,hm⟩ := (Set.toFinite P).exists_maximal ⟨zeros k,h,k,hk,rfl⟩
  exact ⟨U, ⟨hs.mono hu, hw, fun l hl he => hm ⟨hu.trans he,l,hl,rfl⟩ he⟩, hu⟩

theorem lower (F : Finset (Test n)) (hf : Universal F) : (eligible n).card ≤ F.card := by
  classical
  have hs : eligible n ⊆ F.image zeros := by
    intro S hS
    obtain ⟨⟨hne,⟨k,hk,hk'⟩,hmax⟩,hsep⟩ : Section S ∧ Separates S := by
      simpa [eligible, sections] using hS
    obtain ⟨M,hM,hspan⟩ := sample hne
    have hi : Separates (Set.range M) := by
      intro i j he
      exact hsep i j fun u hu => (mem_diff u i j).mp
        (hspan (diff i j) (fun v hv => (mem_diff v i j).mpr (he v hv)) hu)
    obtain ⟨l,hl,hl'⟩ := hf.2 M ((sep_range M).mp hi) ⟨k,hk,by rwa [hk']⟩
    have he := hspan l hl'
    exact Finset.mem_image.mpr ⟨l,hl,Set.Subset.antisymm (hmax l (hf.1 l hl) he) he⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem optimum (hn : 0 < n) :
    ∃ F : Finset (Test n), Universal F ∧ F.card = (eligible n).card := by
  classical
  have hw : ∀ S : Set (Row n), S ∈ eligible n → ∃ k : Test n, k ≠ 0 ∧ zeros k = S := by
    intro S hS
    simp [eligible, sections] at hS
    exact hS.1.2.1
  choose! f hne he using hw
  let F := (eligible n).image f
  have hf : Universal F := by
    constructor
    · intro k hk
      obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hk
      exact hne S hS
    rintro M hi ⟨k,hk,h⟩
    obtain ⟨S,hS,hs⟩ := extend_section ⟨_,Set.mem_range_self (f := M) ⟨0,hn⟩⟩ k hk h
    have hsep : Separates S :=
      fun i j e => (sep_range M).mpr hi i j (fun u hu => e u (hs hu))
    have hel : S ∈ eligible n := by simp [eligible, sections,hS,hsep]
    exact ⟨f S, Finset.mem_image_of_mem _ hel, by rwa [he S hel]⟩
  exact ⟨F,hf,le_antisymm Finset.card_image_le (lower F hf)⟩

private def flip (i : Fin n) : Row n := fun j => decide (j ≠ i)

private theorem diag_max {i j : Fin n} (hij : i ≠ j) : Section (zeros (diff i j)) := by
  let u : Row n := fun _ => true
  have hu : u ∈ zeros (diff i j) := (mem_diff ..).mpr rfl
  refine ⟨⟨u,hu⟩, ⟨_,diff_ne hij,rfl⟩, ?_⟩
  intro k hk hs
  have hsum : (∑ r, (k r : ℚ)) = 0 := by
    simpa [zeros,u,signs] using hs hu
  have hz (r : Fin n) (hi : r ≠ i) (hj : r ≠ j) : k r = 0 := by
    have e : flip r ∈ zeros k := hs ((mem_diff ..).mpr (by simp [flip,hi.symm,hj.symm]))
    have d (t) : (k t : ℚ) * signs (flip r) t =
        (k t : ℚ) - (if t = r then (2 : ℚ) * k t else 0) := by
      by_cases h : t = r <;> simp [signs,flip,h]; ring
    simp only [zeros,Set.mem_ofPred_eq,d,Finset.sum_sub_distrib,hsum,Finset.sum_ite_eq',
      Finset.mem_univ,if_true] at e
    exact_mod_cast (show (k r : ℚ) = 0 by linarith)
  have pair (w : Fin n → ℚ) :
      ∑ r, (k r : ℚ) * w r = k i * w i + k j * w j := by
    have hp (r) : (k r : ℚ) * w r =
        (if r = i then (k i : ℚ) * w i else 0) + (if r = j then (k j : ℚ) * w j else 0) := by
      by_cases hi : r = i
      · simp [hi,hij]
      by_cases hj : r = j
      · simp [hj,hij.symm]
      simp [hi,hj,hz r hi hj]
    rw [Finset.sum_congr rfl (fun r _ => hp r), Finset.sum_add_distrib]
    simp
  have hki : (k i : ℚ) + k j = 0 := by simpa [hsum] using (pair (fun _ => 1)).symm
  have hne : (k i : ℚ) ≠ 0 := by
    intro e
    have ei : k i = 0 := by exact_mod_cast e
    have ej : k j = 0 := by exact_mod_cast (show (k j : ℚ) = 0 by linarith)
    apply hk
    funext r
    by_cases h : r = i
    · exact h.symm ▸ ei
    by_cases g : r = j
    · exact g.symm ▸ ej
    exact hz r h g
  intro v hv
  change ∑ r, (k r : ℚ) * signs v r = 0 at hv
  rw [pair, show (k j : ℚ) = -k i by linarith, neg_mul, ← sub_eq_add_neg, ← mul_sub] at hv
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hne)
  apply (mem_diff ..).mpr
  unfold signs at eq
  cases hi : v i <;> cases hj : v j <;> simp [hi,hj] at eq ⊢ <;> linarith

private def diag (p : Finset (Fin n)) : Set (Row n) :=
  {u | ∀ i ∈ p, ∀ j ∈ p, u i = u j}

private theorem diag_pair (i j : Fin n) : diag {i,j} = zeros (diff i j) := by
  ext u
  simp [diag,mem_diff,eq_comm (a := u j) (b := u i)]

private theorem diag_inj {p q : Finset (Fin n)} (hp : p.card = 2) (hq : q.card = 2)
    (he : diag p = diag q) : p = q := by
  have detect {s : Finset (Fin n)} (hs : s.card = 2) (r : Fin n) :
      flip r ∈ diag s ↔ r ∉ s := by
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hs
    rw [diag_pair,mem_diff]
    by_cases hi : r = i
    · simp [flip,hi,hij.symm]
    by_cases hj : r = j
    · simp [flip,hj,hij]
    simp [flip,hi,hj,Ne.symm hi,Ne.symm hj]
  ext r
  rw [← not_iff_not, ← detect hp, ← detect hq, he]

open Classical in
theorem excluded (n : ℕ) :
    ((sections n).filter (fun S => ¬ Separates S)).card = n.choose 2 := by
  let P := Finset.univ.powersetCard 2 (α := Fin n)
  have he : (sections n).filter (fun S => ¬ Separates S) = P.image diag := by
    ext S
    simp only [sections, Finset.mem_filter, Finset.mem_univ, true_and, P,
      Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨⟨_,_,hm⟩, hn⟩
      unfold Separates at hn
      push Not at hn
      obtain ⟨i,j,h,hij⟩ := hn
      have hs : S ⊆ zeros (diff i j) := fun v hv => (mem_diff ..).mpr (h v hv)
      refine ⟨{i,j}, by simp [hij], ?_⟩
      rw [diag_pair]
      exact Set.Subset.antisymm (hm _ (diff_ne hij) hs) hs
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hp
      rw [diag_pair]
      exact ⟨diag_max hij, fun h => hij (h i j fun u hu => (mem_diff ..).mp hu)⟩
  rw [he, Finset.card_image_iff.mpr (show Set.InjOn diag (P : Set (Finset (Fin n))) from
    fun _ hp _ hq => diag_inj (Finset.mem_powersetCard.mp hp).2
      (Finset.mem_powersetCard.mp hq).2)]
  simp [P, Finset.card_powersetCard]

private theorem antipodal {S : Set (Row n)} (hs : Section S) (u : Row n) :
    (fun i => !(u i)) ∈ S ↔ u ∈ S := by
  obtain ⟨k,_,rfl⟩ := hs.2.1
  have he (i) : signs (fun j => !(u j)) i = -signs u i := by
    unfold signs
    cases hx : u i <;> simp [hx]
  simp only [zeros, Set.mem_ofPred_eq, he, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]

/-- In the chart, the zeroth coefficient is the constant term. -/
theorem affine_chart {d : ℕ} {S : Set (Row (d+1))} (hs : Section S) :
    ∃ k : Test (d+1), k ≠ 0 ∧ ∀ u : Row d,
      Fin.cons true u ∈ S ↔ (k 0 : ℚ) + ∑ i : Fin d, (k i.succ : ℚ) * signs u i = 0 := by
  obtain ⟨k,hk,rfl⟩ := hs.2.1
  refine ⟨k,hk,fun u => ?_⟩
  simp [zeros, Fin.sum_univ_succ, signs]

theorem chart (d : ℕ) : h d = (sections (d+1)).card := by
  classical
  apply Finset.card_image_iff.mpr
  intro S hs T ht he
  have hs' : Section S := by simpa [sections] using hs
  have ht' : Section T := by simpa [sections] using ht
  have eq (u : Row (d+1)) (hu : u 0 = true) : u ∈ S ↔ u ∈ T := by
    have e : {v ∈ S | v 0 = true} = {v ∈ T | v 0 = true} := he
    simpa [hu] using Set.ext_iff.mp e u
  ext u
  cases h0 : u 0 with
  | true => exact eq u h0
  | false =>
    rw [← antipodal hs' u, ← antipodal ht' u]
    exact eq _ (by simp [h0])

/-- The exact minimum, with one integer normal per eligible section.
This includes d = 0 (one input column). -/
theorem minimum (d : ℕ) :
    IsLeast {m : ℕ | ∃ F : Finset (Test (d+1)), Universal F ∧ F.card = m}
      (h d - (d+1).choose 2) := by
  classical
  have he : (eligible (d+1)).card = h d - (d+1).choose 2 := by
    have hcount := Finset.card_filter_add_card_filter_not (s := sections (d+1)) Separates
    rw [excluded, ← chart] at hcount
    unfold eligible
    omega
  rw [← he]
  refine ⟨optimum (Nat.succ_pos d), ?_⟩
  rintro _ ⟨F,hF,rfl⟩
  exact lower F hF

theorem dimension_one : Universal (∅ : Finset (Test 1)) := by
  refine ⟨by simp, ?_⟩
  rintro M _ ⟨k,hk,he⟩
  have h := he (Set.mem_range_self (f := M) 0)
  simp [zeros, signs] at h
  apply (hk _).elim
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  split at h <;> simpa using h

end OMA.S_mo_115479.Tests

/-!
## Counting maximal sections (MO 115479, answer #167072)

The branch invariant tracks a basis of integer normals without dividing.
A sign row either imposes a new independent constraint or is already forced.
An exclusion that later becomes forced closes the branch. Thus every section
has exactly one path. The optimized counter updates evaluations, not normals.
The companion numerical checks in examples/mo-115479 use the compiler.
-/


namespace OMA.S_mo_115479.Tests
namespace Calc
variable {n : ℕ}
def dot (b w : Test n) : ℤ := ∑ i, b i * w i
def vec (u : Row n) : Test n := fun i => if u i then 1 else -1
theorem mem (u : Row n) (b : Test n) : u ∈ zeros b ↔ dot b (vec u) = 0 := by
  have e (i : Fin n) : signs u i = (vec u i : ℚ) := by simp [signs,vec]
  simp only [zeros, Set.mem_ofPred_eq, e, dot]
  norm_cast

/-- Fraction-free elimination by 2 × 2 minors. No division during the search. -/
def elim (a b : Test n) (x : Test n) : Test n :=
  fun j => dot a x * b j - dot b x * a j

theorem de (a b x w : Test n) :
    dot (elim a b x) w = dot a x * dot b w - dot b x * dot a w := by
  simp only [dot,elim,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]

theorem dr (a b x w : Test n) :
    dot w (elim a b x) = dot a x * dot w b - dot b x * dot w a := by
  have e (p q : Test n) : dot p q = dot q p := by simp [dot,mul_comm]
  rw [e w, de, e b w, e a w]

theorem detects {a : Test n} (ha : a ≠ 0) : ∃ u, dot a (vec u) ≠ 0 := by
  by_contra! h
  apply ha
  funext i
  have h₁ := h (fun _ => true)
  have h₂ := h (fun j => decide (j ≠ i))
  have e (j : Fin n) : a j * vec (fun r => decide (r ≠ i)) j =
      a j - (if j = i then 2 * a j else 0) := by
    by_cases hj : j = i <;> simp [vec,hj]; ring
  simp [dot,vec] at h₁
  simp only [dot,e,Finset.sum_sub_distrib,h₁,Finset.sum_ite_eq',Finset.mem_univ,if_true] at h₂
  change a i = 0
  omega

abbrev Mat (n : ℕ) := Fin n → Test n
variable {A : Finset (Fin n)} {B : Mat n} {T S : Set (Row n)}
structure Good (A : Finset (Fin n)) (B : Mat n) (T : Set (Row n)) : Prop where
  live : A.Nonempty
  pos : A.card = 1 → T.Nonempty
  diag : ∀ i ∈ A, B i i ≠ 0
  off : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → B i j = 0
  van : ∀ i ∈ A, T ⊆ zeros (B i)
  force : ∀ k : Test n, T ⊆ zeros k → ∀ w, (∀ i ∈ A, dot (B i) w = 0) → dot k w = 0

def flat (A : Finset (Fin n)) (B : Mat n) (u : Row n) : Prop :=
  ∀ i ∈ A, dot (B i) (vec u) = 0
instance (A : Finset (Fin n)) (B : Mat n) (u : Row n) : Decidable (flat A B u) := by
  unfold flat
  infer_instance

theorem forced (g : Good A B T) (s : Section S) (t : T ⊆ S)
    {u} (f : flat A B u) : u ∈ S := by
  obtain ⟨k,_,rfl⟩ := s.2.1
  exact (mem ..).mpr (g.force k t _ f)


def tab (B : Mat n) : Vector (Vector ℤ n) n :=
  Vector.ofFn fun i => Vector.ofFn (B i)
def read (t : Vector (Vector ℤ n) n) : Mat n := fun i j => t[i.val][j.val]
theorem read_tab (B : Mat n) : read (tab B) = B := by
  funext i j; simp [read,tab]

def step (B : Mat n) (u : Row n) (p : Fin n) : Mat n :=
  let x := vec u
  fun i => elim (B p) (B i) x
theorem step_eq (B : Mat n) (u : Row n) (p i : Fin n) :
    step B u p i = elim (B p) (B i) (vec u) := by rfl

theorem dc (a b : Test n) : dot a b = dot b a := by simp [dot,mul_comm]

theorem advance (g : Good A B T) (big : A.card ≠ 1) {p} (hp : p ∈ A)
    {u} (hu : dot (B p) (vec u) ≠ 0) :
    Good (A.erase p) (step B u p) (insert u T) := by
  constructor
  · have h := Finset.card_pos.mpr g.live
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hp]
    omega
  · exact fun _ => ⟨u,Set.mem_insert _ _⟩
  · intro i hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    rw [step_eq]
    simp [elim,g.off p hp i hi hne.symm,hu,g.diag i hi]
  · intro i hi j hj ne
    obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
    rw [step_eq]
    simp [elim,g.off p hp j hj hn.symm,g.off i (Finset.mem_erase.mp hi).2 j hj ne]
  · intro i hi v hv
    rw [step_eq,mem,de]
    rcases hv with rfl | hv
    · ring
    rw [(mem ..).mp (g.van p hp hv), (mem ..).mp (g.van i (Finset.mem_erase.mp hi).2 hv)]
    ring
  · intro k hk w hw
    have e := g.force k (Set.Subset.trans (Set.subset_insert _ _) hk) (elim (vec u) w (B p)) (by
      intro i hi
      rw [dr,dc (vec u) (B p),dc w (B p)]
      by_cases h : i = p
      · subst i; ring
      have f := hw i (Finset.mem_erase.mpr ⟨h,hi⟩)
      rw [step_eq,de] at f
      rw [mul_comm (dot (B p) w),f])
    rw [dr,dc (vec u) (B p),(mem ..).mp (hk (Set.mem_insert _ _)),mul_zero,sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hu

theorem more (g : Good A B T) (big : A.card ≠ 1) (s : Section S) :
    ∃ u ∈ S, ¬ flat A B u := by
  by_contra! h
  obtain ⟨p,hp⟩ := g.live
  have ne : B p ≠ 0 := fun e => g.diag p hp (congrFun e p)
  obtain ⟨u,hu⟩ := detects ne
  have a := advance g big hp hu
  obtain ⟨i,hi⟩ := a.live
  have sub : S ⊆ zeros (step B u p i) := by
    intro v hv
    rw [step_eq,mem,de,h v hv p hp,h v hv i (Finset.mem_erase.mp hi).2]
    ring
  have su := s.2.2 _ (fun e => a.diag i hi (congrFun e i)) sub
    (a.van i hi (Set.mem_insert _ _))
  exact hu (h u su p hp)

theorem last (g : Good A B T) (one : A.card = 1) {p} (hp : p ∈ A) :
    Section (zeros (B p)) := by
  have hn : B p ≠ 0 := fun e => g.diag p hp (congrFun e p)
  refine ⟨(g.pos one).mono (g.van p hp),⟨_,hn,rfl⟩,?_⟩
  intro k hk sub u hu
  by_contra h
  obtain ⟨v,hv⟩ := detects hk
  apply hv
  have f := g.force k ((g.van p hp).trans sub) (elim (vec u) (vec v) (B p)) (by
    intro i hi
    have he : i = p := (Finset.card_le_one.mp one.le) i hi p hp
    rw [he,dr,dc (vec u) (B p),dc (vec v) (B p)]
    ring)
  rw [dr,dc (vec u) (B p),(mem ..).mp hu,mul_zero,sub_zero] at f
  exact (mul_eq_zero.mp f).resolve_left (mt (mem ..).mpr h)

def piv (A : Finset (Fin n)) (B : Mat n) (u : Row n) :=
  A.filter fun i => dot (B i) (vec u) ≠ 0

/-- Include or exclude each chart row. A forced row has no exclusion branch. -/
def walk (A : Finset (Fin n)) (B : Mat n) (no : List (Row n)) (todo : List (Row n)) :
    List (Test n) :=
  if ∃ u ∈ no, flat A B u then []
  else if h : A.card = 1 then [B (A.min' (Finset.card_pos.mp (by omega)))]
  else match todo with
  | [] => []
  | u :: us =>
    if hp : (piv A B u).Nonempty then
      let p := (piv A B u).min' hp
      walk (A.erase p) (read (tab (step B u p))) no us ++ walk A B (u :: no) us
    else walk A B no us
termination_by structural todo

open Classical in
noncomputable def pool (T : Set (Row n)) (no : List (Row n)) :=
  (sections n).filter fun S => T ⊆ S ∧ ∀ v ∈ no, v ∉ S

theorem pool_mem {no : List (Row n)} :
    S ∈ pool T no ↔ Section S ∧ T ⊆ S ∧ ∀ v ∈ no, v ∉ S := by
  classical
  simp [pool,sections]

def Covers (A : Finset (Fin n)) (B : Mat n) (T : Set (Row n)) (no todo : List (Row n)) :=
  ∀ S ∈ pool T no, ∀ v ∈ S, ¬flat A B v → v ∈ todo ∨
    (fun i => !(v i)) ∈ todo

theorem negflat (A : Finset (Fin n)) (B : Mat n) (v : Row n) :
    flat A B (fun i => !(v i)) ↔ flat A B v := by
  have e (i) : vec (fun j => !(v j)) i = -vec v i := by
    unfold vec; cases h : v i <;> simp [h]
  simp only [flat,dot,e,mul_neg,Finset.sum_neg_distrib,neg_eq_zero]

theorem split_pool (T : Set (Row n)) (no : List (Row n)) (u : Row n) :
    pool (insert u T) no ∪ pool T (u :: no) = pool T no ∧
    Disjoint (pool (insert u T) no) (pool T (u :: no)) := by
  classical
  constructor
  · ext S
    simp only [Finset.mem_union,pool_mem,Set.insert_subset_iff,List.forall_mem_cons]
    tauto
  · rw [Finset.disjoint_left]
    intro S h k
    exact (pool_mem.mp k).2.2 u (by simp) ((pool_mem.mp h).2.1 (Set.mem_insert _ _))

open Classical in
theorem correct (todo no : List (Row n)) (g : Good A B T) (c : Covers A B T no todo) :
    (walk A B no todo).length = (pool T no).card ∧
    ((walk A B no todo).map zeros).toFinset = pool T no := by
  induction todo generalizing A B T no
  all_goals
    rw [walk]
    split
    · rename_i h
      obtain ⟨u,hu,fu⟩ := h
      have he : pool T no = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro S hs
        obtain ⟨s,t,r⟩ := pool_mem.mp hs
        exact r u hu (forced g s t fu)
      simp [he]
    rename_i ok
    split
    · rename_i one
      have ha : A.Nonempty := g.live
      let p := A.min' ha
      have hp : p ∈ A := A.min'_mem _
      have eq (i) (hi : i ∈ A) : i = p := Finset.card_le_one.mp one.le i hi p hp
      have he : pool T no = {zeros (B p)} := by
        ext S
        rw [pool_mem,Finset.mem_singleton]
        constructor
        · rintro ⟨s,t,_⟩
          have sub : zeros (B p) ⊆ S := by
            intro u hu
            apply forced g s t
            intro i hi
            rw [eq i hi]
            exact (mem ..).mp hu
          obtain ⟨k,hk,rfl⟩ := s.2.1
          exact Set.Subset.antisymm ((last g one hp).2.2 k hk sub) sub
        · rintro rfl
          refine ⟨last g one hp,g.van p hp,?_⟩
          intro u hu h
          apply ok
          refine ⟨u,hu,fun i hi => ?_⟩
          rw [eq i hi]
          exact (mem ..).mp h
      simp [he,p]
    rename_i big
  · have he : pool T no = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro S h
      obtain ⟨v,hv,f⟩ := more g big (pool_mem.mp h).1
      simpa using c S h v hv f
    simp [he]
  rename_i u us ih
  have aux {A' : Finset (Fin n)} {B' : Mat n} {T' : Set (Row n)} {ns}
      (inc : pool T' ns ⊆ pool T no)
      (lift : ∀ v, flat A B v → flat A' B' v)
      (out : ∀ S ∈ pool T' ns, u ∈ S → flat A' B' u) : Covers A' B' T' ns us := by
    intro S h v hv nf
    have o := c S (inc h) v hv (mt (lift v) nf)
    simp only [List.mem_cons] at o
    rcases o with (rfl | l) | (e | r)
    · exact (nf (out S h hv)).elim
    · exact Or.inl l
    · subst u
      exact (nf ((negflat ..).mp (out S h ((antipodal (pool_mem.mp h).1 v).mpr hv)))).elim
    · exact Or.inr r
  split
  · rename_i hp
    let p := (piv A B u).min' hp
    have ph : p ∈ piv A B u := Finset.min'_mem _ _
    obtain ⟨pa,pu⟩ := Finset.mem_filter.mp ph
    have next := advance g big pa pu
    obtain ⟨un,dis⟩ := split_pool T no u
    have l := ih no next (aux (un ▸ Finset.subset_union_left) (by
      intro v h i hi
      rw [step_eq,de,h p pa,h i (Finset.mem_erase.mp hi).2]
      ring) (by
      intro S _ _ i hi
      exact (mem ..).mp (next.van i hi (Set.mem_insert _ _))))
    have r := ih (u :: no) g (aux (un ▸ Finset.subset_union_right) (fun _ => id)
      (fun S h hv => ((pool_mem.mp h).2.2 u (by simp) hv).elim))
    simp only [read_tab]
    rw [List.length_append,l.1,r.1,← Finset.card_union_of_disjoint dis,un,
      List.map_append,List.toFinset_append,l.2,r.2,un]
    exact ⟨rfl,rfl⟩
  · rename_i hp
    exact ih no g (aux (Finset.Subset.refl _) (fun _ => id) (by
      intro _ _ _ i hi
      by_contra ne
      exact hp ⟨i,Finset.mem_filter.mpr ⟨hi,ne⟩⟩))

def start (n : ℕ) : Mat n := fun i j => if i = j then 1 else 0
def cube : (d : ℕ) → List (Row d)
  | 0 => [Fin.elim0]
  | d+1 => let l := cube d
           l.map (Fin.cons true) ++ l.map (Fin.cons false)
def rows (d : ℕ) : List (Row (d+1)) := (cube d).map (Fin.cons true)
def normals (d : ℕ) := walk Finset.univ (start (d+1)) [] (rows d)
end Calc
end OMA.S_mo_115479.Tests

namespace OMA.S_mo_115479.Tests.Calc
theorem allCube (d : ℕ) (v : Row d) : v ∈ cube d := by
  induction d with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ d ih =>
    have e : Fin.cons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
    simp only [cube,List.mem_append,List.mem_map]
    cases h : v 0 <;> rw [h] at e
    · exact Or.inr ⟨_,ih _,e⟩
    · exact Or.inl ⟨_,ih _,e⟩

open Classical in
theorem enumeration (d : ℕ) (hd : 0 < d) :
    (normals d).length = h d ∧ ((normals d).map zeros).toFinset = sections (d+1) := by
  have g : Good Finset.univ (start (d+1)) ∅ := by
    constructor
    · exact Finset.univ_nonempty
    · simp [hd.ne']
    · simp [start]
    · intro i _ j _ ne; simp [start,ne]
    · simp
    · intro k _ w hw
      have e : w = 0 := by
        funext i
        simpa [dot,start] using hw i (Finset.mem_univ _)
      simp [e,dot]
  have c : Covers Finset.univ (start (d+1)) ∅ [] (rows d) := by
    intro S _ v _ _
    have aux (w : Row (d+1)) (hw : w 0 = true) : w ∈ rows d := by
      apply List.mem_map.mpr
      refine ⟨Fin.tail w,allCube ..,?_⟩
      rw [← hw,Fin.cons_self_tail]
    cases h : v 0 with
    | true => exact Or.inl (aux _ h)
    | false => exact Or.inr (aux _ (by simp [h]))
  have e : pool (∅ : Set (Row (d+1))) [] = sections (d+1) := by simp [pool]
  rw [chart]
  simpa only [e,normals] using correct _ _ g c

def Minimum (n m : ℕ) := IsLeast {r : ℕ | ∃ F : Finset (Test n), Universal F ∧ F.card = r} m
theorem computed (d m : ℕ) (hd : 0 < d)
    (e : (normals d).length - (d+1).choose 2 = m) : Minimum (d+1) m := by
  rw [(enumeration d hd).1] at e
  rw [← e]
  exact minimum d
end OMA.S_mo_115479.Tests.Calc

namespace OMA.S_mo_115479.Tests.Calc
variable {n : ℕ}

def content (a : Test n) :=
  (List.finRange n).foldr (fun i t => Nat.gcd (a i).natAbs t) 0
theorem dvd_content (a : Test n) (m : ℕ) : m ∣ content a ↔ ∀ i, (m : ℤ) ∣ a i := by
  have aux (l : List (Fin n)) :
      m ∣ l.foldr (fun i t => Nat.gcd (a i).natAbs t) 0 ↔ ∀ i ∈ l, (m : ℤ) ∣ a i := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons,List.forall_mem_cons,Int.natCast_dvd,← ih]
      exact ⟨fun h => ⟨dvd_trans h (Nat.gcd_dvd_left ..),dvd_trans h (Nat.gcd_dvd_right ..)⟩,
        fun h => Nat.dvd_gcd h.1 h.2⟩
  simpa [content] using aux (List.finRange n)

def primitive (a : Test n) : Test n := fun i => a i / (content a : ℤ)

theorem primitive_spec (a : Test n) (ha : a ≠ 0) :
    content (primitive a) = 1 ∧ zeros (primitive a) = zeros a := by
  have div := (dvd_content a _).mp (dvd_refl _)
  have nz : content a ≠ 0 := by
    intro e
    apply ha
    funext i
    simpa [e] using div i
  have e (i) : (content a : ℤ) * primitive a i = a i := by
    rw [mul_comm]; exact Int.ediv_mul_cancel (div i)
  constructor
  · apply Nat.dvd_antisymm _ (one_dvd _)
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero nz)
    rw [mul_one,dvd_content]
    intro i
    rw [Nat.cast_mul]
    exact (mul_dvd_mul_left _ ((dvd_content (primitive a) _).mp (dvd_refl _) i)).trans
      (dvd_of_eq (e i))
  · ext u
    rw [mem,mem]
    have d : dot a (vec u) = (content a : ℤ) * dot (primitive a) (vec u) := by
      simp only [dot,Finset.mul_sum,← mul_assoc,e]
    rw [d]
    simp [nz]

def primitiveNormals (d : ℕ) := (normals d).map primitive

open Classical in
theorem primitive_enumeration (d : ℕ) (hd : 0 < d) :
    (primitiveNormals d).length = h d ∧
    ((primitiveNormals d).map zeros).toFinset = sections (d+1) ∧
    ∀ b ∈ primitiveNormals d, content b = 1 := by
  obtain ⟨l,s⟩ := enumeration d hd
  have spec (a) (ha : a ∈ normals d) := primitive_spec a (by
    intro e
    have hs : zeros a ∈ sections (d+1) := by
      rw [← s,List.mem_toFinset]; exact List.mem_map.mpr ⟨_,ha,rfl⟩
    obtain ⟨k,hk,he⟩ := (show Section (zeros a) by simpa [sections] using hs).2.1
    obtain ⟨u,hu⟩ := detects hk
    apply hu
    rw [← mem,he,e,mem]; simp [dot])
  refine ⟨by simpa [primitiveNormals] using l,?_,?_⟩
  · unfold primitiveNormals
    rw [List.map_map, List.map_congr_left (show ∀ a ∈ normals d, (zeros ∘ primitive) a = zeros a
      from fun a ha => (spec a ha).2)]
    exact s
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact (spec a ha).1
end OMA.S_mo_115479.Tests.Calc

namespace OMA.S_mo_115479.Tests.Calc
namespace Fast
abbrev V (n : Nat) := Vector Int n
variable {n : Nat}
def transform (a : V n) (p : Fin n) (b : V n) (i : Fin n) : Int :=
  a[p.val] * b[i.val] - a[i.val] * b[p.val]
def change (a : V n) (p : Fin n) (b : V n) : V n :=
  Vector.ofFn (transform a p b)
def bad (I : List (Fin n)) (no : List (V n)) : Bool :=
  no.any fun b => I.all fun i => b[i.val] == 0
/-- Each row stores its evaluations against the current normals. -/
def go (I : List (Fin n)) (no : List (V n)) (xs : List (V n)) : Nat :=
  if bad I no then 0
  else if I.length = 1 then 1
  else match xs with
  | [] => 0
  | a :: l =>
    let J := I.filter fun i => a[i.val] != 0
    if h : J ≠ [] then
      let p := J.head h
      let K := I.erase p
      let left := if no.any (fun b => K.all fun i => transform a p b i == 0) then 0
                  else go K (no.map (change a p)) (l.map (change a p))
      left + go I (a :: no) l
    else go I no l
termination_by xs.length
decreasing_by all_goals simp
end Fast
end OMA.S_mo_115479.Tests.Calc

namespace OMA.S_mo_115479.Tests.Calc
variable {n : ℕ}
def pack (B : Mat n) (v : Row n) : Fast.V n :=
  Vector.ofFn fun i => dot (B i) (vec v)
def count (d : ℕ) : ℕ :=
  Fast.go (List.finRange (d+1)) [] ((rows d).map (pack (start (d+1))))
end OMA.S_mo_115479.Tests.Calc

namespace OMA.S_mo_115479.Tests.Calc
variable {n : ℕ}
theorem skip (I : List (Fin n)) (no xs : List (Fast.V n)) (a : Fast.V n) (p : Fin n) :
    (if no.any (fun b => I.all fun i => Fast.transform a p b i == 0) then 0
     else Fast.go I (no.map (Fast.change a p)) (xs.map (Fast.change a p))) =
     Fast.go I (no.map (Fast.change a p)) (xs.map (Fast.change a p)) := by
  split
  · rename_i e
    have b : Fast.bad I (no.map (Fast.change a p)) := by
      simpa [Fast.bad,List.any_map,Function.comp_def,Fast.change] using e
    rw [Fast.go.eq_def,if_pos b]
  · rfl

theorem update (B : Mat n) (v : Row n) (p : Fin n) :
    Fast.change (pack B v) p ∘ pack B = pack (step B v p) := by
  funext u
  apply Vector.ext
  intro i hi
  simp [Fast.change,Fast.transform,pack,step_eq,de,mul_comm]

theorem bad_iff (I : List (Fin n)) (B : Mat n) (no : List (Row n)) :
    Fast.bad I (no.map (pack B)) ↔ ∃ u ∈ no, flat I.toFinset B u := by
  simp [Fast.bad,List.any_map,Function.comp_def,flat,pack]

theorem headMin (J : List (Fin n)) (s : J.Pairwise (· < ·)) (h : J ≠ []) :
    ∀ i ∈ J, J.head h ≤ i := by
  cases J with
  | nil => contradiction
  | cons a l =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact le_rfl
    · exact (List.pairwise_cons.mp s).1 i hi |>.le

theorem fast_eq (I : List (Fin n)) (s : I.Pairwise (· < ·)) (B : Mat n)
    (no todo : List (Row n)) :
    Fast.go I (no.map (pack B)) (todo.map (pack B)) =
    (walk I.toFinset B no todo).length := by
  induction todo generalizing I B no
  all_goals
    rw [Fast.go.eq_def,walk]
    simp only [bad_iff,List.toFinset_card_of_nodup s.nodup]
    split
    · simp
    split
    · simp
  · rfl
  rename_i u us ih ok big
  simp only [List.map_cons]
  let J := I.filter fun i => (pack B u)[i.val] != 0
  have hj : J.toFinset = piv I.toFinset B u := by
    ext i
    simp [J,piv,pack]
  by_cases hp : (piv I.toFinset B u).Nonempty
  · have h : J ≠ [] := by
      intro e
      rw [← hj,e] at hp
      simp at hp
    have eq : J.head h = (piv I.toFinset B u).min' hp := by
      apply le_antisymm
      · apply headMin J (s.filter _) h
        rw [← List.mem_toFinset,hj]
        exact Finset.min'_mem _ _
      · apply Finset.min'_le
        rw [← hj,List.mem_toFinset]
        exact List.head_mem h
    have er (p : Fin n) : (I.erase p).toFinset = I.toFinset.erase p := by
      ext i
      simp [s.nodup.mem_erase_iff]
    rw [dif_pos h,dif_pos hp]
    rw [skip,eq]
    simp only [List.map_map,update,read_tab,List.length_append]
    rw [ih _ (s.sublist List.erase_sublist),er]
    exact congrArg (Nat.add _) (ih I s B (u :: no))
  · have h : ¬ J ≠ [] := by
      intro e
      apply hp
      rw [← hj]
      exact ⟨_,List.mem_toFinset.mpr (List.head_mem e)⟩
    rw [dif_neg h,dif_neg hp]
    exact ih _ s _ _

theorem count_eq (d : ℕ) (hd : 0 < d) : count d = h d := by
  have s : (List.finRange (d+1)).Pairwise (· < ·) := (List.sortedLT_finRange _).pairwise
  have e := fast_eq _ s (start (d+1)) [] (rows d)
  rw [List.toFinset_finRange] at e
  exact e.trans (enumeration d hd).1
end OMA.S_mo_115479.Tests.Calc

namespace OMA.S_mo_115479.Tests.Calc
theorem minimum_of_count {d r : ℕ} (hd : 0 < d) (e : count d = r) :
    Minimum (d+1) (r - (d+1).choose 2) := by
  rw [← e,count_eq d hd]
  exact minimum d

/-- Small counts evaluated by the kernel itself. -/
theorem count1 : count 1 = 2 := by decide +kernel
theorem count2 : count 2 = 6 := by decide +kernel
theorem count3 : count 3 = 20 := by decide +kernel
theorem N2 : Minimum 2 1 := minimum_of_count (by decide) count1
theorem N3 : Minimum 3 3 := minimum_of_count (by decide) count2
theorem N4 : Minimum 4 14 := minimum_of_count (by decide) count3
end OMA.S_mo_115479.Tests.Calc
