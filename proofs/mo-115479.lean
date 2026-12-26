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

/- Kernel certificates for dimensions five and six.

A state records the active columns, excluded rows and remaining rows.
A zero pivot row is skipped, with an empty state as the second summand.
In both trees a suffix 0 denotes the left child and 1 the right child.
Each leaf is independently reduced by the kernel. The internal nodes
check the split and add the two certified counts. -/
namespace OMA.S_mo_115479.Tests.Calc
namespace Cert
open Fast
variable {n : Nat}
structure State (n : Nat) where
  ix : List (Fin n)
  no : List (V n)
  todo : List (V n)

def val (s : State n) := go s.ix s.no s.todo

def fork (s : State n) : Option (State n × State n) :=
  if bad s.ix s.no then none
  else if s.ix.length = 1 then none
  else match s.todo with
  | [] => none
  | a :: l =>
    let J := s.ix.filter fun i => a[i.val] != 0
    if h : J ≠ [] then
      let p := J.head h
      let K := s.ix.erase p
      some (⟨K, s.no.map (change a p), l.map (change a p)⟩, ⟨s.ix, a :: s.no, l⟩)
    else some (⟨s.ix, s.no, l⟩, ⟨[], [], []⟩)

theorem sumFork (s l r : State n) (h : fork s = some (l,r)) :
    val s = val l + val r := by
  rcases s with ⟨I,no,xs⟩
  cases xs with
  | nil => simp [fork] at h
  | cons a xs =>
    simp only [fork] at h
    split at h
    · contradiction
    next hb =>
      split at h
      · contradiction
      next hl =>
        split at h
        next hj =>
          cases h
          unfold val
          rw [go.eq_2, if_neg hb, if_neg hl]
          dsimp only
          rw [dif_pos hj]
          rw [skip]
        next hj =>
          cases h
          unfold val
          rw [go.eq_2, if_neg hb, if_neg hl]
          dsimp only
          rw [dif_neg hj]
          rw [go.eq_1]
          rfl

def child (s : State n) (b : Bool) : State n :=
  match fork s with
  | some (l,r) => if b then l else r
  | none => s

theorem combine {s : State n} {a b : Nat}
    (h : (fork s).isSome = true)
    (u : val (child s true) = a) (v : val (child s false) = b) :
    val s = a+b := by
  cases e : fork s with
  | none => simp [e] at h
  | some p =>
    rcases p with ⟨l,r⟩
    simp only [child,e,if_true,Bool.false_eq_true,if_false] at u v
    rw [sumFork s l r e,u,v]
end Cert
/- Function-valued rows avoid rebuilding vectors at every pivot.
The recursion bound strictly exceeds the remaining number of rows. -/
namespace Light
open Fast
variable {n : Nat}
abbrev R (n : Nat) := Fin n → Int
def read (b : V n) : R n := fun i => b[i.val]
def ch (a : R n) (p : Fin n) (b : R n) : R n :=
  fun i => a p * b i - a i * b p
theorem rc (a : V n) (p : Fin n) : read ∘ change a p = ch (read a) p ∘ read := by
  funext b i
  simp [read, change, transform, ch]
def run : Nat → List (Fin n) → List (R n) → List (R n) → Nat
  | 0, _, _, _ => 0
  | t+1, I, no, xs =>
    if no.any (fun b => I.all fun i => b i == 0) then 0
    else if I.length = 1 then 1
    else match xs with
    | [] => 0
    | a :: l =>
      let J := I.filter fun i => a i != 0
      if h : J ≠ [] then
        let p := J.head h
        run t (I.erase p) (no.map (ch a p)) (l.map (ch a p)) + run t I (a :: no) l
      else run t I no l
theorem eqRun (t : Nat) (I : List (Fin n)) (no xs : List (V n)) (h : xs.length < t) :
    go I no xs = run t I (no.map read) (xs.map read) := by
  induction t generalizing I no xs with
  | zero => omega
  | succ t ih =>
    have e : (no.map read).any (fun b => I.all fun i => b i == 0) = bad I no := by
      simp [bad, List.any_map, Function.comp_def, read]
    rw [run.eq_def]; dsimp only; rw [e,go.eq_def]
    split
    · rfl
    split
    · rfl
    cases xs with
    | nil => rfl
    | cons a l =>
      have hl : l.length < t := by simpa using h
      simp only [List.map_cons]
      have hf : I.filter (fun i => read a i != 0) = I.filter (fun i => a[i.val] != 0) := rfl
      simp only [hf]
      split
      next hj =>
        rw [skip, ih _ _ _ (by simpa using hl), ih _ _ _ hl]
        simp only [List.map_map, rc, List.map_cons]
      next hj =>
        rw [ih _ _ _ hl]
end Light

namespace Cert
variable {n : Nat}
def score (x : State n) :=
  Light.run (x.todo.length+1) x.ix (x.no.map Light.read) (x.todo.map Light.read)
theorem certify (x : State n) {k : Nat} (h : score x = k) : val x = k :=
  (Light.eqRun (x.todo.length+1) x.ix x.no x.todo (Nat.lt_succ_self _)).trans h
end Cert

namespace Kernel4
open Cert
def input4 : List (Fast.V 5) := [
  #v[1, 1, 1, 1, 1],
  #v[1, 1, 1, 1, -1],
  #v[1, 1, 1, -1, 1],
  #v[1, 1, 1, -1, -1],
  #v[1, 1, -1, 1, 1],
  #v[1, 1, -1, 1, -1],
  #v[1, 1, -1, -1, 1],
  #v[1, 1, -1, -1, -1],
  #v[1, -1, 1, 1, 1],
  #v[1, -1, 1, 1, -1],
  #v[1, -1, 1, -1, 1],
  #v[1, -1, 1, -1, -1],
  #v[1, -1, -1, 1, 1],
  #v[1, -1, -1, 1, -1],
  #v[1, -1, -1, -1, 1],
  #v[1, -1, -1, -1, -1]]
def s : State 5 := ⟨List.finRange _, [], input4⟩
def s0 := child s true
def s1 := child s false
def s00 := child s0 true
def s01 := child s0 false
def s000 := child s00 true
def s001 := child s00 false
set_option maxHeartbeats 0 in
theorem ts000 : val s000 = 3 := certify s000 (by decide +kernel)
def s0010 := child s001 true
def s0011 := child s001 false
set_option maxHeartbeats 0 in
theorem ts0010 : val s0010 = 0 := certify s0010 (by decide +kernel)
def s00110 := child s0011 true
def s00111 := child s0011 false
set_option maxHeartbeats 0 in
theorem ts00110 : val s00110 = 2 := certify s00110 (by decide +kernel)
def s001110 := child s00111 true
def s001111 := child s00111 false
set_option maxHeartbeats 0 in
theorem ts001110 : val s001110 = 0 := certify s001110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts001111 : val s001111 = 4 := certify s001111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts00111 : val s00111 = 4 := combine (s := s00111) (by decide +kernel) ts001110 ts001111
set_option maxHeartbeats 0 in
theorem ts0011 : val s0011 = 6 := combine (s := s0011) (by decide +kernel) ts00110 ts00111
set_option maxHeartbeats 0 in
theorem ts001 : val s001 = 6 := combine (s := s001) (by decide +kernel) ts0010 ts0011
set_option maxHeartbeats 0 in
theorem ts00 : val s00 = 9 := combine (s := s00) (by decide +kernel) ts000 ts001
def s010 := child s01 true
def s011 := child s01 false
def s0100 := child s010 true
def s0101 := child s010 false
set_option maxHeartbeats 0 in
theorem ts0100 : val s0100 = 0 := certify s0100 (by decide +kernel)
def s01010 := child s0101 true
def s01011 := child s0101 false
def s010100 := child s01010 true
def s010101 := child s01010 false
set_option maxHeartbeats 0 in
theorem ts010100 : val s010100 = 0 := certify s010100 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts010101 : val s010101 = 2 := certify s010101 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01010 : val s01010 = 2 := combine (s := s01010) (by decide +kernel) ts010100 ts010101
def s010110 := child s01011 true
def s010111 := child s01011 false
set_option maxHeartbeats 0 in
theorem ts010110 : val s010110 = 3 := certify s010110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts010111 : val s010111 = 1 := certify s010111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01011 : val s01011 = 4 := combine (s := s01011) (by decide +kernel) ts010110 ts010111
set_option maxHeartbeats 0 in
theorem ts0101 : val s0101 = 6 := combine (s := s0101) (by decide +kernel) ts01010 ts01011
set_option maxHeartbeats 0 in
theorem ts010 : val s010 = 6 := combine (s := s010) (by decide +kernel) ts0100 ts0101
def s0110 := child s011 true
def s0111 := child s011 false
def s01100 := child s0110 true
def s01101 := child s0110 false
def s011000 := child s01100 true
def s011001 := child s01100 false
set_option maxHeartbeats 0 in
theorem ts011000 : val s011000 = 0 := certify s011000 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011001 : val s011001 = 3 := certify s011001 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01100 : val s01100 = 3 := combine (s := s01100) (by decide +kernel) ts011000 ts011001
def s011010 := child s01101 true
def s011011 := child s01101 false
set_option maxHeartbeats 0 in
theorem ts011010 : val s011010 = 4 := certify s011010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011011 : val s011011 = 6 := certify s011011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01101 : val s01101 = 10 := combine (s := s01101) (by decide +kernel) ts011010 ts011011
set_option maxHeartbeats 0 in
theorem ts0110 : val s0110 = 13 := combine (s := s0110) (by decide +kernel) ts01100 ts01101
def s01110 := child s0111 true
def s01111 := child s0111 false
def s011100 := child s01110 true
def s011101 := child s01110 false
set_option maxHeartbeats 0 in
theorem ts011100 : val s011100 = 0 := certify s011100 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011101 : val s011101 = 1 := certify s011101 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01110 : val s01110 = 1 := combine (s := s01110) (by decide +kernel) ts011100 ts011101
def s011110 := child s01111 true
def s011111 := child s01111 false
set_option maxHeartbeats 0 in
theorem ts011110 : val s011110 = 6 := certify s011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011111 : val s011111 = 10 := certify s011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01111 : val s01111 = 16 := combine (s := s01111) (by decide +kernel) ts011110 ts011111
set_option maxHeartbeats 0 in
theorem ts0111 : val s0111 = 17 := combine (s := s0111) (by decide +kernel) ts01110 ts01111
set_option maxHeartbeats 0 in
theorem ts011 : val s011 = 30 := combine (s := s011) (by decide +kernel) ts0110 ts0111
set_option maxHeartbeats 0 in
theorem ts01 : val s01 = 36 := combine (s := s01) (by decide +kernel) ts010 ts011
set_option maxHeartbeats 0 in
theorem ts0 : val s0 = 45 := combine (s := s0) (by decide +kernel) ts00 ts01
def s10 := child s1 true
def s11 := child s1 false
def s100 := child s10 true
def s101 := child s10 false
def s1000 := child s100 true
def s1001 := child s100 false
set_option maxHeartbeats 0 in
theorem ts1000 : val s1000 = 0 := certify s1000 (by decide +kernel)
def s10010 := child s1001 true
def s10011 := child s1001 false
def s100100 := child s10010 true
def s100101 := child s10010 false
set_option maxHeartbeats 0 in
theorem ts100100 : val s100100 = 0 := certify s100100 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts100101 : val s100101 = 4 := certify s100101 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10010 : val s10010 = 4 := combine (s := s10010) (by decide +kernel) ts100100 ts100101
def s100110 := child s10011 true
def s100111 := child s10011 false
set_option maxHeartbeats 0 in
theorem ts100110 : val s100110 = 3 := certify s100110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts100111 : val s100111 = 6 := certify s100111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10011 : val s10011 = 9 := combine (s := s10011) (by decide +kernel) ts100110 ts100111
set_option maxHeartbeats 0 in
theorem ts1001 : val s1001 = 13 := combine (s := s1001) (by decide +kernel) ts10010 ts10011
set_option maxHeartbeats 0 in
theorem ts100 : val s100 = 13 := combine (s := s100) (by decide +kernel) ts1000 ts1001
def s1010 := child s101 true
def s1011 := child s101 false
def s10100 := child s1010 true
def s10101 := child s1010 false
def s101000 := child s10100 true
def s101001 := child s10100 false
set_option maxHeartbeats 0 in
theorem ts101000 : val s101000 = 0 := certify s101000 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts101001 : val s101001 = 3 := certify s101001 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10100 : val s10100 = 3 := combine (s := s10100) (by decide +kernel) ts101000 ts101001
def s101010 := child s10101 true
def s101011 := child s10101 false
set_option maxHeartbeats 0 in
theorem ts101010 : val s101010 = 2 := certify s101010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts101011 : val s101011 = 1 := certify s101011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10101 : val s10101 = 3 := combine (s := s10101) (by decide +kernel) ts101010 ts101011
set_option maxHeartbeats 0 in
theorem ts1010 : val s1010 = 6 := combine (s := s1010) (by decide +kernel) ts10100 ts10101
def s10110 := child s1011 true
def s10111 := child s1011 false
def s101100 := child s10110 true
def s101101 := child s10110 false
set_option maxHeartbeats 0 in
theorem ts101100 : val s101100 = 0 := certify s101100 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts101101 : val s101101 = 6 := certify s101101 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10110 : val s10110 = 6 := combine (s := s10110) (by decide +kernel) ts101100 ts101101
def s101110 := child s10111 true
def s101111 := child s10111 false
set_option maxHeartbeats 0 in
theorem ts101110 : val s101110 = 1 := certify s101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts101111 : val s101111 = 10 := certify s101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10111 : val s10111 = 11 := combine (s := s10111) (by decide +kernel) ts101110 ts101111
set_option maxHeartbeats 0 in
theorem ts1011 : val s1011 = 17 := combine (s := s1011) (by decide +kernel) ts10110 ts10111
set_option maxHeartbeats 0 in
theorem ts101 : val s101 = 23 := combine (s := s101) (by decide +kernel) ts1010 ts1011
set_option maxHeartbeats 0 in
theorem ts10 : val s10 = 36 := combine (s := s10) (by decide +kernel) ts100 ts101
def s110 := child s11 true
def s111 := child s11 false
def s1100 := child s110 true
def s1101 := child s110 false
def s11000 := child s1100 true
def s11001 := child s1100 false
set_option maxHeartbeats 0 in
theorem ts11000 : val s11000 = 3 := certify s11000 (by decide +kernel)
def s110010 := child s11001 true
def s110011 := child s11001 false
set_option maxHeartbeats 0 in
theorem ts110010 : val s110010 = 0 := certify s110010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts110011 : val s110011 = 3 := certify s110011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11001 : val s11001 = 3 := combine (s := s11001) (by decide +kernel) ts110010 ts110011
set_option maxHeartbeats 0 in
theorem ts1100 : val s1100 = 6 := combine (s := s1100) (by decide +kernel) ts11000 ts11001
def s11010 := child s1101 true
def s11011 := child s1101 false
def s110100 := child s11010 true
def s110101 := child s11010 false
set_option maxHeartbeats 0 in
theorem ts110100 : val s110100 = 0 := certify s110100 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts110101 : val s110101 = 6 := certify s110101 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11010 : val s11010 = 6 := combine (s := s11010) (by decide +kernel) ts110100 ts110101
def s110110 := child s11011 true
def s110111 := child s11011 false
set_option maxHeartbeats 0 in
theorem ts110110 : val s110110 = 6 := certify s110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts110111 : val s110111 = 5 := certify s110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11011 : val s11011 = 11 := combine (s := s11011) (by decide +kernel) ts110110 ts110111
set_option maxHeartbeats 0 in
theorem ts1101 : val s1101 = 17 := combine (s := s1101) (by decide +kernel) ts11010 ts11011
set_option maxHeartbeats 0 in
theorem ts110 : val s110 = 23 := combine (s := s110) (by decide +kernel) ts1100 ts1101
def s1110 := child s111 true
def s1111 := child s111 false
def s11100 := child s1110 true
def s11101 := child s1110 false
def s111000 := child s11100 true
def s111001 := child s11100 false
set_option maxHeartbeats 0 in
theorem ts111000 : val s111000 = 0 := certify s111000 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111001 : val s111001 = 6 := certify s111001 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11100 : val s11100 = 6 := combine (s := s11100) (by decide +kernel) ts111000 ts111001
def s111010 := child s11101 true
def s111011 := child s11101 false
set_option maxHeartbeats 0 in
theorem ts111010 : val s111010 = 6 := certify s111010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111011 : val s111011 = 5 := certify s111011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11101 : val s11101 = 11 := combine (s := s11101) (by decide +kernel) ts111010 ts111011
set_option maxHeartbeats 0 in
theorem ts1110 : val s1110 = 17 := combine (s := s1110) (by decide +kernel) ts11100 ts11101
def s11110 := child s1111 true
def s11111 := child s1111 false
def s111100 := child s11110 true
def s111101 := child s11110 false
set_option maxHeartbeats 0 in
theorem ts111100 : val s111100 = 3 := certify s111100 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111101 : val s111101 = 5 := certify s111101 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11110 : val s11110 = 8 := combine (s := s11110) (by decide +kernel) ts111100 ts111101
def s111110 := child s11111 true
def s111111 := child s11111 false
set_option maxHeartbeats 0 in
theorem ts111110 : val s111110 = 5 := certify s111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111 : val s111111 = 6 := certify s111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111 : val s11111 = 11 := combine (s := s11111) (by decide +kernel) ts111110 ts111111
set_option maxHeartbeats 0 in
theorem ts1111 : val s1111 = 19 := combine (s := s1111) (by decide +kernel) ts11110 ts11111
set_option maxHeartbeats 0 in
theorem ts111 : val s111 = 36 := combine (s := s111) (by decide +kernel) ts1110 ts1111
set_option maxHeartbeats 0 in
theorem ts11 : val s11 = 59 := combine (s := s11) (by decide +kernel) ts110 ts111
set_option maxHeartbeats 0 in
theorem ts1 : val s1 = 95 := combine (s := s1) (by decide +kernel) ts10 ts11
set_option maxHeartbeats 0 in
theorem ts : val s = 140 := combine (s := s) (by decide +kernel) ts0 ts1

set_option maxHeartbeats 0 in
theorem initial : (rows 4).map (pack (start 5)) = input4 := by decide +kernel
end Kernel4

theorem count4 : count 4 = 140 := by
  unfold count
  rw [Kernel4.initial]
  exact Kernel4.ts

theorem N5 : Minimum 5 130 := minimum_of_count (by decide) count4

namespace Kernel5
open Cert
def input5 : List (Fast.V 6) := [
  #v[1, 1, 1, 1, 1, 1],
  #v[1, 1, 1, 1, 1, -1],
  #v[1, 1, 1, 1, -1, 1],
  #v[1, 1, 1, 1, -1, -1],
  #v[1, 1, 1, -1, 1, 1],
  #v[1, 1, 1, -1, 1, -1],
  #v[1, 1, 1, -1, -1, 1],
  #v[1, 1, 1, -1, -1, -1],
  #v[1, 1, -1, 1, 1, 1],
  #v[1, 1, -1, 1, 1, -1],
  #v[1, 1, -1, 1, -1, 1],
  #v[1, 1, -1, 1, -1, -1],
  #v[1, 1, -1, -1, 1, 1],
  #v[1, 1, -1, -1, 1, -1],
  #v[1, 1, -1, -1, -1, 1],
  #v[1, 1, -1, -1, -1, -1],
  #v[1, -1, 1, 1, 1, 1],
  #v[1, -1, 1, 1, 1, -1],
  #v[1, -1, 1, 1, -1, 1],
  #v[1, -1, 1, 1, -1, -1],
  #v[1, -1, 1, -1, 1, 1],
  #v[1, -1, 1, -1, 1, -1],
  #v[1, -1, 1, -1, -1, 1],
  #v[1, -1, 1, -1, -1, -1],
  #v[1, -1, -1, 1, 1, 1],
  #v[1, -1, -1, 1, 1, -1],
  #v[1, -1, -1, 1, -1, 1],
  #v[1, -1, -1, 1, -1, -1],
  #v[1, -1, -1, -1, 1, 1],
  #v[1, -1, -1, -1, 1, -1],
  #v[1, -1, -1, -1, -1, 1],
  #v[1, -1, -1, -1, -1, -1]]
def s : State 6 := ⟨List.finRange _, [], input5⟩
def s0 := child s true
def s1 := child s false
def s00 := child s0 true
def s01 := child s0 false
def s000 := child s00 true
def s001 := child s00 false
set_option maxHeartbeats 0 in
theorem ts000 : val s000 = 9 := certify s000 (by decide +kernel)
def s0010 := child s001 true
def s0011 := child s001 false
set_option maxHeartbeats 0 in
theorem ts0010 : val s0010 = 0 := certify s0010 (by decide +kernel)
def s00110 := child s0011 true
def s00111 := child s0011 false
set_option maxHeartbeats 0 in
theorem ts00110 : val s00110 = 6 := certify s00110 (by decide +kernel)
def s001110 := child s00111 true
def s001111 := child s00111 false
set_option maxHeartbeats 0 in
theorem ts001110 : val s001110 = 0 := certify s001110 (by decide +kernel)
def s0011110 := child s001111 true
def s0011111 := child s001111 false
set_option maxHeartbeats 0 in
theorem ts0011110 : val s0011110 = 13 := certify s0011110 (by decide +kernel)
def s00111110 := child s0011111 true
def s00111111 := child s0011111 false
set_option maxHeartbeats 0 in
theorem ts00111110 : val s00111110 = 0 := certify s00111110 (by decide +kernel)
def s001111110 := child s00111111 true
def s001111111 := child s00111111 false
set_option maxHeartbeats 0 in
theorem ts001111110 : val s001111110 = 1 := certify s001111110 (by decide +kernel)
def s0011111110 := child s001111111 true
def s0011111111 := child s001111111 false
set_option maxHeartbeats 0 in
theorem ts0011111110 : val s0011111110 = 0 := certify s0011111110 (by decide +kernel)
def s00111111110 := child s0011111111 true
def s00111111111 := child s0011111111 false
set_option maxHeartbeats 0 in
theorem ts00111111110 : val s00111111110 = 6 := certify s00111111110 (by decide +kernel)
def s001111111110 := child s00111111111 true
def s001111111111 := child s00111111111 false
set_option maxHeartbeats 0 in
theorem ts001111111110 : val s001111111110 = 0 := certify s001111111110 (by decide +kernel)
def s0011111111110 := child s001111111111 true
def s0011111111111 := child s001111111111 false
set_option maxHeartbeats 0 in
theorem ts0011111111110 : val s0011111111110 = 2 := certify s0011111111110 (by decide +kernel)
def s00111111111110 := child s0011111111111 true
def s00111111111111 := child s0011111111111 false
set_option maxHeartbeats 0 in
theorem ts00111111111110 : val s00111111111110 = 0 := certify s00111111111110 (by decide +kernel)
def s001111111111110 := child s00111111111111 true
def s001111111111111 := child s00111111111111 false
set_option maxHeartbeats 0 in
theorem ts001111111111110 : val s001111111111110 = 6 := certify s001111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts001111111111111 : val s001111111111111 = 2 := certify s001111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts00111111111111 : val s00111111111111 = 8 := combine (s := s00111111111111) (by decide +kernel) ts001111111111110 ts001111111111111
set_option maxHeartbeats 0 in
theorem ts0011111111111 : val s0011111111111 = 8 := combine (s := s0011111111111) (by decide +kernel) ts00111111111110 ts00111111111111
set_option maxHeartbeats 0 in
theorem ts001111111111 : val s001111111111 = 10 := combine (s := s001111111111) (by decide +kernel) ts0011111111110 ts0011111111111
set_option maxHeartbeats 0 in
theorem ts00111111111 : val s00111111111 = 10 := combine (s := s00111111111) (by decide +kernel) ts001111111110 ts001111111111
set_option maxHeartbeats 0 in
theorem ts0011111111 : val s0011111111 = 16 := combine (s := s0011111111) (by decide +kernel) ts00111111110 ts00111111111
set_option maxHeartbeats 0 in
theorem ts001111111 : val s001111111 = 16 := combine (s := s001111111) (by decide +kernel) ts0011111110 ts0011111111
set_option maxHeartbeats 0 in
theorem ts00111111 : val s00111111 = 17 := combine (s := s00111111) (by decide +kernel) ts001111110 ts001111111
set_option maxHeartbeats 0 in
theorem ts0011111 : val s0011111 = 17 := combine (s := s0011111) (by decide +kernel) ts00111110 ts00111111
set_option maxHeartbeats 0 in
theorem ts001111 : val s001111 = 30 := combine (s := s001111) (by decide +kernel) ts0011110 ts0011111
set_option maxHeartbeats 0 in
theorem ts00111 : val s00111 = 30 := combine (s := s00111) (by decide +kernel) ts001110 ts001111
set_option maxHeartbeats 0 in
theorem ts0011 : val s0011 = 36 := combine (s := s0011) (by decide +kernel) ts00110 ts00111
set_option maxHeartbeats 0 in
theorem ts001 : val s001 = 36 := combine (s := s001) (by decide +kernel) ts0010 ts0011
set_option maxHeartbeats 0 in
theorem ts00 : val s00 = 45 := combine (s := s00) (by decide +kernel) ts000 ts001
def s010 := child s01 true
def s011 := child s01 false
def s0100 := child s010 true
def s0101 := child s010 false
set_option maxHeartbeats 0 in
theorem ts0100 : val s0100 = 0 := certify s0100 (by decide +kernel)
def s01010 := child s0101 true
def s01011 := child s0101 false
set_option maxHeartbeats 0 in
theorem ts01010 : val s01010 = 6 := certify s01010 (by decide +kernel)
def s010110 := child s01011 true
def s010111 := child s01011 false
set_option maxHeartbeats 0 in
theorem ts010110 : val s010110 = 13 := certify s010110 (by decide +kernel)
def s0101110 := child s010111 true
def s0101111 := child s010111 false
set_option maxHeartbeats 0 in
theorem ts0101110 : val s0101110 = 0 := certify s0101110 (by decide +kernel)
def s01011110 := child s0101111 true
def s01011111 := child s0101111 false
set_option maxHeartbeats 0 in
theorem ts01011110 : val s01011110 = 0 := certify s01011110 (by decide +kernel)
def s010111110 := child s01011111 true
def s010111111 := child s01011111 false
set_option maxHeartbeats 0 in
theorem ts010111110 : val s010111110 = 1 := certify s010111110 (by decide +kernel)
def s0101111110 := child s010111111 true
def s0101111111 := child s010111111 false
set_option maxHeartbeats 0 in
theorem ts0101111110 : val s0101111110 = 6 := certify s0101111110 (by decide +kernel)
def s01011111110 := child s0101111111 true
def s01011111111 := child s0101111111 false
set_option maxHeartbeats 0 in
theorem ts01011111110 : val s01011111110 = 0 := certify s01011111110 (by decide +kernel)
def s010111111110 := child s01011111111 true
def s010111111111 := child s01011111111 false
set_option maxHeartbeats 0 in
theorem ts010111111110 : val s010111111110 = 0 := certify s010111111110 (by decide +kernel)
def s0101111111110 := child s010111111111 true
def s0101111111111 := child s010111111111 false
set_option maxHeartbeats 0 in
theorem ts0101111111110 : val s0101111111110 = 2 := certify s0101111111110 (by decide +kernel)
def s01011111111110 := child s0101111111111 true
def s01011111111111 := child s0101111111111 false
set_option maxHeartbeats 0 in
theorem ts01011111111110 : val s01011111111110 = 6 := certify s01011111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01011111111111 : val s01011111111111 = 2 := certify s01011111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts0101111111111 : val s0101111111111 = 8 := combine (s := s0101111111111) (by decide +kernel) ts01011111111110 ts01011111111111
set_option maxHeartbeats 0 in
theorem ts010111111111 : val s010111111111 = 10 := combine (s := s010111111111) (by decide +kernel) ts0101111111110 ts0101111111111
set_option maxHeartbeats 0 in
theorem ts01011111111 : val s01011111111 = 10 := combine (s := s01011111111) (by decide +kernel) ts010111111110 ts010111111111
set_option maxHeartbeats 0 in
theorem ts0101111111 : val s0101111111 = 10 := combine (s := s0101111111) (by decide +kernel) ts01011111110 ts01011111111
set_option maxHeartbeats 0 in
theorem ts010111111 : val s010111111 = 16 := combine (s := s010111111) (by decide +kernel) ts0101111110 ts0101111111
set_option maxHeartbeats 0 in
theorem ts01011111 : val s01011111 = 17 := combine (s := s01011111) (by decide +kernel) ts010111110 ts010111111
set_option maxHeartbeats 0 in
theorem ts0101111 : val s0101111 = 17 := combine (s := s0101111) (by decide +kernel) ts01011110 ts01011111
set_option maxHeartbeats 0 in
theorem ts010111 : val s010111 = 17 := combine (s := s010111) (by decide +kernel) ts0101110 ts0101111
set_option maxHeartbeats 0 in
theorem ts01011 : val s01011 = 30 := combine (s := s01011) (by decide +kernel) ts010110 ts010111
set_option maxHeartbeats 0 in
theorem ts0101 : val s0101 = 36 := combine (s := s0101) (by decide +kernel) ts01010 ts01011
set_option maxHeartbeats 0 in
theorem ts010 : val s010 = 36 := combine (s := s010) (by decide +kernel) ts0100 ts0101
def s0110 := child s011 true
def s0111 := child s011 false
def s01100 := child s0110 true
def s01101 := child s0110 false
set_option maxHeartbeats 0 in
theorem ts01100 : val s01100 = 13 := certify s01100 (by decide +kernel)
def s011010 := child s01101 true
def s011011 := child s01101 false
def s0110100 := child s011010 true
def s0110101 := child s011010 false
set_option maxHeartbeats 0 in
theorem ts0110100 : val s0110100 = 0 := certify s0110100 (by decide +kernel)
def s01101010 := child s0110101 true
def s01101011 := child s0110101 false
set_option maxHeartbeats 0 in
theorem ts01101010 : val s01101010 = 0 := certify s01101010 (by decide +kernel)
def s011010110 := child s01101011 true
def s011010111 := child s01101011 false
set_option maxHeartbeats 0 in
theorem ts011010110 : val s011010110 = 4 := certify s011010110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011010111 : val s011010111 = 20 := certify s011010111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01101011 : val s01101011 = 24 := combine (s := s01101011) (by decide +kernel) ts011010110 ts011010111
set_option maxHeartbeats 0 in
theorem ts0110101 : val s0110101 = 24 := combine (s := s0110101) (by decide +kernel) ts01101010 ts01101011
set_option maxHeartbeats 0 in
theorem ts011010 : val s011010 = 24 := combine (s := s011010) (by decide +kernel) ts0110100 ts0110101
def s0110110 := child s011011 true
def s0110111 := child s011011 false
def s01101100 := child s0110110 true
def s01101101 := child s0110110 false
set_option maxHeartbeats 0 in
theorem ts01101100 : val s01101100 = 0 := certify s01101100 (by decide +kernel)
def s011011010 := child s01101101 true
def s011011011 := child s01101101 false
set_option maxHeartbeats 0 in
theorem ts011011010 : val s011011010 = 4 := certify s011011010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011011011 : val s011011011 = 20 := certify s011011011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01101101 : val s01101101 = 24 := combine (s := s01101101) (by decide +kernel) ts011011010 ts011011011
set_option maxHeartbeats 0 in
theorem ts0110110 : val s0110110 = 24 := combine (s := s0110110) (by decide +kernel) ts01101100 ts01101101
def s01101110 := child s0110111 true
def s01101111 := child s0110111 false
set_option maxHeartbeats 0 in
theorem ts01101110 : val s01101110 = 0 := certify s01101110 (by decide +kernel)
def s011011110 := child s01101111 true
def s011011111 := child s01101111 false
set_option maxHeartbeats 0 in
theorem ts011011110 : val s011011110 = 2 := certify s011011110 (by decide +kernel)
def s0110111110 := child s011011111 true
def s0110111111 := child s011011111 false
set_option maxHeartbeats 0 in
theorem ts0110111110 : val s0110111110 = 10 := certify s0110111110 (by decide +kernel)
def s01101111110 := child s0110111111 true
def s01101111111 := child s0110111111 false
set_option maxHeartbeats 0 in
theorem ts01101111110 : val s01101111110 = 10 := certify s01101111110 (by decide +kernel)
def s011011111110 := child s01101111111 true
def s011011111111 := child s01101111111 false
set_option maxHeartbeats 0 in
theorem ts011011111110 : val s011011111110 = 0 := certify s011011111110 (by decide +kernel)
def s0110111111110 := child s011011111111 true
def s0110111111111 := child s011011111111 false
set_option maxHeartbeats 0 in
theorem ts0110111111110 : val s0110111111110 = 8 := certify s0110111111110 (by decide +kernel)
def s01101111111110 := child s0110111111111 true
def s01101111111111 := child s0110111111111 false
set_option maxHeartbeats 0 in
theorem ts01101111111110 : val s01101111111110 = 9 := certify s01101111111110 (by decide +kernel)
def s011011111111110 := child s01101111111111 true
def s011011111111111 := child s01101111111111 false
set_option maxHeartbeats 0 in
theorem ts011011111111110 : val s011011111111110 = 9 := certify s011011111111110 (by decide +kernel)
def s0110111111111110 := child s011011111111111 true
def s0110111111111111 := child s011011111111111 false
set_option maxHeartbeats 0 in
theorem ts0110111111111110 : val s0110111111111110 = 0 := certify s0110111111111110 (by decide +kernel)
def s01101111111111110 := child s0110111111111111 true
def s01101111111111111 := child s0110111111111111 false
set_option maxHeartbeats 0 in
theorem ts01101111111111110 : val s01101111111111110 = 0 := certify s01101111111111110 (by decide +kernel)
def s011011111111111110 := child s01101111111111111 true
def s011011111111111111 := child s01101111111111111 false
set_option maxHeartbeats 0 in
theorem ts011011111111111110 : val s011011111111111110 = 1 := certify s011011111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011011111111111111 : val s011011111111111111 = 3 := certify s011011111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01101111111111111 : val s01101111111111111 = 4 := combine (s := s01101111111111111) (by decide +kernel) ts011011111111111110 ts011011111111111111
set_option maxHeartbeats 0 in
theorem ts0110111111111111 : val s0110111111111111 = 4 := combine (s := s0110111111111111) (by decide +kernel) ts01101111111111110 ts01101111111111111
set_option maxHeartbeats 0 in
theorem ts011011111111111 : val s011011111111111 = 4 := combine (s := s011011111111111) (by decide +kernel) ts0110111111111110 ts0110111111111111
set_option maxHeartbeats 0 in
theorem ts01101111111111 : val s01101111111111 = 13 := combine (s := s01101111111111) (by decide +kernel) ts011011111111110 ts011011111111111
set_option maxHeartbeats 0 in
theorem ts0110111111111 : val s0110111111111 = 22 := combine (s := s0110111111111) (by decide +kernel) ts01101111111110 ts01101111111111
set_option maxHeartbeats 0 in
theorem ts011011111111 : val s011011111111 = 30 := combine (s := s011011111111) (by decide +kernel) ts0110111111110 ts0110111111111
set_option maxHeartbeats 0 in
theorem ts01101111111 : val s01101111111 = 30 := combine (s := s01101111111) (by decide +kernel) ts011011111110 ts011011111111
set_option maxHeartbeats 0 in
theorem ts0110111111 : val s0110111111 = 40 := combine (s := s0110111111) (by decide +kernel) ts01101111110 ts01101111111
set_option maxHeartbeats 0 in
theorem ts011011111 : val s011011111 = 50 := combine (s := s011011111) (by decide +kernel) ts0110111110 ts0110111111
set_option maxHeartbeats 0 in
theorem ts01101111 : val s01101111 = 52 := combine (s := s01101111) (by decide +kernel) ts011011110 ts011011111
set_option maxHeartbeats 0 in
theorem ts0110111 : val s0110111 = 52 := combine (s := s0110111) (by decide +kernel) ts01101110 ts01101111
set_option maxHeartbeats 0 in
theorem ts011011 : val s011011 = 76 := combine (s := s011011) (by decide +kernel) ts0110110 ts0110111
set_option maxHeartbeats 0 in
theorem ts01101 : val s01101 = 100 := combine (s := s01101) (by decide +kernel) ts011010 ts011011
set_option maxHeartbeats 0 in
theorem ts0110 : val s0110 = 113 := combine (s := s0110) (by decide +kernel) ts01100 ts01101
def s01110 := child s0111 true
def s01111 := child s0111 false
def s011100 := child s01110 true
def s011101 := child s01110 false
set_option maxHeartbeats 0 in
theorem ts011100 : val s011100 = 0 := certify s011100 (by decide +kernel)
def s0111010 := child s011101 true
def s0111011 := child s011101 false
set_option maxHeartbeats 0 in
theorem ts0111010 : val s0111010 = 0 := certify s0111010 (by decide +kernel)
def s01110110 := child s0111011 true
def s01110111 := child s0111011 false
set_option maxHeartbeats 0 in
theorem ts01110110 : val s01110110 = 0 := certify s01110110 (by decide +kernel)
def s011101110 := child s01110111 true
def s011101111 := child s01110111 false
set_option maxHeartbeats 0 in
theorem ts011101110 : val s011101110 = 1 := certify s011101110 (by decide +kernel)
def s0111011110 := child s011101111 true
def s0111011111 := child s011101111 false
set_option maxHeartbeats 0 in
theorem ts0111011110 : val s0111011110 = 6 := certify s0111011110 (by decide +kernel)
def s01110111110 := child s0111011111 true
def s01110111111 := child s0111011111 false
set_option maxHeartbeats 0 in
theorem ts01110111110 : val s01110111110 = 2 := certify s01110111110 (by decide +kernel)
def s011101111110 := child s01110111111 true
def s011101111111 := child s01110111111 false
set_option maxHeartbeats 0 in
theorem ts011101111110 : val s011101111110 = 6 := certify s011101111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011101111111 : val s011101111111 = 2 := certify s011101111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01110111111 : val s01110111111 = 8 := combine (s := s01110111111) (by decide +kernel) ts011101111110 ts011101111111
set_option maxHeartbeats 0 in
theorem ts0111011111 : val s0111011111 = 10 := combine (s := s0111011111) (by decide +kernel) ts01110111110 ts01110111111
set_option maxHeartbeats 0 in
theorem ts011101111 : val s011101111 = 16 := combine (s := s011101111) (by decide +kernel) ts0111011110 ts0111011111
set_option maxHeartbeats 0 in
theorem ts01110111 : val s01110111 = 17 := combine (s := s01110111) (by decide +kernel) ts011101110 ts011101111
set_option maxHeartbeats 0 in
theorem ts0111011 : val s0111011 = 17 := combine (s := s0111011) (by decide +kernel) ts01110110 ts01110111
set_option maxHeartbeats 0 in
theorem ts011101 : val s011101 = 17 := combine (s := s011101) (by decide +kernel) ts0111010 ts0111011
set_option maxHeartbeats 0 in
theorem ts01110 : val s01110 = 17 := combine (s := s01110) (by decide +kernel) ts011100 ts011101
def s011110 := child s01111 true
def s011111 := child s01111 false
def s0111100 := child s011110 true
def s0111101 := child s011110 false
def s01111000 := child s0111100 true
def s01111001 := child s0111100 false
set_option maxHeartbeats 0 in
theorem ts01111000 : val s01111000 = 0 := certify s01111000 (by decide +kernel)
def s011110010 := child s01111001 true
def s011110011 := child s01111001 false
set_option maxHeartbeats 0 in
theorem ts011110010 : val s011110010 = 4 := certify s011110010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011110011 : val s011110011 = 20 := certify s011110011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01111001 : val s01111001 = 24 := combine (s := s01111001) (by decide +kernel) ts011110010 ts011110011
set_option maxHeartbeats 0 in
theorem ts0111100 : val s0111100 = 24 := combine (s := s0111100) (by decide +kernel) ts01111000 ts01111001
def s01111010 := child s0111101 true
def s01111011 := child s0111101 false
set_option maxHeartbeats 0 in
theorem ts01111010 : val s01111010 = 0 := certify s01111010 (by decide +kernel)
def s011110110 := child s01111011 true
def s011110111 := child s01111011 false
set_option maxHeartbeats 0 in
theorem ts011110110 : val s011110110 = 2 := certify s011110110 (by decide +kernel)
def s0111101110 := child s011110111 true
def s0111101111 := child s011110111 false
set_option maxHeartbeats 0 in
theorem ts0111101110 : val s0111101110 = 10 := certify s0111101110 (by decide +kernel)
def s01111011110 := child s0111101111 true
def s01111011111 := child s0111101111 false
set_option maxHeartbeats 0 in
theorem ts01111011110 : val s01111011110 = 8 := certify s01111011110 (by decide +kernel)
def s011110111110 := child s01111011111 true
def s011110111111 := child s01111011111 false
set_option maxHeartbeats 0 in
theorem ts011110111110 : val s011110111110 = 15 := certify s011110111110 (by decide +kernel)
def s0111101111110 := child s011110111111 true
def s0111101111111 := child s011110111111 false
set_option maxHeartbeats 0 in
theorem ts0111101111110 : val s0111101111110 = 4 := certify s0111101111110 (by decide +kernel)
def s01111011111110 := child s0111101111111 true
def s01111011111111 := child s0111101111111 false
set_option maxHeartbeats 0 in
theorem ts01111011111110 : val s01111011111110 = 0 := certify s01111011111110 (by decide +kernel)
def s011110111111110 := child s01111011111111 true
def s011110111111111 := child s01111011111111 false
set_option maxHeartbeats 0 in
theorem ts011110111111110 : val s011110111111110 = 9 := certify s011110111111110 (by decide +kernel)
def s0111101111111110 := child s011110111111111 true
def s0111101111111111 := child s011110111111111 false
set_option maxHeartbeats 0 in
theorem ts0111101111111110 : val s0111101111111110 = 0 := certify s0111101111111110 (by decide +kernel)
def s01111011111111110 := child s0111101111111111 true
def s01111011111111111 := child s0111101111111111 false
set_option maxHeartbeats 0 in
theorem ts01111011111111110 : val s01111011111111110 = 0 := certify s01111011111111110 (by decide +kernel)
def s011110111111111110 := child s01111011111111111 true
def s011110111111111111 := child s01111011111111111 false
set_option maxHeartbeats 0 in
theorem ts011110111111111110 : val s011110111111111110 = 1 := certify s011110111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011110111111111111 : val s011110111111111111 = 3 := certify s011110111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01111011111111111 : val s01111011111111111 = 4 := combine (s := s01111011111111111) (by decide +kernel) ts011110111111111110 ts011110111111111111
set_option maxHeartbeats 0 in
theorem ts0111101111111111 : val s0111101111111111 = 4 := combine (s := s0111101111111111) (by decide +kernel) ts01111011111111110 ts01111011111111111
set_option maxHeartbeats 0 in
theorem ts011110111111111 : val s011110111111111 = 4 := combine (s := s011110111111111) (by decide +kernel) ts0111101111111110 ts0111101111111111
set_option maxHeartbeats 0 in
theorem ts01111011111111 : val s01111011111111 = 13 := combine (s := s01111011111111) (by decide +kernel) ts011110111111110 ts011110111111111
set_option maxHeartbeats 0 in
theorem ts0111101111111 : val s0111101111111 = 13 := combine (s := s0111101111111) (by decide +kernel) ts01111011111110 ts01111011111111
set_option maxHeartbeats 0 in
theorem ts011110111111 : val s011110111111 = 17 := combine (s := s011110111111) (by decide +kernel) ts0111101111110 ts0111101111111
set_option maxHeartbeats 0 in
theorem ts01111011111 : val s01111011111 = 32 := combine (s := s01111011111) (by decide +kernel) ts011110111110 ts011110111111
set_option maxHeartbeats 0 in
theorem ts0111101111 : val s0111101111 = 40 := combine (s := s0111101111) (by decide +kernel) ts01111011110 ts01111011111
set_option maxHeartbeats 0 in
theorem ts011110111 : val s011110111 = 50 := combine (s := s011110111) (by decide +kernel) ts0111101110 ts0111101111
set_option maxHeartbeats 0 in
theorem ts01111011 : val s01111011 = 52 := combine (s := s01111011) (by decide +kernel) ts011110110 ts011110111
set_option maxHeartbeats 0 in
theorem ts0111101 : val s0111101 = 52 := combine (s := s0111101) (by decide +kernel) ts01111010 ts01111011
set_option maxHeartbeats 0 in
theorem ts011110 : val s011110 = 76 := combine (s := s011110) (by decide +kernel) ts0111100 ts0111101
def s0111110 := child s011111 true
def s0111111 := child s011111 false
def s01111100 := child s0111110 true
def s01111101 := child s0111110 false
set_option maxHeartbeats 0 in
theorem ts01111100 : val s01111100 = 0 := certify s01111100 (by decide +kernel)
def s011111010 := child s01111101 true
def s011111011 := child s01111101 false
set_option maxHeartbeats 0 in
theorem ts011111010 : val s011111010 = 2 := certify s011111010 (by decide +kernel)
def s0111110110 := child s011111011 true
def s0111110111 := child s011111011 false
set_option maxHeartbeats 0 in
theorem ts0111110110 : val s0111110110 = 8 := certify s0111110110 (by decide +kernel)
def s01111101110 := child s0111110111 true
def s01111101111 := child s0111110111 false
set_option maxHeartbeats 0 in
theorem ts01111101110 : val s01111101110 = 10 := certify s01111101110 (by decide +kernel)
def s011111011110 := child s01111101111 true
def s011111011111 := child s01111101111 false
set_option maxHeartbeats 0 in
theorem ts011111011110 : val s011111011110 = 15 := certify s011111011110 (by decide +kernel)
def s0111110111110 := child s011111011111 true
def s0111110111111 := child s011111011111 false
set_option maxHeartbeats 0 in
theorem ts0111110111110 : val s0111110111110 = 4 := certify s0111110111110 (by decide +kernel)
def s01111101111110 := child s0111110111111 true
def s01111101111111 := child s0111110111111 false
set_option maxHeartbeats 0 in
theorem ts01111101111110 : val s01111101111110 = 9 := certify s01111101111110 (by decide +kernel)
def s011111011111110 := child s01111101111111 true
def s011111011111111 := child s01111101111111 false
set_option maxHeartbeats 0 in
theorem ts011111011111110 : val s011111011111110 = 0 := certify s011111011111110 (by decide +kernel)
def s0111110111111110 := child s011111011111111 true
def s0111110111111111 := child s011111011111111 false
set_option maxHeartbeats 0 in
theorem ts0111110111111110 : val s0111110111111110 = 0 := certify s0111110111111110 (by decide +kernel)
def s01111101111111110 := child s0111110111111111 true
def s01111101111111111 := child s0111110111111111 false
set_option maxHeartbeats 0 in
theorem ts01111101111111110 : val s01111101111111110 = 0 := certify s01111101111111110 (by decide +kernel)
def s011111011111111110 := child s01111101111111111 true
def s011111011111111111 := child s01111101111111111 false
set_option maxHeartbeats 0 in
theorem ts011111011111111110 : val s011111011111111110 = 0 := certify s011111011111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011111011111111111 : val s011111011111111111 = 4 := certify s011111011111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01111101111111111 : val s01111101111111111 = 4 := combine (s := s01111101111111111) (by decide +kernel) ts011111011111111110 ts011111011111111111
set_option maxHeartbeats 0 in
theorem ts0111110111111111 : val s0111110111111111 = 4 := combine (s := s0111110111111111) (by decide +kernel) ts01111101111111110 ts01111101111111111
set_option maxHeartbeats 0 in
theorem ts011111011111111 : val s011111011111111 = 4 := combine (s := s011111011111111) (by decide +kernel) ts0111110111111110 ts0111110111111111
set_option maxHeartbeats 0 in
theorem ts01111101111111 : val s01111101111111 = 4 := combine (s := s01111101111111) (by decide +kernel) ts011111011111110 ts011111011111111
set_option maxHeartbeats 0 in
theorem ts0111110111111 : val s0111110111111 = 13 := combine (s := s0111110111111) (by decide +kernel) ts01111101111110 ts01111101111111
set_option maxHeartbeats 0 in
theorem ts011111011111 : val s011111011111 = 17 := combine (s := s011111011111) (by decide +kernel) ts0111110111110 ts0111110111111
set_option maxHeartbeats 0 in
theorem ts01111101111 : val s01111101111 = 32 := combine (s := s01111101111) (by decide +kernel) ts011111011110 ts011111011111
set_option maxHeartbeats 0 in
theorem ts0111110111 : val s0111110111 = 42 := combine (s := s0111110111) (by decide +kernel) ts01111101110 ts01111101111
set_option maxHeartbeats 0 in
theorem ts011111011 : val s011111011 = 50 := combine (s := s011111011) (by decide +kernel) ts0111110110 ts0111110111
set_option maxHeartbeats 0 in
theorem ts01111101 : val s01111101 = 52 := combine (s := s01111101) (by decide +kernel) ts011111010 ts011111011
set_option maxHeartbeats 0 in
theorem ts0111110 : val s0111110 = 52 := combine (s := s0111110) (by decide +kernel) ts01111100 ts01111101
def s01111110 := child s0111111 true
def s01111111 := child s0111111 false
def s011111100 := child s01111110 true
def s011111101 := child s01111110 false
set_option maxHeartbeats 0 in
theorem ts011111100 : val s011111100 = 6 := certify s011111100 (by decide +kernel)
def s0111111010 := child s011111101 true
def s0111111011 := child s011111101 false
set_option maxHeartbeats 0 in
theorem ts0111111010 : val s0111111010 = 21 := certify s0111111010 (by decide +kernel)
def s01111110110 := child s0111111011 true
def s01111110111 := child s0111111011 false
set_option maxHeartbeats 0 in
theorem ts01111110110 : val s01111110110 = 15 := certify s01111110110 (by decide +kernel)
def s011111101110 := child s01111110111 true
def s011111101111 := child s01111110111 false
set_option maxHeartbeats 0 in
theorem ts011111101110 : val s011111101110 = 21 := certify s011111101110 (by decide +kernel)
def s0111111011110 := child s011111101111 true
def s0111111011111 := child s011111101111 false
set_option maxHeartbeats 0 in
theorem ts0111111011110 : val s0111111011110 = 9 := certify s0111111011110 (by decide +kernel)
def s01111110111110 := child s0111111011111 true
def s01111110111111 := child s0111111011111 false
set_option maxHeartbeats 0 in
theorem ts01111110111110 : val s01111110111110 = 15 := certify s01111110111110 (by decide +kernel)
def s011111101111110 := child s01111110111111 true
def s011111101111111 := child s01111110111111 false
set_option maxHeartbeats 0 in
theorem ts011111101111110 : val s011111101111110 = 9 := certify s011111101111110 (by decide +kernel)
def s0111111011111110 := child s011111101111111 true
def s0111111011111111 := child s011111101111111 false
set_option maxHeartbeats 0 in
theorem ts0111111011111110 : val s0111111011111110 = 0 := certify s0111111011111110 (by decide +kernel)
def s01111110111111110 := child s0111111011111111 true
def s01111110111111111 := child s0111111011111111 false
set_option maxHeartbeats 0 in
theorem ts01111110111111110 : val s01111110111111110 = 0 := certify s01111110111111110 (by decide +kernel)
def s011111101111111110 := child s01111110111111111 true
def s011111101111111111 := child s01111110111111111 false
set_option maxHeartbeats 0 in
theorem ts011111101111111110 : val s011111101111111110 = 3 := certify s011111101111111110 (by decide +kernel)
def s0111111011111111110 := child s011111101111111111 true
def s0111111011111111111 := child s011111101111111111 false
set_option maxHeartbeats 0 in
theorem ts0111111011111111110 : val s0111111011111111110 = 2 := certify s0111111011111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts0111111011111111111 : val s0111111011111111111 = 7 := certify s0111111011111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011111101111111111 : val s011111101111111111 = 9 := combine (s := s011111101111111111) (by decide +kernel) ts0111111011111111110 ts0111111011111111111
set_option maxHeartbeats 0 in
theorem ts01111110111111111 : val s01111110111111111 = 12 := combine (s := s01111110111111111) (by decide +kernel) ts011111101111111110 ts011111101111111111
set_option maxHeartbeats 0 in
theorem ts0111111011111111 : val s0111111011111111 = 12 := combine (s := s0111111011111111) (by decide +kernel) ts01111110111111110 ts01111110111111111
set_option maxHeartbeats 0 in
theorem ts011111101111111 : val s011111101111111 = 12 := combine (s := s011111101111111) (by decide +kernel) ts0111111011111110 ts0111111011111111
set_option maxHeartbeats 0 in
theorem ts01111110111111 : val s01111110111111 = 21 := combine (s := s01111110111111) (by decide +kernel) ts011111101111110 ts011111101111111
set_option maxHeartbeats 0 in
theorem ts0111111011111 : val s0111111011111 = 36 := combine (s := s0111111011111) (by decide +kernel) ts01111110111110 ts01111110111111
set_option maxHeartbeats 0 in
theorem ts011111101111 : val s011111101111 = 45 := combine (s := s011111101111) (by decide +kernel) ts0111111011110 ts0111111011111
set_option maxHeartbeats 0 in
theorem ts01111110111 : val s01111110111 = 66 := combine (s := s01111110111) (by decide +kernel) ts011111101110 ts011111101111
set_option maxHeartbeats 0 in
theorem ts0111111011 : val s0111111011 = 81 := combine (s := s0111111011) (by decide +kernel) ts01111110110 ts01111110111
set_option maxHeartbeats 0 in
theorem ts011111101 : val s011111101 = 102 := combine (s := s011111101) (by decide +kernel) ts0111111010 ts0111111011
set_option maxHeartbeats 0 in
theorem ts01111110 : val s01111110 = 108 := combine (s := s01111110) (by decide +kernel) ts011111100 ts011111101
def s011111110 := child s01111111 true
def s011111111 := child s01111111 false
def s0111111100 := child s011111110 true
def s0111111101 := child s011111110 false
set_option maxHeartbeats 0 in
theorem ts0111111100 : val s0111111100 = 0 := certify s0111111100 (by decide +kernel)
def s01111111010 := child s0111111101 true
def s01111111011 := child s0111111101 false
set_option maxHeartbeats 0 in
theorem ts01111111010 : val s01111111010 = 0 := certify s01111111010 (by decide +kernel)
def s011111110110 := child s01111111011 true
def s011111110111 := child s01111111011 false
set_option maxHeartbeats 0 in
theorem ts011111110110 : val s011111110110 = 0 := certify s011111110110 (by decide +kernel)
def s0111111101110 := child s011111110111 true
def s0111111101111 := child s011111110111 false
set_option maxHeartbeats 0 in
theorem ts0111111101110 : val s0111111101110 = 0 := certify s0111111101110 (by decide +kernel)
def s01111111011110 := child s0111111101111 true
def s01111111011111 := child s0111111101111 false
set_option maxHeartbeats 0 in
theorem ts01111111011110 : val s01111111011110 = 0 := certify s01111111011110 (by decide +kernel)
def s011111110111110 := child s01111111011111 true
def s011111110111111 := child s01111111011111 false
set_option maxHeartbeats 0 in
theorem ts011111110111110 : val s011111110111110 = 0 := certify s011111110111110 (by decide +kernel)
def s0111111101111110 := child s011111110111111 true
def s0111111101111111 := child s011111110111111 false
set_option maxHeartbeats 0 in
theorem ts0111111101111110 : val s0111111101111110 = 0 := certify s0111111101111110 (by decide +kernel)
def s01111111011111110 := child s0111111101111111 true
def s01111111011111111 := child s0111111101111111 false
set_option maxHeartbeats 0 in
theorem ts01111111011111110 : val s01111111011111110 = 0 := certify s01111111011111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01111111011111111 : val s01111111011111111 = 2 := certify s01111111011111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts0111111101111111 : val s0111111101111111 = 2 := combine (s := s0111111101111111) (by decide +kernel) ts01111111011111110 ts01111111011111111
set_option maxHeartbeats 0 in
theorem ts011111110111111 : val s011111110111111 = 2 := combine (s := s011111110111111) (by decide +kernel) ts0111111101111110 ts0111111101111111
set_option maxHeartbeats 0 in
theorem ts01111111011111 : val s01111111011111 = 2 := combine (s := s01111111011111) (by decide +kernel) ts011111110111110 ts011111110111111
set_option maxHeartbeats 0 in
theorem ts0111111101111 : val s0111111101111 = 2 := combine (s := s0111111101111) (by decide +kernel) ts01111111011110 ts01111111011111
set_option maxHeartbeats 0 in
theorem ts011111110111 : val s011111110111 = 2 := combine (s := s011111110111) (by decide +kernel) ts0111111101110 ts0111111101111
set_option maxHeartbeats 0 in
theorem ts01111111011 : val s01111111011 = 2 := combine (s := s01111111011) (by decide +kernel) ts011111110110 ts011111110111
set_option maxHeartbeats 0 in
theorem ts0111111101 : val s0111111101 = 2 := combine (s := s0111111101) (by decide +kernel) ts01111111010 ts01111111011
set_option maxHeartbeats 0 in
theorem ts011111110 : val s011111110 = 2 := combine (s := s011111110) (by decide +kernel) ts0111111100 ts0111111101
def s0111111110 := child s011111111 true
def s0111111111 := child s011111111 false
def s01111111100 := child s0111111110 true
def s01111111101 := child s0111111110 false
set_option maxHeartbeats 0 in
theorem ts01111111100 : val s01111111100 = 9 := certify s01111111100 (by decide +kernel)
def s011111111010 := child s01111111101 true
def s011111111011 := child s01111111101 false
set_option maxHeartbeats 0 in
theorem ts011111111010 : val s011111111010 = 0 := certify s011111111010 (by decide +kernel)
def s0111111110110 := child s011111111011 true
def s0111111110111 := child s011111111011 false
set_option maxHeartbeats 0 in
theorem ts0111111110110 : val s0111111110110 = 4 := certify s0111111110110 (by decide +kernel)
def s01111111101110 := child s0111111110111 true
def s01111111101111 := child s0111111110111 false
set_option maxHeartbeats 0 in
theorem ts01111111101110 : val s01111111101110 = 0 := certify s01111111101110 (by decide +kernel)
def s011111111011110 := child s01111111101111 true
def s011111111011111 := child s01111111101111 false
set_option maxHeartbeats 0 in
theorem ts011111111011110 : val s011111111011110 = 9 := certify s011111111011110 (by decide +kernel)
def s0111111110111110 := child s011111111011111 true
def s0111111110111111 := child s011111111011111 false
set_option maxHeartbeats 0 in
theorem ts0111111110111110 : val s0111111110111110 = 0 := certify s0111111110111110 (by decide +kernel)
def s01111111101111110 := child s0111111110111111 true
def s01111111101111111 := child s0111111110111111 false
set_option maxHeartbeats 0 in
theorem ts01111111101111110 : val s01111111101111110 = 0 := certify s01111111101111110 (by decide +kernel)
def s011111111011111110 := child s01111111101111111 true
def s011111111011111111 := child s01111111101111111 false
set_option maxHeartbeats 0 in
theorem ts011111111011111110 : val s011111111011111110 = 1 := certify s011111111011111110 (by decide +kernel)
def s0111111110111111110 := child s011111111011111111 true
def s0111111110111111111 := child s011111111011111111 false
set_option maxHeartbeats 0 in
theorem ts0111111110111111110 : val s0111111110111111110 = 0 := certify s0111111110111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts0111111110111111111 : val s0111111110111111111 = 3 := certify s0111111110111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011111111011111111 : val s011111111011111111 = 3 := combine (s := s011111111011111111) (by decide +kernel) ts0111111110111111110 ts0111111110111111111
set_option maxHeartbeats 0 in
theorem ts01111111101111111 : val s01111111101111111 = 4 := combine (s := s01111111101111111) (by decide +kernel) ts011111111011111110 ts011111111011111111
set_option maxHeartbeats 0 in
theorem ts0111111110111111 : val s0111111110111111 = 4 := combine (s := s0111111110111111) (by decide +kernel) ts01111111101111110 ts01111111101111111
set_option maxHeartbeats 0 in
theorem ts011111111011111 : val s011111111011111 = 4 := combine (s := s011111111011111) (by decide +kernel) ts0111111110111110 ts0111111110111111
set_option maxHeartbeats 0 in
theorem ts01111111101111 : val s01111111101111 = 13 := combine (s := s01111111101111) (by decide +kernel) ts011111111011110 ts011111111011111
set_option maxHeartbeats 0 in
theorem ts0111111110111 : val s0111111110111 = 13 := combine (s := s0111111110111) (by decide +kernel) ts01111111101110 ts01111111101111
set_option maxHeartbeats 0 in
theorem ts011111111011 : val s011111111011 = 17 := combine (s := s011111111011) (by decide +kernel) ts0111111110110 ts0111111110111
set_option maxHeartbeats 0 in
theorem ts01111111101 : val s01111111101 = 17 := combine (s := s01111111101) (by decide +kernel) ts011111111010 ts011111111011
set_option maxHeartbeats 0 in
theorem ts0111111110 : val s0111111110 = 26 := combine (s := s0111111110) (by decide +kernel) ts01111111100 ts01111111101
def s01111111110 := child s0111111111 true
def s01111111111 := child s0111111111 false
def s011111111100 := child s01111111110 true
def s011111111101 := child s01111111110 false
set_option maxHeartbeats 0 in
theorem ts011111111100 : val s011111111100 = 0 := certify s011111111100 (by decide +kernel)
def s0111111111010 := child s011111111101 true
def s0111111111011 := child s011111111101 false
set_option maxHeartbeats 0 in
theorem ts0111111111010 : val s0111111111010 = 4 := certify s0111111111010 (by decide +kernel)
def s01111111110110 := child s0111111111011 true
def s01111111110111 := child s0111111111011 false
set_option maxHeartbeats 0 in
theorem ts01111111110110 : val s01111111110110 = 9 := certify s01111111110110 (by decide +kernel)
def s011111111101110 := child s01111111110111 true
def s011111111101111 := child s01111111110111 false
set_option maxHeartbeats 0 in
theorem ts011111111101110 : val s011111111101110 = 0 := certify s011111111101110 (by decide +kernel)
def s0111111111011110 := child s011111111101111 true
def s0111111111011111 := child s011111111101111 false
set_option maxHeartbeats 0 in
theorem ts0111111111011110 : val s0111111111011110 = 0 := certify s0111111111011110 (by decide +kernel)
def s01111111110111110 := child s0111111111011111 true
def s01111111110111111 := child s0111111111011111 false
set_option maxHeartbeats 0 in
theorem ts01111111110111110 : val s01111111110111110 = 0 := certify s01111111110111110 (by decide +kernel)
def s011111111101111110 := child s01111111110111111 true
def s011111111101111111 := child s01111111110111111 false
set_option maxHeartbeats 0 in
theorem ts011111111101111110 : val s011111111101111110 = 0 := certify s011111111101111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011111111101111111 : val s011111111101111111 = 4 := certify s011111111101111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01111111110111111 : val s01111111110111111 = 4 := combine (s := s01111111110111111) (by decide +kernel) ts011111111101111110 ts011111111101111111
set_option maxHeartbeats 0 in
theorem ts0111111111011111 : val s0111111111011111 = 4 := combine (s := s0111111111011111) (by decide +kernel) ts01111111110111110 ts01111111110111111
set_option maxHeartbeats 0 in
theorem ts011111111101111 : val s011111111101111 = 4 := combine (s := s011111111101111) (by decide +kernel) ts0111111111011110 ts0111111111011111
set_option maxHeartbeats 0 in
theorem ts01111111110111 : val s01111111110111 = 4 := combine (s := s01111111110111) (by decide +kernel) ts011111111101110 ts011111111101111
set_option maxHeartbeats 0 in
theorem ts0111111111011 : val s0111111111011 = 13 := combine (s := s0111111111011) (by decide +kernel) ts01111111110110 ts01111111110111
set_option maxHeartbeats 0 in
theorem ts011111111101 : val s011111111101 = 17 := combine (s := s011111111101) (by decide +kernel) ts0111111111010 ts0111111111011
set_option maxHeartbeats 0 in
theorem ts01111111110 : val s01111111110 = 17 := combine (s := s01111111110) (by decide +kernel) ts011111111100 ts011111111101
def s011111111110 := child s01111111111 true
def s011111111111 := child s01111111111 false
def s0111111111100 := child s011111111110 true
def s0111111111101 := child s011111111110 false
set_option maxHeartbeats 0 in
theorem ts0111111111100 : val s0111111111100 = 9 := certify s0111111111100 (by decide +kernel)
def s01111111111010 := child s0111111111101 true
def s01111111111011 := child s0111111111101 false
set_option maxHeartbeats 0 in
theorem ts01111111111010 : val s01111111111010 = 15 := certify s01111111111010 (by decide +kernel)
def s011111111110110 := child s01111111111011 true
def s011111111110111 := child s01111111111011 false
set_option maxHeartbeats 0 in
theorem ts011111111110110 : val s011111111110110 = 9 := certify s011111111110110 (by decide +kernel)
def s0111111111101110 := child s011111111110111 true
def s0111111111101111 := child s011111111110111 false
set_option maxHeartbeats 0 in
theorem ts0111111111101110 : val s0111111111101110 = 0 := certify s0111111111101110 (by decide +kernel)
def s01111111111011110 := child s0111111111101111 true
def s01111111111011111 := child s0111111111101111 false
set_option maxHeartbeats 0 in
theorem ts01111111111011110 : val s01111111111011110 = 0 := certify s01111111111011110 (by decide +kernel)
def s011111111110111110 := child s01111111111011111 true
def s011111111110111111 := child s01111111111011111 false
set_option maxHeartbeats 0 in
theorem ts011111111110111110 : val s011111111110111110 = 3 := certify s011111111110111110 (by decide +kernel)
def s0111111111101111110 := child s011111111110111111 true
def s0111111111101111111 := child s011111111110111111 false
set_option maxHeartbeats 0 in
theorem ts0111111111101111110 : val s0111111111101111110 = 2 := certify s0111111111101111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts0111111111101111111 : val s0111111111101111111 = 7 := certify s0111111111101111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011111111110111111 : val s011111111110111111 = 9 := combine (s := s011111111110111111) (by decide +kernel) ts0111111111101111110 ts0111111111101111111
set_option maxHeartbeats 0 in
theorem ts01111111111011111 : val s01111111111011111 = 12 := combine (s := s01111111111011111) (by decide +kernel) ts011111111110111110 ts011111111110111111
set_option maxHeartbeats 0 in
theorem ts0111111111101111 : val s0111111111101111 = 12 := combine (s := s0111111111101111) (by decide +kernel) ts01111111111011110 ts01111111111011111
set_option maxHeartbeats 0 in
theorem ts011111111110111 : val s011111111110111 = 12 := combine (s := s011111111110111) (by decide +kernel) ts0111111111101110 ts0111111111101111
set_option maxHeartbeats 0 in
theorem ts01111111111011 : val s01111111111011 = 21 := combine (s := s01111111111011) (by decide +kernel) ts011111111110110 ts011111111110111
set_option maxHeartbeats 0 in
theorem ts0111111111101 : val s0111111111101 = 36 := combine (s := s0111111111101) (by decide +kernel) ts01111111111010 ts01111111111011
set_option maxHeartbeats 0 in
theorem ts011111111110 : val s011111111110 = 45 := combine (s := s011111111110) (by decide +kernel) ts0111111111100 ts0111111111101
def s0111111111110 := child s011111111111 true
def s0111111111111 := child s011111111111 false
def s01111111111100 := child s0111111111110 true
def s01111111111101 := child s0111111111110 false
set_option maxHeartbeats 0 in
theorem ts01111111111100 : val s01111111111100 = 0 := certify s01111111111100 (by decide +kernel)
def s011111111111010 := child s01111111111101 true
def s011111111111011 := child s01111111111101 false
set_option maxHeartbeats 0 in
theorem ts011111111111010 : val s011111111111010 = 0 := certify s011111111111010 (by decide +kernel)
def s0111111111110110 := child s011111111111011 true
def s0111111111110111 := child s011111111111011 false
set_option maxHeartbeats 0 in
theorem ts0111111111110110 : val s0111111111110110 = 0 := certify s0111111111110110 (by decide +kernel)
def s01111111111101110 := child s0111111111110111 true
def s01111111111101111 := child s0111111111110111 false
set_option maxHeartbeats 0 in
theorem ts01111111111101110 : val s01111111111101110 = 0 := certify s01111111111101110 (by decide +kernel)
def s011111111111011110 := child s01111111111101111 true
def s011111111111011111 := child s01111111111101111 false
set_option maxHeartbeats 0 in
theorem ts011111111111011110 : val s011111111111011110 = 0 := certify s011111111111011110 (by decide +kernel)
def s0111111111110111110 := child s011111111111011111 true
def s0111111111110111111 := child s011111111111011111 false
set_option maxHeartbeats 0 in
theorem ts0111111111110111110 : val s0111111111110111110 = 0 := certify s0111111111110111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts0111111111110111111 : val s0111111111110111111 = 4 := certify s0111111111110111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011111111111011111 : val s011111111111011111 = 4 := combine (s := s011111111111011111) (by decide +kernel) ts0111111111110111110 ts0111111111110111111
set_option maxHeartbeats 0 in
theorem ts01111111111101111 : val s01111111111101111 = 4 := combine (s := s01111111111101111) (by decide +kernel) ts011111111111011110 ts011111111111011111
set_option maxHeartbeats 0 in
theorem ts0111111111110111 : val s0111111111110111 = 4 := combine (s := s0111111111110111) (by decide +kernel) ts01111111111101110 ts01111111111101111
set_option maxHeartbeats 0 in
theorem ts011111111111011 : val s011111111111011 = 4 := combine (s := s011111111111011) (by decide +kernel) ts0111111111110110 ts0111111111110111
set_option maxHeartbeats 0 in
theorem ts01111111111101 : val s01111111111101 = 4 := combine (s := s01111111111101) (by decide +kernel) ts011111111111010 ts011111111111011
set_option maxHeartbeats 0 in
theorem ts0111111111110 : val s0111111111110 = 4 := combine (s := s0111111111110) (by decide +kernel) ts01111111111100 ts01111111111101
def s01111111111110 := child s0111111111111 true
def s01111111111111 := child s0111111111111 false
def s011111111111100 := child s01111111111110 true
def s011111111111101 := child s01111111111110 false
set_option maxHeartbeats 0 in
theorem ts011111111111100 : val s011111111111100 = 9 := certify s011111111111100 (by decide +kernel)
def s0111111111111010 := child s011111111111101 true
def s0111111111111011 := child s011111111111101 false
set_option maxHeartbeats 0 in
theorem ts0111111111111010 : val s0111111111111010 = 0 := certify s0111111111111010 (by decide +kernel)
def s01111111111110110 := child s0111111111111011 true
def s01111111111110111 := child s0111111111111011 false
set_option maxHeartbeats 0 in
theorem ts01111111111110110 : val s01111111111110110 = 0 := certify s01111111111110110 (by decide +kernel)
def s011111111111101110 := child s01111111111110111 true
def s011111111111101111 := child s01111111111110111 false
set_option maxHeartbeats 0 in
theorem ts011111111111101110 : val s011111111111101110 = 3 := certify s011111111111101110 (by decide +kernel)
def s0111111111111011110 := child s011111111111101111 true
def s0111111111111011111 := child s011111111111101111 false
set_option maxHeartbeats 0 in
theorem ts0111111111111011110 : val s0111111111111011110 = 0 := certify s0111111111111011110 (by decide +kernel)
def s01111111111110111110 := child s0111111111111011111 true
def s01111111111110111111 := child s0111111111111011111 false
set_option maxHeartbeats 0 in
theorem ts01111111111110111110 : val s01111111111110111110 = 3 := certify s01111111111110111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01111111111110111111 : val s01111111111110111111 = 6 := certify s01111111111110111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts0111111111111011111 : val s0111111111111011111 = 9 := combine (s := s0111111111111011111) (by decide +kernel) ts01111111111110111110 ts01111111111110111111
set_option maxHeartbeats 0 in
theorem ts011111111111101111 : val s011111111111101111 = 9 := combine (s := s011111111111101111) (by decide +kernel) ts0111111111111011110 ts0111111111111011111
set_option maxHeartbeats 0 in
theorem ts01111111111110111 : val s01111111111110111 = 12 := combine (s := s01111111111110111) (by decide +kernel) ts011111111111101110 ts011111111111101111
set_option maxHeartbeats 0 in
theorem ts0111111111111011 : val s0111111111111011 = 12 := combine (s := s0111111111111011) (by decide +kernel) ts01111111111110110 ts01111111111110111
set_option maxHeartbeats 0 in
theorem ts011111111111101 : val s011111111111101 = 12 := combine (s := s011111111111101) (by decide +kernel) ts0111111111111010 ts0111111111111011
set_option maxHeartbeats 0 in
theorem ts01111111111110 : val s01111111111110 = 21 := combine (s := s01111111111110) (by decide +kernel) ts011111111111100 ts011111111111101
def s011111111111110 := child s01111111111111 true
def s011111111111111 := child s01111111111111 false
def s0111111111111100 := child s011111111111110 true
def s0111111111111101 := child s011111111111110 false
set_option maxHeartbeats 0 in
theorem ts0111111111111100 : val s0111111111111100 = 0 := certify s0111111111111100 (by decide +kernel)
def s01111111111111010 := child s0111111111111101 true
def s01111111111111011 := child s0111111111111101 false
set_option maxHeartbeats 0 in
theorem ts01111111111111010 : val s01111111111111010 = 0 := certify s01111111111111010 (by decide +kernel)
def s011111111111110110 := child s01111111111111011 true
def s011111111111110111 := child s01111111111111011 false
set_option maxHeartbeats 0 in
theorem ts011111111111110110 : val s011111111111110110 = 0 := certify s011111111111110110 (by decide +kernel)
def s0111111111111101110 := child s011111111111110111 true
def s0111111111111101111 := child s011111111111110111 false
set_option maxHeartbeats 0 in
theorem ts0111111111111101110 : val s0111111111111101110 = 3 := certify s0111111111111101110 (by decide +kernel)
def s01111111111111011110 := child s0111111111111101111 true
def s01111111111111011111 := child s0111111111111101111 false
set_option maxHeartbeats 0 in
theorem ts01111111111111011110 : val s01111111111111011110 = 3 := certify s01111111111111011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01111111111111011111 : val s01111111111111011111 = 6 := certify s01111111111111011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts0111111111111101111 : val s0111111111111101111 = 9 := combine (s := s0111111111111101111) (by decide +kernel) ts01111111111111011110 ts01111111111111011111
set_option maxHeartbeats 0 in
theorem ts011111111111110111 : val s011111111111110111 = 12 := combine (s := s011111111111110111) (by decide +kernel) ts0111111111111101110 ts0111111111111101111
set_option maxHeartbeats 0 in
theorem ts01111111111111011 : val s01111111111111011 = 12 := combine (s := s01111111111111011) (by decide +kernel) ts011111111111110110 ts011111111111110111
set_option maxHeartbeats 0 in
theorem ts0111111111111101 : val s0111111111111101 = 12 := combine (s := s0111111111111101) (by decide +kernel) ts01111111111111010 ts01111111111111011
set_option maxHeartbeats 0 in
theorem ts011111111111110 : val s011111111111110 = 12 := combine (s := s011111111111110) (by decide +kernel) ts0111111111111100 ts0111111111111101
def s0111111111111110 := child s011111111111111 true
def s0111111111111111 := child s011111111111111 false
def s01111111111111100 := child s0111111111111110 true
def s01111111111111101 := child s0111111111111110 false
set_option maxHeartbeats 0 in
theorem ts01111111111111100 : val s01111111111111100 = 0 := certify s01111111111111100 (by decide +kernel)
def s011111111111111010 := child s01111111111111101 true
def s011111111111111011 := child s01111111111111101 false
set_option maxHeartbeats 0 in
theorem ts011111111111111010 : val s011111111111111010 = 6 := certify s011111111111111010 (by decide +kernel)
def s0111111111111110110 := child s011111111111111011 true
def s0111111111111110111 := child s011111111111111011 false
set_option maxHeartbeats 0 in
theorem ts0111111111111110110 : val s0111111111111110110 = 4 := certify s0111111111111110110 (by decide +kernel)
def s01111111111111101110 := child s0111111111111110111 true
def s01111111111111101111 := child s0111111111111110111 false
set_option maxHeartbeats 0 in
theorem ts01111111111111101110 : val s01111111111111101110 = 12 := certify s01111111111111101110 (by decide +kernel)
def s011111111111111011110 := child s01111111111111101111 true
def s011111111111111011111 := child s01111111111111101111 false
set_option maxHeartbeats 0 in
theorem ts011111111111111011110 : val s011111111111111011110 = 1 := certify s011111111111111011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011111111111111011111 : val s011111111111111011111 = 17 := certify s011111111111111011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts01111111111111101111 : val s01111111111111101111 = 18 := combine (s := s01111111111111101111) (by decide +kernel) ts011111111111111011110 ts011111111111111011111
set_option maxHeartbeats 0 in
theorem ts0111111111111110111 : val s0111111111111110111 = 30 := combine (s := s0111111111111110111) (by decide +kernel) ts01111111111111101110 ts01111111111111101111
set_option maxHeartbeats 0 in
theorem ts011111111111111011 : val s011111111111111011 = 34 := combine (s := s011111111111111011) (by decide +kernel) ts0111111111111110110 ts0111111111111110111
set_option maxHeartbeats 0 in
theorem ts01111111111111101 : val s01111111111111101 = 40 := combine (s := s01111111111111101) (by decide +kernel) ts011111111111111010 ts011111111111111011
set_option maxHeartbeats 0 in
theorem ts0111111111111110 : val s0111111111111110 = 40 := combine (s := s0111111111111110) (by decide +kernel) ts01111111111111100 ts01111111111111101
def s01111111111111110 := child s0111111111111111 true
def s01111111111111111 := child s0111111111111111 false
set_option maxHeartbeats 0 in
theorem ts01111111111111110 : val s01111111111111110 = 0 := certify s01111111111111110 (by decide +kernel)
def s011111111111111110 := child s01111111111111111 true
def s011111111111111111 := child s01111111111111111 false
set_option maxHeartbeats 0 in
theorem ts011111111111111110 : val s011111111111111110 = 2 := certify s011111111111111110 (by decide +kernel)
def s0111111111111111110 := child s011111111111111111 true
def s0111111111111111111 := child s011111111111111111 false
set_option maxHeartbeats 0 in
theorem ts0111111111111111110 : val s0111111111111111110 = 1 := certify s0111111111111111110 (by decide +kernel)
def s01111111111111111110 := child s0111111111111111111 true
def s01111111111111111111 := child s0111111111111111111 false
set_option maxHeartbeats 0 in
theorem ts01111111111111111110 : val s01111111111111111110 = 5 := certify s01111111111111111110 (by decide +kernel)
def s011111111111111111110 := child s01111111111111111111 true
def s011111111111111111111 := child s01111111111111111111 false
set_option maxHeartbeats 0 in
theorem ts011111111111111111110 : val s011111111111111111110 = 0 := certify s011111111111111111110 (by decide +kernel)
def s0111111111111111111110 := child s011111111111111111111 true
def s0111111111111111111111 := child s011111111111111111111 false
set_option maxHeartbeats 0 in
theorem ts0111111111111111111110 : val s0111111111111111111110 = 1 := certify s0111111111111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts0111111111111111111111 : val s0111111111111111111111 = 2 := certify s0111111111111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts011111111111111111111 : val s011111111111111111111 = 3 := combine (s := s011111111111111111111) (by decide +kernel) ts0111111111111111111110 ts0111111111111111111111
set_option maxHeartbeats 0 in
theorem ts01111111111111111111 : val s01111111111111111111 = 3 := combine (s := s01111111111111111111) (by decide +kernel) ts011111111111111111110 ts011111111111111111111
set_option maxHeartbeats 0 in
theorem ts0111111111111111111 : val s0111111111111111111 = 8 := combine (s := s0111111111111111111) (by decide +kernel) ts01111111111111111110 ts01111111111111111111
set_option maxHeartbeats 0 in
theorem ts011111111111111111 : val s011111111111111111 = 9 := combine (s := s011111111111111111) (by decide +kernel) ts0111111111111111110 ts0111111111111111111
set_option maxHeartbeats 0 in
theorem ts01111111111111111 : val s01111111111111111 = 11 := combine (s := s01111111111111111) (by decide +kernel) ts011111111111111110 ts011111111111111111
set_option maxHeartbeats 0 in
theorem ts0111111111111111 : val s0111111111111111 = 11 := combine (s := s0111111111111111) (by decide +kernel) ts01111111111111110 ts01111111111111111
set_option maxHeartbeats 0 in
theorem ts011111111111111 : val s011111111111111 = 51 := combine (s := s011111111111111) (by decide +kernel) ts0111111111111110 ts0111111111111111
set_option maxHeartbeats 0 in
theorem ts01111111111111 : val s01111111111111 = 63 := combine (s := s01111111111111) (by decide +kernel) ts011111111111110 ts011111111111111
set_option maxHeartbeats 0 in
theorem ts0111111111111 : val s0111111111111 = 84 := combine (s := s0111111111111) (by decide +kernel) ts01111111111110 ts01111111111111
set_option maxHeartbeats 0 in
theorem ts011111111111 : val s011111111111 = 88 := combine (s := s011111111111) (by decide +kernel) ts0111111111110 ts0111111111111
set_option maxHeartbeats 0 in
theorem ts01111111111 : val s01111111111 = 133 := combine (s := s01111111111) (by decide +kernel) ts011111111110 ts011111111111
set_option maxHeartbeats 0 in
theorem ts0111111111 : val s0111111111 = 150 := combine (s := s0111111111) (by decide +kernel) ts01111111110 ts01111111111
set_option maxHeartbeats 0 in
theorem ts011111111 : val s011111111 = 176 := combine (s := s011111111) (by decide +kernel) ts0111111110 ts0111111111
set_option maxHeartbeats 0 in
theorem ts01111111 : val s01111111 = 178 := combine (s := s01111111) (by decide +kernel) ts011111110 ts011111111
set_option maxHeartbeats 0 in
theorem ts0111111 : val s0111111 = 286 := combine (s := s0111111) (by decide +kernel) ts01111110 ts01111111
set_option maxHeartbeats 0 in
theorem ts011111 : val s011111 = 338 := combine (s := s011111) (by decide +kernel) ts0111110 ts0111111
set_option maxHeartbeats 0 in
theorem ts01111 : val s01111 = 414 := combine (s := s01111) (by decide +kernel) ts011110 ts011111
set_option maxHeartbeats 0 in
theorem ts0111 : val s0111 = 431 := combine (s := s0111) (by decide +kernel) ts01110 ts01111
set_option maxHeartbeats 0 in
theorem ts011 : val s011 = 544 := combine (s := s011) (by decide +kernel) ts0110 ts0111
set_option maxHeartbeats 0 in
theorem ts01 : val s01 = 580 := combine (s := s01) (by decide +kernel) ts010 ts011
set_option maxHeartbeats 0 in
theorem ts0 : val s0 = 625 := combine (s := s0) (by decide +kernel) ts00 ts01
def s10 := child s1 true
def s11 := child s1 false
def s100 := child s10 true
def s101 := child s10 false
def s1000 := child s100 true
def s1001 := child s100 false
set_option maxHeartbeats 0 in
theorem ts1000 : val s1000 = 0 := certify s1000 (by decide +kernel)
def s10010 := child s1001 true
def s10011 := child s1001 false
def s100100 := child s10010 true
def s100101 := child s10010 false
set_option maxHeartbeats 0 in
theorem ts100100 : val s100100 = 0 := certify s100100 (by decide +kernel)
def s1001010 := child s100101 true
def s1001011 := child s100101 false
set_option maxHeartbeats 0 in
theorem ts1001010 : val s1001010 = 0 := certify s1001010 (by decide +kernel)
def s10010110 := child s1001011 true
def s10010111 := child s1001011 false
set_option maxHeartbeats 0 in
theorem ts10010110 : val s10010110 = 0 := certify s10010110 (by decide +kernel)
def s100101110 := child s10010111 true
def s100101111 := child s10010111 false
set_option maxHeartbeats 0 in
theorem ts100101110 : val s100101110 = 5 := certify s100101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts100101111 : val s100101111 = 19 := certify s100101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10010111 : val s10010111 = 24 := combine (s := s10010111) (by decide +kernel) ts100101110 ts100101111
set_option maxHeartbeats 0 in
theorem ts1001011 : val s1001011 = 24 := combine (s := s1001011) (by decide +kernel) ts10010110 ts10010111
set_option maxHeartbeats 0 in
theorem ts100101 : val s100101 = 24 := combine (s := s100101) (by decide +kernel) ts1001010 ts1001011
set_option maxHeartbeats 0 in
theorem ts10010 : val s10010 = 24 := combine (s := s10010) (by decide +kernel) ts100100 ts100101
def s100110 := child s10011 true
def s100111 := child s10011 false
set_option maxHeartbeats 0 in
theorem ts100110 : val s100110 = 13 := certify s100110 (by decide +kernel)
def s1001110 := child s100111 true
def s1001111 := child s100111 false
set_option maxHeartbeats 0 in
theorem ts1001110 : val s1001110 = 0 := certify s1001110 (by decide +kernel)
def s10011110 := child s1001111 true
def s10011111 := child s1001111 false
def s100111100 := child s10011110 true
def s100111101 := child s10011110 false
set_option maxHeartbeats 0 in
theorem ts100111100 : val s100111100 = 5 := certify s100111100 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts100111101 : val s100111101 = 19 := certify s100111101 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10011110 : val s10011110 = 24 := combine (s := s10011110) (by decide +kernel) ts100111100 ts100111101
def s100111110 := child s10011111 true
def s100111111 := child s10011111 false
set_option maxHeartbeats 0 in
theorem ts100111110 : val s100111110 = 10 := certify s100111110 (by decide +kernel)
def s1001111110 := child s100111111 true
def s1001111111 := child s100111111 false
set_option maxHeartbeats 0 in
theorem ts1001111110 : val s1001111110 = 2 := certify s1001111110 (by decide +kernel)
def s10011111110 := child s1001111111 true
def s10011111111 := child s1001111111 false
set_option maxHeartbeats 0 in
theorem ts10011111110 : val s10011111110 = 0 := certify s10011111110 (by decide +kernel)
def s100111111110 := child s10011111111 true
def s100111111111 := child s10011111111 false
set_option maxHeartbeats 0 in
theorem ts100111111110 : val s100111111110 = 10 := certify s100111111110 (by decide +kernel)
def s1001111111110 := child s100111111111 true
def s1001111111111 := child s100111111111 false
set_option maxHeartbeats 0 in
theorem ts1001111111110 : val s1001111111110 = 9 := certify s1001111111110 (by decide +kernel)
def s10011111111110 := child s1001111111111 true
def s10011111111111 := child s1001111111111 false
set_option maxHeartbeats 0 in
theorem ts10011111111110 : val s10011111111110 = 8 := certify s10011111111110 (by decide +kernel)
def s100111111111110 := child s10011111111111 true
def s100111111111111 := child s10011111111111 false
set_option maxHeartbeats 0 in
theorem ts100111111111110 : val s100111111111110 = 0 := certify s100111111111110 (by decide +kernel)
def s1001111111111110 := child s100111111111111 true
def s1001111111111111 := child s100111111111111 false
set_option maxHeartbeats 0 in
theorem ts1001111111111110 : val s1001111111111110 = 9 := certify s1001111111111110 (by decide +kernel)
def s10011111111111110 := child s1001111111111111 true
def s10011111111111111 := child s1001111111111111 false
set_option maxHeartbeats 0 in
theorem ts10011111111111110 : val s10011111111111110 = 1 := certify s10011111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10011111111111111 : val s10011111111111111 = 3 := certify s10011111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1001111111111111 : val s1001111111111111 = 4 := combine (s := s1001111111111111) (by decide +kernel) ts10011111111111110 ts10011111111111111
set_option maxHeartbeats 0 in
theorem ts100111111111111 : val s100111111111111 = 13 := combine (s := s100111111111111) (by decide +kernel) ts1001111111111110 ts1001111111111111
set_option maxHeartbeats 0 in
theorem ts10011111111111 : val s10011111111111 = 13 := combine (s := s10011111111111) (by decide +kernel) ts100111111111110 ts100111111111111
set_option maxHeartbeats 0 in
theorem ts1001111111111 : val s1001111111111 = 21 := combine (s := s1001111111111) (by decide +kernel) ts10011111111110 ts10011111111111
set_option maxHeartbeats 0 in
theorem ts100111111111 : val s100111111111 = 30 := combine (s := s100111111111) (by decide +kernel) ts1001111111110 ts1001111111111
set_option maxHeartbeats 0 in
theorem ts10011111111 : val s10011111111 = 40 := combine (s := s10011111111) (by decide +kernel) ts100111111110 ts100111111111
set_option maxHeartbeats 0 in
theorem ts1001111111 : val s1001111111 = 40 := combine (s := s1001111111) (by decide +kernel) ts10011111110 ts10011111111
set_option maxHeartbeats 0 in
theorem ts100111111 : val s100111111 = 42 := combine (s := s100111111) (by decide +kernel) ts1001111110 ts1001111111
set_option maxHeartbeats 0 in
theorem ts10011111 : val s10011111 = 52 := combine (s := s10011111) (by decide +kernel) ts100111110 ts100111111
set_option maxHeartbeats 0 in
theorem ts1001111 : val s1001111 = 76 := combine (s := s1001111) (by decide +kernel) ts10011110 ts10011111
set_option maxHeartbeats 0 in
theorem ts100111 : val s100111 = 76 := combine (s := s100111) (by decide +kernel) ts1001110 ts1001111
set_option maxHeartbeats 0 in
theorem ts10011 : val s10011 = 89 := combine (s := s10011) (by decide +kernel) ts100110 ts100111
set_option maxHeartbeats 0 in
theorem ts1001 : val s1001 = 113 := combine (s := s1001) (by decide +kernel) ts10010 ts10011
set_option maxHeartbeats 0 in
theorem ts100 : val s100 = 113 := combine (s := s100) (by decide +kernel) ts1000 ts1001
def s1010 := child s101 true
def s1011 := child s101 false
def s10100 := child s1010 true
def s10101 := child s1010 false
set_option maxHeartbeats 0 in
theorem ts10100 : val s10100 = 13 := certify s10100 (by decide +kernel)
def s101010 := child s10101 true
def s101011 := child s10101 false
set_option maxHeartbeats 0 in
theorem ts101010 : val s101010 = 6 := certify s101010 (by decide +kernel)
def s1010110 := child s101011 true
def s1010111 := child s101011 false
set_option maxHeartbeats 0 in
theorem ts1010110 : val s1010110 = 0 := certify s1010110 (by decide +kernel)
def s10101110 := child s1010111 true
def s10101111 := child s1010111 false
set_option maxHeartbeats 0 in
theorem ts10101110 : val s10101110 = 0 := certify s10101110 (by decide +kernel)
def s101011110 := child s10101111 true
def s101011111 := child s10101111 false
set_option maxHeartbeats 0 in
theorem ts101011110 : val s101011110 = 6 := certify s101011110 (by decide +kernel)
def s1010111110 := child s101011111 true
def s1010111111 := child s101011111 false
set_option maxHeartbeats 0 in
theorem ts1010111110 : val s1010111110 = 1 := certify s1010111110 (by decide +kernel)
def s10101111110 := child s1010111111 true
def s10101111111 := child s1010111111 false
set_option maxHeartbeats 0 in
theorem ts10101111110 : val s10101111110 = 0 := certify s10101111110 (by decide +kernel)
def s101011111110 := child s10101111111 true
def s101011111111 := child s10101111111 false
set_option maxHeartbeats 0 in
theorem ts101011111110 : val s101011111110 = 0 := certify s101011111110 (by decide +kernel)
def s1010111111110 := child s101011111111 true
def s1010111111111 := child s101011111111 false
set_option maxHeartbeats 0 in
theorem ts1010111111110 : val s1010111111110 = 6 := certify s1010111111110 (by decide +kernel)
def s10101111111110 := child s1010111111111 true
def s10101111111111 := child s1010111111111 false
set_option maxHeartbeats 0 in
theorem ts10101111111110 : val s10101111111110 = 2 := certify s10101111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10101111111111 : val s10101111111111 = 2 := certify s10101111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1010111111111 : val s1010111111111 = 4 := combine (s := s1010111111111) (by decide +kernel) ts10101111111110 ts10101111111111
set_option maxHeartbeats 0 in
theorem ts101011111111 : val s101011111111 = 10 := combine (s := s101011111111) (by decide +kernel) ts1010111111110 ts1010111111111
set_option maxHeartbeats 0 in
theorem ts10101111111 : val s10101111111 = 10 := combine (s := s10101111111) (by decide +kernel) ts101011111110 ts101011111111
set_option maxHeartbeats 0 in
theorem ts1010111111 : val s1010111111 = 10 := combine (s := s1010111111) (by decide +kernel) ts10101111110 ts10101111111
set_option maxHeartbeats 0 in
theorem ts101011111 : val s101011111 = 11 := combine (s := s101011111) (by decide +kernel) ts1010111110 ts1010111111
set_option maxHeartbeats 0 in
theorem ts10101111 : val s10101111 = 17 := combine (s := s10101111) (by decide +kernel) ts101011110 ts101011111
set_option maxHeartbeats 0 in
theorem ts1010111 : val s1010111 = 17 := combine (s := s1010111) (by decide +kernel) ts10101110 ts10101111
set_option maxHeartbeats 0 in
theorem ts101011 : val s101011 = 17 := combine (s := s101011) (by decide +kernel) ts1010110 ts1010111
set_option maxHeartbeats 0 in
theorem ts10101 : val s10101 = 23 := combine (s := s10101) (by decide +kernel) ts101010 ts101011
set_option maxHeartbeats 0 in
theorem ts1010 : val s1010 = 36 := combine (s := s1010) (by decide +kernel) ts10100 ts10101
def s10110 := child s1011 true
def s10111 := child s1011 false
def s101100 := child s10110 true
def s101101 := child s10110 false
set_option maxHeartbeats 0 in
theorem ts101100 : val s101100 = 0 := certify s101100 (by decide +kernel)
def s1011010 := child s101101 true
def s1011011 := child s101101 false
set_option maxHeartbeats 0 in
theorem ts1011010 : val s1011010 = 0 := certify s1011010 (by decide +kernel)
def s10110110 := child s1011011 true
def s10110111 := child s1011011 false
def s101101100 := child s10110110 true
def s101101101 := child s10110110 false
set_option maxHeartbeats 0 in
theorem ts101101100 : val s101101100 = 5 := certify s101101100 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts101101101 : val s101101101 = 19 := certify s101101101 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10110110 : val s10110110 = 24 := combine (s := s10110110) (by decide +kernel) ts101101100 ts101101101
def s101101110 := child s10110111 true
def s101101111 := child s10110111 false
set_option maxHeartbeats 0 in
theorem ts101101110 : val s101101110 = 10 := certify s101101110 (by decide +kernel)
def s1011011110 := child s101101111 true
def s1011011111 := child s101101111 false
set_option maxHeartbeats 0 in
theorem ts1011011110 : val s1011011110 = 2 := certify s1011011110 (by decide +kernel)
def s10110111110 := child s1011011111 true
def s10110111111 := child s1011011111 false
set_option maxHeartbeats 0 in
theorem ts10110111110 : val s10110111110 = 15 := certify s10110111110 (by decide +kernel)
def s101101111110 := child s10110111111 true
def s101101111111 := child s10110111111 false
set_option maxHeartbeats 0 in
theorem ts101101111110 : val s101101111110 = 8 := certify s101101111110 (by decide +kernel)
def s1011011111110 := child s101101111111 true
def s1011011111111 := child s101101111111 false
set_option maxHeartbeats 0 in
theorem ts1011011111110 : val s1011011111110 = 0 := certify s1011011111110 (by decide +kernel)
def s10110111111110 := child s1011011111111 true
def s10110111111111 := child s1011011111111 false
set_option maxHeartbeats 0 in
theorem ts10110111111110 : val s10110111111110 = 4 := certify s10110111111110 (by decide +kernel)
def s101101111111110 := child s10110111111111 true
def s101101111111111 := child s10110111111111 false
set_option maxHeartbeats 0 in
theorem ts101101111111110 : val s101101111111110 = 0 := certify s101101111111110 (by decide +kernel)
def s1011011111111110 := child s101101111111111 true
def s1011011111111111 := child s101101111111111 false
set_option maxHeartbeats 0 in
theorem ts1011011111111110 : val s1011011111111110 = 9 := certify s1011011111111110 (by decide +kernel)
def s10110111111111110 := child s1011011111111111 true
def s10110111111111111 := child s1011011111111111 false
set_option maxHeartbeats 0 in
theorem ts10110111111111110 : val s10110111111111110 = 1 := certify s10110111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10110111111111111 : val s10110111111111111 = 3 := certify s10110111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1011011111111111 : val s1011011111111111 = 4 := combine (s := s1011011111111111) (by decide +kernel) ts10110111111111110 ts10110111111111111
set_option maxHeartbeats 0 in
theorem ts101101111111111 : val s101101111111111 = 13 := combine (s := s101101111111111) (by decide +kernel) ts1011011111111110 ts1011011111111111
set_option maxHeartbeats 0 in
theorem ts10110111111111 : val s10110111111111 = 13 := combine (s := s10110111111111) (by decide +kernel) ts101101111111110 ts101101111111111
set_option maxHeartbeats 0 in
theorem ts1011011111111 : val s1011011111111 = 17 := combine (s := s1011011111111) (by decide +kernel) ts10110111111110 ts10110111111111
set_option maxHeartbeats 0 in
theorem ts101101111111 : val s101101111111 = 17 := combine (s := s101101111111) (by decide +kernel) ts1011011111110 ts1011011111111
set_option maxHeartbeats 0 in
theorem ts10110111111 : val s10110111111 = 25 := combine (s := s10110111111) (by decide +kernel) ts101101111110 ts101101111111
set_option maxHeartbeats 0 in
theorem ts1011011111 : val s1011011111 = 40 := combine (s := s1011011111) (by decide +kernel) ts10110111110 ts10110111111
set_option maxHeartbeats 0 in
theorem ts101101111 : val s101101111 = 42 := combine (s := s101101111) (by decide +kernel) ts1011011110 ts1011011111
set_option maxHeartbeats 0 in
theorem ts10110111 : val s10110111 = 52 := combine (s := s10110111) (by decide +kernel) ts101101110 ts101101111
set_option maxHeartbeats 0 in
theorem ts1011011 : val s1011011 = 76 := combine (s := s1011011) (by decide +kernel) ts10110110 ts10110111
set_option maxHeartbeats 0 in
theorem ts101101 : val s101101 = 76 := combine (s := s101101) (by decide +kernel) ts1011010 ts1011011
set_option maxHeartbeats 0 in
theorem ts10110 : val s10110 = 76 := combine (s := s10110) (by decide +kernel) ts101100 ts101101
def s101110 := child s10111 true
def s101111 := child s10111 false
def s1011100 := child s101110 true
def s1011101 := child s101110 false
set_option maxHeartbeats 0 in
theorem ts1011100 : val s1011100 = 0 := certify s1011100 (by decide +kernel)
def s10111010 := child s1011101 true
def s10111011 := child s1011101 false
set_option maxHeartbeats 0 in
theorem ts10111010 : val s10111010 = 0 := certify s10111010 (by decide +kernel)
def s101110110 := child s10111011 true
def s101110111 := child s10111011 false
set_option maxHeartbeats 0 in
theorem ts101110110 : val s101110110 = 6 := certify s101110110 (by decide +kernel)
def s1011101110 := child s101110111 true
def s1011101111 := child s101110111 false
set_option maxHeartbeats 0 in
theorem ts1011101110 : val s1011101110 = 1 := certify s1011101110 (by decide +kernel)
def s10111011110 := child s1011101111 true
def s10111011111 := child s1011101111 false
set_option maxHeartbeats 0 in
theorem ts10111011110 : val s10111011110 = 6 := certify s10111011110 (by decide +kernel)
def s101110111110 := child s10111011111 true
def s101110111111 := child s10111011111 false
set_option maxHeartbeats 0 in
theorem ts101110111110 : val s101110111110 = 2 := certify s101110111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts101110111111 : val s101110111111 = 2 := certify s101110111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10111011111 : val s10111011111 = 4 := combine (s := s10111011111) (by decide +kernel) ts101110111110 ts101110111111
set_option maxHeartbeats 0 in
theorem ts1011101111 : val s1011101111 = 10 := combine (s := s1011101111) (by decide +kernel) ts10111011110 ts10111011111
set_option maxHeartbeats 0 in
theorem ts101110111 : val s101110111 = 11 := combine (s := s101110111) (by decide +kernel) ts1011101110 ts1011101111
set_option maxHeartbeats 0 in
theorem ts10111011 : val s10111011 = 17 := combine (s := s10111011) (by decide +kernel) ts101110110 ts101110111
set_option maxHeartbeats 0 in
theorem ts1011101 : val s1011101 = 17 := combine (s := s1011101) (by decide +kernel) ts10111010 ts10111011
set_option maxHeartbeats 0 in
theorem ts101110 : val s101110 = 17 := combine (s := s101110) (by decide +kernel) ts1011100 ts1011101
def s1011110 := child s101111 true
def s1011111 := child s101111 false
def s10111100 := child s1011110 true
def s10111101 := child s1011110 false
set_option maxHeartbeats 0 in
theorem ts10111100 : val s10111100 = 0 := certify s10111100 (by decide +kernel)
def s101111010 := child s10111101 true
def s101111011 := child s10111101 false
set_option maxHeartbeats 0 in
theorem ts101111010 : val s101111010 = 21 := certify s101111010 (by decide +kernel)
def s1011110110 := child s101111011 true
def s1011110111 := child s101111011 false
set_option maxHeartbeats 0 in
theorem ts1011110110 : val s1011110110 = 6 := certify s1011110110 (by decide +kernel)
def s10111101110 := child s1011110111 true
def s10111101111 := child s1011110111 false
set_option maxHeartbeats 0 in
theorem ts10111101110 : val s10111101110 = 21 := certify s10111101110 (by decide +kernel)
def s101111011110 := child s10111101111 true
def s101111011111 := child s10111101111 false
set_option maxHeartbeats 0 in
theorem ts101111011110 : val s101111011110 = 15 := certify s101111011110 (by decide +kernel)
def s1011110111110 := child s101111011111 true
def s1011110111111 := child s101111011111 false
set_option maxHeartbeats 0 in
theorem ts1011110111110 : val s1011110111110 = 15 := certify s1011110111110 (by decide +kernel)
def s10111101111110 := child s1011110111111 true
def s10111101111111 := child s1011110111111 false
set_option maxHeartbeats 0 in
theorem ts10111101111110 : val s10111101111110 = 9 := certify s10111101111110 (by decide +kernel)
def s101111011111110 := child s10111101111111 true
def s101111011111111 := child s10111101111111 false
set_option maxHeartbeats 0 in
theorem ts101111011111110 : val s101111011111110 = 0 := certify s101111011111110 (by decide +kernel)
def s1011110111111110 := child s101111011111111 true
def s1011110111111111 := child s101111011111111 false
set_option maxHeartbeats 0 in
theorem ts1011110111111110 : val s1011110111111110 = 9 := certify s1011110111111110 (by decide +kernel)
def s10111101111111110 := child s1011110111111111 true
def s10111101111111111 := child s1011110111111111 false
set_option maxHeartbeats 0 in
theorem ts10111101111111110 : val s10111101111111110 = 3 := certify s10111101111111110 (by decide +kernel)
def s101111011111111110 := child s10111101111111111 true
def s101111011111111111 := child s10111101111111111 false
set_option maxHeartbeats 0 in
theorem ts101111011111111110 : val s101111011111111110 = 0 := certify s101111011111111110 (by decide +kernel)
def s1011110111111111110 := child s101111011111111111 true
def s1011110111111111111 := child s101111011111111111 false
set_option maxHeartbeats 0 in
theorem ts1011110111111111110 : val s1011110111111111110 = 3 := certify s1011110111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1011110111111111111 : val s1011110111111111111 = 6 := certify s1011110111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts101111011111111111 : val s101111011111111111 = 9 := combine (s := s101111011111111111) (by decide +kernel) ts1011110111111111110 ts1011110111111111111
set_option maxHeartbeats 0 in
theorem ts10111101111111111 : val s10111101111111111 = 9 := combine (s := s10111101111111111) (by decide +kernel) ts101111011111111110 ts101111011111111111
set_option maxHeartbeats 0 in
theorem ts1011110111111111 : val s1011110111111111 = 12 := combine (s := s1011110111111111) (by decide +kernel) ts10111101111111110 ts10111101111111111
set_option maxHeartbeats 0 in
theorem ts101111011111111 : val s101111011111111 = 21 := combine (s := s101111011111111) (by decide +kernel) ts1011110111111110 ts1011110111111111
set_option maxHeartbeats 0 in
theorem ts10111101111111 : val s10111101111111 = 21 := combine (s := s10111101111111) (by decide +kernel) ts101111011111110 ts101111011111111
set_option maxHeartbeats 0 in
theorem ts1011110111111 : val s1011110111111 = 30 := combine (s := s1011110111111) (by decide +kernel) ts10111101111110 ts10111101111111
set_option maxHeartbeats 0 in
theorem ts101111011111 : val s101111011111 = 45 := combine (s := s101111011111) (by decide +kernel) ts1011110111110 ts1011110111111
set_option maxHeartbeats 0 in
theorem ts10111101111 : val s10111101111 = 60 := combine (s := s10111101111) (by decide +kernel) ts101111011110 ts101111011111
set_option maxHeartbeats 0 in
theorem ts1011110111 : val s1011110111 = 81 := combine (s := s1011110111) (by decide +kernel) ts10111101110 ts10111101111
set_option maxHeartbeats 0 in
theorem ts101111011 : val s101111011 = 87 := combine (s := s101111011) (by decide +kernel) ts1011110110 ts1011110111
set_option maxHeartbeats 0 in
theorem ts10111101 : val s10111101 = 108 := combine (s := s10111101) (by decide +kernel) ts101111010 ts101111011
set_option maxHeartbeats 0 in
theorem ts1011110 : val s1011110 = 108 := combine (s := s1011110) (by decide +kernel) ts10111100 ts10111101
def s10111110 := child s1011111 true
def s10111111 := child s1011111 false
def s101111100 := child s10111110 true
def s101111101 := child s10111110 false
set_option maxHeartbeats 0 in
theorem ts101111100 : val s101111100 = 8 := certify s101111100 (by decide +kernel)
def s1011111010 := child s101111101 true
def s1011111011 := child s101111101 false
set_option maxHeartbeats 0 in
theorem ts1011111010 : val s1011111010 = 2 := certify s1011111010 (by decide +kernel)
def s10111110110 := child s1011111011 true
def s10111110111 := child s1011111011 false
set_option maxHeartbeats 0 in
theorem ts10111110110 : val s10111110110 = 15 := certify s10111110110 (by decide +kernel)
def s101111101110 := child s10111110111 true
def s101111101111 := child s10111110111 false
set_option maxHeartbeats 0 in
theorem ts101111101110 : val s101111101110 = 10 := certify s101111101110 (by decide +kernel)
def s1011111011110 := child s101111101111 true
def s1011111011111 := child s101111101111 false
set_option maxHeartbeats 0 in
theorem ts1011111011110 : val s1011111011110 = 9 := certify s1011111011110 (by decide +kernel)
def s10111110111110 := child s1011111011111 true
def s10111110111111 := child s1011111011111 false
set_option maxHeartbeats 0 in
theorem ts10111110111110 : val s10111110111110 = 4 := certify s10111110111110 (by decide +kernel)
def s101111101111110 := child s10111110111111 true
def s101111101111111 := child s10111110111111 false
set_option maxHeartbeats 0 in
theorem ts101111101111110 : val s101111101111110 = 0 := certify s101111101111110 (by decide +kernel)
def s1011111011111110 := child s101111101111111 true
def s1011111011111111 := child s101111101111111 false
set_option maxHeartbeats 0 in
theorem ts1011111011111110 : val s1011111011111110 = 0 := certify s1011111011111110 (by decide +kernel)
def s10111110111111110 := child s1011111011111111 true
def s10111110111111111 := child s1011111011111111 false
set_option maxHeartbeats 0 in
theorem ts10111110111111110 : val s10111110111111110 = 0 := certify s10111110111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10111110111111111 : val s10111110111111111 = 4 := certify s10111110111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1011111011111111 : val s1011111011111111 = 4 := combine (s := s1011111011111111) (by decide +kernel) ts10111110111111110 ts10111110111111111
set_option maxHeartbeats 0 in
theorem ts101111101111111 : val s101111101111111 = 4 := combine (s := s101111101111111) (by decide +kernel) ts1011111011111110 ts1011111011111111
set_option maxHeartbeats 0 in
theorem ts10111110111111 : val s10111110111111 = 4 := combine (s := s10111110111111) (by decide +kernel) ts101111101111110 ts101111101111111
set_option maxHeartbeats 0 in
theorem ts1011111011111 : val s1011111011111 = 8 := combine (s := s1011111011111) (by decide +kernel) ts10111110111110 ts10111110111111
set_option maxHeartbeats 0 in
theorem ts101111101111 : val s101111101111 = 17 := combine (s := s101111101111) (by decide +kernel) ts1011111011110 ts1011111011111
set_option maxHeartbeats 0 in
theorem ts10111110111 : val s10111110111 = 27 := combine (s := s10111110111) (by decide +kernel) ts101111101110 ts101111101111
set_option maxHeartbeats 0 in
theorem ts1011111011 : val s1011111011 = 42 := combine (s := s1011111011) (by decide +kernel) ts10111110110 ts10111110111
set_option maxHeartbeats 0 in
theorem ts101111101 : val s101111101 = 44 := combine (s := s101111101) (by decide +kernel) ts1011111010 ts1011111011
set_option maxHeartbeats 0 in
theorem ts10111110 : val s10111110 = 52 := combine (s := s10111110) (by decide +kernel) ts101111100 ts101111101
def s101111110 := child s10111111 true
def s101111111 := child s10111111 false
def s1011111100 := child s101111110 true
def s1011111101 := child s101111110 false
set_option maxHeartbeats 0 in
theorem ts1011111100 : val s1011111100 = 0 := certify s1011111100 (by decide +kernel)
def s10111111010 := child s1011111101 true
def s10111111011 := child s1011111101 false
set_option maxHeartbeats 0 in
theorem ts10111111010 : val s10111111010 = 0 := certify s10111111010 (by decide +kernel)
def s101111110110 := child s10111111011 true
def s101111110111 := child s10111111011 false
set_option maxHeartbeats 0 in
theorem ts101111110110 : val s101111110110 = 9 := certify s101111110110 (by decide +kernel)
def s1011111101110 := child s101111110111 true
def s1011111101111 := child s101111110111 false
set_option maxHeartbeats 0 in
theorem ts1011111101110 : val s1011111101110 = 0 := certify s1011111101110 (by decide +kernel)
def s10111111011110 := child s1011111101111 true
def s10111111011111 := child s1011111101111 false
set_option maxHeartbeats 0 in
theorem ts10111111011110 : val s10111111011110 = 4 := certify s10111111011110 (by decide +kernel)
def s101111110111110 := child s10111111011111 true
def s101111110111111 := child s10111111011111 false
set_option maxHeartbeats 0 in
theorem ts101111110111110 : val s101111110111110 = 0 := certify s101111110111110 (by decide +kernel)
def s1011111101111110 := child s101111110111111 true
def s1011111101111111 := child s101111110111111 false
set_option maxHeartbeats 0 in
theorem ts1011111101111110 : val s1011111101111110 = 9 := certify s1011111101111110 (by decide +kernel)
def s10111111011111110 := child s1011111101111111 true
def s10111111011111111 := child s1011111101111111 false
set_option maxHeartbeats 0 in
theorem ts10111111011111110 : val s10111111011111110 = 1 := certify s10111111011111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10111111011111111 : val s10111111011111111 = 3 := certify s10111111011111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1011111101111111 : val s1011111101111111 = 4 := combine (s := s1011111101111111) (by decide +kernel) ts10111111011111110 ts10111111011111111
set_option maxHeartbeats 0 in
theorem ts101111110111111 : val s101111110111111 = 13 := combine (s := s101111110111111) (by decide +kernel) ts1011111101111110 ts1011111101111111
set_option maxHeartbeats 0 in
theorem ts10111111011111 : val s10111111011111 = 13 := combine (s := s10111111011111) (by decide +kernel) ts101111110111110 ts101111110111111
set_option maxHeartbeats 0 in
theorem ts1011111101111 : val s1011111101111 = 17 := combine (s := s1011111101111) (by decide +kernel) ts10111111011110 ts10111111011111
set_option maxHeartbeats 0 in
theorem ts101111110111 : val s101111110111 = 17 := combine (s := s101111110111) (by decide +kernel) ts1011111101110 ts1011111101111
set_option maxHeartbeats 0 in
theorem ts10111111011 : val s10111111011 = 26 := combine (s := s10111111011) (by decide +kernel) ts101111110110 ts101111110111
set_option maxHeartbeats 0 in
theorem ts1011111101 : val s1011111101 = 26 := combine (s := s1011111101) (by decide +kernel) ts10111111010 ts10111111011
set_option maxHeartbeats 0 in
theorem ts101111110 : val s101111110 = 26 := combine (s := s101111110) (by decide +kernel) ts1011111100 ts1011111101
def s1011111110 := child s101111111 true
def s1011111111 := child s101111111 false
def s10111111100 := child s1011111110 true
def s10111111101 := child s1011111110 false
set_option maxHeartbeats 0 in
theorem ts10111111100 : val s10111111100 = 0 := certify s10111111100 (by decide +kernel)
def s101111111010 := child s10111111101 true
def s101111111011 := child s10111111101 false
set_option maxHeartbeats 0 in
theorem ts101111111010 : val s101111111010 = 0 := certify s101111111010 (by decide +kernel)
def s1011111110110 := child s101111111011 true
def s1011111110111 := child s101111111011 false
set_option maxHeartbeats 0 in
theorem ts1011111110110 : val s1011111110110 = 0 := certify s1011111110110 (by decide +kernel)
def s10111111101110 := child s1011111110111 true
def s10111111101111 := child s1011111110111 false
set_option maxHeartbeats 0 in
theorem ts10111111101110 : val s10111111101110 = 0 := certify s10111111101110 (by decide +kernel)
def s101111111011110 := child s10111111101111 true
def s101111111011111 := child s10111111101111 false
set_option maxHeartbeats 0 in
theorem ts101111111011110 : val s101111111011110 = 0 := certify s101111111011110 (by decide +kernel)
def s1011111110111110 := child s101111111011111 true
def s1011111110111111 := child s101111111011111 false
set_option maxHeartbeats 0 in
theorem ts1011111110111110 : val s1011111110111110 = 0 := certify s1011111110111110 (by decide +kernel)
def s10111111101111110 := child s1011111110111111 true
def s10111111101111111 := child s1011111110111111 false
set_option maxHeartbeats 0 in
theorem ts10111111101111110 : val s10111111101111110 = 1 := certify s10111111101111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10111111101111111 : val s10111111101111111 = 1 := certify s10111111101111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1011111110111111 : val s1011111110111111 = 2 := combine (s := s1011111110111111) (by decide +kernel) ts10111111101111110 ts10111111101111111
set_option maxHeartbeats 0 in
theorem ts101111111011111 : val s101111111011111 = 2 := combine (s := s101111111011111) (by decide +kernel) ts1011111110111110 ts1011111110111111
set_option maxHeartbeats 0 in
theorem ts10111111101111 : val s10111111101111 = 2 := combine (s := s10111111101111) (by decide +kernel) ts101111111011110 ts101111111011111
set_option maxHeartbeats 0 in
theorem ts1011111110111 : val s1011111110111 = 2 := combine (s := s1011111110111) (by decide +kernel) ts10111111101110 ts10111111101111
set_option maxHeartbeats 0 in
theorem ts101111111011 : val s101111111011 = 2 := combine (s := s101111111011) (by decide +kernel) ts1011111110110 ts1011111110111
set_option maxHeartbeats 0 in
theorem ts10111111101 : val s10111111101 = 2 := combine (s := s10111111101) (by decide +kernel) ts101111111010 ts101111111011
set_option maxHeartbeats 0 in
theorem ts1011111110 : val s1011111110 = 2 := combine (s := s1011111110) (by decide +kernel) ts10111111100 ts10111111101
def s10111111110 := child s1011111111 true
def s10111111111 := child s1011111111 false
def s101111111100 := child s10111111110 true
def s101111111101 := child s10111111110 false
set_option maxHeartbeats 0 in
theorem ts101111111100 : val s101111111100 = 0 := certify s101111111100 (by decide +kernel)
def s1011111111010 := child s101111111101 true
def s1011111111011 := child s101111111101 false
set_option maxHeartbeats 0 in
theorem ts1011111111010 : val s1011111111010 = 15 := certify s1011111111010 (by decide +kernel)
def s10111111110110 := child s1011111111011 true
def s10111111110111 := child s1011111111011 false
set_option maxHeartbeats 0 in
theorem ts10111111110110 : val s10111111110110 = 9 := certify s10111111110110 (by decide +kernel)
def s101111111101110 := child s10111111110111 true
def s101111111101111 := child s10111111110111 false
set_option maxHeartbeats 0 in
theorem ts101111111101110 : val s101111111101110 = 0 := certify s101111111101110 (by decide +kernel)
def s1011111111011110 := child s101111111101111 true
def s1011111111011111 := child s101111111101111 false
set_option maxHeartbeats 0 in
theorem ts1011111111011110 : val s1011111111011110 = 9 := certify s1011111111011110 (by decide +kernel)
def s10111111110111110 := child s1011111111011111 true
def s10111111110111111 := child s1011111111011111 false
set_option maxHeartbeats 0 in
theorem ts10111111110111110 : val s10111111110111110 = 3 := certify s10111111110111110 (by decide +kernel)
def s101111111101111110 := child s10111111110111111 true
def s101111111101111111 := child s10111111110111111 false
set_option maxHeartbeats 0 in
theorem ts101111111101111110 : val s101111111101111110 = 0 := certify s101111111101111110 (by decide +kernel)
def s1011111111011111110 := child s101111111101111111 true
def s1011111111011111111 := child s101111111101111111 false
set_option maxHeartbeats 0 in
theorem ts1011111111011111110 : val s1011111111011111110 = 3 := certify s1011111111011111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1011111111011111111 : val s1011111111011111111 = 6 := certify s1011111111011111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts101111111101111111 : val s101111111101111111 = 9 := combine (s := s101111111101111111) (by decide +kernel) ts1011111111011111110 ts1011111111011111111
set_option maxHeartbeats 0 in
theorem ts10111111110111111 : val s10111111110111111 = 9 := combine (s := s10111111110111111) (by decide +kernel) ts101111111101111110 ts101111111101111111
set_option maxHeartbeats 0 in
theorem ts1011111111011111 : val s1011111111011111 = 12 := combine (s := s1011111111011111) (by decide +kernel) ts10111111110111110 ts10111111110111111
set_option maxHeartbeats 0 in
theorem ts101111111101111 : val s101111111101111 = 21 := combine (s := s101111111101111) (by decide +kernel) ts1011111111011110 ts1011111111011111
set_option maxHeartbeats 0 in
theorem ts10111111110111 : val s10111111110111 = 21 := combine (s := s10111111110111) (by decide +kernel) ts101111111101110 ts101111111101111
set_option maxHeartbeats 0 in
theorem ts1011111111011 : val s1011111111011 = 30 := combine (s := s1011111111011) (by decide +kernel) ts10111111110110 ts10111111110111
set_option maxHeartbeats 0 in
theorem ts101111111101 : val s101111111101 = 45 := combine (s := s101111111101) (by decide +kernel) ts1011111111010 ts1011111111011
set_option maxHeartbeats 0 in
theorem ts10111111110 : val s10111111110 = 45 := combine (s := s10111111110) (by decide +kernel) ts101111111100 ts101111111101
def s101111111110 := child s10111111111 true
def s101111111111 := child s10111111111 false
def s1011111111100 := child s101111111110 true
def s1011111111101 := child s101111111110 false
set_option maxHeartbeats 0 in
theorem ts1011111111100 : val s1011111111100 = 9 := certify s1011111111100 (by decide +kernel)
def s10111111111010 := child s1011111111101 true
def s10111111111011 := child s1011111111101 false
set_option maxHeartbeats 0 in
theorem ts10111111111010 : val s10111111111010 = 4 := certify s10111111111010 (by decide +kernel)
def s101111111110110 := child s10111111111011 true
def s101111111110111 := child s10111111111011 false
set_option maxHeartbeats 0 in
theorem ts101111111110110 : val s101111111110110 = 0 := certify s101111111110110 (by decide +kernel)
def s1011111111101110 := child s101111111110111 true
def s1011111111101111 := child s101111111110111 false
set_option maxHeartbeats 0 in
theorem ts1011111111101110 : val s1011111111101110 = 0 := certify s1011111111101110 (by decide +kernel)
def s10111111111011110 := child s1011111111101111 true
def s10111111111011111 := child s1011111111101111 false
set_option maxHeartbeats 0 in
theorem ts10111111111011110 : val s10111111111011110 = 0 := certify s10111111111011110 (by decide +kernel)
def s101111111110111110 := child s10111111111011111 true
def s101111111110111111 := child s10111111111011111 false
set_option maxHeartbeats 0 in
theorem ts101111111110111110 : val s101111111110111110 = 0 := certify s101111111110111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts101111111110111111 : val s101111111110111111 = 4 := certify s101111111110111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10111111111011111 : val s10111111111011111 = 4 := combine (s := s10111111111011111) (by decide +kernel) ts101111111110111110 ts101111111110111111
set_option maxHeartbeats 0 in
theorem ts1011111111101111 : val s1011111111101111 = 4 := combine (s := s1011111111101111) (by decide +kernel) ts10111111111011110 ts10111111111011111
set_option maxHeartbeats 0 in
theorem ts101111111110111 : val s101111111110111 = 4 := combine (s := s101111111110111) (by decide +kernel) ts1011111111101110 ts1011111111101111
set_option maxHeartbeats 0 in
theorem ts10111111111011 : val s10111111111011 = 4 := combine (s := s10111111111011) (by decide +kernel) ts101111111110110 ts101111111110111
set_option maxHeartbeats 0 in
theorem ts1011111111101 : val s1011111111101 = 8 := combine (s := s1011111111101) (by decide +kernel) ts10111111111010 ts10111111111011
set_option maxHeartbeats 0 in
theorem ts101111111110 : val s101111111110 = 17 := combine (s := s101111111110) (by decide +kernel) ts1011111111100 ts1011111111101
def s1011111111110 := child s101111111111 true
def s1011111111111 := child s101111111111 false
def s10111111111100 := child s1011111111110 true
def s10111111111101 := child s1011111111110 false
set_option maxHeartbeats 0 in
theorem ts10111111111100 : val s10111111111100 = 0 := certify s10111111111100 (by decide +kernel)
def s101111111111010 := child s10111111111101 true
def s101111111111011 := child s10111111111101 false
set_option maxHeartbeats 0 in
theorem ts101111111111010 : val s101111111111010 = 0 := certify s101111111111010 (by decide +kernel)
def s1011111111110110 := child s101111111111011 true
def s1011111111110111 := child s101111111111011 false
set_option maxHeartbeats 0 in
theorem ts1011111111110110 : val s1011111111110110 = 9 := certify s1011111111110110 (by decide +kernel)
def s10111111111101110 := child s1011111111110111 true
def s10111111111101111 := child s1011111111110111 false
set_option maxHeartbeats 0 in
theorem ts10111111111101110 : val s10111111111101110 = 3 := certify s10111111111101110 (by decide +kernel)
def s101111111111011110 := child s10111111111101111 true
def s101111111111011111 := child s10111111111101111 false
set_option maxHeartbeats 0 in
theorem ts101111111111011110 : val s101111111111011110 = 0 := certify s101111111111011110 (by decide +kernel)
def s1011111111110111110 := child s101111111111011111 true
def s1011111111110111111 := child s101111111111011111 false
set_option maxHeartbeats 0 in
theorem ts1011111111110111110 : val s1011111111110111110 = 3 := certify s1011111111110111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1011111111110111111 : val s1011111111110111111 = 6 := certify s1011111111110111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts101111111111011111 : val s101111111111011111 = 9 := combine (s := s101111111111011111) (by decide +kernel) ts1011111111110111110 ts1011111111110111111
set_option maxHeartbeats 0 in
theorem ts10111111111101111 : val s10111111111101111 = 9 := combine (s := s10111111111101111) (by decide +kernel) ts101111111111011110 ts101111111111011111
set_option maxHeartbeats 0 in
theorem ts1011111111110111 : val s1011111111110111 = 12 := combine (s := s1011111111110111) (by decide +kernel) ts10111111111101110 ts10111111111101111
set_option maxHeartbeats 0 in
theorem ts101111111111011 : val s101111111111011 = 21 := combine (s := s101111111111011) (by decide +kernel) ts1011111111110110 ts1011111111110111
set_option maxHeartbeats 0 in
theorem ts10111111111101 : val s10111111111101 = 21 := combine (s := s10111111111101) (by decide +kernel) ts101111111111010 ts101111111111011
set_option maxHeartbeats 0 in
theorem ts1011111111110 : val s1011111111110 = 21 := combine (s := s1011111111110) (by decide +kernel) ts10111111111100 ts10111111111101
def s10111111111110 := child s1011111111111 true
def s10111111111111 := child s1011111111111 false
def s101111111111100 := child s10111111111110 true
def s101111111111101 := child s10111111111110 false
set_option maxHeartbeats 0 in
theorem ts101111111111100 : val s101111111111100 = 0 := certify s101111111111100 (by decide +kernel)
def s1011111111111010 := child s101111111111101 true
def s1011111111111011 := child s101111111111101 false
set_option maxHeartbeats 0 in
theorem ts1011111111111010 : val s1011111111111010 = 0 := certify s1011111111111010 (by decide +kernel)
def s10111111111110110 := child s1011111111111011 true
def s10111111111110111 := child s1011111111111011 false
set_option maxHeartbeats 0 in
theorem ts10111111111110110 : val s10111111111110110 = 0 := certify s10111111111110110 (by decide +kernel)
def s101111111111101110 := child s10111111111110111 true
def s101111111111101111 := child s10111111111110111 false
set_option maxHeartbeats 0 in
theorem ts101111111111101110 : val s101111111111101110 = 0 := certify s101111111111101110 (by decide +kernel)
def s1011111111111011110 := child s101111111111101111 true
def s1011111111111011111 := child s101111111111101111 false
set_option maxHeartbeats 0 in
theorem ts1011111111111011110 : val s1011111111111011110 = 0 := certify s1011111111111011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1011111111111011111 : val s1011111111111011111 = 4 := certify s1011111111111011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts101111111111101111 : val s101111111111101111 = 4 := combine (s := s101111111111101111) (by decide +kernel) ts1011111111111011110 ts1011111111111011111
set_option maxHeartbeats 0 in
theorem ts10111111111110111 : val s10111111111110111 = 4 := combine (s := s10111111111110111) (by decide +kernel) ts101111111111101110 ts101111111111101111
set_option maxHeartbeats 0 in
theorem ts1011111111111011 : val s1011111111111011 = 4 := combine (s := s1011111111111011) (by decide +kernel) ts10111111111110110 ts10111111111110111
set_option maxHeartbeats 0 in
theorem ts101111111111101 : val s101111111111101 = 4 := combine (s := s101111111111101) (by decide +kernel) ts1011111111111010 ts1011111111111011
set_option maxHeartbeats 0 in
theorem ts10111111111110 : val s10111111111110 = 4 := combine (s := s10111111111110) (by decide +kernel) ts101111111111100 ts101111111111101
def s101111111111110 := child s10111111111111 true
def s101111111111111 := child s10111111111111 false
def s1011111111111100 := child s101111111111110 true
def s1011111111111101 := child s101111111111110 false
set_option maxHeartbeats 0 in
theorem ts1011111111111100 : val s1011111111111100 = 0 := certify s1011111111111100 (by decide +kernel)
def s10111111111111010 := child s1011111111111101 true
def s10111111111111011 := child s1011111111111101 false
set_option maxHeartbeats 0 in
theorem ts10111111111111010 : val s10111111111111010 = 6 := certify s10111111111111010 (by decide +kernel)
def s101111111111110110 := child s10111111111111011 true
def s101111111111110111 := child s10111111111111011 false
set_option maxHeartbeats 0 in
theorem ts101111111111110110 : val s101111111111110110 = 0 := certify s101111111111110110 (by decide +kernel)
def s1011111111111101110 := child s101111111111110111 true
def s1011111111111101111 := child s101111111111110111 false
set_option maxHeartbeats 0 in
theorem ts1011111111111101110 : val s1011111111111101110 = 12 := certify s1011111111111101110 (by decide +kernel)
def s10111111111111011110 := child s1011111111111101111 true
def s10111111111111011111 := child s1011111111111101111 false
set_option maxHeartbeats 0 in
theorem ts10111111111111011110 : val s10111111111111011110 = 4 := certify s10111111111111011110 (by decide +kernel)
def s101111111111110111110 := child s10111111111111011111 true
def s101111111111110111111 := child s10111111111111011111 false
set_option maxHeartbeats 0 in
theorem ts101111111111110111110 : val s101111111111110111110 = 6 := certify s101111111111110111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts101111111111110111111 : val s101111111111110111111 = 12 := certify s101111111111110111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10111111111111011111 : val s10111111111111011111 = 18 := combine (s := s10111111111111011111) (by decide +kernel) ts101111111111110111110 ts101111111111110111111
set_option maxHeartbeats 0 in
theorem ts1011111111111101111 : val s1011111111111101111 = 22 := combine (s := s1011111111111101111) (by decide +kernel) ts10111111111111011110 ts10111111111111011111
set_option maxHeartbeats 0 in
theorem ts101111111111110111 : val s101111111111110111 = 34 := combine (s := s101111111111110111) (by decide +kernel) ts1011111111111101110 ts1011111111111101111
set_option maxHeartbeats 0 in
theorem ts10111111111111011 : val s10111111111111011 = 34 := combine (s := s10111111111111011) (by decide +kernel) ts101111111111110110 ts101111111111110111
set_option maxHeartbeats 0 in
theorem ts1011111111111101 : val s1011111111111101 = 40 := combine (s := s1011111111111101) (by decide +kernel) ts10111111111111010 ts10111111111111011
set_option maxHeartbeats 0 in
theorem ts101111111111110 : val s101111111111110 = 40 := combine (s := s101111111111110) (by decide +kernel) ts1011111111111100 ts1011111111111101
def s1011111111111110 := child s101111111111111 true
def s1011111111111111 := child s101111111111111 false
def s10111111111111100 := child s1011111111111110 true
def s10111111111111101 := child s1011111111111110 false
set_option maxHeartbeats 0 in
theorem ts10111111111111100 : val s10111111111111100 = 0 := certify s10111111111111100 (by decide +kernel)
def s101111111111111010 := child s10111111111111101 true
def s101111111111111011 := child s10111111111111101 false
set_option maxHeartbeats 0 in
theorem ts101111111111111010 : val s101111111111111010 = 0 := certify s101111111111111010 (by decide +kernel)
def s1011111111111110110 := child s101111111111111011 true
def s1011111111111110111 := child s101111111111111011 false
set_option maxHeartbeats 0 in
theorem ts1011111111111110110 : val s1011111111111110110 = 3 := certify s1011111111111110110 (by decide +kernel)
def s10111111111111101110 := child s1011111111111110111 true
def s10111111111111101111 := child s1011111111111110111 false
set_option maxHeartbeats 0 in
theorem ts10111111111111101110 : val s10111111111111101110 = 3 := certify s10111111111111101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10111111111111101111 : val s10111111111111101111 = 6 := certify s10111111111111101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1011111111111110111 : val s1011111111111110111 = 9 := combine (s := s1011111111111110111) (by decide +kernel) ts10111111111111101110 ts10111111111111101111
set_option maxHeartbeats 0 in
theorem ts101111111111111011 : val s101111111111111011 = 12 := combine (s := s101111111111111011) (by decide +kernel) ts1011111111111110110 ts1011111111111110111
set_option maxHeartbeats 0 in
theorem ts10111111111111101 : val s10111111111111101 = 12 := combine (s := s10111111111111101) (by decide +kernel) ts101111111111111010 ts101111111111111011
set_option maxHeartbeats 0 in
theorem ts1011111111111110 : val s1011111111111110 = 12 := combine (s := s1011111111111110) (by decide +kernel) ts10111111111111100 ts10111111111111101
def s10111111111111110 := child s1011111111111111 true
def s10111111111111111 := child s1011111111111111 false
set_option maxHeartbeats 0 in
theorem ts10111111111111110 : val s10111111111111110 = 2 := certify s10111111111111110 (by decide +kernel)
def s101111111111111110 := child s10111111111111111 true
def s101111111111111111 := child s10111111111111111 false
set_option maxHeartbeats 0 in
theorem ts101111111111111110 : val s101111111111111110 = 0 := certify s101111111111111110 (by decide +kernel)
def s1011111111111111110 := child s101111111111111111 true
def s1011111111111111111 := child s101111111111111111 false
set_option maxHeartbeats 0 in
theorem ts1011111111111111110 : val s1011111111111111110 = 5 := certify s1011111111111111110 (by decide +kernel)
def s10111111111111111110 := child s1011111111111111111 true
def s10111111111111111111 := child s1011111111111111111 false
set_option maxHeartbeats 0 in
theorem ts10111111111111111110 : val s10111111111111111110 = 1 := certify s10111111111111111110 (by decide +kernel)
def s101111111111111111110 := child s10111111111111111111 true
def s101111111111111111111 := child s10111111111111111111 false
set_option maxHeartbeats 0 in
theorem ts101111111111111111110 : val s101111111111111111110 = 1 := certify s101111111111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts101111111111111111111 : val s101111111111111111111 = 2 := certify s101111111111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts10111111111111111111 : val s10111111111111111111 = 3 := combine (s := s10111111111111111111) (by decide +kernel) ts101111111111111111110 ts101111111111111111111
set_option maxHeartbeats 0 in
theorem ts1011111111111111111 : val s1011111111111111111 = 4 := combine (s := s1011111111111111111) (by decide +kernel) ts10111111111111111110 ts10111111111111111111
set_option maxHeartbeats 0 in
theorem ts101111111111111111 : val s101111111111111111 = 9 := combine (s := s101111111111111111) (by decide +kernel) ts1011111111111111110 ts1011111111111111111
set_option maxHeartbeats 0 in
theorem ts10111111111111111 : val s10111111111111111 = 9 := combine (s := s10111111111111111) (by decide +kernel) ts101111111111111110 ts101111111111111111
set_option maxHeartbeats 0 in
theorem ts1011111111111111 : val s1011111111111111 = 11 := combine (s := s1011111111111111) (by decide +kernel) ts10111111111111110 ts10111111111111111
set_option maxHeartbeats 0 in
theorem ts101111111111111 : val s101111111111111 = 23 := combine (s := s101111111111111) (by decide +kernel) ts1011111111111110 ts1011111111111111
set_option maxHeartbeats 0 in
theorem ts10111111111111 : val s10111111111111 = 63 := combine (s := s10111111111111) (by decide +kernel) ts101111111111110 ts101111111111111
set_option maxHeartbeats 0 in
theorem ts1011111111111 : val s1011111111111 = 67 := combine (s := s1011111111111) (by decide +kernel) ts10111111111110 ts10111111111111
set_option maxHeartbeats 0 in
theorem ts101111111111 : val s101111111111 = 88 := combine (s := s101111111111) (by decide +kernel) ts1011111111110 ts1011111111111
set_option maxHeartbeats 0 in
theorem ts10111111111 : val s10111111111 = 105 := combine (s := s10111111111) (by decide +kernel) ts101111111110 ts101111111111
set_option maxHeartbeats 0 in
theorem ts1011111111 : val s1011111111 = 150 := combine (s := s1011111111) (by decide +kernel) ts10111111110 ts10111111111
set_option maxHeartbeats 0 in
theorem ts101111111 : val s101111111 = 152 := combine (s := s101111111) (by decide +kernel) ts1011111110 ts1011111111
set_option maxHeartbeats 0 in
theorem ts10111111 : val s10111111 = 178 := combine (s := s10111111) (by decide +kernel) ts101111110 ts101111111
set_option maxHeartbeats 0 in
theorem ts1011111 : val s1011111 = 230 := combine (s := s1011111) (by decide +kernel) ts10111110 ts10111111
set_option maxHeartbeats 0 in
theorem ts101111 : val s101111 = 338 := combine (s := s101111) (by decide +kernel) ts1011110 ts1011111
set_option maxHeartbeats 0 in
theorem ts10111 : val s10111 = 355 := combine (s := s10111) (by decide +kernel) ts101110 ts101111
set_option maxHeartbeats 0 in
theorem ts1011 : val s1011 = 431 := combine (s := s1011) (by decide +kernel) ts10110 ts10111
set_option maxHeartbeats 0 in
theorem ts101 : val s101 = 467 := combine (s := s101) (by decide +kernel) ts1010 ts1011
set_option maxHeartbeats 0 in
theorem ts10 : val s10 = 580 := combine (s := s10) (by decide +kernel) ts100 ts101
def s110 := child s11 true
def s111 := child s11 false
def s1100 := child s110 true
def s1101 := child s110 false
def s11000 := child s1100 true
def s11001 := child s1100 false
set_option maxHeartbeats 0 in
theorem ts11000 : val s11000 = 13 := certify s11000 (by decide +kernel)
def s110010 := child s11001 true
def s110011 := child s11001 false
set_option maxHeartbeats 0 in
theorem ts110010 : val s110010 = 0 := certify s110010 (by decide +kernel)
def s1100110 := child s110011 true
def s1100111 := child s110011 false
set_option maxHeartbeats 0 in
theorem ts1100110 : val s1100110 = 6 := certify s1100110 (by decide +kernel)
def s11001110 := child s1100111 true
def s11001111 := child s1100111 false
set_option maxHeartbeats 0 in
theorem ts11001110 : val s11001110 = 0 := certify s11001110 (by decide +kernel)
def s110011110 := child s11001111 true
def s110011111 := child s11001111 false
set_option maxHeartbeats 0 in
theorem ts110011110 : val s110011110 = 6 := certify s110011110 (by decide +kernel)
def s1100111110 := child s110011111 true
def s1100111111 := child s110011111 false
set_option maxHeartbeats 0 in
theorem ts1100111110 : val s1100111110 = 0 := certify s1100111110 (by decide +kernel)
def s11001111110 := child s1100111111 true
def s11001111111 := child s1100111111 false
set_option maxHeartbeats 0 in
theorem ts11001111110 : val s11001111110 = 1 := certify s11001111110 (by decide +kernel)
def s110011111110 := child s11001111111 true
def s110011111111 := child s11001111111 false
set_option maxHeartbeats 0 in
theorem ts110011111110 : val s110011111110 = 0 := certify s110011111110 (by decide +kernel)
def s1100111111110 := child s110011111111 true
def s1100111111111 := child s110011111111 false
set_option maxHeartbeats 0 in
theorem ts1100111111110 : val s1100111111110 = 6 := certify s1100111111110 (by decide +kernel)
def s11001111111110 := child s1100111111111 true
def s11001111111111 := child s1100111111111 false
set_option maxHeartbeats 0 in
theorem ts11001111111110 : val s11001111111110 = 0 := certify s11001111111110 (by decide +kernel)
def s110011111111110 := child s11001111111111 true
def s110011111111111 := child s11001111111111 false
set_option maxHeartbeats 0 in
theorem ts110011111111110 : val s110011111111110 = 2 := certify s110011111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts110011111111111 : val s110011111111111 = 2 := certify s110011111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11001111111111 : val s11001111111111 = 4 := combine (s := s11001111111111) (by decide +kernel) ts110011111111110 ts110011111111111
set_option maxHeartbeats 0 in
theorem ts1100111111111 : val s1100111111111 = 4 := combine (s := s1100111111111) (by decide +kernel) ts11001111111110 ts11001111111111
set_option maxHeartbeats 0 in
theorem ts110011111111 : val s110011111111 = 10 := combine (s := s110011111111) (by decide +kernel) ts1100111111110 ts1100111111111
set_option maxHeartbeats 0 in
theorem ts11001111111 : val s11001111111 = 10 := combine (s := s11001111111) (by decide +kernel) ts110011111110 ts110011111111
set_option maxHeartbeats 0 in
theorem ts1100111111 : val s1100111111 = 11 := combine (s := s1100111111) (by decide +kernel) ts11001111110 ts11001111111
set_option maxHeartbeats 0 in
theorem ts110011111 : val s110011111 = 11 := combine (s := s110011111) (by decide +kernel) ts1100111110 ts1100111111
set_option maxHeartbeats 0 in
theorem ts11001111 : val s11001111 = 17 := combine (s := s11001111) (by decide +kernel) ts110011110 ts110011111
set_option maxHeartbeats 0 in
theorem ts1100111 : val s1100111 = 17 := combine (s := s1100111) (by decide +kernel) ts11001110 ts11001111
set_option maxHeartbeats 0 in
theorem ts110011 : val s110011 = 23 := combine (s := s110011) (by decide +kernel) ts1100110 ts1100111
set_option maxHeartbeats 0 in
theorem ts11001 : val s11001 = 23 := combine (s := s11001) (by decide +kernel) ts110010 ts110011
set_option maxHeartbeats 0 in
theorem ts1100 : val s1100 = 36 := combine (s := s1100) (by decide +kernel) ts11000 ts11001
def s11010 := child s1101 true
def s11011 := child s1101 false
def s110100 := child s11010 true
def s110101 := child s11010 false
set_option maxHeartbeats 0 in
theorem ts110100 : val s110100 = 0 := certify s110100 (by decide +kernel)
def s1101010 := child s110101 true
def s1101011 := child s110101 false
set_option maxHeartbeats 0 in
theorem ts1101010 : val s1101010 = 0 := certify s1101010 (by decide +kernel)
def s11010110 := child s1101011 true
def s11010111 := child s1101011 false
def s110101100 := child s11010110 true
def s110101101 := child s11010110 false
set_option maxHeartbeats 0 in
theorem ts110101100 : val s110101100 = 5 := certify s110101100 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts110101101 : val s110101101 = 19 := certify s110101101 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11010110 : val s11010110 = 24 := combine (s := s11010110) (by decide +kernel) ts110101100 ts110101101
def s110101110 := child s11010111 true
def s110101111 := child s11010111 false
set_option maxHeartbeats 0 in
theorem ts110101110 : val s110101110 = 10 := certify s110101110 (by decide +kernel)
def s1101011110 := child s110101111 true
def s1101011111 := child s110101111 false
set_option maxHeartbeats 0 in
theorem ts1101011110 : val s1101011110 = 15 := certify s1101011110 (by decide +kernel)
def s11010111110 := child s1101011111 true
def s11010111111 := child s1101011111 false
set_option maxHeartbeats 0 in
theorem ts11010111110 : val s11010111110 = 2 := certify s11010111110 (by decide +kernel)
def s110101111110 := child s11010111111 true
def s110101111111 := child s11010111111 false
set_option maxHeartbeats 0 in
theorem ts110101111110 : val s110101111110 = 8 := certify s110101111110 (by decide +kernel)
def s1101011111110 := child s110101111111 true
def s1101011111111 := child s110101111111 false
set_option maxHeartbeats 0 in
theorem ts1101011111110 : val s1101011111110 = 0 := certify s1101011111110 (by decide +kernel)
def s11010111111110 := child s1101011111111 true
def s11010111111111 := child s1101011111111 false
set_option maxHeartbeats 0 in
theorem ts11010111111110 : val s11010111111110 = 0 := certify s11010111111110 (by decide +kernel)
def s110101111111110 := child s11010111111111 true
def s110101111111111 := child s11010111111111 false
set_option maxHeartbeats 0 in
theorem ts110101111111110 : val s110101111111110 = 4 := certify s110101111111110 (by decide +kernel)
def s1101011111111110 := child s110101111111111 true
def s1101011111111111 := child s110101111111111 false
set_option maxHeartbeats 0 in
theorem ts1101011111111110 : val s1101011111111110 = 9 := certify s1101011111111110 (by decide +kernel)
def s11010111111111110 := child s1101011111111111 true
def s11010111111111111 := child s1101011111111111 false
set_option maxHeartbeats 0 in
theorem ts11010111111111110 : val s11010111111111110 = 1 := certify s11010111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11010111111111111 : val s11010111111111111 = 3 := certify s11010111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1101011111111111 : val s1101011111111111 = 4 := combine (s := s1101011111111111) (by decide +kernel) ts11010111111111110 ts11010111111111111
set_option maxHeartbeats 0 in
theorem ts110101111111111 : val s110101111111111 = 13 := combine (s := s110101111111111) (by decide +kernel) ts1101011111111110 ts1101011111111111
set_option maxHeartbeats 0 in
theorem ts11010111111111 : val s11010111111111 = 17 := combine (s := s11010111111111) (by decide +kernel) ts110101111111110 ts110101111111111
set_option maxHeartbeats 0 in
theorem ts1101011111111 : val s1101011111111 = 17 := combine (s := s1101011111111) (by decide +kernel) ts11010111111110 ts11010111111111
set_option maxHeartbeats 0 in
theorem ts110101111111 : val s110101111111 = 17 := combine (s := s110101111111) (by decide +kernel) ts1101011111110 ts1101011111111
set_option maxHeartbeats 0 in
theorem ts11010111111 : val s11010111111 = 25 := combine (s := s11010111111) (by decide +kernel) ts110101111110 ts110101111111
set_option maxHeartbeats 0 in
theorem ts1101011111 : val s1101011111 = 27 := combine (s := s1101011111) (by decide +kernel) ts11010111110 ts11010111111
set_option maxHeartbeats 0 in
theorem ts110101111 : val s110101111 = 42 := combine (s := s110101111) (by decide +kernel) ts1101011110 ts1101011111
set_option maxHeartbeats 0 in
theorem ts11010111 : val s11010111 = 52 := combine (s := s11010111) (by decide +kernel) ts110101110 ts110101111
set_option maxHeartbeats 0 in
theorem ts1101011 : val s1101011 = 76 := combine (s := s1101011) (by decide +kernel) ts11010110 ts11010111
set_option maxHeartbeats 0 in
theorem ts110101 : val s110101 = 76 := combine (s := s110101) (by decide +kernel) ts1101010 ts1101011
set_option maxHeartbeats 0 in
theorem ts11010 : val s11010 = 76 := combine (s := s11010) (by decide +kernel) ts110100 ts110101
def s110110 := child s11011 true
def s110111 := child s11011 false
def s1101100 := child s110110 true
def s1101101 := child s110110 false
set_option maxHeartbeats 0 in
theorem ts1101100 : val s1101100 = 0 := certify s1101100 (by decide +kernel)
def s11011010 := child s1101101 true
def s11011011 := child s1101101 false
set_option maxHeartbeats 0 in
theorem ts11011010 : val s11011010 = 0 := certify s11011010 (by decide +kernel)
def s110110110 := child s11011011 true
def s110110111 := child s11011011 false
set_option maxHeartbeats 0 in
theorem ts110110110 : val s110110110 = 21 := certify s110110110 (by decide +kernel)
def s1101101110 := child s110110111 true
def s1101101111 := child s110110111 false
set_option maxHeartbeats 0 in
theorem ts1101101110 : val s1101101110 = 21 := certify s1101101110 (by decide +kernel)
def s11011011110 := child s1101101111 true
def s11011011111 := child s1101101111 false
set_option maxHeartbeats 0 in
theorem ts11011011110 : val s11011011110 = 6 := certify s11011011110 (by decide +kernel)
def s110110111110 := child s11011011111 true
def s110110111111 := child s11011011111 false
set_option maxHeartbeats 0 in
theorem ts110110111110 : val s110110111110 = 15 := certify s110110111110 (by decide +kernel)
def s1101101111110 := child s110110111111 true
def s1101101111111 := child s110110111111 false
set_option maxHeartbeats 0 in
theorem ts1101101111110 : val s1101101111110 = 15 := certify s1101101111110 (by decide +kernel)
def s11011011111110 := child s1101101111111 true
def s11011011111111 := child s1101101111111 false
set_option maxHeartbeats 0 in
theorem ts11011011111110 : val s11011011111110 = 0 := certify s11011011111110 (by decide +kernel)
def s110110111111110 := child s11011011111111 true
def s110110111111111 := child s11011011111111 false
set_option maxHeartbeats 0 in
theorem ts110110111111110 : val s110110111111110 = 9 := certify s110110111111110 (by decide +kernel)
def s1101101111111110 := child s110110111111111 true
def s1101101111111111 := child s110110111111111 false
set_option maxHeartbeats 0 in
theorem ts1101101111111110 : val s1101101111111110 = 9 := certify s1101101111111110 (by decide +kernel)
def s11011011111111110 := child s1101101111111111 true
def s11011011111111111 := child s1101101111111111 false
set_option maxHeartbeats 0 in
theorem ts11011011111111110 : val s11011011111111110 = 3 := certify s11011011111111110 (by decide +kernel)
def s110110111111111110 := child s11011011111111111 true
def s110110111111111111 := child s11011011111111111 false
set_option maxHeartbeats 0 in
theorem ts110110111111111110 : val s110110111111111110 = 3 := certify s110110111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts110110111111111111 : val s110110111111111111 = 6 := certify s110110111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11011011111111111 : val s11011011111111111 = 9 := combine (s := s11011011111111111) (by decide +kernel) ts110110111111111110 ts110110111111111111
set_option maxHeartbeats 0 in
theorem ts1101101111111111 : val s1101101111111111 = 12 := combine (s := s1101101111111111) (by decide +kernel) ts11011011111111110 ts11011011111111111
set_option maxHeartbeats 0 in
theorem ts110110111111111 : val s110110111111111 = 21 := combine (s := s110110111111111) (by decide +kernel) ts1101101111111110 ts1101101111111111
set_option maxHeartbeats 0 in
theorem ts11011011111111 : val s11011011111111 = 30 := combine (s := s11011011111111) (by decide +kernel) ts110110111111110 ts110110111111111
set_option maxHeartbeats 0 in
theorem ts1101101111111 : val s1101101111111 = 30 := combine (s := s1101101111111) (by decide +kernel) ts11011011111110 ts11011011111111
set_option maxHeartbeats 0 in
theorem ts110110111111 : val s110110111111 = 45 := combine (s := s110110111111) (by decide +kernel) ts1101101111110 ts1101101111111
set_option maxHeartbeats 0 in
theorem ts11011011111 : val s11011011111 = 60 := combine (s := s11011011111) (by decide +kernel) ts110110111110 ts110110111111
set_option maxHeartbeats 0 in
theorem ts1101101111 : val s1101101111 = 66 := combine (s := s1101101111) (by decide +kernel) ts11011011110 ts11011011111
set_option maxHeartbeats 0 in
theorem ts110110111 : val s110110111 = 87 := combine (s := s110110111) (by decide +kernel) ts1101101110 ts1101101111
set_option maxHeartbeats 0 in
theorem ts11011011 : val s11011011 = 108 := combine (s := s11011011) (by decide +kernel) ts110110110 ts110110111
set_option maxHeartbeats 0 in
theorem ts1101101 : val s1101101 = 108 := combine (s := s1101101) (by decide +kernel) ts11011010 ts11011011
set_option maxHeartbeats 0 in
theorem ts110110 : val s110110 = 108 := combine (s := s110110) (by decide +kernel) ts1101100 ts1101101
def s1101110 := child s110111 true
def s1101111 := child s110111 false
def s11011100 := child s1101110 true
def s11011101 := child s1101110 false
set_option maxHeartbeats 0 in
theorem ts11011100 : val s11011100 = 0 := certify s11011100 (by decide +kernel)
def s110111010 := child s11011101 true
def s110111011 := child s11011101 false
set_option maxHeartbeats 0 in
theorem ts110111010 : val s110111010 = 6 := certify s110111010 (by decide +kernel)
def s1101110110 := child s110111011 true
def s1101110111 := child s110111011 false
set_option maxHeartbeats 0 in
theorem ts1101110110 : val s1101110110 = 6 := certify s1101110110 (by decide +kernel)
def s11011101110 := child s1101110111 true
def s11011101111 := child s1101110111 false
set_option maxHeartbeats 0 in
theorem ts11011101110 : val s11011101110 = 1 := certify s11011101110 (by decide +kernel)
def s110111011110 := child s11011101111 true
def s110111011111 := child s11011101111 false
set_option maxHeartbeats 0 in
theorem ts110111011110 : val s110111011110 = 2 := certify s110111011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts110111011111 : val s110111011111 = 2 := certify s110111011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11011101111 : val s11011101111 = 4 := combine (s := s11011101111) (by decide +kernel) ts110111011110 ts110111011111
set_option maxHeartbeats 0 in
theorem ts1101110111 : val s1101110111 = 5 := combine (s := s1101110111) (by decide +kernel) ts11011101110 ts11011101111
set_option maxHeartbeats 0 in
theorem ts110111011 : val s110111011 = 11 := combine (s := s110111011) (by decide +kernel) ts1101110110 ts1101110111
set_option maxHeartbeats 0 in
theorem ts11011101 : val s11011101 = 17 := combine (s := s11011101) (by decide +kernel) ts110111010 ts110111011
set_option maxHeartbeats 0 in
theorem ts1101110 : val s1101110 = 17 := combine (s := s1101110) (by decide +kernel) ts11011100 ts11011101
def s11011110 := child s1101111 true
def s11011111 := child s1101111 false
def s110111100 := child s11011110 true
def s110111101 := child s11011110 false
set_option maxHeartbeats 0 in
theorem ts110111100 : val s110111100 = 8 := certify s110111100 (by decide +kernel)
def s1101111010 := child s110111101 true
def s1101111011 := child s110111101 false
set_option maxHeartbeats 0 in
theorem ts1101111010 : val s1101111010 = 15 := certify s1101111010 (by decide +kernel)
def s11011110110 := child s1101111011 true
def s11011110111 := child s1101111011 false
set_option maxHeartbeats 0 in
theorem ts11011110110 : val s11011110110 = 2 := certify s11011110110 (by decide +kernel)
def s110111101110 := child s11011110111 true
def s110111101111 := child s11011110111 false
set_option maxHeartbeats 0 in
theorem ts110111101110 : val s110111101110 = 10 := certify s110111101110 (by decide +kernel)
def s1101111011110 := child s110111101111 true
def s1101111011111 := child s110111101111 false
set_option maxHeartbeats 0 in
theorem ts1101111011110 : val s1101111011110 = 9 := certify s1101111011110 (by decide +kernel)
def s11011110111110 := child s1101111011111 true
def s11011110111111 := child s1101111011111 false
set_option maxHeartbeats 0 in
theorem ts11011110111110 : val s11011110111110 = 0 := certify s11011110111110 (by decide +kernel)
def s110111101111110 := child s11011110111111 true
def s110111101111111 := child s11011110111111 false
set_option maxHeartbeats 0 in
theorem ts110111101111110 : val s110111101111110 = 4 := certify s110111101111110 (by decide +kernel)
def s1101111011111110 := child s110111101111111 true
def s1101111011111111 := child s110111101111111 false
set_option maxHeartbeats 0 in
theorem ts1101111011111110 : val s1101111011111110 = 0 := certify s1101111011111110 (by decide +kernel)
def s11011110111111110 := child s1101111011111111 true
def s11011110111111111 := child s1101111011111111 false
set_option maxHeartbeats 0 in
theorem ts11011110111111110 : val s11011110111111110 = 0 := certify s11011110111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11011110111111111 : val s11011110111111111 = 4 := certify s11011110111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1101111011111111 : val s1101111011111111 = 4 := combine (s := s1101111011111111) (by decide +kernel) ts11011110111111110 ts11011110111111111
set_option maxHeartbeats 0 in
theorem ts110111101111111 : val s110111101111111 = 4 := combine (s := s110111101111111) (by decide +kernel) ts1101111011111110 ts1101111011111111
set_option maxHeartbeats 0 in
theorem ts11011110111111 : val s11011110111111 = 8 := combine (s := s11011110111111) (by decide +kernel) ts110111101111110 ts110111101111111
set_option maxHeartbeats 0 in
theorem ts1101111011111 : val s1101111011111 = 8 := combine (s := s1101111011111) (by decide +kernel) ts11011110111110 ts11011110111111
set_option maxHeartbeats 0 in
theorem ts110111101111 : val s110111101111 = 17 := combine (s := s110111101111) (by decide +kernel) ts1101111011110 ts1101111011111
set_option maxHeartbeats 0 in
theorem ts11011110111 : val s11011110111 = 27 := combine (s := s11011110111) (by decide +kernel) ts110111101110 ts110111101111
set_option maxHeartbeats 0 in
theorem ts1101111011 : val s1101111011 = 29 := combine (s := s1101111011) (by decide +kernel) ts11011110110 ts11011110111
set_option maxHeartbeats 0 in
theorem ts110111101 : val s110111101 = 44 := combine (s := s110111101) (by decide +kernel) ts1101111010 ts1101111011
set_option maxHeartbeats 0 in
theorem ts11011110 : val s11011110 = 52 := combine (s := s11011110) (by decide +kernel) ts110111100 ts110111101
def s110111110 := child s11011111 true
def s110111111 := child s11011111 false
def s1101111100 := child s110111110 true
def s1101111101 := child s110111110 false
set_option maxHeartbeats 0 in
theorem ts1101111100 : val s1101111100 = 0 := certify s1101111100 (by decide +kernel)
def s11011111010 := child s1101111101 true
def s11011111011 := child s1101111101 false
set_option maxHeartbeats 0 in
theorem ts11011111010 : val s11011111010 = 0 := certify s11011111010 (by decide +kernel)
def s110111110110 := child s11011111011 true
def s110111110111 := child s11011111011 false
set_option maxHeartbeats 0 in
theorem ts110111110110 : val s110111110110 = 9 := certify s110111110110 (by decide +kernel)
def s1101111101110 := child s110111110111 true
def s1101111101111 := child s110111110111 false
set_option maxHeartbeats 0 in
theorem ts1101111101110 : val s1101111101110 = 0 := certify s1101111101110 (by decide +kernel)
def s11011111011110 := child s1101111101111 true
def s11011111011111 := child s1101111101111 false
set_option maxHeartbeats 0 in
theorem ts11011111011110 : val s11011111011110 = 0 := certify s11011111011110 (by decide +kernel)
def s110111110111110 := child s11011111011111 true
def s110111110111111 := child s11011111011111 false
set_option maxHeartbeats 0 in
theorem ts110111110111110 : val s110111110111110 = 4 := certify s110111110111110 (by decide +kernel)
def s1101111101111110 := child s110111110111111 true
def s1101111101111111 := child s110111110111111 false
set_option maxHeartbeats 0 in
theorem ts1101111101111110 : val s1101111101111110 = 9 := certify s1101111101111110 (by decide +kernel)
def s11011111011111110 := child s1101111101111111 true
def s11011111011111111 := child s1101111101111111 false
set_option maxHeartbeats 0 in
theorem ts11011111011111110 : val s11011111011111110 = 1 := certify s11011111011111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11011111011111111 : val s11011111011111111 = 3 := certify s11011111011111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1101111101111111 : val s1101111101111111 = 4 := combine (s := s1101111101111111) (by decide +kernel) ts11011111011111110 ts11011111011111111
set_option maxHeartbeats 0 in
theorem ts110111110111111 : val s110111110111111 = 13 := combine (s := s110111110111111) (by decide +kernel) ts1101111101111110 ts1101111101111111
set_option maxHeartbeats 0 in
theorem ts11011111011111 : val s11011111011111 = 17 := combine (s := s11011111011111) (by decide +kernel) ts110111110111110 ts110111110111111
set_option maxHeartbeats 0 in
theorem ts1101111101111 : val s1101111101111 = 17 := combine (s := s1101111101111) (by decide +kernel) ts11011111011110 ts11011111011111
set_option maxHeartbeats 0 in
theorem ts110111110111 : val s110111110111 = 17 := combine (s := s110111110111) (by decide +kernel) ts1101111101110 ts1101111101111
set_option maxHeartbeats 0 in
theorem ts11011111011 : val s11011111011 = 26 := combine (s := s11011111011) (by decide +kernel) ts110111110110 ts110111110111
set_option maxHeartbeats 0 in
theorem ts1101111101 : val s1101111101 = 26 := combine (s := s1101111101) (by decide +kernel) ts11011111010 ts11011111011
set_option maxHeartbeats 0 in
theorem ts110111110 : val s110111110 = 26 := combine (s := s110111110) (by decide +kernel) ts1101111100 ts1101111101
def s1101111110 := child s110111111 true
def s1101111111 := child s110111111 false
def s11011111100 := child s1101111110 true
def s11011111101 := child s1101111110 false
set_option maxHeartbeats 0 in
theorem ts11011111100 : val s11011111100 = 0 := certify s11011111100 (by decide +kernel)
def s110111111010 := child s11011111101 true
def s110111111011 := child s11011111101 false
set_option maxHeartbeats 0 in
theorem ts110111111010 : val s110111111010 = 0 := certify s110111111010 (by decide +kernel)
def s1101111110110 := child s110111111011 true
def s1101111110111 := child s110111111011 false
set_option maxHeartbeats 0 in
theorem ts1101111110110 : val s1101111110110 = 15 := certify s1101111110110 (by decide +kernel)
def s11011111101110 := child s1101111110111 true
def s11011111101111 := child s1101111110111 false
set_option maxHeartbeats 0 in
theorem ts11011111101110 : val s11011111101110 = 0 := certify s11011111101110 (by decide +kernel)
def s110111111011110 := child s11011111101111 true
def s110111111011111 := child s11011111101111 false
set_option maxHeartbeats 0 in
theorem ts110111111011110 : val s110111111011110 = 9 := certify s110111111011110 (by decide +kernel)
def s1101111110111110 := child s110111111011111 true
def s1101111110111111 := child s110111111011111 false
set_option maxHeartbeats 0 in
theorem ts1101111110111110 : val s1101111110111110 = 9 := certify s1101111110111110 (by decide +kernel)
def s11011111101111110 := child s1101111110111111 true
def s11011111101111111 := child s1101111110111111 false
set_option maxHeartbeats 0 in
theorem ts11011111101111110 : val s11011111101111110 = 3 := certify s11011111101111110 (by decide +kernel)
def s110111111011111110 := child s11011111101111111 true
def s110111111011111111 := child s11011111101111111 false
set_option maxHeartbeats 0 in
theorem ts110111111011111110 : val s110111111011111110 = 3 := certify s110111111011111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts110111111011111111 : val s110111111011111111 = 6 := certify s110111111011111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11011111101111111 : val s11011111101111111 = 9 := combine (s := s11011111101111111) (by decide +kernel) ts110111111011111110 ts110111111011111111
set_option maxHeartbeats 0 in
theorem ts1101111110111111 : val s1101111110111111 = 12 := combine (s := s1101111110111111) (by decide +kernel) ts11011111101111110 ts11011111101111111
set_option maxHeartbeats 0 in
theorem ts110111111011111 : val s110111111011111 = 21 := combine (s := s110111111011111) (by decide +kernel) ts1101111110111110 ts1101111110111111
set_option maxHeartbeats 0 in
theorem ts11011111101111 : val s11011111101111 = 30 := combine (s := s11011111101111) (by decide +kernel) ts110111111011110 ts110111111011111
set_option maxHeartbeats 0 in
theorem ts1101111110111 : val s1101111110111 = 30 := combine (s := s1101111110111) (by decide +kernel) ts11011111101110 ts11011111101111
set_option maxHeartbeats 0 in
theorem ts110111111011 : val s110111111011 = 45 := combine (s := s110111111011) (by decide +kernel) ts1101111110110 ts1101111110111
set_option maxHeartbeats 0 in
theorem ts11011111101 : val s11011111101 = 45 := combine (s := s11011111101) (by decide +kernel) ts110111111010 ts110111111011
set_option maxHeartbeats 0 in
theorem ts1101111110 : val s1101111110 = 45 := combine (s := s1101111110) (by decide +kernel) ts11011111100 ts11011111101
def s11011111110 := child s1101111111 true
def s11011111111 := child s1101111111 false
def s110111111100 := child s11011111110 true
def s110111111101 := child s11011111110 false
set_option maxHeartbeats 0 in
theorem ts110111111100 : val s110111111100 = 0 := certify s110111111100 (by decide +kernel)
def s1101111111010 := child s110111111101 true
def s1101111111011 := child s110111111101 false
set_option maxHeartbeats 0 in
theorem ts1101111111010 : val s1101111111010 = 0 := certify s1101111111010 (by decide +kernel)
def s11011111110110 := child s1101111111011 true
def s11011111110111 := child s1101111111011 false
set_option maxHeartbeats 0 in
theorem ts11011111110110 : val s11011111110110 = 0 := certify s11011111110110 (by decide +kernel)
def s110111111101110 := child s11011111110111 true
def s110111111101111 := child s11011111110111 false
set_option maxHeartbeats 0 in
theorem ts110111111101110 : val s110111111101110 = 0 := certify s110111111101110 (by decide +kernel)
def s1101111111011110 := child s110111111101111 true
def s1101111111011111 := child s110111111101111 false
set_option maxHeartbeats 0 in
theorem ts1101111111011110 : val s1101111111011110 = 0 := certify s1101111111011110 (by decide +kernel)
def s11011111110111110 := child s1101111111011111 true
def s11011111110111111 := child s1101111111011111 false
set_option maxHeartbeats 0 in
theorem ts11011111110111110 : val s11011111110111110 = 1 := certify s11011111110111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11011111110111111 : val s11011111110111111 = 1 := certify s11011111110111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1101111111011111 : val s1101111111011111 = 2 := combine (s := s1101111111011111) (by decide +kernel) ts11011111110111110 ts11011111110111111
set_option maxHeartbeats 0 in
theorem ts110111111101111 : val s110111111101111 = 2 := combine (s := s110111111101111) (by decide +kernel) ts1101111111011110 ts1101111111011111
set_option maxHeartbeats 0 in
theorem ts11011111110111 : val s11011111110111 = 2 := combine (s := s11011111110111) (by decide +kernel) ts110111111101110 ts110111111101111
set_option maxHeartbeats 0 in
theorem ts1101111111011 : val s1101111111011 = 2 := combine (s := s1101111111011) (by decide +kernel) ts11011111110110 ts11011111110111
set_option maxHeartbeats 0 in
theorem ts110111111101 : val s110111111101 = 2 := combine (s := s110111111101) (by decide +kernel) ts1101111111010 ts1101111111011
set_option maxHeartbeats 0 in
theorem ts11011111110 : val s11011111110 = 2 := combine (s := s11011111110) (by decide +kernel) ts110111111100 ts110111111101
def s110111111110 := child s11011111111 true
def s110111111111 := child s11011111111 false
def s1101111111100 := child s110111111110 true
def s1101111111101 := child s110111111110 false
set_option maxHeartbeats 0 in
theorem ts1101111111100 : val s1101111111100 = 9 := certify s1101111111100 (by decide +kernel)
def s11011111111010 := child s1101111111101 true
def s11011111111011 := child s1101111111101 false
set_option maxHeartbeats 0 in
theorem ts11011111111010 : val s11011111111010 = 0 := certify s11011111111010 (by decide +kernel)
def s110111111110110 := child s11011111111011 true
def s110111111110111 := child s11011111111011 false
set_option maxHeartbeats 0 in
theorem ts110111111110110 : val s110111111110110 = 4 := certify s110111111110110 (by decide +kernel)
def s1101111111101110 := child s110111111110111 true
def s1101111111101111 := child s110111111110111 false
set_option maxHeartbeats 0 in
theorem ts1101111111101110 : val s1101111111101110 = 0 := certify s1101111111101110 (by decide +kernel)
def s11011111111011110 := child s1101111111101111 true
def s11011111111011111 := child s1101111111101111 false
set_option maxHeartbeats 0 in
theorem ts11011111111011110 : val s11011111111011110 = 0 := certify s11011111111011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11011111111011111 : val s11011111111011111 = 4 := certify s11011111111011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1101111111101111 : val s1101111111101111 = 4 := combine (s := s1101111111101111) (by decide +kernel) ts11011111111011110 ts11011111111011111
set_option maxHeartbeats 0 in
theorem ts110111111110111 : val s110111111110111 = 4 := combine (s := s110111111110111) (by decide +kernel) ts1101111111101110 ts1101111111101111
set_option maxHeartbeats 0 in
theorem ts11011111111011 : val s11011111111011 = 8 := combine (s := s11011111111011) (by decide +kernel) ts110111111110110 ts110111111110111
set_option maxHeartbeats 0 in
theorem ts1101111111101 : val s1101111111101 = 8 := combine (s := s1101111111101) (by decide +kernel) ts11011111111010 ts11011111111011
set_option maxHeartbeats 0 in
theorem ts110111111110 : val s110111111110 = 17 := combine (s := s110111111110) (by decide +kernel) ts1101111111100 ts1101111111101
def s1101111111110 := child s110111111111 true
def s1101111111111 := child s110111111111 false
def s11011111111100 := child s1101111111110 true
def s11011111111101 := child s1101111111110 false
set_option maxHeartbeats 0 in
theorem ts11011111111100 : val s11011111111100 = 0 := certify s11011111111100 (by decide +kernel)
def s110111111111010 := child s11011111111101 true
def s110111111111011 := child s11011111111101 false
set_option maxHeartbeats 0 in
theorem ts110111111111010 : val s110111111111010 = 0 := certify s110111111111010 (by decide +kernel)
def s1101111111110110 := child s110111111111011 true
def s1101111111110111 := child s110111111111011 false
set_option maxHeartbeats 0 in
theorem ts1101111111110110 : val s1101111111110110 = 9 := certify s1101111111110110 (by decide +kernel)
def s11011111111101110 := child s1101111111110111 true
def s11011111111101111 := child s1101111111110111 false
set_option maxHeartbeats 0 in
theorem ts11011111111101110 : val s11011111111101110 = 3 := certify s11011111111101110 (by decide +kernel)
def s110111111111011110 := child s11011111111101111 true
def s110111111111011111 := child s11011111111101111 false
set_option maxHeartbeats 0 in
theorem ts110111111111011110 : val s110111111111011110 = 3 := certify s110111111111011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts110111111111011111 : val s110111111111011111 = 6 := certify s110111111111011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11011111111101111 : val s11011111111101111 = 9 := combine (s := s11011111111101111) (by decide +kernel) ts110111111111011110 ts110111111111011111
set_option maxHeartbeats 0 in
theorem ts1101111111110111 : val s1101111111110111 = 12 := combine (s := s1101111111110111) (by decide +kernel) ts11011111111101110 ts11011111111101111
set_option maxHeartbeats 0 in
theorem ts110111111111011 : val s110111111111011 = 21 := combine (s := s110111111111011) (by decide +kernel) ts1101111111110110 ts1101111111110111
set_option maxHeartbeats 0 in
theorem ts11011111111101 : val s11011111111101 = 21 := combine (s := s11011111111101) (by decide +kernel) ts110111111111010 ts110111111111011
set_option maxHeartbeats 0 in
theorem ts1101111111110 : val s1101111111110 = 21 := combine (s := s1101111111110) (by decide +kernel) ts11011111111100 ts11011111111101
def s11011111111110 := child s1101111111111 true
def s11011111111111 := child s1101111111111 false
def s110111111111100 := child s11011111111110 true
def s110111111111101 := child s11011111111110 false
set_option maxHeartbeats 0 in
theorem ts110111111111100 : val s110111111111100 = 0 := certify s110111111111100 (by decide +kernel)
def s1101111111111010 := child s110111111111101 true
def s1101111111111011 := child s110111111111101 false
set_option maxHeartbeats 0 in
theorem ts1101111111111010 : val s1101111111111010 = 0 := certify s1101111111111010 (by decide +kernel)
def s11011111111110110 := child s1101111111111011 true
def s11011111111110111 := child s1101111111111011 false
set_option maxHeartbeats 0 in
theorem ts11011111111110110 : val s11011111111110110 = 6 := certify s11011111111110110 (by decide +kernel)
def s110111111111101110 := child s11011111111110111 true
def s110111111111101111 := child s11011111111110111 false
set_option maxHeartbeats 0 in
theorem ts110111111111101110 : val s110111111111101110 = 12 := certify s110111111111101110 (by decide +kernel)
def s1101111111111011110 := child s110111111111101111 true
def s1101111111111011111 := child s110111111111101111 false
set_option maxHeartbeats 0 in
theorem ts1101111111111011110 : val s1101111111111011110 = 0 := certify s1101111111111011110 (by decide +kernel)
def s11011111111110111110 := child s1101111111111011111 true
def s11011111111110111111 := child s1101111111111011111 false
set_option maxHeartbeats 0 in
theorem ts11011111111110111110 : val s11011111111110111110 = 4 := certify s11011111111110111110 (by decide +kernel)
def s110111111111101111110 := child s11011111111110111111 true
def s110111111111101111111 := child s11011111111110111111 false
set_option maxHeartbeats 0 in
theorem ts110111111111101111110 : val s110111111111101111110 = 6 := certify s110111111111101111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts110111111111101111111 : val s110111111111101111111 = 12 := certify s110111111111101111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11011111111110111111 : val s11011111111110111111 = 18 := combine (s := s11011111111110111111) (by decide +kernel) ts110111111111101111110 ts110111111111101111111
set_option maxHeartbeats 0 in
theorem ts1101111111111011111 : val s1101111111111011111 = 22 := combine (s := s1101111111111011111) (by decide +kernel) ts11011111111110111110 ts11011111111110111111
set_option maxHeartbeats 0 in
theorem ts110111111111101111 : val s110111111111101111 = 22 := combine (s := s110111111111101111) (by decide +kernel) ts1101111111111011110 ts1101111111111011111
set_option maxHeartbeats 0 in
theorem ts11011111111110111 : val s11011111111110111 = 34 := combine (s := s11011111111110111) (by decide +kernel) ts110111111111101110 ts110111111111101111
set_option maxHeartbeats 0 in
theorem ts1101111111111011 : val s1101111111111011 = 40 := combine (s := s1101111111111011) (by decide +kernel) ts11011111111110110 ts11011111111110111
set_option maxHeartbeats 0 in
theorem ts110111111111101 : val s110111111111101 = 40 := combine (s := s110111111111101) (by decide +kernel) ts1101111111111010 ts1101111111111011
set_option maxHeartbeats 0 in
theorem ts11011111111110 : val s11011111111110 = 40 := combine (s := s11011111111110) (by decide +kernel) ts110111111111100 ts110111111111101
def s110111111111110 := child s11011111111111 true
def s110111111111111 := child s11011111111111 false
def s1101111111111100 := child s110111111111110 true
def s1101111111111101 := child s110111111111110 false
set_option maxHeartbeats 0 in
theorem ts1101111111111100 : val s1101111111111100 = 0 := certify s1101111111111100 (by decide +kernel)
def s11011111111111010 := child s1101111111111101 true
def s11011111111111011 := child s1101111111111101 false
set_option maxHeartbeats 0 in
theorem ts11011111111111010 : val s11011111111111010 = 0 := certify s11011111111111010 (by decide +kernel)
def s110111111111110110 := child s11011111111111011 true
def s110111111111110111 := child s11011111111111011 false
set_option maxHeartbeats 0 in
theorem ts110111111111110110 : val s110111111111110110 = 0 := certify s110111111111110110 (by decide +kernel)
def s1101111111111101110 := child s110111111111110111 true
def s1101111111111101111 := child s110111111111110111 false
set_option maxHeartbeats 0 in
theorem ts1101111111111101110 : val s1101111111111101110 = 0 := certify s1101111111111101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1101111111111101111 : val s1101111111111101111 = 4 := certify s1101111111111101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts110111111111110111 : val s110111111111110111 = 4 := combine (s := s110111111111110111) (by decide +kernel) ts1101111111111101110 ts1101111111111101111
set_option maxHeartbeats 0 in
theorem ts11011111111111011 : val s11011111111111011 = 4 := combine (s := s11011111111111011) (by decide +kernel) ts110111111111110110 ts110111111111110111
set_option maxHeartbeats 0 in
theorem ts1101111111111101 : val s1101111111111101 = 4 := combine (s := s1101111111111101) (by decide +kernel) ts11011111111111010 ts11011111111111011
set_option maxHeartbeats 0 in
theorem ts110111111111110 : val s110111111111110 = 4 := combine (s := s110111111111110) (by decide +kernel) ts1101111111111100 ts1101111111111101
def s1101111111111110 := child s110111111111111 true
def s1101111111111111 := child s110111111111111 false
def s11011111111111100 := child s1101111111111110 true
def s11011111111111101 := child s1101111111111110 false
set_option maxHeartbeats 0 in
theorem ts11011111111111100 : val s11011111111111100 = 0 := certify s11011111111111100 (by decide +kernel)
def s110111111111111010 := child s11011111111111101 true
def s110111111111111011 := child s11011111111111101 false
set_option maxHeartbeats 0 in
theorem ts110111111111111010 : val s110111111111111010 = 3 := certify s110111111111111010 (by decide +kernel)
def s1101111111111110110 := child s110111111111111011 true
def s1101111111111110111 := child s110111111111111011 false
set_option maxHeartbeats 0 in
theorem ts1101111111111110110 : val s1101111111111110110 = 0 := certify s1101111111111110110 (by decide +kernel)
def s11011111111111101110 := child s1101111111111110111 true
def s11011111111111101111 := child s1101111111111110111 false
set_option maxHeartbeats 0 in
theorem ts11011111111111101110 : val s11011111111111101110 = 3 := certify s11011111111111101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11011111111111101111 : val s11011111111111101111 = 6 := certify s11011111111111101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1101111111111110111 : val s1101111111111110111 = 9 := combine (s := s1101111111111110111) (by decide +kernel) ts11011111111111101110 ts11011111111111101111
set_option maxHeartbeats 0 in
theorem ts110111111111111011 : val s110111111111111011 = 9 := combine (s := s110111111111111011) (by decide +kernel) ts1101111111111110110 ts1101111111111110111
set_option maxHeartbeats 0 in
theorem ts11011111111111101 : val s11011111111111101 = 12 := combine (s := s11011111111111101) (by decide +kernel) ts110111111111111010 ts110111111111111011
set_option maxHeartbeats 0 in
theorem ts1101111111111110 : val s1101111111111110 = 12 := combine (s := s1101111111111110) (by decide +kernel) ts11011111111111100 ts11011111111111101
def s11011111111111110 := child s1101111111111111 true
def s11011111111111111 := child s1101111111111111 false
set_option maxHeartbeats 0 in
theorem ts11011111111111110 : val s11011111111111110 = 2 := certify s11011111111111110 (by decide +kernel)
def s110111111111111110 := child s11011111111111111 true
def s110111111111111111 := child s11011111111111111 false
set_option maxHeartbeats 0 in
theorem ts110111111111111110 : val s110111111111111110 = 5 := certify s110111111111111110 (by decide +kernel)
def s1101111111111111110 := child s110111111111111111 true
def s1101111111111111111 := child s110111111111111111 false
set_option maxHeartbeats 0 in
theorem ts1101111111111111110 : val s1101111111111111110 = 0 := certify s1101111111111111110 (by decide +kernel)
def s11011111111111111110 := child s1101111111111111111 true
def s11011111111111111111 := child s1101111111111111111 false
set_option maxHeartbeats 0 in
theorem ts11011111111111111110 : val s11011111111111111110 = 1 := certify s11011111111111111110 (by decide +kernel)
def s110111111111111111110 := child s11011111111111111111 true
def s110111111111111111111 := child s11011111111111111111 false
set_option maxHeartbeats 0 in
theorem ts110111111111111111110 : val s110111111111111111110 = 1 := certify s110111111111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts110111111111111111111 : val s110111111111111111111 = 2 := certify s110111111111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11011111111111111111 : val s11011111111111111111 = 3 := combine (s := s11011111111111111111) (by decide +kernel) ts110111111111111111110 ts110111111111111111111
set_option maxHeartbeats 0 in
theorem ts1101111111111111111 : val s1101111111111111111 = 4 := combine (s := s1101111111111111111) (by decide +kernel) ts11011111111111111110 ts11011111111111111111
set_option maxHeartbeats 0 in
theorem ts110111111111111111 : val s110111111111111111 = 4 := combine (s := s110111111111111111) (by decide +kernel) ts1101111111111111110 ts1101111111111111111
set_option maxHeartbeats 0 in
theorem ts11011111111111111 : val s11011111111111111 = 9 := combine (s := s11011111111111111) (by decide +kernel) ts110111111111111110 ts110111111111111111
set_option maxHeartbeats 0 in
theorem ts1101111111111111 : val s1101111111111111 = 11 := combine (s := s1101111111111111) (by decide +kernel) ts11011111111111110 ts11011111111111111
set_option maxHeartbeats 0 in
theorem ts110111111111111 : val s110111111111111 = 23 := combine (s := s110111111111111) (by decide +kernel) ts1101111111111110 ts1101111111111111
set_option maxHeartbeats 0 in
theorem ts11011111111111 : val s11011111111111 = 27 := combine (s := s11011111111111) (by decide +kernel) ts110111111111110 ts110111111111111
set_option maxHeartbeats 0 in
theorem ts1101111111111 : val s1101111111111 = 67 := combine (s := s1101111111111) (by decide +kernel) ts11011111111110 ts11011111111111
set_option maxHeartbeats 0 in
theorem ts110111111111 : val s110111111111 = 88 := combine (s := s110111111111) (by decide +kernel) ts1101111111110 ts1101111111111
set_option maxHeartbeats 0 in
theorem ts11011111111 : val s11011111111 = 105 := combine (s := s11011111111) (by decide +kernel) ts110111111110 ts110111111111
set_option maxHeartbeats 0 in
theorem ts1101111111 : val s1101111111 = 107 := combine (s := s1101111111) (by decide +kernel) ts11011111110 ts11011111111
set_option maxHeartbeats 0 in
theorem ts110111111 : val s110111111 = 152 := combine (s := s110111111) (by decide +kernel) ts1101111110 ts1101111111
set_option maxHeartbeats 0 in
theorem ts11011111 : val s11011111 = 178 := combine (s := s11011111) (by decide +kernel) ts110111110 ts110111111
set_option maxHeartbeats 0 in
theorem ts1101111 : val s1101111 = 230 := combine (s := s1101111) (by decide +kernel) ts11011110 ts11011111
set_option maxHeartbeats 0 in
theorem ts110111 : val s110111 = 247 := combine (s := s110111) (by decide +kernel) ts1101110 ts1101111
set_option maxHeartbeats 0 in
theorem ts11011 : val s11011 = 355 := combine (s := s11011) (by decide +kernel) ts110110 ts110111
set_option maxHeartbeats 0 in
theorem ts1101 : val s1101 = 431 := combine (s := s1101) (by decide +kernel) ts11010 ts11011
set_option maxHeartbeats 0 in
theorem ts110 : val s110 = 467 := combine (s := s110) (by decide +kernel) ts1100 ts1101
def s1110 := child s111 true
def s1111 := child s111 false
def s11100 := child s1110 true
def s11101 := child s1110 false
def s111000 := child s11100 true
def s111001 := child s11100 false
set_option maxHeartbeats 0 in
theorem ts111000 : val s111000 = 0 := certify s111000 (by decide +kernel)
def s1110010 := child s111001 true
def s1110011 := child s111001 false
set_option maxHeartbeats 0 in
theorem ts1110010 : val s1110010 = 0 := certify s1110010 (by decide +kernel)
def s11100110 := child s1110011 true
def s11100111 := child s1110011 false
set_option maxHeartbeats 0 in
theorem ts11100110 : val s11100110 = 0 := certify s11100110 (by decide +kernel)
def s111001110 := child s11100111 true
def s111001111 := child s11100111 false
set_option maxHeartbeats 0 in
theorem ts111001110 : val s111001110 = 21 := certify s111001110 (by decide +kernel)
def s1110011110 := child s111001111 true
def s1110011111 := child s111001111 false
set_option maxHeartbeats 0 in
theorem ts1110011110 : val s1110011110 = 21 := certify s1110011110 (by decide +kernel)
def s11100111110 := child s1110011111 true
def s11100111111 := child s1110011111 false
set_option maxHeartbeats 0 in
theorem ts11100111110 : val s11100111110 = 15 := certify s11100111110 (by decide +kernel)
def s111001111110 := child s11100111111 true
def s111001111111 := child s11100111111 false
set_option maxHeartbeats 0 in
theorem ts111001111110 : val s111001111110 = 6 := certify s111001111110 (by decide +kernel)
def s1110011111110 := child s111001111111 true
def s1110011111111 := child s111001111111 false
set_option maxHeartbeats 0 in
theorem ts1110011111110 : val s1110011111110 = 0 := certify s1110011111110 (by decide +kernel)
def s11100111111110 := child s1110011111111 true
def s11100111111111 := child s1110011111111 false
set_option maxHeartbeats 0 in
theorem ts11100111111110 : val s11100111111110 = 15 := certify s11100111111110 (by decide +kernel)
def s111001111111110 := child s11100111111111 true
def s111001111111111 := child s11100111111111 false
set_option maxHeartbeats 0 in
theorem ts111001111111110 : val s111001111111110 = 9 := certify s111001111111110 (by decide +kernel)
def s1110011111111110 := child s111001111111111 true
def s1110011111111111 := child s111001111111111 false
set_option maxHeartbeats 0 in
theorem ts1110011111111110 : val s1110011111111110 = 9 := certify s1110011111111110 (by decide +kernel)
def s11100111111111110 := child s1110011111111111 true
def s11100111111111111 := child s1110011111111111 false
set_option maxHeartbeats 0 in
theorem ts11100111111111110 : val s11100111111111110 = 3 := certify s11100111111111110 (by decide +kernel)
def s111001111111111110 := child s11100111111111111 true
def s111001111111111111 := child s11100111111111111 false
set_option maxHeartbeats 0 in
theorem ts111001111111111110 : val s111001111111111110 = 3 := certify s111001111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111001111111111111 : val s111001111111111111 = 6 := certify s111001111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11100111111111111 : val s11100111111111111 = 9 := combine (s := s11100111111111111) (by decide +kernel) ts111001111111111110 ts111001111111111111
set_option maxHeartbeats 0 in
theorem ts1110011111111111 : val s1110011111111111 = 12 := combine (s := s1110011111111111) (by decide +kernel) ts11100111111111110 ts11100111111111111
set_option maxHeartbeats 0 in
theorem ts111001111111111 : val s111001111111111 = 21 := combine (s := s111001111111111) (by decide +kernel) ts1110011111111110 ts1110011111111111
set_option maxHeartbeats 0 in
theorem ts11100111111111 : val s11100111111111 = 30 := combine (s := s11100111111111) (by decide +kernel) ts111001111111110 ts111001111111111
set_option maxHeartbeats 0 in
theorem ts1110011111111 : val s1110011111111 = 45 := combine (s := s1110011111111) (by decide +kernel) ts11100111111110 ts11100111111111
set_option maxHeartbeats 0 in
theorem ts111001111111 : val s111001111111 = 45 := combine (s := s111001111111) (by decide +kernel) ts1110011111110 ts1110011111111
set_option maxHeartbeats 0 in
theorem ts11100111111 : val s11100111111 = 51 := combine (s := s11100111111) (by decide +kernel) ts111001111110 ts111001111111
set_option maxHeartbeats 0 in
theorem ts1110011111 : val s1110011111 = 66 := combine (s := s1110011111) (by decide +kernel) ts11100111110 ts11100111111
set_option maxHeartbeats 0 in
theorem ts111001111 : val s111001111 = 87 := combine (s := s111001111) (by decide +kernel) ts1110011110 ts1110011111
set_option maxHeartbeats 0 in
theorem ts11100111 : val s11100111 = 108 := combine (s := s11100111) (by decide +kernel) ts111001110 ts111001111
set_option maxHeartbeats 0 in
theorem ts1110011 : val s1110011 = 108 := combine (s := s1110011) (by decide +kernel) ts11100110 ts11100111
set_option maxHeartbeats 0 in
theorem ts111001 : val s111001 = 108 := combine (s := s111001) (by decide +kernel) ts1110010 ts1110011
set_option maxHeartbeats 0 in
theorem ts11100 : val s11100 = 108 := combine (s := s11100) (by decide +kernel) ts111000 ts111001
def s111010 := child s11101 true
def s111011 := child s11101 false
def s1110100 := child s111010 true
def s1110101 := child s111010 false
def s11101000 := child s1110100 true
def s11101001 := child s1110100 false
set_option maxHeartbeats 0 in
theorem ts11101000 : val s11101000 = 0 := certify s11101000 (by decide +kernel)
def s111010010 := child s11101001 true
def s111010011 := child s11101001 false
set_option maxHeartbeats 0 in
theorem ts111010010 : val s111010010 = 6 := certify s111010010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111010011 : val s111010011 = 18 := certify s111010011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11101001 : val s11101001 = 24 := combine (s := s11101001) (by decide +kernel) ts111010010 ts111010011
set_option maxHeartbeats 0 in
theorem ts1110100 : val s1110100 = 24 := combine (s := s1110100) (by decide +kernel) ts11101000 ts11101001
def s11101010 := child s1110101 true
def s11101011 := child s1110101 false
set_option maxHeartbeats 0 in
theorem ts11101010 : val s11101010 = 0 := certify s11101010 (by decide +kernel)
def s111010110 := child s11101011 true
def s111010111 := child s11101011 false
set_option maxHeartbeats 0 in
theorem ts111010110 : val s111010110 = 15 := certify s111010110 (by decide +kernel)
def s1110101110 := child s111010111 true
def s1110101111 := child s111010111 false
set_option maxHeartbeats 0 in
theorem ts1110101110 : val s1110101110 = 10 := certify s1110101110 (by decide +kernel)
def s11101011110 := child s1110101111 true
def s11101011111 := child s1110101111 false
set_option maxHeartbeats 0 in
theorem ts11101011110 : val s11101011110 = 8 := certify s11101011110 (by decide +kernel)
def s111010111110 := child s11101011111 true
def s111010111111 := child s11101011111 false
set_option maxHeartbeats 0 in
theorem ts111010111110 : val s111010111110 = 2 := certify s111010111110 (by decide +kernel)
def s1110101111110 := child s111010111111 true
def s1110101111111 := child s111010111111 false
set_option maxHeartbeats 0 in
theorem ts1110101111110 : val s1110101111110 = 0 := certify s1110101111110 (by decide +kernel)
def s11101011111110 := child s1110101111111 true
def s11101011111111 := child s1110101111111 false
set_option maxHeartbeats 0 in
theorem ts11101011111110 : val s11101011111110 = 0 := certify s11101011111110 (by decide +kernel)
def s111010111111110 := child s11101011111111 true
def s111010111111111 := child s11101011111111 false
set_option maxHeartbeats 0 in
theorem ts111010111111110 : val s111010111111110 = 9 := certify s111010111111110 (by decide +kernel)
def s1110101111111110 := child s111010111111111 true
def s1110101111111111 := child s111010111111111 false
set_option maxHeartbeats 0 in
theorem ts1110101111111110 : val s1110101111111110 = 4 := certify s1110101111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1110101111111111 : val s1110101111111111 = 4 := certify s1110101111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111010111111111 : val s111010111111111 = 8 := combine (s := s111010111111111) (by decide +kernel) ts1110101111111110 ts1110101111111111
set_option maxHeartbeats 0 in
theorem ts11101011111111 : val s11101011111111 = 17 := combine (s := s11101011111111) (by decide +kernel) ts111010111111110 ts111010111111111
set_option maxHeartbeats 0 in
theorem ts1110101111111 : val s1110101111111 = 17 := combine (s := s1110101111111) (by decide +kernel) ts11101011111110 ts11101011111111
set_option maxHeartbeats 0 in
theorem ts111010111111 : val s111010111111 = 17 := combine (s := s111010111111) (by decide +kernel) ts1110101111110 ts1110101111111
set_option maxHeartbeats 0 in
theorem ts11101011111 : val s11101011111 = 19 := combine (s := s11101011111) (by decide +kernel) ts111010111110 ts111010111111
set_option maxHeartbeats 0 in
theorem ts1110101111 : val s1110101111 = 27 := combine (s := s1110101111) (by decide +kernel) ts11101011110 ts11101011111
set_option maxHeartbeats 0 in
theorem ts111010111 : val s111010111 = 37 := combine (s := s111010111) (by decide +kernel) ts1110101110 ts1110101111
set_option maxHeartbeats 0 in
theorem ts11101011 : val s11101011 = 52 := combine (s := s11101011) (by decide +kernel) ts111010110 ts111010111
set_option maxHeartbeats 0 in
theorem ts1110101 : val s1110101 = 52 := combine (s := s1110101) (by decide +kernel) ts11101010 ts11101011
set_option maxHeartbeats 0 in
theorem ts111010 : val s111010 = 76 := combine (s := s111010) (by decide +kernel) ts1110100 ts1110101
def s1110110 := child s111011 true
def s1110111 := child s111011 false
def s11101100 := child s1110110 true
def s11101101 := child s1110110 false
set_option maxHeartbeats 0 in
theorem ts11101100 : val s11101100 = 0 := certify s11101100 (by decide +kernel)
def s111011010 := child s11101101 true
def s111011011 := child s11101101 false
set_option maxHeartbeats 0 in
theorem ts111011010 : val s111011010 = 15 := certify s111011010 (by decide +kernel)
def s1110110110 := child s111011011 true
def s1110110111 := child s111011011 false
set_option maxHeartbeats 0 in
theorem ts1110110110 : val s1110110110 = 8 := certify s1110110110 (by decide +kernel)
def s11101101110 := child s1110110111 true
def s11101101111 := child s1110110111 false
set_option maxHeartbeats 0 in
theorem ts11101101110 : val s11101101110 = 10 := certify s11101101110 (by decide +kernel)
def s111011011110 := child s11101101111 true
def s111011011111 := child s11101101111 false
set_option maxHeartbeats 0 in
theorem ts111011011110 : val s111011011110 = 2 := certify s111011011110 (by decide +kernel)
def s1110110111110 := child s111011011111 true
def s1110110111111 := child s111011011111 false
set_option maxHeartbeats 0 in
theorem ts1110110111110 : val s1110110111110 = 0 := certify s1110110111110 (by decide +kernel)
def s11101101111110 := child s1110110111111 true
def s11101101111111 := child s1110110111111 false
set_option maxHeartbeats 0 in
theorem ts11101101111110 : val s11101101111110 = 9 := certify s11101101111110 (by decide +kernel)
def s111011011111110 := child s11101101111111 true
def s111011011111111 := child s11101101111111 false
set_option maxHeartbeats 0 in
theorem ts111011011111110 : val s111011011111110 = 0 := certify s111011011111110 (by decide +kernel)
def s1110110111111110 := child s111011011111111 true
def s1110110111111111 := child s111011011111111 false
set_option maxHeartbeats 0 in
theorem ts1110110111111110 : val s1110110111111110 = 4 := certify s1110110111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1110110111111111 : val s1110110111111111 = 4 := certify s1110110111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111011011111111 : val s111011011111111 = 8 := combine (s := s111011011111111) (by decide +kernel) ts1110110111111110 ts1110110111111111
set_option maxHeartbeats 0 in
theorem ts11101101111111 : val s11101101111111 = 8 := combine (s := s11101101111111) (by decide +kernel) ts111011011111110 ts111011011111111
set_option maxHeartbeats 0 in
theorem ts1110110111111 : val s1110110111111 = 17 := combine (s := s1110110111111) (by decide +kernel) ts11101101111110 ts11101101111111
set_option maxHeartbeats 0 in
theorem ts111011011111 : val s111011011111 = 17 := combine (s := s111011011111) (by decide +kernel) ts1110110111110 ts1110110111111
set_option maxHeartbeats 0 in
theorem ts11101101111 : val s11101101111 = 19 := combine (s := s11101101111) (by decide +kernel) ts111011011110 ts111011011111
set_option maxHeartbeats 0 in
theorem ts1110110111 : val s1110110111 = 29 := combine (s := s1110110111) (by decide +kernel) ts11101101110 ts11101101111
set_option maxHeartbeats 0 in
theorem ts111011011 : val s111011011 = 37 := combine (s := s111011011) (by decide +kernel) ts1110110110 ts1110110111
set_option maxHeartbeats 0 in
theorem ts11101101 : val s11101101 = 52 := combine (s := s11101101) (by decide +kernel) ts111011010 ts111011011
set_option maxHeartbeats 0 in
theorem ts1110110 : val s1110110 = 52 := combine (s := s1110110) (by decide +kernel) ts11101100 ts11101101
def s11101110 := child s1110111 true
def s11101111 := child s1110111 false
def s111011100 := child s11101110 true
def s111011101 := child s11101110 false
set_option maxHeartbeats 0 in
theorem ts111011100 : val s111011100 = 6 := certify s111011100 (by decide +kernel)
def s1110111010 := child s111011101 true
def s1110111011 := child s111011101 false
set_option maxHeartbeats 0 in
theorem ts1110111010 : val s1110111010 = 6 := certify s1110111010 (by decide +kernel)
def s11101110110 := child s1110111011 true
def s11101110111 := child s1110111011 false
set_option maxHeartbeats 0 in
theorem ts11101110110 : val s11101110110 = 2 := certify s11101110110 (by decide +kernel)
def s111011101110 := child s11101110111 true
def s111011101111 := child s11101110111 false
set_option maxHeartbeats 0 in
theorem ts111011101110 : val s111011101110 = 1 := certify s111011101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111011101111 : val s111011101111 = 2 := certify s111011101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11101110111 : val s11101110111 = 3 := combine (s := s11101110111) (by decide +kernel) ts111011101110 ts111011101111
set_option maxHeartbeats 0 in
theorem ts1110111011 : val s1110111011 = 5 := combine (s := s1110111011) (by decide +kernel) ts11101110110 ts11101110111
set_option maxHeartbeats 0 in
theorem ts111011101 : val s111011101 = 11 := combine (s := s111011101) (by decide +kernel) ts1110111010 ts1110111011
set_option maxHeartbeats 0 in
theorem ts11101110 : val s11101110 = 17 := combine (s := s11101110) (by decide +kernel) ts111011100 ts111011101
def s111011110 := child s11101111 true
def s111011111 := child s11101111 false
def s1110111100 := child s111011110 true
def s1110111101 := child s111011110 false
set_option maxHeartbeats 0 in
theorem ts1110111100 : val s1110111100 = 0 := certify s1110111100 (by decide +kernel)
def s11101111010 := child s1110111101 true
def s11101111011 := child s1110111101 false
set_option maxHeartbeats 0 in
theorem ts11101111010 : val s11101111010 = 0 := certify s11101111010 (by decide +kernel)
def s111011110110 := child s11101111011 true
def s111011110111 := child s11101111011 false
set_option maxHeartbeats 0 in
theorem ts111011110110 : val s111011110110 = 0 := certify s111011110110 (by decide +kernel)
def s1110111101110 := child s111011110111 true
def s1110111101111 := child s111011110111 false
set_option maxHeartbeats 0 in
theorem ts1110111101110 : val s1110111101110 = 0 := certify s1110111101110 (by decide +kernel)
def s11101111011110 := child s1110111101111 true
def s11101111011111 := child s1110111101111 false
set_option maxHeartbeats 0 in
theorem ts11101111011110 : val s11101111011110 = 15 := certify s11101111011110 (by decide +kernel)
def s111011110111110 := child s11101111011111 true
def s111011110111111 := child s11101111011111 false
set_option maxHeartbeats 0 in
theorem ts111011110111110 : val s111011110111110 = 9 := certify s111011110111110 (by decide +kernel)
def s1110111101111110 := child s111011110111111 true
def s1110111101111111 := child s111011110111111 false
set_option maxHeartbeats 0 in
theorem ts1110111101111110 : val s1110111101111110 = 9 := certify s1110111101111110 (by decide +kernel)
def s11101111011111110 := child s1110111101111111 true
def s11101111011111111 := child s1110111101111111 false
set_option maxHeartbeats 0 in
theorem ts11101111011111110 : val s11101111011111110 = 3 := certify s11101111011111110 (by decide +kernel)
def s111011110111111110 := child s11101111011111111 true
def s111011110111111111 := child s11101111011111111 false
set_option maxHeartbeats 0 in
theorem ts111011110111111110 : val s111011110111111110 = 3 := certify s111011110111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111011110111111111 : val s111011110111111111 = 6 := certify s111011110111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11101111011111111 : val s11101111011111111 = 9 := combine (s := s11101111011111111) (by decide +kernel) ts111011110111111110 ts111011110111111111
set_option maxHeartbeats 0 in
theorem ts1110111101111111 : val s1110111101111111 = 12 := combine (s := s1110111101111111) (by decide +kernel) ts11101111011111110 ts11101111011111111
set_option maxHeartbeats 0 in
theorem ts111011110111111 : val s111011110111111 = 21 := combine (s := s111011110111111) (by decide +kernel) ts1110111101111110 ts1110111101111111
set_option maxHeartbeats 0 in
theorem ts11101111011111 : val s11101111011111 = 30 := combine (s := s11101111011111) (by decide +kernel) ts111011110111110 ts111011110111111
set_option maxHeartbeats 0 in
theorem ts1110111101111 : val s1110111101111 = 45 := combine (s := s1110111101111) (by decide +kernel) ts11101111011110 ts11101111011111
set_option maxHeartbeats 0 in
theorem ts111011110111 : val s111011110111 = 45 := combine (s := s111011110111) (by decide +kernel) ts1110111101110 ts1110111101111
set_option maxHeartbeats 0 in
theorem ts11101111011 : val s11101111011 = 45 := combine (s := s11101111011) (by decide +kernel) ts111011110110 ts111011110111
set_option maxHeartbeats 0 in
theorem ts1110111101 : val s1110111101 = 45 := combine (s := s1110111101) (by decide +kernel) ts11101111010 ts11101111011
set_option maxHeartbeats 0 in
theorem ts111011110 : val s111011110 = 45 := combine (s := s111011110) (by decide +kernel) ts1110111100 ts1110111101
def s1110111110 := child s111011111 true
def s1110111111 := child s111011111 false
def s11101111100 := child s1110111110 true
def s11101111101 := child s1110111110 false
set_option maxHeartbeats 0 in
theorem ts11101111100 : val s11101111100 = 9 := certify s11101111100 (by decide +kernel)
def s111011111010 := child s11101111101 true
def s111011111011 := child s11101111101 false
set_option maxHeartbeats 0 in
theorem ts111011111010 : val s111011111010 = 0 := certify s111011111010 (by decide +kernel)
def s1110111110110 := child s111011111011 true
def s1110111110111 := child s111011111011 false
set_option maxHeartbeats 0 in
theorem ts1110111110110 : val s1110111110110 = 0 := certify s1110111110110 (by decide +kernel)
def s11101111101110 := child s1110111110111 true
def s11101111101111 := child s1110111110111 false
set_option maxHeartbeats 0 in
theorem ts11101111101110 : val s11101111101110 = 0 := certify s11101111101110 (by decide +kernel)
def s111011111011110 := child s11101111101111 true
def s111011111011111 := child s11101111101111 false
set_option maxHeartbeats 0 in
theorem ts111011111011110 : val s111011111011110 = 9 := certify s111011111011110 (by decide +kernel)
def s1110111110111110 := child s111011111011111 true
def s1110111110111111 := child s111011111011111 false
set_option maxHeartbeats 0 in
theorem ts1110111110111110 : val s1110111110111110 = 4 := certify s1110111110111110 (by decide +kernel)
def s11101111101111110 := child s1110111110111111 true
def s11101111101111111 := child s1110111110111111 false
set_option maxHeartbeats 0 in
theorem ts11101111101111110 : val s11101111101111110 = 2 := certify s11101111101111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11101111101111111 : val s11101111101111111 = 2 := certify s11101111101111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1110111110111111 : val s1110111110111111 = 4 := combine (s := s1110111110111111) (by decide +kernel) ts11101111101111110 ts11101111101111111
set_option maxHeartbeats 0 in
theorem ts111011111011111 : val s111011111011111 = 8 := combine (s := s111011111011111) (by decide +kernel) ts1110111110111110 ts1110111110111111
set_option maxHeartbeats 0 in
theorem ts11101111101111 : val s11101111101111 = 17 := combine (s := s11101111101111) (by decide +kernel) ts111011111011110 ts111011111011111
set_option maxHeartbeats 0 in
theorem ts1110111110111 : val s1110111110111 = 17 := combine (s := s1110111110111) (by decide +kernel) ts11101111101110 ts11101111101111
set_option maxHeartbeats 0 in
theorem ts111011111011 : val s111011111011 = 17 := combine (s := s111011111011) (by decide +kernel) ts1110111110110 ts1110111110111
set_option maxHeartbeats 0 in
theorem ts11101111101 : val s11101111101 = 17 := combine (s := s11101111101) (by decide +kernel) ts111011111010 ts111011111011
set_option maxHeartbeats 0 in
theorem ts1110111110 : val s1110111110 = 26 := combine (s := s1110111110) (by decide +kernel) ts11101111100 ts11101111101
def s11101111110 := child s1110111111 true
def s11101111111 := child s1110111111 false
def s111011111100 := child s11101111110 true
def s111011111101 := child s11101111110 false
set_option maxHeartbeats 0 in
theorem ts111011111100 : val s111011111100 = 0 := certify s111011111100 (by decide +kernel)
def s1110111111010 := child s111011111101 true
def s1110111111011 := child s111011111101 false
set_option maxHeartbeats 0 in
theorem ts1110111111010 : val s1110111111010 = 0 := certify s1110111111010 (by decide +kernel)
def s11101111110110 := child s1110111111011 true
def s11101111110111 := child s1110111111011 false
set_option maxHeartbeats 0 in
theorem ts11101111110110 : val s11101111110110 = 9 := certify s11101111110110 (by decide +kernel)
def s111011111101110 := child s11101111110111 true
def s111011111101111 := child s11101111110111 false
set_option maxHeartbeats 0 in
theorem ts111011111101110 : val s111011111101110 = 0 := certify s111011111101110 (by decide +kernel)
def s1110111111011110 := child s111011111101111 true
def s1110111111011111 := child s111011111101111 false
set_option maxHeartbeats 0 in
theorem ts1110111111011110 : val s1110111111011110 = 4 := certify s1110111111011110 (by decide +kernel)
def s11101111110111110 := child s1110111111011111 true
def s11101111110111111 := child s1110111111011111 false
set_option maxHeartbeats 0 in
theorem ts11101111110111110 : val s11101111110111110 = 2 := certify s11101111110111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11101111110111111 : val s11101111110111111 = 2 := certify s11101111110111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1110111111011111 : val s1110111111011111 = 4 := combine (s := s1110111111011111) (by decide +kernel) ts11101111110111110 ts11101111110111111
set_option maxHeartbeats 0 in
theorem ts111011111101111 : val s111011111101111 = 8 := combine (s := s111011111101111) (by decide +kernel) ts1110111111011110 ts1110111111011111
set_option maxHeartbeats 0 in
theorem ts11101111110111 : val s11101111110111 = 8 := combine (s := s11101111110111) (by decide +kernel) ts111011111101110 ts111011111101111
set_option maxHeartbeats 0 in
theorem ts1110111111011 : val s1110111111011 = 17 := combine (s := s1110111111011) (by decide +kernel) ts11101111110110 ts11101111110111
set_option maxHeartbeats 0 in
theorem ts111011111101 : val s111011111101 = 17 := combine (s := s111011111101) (by decide +kernel) ts1110111111010 ts1110111111011
set_option maxHeartbeats 0 in
theorem ts11101111110 : val s11101111110 = 17 := combine (s := s11101111110) (by decide +kernel) ts111011111100 ts111011111101
def s111011111110 := child s11101111111 true
def s111011111111 := child s11101111111 false
def s1110111111100 := child s111011111110 true
def s1110111111101 := child s111011111110 false
set_option maxHeartbeats 0 in
theorem ts1110111111100 : val s1110111111100 = 0 := certify s1110111111100 (by decide +kernel)
def s11101111111010 := child s1110111111101 true
def s11101111111011 := child s1110111111101 false
set_option maxHeartbeats 0 in
theorem ts11101111111010 : val s11101111111010 = 0 := certify s11101111111010 (by decide +kernel)
def s111011111110110 := child s11101111111011 true
def s111011111110111 := child s11101111111011 false
set_option maxHeartbeats 0 in
theorem ts111011111110110 : val s111011111110110 = 0 := certify s111011111110110 (by decide +kernel)
def s1110111111101110 := child s111011111110111 true
def s1110111111101111 := child s111011111110111 false
set_option maxHeartbeats 0 in
theorem ts1110111111101110 : val s1110111111101110 = 0 := certify s1110111111101110 (by decide +kernel)
def s11101111111011110 := child s1110111111101111 true
def s11101111111011111 := child s1110111111101111 false
set_option maxHeartbeats 0 in
theorem ts11101111111011110 : val s11101111111011110 = 1 := certify s11101111111011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11101111111011111 : val s11101111111011111 = 1 := certify s11101111111011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1110111111101111 : val s1110111111101111 = 2 := combine (s := s1110111111101111) (by decide +kernel) ts11101111111011110 ts11101111111011111
set_option maxHeartbeats 0 in
theorem ts111011111110111 : val s111011111110111 = 2 := combine (s := s111011111110111) (by decide +kernel) ts1110111111101110 ts1110111111101111
set_option maxHeartbeats 0 in
theorem ts11101111111011 : val s11101111111011 = 2 := combine (s := s11101111111011) (by decide +kernel) ts111011111110110 ts111011111110111
set_option maxHeartbeats 0 in
theorem ts1110111111101 : val s1110111111101 = 2 := combine (s := s1110111111101) (by decide +kernel) ts11101111111010 ts11101111111011
set_option maxHeartbeats 0 in
theorem ts111011111110 : val s111011111110 = 2 := combine (s := s111011111110) (by decide +kernel) ts1110111111100 ts1110111111101
def s1110111111110 := child s111011111111 true
def s1110111111111 := child s111011111111 false
def s11101111111100 := child s1110111111110 true
def s11101111111101 := child s1110111111110 false
set_option maxHeartbeats 0 in
theorem ts11101111111100 : val s11101111111100 = 0 := certify s11101111111100 (by decide +kernel)
def s111011111111010 := child s11101111111101 true
def s111011111111011 := child s11101111111101 false
set_option maxHeartbeats 0 in
theorem ts111011111111010 : val s111011111111010 = 0 := certify s111011111111010 (by decide +kernel)
def s1110111111110110 := child s111011111111011 true
def s1110111111110111 := child s111011111111011 false
set_option maxHeartbeats 0 in
theorem ts1110111111110110 : val s1110111111110110 = 0 := certify s1110111111110110 (by decide +kernel)
def s11101111111101110 := child s1110111111110111 true
def s11101111111101111 := child s1110111111110111 false
set_option maxHeartbeats 0 in
theorem ts11101111111101110 : val s11101111111101110 = 12 := certify s11101111111101110 (by decide +kernel)
def s111011111111011110 := child s11101111111101111 true
def s111011111111011111 := child s11101111111101111 false
set_option maxHeartbeats 0 in
theorem ts111011111111011110 : val s111011111111011110 = 6 := certify s111011111111011110 (by decide +kernel)
def s1110111111110111110 := child s111011111111011111 true
def s1110111111110111111 := child s111011111111011111 false
set_option maxHeartbeats 0 in
theorem ts1110111111110111110 : val s1110111111110111110 = 4 := certify s1110111111110111110 (by decide +kernel)
def s11101111111101111110 := child s1110111111110111111 true
def s11101111111101111111 := child s1110111111110111111 false
set_option maxHeartbeats 0 in
theorem ts11101111111101111110 : val s11101111111101111110 = 0 := certify s11101111111101111110 (by decide +kernel)
def s111011111111011111110 := child s11101111111101111111 true
def s111011111111011111111 := child s11101111111101111111 false
set_option maxHeartbeats 0 in
theorem ts111011111111011111110 : val s111011111111011111110 = 6 := certify s111011111111011111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111011111111011111111 : val s111011111111011111111 = 12 := certify s111011111111011111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11101111111101111111 : val s11101111111101111111 = 18 := combine (s := s11101111111101111111) (by decide +kernel) ts111011111111011111110 ts111011111111011111111
set_option maxHeartbeats 0 in
theorem ts1110111111110111111 : val s1110111111110111111 = 18 := combine (s := s1110111111110111111) (by decide +kernel) ts11101111111101111110 ts11101111111101111111
set_option maxHeartbeats 0 in
theorem ts111011111111011111 : val s111011111111011111 = 22 := combine (s := s111011111111011111) (by decide +kernel) ts1110111111110111110 ts1110111111110111111
set_option maxHeartbeats 0 in
theorem ts11101111111101111 : val s11101111111101111 = 28 := combine (s := s11101111111101111) (by decide +kernel) ts111011111111011110 ts111011111111011111
set_option maxHeartbeats 0 in
theorem ts1110111111110111 : val s1110111111110111 = 40 := combine (s := s1110111111110111) (by decide +kernel) ts11101111111101110 ts11101111111101111
set_option maxHeartbeats 0 in
theorem ts111011111111011 : val s111011111111011 = 40 := combine (s := s111011111111011) (by decide +kernel) ts1110111111110110 ts1110111111110111
set_option maxHeartbeats 0 in
theorem ts11101111111101 : val s11101111111101 = 40 := combine (s := s11101111111101) (by decide +kernel) ts111011111111010 ts111011111111011
set_option maxHeartbeats 0 in
theorem ts1110111111110 : val s1110111111110 = 40 := combine (s := s1110111111110) (by decide +kernel) ts11101111111100 ts11101111111101
def s11101111111110 := child s1110111111111 true
def s11101111111111 := child s1110111111111 false
def s111011111111100 := child s11101111111110 true
def s111011111111101 := child s11101111111110 false
set_option maxHeartbeats 0 in
theorem ts111011111111100 : val s111011111111100 = 9 := certify s111011111111100 (by decide +kernel)
def s1110111111111010 := child s111011111111101 true
def s1110111111111011 := child s111011111111101 false
set_option maxHeartbeats 0 in
theorem ts1110111111111010 : val s1110111111111010 = 0 := certify s1110111111111010 (by decide +kernel)
def s11101111111110110 := child s1110111111111011 true
def s11101111111110111 := child s1110111111111011 false
set_option maxHeartbeats 0 in
theorem ts11101111111110110 : val s11101111111110110 = 3 := certify s11101111111110110 (by decide +kernel)
def s111011111111101110 := child s11101111111110111 true
def s111011111111101111 := child s11101111111110111 false
set_option maxHeartbeats 0 in
theorem ts111011111111101110 : val s111011111111101110 = 3 := certify s111011111111101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111011111111101111 : val s111011111111101111 = 6 := certify s111011111111101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11101111111110111 : val s11101111111110111 = 9 := combine (s := s11101111111110111) (by decide +kernel) ts111011111111101110 ts111011111111101111
set_option maxHeartbeats 0 in
theorem ts1110111111111011 : val s1110111111111011 = 12 := combine (s := s1110111111111011) (by decide +kernel) ts11101111111110110 ts11101111111110111
set_option maxHeartbeats 0 in
theorem ts111011111111101 : val s111011111111101 = 12 := combine (s := s111011111111101) (by decide +kernel) ts1110111111111010 ts1110111111111011
set_option maxHeartbeats 0 in
theorem ts11101111111110 : val s11101111111110 = 21 := combine (s := s11101111111110) (by decide +kernel) ts111011111111100 ts111011111111101
def s111011111111110 := child s11101111111111 true
def s111011111111111 := child s11101111111111 false
def s1110111111111100 := child s111011111111110 true
def s1110111111111101 := child s111011111111110 false
set_option maxHeartbeats 0 in
theorem ts1110111111111100 : val s1110111111111100 = 0 := certify s1110111111111100 (by decide +kernel)
def s11101111111111010 := child s1110111111111101 true
def s11101111111111011 := child s1110111111111101 false
set_option maxHeartbeats 0 in
theorem ts11101111111111010 : val s11101111111111010 = 3 := certify s11101111111111010 (by decide +kernel)
def s111011111111110110 := child s11101111111111011 true
def s111011111111110111 := child s11101111111111011 false
set_option maxHeartbeats 0 in
theorem ts111011111111110110 : val s111011111111110110 = 0 := certify s111011111111110110 (by decide +kernel)
def s1110111111111101110 := child s111011111111110111 true
def s1110111111111101111 := child s111011111111110111 false
set_option maxHeartbeats 0 in
theorem ts1110111111111101110 : val s1110111111111101110 = 3 := certify s1110111111111101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1110111111111101111 : val s1110111111111101111 = 6 := certify s1110111111111101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111011111111110111 : val s111011111111110111 = 9 := combine (s := s111011111111110111) (by decide +kernel) ts1110111111111101110 ts1110111111111101111
set_option maxHeartbeats 0 in
theorem ts11101111111111011 : val s11101111111111011 = 9 := combine (s := s11101111111111011) (by decide +kernel) ts111011111111110110 ts111011111111110111
set_option maxHeartbeats 0 in
theorem ts1110111111111101 : val s1110111111111101 = 12 := combine (s := s1110111111111101) (by decide +kernel) ts11101111111111010 ts11101111111111011
set_option maxHeartbeats 0 in
theorem ts111011111111110 : val s111011111111110 = 12 := combine (s := s111011111111110) (by decide +kernel) ts1110111111111100 ts1110111111111101
def s1110111111111110 := child s111011111111111 true
def s1110111111111111 := child s111011111111111 false
def s11101111111111100 := child s1110111111111110 true
def s11101111111111101 := child s1110111111111110 false
set_option maxHeartbeats 0 in
theorem ts11101111111111100 : val s11101111111111100 = 0 := certify s11101111111111100 (by decide +kernel)
def s111011111111111010 := child s11101111111111101 true
def s111011111111111011 := child s11101111111111101 false
set_option maxHeartbeats 0 in
theorem ts111011111111111010 : val s111011111111111010 = 0 := certify s111011111111111010 (by decide +kernel)
def s1110111111111110110 := child s111011111111111011 true
def s1110111111111110111 := child s111011111111111011 false
set_option maxHeartbeats 0 in
theorem ts1110111111111110110 : val s1110111111111110110 = 0 := certify s1110111111111110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1110111111111110111 : val s1110111111111110111 = 4 := certify s1110111111111110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111011111111111011 : val s111011111111111011 = 4 := combine (s := s111011111111111011) (by decide +kernel) ts1110111111111110110 ts1110111111111110111
set_option maxHeartbeats 0 in
theorem ts11101111111111101 : val s11101111111111101 = 4 := combine (s := s11101111111111101) (by decide +kernel) ts111011111111111010 ts111011111111111011
set_option maxHeartbeats 0 in
theorem ts1110111111111110 : val s1110111111111110 = 4 := combine (s := s1110111111111110) (by decide +kernel) ts11101111111111100 ts11101111111111101
def s11101111111111110 := child s1110111111111111 true
def s11101111111111111 := child s1110111111111111 false
set_option maxHeartbeats 0 in
theorem ts11101111111111110 : val s11101111111111110 = 5 := certify s11101111111111110 (by decide +kernel)
def s111011111111111110 := child s11101111111111111 true
def s111011111111111111 := child s11101111111111111 false
set_option maxHeartbeats 0 in
theorem ts111011111111111110 : val s111011111111111110 = 2 := certify s111011111111111110 (by decide +kernel)
def s1110111111111111110 := child s111011111111111111 true
def s1110111111111111111 := child s111011111111111111 false
set_option maxHeartbeats 0 in
theorem ts1110111111111111110 : val s1110111111111111110 = 1 := certify s1110111111111111110 (by decide +kernel)
def s11101111111111111110 := child s1110111111111111111 true
def s11101111111111111111 := child s1110111111111111111 false
set_option maxHeartbeats 0 in
theorem ts11101111111111111110 : val s11101111111111111110 = 0 := certify s11101111111111111110 (by decide +kernel)
def s111011111111111111110 := child s11101111111111111111 true
def s111011111111111111111 := child s11101111111111111111 false
set_option maxHeartbeats 0 in
theorem ts111011111111111111110 : val s111011111111111111110 = 2 := certify s111011111111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111011111111111111111 : val s111011111111111111111 = 1 := certify s111011111111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11101111111111111111 : val s11101111111111111111 = 3 := combine (s := s11101111111111111111) (by decide +kernel) ts111011111111111111110 ts111011111111111111111
set_option maxHeartbeats 0 in
theorem ts1110111111111111111 : val s1110111111111111111 = 3 := combine (s := s1110111111111111111) (by decide +kernel) ts11101111111111111110 ts11101111111111111111
set_option maxHeartbeats 0 in
theorem ts111011111111111111 : val s111011111111111111 = 4 := combine (s := s111011111111111111) (by decide +kernel) ts1110111111111111110 ts1110111111111111111
set_option maxHeartbeats 0 in
theorem ts11101111111111111 : val s11101111111111111 = 6 := combine (s := s11101111111111111) (by decide +kernel) ts111011111111111110 ts111011111111111111
set_option maxHeartbeats 0 in
theorem ts1110111111111111 : val s1110111111111111 = 11 := combine (s := s1110111111111111) (by decide +kernel) ts11101111111111110 ts11101111111111111
set_option maxHeartbeats 0 in
theorem ts111011111111111 : val s111011111111111 = 15 := combine (s := s111011111111111) (by decide +kernel) ts1110111111111110 ts1110111111111111
set_option maxHeartbeats 0 in
theorem ts11101111111111 : val s11101111111111 = 27 := combine (s := s11101111111111) (by decide +kernel) ts111011111111110 ts111011111111111
set_option maxHeartbeats 0 in
theorem ts1110111111111 : val s1110111111111 = 48 := combine (s := s1110111111111) (by decide +kernel) ts11101111111110 ts11101111111111
set_option maxHeartbeats 0 in
theorem ts111011111111 : val s111011111111 = 88 := combine (s := s111011111111) (by decide +kernel) ts1110111111110 ts1110111111111
set_option maxHeartbeats 0 in
theorem ts11101111111 : val s11101111111 = 90 := combine (s := s11101111111) (by decide +kernel) ts111011111110 ts111011111111
set_option maxHeartbeats 0 in
theorem ts1110111111 : val s1110111111 = 107 := combine (s := s1110111111) (by decide +kernel) ts11101111110 ts11101111111
set_option maxHeartbeats 0 in
theorem ts111011111 : val s111011111 = 133 := combine (s := s111011111) (by decide +kernel) ts1110111110 ts1110111111
set_option maxHeartbeats 0 in
theorem ts11101111 : val s11101111 = 178 := combine (s := s11101111) (by decide +kernel) ts111011110 ts111011111
set_option maxHeartbeats 0 in
theorem ts1110111 : val s1110111 = 195 := combine (s := s1110111) (by decide +kernel) ts11101110 ts11101111
set_option maxHeartbeats 0 in
theorem ts111011 : val s111011 = 247 := combine (s := s111011) (by decide +kernel) ts1110110 ts1110111
set_option maxHeartbeats 0 in
theorem ts11101 : val s11101 = 323 := combine (s := s11101) (by decide +kernel) ts111010 ts111011
set_option maxHeartbeats 0 in
theorem ts1110 : val s1110 = 431 := combine (s := s1110) (by decide +kernel) ts11100 ts11101
def s11110 := child s1111 true
def s11111 := child s1111 false
def s111100 := child s11110 true
def s111101 := child s11110 false
def s1111000 := child s111100 true
def s1111001 := child s111100 false
set_option maxHeartbeats 0 in
theorem ts1111000 : val s1111000 = 6 := certify s1111000 (by decide +kernel)
def s11110010 := child s1111001 true
def s11110011 := child s1111001 false
set_option maxHeartbeats 0 in
theorem ts11110010 : val s11110010 = 0 := certify s11110010 (by decide +kernel)
def s111100110 := child s11110011 true
def s111100111 := child s11110011 false
set_option maxHeartbeats 0 in
theorem ts111100110 : val s111100110 = 6 := certify s111100110 (by decide +kernel)
def s1111001110 := child s111100111 true
def s1111001111 := child s111100111 false
set_option maxHeartbeats 0 in
theorem ts1111001110 : val s1111001110 = 0 := certify s1111001110 (by decide +kernel)
def s11110011110 := child s1111001111 true
def s11110011111 := child s1111001111 false
set_option maxHeartbeats 0 in
theorem ts11110011110 : val s11110011110 = 6 := certify s11110011110 (by decide +kernel)
def s111100111110 := child s11110011111 true
def s111100111111 := child s11110011111 false
set_option maxHeartbeats 0 in
theorem ts111100111110 : val s111100111110 = 0 := certify s111100111110 (by decide +kernel)
def s1111001111110 := child s111100111111 true
def s1111001111111 := child s111100111111 false
set_option maxHeartbeats 0 in
theorem ts1111001111110 : val s1111001111110 = 1 := certify s1111001111110 (by decide +kernel)
def s11110011111110 := child s1111001111111 true
def s11110011111111 := child s1111001111111 false
set_option maxHeartbeats 0 in
theorem ts11110011111110 : val s11110011111110 = 0 := certify s11110011111110 (by decide +kernel)
def s111100111111110 := child s11110011111111 true
def s111100111111111 := child s11110011111111 false
set_option maxHeartbeats 0 in
theorem ts111100111111110 : val s111100111111110 = 2 := certify s111100111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111100111111111 : val s111100111111111 = 2 := certify s111100111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11110011111111 : val s11110011111111 = 4 := combine (s := s11110011111111) (by decide +kernel) ts111100111111110 ts111100111111111
set_option maxHeartbeats 0 in
theorem ts1111001111111 : val s1111001111111 = 4 := combine (s := s1111001111111) (by decide +kernel) ts11110011111110 ts11110011111111
set_option maxHeartbeats 0 in
theorem ts111100111111 : val s111100111111 = 5 := combine (s := s111100111111) (by decide +kernel) ts1111001111110 ts1111001111111
set_option maxHeartbeats 0 in
theorem ts11110011111 : val s11110011111 = 5 := combine (s := s11110011111) (by decide +kernel) ts111100111110 ts111100111111
set_option maxHeartbeats 0 in
theorem ts1111001111 : val s1111001111 = 11 := combine (s := s1111001111) (by decide +kernel) ts11110011110 ts11110011111
set_option maxHeartbeats 0 in
theorem ts111100111 : val s111100111 = 11 := combine (s := s111100111) (by decide +kernel) ts1111001110 ts1111001111
set_option maxHeartbeats 0 in
theorem ts11110011 : val s11110011 = 17 := combine (s := s11110011) (by decide +kernel) ts111100110 ts111100111
set_option maxHeartbeats 0 in
theorem ts1111001 : val s1111001 = 17 := combine (s := s1111001) (by decide +kernel) ts11110010 ts11110011
set_option maxHeartbeats 0 in
theorem ts111100 : val s111100 = 23 := combine (s := s111100) (by decide +kernel) ts1111000 ts1111001
def s1111010 := child s111101 true
def s1111011 := child s111101 false
def s11110100 := child s1111010 true
def s11110101 := child s1111010 false
set_option maxHeartbeats 0 in
theorem ts11110100 : val s11110100 = 0 := certify s11110100 (by decide +kernel)
def s111101010 := child s11110101 true
def s111101011 := child s11110101 false
set_option maxHeartbeats 0 in
theorem ts111101010 : val s111101010 = 6 := certify s111101010 (by decide +kernel)
def s1111010110 := child s111101011 true
def s1111010111 := child s111101011 false
set_option maxHeartbeats 0 in
theorem ts1111010110 : val s1111010110 = 6 := certify s1111010110 (by decide +kernel)
def s11110101110 := child s1111010111 true
def s11110101111 := child s1111010111 false
set_option maxHeartbeats 0 in
theorem ts11110101110 : val s11110101110 = 0 := certify s11110101110 (by decide +kernel)
def s111101011110 := child s11110101111 true
def s111101011111 := child s11110101111 false
set_option maxHeartbeats 0 in
theorem ts111101011110 : val s111101011110 = 0 := certify s111101011110 (by decide +kernel)
def s1111010111110 := child s111101011111 true
def s1111010111111 := child s111101011111 false
set_option maxHeartbeats 0 in
theorem ts1111010111110 : val s1111010111110 = 1 := certify s1111010111110 (by decide +kernel)
def s11110101111110 := child s1111010111111 true
def s11110101111111 := child s1111010111111 false
set_option maxHeartbeats 0 in
theorem ts11110101111110 : val s11110101111110 = 2 := certify s11110101111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11110101111111 : val s11110101111111 = 2 := certify s11110101111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111010111111 : val s1111010111111 = 4 := combine (s := s1111010111111) (by decide +kernel) ts11110101111110 ts11110101111111
set_option maxHeartbeats 0 in
theorem ts111101011111 : val s111101011111 = 5 := combine (s := s111101011111) (by decide +kernel) ts1111010111110 ts1111010111111
set_option maxHeartbeats 0 in
theorem ts11110101111 : val s11110101111 = 5 := combine (s := s11110101111) (by decide +kernel) ts111101011110 ts111101011111
set_option maxHeartbeats 0 in
theorem ts1111010111 : val s1111010111 = 5 := combine (s := s1111010111) (by decide +kernel) ts11110101110 ts11110101111
set_option maxHeartbeats 0 in
theorem ts111101011 : val s111101011 = 11 := combine (s := s111101011) (by decide +kernel) ts1111010110 ts1111010111
set_option maxHeartbeats 0 in
theorem ts11110101 : val s11110101 = 17 := combine (s := s11110101) (by decide +kernel) ts111101010 ts111101011
set_option maxHeartbeats 0 in
theorem ts1111010 : val s1111010 = 17 := combine (s := s1111010) (by decide +kernel) ts11110100 ts11110101
def s11110110 := child s1111011 true
def s11110111 := child s1111011 false
def s111101100 := child s11110110 true
def s111101101 := child s11110110 false
set_option maxHeartbeats 0 in
theorem ts111101100 : val s111101100 = 8 := certify s111101100 (by decide +kernel)
def s1111011010 := child s111101101 true
def s1111011011 := child s111101101 false
set_option maxHeartbeats 0 in
theorem ts1111011010 : val s1111011010 = 15 := certify s1111011010 (by decide +kernel)
def s11110110110 := child s1111011011 true
def s11110110111 := child s1111011011 false
set_option maxHeartbeats 0 in
theorem ts11110110110 : val s11110110110 = 15 := certify s11110110110 (by decide +kernel)
def s111101101110 := child s11110110111 true
def s111101101111 := child s11110110111 false
set_option maxHeartbeats 0 in
theorem ts111101101110 : val s111101101110 = 0 := certify s111101101110 (by decide +kernel)
def s1111011011110 := child s111101101111 true
def s1111011011111 := child s111101101111 false
set_option maxHeartbeats 0 in
theorem ts1111011011110 : val s1111011011110 = 2 := certify s1111011011110 (by decide +kernel)
def s11110110111110 := child s1111011011111 true
def s11110110111111 := child s1111011011111 false
set_option maxHeartbeats 0 in
theorem ts11110110111110 : val s11110110111110 = 4 := certify s11110110111110 (by decide +kernel)
def s111101101111110 := child s11110110111111 true
def s111101101111111 := child s11110110111111 false
set_option maxHeartbeats 0 in
theorem ts111101101111110 : val s111101101111110 = 4 := certify s111101101111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111101101111111 : val s111101101111111 = 4 := certify s111101101111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11110110111111 : val s11110110111111 = 8 := combine (s := s11110110111111) (by decide +kernel) ts111101101111110 ts111101101111111
set_option maxHeartbeats 0 in
theorem ts1111011011111 : val s1111011011111 = 12 := combine (s := s1111011011111) (by decide +kernel) ts11110110111110 ts11110110111111
set_option maxHeartbeats 0 in
theorem ts111101101111 : val s111101101111 = 14 := combine (s := s111101101111) (by decide +kernel) ts1111011011110 ts1111011011111
set_option maxHeartbeats 0 in
theorem ts11110110111 : val s11110110111 = 14 := combine (s := s11110110111) (by decide +kernel) ts111101101110 ts111101101111
set_option maxHeartbeats 0 in
theorem ts1111011011 : val s1111011011 = 29 := combine (s := s1111011011) (by decide +kernel) ts11110110110 ts11110110111
set_option maxHeartbeats 0 in
theorem ts111101101 : val s111101101 = 44 := combine (s := s111101101) (by decide +kernel) ts1111011010 ts1111011011
set_option maxHeartbeats 0 in
theorem ts11110110 : val s11110110 = 52 := combine (s := s11110110) (by decide +kernel) ts111101100 ts111101101
def s111101110 := child s11110111 true
def s111101111 := child s11110111 false
def s1111011100 := child s111101110 true
def s1111011101 := child s111101110 false
set_option maxHeartbeats 0 in
theorem ts1111011100 : val s1111011100 = 0 := certify s1111011100 (by decide +kernel)
def s11110111010 := child s1111011101 true
def s11110111011 := child s1111011101 false
set_option maxHeartbeats 0 in
theorem ts11110111010 : val s11110111010 = 0 := certify s11110111010 (by decide +kernel)
def s111101110110 := child s11110111011 true
def s111101110111 := child s11110111011 false
set_option maxHeartbeats 0 in
theorem ts111101110110 : val s111101110110 = 0 := certify s111101110110 (by decide +kernel)
def s1111011101110 := child s111101110111 true
def s1111011101111 := child s111101110111 false
set_option maxHeartbeats 0 in
theorem ts1111011101110 : val s1111011101110 = 0 := certify s1111011101110 (by decide +kernel)
def s11110111011110 := child s1111011101111 true
def s11110111011111 := child s1111011101111 false
set_option maxHeartbeats 0 in
theorem ts11110111011110 : val s11110111011110 = 9 := certify s11110111011110 (by decide +kernel)
def s111101110111110 := child s11110111011111 true
def s111101110111111 := child s11110111011111 false
set_option maxHeartbeats 0 in
theorem ts111101110111110 : val s111101110111110 = 4 := certify s111101110111110 (by decide +kernel)
def s1111011101111110 := child s111101110111111 true
def s1111011101111111 := child s111101110111111 false
set_option maxHeartbeats 0 in
theorem ts1111011101111110 : val s1111011101111110 = 9 := certify s1111011101111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111011101111111 : val s1111011101111111 = 4 := certify s1111011101111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111101110111111 : val s111101110111111 = 13 := combine (s := s111101110111111) (by decide +kernel) ts1111011101111110 ts1111011101111111
set_option maxHeartbeats 0 in
theorem ts11110111011111 : val s11110111011111 = 17 := combine (s := s11110111011111) (by decide +kernel) ts111101110111110 ts111101110111111
set_option maxHeartbeats 0 in
theorem ts1111011101111 : val s1111011101111 = 26 := combine (s := s1111011101111) (by decide +kernel) ts11110111011110 ts11110111011111
set_option maxHeartbeats 0 in
theorem ts111101110111 : val s111101110111 = 26 := combine (s := s111101110111) (by decide +kernel) ts1111011101110 ts1111011101111
set_option maxHeartbeats 0 in
theorem ts11110111011 : val s11110111011 = 26 := combine (s := s11110111011) (by decide +kernel) ts111101110110 ts111101110111
set_option maxHeartbeats 0 in
theorem ts1111011101 : val s1111011101 = 26 := combine (s := s1111011101) (by decide +kernel) ts11110111010 ts11110111011
set_option maxHeartbeats 0 in
theorem ts111101110 : val s111101110 = 26 := combine (s := s111101110) (by decide +kernel) ts1111011100 ts1111011101
def s1111011110 := child s111101111 true
def s1111011111 := child s111101111 false
def s11110111100 := child s1111011110 true
def s11110111101 := child s1111011110 false
set_option maxHeartbeats 0 in
theorem ts11110111100 : val s11110111100 = 15 := certify s11110111100 (by decide +kernel)
def s111101111010 := child s11110111101 true
def s111101111011 := child s11110111101 false
set_option maxHeartbeats 0 in
theorem ts111101111010 : val s111101111010 = 0 := certify s111101111010 (by decide +kernel)
def s1111011110110 := child s111101111011 true
def s1111011110111 := child s111101111011 false
set_option maxHeartbeats 0 in
theorem ts1111011110110 : val s1111011110110 = 0 := certify s1111011110110 (by decide +kernel)
def s11110111101110 := child s1111011110111 true
def s11110111101111 := child s1111011110111 false
set_option maxHeartbeats 0 in
theorem ts11110111101110 : val s11110111101110 = 0 := certify s11110111101110 (by decide +kernel)
def s111101111011110 := child s11110111101111 true
def s111101111011111 := child s11110111101111 false
set_option maxHeartbeats 0 in
theorem ts111101111011110 : val s111101111011110 = 9 := certify s111101111011110 (by decide +kernel)
def s1111011110111110 := child s111101111011111 true
def s1111011110111111 := child s111101111011111 false
set_option maxHeartbeats 0 in
theorem ts1111011110111110 : val s1111011110111110 = 9 := certify s1111011110111110 (by decide +kernel)
def s11110111101111110 := child s1111011110111111 true
def s11110111101111111 := child s1111011110111111 false
set_option maxHeartbeats 0 in
theorem ts11110111101111110 : val s11110111101111110 = 3 := certify s11110111101111110 (by decide +kernel)
def s111101111011111110 := child s11110111101111111 true
def s111101111011111111 := child s11110111101111111 false
set_option maxHeartbeats 0 in
theorem ts111101111011111110 : val s111101111011111110 = 3 := certify s111101111011111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111101111011111111 : val s111101111011111111 = 6 := certify s111101111011111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11110111101111111 : val s11110111101111111 = 9 := combine (s := s11110111101111111) (by decide +kernel) ts111101111011111110 ts111101111011111111
set_option maxHeartbeats 0 in
theorem ts1111011110111111 : val s1111011110111111 = 12 := combine (s := s1111011110111111) (by decide +kernel) ts11110111101111110 ts11110111101111111
set_option maxHeartbeats 0 in
theorem ts111101111011111 : val s111101111011111 = 21 := combine (s := s111101111011111) (by decide +kernel) ts1111011110111110 ts1111011110111111
set_option maxHeartbeats 0 in
theorem ts11110111101111 : val s11110111101111 = 30 := combine (s := s11110111101111) (by decide +kernel) ts111101111011110 ts111101111011111
set_option maxHeartbeats 0 in
theorem ts1111011110111 : val s1111011110111 = 30 := combine (s := s1111011110111) (by decide +kernel) ts11110111101110 ts11110111101111
set_option maxHeartbeats 0 in
theorem ts111101111011 : val s111101111011 = 30 := combine (s := s111101111011) (by decide +kernel) ts1111011110110 ts1111011110111
set_option maxHeartbeats 0 in
theorem ts11110111101 : val s11110111101 = 30 := combine (s := s11110111101) (by decide +kernel) ts111101111010 ts111101111011
set_option maxHeartbeats 0 in
theorem ts1111011110 : val s1111011110 = 45 := combine (s := s1111011110) (by decide +kernel) ts11110111100 ts11110111101
def s11110111110 := child s1111011111 true
def s11110111111 := child s1111011111 false
def s111101111100 := child s11110111110 true
def s111101111101 := child s11110111110 false
set_option maxHeartbeats 0 in
theorem ts111101111100 : val s111101111100 = 0 := certify s111101111100 (by decide +kernel)
def s1111011111010 := child s111101111101 true
def s1111011111011 := child s111101111101 false
set_option maxHeartbeats 0 in
theorem ts1111011111010 : val s1111011111010 = 0 := certify s1111011111010 (by decide +kernel)
def s11110111110110 := child s1111011111011 true
def s11110111110111 := child s1111011111011 false
set_option maxHeartbeats 0 in
theorem ts11110111110110 : val s11110111110110 = 9 := certify s11110111110110 (by decide +kernel)
def s111101111101110 := child s11110111110111 true
def s111101111101111 := child s11110111110111 false
set_option maxHeartbeats 0 in
theorem ts111101111101110 : val s111101111101110 = 0 := certify s111101111101110 (by decide +kernel)
def s1111011111011110 := child s111101111101111 true
def s1111011111011111 := child s111101111101111 false
set_option maxHeartbeats 0 in
theorem ts1111011111011110 : val s1111011111011110 = 9 := certify s1111011111011110 (by decide +kernel)
def s11110111110111110 := child s1111011111011111 true
def s11110111110111111 := child s1111011111011111 false
set_option maxHeartbeats 0 in
theorem ts11110111110111110 : val s11110111110111110 = 3 := certify s11110111110111110 (by decide +kernel)
def s111101111101111110 := child s11110111110111111 true
def s111101111101111111 := child s11110111110111111 false
set_option maxHeartbeats 0 in
theorem ts111101111101111110 : val s111101111101111110 = 3 := certify s111101111101111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111101111101111111 : val s111101111101111111 = 6 := certify s111101111101111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11110111110111111 : val s11110111110111111 = 9 := combine (s := s11110111110111111) (by decide +kernel) ts111101111101111110 ts111101111101111111
set_option maxHeartbeats 0 in
theorem ts1111011111011111 : val s1111011111011111 = 12 := combine (s := s1111011111011111) (by decide +kernel) ts11110111110111110 ts11110111110111111
set_option maxHeartbeats 0 in
theorem ts111101111101111 : val s111101111101111 = 21 := combine (s := s111101111101111) (by decide +kernel) ts1111011111011110 ts1111011111011111
set_option maxHeartbeats 0 in
theorem ts11110111110111 : val s11110111110111 = 21 := combine (s := s11110111110111) (by decide +kernel) ts111101111101110 ts111101111101111
set_option maxHeartbeats 0 in
theorem ts1111011111011 : val s1111011111011 = 30 := combine (s := s1111011111011) (by decide +kernel) ts11110111110110 ts11110111110111
set_option maxHeartbeats 0 in
theorem ts111101111101 : val s111101111101 = 30 := combine (s := s111101111101) (by decide +kernel) ts1111011111010 ts1111011111011
set_option maxHeartbeats 0 in
theorem ts11110111110 : val s11110111110 = 30 := combine (s := s11110111110) (by decide +kernel) ts111101111100 ts111101111101
def s111101111110 := child s11110111111 true
def s111101111111 := child s11110111111 false
def s1111011111100 := child s111101111110 true
def s1111011111101 := child s111101111110 false
set_option maxHeartbeats 0 in
theorem ts1111011111100 : val s1111011111100 = 0 := certify s1111011111100 (by decide +kernel)
def s11110111111010 := child s1111011111101 true
def s11110111111011 := child s1111011111101 false
set_option maxHeartbeats 0 in
theorem ts11110111111010 : val s11110111111010 = 0 := certify s11110111111010 (by decide +kernel)
def s111101111110110 := child s11110111111011 true
def s111101111110111 := child s11110111111011 false
set_option maxHeartbeats 0 in
theorem ts111101111110110 : val s111101111110110 = 0 := certify s111101111110110 (by decide +kernel)
def s1111011111101110 := child s111101111110111 true
def s1111011111101111 := child s111101111110111 false
set_option maxHeartbeats 0 in
theorem ts1111011111101110 : val s1111011111101110 = 0 := certify s1111011111101110 (by decide +kernel)
def s11110111111011110 := child s1111011111101111 true
def s11110111111011111 := child s1111011111101111 false
set_option maxHeartbeats 0 in
theorem ts11110111111011110 : val s11110111111011110 = 6 := certify s11110111111011110 (by decide +kernel)
def s111101111110111110 := child s11110111111011111 true
def s111101111110111111 := child s11110111111011111 false
set_option maxHeartbeats 0 in
theorem ts111101111110111110 : val s111101111110111110 = 12 := certify s111101111110111110 (by decide +kernel)
def s1111011111101111110 := child s111101111110111111 true
def s1111011111101111111 := child s111101111110111111 false
set_option maxHeartbeats 0 in
theorem ts1111011111101111110 : val s1111011111101111110 = 8 := certify s1111011111101111110 (by decide +kernel)
def s11110111111011111110 := child s1111011111101111111 true
def s11110111111011111111 := child s1111011111101111111 false
set_option maxHeartbeats 0 in
theorem ts11110111111011111110 : val s11110111111011111110 = 6 := certify s11110111111011111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11110111111011111111 : val s11110111111011111111 = 8 := certify s11110111111011111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111011111101111111 : val s1111011111101111111 = 14 := combine (s := s1111011111101111111) (by decide +kernel) ts11110111111011111110 ts11110111111011111111
set_option maxHeartbeats 0 in
theorem ts111101111110111111 : val s111101111110111111 = 22 := combine (s := s111101111110111111) (by decide +kernel) ts1111011111101111110 ts1111011111101111111
set_option maxHeartbeats 0 in
theorem ts11110111111011111 : val s11110111111011111 = 34 := combine (s := s11110111111011111) (by decide +kernel) ts111101111110111110 ts111101111110111111
set_option maxHeartbeats 0 in
theorem ts1111011111101111 : val s1111011111101111 = 40 := combine (s := s1111011111101111) (by decide +kernel) ts11110111111011110 ts11110111111011111
set_option maxHeartbeats 0 in
theorem ts111101111110111 : val s111101111110111 = 40 := combine (s := s111101111110111) (by decide +kernel) ts1111011111101110 ts1111011111101111
set_option maxHeartbeats 0 in
theorem ts11110111111011 : val s11110111111011 = 40 := combine (s := s11110111111011) (by decide +kernel) ts111101111110110 ts111101111110111
set_option maxHeartbeats 0 in
theorem ts1111011111101 : val s1111011111101 = 40 := combine (s := s1111011111101) (by decide +kernel) ts11110111111010 ts11110111111011
set_option maxHeartbeats 0 in
theorem ts111101111110 : val s111101111110 = 40 := combine (s := s111101111110) (by decide +kernel) ts1111011111100 ts1111011111101
def s1111011111110 := child s111101111111 true
def s1111011111111 := child s111101111111 false
def s11110111111100 := child s1111011111110 true
def s11110111111101 := child s1111011111110 false
set_option maxHeartbeats 0 in
theorem ts11110111111100 : val s11110111111100 = 0 := certify s11110111111100 (by decide +kernel)
def s111101111111010 := child s11110111111101 true
def s111101111111011 := child s11110111111101 false
set_option maxHeartbeats 0 in
theorem ts111101111111010 : val s111101111111010 = 0 := certify s111101111111010 (by decide +kernel)
def s1111011111110110 := child s111101111111011 true
def s1111011111110111 := child s111101111111011 false
set_option maxHeartbeats 0 in
theorem ts1111011111110110 : val s1111011111110110 = 0 := certify s1111011111110110 (by decide +kernel)
def s11110111111101110 := child s1111011111110111 true
def s11110111111101111 := child s1111011111110111 false
set_option maxHeartbeats 0 in
theorem ts11110111111101110 : val s11110111111101110 = 1 := certify s11110111111101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11110111111101111 : val s11110111111101111 = 1 := certify s11110111111101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111011111110111 : val s1111011111110111 = 2 := combine (s := s1111011111110111) (by decide +kernel) ts11110111111101110 ts11110111111101111
set_option maxHeartbeats 0 in
theorem ts111101111111011 : val s111101111111011 = 2 := combine (s := s111101111111011) (by decide +kernel) ts1111011111110110 ts1111011111110111
set_option maxHeartbeats 0 in
theorem ts11110111111101 : val s11110111111101 = 2 := combine (s := s11110111111101) (by decide +kernel) ts111101111111010 ts111101111111011
set_option maxHeartbeats 0 in
theorem ts1111011111110 : val s1111011111110 = 2 := combine (s := s1111011111110) (by decide +kernel) ts11110111111100 ts11110111111101
def s11110111111110 := child s1111011111111 true
def s11110111111111 := child s1111011111111 false
def s111101111111100 := child s11110111111110 true
def s111101111111101 := child s11110111111110 false
set_option maxHeartbeats 0 in
theorem ts111101111111100 : val s111101111111100 = 4 := certify s111101111111100 (by decide +kernel)
def s1111011111111010 := child s111101111111101 true
def s1111011111111011 := child s111101111111101 false
set_option maxHeartbeats 0 in
theorem ts1111011111111010 : val s1111011111111010 = 0 := certify s1111011111111010 (by decide +kernel)
def s11110111111110110 := child s1111011111111011 true
def s11110111111110111 := child s1111011111111011 false
set_option maxHeartbeats 0 in
theorem ts11110111111110110 : val s11110111111110110 = 0 := certify s11110111111110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11110111111110111 : val s11110111111110111 = 4 := certify s11110111111110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111011111111011 : val s1111011111111011 = 4 := combine (s := s1111011111111011) (by decide +kernel) ts11110111111110110 ts11110111111110111
set_option maxHeartbeats 0 in
theorem ts111101111111101 : val s111101111111101 = 4 := combine (s := s111101111111101) (by decide +kernel) ts1111011111111010 ts1111011111111011
set_option maxHeartbeats 0 in
theorem ts11110111111110 : val s11110111111110 = 8 := combine (s := s11110111111110) (by decide +kernel) ts111101111111100 ts111101111111101
def s111101111111110 := child s11110111111111 true
def s111101111111111 := child s11110111111111 false
def s1111011111111100 := child s111101111111110 true
def s1111011111111101 := child s111101111111110 false
set_option maxHeartbeats 0 in
theorem ts1111011111111100 : val s1111011111111100 = 0 := certify s1111011111111100 (by decide +kernel)
def s11110111111111010 := child s1111011111111101 true
def s11110111111111011 := child s1111011111111101 false
set_option maxHeartbeats 0 in
theorem ts11110111111111010 : val s11110111111111010 = 0 := certify s11110111111111010 (by decide +kernel)
def s111101111111110110 := child s11110111111111011 true
def s111101111111110111 := child s11110111111111011 false
set_option maxHeartbeats 0 in
theorem ts111101111111110110 : val s111101111111110110 = 0 := certify s111101111111110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111101111111110111 : val s111101111111110111 = 4 := certify s111101111111110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11110111111111011 : val s11110111111111011 = 4 := combine (s := s11110111111111011) (by decide +kernel) ts111101111111110110 ts111101111111110111
set_option maxHeartbeats 0 in
theorem ts1111011111111101 : val s1111011111111101 = 4 := combine (s := s1111011111111101) (by decide +kernel) ts11110111111111010 ts11110111111111011
set_option maxHeartbeats 0 in
theorem ts111101111111110 : val s111101111111110 = 4 := combine (s := s111101111111110) (by decide +kernel) ts1111011111111100 ts1111011111111101
def s1111011111111110 := child s111101111111111 true
def s1111011111111111 := child s111101111111111 false
def s11110111111111100 := child s1111011111111110 true
def s11110111111111101 := child s1111011111111110 false
set_option maxHeartbeats 0 in
theorem ts11110111111111100 : val s11110111111111100 = 0 := certify s11110111111111100 (by decide +kernel)
def s111101111111111010 := child s11110111111111101 true
def s111101111111111011 := child s11110111111111101 false
set_option maxHeartbeats 0 in
theorem ts111101111111111010 : val s111101111111111010 = 3 := certify s111101111111111010 (by decide +kernel)
def s1111011111111110110 := child s111101111111111011 true
def s1111011111111110111 := child s111101111111111011 false
set_option maxHeartbeats 0 in
theorem ts1111011111111110110 : val s1111011111111110110 = 2 := certify s1111011111111110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111011111111110111 : val s1111011111111110111 = 7 := certify s1111011111111110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111101111111111011 : val s111101111111111011 = 9 := combine (s := s111101111111111011) (by decide +kernel) ts1111011111111110110 ts1111011111111110111
set_option maxHeartbeats 0 in
theorem ts11110111111111101 : val s11110111111111101 = 12 := combine (s := s11110111111111101) (by decide +kernel) ts111101111111111010 ts111101111111111011
set_option maxHeartbeats 0 in
theorem ts1111011111111110 : val s1111011111111110 = 12 := combine (s := s1111011111111110) (by decide +kernel) ts11110111111111100 ts11110111111111101
def s11110111111111110 := child s1111011111111111 true
def s11110111111111111 := child s1111011111111111 false
set_option maxHeartbeats 0 in
theorem ts11110111111111110 : val s11110111111111110 = 2 := certify s11110111111111110 (by decide +kernel)
def s111101111111111110 := child s11110111111111111 true
def s111101111111111111 := child s11110111111111111 false
set_option maxHeartbeats 0 in
theorem ts111101111111111110 : val s111101111111111110 = 5 := certify s111101111111111110 (by decide +kernel)
def s1111011111111111110 := child s111101111111111111 true
def s1111011111111111111 := child s111101111111111111 false
set_option maxHeartbeats 0 in
theorem ts1111011111111111110 : val s1111011111111111110 = 2 := certify s1111011111111111110 (by decide +kernel)
def s11110111111111111110 := child s1111011111111111111 true
def s11110111111111111111 := child s1111011111111111111 false
set_option maxHeartbeats 0 in
theorem ts11110111111111111110 : val s11110111111111111110 = 2 := certify s11110111111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11110111111111111111 : val s11110111111111111111 = 0 := certify s11110111111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111011111111111111 : val s1111011111111111111 = 2 := combine (s := s1111011111111111111) (by decide +kernel) ts11110111111111111110 ts11110111111111111111
set_option maxHeartbeats 0 in
theorem ts111101111111111111 : val s111101111111111111 = 4 := combine (s := s111101111111111111) (by decide +kernel) ts1111011111111111110 ts1111011111111111111
set_option maxHeartbeats 0 in
theorem ts11110111111111111 : val s11110111111111111 = 9 := combine (s := s11110111111111111) (by decide +kernel) ts111101111111111110 ts111101111111111111
set_option maxHeartbeats 0 in
theorem ts1111011111111111 : val s1111011111111111 = 11 := combine (s := s1111011111111111) (by decide +kernel) ts11110111111111110 ts11110111111111111
set_option maxHeartbeats 0 in
theorem ts111101111111111 : val s111101111111111 = 23 := combine (s := s111101111111111) (by decide +kernel) ts1111011111111110 ts1111011111111111
set_option maxHeartbeats 0 in
theorem ts11110111111111 : val s11110111111111 = 27 := combine (s := s11110111111111) (by decide +kernel) ts111101111111110 ts111101111111111
set_option maxHeartbeats 0 in
theorem ts1111011111111 : val s1111011111111 = 35 := combine (s := s1111011111111) (by decide +kernel) ts11110111111110 ts11110111111111
set_option maxHeartbeats 0 in
theorem ts111101111111 : val s111101111111 = 37 := combine (s := s111101111111) (by decide +kernel) ts1111011111110 ts1111011111111
set_option maxHeartbeats 0 in
theorem ts11110111111 : val s11110111111 = 77 := combine (s := s11110111111) (by decide +kernel) ts111101111110 ts111101111111
set_option maxHeartbeats 0 in
theorem ts1111011111 : val s1111011111 = 107 := combine (s := s1111011111) (by decide +kernel) ts11110111110 ts11110111111
set_option maxHeartbeats 0 in
theorem ts111101111 : val s111101111 = 152 := combine (s := s111101111) (by decide +kernel) ts1111011110 ts1111011111
set_option maxHeartbeats 0 in
theorem ts11110111 : val s11110111 = 178 := combine (s := s11110111) (by decide +kernel) ts111101110 ts111101111
set_option maxHeartbeats 0 in
theorem ts1111011 : val s1111011 = 230 := combine (s := s1111011) (by decide +kernel) ts11110110 ts11110111
set_option maxHeartbeats 0 in
theorem ts111101 : val s111101 = 247 := combine (s := s111101) (by decide +kernel) ts1111010 ts1111011
set_option maxHeartbeats 0 in
theorem ts11110 : val s11110 = 270 := combine (s := s11110) (by decide +kernel) ts111100 ts111101
def s111110 := child s11111 true
def s111111 := child s11111 false
def s1111100 := child s111110 true
def s1111101 := child s111110 false
def s11111000 := child s1111100 true
def s11111001 := child s1111100 false
set_option maxHeartbeats 0 in
theorem ts11111000 : val s11111000 = 0 := certify s11111000 (by decide +kernel)
def s111110010 := child s11111001 true
def s111110011 := child s11111001 false
set_option maxHeartbeats 0 in
theorem ts111110010 : val s111110010 = 15 := certify s111110010 (by decide +kernel)
def s1111100110 := child s111110011 true
def s1111100111 := child s111110011 false
set_option maxHeartbeats 0 in
theorem ts1111100110 : val s1111100110 = 8 := certify s1111100110 (by decide +kernel)
def s11111001110 := child s1111100111 true
def s11111001111 := child s1111100111 false
set_option maxHeartbeats 0 in
theorem ts11111001110 : val s11111001110 = 0 := certify s11111001110 (by decide +kernel)
def s111110011110 := child s11111001111 true
def s111110011111 := child s11111001111 false
set_option maxHeartbeats 0 in
theorem ts111110011110 : val s111110011110 = 15 := certify s111110011110 (by decide +kernel)
def s1111100111110 := child s111110011111 true
def s1111100111111 := child s111110011111 false
set_option maxHeartbeats 0 in
theorem ts1111100111110 : val s1111100111110 = 4 := certify s1111100111110 (by decide +kernel)
def s11111001111110 := child s1111100111111 true
def s11111001111111 := child s1111100111111 false
set_option maxHeartbeats 0 in
theorem ts11111001111110 : val s11111001111110 = 2 := certify s11111001111110 (by decide +kernel)
def s111110011111110 := child s11111001111111 true
def s111110011111111 := child s11111001111111 false
set_option maxHeartbeats 0 in
theorem ts111110011111110 : val s111110011111110 = 0 := certify s111110011111110 (by decide +kernel)
def s1111100111111110 := child s111110011111111 true
def s1111100111111111 := child s111110011111111 false
set_option maxHeartbeats 0 in
theorem ts1111100111111110 : val s1111100111111110 = 4 := certify s1111100111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111100111111111 : val s1111100111111111 = 4 := certify s1111100111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111110011111111 : val s111110011111111 = 8 := combine (s := s111110011111111) (by decide +kernel) ts1111100111111110 ts1111100111111111
set_option maxHeartbeats 0 in
theorem ts11111001111111 : val s11111001111111 = 8 := combine (s := s11111001111111) (by decide +kernel) ts111110011111110 ts111110011111111
set_option maxHeartbeats 0 in
theorem ts1111100111111 : val s1111100111111 = 10 := combine (s := s1111100111111) (by decide +kernel) ts11111001111110 ts11111001111111
set_option maxHeartbeats 0 in
theorem ts111110011111 : val s111110011111 = 14 := combine (s := s111110011111) (by decide +kernel) ts1111100111110 ts1111100111111
set_option maxHeartbeats 0 in
theorem ts11111001111 : val s11111001111 = 29 := combine (s := s11111001111) (by decide +kernel) ts111110011110 ts111110011111
set_option maxHeartbeats 0 in
theorem ts1111100111 : val s1111100111 = 29 := combine (s := s1111100111) (by decide +kernel) ts11111001110 ts11111001111
set_option maxHeartbeats 0 in
theorem ts111110011 : val s111110011 = 37 := combine (s := s111110011) (by decide +kernel) ts1111100110 ts1111100111
set_option maxHeartbeats 0 in
theorem ts11111001 : val s11111001 = 52 := combine (s := s11111001) (by decide +kernel) ts111110010 ts111110011
set_option maxHeartbeats 0 in
theorem ts1111100 : val s1111100 = 52 := combine (s := s1111100) (by decide +kernel) ts11111000 ts11111001
def s11111010 := child s1111101 true
def s11111011 := child s1111101 false
def s111110100 := child s11111010 true
def s111110101 := child s11111010 false
set_option maxHeartbeats 0 in
theorem ts111110100 : val s111110100 = 6 := certify s111110100 (by decide +kernel)
def s1111101010 := child s111110101 true
def s1111101011 := child s111110101 false
set_option maxHeartbeats 0 in
theorem ts1111101010 : val s1111101010 = 6 := certify s1111101010 (by decide +kernel)
def s11111010110 := child s1111101011 true
def s11111010111 := child s1111101011 false
set_option maxHeartbeats 0 in
theorem ts11111010110 : val s11111010110 = 0 := certify s11111010110 (by decide +kernel)
def s111110101110 := child s11111010111 true
def s111110101111 := child s11111010111 false
set_option maxHeartbeats 0 in
theorem ts111110101110 : val s111110101110 = 0 := certify s111110101110 (by decide +kernel)
def s1111101011110 := child s111110101111 true
def s1111101011111 := child s111110101111 false
set_option maxHeartbeats 0 in
theorem ts1111101011110 : val s1111101011110 = 2 := certify s1111101011110 (by decide +kernel)
def s11111010111110 := child s1111101011111 true
def s11111010111111 := child s1111101011111 false
set_option maxHeartbeats 0 in
theorem ts11111010111110 : val s11111010111110 = 1 := certify s11111010111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111010111111 : val s11111010111111 = 2 := certify s11111010111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111101011111 : val s1111101011111 = 3 := combine (s := s1111101011111) (by decide +kernel) ts11111010111110 ts11111010111111
set_option maxHeartbeats 0 in
theorem ts111110101111 : val s111110101111 = 5 := combine (s := s111110101111) (by decide +kernel) ts1111101011110 ts1111101011111
set_option maxHeartbeats 0 in
theorem ts11111010111 : val s11111010111 = 5 := combine (s := s11111010111) (by decide +kernel) ts111110101110 ts111110101111
set_option maxHeartbeats 0 in
theorem ts1111101011 : val s1111101011 = 5 := combine (s := s1111101011) (by decide +kernel) ts11111010110 ts11111010111
set_option maxHeartbeats 0 in
theorem ts111110101 : val s111110101 = 11 := combine (s := s111110101) (by decide +kernel) ts1111101010 ts1111101011
set_option maxHeartbeats 0 in
theorem ts11111010 : val s11111010 = 17 := combine (s := s11111010) (by decide +kernel) ts111110100 ts111110101
def s111110110 := child s11111011 true
def s111110111 := child s11111011 false
def s1111101100 := child s111110110 true
def s1111101101 := child s111110110 false
set_option maxHeartbeats 0 in
theorem ts1111101100 : val s1111101100 = 0 := certify s1111101100 (by decide +kernel)
def s11111011010 := child s1111101101 true
def s11111011011 := child s1111101101 false
set_option maxHeartbeats 0 in
theorem ts11111011010 : val s11111011010 = 0 := certify s11111011010 (by decide +kernel)
def s111110110110 := child s11111011011 true
def s111110110111 := child s11111011011 false
set_option maxHeartbeats 0 in
theorem ts111110110110 : val s111110110110 = 15 := certify s111110110110 (by decide +kernel)
def s1111101101110 := child s111110110111 true
def s1111101101111 := child s111110110111 false
set_option maxHeartbeats 0 in
theorem ts1111101101110 : val s1111101101110 = 0 := certify s1111101101110 (by decide +kernel)
def s11111011011110 := child s1111101101111 true
def s11111011011111 := child s1111101101111 false
set_option maxHeartbeats 0 in
theorem ts11111011011110 : val s11111011011110 = 0 := certify s11111011011110 (by decide +kernel)
def s111110110111110 := child s11111011011111 true
def s111110110111111 := child s11111011011111 false
set_option maxHeartbeats 0 in
theorem ts111110110111110 : val s111110110111110 = 9 := certify s111110110111110 (by decide +kernel)
def s1111101101111110 := child s111110110111111 true
def s1111101101111111 := child s111110110111111 false
set_option maxHeartbeats 0 in
theorem ts1111101101111110 : val s1111101101111110 = 9 := certify s1111101101111110 (by decide +kernel)
def s11111011011111110 := child s1111101101111111 true
def s11111011011111111 := child s1111101101111111 false
set_option maxHeartbeats 0 in
theorem ts11111011011111110 : val s11111011011111110 = 3 := certify s11111011011111110 (by decide +kernel)
def s111110110111111110 := child s11111011011111111 true
def s111110110111111111 := child s11111011011111111 false
set_option maxHeartbeats 0 in
theorem ts111110110111111110 : val s111110110111111110 = 3 := certify s111110110111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111110110111111111 : val s111110110111111111 = 6 := certify s111110110111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111011011111111 : val s11111011011111111 = 9 := combine (s := s11111011011111111) (by decide +kernel) ts111110110111111110 ts111110110111111111
set_option maxHeartbeats 0 in
theorem ts1111101101111111 : val s1111101101111111 = 12 := combine (s := s1111101101111111) (by decide +kernel) ts11111011011111110 ts11111011011111111
set_option maxHeartbeats 0 in
theorem ts111110110111111 : val s111110110111111 = 21 := combine (s := s111110110111111) (by decide +kernel) ts1111101101111110 ts1111101101111111
set_option maxHeartbeats 0 in
theorem ts11111011011111 : val s11111011011111 = 30 := combine (s := s11111011011111) (by decide +kernel) ts111110110111110 ts111110110111111
set_option maxHeartbeats 0 in
theorem ts1111101101111 : val s1111101101111 = 30 := combine (s := s1111101101111) (by decide +kernel) ts11111011011110 ts11111011011111
set_option maxHeartbeats 0 in
theorem ts111110110111 : val s111110110111 = 30 := combine (s := s111110110111) (by decide +kernel) ts1111101101110 ts1111101101111
set_option maxHeartbeats 0 in
theorem ts11111011011 : val s11111011011 = 45 := combine (s := s11111011011) (by decide +kernel) ts111110110110 ts111110110111
set_option maxHeartbeats 0 in
theorem ts1111101101 : val s1111101101 = 45 := combine (s := s1111101101) (by decide +kernel) ts11111011010 ts11111011011
set_option maxHeartbeats 0 in
theorem ts111110110 : val s111110110 = 45 := combine (s := s111110110) (by decide +kernel) ts1111101100 ts1111101101
def s1111101110 := child s111110111 true
def s1111101111 := child s111110111 false
def s11111011100 := child s1111101110 true
def s11111011101 := child s1111101110 false
set_option maxHeartbeats 0 in
theorem ts11111011100 : val s11111011100 = 0 := certify s11111011100 (by decide +kernel)
def s111110111010 := child s11111011101 true
def s111110111011 := child s11111011101 false
set_option maxHeartbeats 0 in
theorem ts111110111010 : val s111110111010 = 0 := certify s111110111010 (by decide +kernel)
def s1111101110110 := child s111110111011 true
def s1111101110111 := child s111110111011 false
set_option maxHeartbeats 0 in
theorem ts1111101110110 : val s1111101110110 = 9 := certify s1111101110110 (by decide +kernel)
def s11111011101110 := child s1111101110111 true
def s11111011101111 := child s1111101110111 false
set_option maxHeartbeats 0 in
theorem ts11111011101110 : val s11111011101110 = 0 := certify s11111011101110 (by decide +kernel)
def s111110111011110 := child s11111011101111 true
def s111110111011111 := child s11111011101111 false
set_option maxHeartbeats 0 in
theorem ts111110111011110 : val s111110111011110 = 9 := certify s111110111011110 (by decide +kernel)
def s1111101110111110 := child s111110111011111 true
def s1111101110111111 := child s111110111011111 false
set_option maxHeartbeats 0 in
theorem ts1111101110111110 : val s1111101110111110 = 4 := certify s1111101110111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111101110111111 : val s1111101110111111 = 4 := certify s1111101110111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111110111011111 : val s111110111011111 = 8 := combine (s := s111110111011111) (by decide +kernel) ts1111101110111110 ts1111101110111111
set_option maxHeartbeats 0 in
theorem ts11111011101111 : val s11111011101111 = 17 := combine (s := s11111011101111) (by decide +kernel) ts111110111011110 ts111110111011111
set_option maxHeartbeats 0 in
theorem ts1111101110111 : val s1111101110111 = 17 := combine (s := s1111101110111) (by decide +kernel) ts11111011101110 ts11111011101111
set_option maxHeartbeats 0 in
theorem ts111110111011 : val s111110111011 = 26 := combine (s := s111110111011) (by decide +kernel) ts1111101110110 ts1111101110111
set_option maxHeartbeats 0 in
theorem ts11111011101 : val s11111011101 = 26 := combine (s := s11111011101) (by decide +kernel) ts111110111010 ts111110111011
set_option maxHeartbeats 0 in
theorem ts1111101110 : val s1111101110 = 26 := combine (s := s1111101110) (by decide +kernel) ts11111011100 ts11111011101
def s11111011110 := child s1111101111 true
def s11111011111 := child s1111101111 false
def s111110111100 := child s11111011110 true
def s111110111101 := child s11111011110 false
set_option maxHeartbeats 0 in
theorem ts111110111100 : val s111110111100 = 0 := certify s111110111100 (by decide +kernel)
def s1111101111010 := child s111110111101 true
def s1111101111011 := child s111110111101 false
set_option maxHeartbeats 0 in
theorem ts1111101111010 : val s1111101111010 = 0 := certify s1111101111010 (by decide +kernel)
def s11111011110110 := child s1111101111011 true
def s11111011110111 := child s1111101111011 false
set_option maxHeartbeats 0 in
theorem ts11111011110110 : val s11111011110110 = 0 := certify s11111011110110 (by decide +kernel)
def s111110111101110 := child s11111011110111 true
def s111110111101111 := child s11111011110111 false
set_option maxHeartbeats 0 in
theorem ts111110111101110 : val s111110111101110 = 0 := certify s111110111101110 (by decide +kernel)
def s1111101111011110 := child s111110111101111 true
def s1111101111011111 := child s111110111101111 false
set_option maxHeartbeats 0 in
theorem ts1111101111011110 : val s1111101111011110 = 0 := certify s1111101111011110 (by decide +kernel)
def s11111011110111110 := child s1111101111011111 true
def s11111011110111111 := child s1111101111011111 false
set_option maxHeartbeats 0 in
theorem ts11111011110111110 : val s11111011110111110 = 12 := certify s11111011110111110 (by decide +kernel)
def s111110111101111110 := child s11111011110111111 true
def s111110111101111111 := child s11111011110111111 false
set_option maxHeartbeats 0 in
theorem ts111110111101111110 : val s111110111101111110 = 6 := certify s111110111101111110 (by decide +kernel)
def s1111101111011111110 := child s111110111101111111 true
def s1111101111011111111 := child s111110111101111111 false
set_option maxHeartbeats 0 in
theorem ts1111101111011111110 : val s1111101111011111110 = 6 := certify s1111101111011111110 (by decide +kernel)
def s11111011110111111110 := child s1111101111011111111 true
def s11111011110111111111 := child s1111101111011111111 false
set_option maxHeartbeats 0 in
theorem ts11111011110111111110 : val s11111011110111111110 = 8 := certify s11111011110111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111011110111111111 : val s11111011110111111111 = 8 := certify s11111011110111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111101111011111111 : val s1111101111011111111 = 16 := combine (s := s1111101111011111111) (by decide +kernel) ts11111011110111111110 ts11111011110111111111
set_option maxHeartbeats 0 in
theorem ts111110111101111111 : val s111110111101111111 = 22 := combine (s := s111110111101111111) (by decide +kernel) ts1111101111011111110 ts1111101111011111111
set_option maxHeartbeats 0 in
theorem ts11111011110111111 : val s11111011110111111 = 28 := combine (s := s11111011110111111) (by decide +kernel) ts111110111101111110 ts111110111101111111
set_option maxHeartbeats 0 in
theorem ts1111101111011111 : val s1111101111011111 = 40 := combine (s := s1111101111011111) (by decide +kernel) ts11111011110111110 ts11111011110111111
set_option maxHeartbeats 0 in
theorem ts111110111101111 : val s111110111101111 = 40 := combine (s := s111110111101111) (by decide +kernel) ts1111101111011110 ts1111101111011111
set_option maxHeartbeats 0 in
theorem ts11111011110111 : val s11111011110111 = 40 := combine (s := s11111011110111) (by decide +kernel) ts111110111101110 ts111110111101111
set_option maxHeartbeats 0 in
theorem ts1111101111011 : val s1111101111011 = 40 := combine (s := s1111101111011) (by decide +kernel) ts11111011110110 ts11111011110111
set_option maxHeartbeats 0 in
theorem ts111110111101 : val s111110111101 = 40 := combine (s := s111110111101) (by decide +kernel) ts1111101111010 ts1111101111011
set_option maxHeartbeats 0 in
theorem ts11111011110 : val s11111011110 = 40 := combine (s := s11111011110) (by decide +kernel) ts111110111100 ts111110111101
def s111110111110 := child s11111011111 true
def s111110111111 := child s11111011111 false
def s1111101111100 := child s111110111110 true
def s1111101111101 := child s111110111110 false
set_option maxHeartbeats 0 in
theorem ts1111101111100 : val s1111101111100 = 9 := certify s1111101111100 (by decide +kernel)
def s11111011111010 := child s1111101111101 true
def s11111011111011 := child s1111101111101 false
set_option maxHeartbeats 0 in
theorem ts11111011111010 : val s11111011111010 = 0 := certify s11111011111010 (by decide +kernel)
def s111110111110110 := child s11111011111011 true
def s111110111110111 := child s11111011111011 false
set_option maxHeartbeats 0 in
theorem ts111110111110110 : val s111110111110110 = 9 := certify s111110111110110 (by decide +kernel)
def s1111101111101110 := child s111110111110111 true
def s1111101111101111 := child s111110111110111 false
set_option maxHeartbeats 0 in
theorem ts1111101111101110 : val s1111101111101110 = 0 := certify s1111101111101110 (by decide +kernel)
def s11111011111011110 := child s1111101111101111 true
def s11111011111011111 := child s1111101111101111 false
set_option maxHeartbeats 0 in
theorem ts11111011111011110 : val s11111011111011110 = 3 := certify s11111011111011110 (by decide +kernel)
def s111110111110111110 := child s11111011111011111 true
def s111110111110111111 := child s11111011111011111 false
set_option maxHeartbeats 0 in
theorem ts111110111110111110 : val s111110111110111110 = 3 := certify s111110111110111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111110111110111111 : val s111110111110111111 = 6 := certify s111110111110111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111011111011111 : val s11111011111011111 = 9 := combine (s := s11111011111011111) (by decide +kernel) ts111110111110111110 ts111110111110111111
set_option maxHeartbeats 0 in
theorem ts1111101111101111 : val s1111101111101111 = 12 := combine (s := s1111101111101111) (by decide +kernel) ts11111011111011110 ts11111011111011111
set_option maxHeartbeats 0 in
theorem ts111110111110111 : val s111110111110111 = 12 := combine (s := s111110111110111) (by decide +kernel) ts1111101111101110 ts1111101111101111
set_option maxHeartbeats 0 in
theorem ts11111011111011 : val s11111011111011 = 21 := combine (s := s11111011111011) (by decide +kernel) ts111110111110110 ts111110111110111
set_option maxHeartbeats 0 in
theorem ts1111101111101 : val s1111101111101 = 21 := combine (s := s1111101111101) (by decide +kernel) ts11111011111010 ts11111011111011
set_option maxHeartbeats 0 in
theorem ts111110111110 : val s111110111110 = 30 := combine (s := s111110111110) (by decide +kernel) ts1111101111100 ts1111101111101
def s1111101111110 := child s111110111111 true
def s1111101111111 := child s111110111111 false
def s11111011111100 := child s1111101111110 true
def s11111011111101 := child s1111101111110 false
set_option maxHeartbeats 0 in
theorem ts11111011111100 : val s11111011111100 = 0 := certify s11111011111100 (by decide +kernel)
def s111110111111010 := child s11111011111101 true
def s111110111111011 := child s11111011111101 false
set_option maxHeartbeats 0 in
theorem ts111110111111010 : val s111110111111010 = 0 := certify s111110111111010 (by decide +kernel)
def s1111101111110110 := child s111110111111011 true
def s1111101111110111 := child s111110111111011 false
set_option maxHeartbeats 0 in
theorem ts1111101111110110 : val s1111101111110110 = 4 := certify s1111101111110110 (by decide +kernel)
def s11111011111101110 := child s1111101111110111 true
def s11111011111101111 := child s1111101111110111 false
set_option maxHeartbeats 0 in
theorem ts11111011111101110 : val s11111011111101110 = 2 := certify s11111011111101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111011111101111 : val s11111011111101111 = 2 := certify s11111011111101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111101111110111 : val s1111101111110111 = 4 := combine (s := s1111101111110111) (by decide +kernel) ts11111011111101110 ts11111011111101111
set_option maxHeartbeats 0 in
theorem ts111110111111011 : val s111110111111011 = 8 := combine (s := s111110111111011) (by decide +kernel) ts1111101111110110 ts1111101111110111
set_option maxHeartbeats 0 in
theorem ts11111011111101 : val s11111011111101 = 8 := combine (s := s11111011111101) (by decide +kernel) ts111110111111010 ts111110111111011
set_option maxHeartbeats 0 in
theorem ts1111101111110 : val s1111101111110 = 8 := combine (s := s1111101111110) (by decide +kernel) ts11111011111100 ts11111011111101
def s11111011111110 := child s1111101111111 true
def s11111011111111 := child s1111101111111 false
def s111110111111100 := child s11111011111110 true
def s111110111111101 := child s11111011111110 false
set_option maxHeartbeats 0 in
theorem ts111110111111100 : val s111110111111100 = 0 := certify s111110111111100 (by decide +kernel)
def s1111101111111010 := child s111110111111101 true
def s1111101111111011 := child s111110111111101 false
set_option maxHeartbeats 0 in
theorem ts1111101111111010 : val s1111101111111010 = 0 := certify s1111101111111010 (by decide +kernel)
def s11111011111110110 := child s1111101111111011 true
def s11111011111110111 := child s1111101111111011 false
set_option maxHeartbeats 0 in
theorem ts11111011111110110 : val s11111011111110110 = 1 := certify s11111011111110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111011111110111 : val s11111011111110111 = 1 := certify s11111011111110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111101111111011 : val s1111101111111011 = 2 := combine (s := s1111101111111011) (by decide +kernel) ts11111011111110110 ts11111011111110111
set_option maxHeartbeats 0 in
theorem ts111110111111101 : val s111110111111101 = 2 := combine (s := s111110111111101) (by decide +kernel) ts1111101111111010 ts1111101111111011
set_option maxHeartbeats 0 in
theorem ts11111011111110 : val s11111011111110 = 2 := combine (s := s11111011111110) (by decide +kernel) ts111110111111100 ts111110111111101
def s111110111111110 := child s11111011111111 true
def s111110111111111 := child s11111011111111 false
def s1111101111111100 := child s111110111111110 true
def s1111101111111101 := child s111110111111110 false
set_option maxHeartbeats 0 in
theorem ts1111101111111100 : val s1111101111111100 = 0 := certify s1111101111111100 (by decide +kernel)
def s11111011111111010 := child s1111101111111101 true
def s11111011111111011 := child s1111101111111101 false
set_option maxHeartbeats 0 in
theorem ts11111011111111010 : val s11111011111111010 = 3 := certify s11111011111111010 (by decide +kernel)
def s111110111111110110 := child s11111011111111011 true
def s111110111111110111 := child s11111011111111011 false
set_option maxHeartbeats 0 in
theorem ts111110111111110110 : val s111110111111110110 = 0 := certify s111110111111110110 (by decide +kernel)
def s1111101111111101110 := child s111110111111110111 true
def s1111101111111101111 := child s111110111111110111 false
set_option maxHeartbeats 0 in
theorem ts1111101111111101110 : val s1111101111111101110 = 3 := certify s1111101111111101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111101111111101111 : val s1111101111111101111 = 6 := certify s1111101111111101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111110111111110111 : val s111110111111110111 = 9 := combine (s := s111110111111110111) (by decide +kernel) ts1111101111111101110 ts1111101111111101111
set_option maxHeartbeats 0 in
theorem ts11111011111111011 : val s11111011111111011 = 9 := combine (s := s11111011111111011) (by decide +kernel) ts111110111111110110 ts111110111111110111
set_option maxHeartbeats 0 in
theorem ts1111101111111101 : val s1111101111111101 = 12 := combine (s := s1111101111111101) (by decide +kernel) ts11111011111111010 ts11111011111111011
set_option maxHeartbeats 0 in
theorem ts111110111111110 : val s111110111111110 = 12 := combine (s := s111110111111110) (by decide +kernel) ts1111101111111100 ts1111101111111101
def s1111101111111110 := child s111110111111111 true
def s1111101111111111 := child s111110111111111 false
def s11111011111111100 := child s1111101111111110 true
def s11111011111111101 := child s1111101111111110 false
set_option maxHeartbeats 0 in
theorem ts11111011111111100 : val s11111011111111100 = 0 := certify s11111011111111100 (by decide +kernel)
def s111110111111111010 := child s11111011111111101 true
def s111110111111111011 := child s11111011111111101 false
set_option maxHeartbeats 0 in
theorem ts111110111111111010 : val s111110111111111010 = 0 := certify s111110111111111010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111110111111111011 : val s111110111111111011 = 4 := certify s111110111111111011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111011111111101 : val s11111011111111101 = 4 := combine (s := s11111011111111101) (by decide +kernel) ts111110111111111010 ts111110111111111011
set_option maxHeartbeats 0 in
theorem ts1111101111111110 : val s1111101111111110 = 4 := combine (s := s1111101111111110) (by decide +kernel) ts11111011111111100 ts11111011111111101
def s11111011111111110 := child s1111101111111111 true
def s11111011111111111 := child s1111101111111111 false
set_option maxHeartbeats 0 in
theorem ts11111011111111110 : val s11111011111111110 = 5 := certify s11111011111111110 (by decide +kernel)
def s111110111111111110 := child s11111011111111111 true
def s111110111111111111 := child s11111011111111111 false
set_option maxHeartbeats 0 in
theorem ts111110111111111110 : val s111110111111111110 = 2 := certify s111110111111111110 (by decide +kernel)
def s1111101111111111110 := child s111110111111111111 true
def s1111101111111111111 := child s111110111111111111 false
set_option maxHeartbeats 0 in
theorem ts1111101111111111110 : val s1111101111111111110 = 2 := certify s1111101111111111110 (by decide +kernel)
def s11111011111111111110 := child s1111101111111111111 true
def s11111011111111111111 := child s1111101111111111111 false
set_option maxHeartbeats 0 in
theorem ts11111011111111111110 : val s11111011111111111110 = 2 := certify s11111011111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111011111111111111 : val s11111011111111111111 = 0 := certify s11111011111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111101111111111111 : val s1111101111111111111 = 2 := combine (s := s1111101111111111111) (by decide +kernel) ts11111011111111111110 ts11111011111111111111
set_option maxHeartbeats 0 in
theorem ts111110111111111111 : val s111110111111111111 = 4 := combine (s := s111110111111111111) (by decide +kernel) ts1111101111111111110 ts1111101111111111111
set_option maxHeartbeats 0 in
theorem ts11111011111111111 : val s11111011111111111 = 6 := combine (s := s11111011111111111) (by decide +kernel) ts111110111111111110 ts111110111111111111
set_option maxHeartbeats 0 in
theorem ts1111101111111111 : val s1111101111111111 = 11 := combine (s := s1111101111111111) (by decide +kernel) ts11111011111111110 ts11111011111111111
set_option maxHeartbeats 0 in
theorem ts111110111111111 : val s111110111111111 = 15 := combine (s := s111110111111111) (by decide +kernel) ts1111101111111110 ts1111101111111111
set_option maxHeartbeats 0 in
theorem ts11111011111111 : val s11111011111111 = 27 := combine (s := s11111011111111) (by decide +kernel) ts111110111111110 ts111110111111111
set_option maxHeartbeats 0 in
theorem ts1111101111111 : val s1111101111111 = 29 := combine (s := s1111101111111) (by decide +kernel) ts11111011111110 ts11111011111111
set_option maxHeartbeats 0 in
theorem ts111110111111 : val s111110111111 = 37 := combine (s := s111110111111) (by decide +kernel) ts1111101111110 ts1111101111111
set_option maxHeartbeats 0 in
theorem ts11111011111 : val s11111011111 = 67 := combine (s := s11111011111) (by decide +kernel) ts111110111110 ts111110111111
set_option maxHeartbeats 0 in
theorem ts1111101111 : val s1111101111 = 107 := combine (s := s1111101111) (by decide +kernel) ts11111011110 ts11111011111
set_option maxHeartbeats 0 in
theorem ts111110111 : val s111110111 = 133 := combine (s := s111110111) (by decide +kernel) ts1111101110 ts1111101111
set_option maxHeartbeats 0 in
theorem ts11111011 : val s11111011 = 178 := combine (s := s11111011) (by decide +kernel) ts111110110 ts111110111
set_option maxHeartbeats 0 in
theorem ts1111101 : val s1111101 = 195 := combine (s := s1111101) (by decide +kernel) ts11111010 ts11111011
set_option maxHeartbeats 0 in
theorem ts111110 : val s111110 = 247 := combine (s := s111110) (by decide +kernel) ts1111100 ts1111101
def s1111110 := child s111111 true
def s1111111 := child s111111 false
def s11111100 := child s1111110 true
def s11111101 := child s1111110 false
def s111111000 := child s11111100 true
def s111111001 := child s11111100 false
set_option maxHeartbeats 0 in
theorem ts111111000 : val s111111000 = 6 := certify s111111000 (by decide +kernel)
def s1111110010 := child s111111001 true
def s1111110011 := child s111111001 false
set_option maxHeartbeats 0 in
theorem ts1111110010 : val s1111110010 = 0 := certify s1111110010 (by decide +kernel)
def s11111100110 := child s1111110011 true
def s11111100111 := child s1111110011 false
set_option maxHeartbeats 0 in
theorem ts11111100110 : val s11111100110 = 6 := certify s11111100110 (by decide +kernel)
def s111111001110 := child s11111100111 true
def s111111001111 := child s11111100111 false
set_option maxHeartbeats 0 in
theorem ts111111001110 : val s111111001110 = 0 := certify s111111001110 (by decide +kernel)
def s1111110011110 := child s111111001111 true
def s1111110011111 := child s111111001111 false
set_option maxHeartbeats 0 in
theorem ts1111110011110 : val s1111110011110 = 2 := certify s1111110011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111110011111 : val s1111110011111 = 3 := certify s1111110011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111001111 : val s111111001111 = 5 := combine (s := s111111001111) (by decide +kernel) ts1111110011110 ts1111110011111
set_option maxHeartbeats 0 in
theorem ts11111100111 : val s11111100111 = 5 := combine (s := s11111100111) (by decide +kernel) ts111111001110 ts111111001111
set_option maxHeartbeats 0 in
theorem ts1111110011 : val s1111110011 = 11 := combine (s := s1111110011) (by decide +kernel) ts11111100110 ts11111100111
set_option maxHeartbeats 0 in
theorem ts111111001 : val s111111001 = 11 := combine (s := s111111001) (by decide +kernel) ts1111110010 ts1111110011
set_option maxHeartbeats 0 in
theorem ts11111100 : val s11111100 = 17 := combine (s := s11111100) (by decide +kernel) ts111111000 ts111111001
def s111111010 := child s11111101 true
def s111111011 := child s11111101 false
def s1111110100 := child s111111010 true
def s1111110101 := child s111111010 false
set_option maxHeartbeats 0 in
theorem ts1111110100 : val s1111110100 = 0 := certify s1111110100 (by decide +kernel)
def s11111101010 := child s1111110101 true
def s11111101011 := child s1111110101 false
set_option maxHeartbeats 0 in
theorem ts11111101010 : val s11111101010 = 0 := certify s11111101010 (by decide +kernel)
def s111111010110 := child s11111101011 true
def s111111010111 := child s11111101011 false
set_option maxHeartbeats 0 in
theorem ts111111010110 : val s111111010110 = 15 := certify s111111010110 (by decide +kernel)
def s1111110101110 := child s111111010111 true
def s1111110101111 := child s111111010111 false
set_option maxHeartbeats 0 in
theorem ts1111110101110 : val s1111110101110 = 0 := certify s1111110101110 (by decide +kernel)
def s11111101011110 := child s1111110101111 true
def s11111101011111 := child s1111110101111 false
set_option maxHeartbeats 0 in
theorem ts11111101011110 : val s11111101011110 = 9 := certify s11111101011110 (by decide +kernel)
def s111111010111110 := child s11111101011111 true
def s111111010111111 := child s11111101011111 false
set_option maxHeartbeats 0 in
theorem ts111111010111110 : val s111111010111110 = 0 := certify s111111010111110 (by decide +kernel)
def s1111110101111110 := child s111111010111111 true
def s1111110101111111 := child s111111010111111 false
set_option maxHeartbeats 0 in
theorem ts1111110101111110 : val s1111110101111110 = 9 := certify s1111110101111110 (by decide +kernel)
def s11111101011111110 := child s1111110101111111 true
def s11111101011111111 := child s1111110101111111 false
set_option maxHeartbeats 0 in
theorem ts11111101011111110 : val s11111101011111110 = 3 := certify s11111101011111110 (by decide +kernel)
def s111111010111111110 := child s11111101011111111 true
def s111111010111111111 := child s11111101011111111 false
set_option maxHeartbeats 0 in
theorem ts111111010111111110 : val s111111010111111110 = 3 := certify s111111010111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111010111111111 : val s111111010111111111 = 6 := certify s111111010111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111101011111111 : val s11111101011111111 = 9 := combine (s := s11111101011111111) (by decide +kernel) ts111111010111111110 ts111111010111111111
set_option maxHeartbeats 0 in
theorem ts1111110101111111 : val s1111110101111111 = 12 := combine (s := s1111110101111111) (by decide +kernel) ts11111101011111110 ts11111101011111111
set_option maxHeartbeats 0 in
theorem ts111111010111111 : val s111111010111111 = 21 := combine (s := s111111010111111) (by decide +kernel) ts1111110101111110 ts1111110101111111
set_option maxHeartbeats 0 in
theorem ts11111101011111 : val s11111101011111 = 21 := combine (s := s11111101011111) (by decide +kernel) ts111111010111110 ts111111010111111
set_option maxHeartbeats 0 in
theorem ts1111110101111 : val s1111110101111 = 30 := combine (s := s1111110101111) (by decide +kernel) ts11111101011110 ts11111101011111
set_option maxHeartbeats 0 in
theorem ts111111010111 : val s111111010111 = 30 := combine (s := s111111010111) (by decide +kernel) ts1111110101110 ts1111110101111
set_option maxHeartbeats 0 in
theorem ts11111101011 : val s11111101011 = 45 := combine (s := s11111101011) (by decide +kernel) ts111111010110 ts111111010111
set_option maxHeartbeats 0 in
theorem ts1111110101 : val s1111110101 = 45 := combine (s := s1111110101) (by decide +kernel) ts11111101010 ts11111101011
set_option maxHeartbeats 0 in
theorem ts111111010 : val s111111010 = 45 := combine (s := s111111010) (by decide +kernel) ts1111110100 ts1111110101
def s1111110110 := child s111111011 true
def s1111110111 := child s111111011 false
def s11111101100 := child s1111110110 true
def s11111101101 := child s1111110110 false
set_option maxHeartbeats 0 in
theorem ts11111101100 : val s11111101100 = 0 := certify s11111101100 (by decide +kernel)
def s111111011010 := child s11111101101 true
def s111111011011 := child s11111101101 false
set_option maxHeartbeats 0 in
theorem ts111111011010 : val s111111011010 = 0 := certify s111111011010 (by decide +kernel)
def s1111110110110 := child s111111011011 true
def s1111110110111 := child s111111011011 false
set_option maxHeartbeats 0 in
theorem ts1111110110110 : val s1111110110110 = 0 := certify s1111110110110 (by decide +kernel)
def s11111101101110 := child s1111110110111 true
def s11111101101111 := child s1111110110111 false
set_option maxHeartbeats 0 in
theorem ts11111101101110 : val s11111101101110 = 0 := certify s11111101101110 (by decide +kernel)
def s111111011011110 := child s11111101101111 true
def s111111011011111 := child s11111101101111 false
set_option maxHeartbeats 0 in
theorem ts111111011011110 : val s111111011011110 = 0 := certify s111111011011110 (by decide +kernel)
def s1111110110111110 := child s111111011011111 true
def s1111110110111111 := child s111111011011111 false
set_option maxHeartbeats 0 in
theorem ts1111110110111110 : val s1111110110111110 = 0 := certify s1111110110111110 (by decide +kernel)
def s11111101101111110 := child s1111110110111111 true
def s11111101101111111 := child s1111110110111111 false
set_option maxHeartbeats 0 in
theorem ts11111101101111110 : val s11111101101111110 = 12 := certify s11111101101111110 (by decide +kernel)
def s111111011011111110 := child s11111101101111111 true
def s111111011011111111 := child s11111101101111111 false
set_option maxHeartbeats 0 in
theorem ts111111011011111110 : val s111111011011111110 = 6 := certify s111111011011111110 (by decide +kernel)
def s1111110110111111110 := child s111111011011111111 true
def s1111110110111111111 := child s111111011011111111 false
set_option maxHeartbeats 0 in
theorem ts1111110110111111110 : val s1111110110111111110 = 6 := certify s1111110110111111110 (by decide +kernel)
def s11111101101111111110 := child s1111110110111111111 true
def s11111101101111111111 := child s1111110110111111111 false
set_option maxHeartbeats 0 in
theorem ts11111101101111111110 : val s11111101101111111110 = 8 := certify s11111101101111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111101101111111111 : val s11111101101111111111 = 8 := certify s11111101101111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111110110111111111 : val s1111110110111111111 = 16 := combine (s := s1111110110111111111) (by decide +kernel) ts11111101101111111110 ts11111101101111111111
set_option maxHeartbeats 0 in
theorem ts111111011011111111 : val s111111011011111111 = 22 := combine (s := s111111011011111111) (by decide +kernel) ts1111110110111111110 ts1111110110111111111
set_option maxHeartbeats 0 in
theorem ts11111101101111111 : val s11111101101111111 = 28 := combine (s := s11111101101111111) (by decide +kernel) ts111111011011111110 ts111111011011111111
set_option maxHeartbeats 0 in
theorem ts1111110110111111 : val s1111110110111111 = 40 := combine (s := s1111110110111111) (by decide +kernel) ts11111101101111110 ts11111101101111111
set_option maxHeartbeats 0 in
theorem ts111111011011111 : val s111111011011111 = 40 := combine (s := s111111011011111) (by decide +kernel) ts1111110110111110 ts1111110110111111
set_option maxHeartbeats 0 in
theorem ts11111101101111 : val s11111101101111 = 40 := combine (s := s11111101101111) (by decide +kernel) ts111111011011110 ts111111011011111
set_option maxHeartbeats 0 in
theorem ts1111110110111 : val s1111110110111 = 40 := combine (s := s1111110110111) (by decide +kernel) ts11111101101110 ts11111101101111
set_option maxHeartbeats 0 in
theorem ts111111011011 : val s111111011011 = 40 := combine (s := s111111011011) (by decide +kernel) ts1111110110110 ts1111110110111
set_option maxHeartbeats 0 in
theorem ts11111101101 : val s11111101101 = 40 := combine (s := s11111101101) (by decide +kernel) ts111111011010 ts111111011011
set_option maxHeartbeats 0 in
theorem ts1111110110 : val s1111110110 = 40 := combine (s := s1111110110) (by decide +kernel) ts11111101100 ts11111101101
def s11111101110 := child s1111110111 true
def s11111101111 := child s1111110111 false
def s111111011100 := child s11111101110 true
def s111111011101 := child s11111101110 false
set_option maxHeartbeats 0 in
theorem ts111111011100 : val s111111011100 = 0 := certify s111111011100 (by decide +kernel)
def s1111110111010 := child s111111011101 true
def s1111110111011 := child s111111011101 false
set_option maxHeartbeats 0 in
theorem ts1111110111010 : val s1111110111010 = 9 := certify s1111110111010 (by decide +kernel)
def s11111101110110 := child s1111110111011 true
def s11111101110111 := child s1111110111011 false
set_option maxHeartbeats 0 in
theorem ts11111101110110 : val s11111101110110 = 9 := certify s11111101110110 (by decide +kernel)
def s111111011101110 := child s11111101110111 true
def s111111011101111 := child s11111101110111 false
set_option maxHeartbeats 0 in
theorem ts111111011101110 : val s111111011101110 = 0 := certify s111111011101110 (by decide +kernel)
def s1111110111011110 := child s111111011101111 true
def s1111110111011111 := child s111111011101111 false
set_option maxHeartbeats 0 in
theorem ts1111110111011110 : val s1111110111011110 = 4 := certify s1111110111011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111110111011111 : val s1111110111011111 = 4 := certify s1111110111011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111011101111 : val s111111011101111 = 8 := combine (s := s111111011101111) (by decide +kernel) ts1111110111011110 ts1111110111011111
set_option maxHeartbeats 0 in
theorem ts11111101110111 : val s11111101110111 = 8 := combine (s := s11111101110111) (by decide +kernel) ts111111011101110 ts111111011101111
set_option maxHeartbeats 0 in
theorem ts1111110111011 : val s1111110111011 = 17 := combine (s := s1111110111011) (by decide +kernel) ts11111101110110 ts11111101110111
set_option maxHeartbeats 0 in
theorem ts111111011101 : val s111111011101 = 26 := combine (s := s111111011101) (by decide +kernel) ts1111110111010 ts1111110111011
set_option maxHeartbeats 0 in
theorem ts11111101110 : val s11111101110 = 26 := combine (s := s11111101110) (by decide +kernel) ts111111011100 ts111111011101
def s111111011110 := child s11111101111 true
def s111111011111 := child s11111101111 false
def s1111110111100 := child s111111011110 true
def s1111110111101 := child s111111011110 false
set_option maxHeartbeats 0 in
theorem ts1111110111100 : val s1111110111100 = 9 := certify s1111110111100 (by decide +kernel)
def s11111101111010 := child s1111110111101 true
def s11111101111011 := child s1111110111101 false
set_option maxHeartbeats 0 in
theorem ts11111101111010 : val s11111101111010 = 9 := certify s11111101111010 (by decide +kernel)
def s111111011110110 := child s11111101111011 true
def s111111011110111 := child s11111101111011 false
set_option maxHeartbeats 0 in
theorem ts111111011110110 : val s111111011110110 = 0 := certify s111111011110110 (by decide +kernel)
def s1111110111101110 := child s111111011110111 true
def s1111110111101111 := child s111111011110111 false
set_option maxHeartbeats 0 in
theorem ts1111110111101110 : val s1111110111101110 = 0 := certify s1111110111101110 (by decide +kernel)
def s11111101111011110 := child s1111110111101111 true
def s11111101111011111 := child s1111110111101111 false
set_option maxHeartbeats 0 in
theorem ts11111101111011110 : val s11111101111011110 = 3 := certify s11111101111011110 (by decide +kernel)
def s111111011110111110 := child s11111101111011111 true
def s111111011110111111 := child s11111101111011111 false
set_option maxHeartbeats 0 in
theorem ts111111011110111110 : val s111111011110111110 = 3 := certify s111111011110111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111011110111111 : val s111111011110111111 = 6 := certify s111111011110111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111101111011111 : val s11111101111011111 = 9 := combine (s := s11111101111011111) (by decide +kernel) ts111111011110111110 ts111111011110111111
set_option maxHeartbeats 0 in
theorem ts1111110111101111 : val s1111110111101111 = 12 := combine (s := s1111110111101111) (by decide +kernel) ts11111101111011110 ts11111101111011111
set_option maxHeartbeats 0 in
theorem ts111111011110111 : val s111111011110111 = 12 := combine (s := s111111011110111) (by decide +kernel) ts1111110111101110 ts1111110111101111
set_option maxHeartbeats 0 in
theorem ts11111101111011 : val s11111101111011 = 12 := combine (s := s11111101111011) (by decide +kernel) ts111111011110110 ts111111011110111
set_option maxHeartbeats 0 in
theorem ts1111110111101 : val s1111110111101 = 21 := combine (s := s1111110111101) (by decide +kernel) ts11111101111010 ts11111101111011
set_option maxHeartbeats 0 in
theorem ts111111011110 : val s111111011110 = 30 := combine (s := s111111011110) (by decide +kernel) ts1111110111100 ts1111110111101
def s1111110111110 := child s111111011111 true
def s1111110111111 := child s111111011111 false
def s11111101111100 := child s1111110111110 true
def s11111101111101 := child s1111110111110 false
set_option maxHeartbeats 0 in
theorem ts11111101111100 : val s11111101111100 = 0 := certify s11111101111100 (by decide +kernel)
def s111111011111010 := child s11111101111101 true
def s111111011111011 := child s11111101111101 false
set_option maxHeartbeats 0 in
theorem ts111111011111010 : val s111111011111010 = 0 := certify s111111011111010 (by decide +kernel)
def s1111110111110110 := child s111111011111011 true
def s1111110111110111 := child s111111011111011 false
set_option maxHeartbeats 0 in
theorem ts1111110111110110 : val s1111110111110110 = 4 := certify s1111110111110110 (by decide +kernel)
def s11111101111101110 := child s1111110111110111 true
def s11111101111101111 := child s1111110111110111 false
set_option maxHeartbeats 0 in
theorem ts11111101111101110 : val s11111101111101110 = 2 := certify s11111101111101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111101111101111 : val s11111101111101111 = 2 := certify s11111101111101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111110111110111 : val s1111110111110111 = 4 := combine (s := s1111110111110111) (by decide +kernel) ts11111101111101110 ts11111101111101111
set_option maxHeartbeats 0 in
theorem ts111111011111011 : val s111111011111011 = 8 := combine (s := s111111011111011) (by decide +kernel) ts1111110111110110 ts1111110111110111
set_option maxHeartbeats 0 in
theorem ts11111101111101 : val s11111101111101 = 8 := combine (s := s11111101111101) (by decide +kernel) ts111111011111010 ts111111011111011
set_option maxHeartbeats 0 in
theorem ts1111110111110 : val s1111110111110 = 8 := combine (s := s1111110111110) (by decide +kernel) ts11111101111100 ts11111101111101
def s11111101111110 := child s1111110111111 true
def s11111101111111 := child s1111110111111 false
def s111111011111100 := child s11111101111110 true
def s111111011111101 := child s11111101111110 false
set_option maxHeartbeats 0 in
theorem ts111111011111100 : val s111111011111100 = 0 := certify s111111011111100 (by decide +kernel)
def s1111110111111010 := child s111111011111101 true
def s1111110111111011 := child s111111011111101 false
set_option maxHeartbeats 0 in
theorem ts1111110111111010 : val s1111110111111010 = 0 := certify s1111110111111010 (by decide +kernel)
def s11111101111110110 := child s1111110111111011 true
def s11111101111110111 := child s1111110111111011 false
set_option maxHeartbeats 0 in
theorem ts11111101111110110 : val s11111101111110110 = 3 := certify s11111101111110110 (by decide +kernel)
def s111111011111101110 := child s11111101111110111 true
def s111111011111101111 := child s11111101111110111 false
set_option maxHeartbeats 0 in
theorem ts111111011111101110 : val s111111011111101110 = 3 := certify s111111011111101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111011111101111 : val s111111011111101111 = 6 := certify s111111011111101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111101111110111 : val s11111101111110111 = 9 := combine (s := s11111101111110111) (by decide +kernel) ts111111011111101110 ts111111011111101111
set_option maxHeartbeats 0 in
theorem ts1111110111111011 : val s1111110111111011 = 12 := combine (s := s1111110111111011) (by decide +kernel) ts11111101111110110 ts11111101111110111
set_option maxHeartbeats 0 in
theorem ts111111011111101 : val s111111011111101 = 12 := combine (s := s111111011111101) (by decide +kernel) ts1111110111111010 ts1111110111111011
set_option maxHeartbeats 0 in
theorem ts11111101111110 : val s11111101111110 = 12 := combine (s := s11111101111110) (by decide +kernel) ts111111011111100 ts111111011111101
def s111111011111110 := child s11111101111111 true
def s111111011111111 := child s11111101111111 false
def s1111110111111100 := child s111111011111110 true
def s1111110111111101 := child s111111011111110 false
set_option maxHeartbeats 0 in
theorem ts1111110111111100 : val s1111110111111100 = 0 := certify s1111110111111100 (by decide +kernel)
def s11111101111111010 := child s1111110111111101 true
def s11111101111111011 := child s1111110111111101 false
set_option maxHeartbeats 0 in
theorem ts11111101111111010 : val s11111101111111010 = 1 := certify s11111101111111010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111101111111011 : val s11111101111111011 = 1 := certify s11111101111111011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111110111111101 : val s1111110111111101 = 2 := combine (s := s1111110111111101) (by decide +kernel) ts11111101111111010 ts11111101111111011
set_option maxHeartbeats 0 in
theorem ts111111011111110 : val s111111011111110 = 2 := combine (s := s111111011111110) (by decide +kernel) ts1111110111111100 ts1111110111111101
def s1111110111111110 := child s111111011111111 true
def s1111110111111111 := child s111111011111111 false
def s11111101111111100 := child s1111110111111110 true
def s11111101111111101 := child s1111110111111110 false
set_option maxHeartbeats 0 in
theorem ts11111101111111100 : val s11111101111111100 = 0 := certify s11111101111111100 (by decide +kernel)
def s111111011111111010 := child s11111101111111101 true
def s111111011111111011 := child s11111101111111101 false
set_option maxHeartbeats 0 in
theorem ts111111011111111010 : val s111111011111111010 = 1 := certify s111111011111111010 (by decide +kernel)
def s1111110111111110110 := child s111111011111111011 true
def s1111110111111110111 := child s111111011111111011 false
set_option maxHeartbeats 0 in
theorem ts1111110111111110110 : val s1111110111111110110 = 0 := certify s1111110111111110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111110111111110111 : val s1111110111111110111 = 3 := certify s1111110111111110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111011111111011 : val s111111011111111011 = 3 := combine (s := s111111011111111011) (by decide +kernel) ts1111110111111110110 ts1111110111111110111
set_option maxHeartbeats 0 in
theorem ts11111101111111101 : val s11111101111111101 = 4 := combine (s := s11111101111111101) (by decide +kernel) ts111111011111111010 ts111111011111111011
set_option maxHeartbeats 0 in
theorem ts1111110111111110 : val s1111110111111110 = 4 := combine (s := s1111110111111110) (by decide +kernel) ts11111101111111100 ts11111101111111101
def s11111101111111110 := child s1111110111111111 true
def s11111101111111111 := child s1111110111111111 false
set_option maxHeartbeats 0 in
theorem ts11111101111111110 : val s11111101111111110 = 5 := certify s11111101111111110 (by decide +kernel)
def s111111011111111110 := child s11111101111111111 true
def s111111011111111111 := child s11111101111111111 false
set_option maxHeartbeats 0 in
theorem ts111111011111111110 : val s111111011111111110 = 2 := certify s111111011111111110 (by decide +kernel)
def s1111110111111111110 := child s111111011111111111 true
def s1111110111111111111 := child s111111011111111111 false
set_option maxHeartbeats 0 in
theorem ts1111110111111111110 : val s1111110111111111110 = 2 := certify s1111110111111111110 (by decide +kernel)
def s11111101111111111110 := child s1111110111111111111 true
def s11111101111111111111 := child s1111110111111111111 false
set_option maxHeartbeats 0 in
theorem ts11111101111111111110 : val s11111101111111111110 = 2 := certify s11111101111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111101111111111111 : val s11111101111111111111 = 0 := certify s11111101111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111110111111111111 : val s1111110111111111111 = 2 := combine (s := s1111110111111111111) (by decide +kernel) ts11111101111111111110 ts11111101111111111111
set_option maxHeartbeats 0 in
theorem ts111111011111111111 : val s111111011111111111 = 4 := combine (s := s111111011111111111) (by decide +kernel) ts1111110111111111110 ts1111110111111111111
set_option maxHeartbeats 0 in
theorem ts11111101111111111 : val s11111101111111111 = 6 := combine (s := s11111101111111111) (by decide +kernel) ts111111011111111110 ts111111011111111111
set_option maxHeartbeats 0 in
theorem ts1111110111111111 : val s1111110111111111 = 11 := combine (s := s1111110111111111) (by decide +kernel) ts11111101111111110 ts11111101111111111
set_option maxHeartbeats 0 in
theorem ts111111011111111 : val s111111011111111 = 15 := combine (s := s111111011111111) (by decide +kernel) ts1111110111111110 ts1111110111111111
set_option maxHeartbeats 0 in
theorem ts11111101111111 : val s11111101111111 = 17 := combine (s := s11111101111111) (by decide +kernel) ts111111011111110 ts111111011111111
set_option maxHeartbeats 0 in
theorem ts1111110111111 : val s1111110111111 = 29 := combine (s := s1111110111111) (by decide +kernel) ts11111101111110 ts11111101111111
set_option maxHeartbeats 0 in
theorem ts111111011111 : val s111111011111 = 37 := combine (s := s111111011111) (by decide +kernel) ts1111110111110 ts1111110111111
set_option maxHeartbeats 0 in
theorem ts11111101111 : val s11111101111 = 67 := combine (s := s11111101111) (by decide +kernel) ts111111011110 ts111111011111
set_option maxHeartbeats 0 in
theorem ts1111110111 : val s1111110111 = 93 := combine (s := s1111110111) (by decide +kernel) ts11111101110 ts11111101111
set_option maxHeartbeats 0 in
theorem ts111111011 : val s111111011 = 133 := combine (s := s111111011) (by decide +kernel) ts1111110110 ts1111110111
set_option maxHeartbeats 0 in
theorem ts11111101 : val s11111101 = 178 := combine (s := s11111101) (by decide +kernel) ts111111010 ts111111011
set_option maxHeartbeats 0 in
theorem ts1111110 : val s1111110 = 195 := combine (s := s1111110) (by decide +kernel) ts11111100 ts11111101
def s11111110 := child s1111111 true
def s11111111 := child s1111111 false
def s111111100 := child s11111110 true
def s111111101 := child s11111110 false
def s1111111000 := child s111111100 true
def s1111111001 := child s111111100 false
set_option maxHeartbeats 0 in
theorem ts1111111000 : val s1111111000 = 0 := certify s1111111000 (by decide +kernel)
def s11111110010 := child s1111111001 true
def s11111110011 := child s1111111001 false
set_option maxHeartbeats 0 in
theorem ts11111110010 : val s11111110010 = 0 := certify s11111110010 (by decide +kernel)
def s111111100110 := child s11111110011 true
def s111111100111 := child s11111110011 false
set_option maxHeartbeats 0 in
theorem ts111111100110 : val s111111100110 = 0 := certify s111111100110 (by decide +kernel)
def s1111111001110 := child s111111100111 true
def s1111111001111 := child s111111100111 false
set_option maxHeartbeats 0 in
theorem ts1111111001110 : val s1111111001110 = 0 := certify s1111111001110 (by decide +kernel)
def s11111110011110 := child s1111111001111 true
def s11111110011111 := child s1111111001111 false
set_option maxHeartbeats 0 in
theorem ts11111110011110 : val s11111110011110 = 0 := certify s11111110011110 (by decide +kernel)
def s111111100111110 := child s11111110011111 true
def s111111100111111 := child s11111110011111 false
set_option maxHeartbeats 0 in
theorem ts111111100111110 : val s111111100111110 = 0 := certify s111111100111110 (by decide +kernel)
def s1111111001111110 := child s111111100111111 true
def s1111111001111111 := child s111111100111111 false
set_option maxHeartbeats 0 in
theorem ts1111111001111110 : val s1111111001111110 = 0 := certify s1111111001111110 (by decide +kernel)
def s11111110011111110 := child s1111111001111111 true
def s11111110011111111 := child s1111111001111111 false
set_option maxHeartbeats 0 in
theorem ts11111110011111110 : val s11111110011111110 = 6 := certify s11111110011111110 (by decide +kernel)
def s111111100111111110 := child s11111110011111111 true
def s111111100111111111 := child s11111110011111111 false
set_option maxHeartbeats 0 in
theorem ts111111100111111110 : val s111111100111111110 = 12 := certify s111111100111111110 (by decide +kernel)
def s1111111001111111110 := child s111111100111111111 true
def s1111111001111111111 := child s111111100111111111 false
set_option maxHeartbeats 0 in
theorem ts1111111001111111110 : val s1111111001111111110 = 8 := certify s1111111001111111110 (by decide +kernel)
def s11111110011111111110 := child s1111111001111111111 true
def s11111110011111111111 := child s1111111001111111111 false
set_option maxHeartbeats 0 in
theorem ts11111110011111111110 : val s11111110011111111110 = 6 := certify s11111110011111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111110011111111111 : val s11111110011111111111 = 8 := certify s11111110011111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111001111111111 : val s1111111001111111111 = 14 := combine (s := s1111111001111111111) (by decide +kernel) ts11111110011111111110 ts11111110011111111111
set_option maxHeartbeats 0 in
theorem ts111111100111111111 : val s111111100111111111 = 22 := combine (s := s111111100111111111) (by decide +kernel) ts1111111001111111110 ts1111111001111111111
set_option maxHeartbeats 0 in
theorem ts11111110011111111 : val s11111110011111111 = 34 := combine (s := s11111110011111111) (by decide +kernel) ts111111100111111110 ts111111100111111111
set_option maxHeartbeats 0 in
theorem ts1111111001111111 : val s1111111001111111 = 40 := combine (s := s1111111001111111) (by decide +kernel) ts11111110011111110 ts11111110011111111
set_option maxHeartbeats 0 in
theorem ts111111100111111 : val s111111100111111 = 40 := combine (s := s111111100111111) (by decide +kernel) ts1111111001111110 ts1111111001111111
set_option maxHeartbeats 0 in
theorem ts11111110011111 : val s11111110011111 = 40 := combine (s := s11111110011111) (by decide +kernel) ts111111100111110 ts111111100111111
set_option maxHeartbeats 0 in
theorem ts1111111001111 : val s1111111001111 = 40 := combine (s := s1111111001111) (by decide +kernel) ts11111110011110 ts11111110011111
set_option maxHeartbeats 0 in
theorem ts111111100111 : val s111111100111 = 40 := combine (s := s111111100111) (by decide +kernel) ts1111111001110 ts1111111001111
set_option maxHeartbeats 0 in
theorem ts11111110011 : val s11111110011 = 40 := combine (s := s11111110011) (by decide +kernel) ts111111100110 ts111111100111
set_option maxHeartbeats 0 in
theorem ts1111111001 : val s1111111001 = 40 := combine (s := s1111111001) (by decide +kernel) ts11111110010 ts11111110011
set_option maxHeartbeats 0 in
theorem ts111111100 : val s111111100 = 40 := combine (s := s111111100) (by decide +kernel) ts1111111000 ts1111111001
def s1111111010 := child s111111101 true
def s1111111011 := child s111111101 false
def s11111110100 := child s1111111010 true
def s11111110101 := child s1111111010 false
set_option maxHeartbeats 0 in
theorem ts11111110100 : val s11111110100 = 15 := certify s11111110100 (by decide +kernel)
def s111111101010 := child s11111110101 true
def s111111101011 := child s11111110101 false
set_option maxHeartbeats 0 in
theorem ts111111101010 : val s111111101010 = 0 := certify s111111101010 (by decide +kernel)
def s1111111010110 := child s111111101011 true
def s1111111010111 := child s111111101011 false
set_option maxHeartbeats 0 in
theorem ts1111111010110 : val s1111111010110 = 9 := certify s1111111010110 (by decide +kernel)
def s11111110101110 := child s1111111010111 true
def s11111110101111 := child s1111111010111 false
set_option maxHeartbeats 0 in
theorem ts11111110101110 : val s11111110101110 = 0 := certify s11111110101110 (by decide +kernel)
def s111111101011110 := child s11111110101111 true
def s111111101011111 := child s11111110101111 false
set_option maxHeartbeats 0 in
theorem ts111111101011110 : val s111111101011110 = 9 := certify s111111101011110 (by decide +kernel)
def s1111111010111110 := child s111111101011111 true
def s1111111010111111 := child s111111101011111 false
set_option maxHeartbeats 0 in
theorem ts1111111010111110 : val s1111111010111110 = 0 := certify s1111111010111110 (by decide +kernel)
def s11111110101111110 := child s1111111010111111 true
def s11111110101111111 := child s1111111010111111 false
set_option maxHeartbeats 0 in
theorem ts11111110101111110 : val s11111110101111110 = 3 := certify s11111110101111110 (by decide +kernel)
def s111111101011111110 := child s11111110101111111 true
def s111111101011111111 := child s11111110101111111 false
set_option maxHeartbeats 0 in
theorem ts111111101011111110 : val s111111101011111110 = 3 := certify s111111101011111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111101011111111 : val s111111101011111111 = 6 := certify s111111101011111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111110101111111 : val s11111110101111111 = 9 := combine (s := s11111110101111111) (by decide +kernel) ts111111101011111110 ts111111101011111111
set_option maxHeartbeats 0 in
theorem ts1111111010111111 : val s1111111010111111 = 12 := combine (s := s1111111010111111) (by decide +kernel) ts11111110101111110 ts11111110101111111
set_option maxHeartbeats 0 in
theorem ts111111101011111 : val s111111101011111 = 12 := combine (s := s111111101011111) (by decide +kernel) ts1111111010111110 ts1111111010111111
set_option maxHeartbeats 0 in
theorem ts11111110101111 : val s11111110101111 = 21 := combine (s := s11111110101111) (by decide +kernel) ts111111101011110 ts111111101011111
set_option maxHeartbeats 0 in
theorem ts1111111010111 : val s1111111010111 = 21 := combine (s := s1111111010111) (by decide +kernel) ts11111110101110 ts11111110101111
set_option maxHeartbeats 0 in
theorem ts111111101011 : val s111111101011 = 30 := combine (s := s111111101011) (by decide +kernel) ts1111111010110 ts1111111010111
set_option maxHeartbeats 0 in
theorem ts11111110101 : val s11111110101 = 30 := combine (s := s11111110101) (by decide +kernel) ts111111101010 ts111111101011
set_option maxHeartbeats 0 in
theorem ts1111111010 : val s1111111010 = 45 := combine (s := s1111111010) (by decide +kernel) ts11111110100 ts11111110101
def s11111110110 := child s1111111011 true
def s11111110111 := child s1111111011 false
def s111111101100 := child s11111110110 true
def s111111101101 := child s11111110110 false
set_option maxHeartbeats 0 in
theorem ts111111101100 : val s111111101100 = 0 := certify s111111101100 (by decide +kernel)
def s1111111011010 := child s111111101101 true
def s1111111011011 := child s111111101101 false
set_option maxHeartbeats 0 in
theorem ts1111111011010 : val s1111111011010 = 9 := certify s1111111011010 (by decide +kernel)
def s11111110110110 := child s1111111011011 true
def s11111110110111 := child s1111111011011 false
set_option maxHeartbeats 0 in
theorem ts11111110110110 : val s11111110110110 = 9 := certify s11111110110110 (by decide +kernel)
def s111111101101110 := child s11111110110111 true
def s111111101101111 := child s11111110110111 false
set_option maxHeartbeats 0 in
theorem ts111111101101110 : val s111111101101110 = 0 := certify s111111101101110 (by decide +kernel)
def s1111111011011110 := child s111111101101111 true
def s1111111011011111 := child s111111101101111 false
set_option maxHeartbeats 0 in
theorem ts1111111011011110 : val s1111111011011110 = 0 := certify s1111111011011110 (by decide +kernel)
def s11111110110111110 := child s1111111011011111 true
def s11111110110111111 := child s1111111011011111 false
set_option maxHeartbeats 0 in
theorem ts11111110110111110 : val s11111110110111110 = 3 := certify s11111110110111110 (by decide +kernel)
def s111111101101111110 := child s11111110110111111 true
def s111111101101111111 := child s11111110110111111 false
set_option maxHeartbeats 0 in
theorem ts111111101101111110 : val s111111101101111110 = 3 := certify s111111101101111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111101101111111 : val s111111101101111111 = 6 := certify s111111101101111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111110110111111 : val s11111110110111111 = 9 := combine (s := s11111110110111111) (by decide +kernel) ts111111101101111110 ts111111101101111111
set_option maxHeartbeats 0 in
theorem ts1111111011011111 : val s1111111011011111 = 12 := combine (s := s1111111011011111) (by decide +kernel) ts11111110110111110 ts11111110110111111
set_option maxHeartbeats 0 in
theorem ts111111101101111 : val s111111101101111 = 12 := combine (s := s111111101101111) (by decide +kernel) ts1111111011011110 ts1111111011011111
set_option maxHeartbeats 0 in
theorem ts11111110110111 : val s11111110110111 = 12 := combine (s := s11111110110111) (by decide +kernel) ts111111101101110 ts111111101101111
set_option maxHeartbeats 0 in
theorem ts1111111011011 : val s1111111011011 = 21 := combine (s := s1111111011011) (by decide +kernel) ts11111110110110 ts11111110110111
set_option maxHeartbeats 0 in
theorem ts111111101101 : val s111111101101 = 30 := combine (s := s111111101101) (by decide +kernel) ts1111111011010 ts1111111011011
set_option maxHeartbeats 0 in
theorem ts11111110110 : val s11111110110 = 30 := combine (s := s11111110110) (by decide +kernel) ts111111101100 ts111111101101
def s111111101110 := child s11111110111 true
def s111111101111 := child s11111110111 false
def s1111111011100 := child s111111101110 true
def s1111111011101 := child s111111101110 false
set_option maxHeartbeats 0 in
theorem ts1111111011100 : val s1111111011100 = 9 := certify s1111111011100 (by decide +kernel)
def s11111110111010 := child s1111111011101 true
def s11111110111011 := child s1111111011101 false
set_option maxHeartbeats 0 in
theorem ts11111110111010 : val s11111110111010 = 9 := certify s11111110111010 (by decide +kernel)
def s111111101110110 := child s11111110111011 true
def s111111101110111 := child s11111110111011 false
set_option maxHeartbeats 0 in
theorem ts111111101110110 : val s111111101110110 = 4 := certify s111111101110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111101110111 : val s111111101110111 = 4 := certify s111111101110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111110111011 : val s11111110111011 = 8 := combine (s := s11111110111011) (by decide +kernel) ts111111101110110 ts111111101110111
set_option maxHeartbeats 0 in
theorem ts1111111011101 : val s1111111011101 = 17 := combine (s := s1111111011101) (by decide +kernel) ts11111110111010 ts11111110111011
set_option maxHeartbeats 0 in
theorem ts111111101110 : val s111111101110 = 26 := combine (s := s111111101110) (by decide +kernel) ts1111111011100 ts1111111011101
def s1111111011110 := child s111111101111 true
def s1111111011111 := child s111111101111 false
def s11111110111100 := child s1111111011110 true
def s11111110111101 := child s1111111011110 false
set_option maxHeartbeats 0 in
theorem ts11111110111100 : val s11111110111100 = 0 := certify s11111110111100 (by decide +kernel)
def s111111101111010 := child s11111110111101 true
def s111111101111011 := child s11111110111101 false
set_option maxHeartbeats 0 in
theorem ts111111101111010 : val s111111101111010 = 0 := certify s111111101111010 (by decide +kernel)
def s1111111011110110 := child s111111101111011 true
def s1111111011110111 := child s111111101111011 false
set_option maxHeartbeats 0 in
theorem ts1111111011110110 : val s1111111011110110 = 0 := certify s1111111011110110 (by decide +kernel)
def s11111110111101110 := child s1111111011110111 true
def s11111110111101111 := child s1111111011110111 false
set_option maxHeartbeats 0 in
theorem ts11111110111101110 : val s11111110111101110 = 3 := certify s11111110111101110 (by decide +kernel)
def s111111101111011110 := child s11111110111101111 true
def s111111101111011111 := child s11111110111101111 false
set_option maxHeartbeats 0 in
theorem ts111111101111011110 : val s111111101111011110 = 3 := certify s111111101111011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111101111011111 : val s111111101111011111 = 6 := certify s111111101111011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111110111101111 : val s11111110111101111 = 9 := combine (s := s11111110111101111) (by decide +kernel) ts111111101111011110 ts111111101111011111
set_option maxHeartbeats 0 in
theorem ts1111111011110111 : val s1111111011110111 = 12 := combine (s := s1111111011110111) (by decide +kernel) ts11111110111101110 ts11111110111101111
set_option maxHeartbeats 0 in
theorem ts111111101111011 : val s111111101111011 = 12 := combine (s := s111111101111011) (by decide +kernel) ts1111111011110110 ts1111111011110111
set_option maxHeartbeats 0 in
theorem ts11111110111101 : val s11111110111101 = 12 := combine (s := s11111110111101) (by decide +kernel) ts111111101111010 ts111111101111011
set_option maxHeartbeats 0 in
theorem ts1111111011110 : val s1111111011110 = 12 := combine (s := s1111111011110) (by decide +kernel) ts11111110111100 ts11111110111101
def s11111110111110 := child s1111111011111 true
def s11111110111111 := child s1111111011111 false
def s111111101111100 := child s11111110111110 true
def s111111101111101 := child s11111110111110 false
set_option maxHeartbeats 0 in
theorem ts111111101111100 : val s111111101111100 = 4 := certify s111111101111100 (by decide +kernel)
def s1111111011111010 := child s111111101111101 true
def s1111111011111011 := child s111111101111101 false
set_option maxHeartbeats 0 in
theorem ts1111111011111010 : val s1111111011111010 = 0 := certify s1111111011111010 (by decide +kernel)
def s11111110111110110 := child s1111111011111011 true
def s11111110111110111 := child s1111111011111011 false
set_option maxHeartbeats 0 in
theorem ts11111110111110110 : val s11111110111110110 = 1 := certify s11111110111110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111110111110111 : val s11111110111110111 = 3 := certify s11111110111110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111011111011 : val s1111111011111011 = 4 := combine (s := s1111111011111011) (by decide +kernel) ts11111110111110110 ts11111110111110111
set_option maxHeartbeats 0 in
theorem ts111111101111101 : val s111111101111101 = 4 := combine (s := s111111101111101) (by decide +kernel) ts1111111011111010 ts1111111011111011
set_option maxHeartbeats 0 in
theorem ts11111110111110 : val s11111110111110 = 8 := combine (s := s11111110111110) (by decide +kernel) ts111111101111100 ts111111101111101
def s111111101111110 := child s11111110111111 true
def s111111101111111 := child s11111110111111 false
def s1111111011111100 := child s111111101111110 true
def s1111111011111101 := child s111111101111110 false
set_option maxHeartbeats 0 in
theorem ts1111111011111100 : val s1111111011111100 = 0 := certify s1111111011111100 (by decide +kernel)
def s11111110111111010 := child s1111111011111101 true
def s11111110111111011 := child s1111111011111101 false
set_option maxHeartbeats 0 in
theorem ts11111110111111010 : val s11111110111111010 = 1 := certify s11111110111111010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111110111111011 : val s11111110111111011 = 3 := certify s11111110111111011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111011111101 : val s1111111011111101 = 4 := combine (s := s1111111011111101) (by decide +kernel) ts11111110111111010 ts11111110111111011
set_option maxHeartbeats 0 in
theorem ts111111101111110 : val s111111101111110 = 4 := combine (s := s111111101111110) (by decide +kernel) ts1111111011111100 ts1111111011111101
def s1111111011111110 := child s111111101111111 true
def s1111111011111111 := child s111111101111111 false
def s11111110111111100 := child s1111111011111110 true
def s11111110111111101 := child s1111111011111110 false
set_option maxHeartbeats 0 in
theorem ts11111110111111100 : val s11111110111111100 = 0 := certify s11111110111111100 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111110111111101 : val s11111110111111101 = 2 := certify s11111110111111101 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111011111110 : val s1111111011111110 = 2 := combine (s := s1111111011111110) (by decide +kernel) ts11111110111111100 ts11111110111111101
def s11111110111111110 := child s1111111011111111 true
def s11111110111111111 := child s1111111011111111 false
set_option maxHeartbeats 0 in
theorem ts11111110111111110 : val s11111110111111110 = 2 := certify s11111110111111110 (by decide +kernel)
def s111111101111111110 := child s11111110111111111 true
def s111111101111111111 := child s11111110111111111 false
set_option maxHeartbeats 0 in
theorem ts111111101111111110 : val s111111101111111110 = 5 := certify s111111101111111110 (by decide +kernel)
def s1111111011111111110 := child s111111101111111111 true
def s1111111011111111111 := child s111111101111111111 false
set_option maxHeartbeats 0 in
theorem ts1111111011111111110 : val s1111111011111111110 = 2 := certify s1111111011111111110 (by decide +kernel)
def s11111110111111111110 := child s1111111011111111111 true
def s11111110111111111111 := child s1111111011111111111 false
set_option maxHeartbeats 0 in
theorem ts11111110111111111110 : val s11111110111111111110 = 2 := certify s11111110111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111110111111111111 : val s11111110111111111111 = 0 := certify s11111110111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111011111111111 : val s1111111011111111111 = 2 := combine (s := s1111111011111111111) (by decide +kernel) ts11111110111111111110 ts11111110111111111111
set_option maxHeartbeats 0 in
theorem ts111111101111111111 : val s111111101111111111 = 4 := combine (s := s111111101111111111) (by decide +kernel) ts1111111011111111110 ts1111111011111111111
set_option maxHeartbeats 0 in
theorem ts11111110111111111 : val s11111110111111111 = 9 := combine (s := s11111110111111111) (by decide +kernel) ts111111101111111110 ts111111101111111111
set_option maxHeartbeats 0 in
theorem ts1111111011111111 : val s1111111011111111 = 11 := combine (s := s1111111011111111) (by decide +kernel) ts11111110111111110 ts11111110111111111
set_option maxHeartbeats 0 in
theorem ts111111101111111 : val s111111101111111 = 13 := combine (s := s111111101111111) (by decide +kernel) ts1111111011111110 ts1111111011111111
set_option maxHeartbeats 0 in
theorem ts11111110111111 : val s11111110111111 = 17 := combine (s := s11111110111111) (by decide +kernel) ts111111101111110 ts111111101111111
set_option maxHeartbeats 0 in
theorem ts1111111011111 : val s1111111011111 = 25 := combine (s := s1111111011111) (by decide +kernel) ts11111110111110 ts11111110111111
set_option maxHeartbeats 0 in
theorem ts111111101111 : val s111111101111 = 37 := combine (s := s111111101111) (by decide +kernel) ts1111111011110 ts1111111011111
set_option maxHeartbeats 0 in
theorem ts11111110111 : val s11111110111 = 63 := combine (s := s11111110111) (by decide +kernel) ts111111101110 ts111111101111
set_option maxHeartbeats 0 in
theorem ts1111111011 : val s1111111011 = 93 := combine (s := s1111111011) (by decide +kernel) ts11111110110 ts11111110111
set_option maxHeartbeats 0 in
theorem ts111111101 : val s111111101 = 138 := combine (s := s111111101) (by decide +kernel) ts1111111010 ts1111111011
set_option maxHeartbeats 0 in
theorem ts11111110 : val s11111110 = 178 := combine (s := s11111110) (by decide +kernel) ts111111100 ts111111101
def s111111110 := child s11111111 true
def s111111111 := child s11111111 false
def s1111111100 := child s111111110 true
def s1111111101 := child s111111110 false
def s11111111000 := child s1111111100 true
def s11111111001 := child s1111111100 false
set_option maxHeartbeats 0 in
theorem ts11111111000 : val s11111111000 = 3 := certify s11111111000 (by decide +kernel)
def s111111110010 := child s11111111001 true
def s111111110011 := child s11111111001 false
set_option maxHeartbeats 0 in
theorem ts111111110010 : val s111111110010 = 0 := certify s111111110010 (by decide +kernel)
def s1111111100110 := child s111111110011 true
def s1111111100111 := child s111111110011 false
set_option maxHeartbeats 0 in
theorem ts1111111100110 : val s1111111100110 = 1 := certify s1111111100110 (by decide +kernel)
def s11111111001110 := child s1111111100111 true
def s11111111001111 := child s1111111100111 false
set_option maxHeartbeats 0 in
theorem ts11111111001110 : val s11111111001110 = 0 := certify s11111111001110 (by decide +kernel)
def s111111110011110 := child s11111111001111 true
def s111111110011111 := child s11111111001111 false
set_option maxHeartbeats 0 in
theorem ts111111110011110 : val s111111110011110 = 2 := certify s111111110011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111110011111 : val s111111110011111 = 2 := certify s111111110011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111001111 : val s11111111001111 = 4 := combine (s := s11111111001111) (by decide +kernel) ts111111110011110 ts111111110011111
set_option maxHeartbeats 0 in
theorem ts1111111100111 : val s1111111100111 = 4 := combine (s := s1111111100111) (by decide +kernel) ts11111111001110 ts11111111001111
set_option maxHeartbeats 0 in
theorem ts111111110011 : val s111111110011 = 5 := combine (s := s111111110011) (by decide +kernel) ts1111111100110 ts1111111100111
set_option maxHeartbeats 0 in
theorem ts11111111001 : val s11111111001 = 5 := combine (s := s11111111001) (by decide +kernel) ts111111110010 ts111111110011
set_option maxHeartbeats 0 in
theorem ts1111111100 : val s1111111100 = 8 := combine (s := s1111111100) (by decide +kernel) ts11111111000 ts11111111001
def s11111111010 := child s1111111101 true
def s11111111011 := child s1111111101 false
def s111111110100 := child s11111111010 true
def s111111110101 := child s11111111010 false
set_option maxHeartbeats 0 in
theorem ts111111110100 : val s111111110100 = 0 := certify s111111110100 (by decide +kernel)
def s1111111101010 := child s111111110101 true
def s1111111101011 := child s111111110101 false
set_option maxHeartbeats 0 in
theorem ts1111111101010 : val s1111111101010 = 1 := certify s1111111101010 (by decide +kernel)
def s11111111010110 := child s1111111101011 true
def s11111111010111 := child s1111111101011 false
set_option maxHeartbeats 0 in
theorem ts11111111010110 : val s11111111010110 = 2 := certify s11111111010110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111010111 : val s11111111010111 = 2 := certify s11111111010111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111101011 : val s1111111101011 = 4 := combine (s := s1111111101011) (by decide +kernel) ts11111111010110 ts11111111010111
set_option maxHeartbeats 0 in
theorem ts111111110101 : val s111111110101 = 5 := combine (s := s111111110101) (by decide +kernel) ts1111111101010 ts1111111101011
set_option maxHeartbeats 0 in
theorem ts11111111010 : val s11111111010 = 5 := combine (s := s11111111010) (by decide +kernel) ts111111110100 ts111111110101
def s111111110110 := child s11111111011 true
def s111111110111 := child s11111111011 false
def s1111111101100 := child s111111110110 true
def s1111111101101 := child s111111110110 false
set_option maxHeartbeats 0 in
theorem ts1111111101100 : val s1111111101100 = 2 := certify s1111111101100 (by decide +kernel)
def s11111111011010 := child s1111111101101 true
def s11111111011011 := child s1111111101101 false
set_option maxHeartbeats 0 in
theorem ts11111111011010 : val s11111111011010 = 4 := certify s11111111011010 (by decide +kernel)
def s111111110110110 := child s11111111011011 true
def s111111110110111 := child s11111111011011 false
set_option maxHeartbeats 0 in
theorem ts111111110110110 : val s111111110110110 = 4 := certify s111111110110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111110110111 : val s111111110110111 = 4 := certify s111111110110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111011011 : val s11111111011011 = 8 := combine (s := s11111111011011) (by decide +kernel) ts111111110110110 ts111111110110111
set_option maxHeartbeats 0 in
theorem ts1111111101101 : val s1111111101101 = 12 := combine (s := s1111111101101) (by decide +kernel) ts11111111011010 ts11111111011011
set_option maxHeartbeats 0 in
theorem ts111111110110 : val s111111110110 = 14 := combine (s := s111111110110) (by decide +kernel) ts1111111101100 ts1111111101101
def s1111111101110 := child s111111110111 true
def s1111111101111 := child s111111110111 false
set_option maxHeartbeats 0 in
theorem ts1111111101110 : val s1111111101110 = 2 := certify s1111111101110 (by decide +kernel)
def s11111111011110 := child s1111111101111 true
def s11111111011111 := child s1111111101111 false
def s111111110111100 := child s11111111011110 true
def s111111110111101 := child s11111111011110 false
set_option maxHeartbeats 0 in
theorem ts111111110111100 : val s111111110111100 = 4 := certify s111111110111100 (by decide +kernel)
def s1111111101111010 := child s111111110111101 true
def s1111111101111011 := child s111111110111101 false
set_option maxHeartbeats 0 in
theorem ts1111111101111010 : val s1111111101111010 = 0 := certify s1111111101111010 (by decide +kernel)
def s11111111011110110 := child s1111111101111011 true
def s11111111011110111 := child s1111111101111011 false
set_option maxHeartbeats 0 in
theorem ts11111111011110110 : val s11111111011110110 = 0 := certify s11111111011110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111011110111 : val s11111111011110111 = 4 := certify s11111111011110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111101111011 : val s1111111101111011 = 4 := combine (s := s1111111101111011) (by decide +kernel) ts11111111011110110 ts11111111011110111
set_option maxHeartbeats 0 in
theorem ts111111110111101 : val s111111110111101 = 4 := combine (s := s111111110111101) (by decide +kernel) ts1111111101111010 ts1111111101111011
set_option maxHeartbeats 0 in
theorem ts11111111011110 : val s11111111011110 = 8 := combine (s := s11111111011110) (by decide +kernel) ts111111110111100 ts111111110111101
def s111111110111110 := child s11111111011111 true
def s111111110111111 := child s11111111011111 false
def s1111111101111100 := child s111111110111110 true
def s1111111101111101 := child s111111110111110 false
set_option maxHeartbeats 0 in
theorem ts1111111101111100 : val s1111111101111100 = 0 := certify s1111111101111100 (by decide +kernel)
def s11111111011111010 := child s1111111101111101 true
def s11111111011111011 := child s1111111101111101 false
set_option maxHeartbeats 0 in
theorem ts11111111011111010 : val s11111111011111010 = 0 := certify s11111111011111010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111011111011 : val s11111111011111011 = 4 := certify s11111111011111011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111101111101 : val s1111111101111101 = 4 := combine (s := s1111111101111101) (by decide +kernel) ts11111111011111010 ts11111111011111011
set_option maxHeartbeats 0 in
theorem ts111111110111110 : val s111111110111110 = 4 := combine (s := s111111110111110) (by decide +kernel) ts1111111101111100 ts1111111101111101
def s1111111101111110 := child s111111110111111 true
def s1111111101111111 := child s111111110111111 false
def s11111111011111100 := child s1111111101111110 true
def s11111111011111101 := child s1111111101111110 false
set_option maxHeartbeats 0 in
theorem ts11111111011111100 : val s11111111011111100 = 0 := certify s11111111011111100 (by decide +kernel)
def s111111110111111010 := child s11111111011111101 true
def s111111110111111011 := child s11111111011111101 false
set_option maxHeartbeats 0 in
theorem ts111111110111111010 : val s111111110111111010 = 3 := certify s111111110111111010 (by decide +kernel)
def s1111111101111110110 := child s111111110111111011 true
def s1111111101111110111 := child s111111110111111011 false
set_option maxHeartbeats 0 in
theorem ts1111111101111110110 : val s1111111101111110110 = 2 := certify s1111111101111110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111101111110111 : val s1111111101111110111 = 7 := certify s1111111101111110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111110111111011 : val s111111110111111011 = 9 := combine (s := s111111110111111011) (by decide +kernel) ts1111111101111110110 ts1111111101111110111
set_option maxHeartbeats 0 in
theorem ts11111111011111101 : val s11111111011111101 = 12 := combine (s := s11111111011111101) (by decide +kernel) ts111111110111111010 ts111111110111111011
set_option maxHeartbeats 0 in
theorem ts1111111101111110 : val s1111111101111110 = 12 := combine (s := s1111111101111110) (by decide +kernel) ts11111111011111100 ts11111111011111101
def s11111111011111110 := child s1111111101111111 true
def s11111111011111111 := child s1111111101111111 false
set_option maxHeartbeats 0 in
theorem ts11111111011111110 : val s11111111011111110 = 2 := certify s11111111011111110 (by decide +kernel)
def s111111110111111110 := child s11111111011111111 true
def s111111110111111111 := child s11111111011111111 false
set_option maxHeartbeats 0 in
theorem ts111111110111111110 : val s111111110111111110 = 5 := certify s111111110111111110 (by decide +kernel)
def s1111111101111111110 := child s111111110111111111 true
def s1111111101111111111 := child s111111110111111111 false
set_option maxHeartbeats 0 in
theorem ts1111111101111111110 : val s1111111101111111110 = 2 := certify s1111111101111111110 (by decide +kernel)
def s11111111011111111110 := child s1111111101111111111 true
def s11111111011111111111 := child s1111111101111111111 false
set_option maxHeartbeats 0 in
theorem ts11111111011111111110 : val s11111111011111111110 = 2 := certify s11111111011111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111011111111111 : val s11111111011111111111 = 0 := certify s11111111011111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111101111111111 : val s1111111101111111111 = 2 := combine (s := s1111111101111111111) (by decide +kernel) ts11111111011111111110 ts11111111011111111111
set_option maxHeartbeats 0 in
theorem ts111111110111111111 : val s111111110111111111 = 4 := combine (s := s111111110111111111) (by decide +kernel) ts1111111101111111110 ts1111111101111111111
set_option maxHeartbeats 0 in
theorem ts11111111011111111 : val s11111111011111111 = 9 := combine (s := s11111111011111111) (by decide +kernel) ts111111110111111110 ts111111110111111111
set_option maxHeartbeats 0 in
theorem ts1111111101111111 : val s1111111101111111 = 11 := combine (s := s1111111101111111) (by decide +kernel) ts11111111011111110 ts11111111011111111
set_option maxHeartbeats 0 in
theorem ts111111110111111 : val s111111110111111 = 23 := combine (s := s111111110111111) (by decide +kernel) ts1111111101111110 ts1111111101111111
set_option maxHeartbeats 0 in
theorem ts11111111011111 : val s11111111011111 = 27 := combine (s := s11111111011111) (by decide +kernel) ts111111110111110 ts111111110111111
set_option maxHeartbeats 0 in
theorem ts1111111101111 : val s1111111101111 = 35 := combine (s := s1111111101111) (by decide +kernel) ts11111111011110 ts11111111011111
set_option maxHeartbeats 0 in
theorem ts111111110111 : val s111111110111 = 37 := combine (s := s111111110111) (by decide +kernel) ts1111111101110 ts1111111101111
set_option maxHeartbeats 0 in
theorem ts11111111011 : val s11111111011 = 51 := combine (s := s11111111011) (by decide +kernel) ts111111110110 ts111111110111
set_option maxHeartbeats 0 in
theorem ts1111111101 : val s1111111101 = 56 := combine (s := s1111111101) (by decide +kernel) ts11111111010 ts11111111011
set_option maxHeartbeats 0 in
theorem ts111111110 : val s111111110 = 64 := combine (s := s111111110) (by decide +kernel) ts1111111100 ts1111111101
def s1111111110 := child s111111111 true
def s1111111111 := child s111111111 false
def s11111111100 := child s1111111110 true
def s11111111101 := child s1111111110 false
def s111111111000 := child s11111111100 true
def s111111111001 := child s11111111100 false
set_option maxHeartbeats 0 in
theorem ts111111111000 : val s111111111000 = 0 := certify s111111111000 (by decide +kernel)
def s1111111110010 := child s111111111001 true
def s1111111110011 := child s111111111001 false
set_option maxHeartbeats 0 in
theorem ts1111111110010 : val s1111111110010 = 4 := certify s1111111110010 (by decide +kernel)
def s11111111100110 := child s1111111110011 true
def s11111111100111 := child s1111111110011 false
set_option maxHeartbeats 0 in
theorem ts11111111100110 : val s11111111100110 = 2 := certify s11111111100110 (by decide +kernel)
def s111111111001110 := child s11111111100111 true
def s111111111001111 := child s11111111100111 false
set_option maxHeartbeats 0 in
theorem ts111111111001110 : val s111111111001110 = 0 := certify s111111111001110 (by decide +kernel)
def s1111111110011110 := child s111111111001111 true
def s1111111110011111 := child s111111111001111 false
set_option maxHeartbeats 0 in
theorem ts1111111110011110 : val s1111111110011110 = 4 := certify s1111111110011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111110011111 : val s1111111110011111 = 4 := certify s1111111110011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111001111 : val s111111111001111 = 8 := combine (s := s111111111001111) (by decide +kernel) ts1111111110011110 ts1111111110011111
set_option maxHeartbeats 0 in
theorem ts11111111100111 : val s11111111100111 = 8 := combine (s := s11111111100111) (by decide +kernel) ts111111111001110 ts111111111001111
set_option maxHeartbeats 0 in
theorem ts1111111110011 : val s1111111110011 = 10 := combine (s := s1111111110011) (by decide +kernel) ts11111111100110 ts11111111100111
set_option maxHeartbeats 0 in
theorem ts111111111001 : val s111111111001 = 14 := combine (s := s111111111001) (by decide +kernel) ts1111111110010 ts1111111110011
set_option maxHeartbeats 0 in
theorem ts11111111100 : val s11111111100 = 14 := combine (s := s11111111100) (by decide +kernel) ts111111111000 ts111111111001
def s111111111010 := child s11111111101 true
def s111111111011 := child s11111111101 false
def s1111111110100 := child s111111111010 true
def s1111111110101 := child s111111111010 false
set_option maxHeartbeats 0 in
theorem ts1111111110100 : val s1111111110100 = 2 := certify s1111111110100 (by decide +kernel)
def s11111111101010 := child s1111111110101 true
def s11111111101011 := child s1111111110101 false
set_option maxHeartbeats 0 in
theorem ts11111111101010 : val s11111111101010 = 1 := certify s11111111101010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111101011 : val s11111111101011 = 2 := certify s11111111101011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111110101 : val s1111111110101 = 3 := combine (s := s1111111110101) (by decide +kernel) ts11111111101010 ts11111111101011
set_option maxHeartbeats 0 in
theorem ts111111111010 : val s111111111010 = 5 := combine (s := s111111111010) (by decide +kernel) ts1111111110100 ts1111111110101
def s1111111110110 := child s111111111011 true
def s1111111110111 := child s111111111011 false
def s11111111101100 := child s1111111110110 true
def s11111111101101 := child s1111111110110 false
set_option maxHeartbeats 0 in
theorem ts11111111101100 : val s11111111101100 = 0 := certify s11111111101100 (by decide +kernel)
def s111111111011010 := child s11111111101101 true
def s111111111011011 := child s11111111101101 false
set_option maxHeartbeats 0 in
theorem ts111111111011010 : val s111111111011010 = 0 := certify s111111111011010 (by decide +kernel)
def s1111111110110110 := child s111111111011011 true
def s1111111110110111 := child s111111111011011 false
set_option maxHeartbeats 0 in
theorem ts1111111110110110 : val s1111111110110110 = 4 := certify s1111111110110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111110110111 : val s1111111110110111 = 4 := certify s1111111110110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111011011 : val s111111111011011 = 8 := combine (s := s111111111011011) (by decide +kernel) ts1111111110110110 ts1111111110110111
set_option maxHeartbeats 0 in
theorem ts11111111101101 : val s11111111101101 = 8 := combine (s := s11111111101101) (by decide +kernel) ts111111111011010 ts111111111011011
set_option maxHeartbeats 0 in
theorem ts1111111110110 : val s1111111110110 = 8 := combine (s := s1111111110110) (by decide +kernel) ts11111111101100 ts11111111101101
def s11111111101110 := child s1111111110111 true
def s11111111101111 := child s1111111110111 false
set_option maxHeartbeats 0 in
theorem ts11111111101110 : val s11111111101110 = 2 := certify s11111111101110 (by decide +kernel)
def s111111111011110 := child s11111111101111 true
def s111111111011111 := child s11111111101111 false
def s1111111110111100 := child s111111111011110 true
def s1111111110111101 := child s111111111011110 false
set_option maxHeartbeats 0 in
theorem ts1111111110111100 : val s1111111110111100 = 0 := certify s1111111110111100 (by decide +kernel)
def s11111111101111010 := child s1111111110111101 true
def s11111111101111011 := child s1111111110111101 false
set_option maxHeartbeats 0 in
theorem ts11111111101111010 : val s11111111101111010 = 3 := certify s11111111101111010 (by decide +kernel)
def s111111111011110110 := child s11111111101111011 true
def s111111111011110111 := child s11111111101111011 false
set_option maxHeartbeats 0 in
theorem ts111111111011110110 : val s111111111011110110 = 0 := certify s111111111011110110 (by decide +kernel)
def s1111111110111101110 := child s111111111011110111 true
def s1111111110111101111 := child s111111111011110111 false
set_option maxHeartbeats 0 in
theorem ts1111111110111101110 : val s1111111110111101110 = 3 := certify s1111111110111101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111110111101111 : val s1111111110111101111 = 6 := certify s1111111110111101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111011110111 : val s111111111011110111 = 9 := combine (s := s111111111011110111) (by decide +kernel) ts1111111110111101110 ts1111111110111101111
set_option maxHeartbeats 0 in
theorem ts11111111101111011 : val s11111111101111011 = 9 := combine (s := s11111111101111011) (by decide +kernel) ts111111111011110110 ts111111111011110111
set_option maxHeartbeats 0 in
theorem ts1111111110111101 : val s1111111110111101 = 12 := combine (s := s1111111110111101) (by decide +kernel) ts11111111101111010 ts11111111101111011
set_option maxHeartbeats 0 in
theorem ts111111111011110 : val s111111111011110 = 12 := combine (s := s111111111011110) (by decide +kernel) ts1111111110111100 ts1111111110111101
def s1111111110111110 := child s111111111011111 true
def s1111111110111111 := child s111111111011111 false
def s11111111101111100 := child s1111111110111110 true
def s11111111101111101 := child s1111111110111110 false
set_option maxHeartbeats 0 in
theorem ts11111111101111100 : val s11111111101111100 = 0 := certify s11111111101111100 (by decide +kernel)
def s111111111011111010 := child s11111111101111101 true
def s111111111011111011 := child s11111111101111101 false
set_option maxHeartbeats 0 in
theorem ts111111111011111010 : val s111111111011111010 = 0 := certify s111111111011111010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111011111011 : val s111111111011111011 = 4 := certify s111111111011111011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111101111101 : val s11111111101111101 = 4 := combine (s := s11111111101111101) (by decide +kernel) ts111111111011111010 ts111111111011111011
set_option maxHeartbeats 0 in
theorem ts1111111110111110 : val s1111111110111110 = 4 := combine (s := s1111111110111110) (by decide +kernel) ts11111111101111100 ts11111111101111101
def s11111111101111110 := child s1111111110111111 true
def s11111111101111111 := child s1111111110111111 false
set_option maxHeartbeats 0 in
theorem ts11111111101111110 : val s11111111101111110 = 5 := certify s11111111101111110 (by decide +kernel)
def s111111111011111110 := child s11111111101111111 true
def s111111111011111111 := child s11111111101111111 false
set_option maxHeartbeats 0 in
theorem ts111111111011111110 : val s111111111011111110 = 2 := certify s111111111011111110 (by decide +kernel)
def s1111111110111111110 := child s111111111011111111 true
def s1111111110111111111 := child s111111111011111111 false
set_option maxHeartbeats 0 in
theorem ts1111111110111111110 : val s1111111110111111110 = 2 := certify s1111111110111111110 (by decide +kernel)
def s11111111101111111110 := child s1111111110111111111 true
def s11111111101111111111 := child s1111111110111111111 false
set_option maxHeartbeats 0 in
theorem ts11111111101111111110 : val s11111111101111111110 = 2 := certify s11111111101111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111101111111111 : val s11111111101111111111 = 0 := certify s11111111101111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111110111111111 : val s1111111110111111111 = 2 := combine (s := s1111111110111111111) (by decide +kernel) ts11111111101111111110 ts11111111101111111111
set_option maxHeartbeats 0 in
theorem ts111111111011111111 : val s111111111011111111 = 4 := combine (s := s111111111011111111) (by decide +kernel) ts1111111110111111110 ts1111111110111111111
set_option maxHeartbeats 0 in
theorem ts11111111101111111 : val s11111111101111111 = 6 := combine (s := s11111111101111111) (by decide +kernel) ts111111111011111110 ts111111111011111111
set_option maxHeartbeats 0 in
theorem ts1111111110111111 : val s1111111110111111 = 11 := combine (s := s1111111110111111) (by decide +kernel) ts11111111101111110 ts11111111101111111
set_option maxHeartbeats 0 in
theorem ts111111111011111 : val s111111111011111 = 15 := combine (s := s111111111011111) (by decide +kernel) ts1111111110111110 ts1111111110111111
set_option maxHeartbeats 0 in
theorem ts11111111101111 : val s11111111101111 = 27 := combine (s := s11111111101111) (by decide +kernel) ts111111111011110 ts111111111011111
set_option maxHeartbeats 0 in
theorem ts1111111110111 : val s1111111110111 = 29 := combine (s := s1111111110111) (by decide +kernel) ts11111111101110 ts11111111101111
set_option maxHeartbeats 0 in
theorem ts111111111011 : val s111111111011 = 37 := combine (s := s111111111011) (by decide +kernel) ts1111111110110 ts1111111110111
set_option maxHeartbeats 0 in
theorem ts11111111101 : val s11111111101 = 42 := combine (s := s11111111101) (by decide +kernel) ts111111111010 ts111111111011
set_option maxHeartbeats 0 in
theorem ts1111111110 : val s1111111110 = 56 := combine (s := s1111111110) (by decide +kernel) ts11111111100 ts11111111101
def s11111111110 := child s1111111111 true
def s11111111111 := child s1111111111 false
def s111111111100 := child s11111111110 true
def s111111111101 := child s11111111110 false
def s1111111111000 := child s111111111100 true
def s1111111111001 := child s111111111100 false
set_option maxHeartbeats 0 in
theorem ts1111111111000 : val s1111111111000 = 2 := certify s1111111111000 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111111001 : val s1111111111001 = 3 := certify s1111111111001 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111100 : val s111111111100 = 5 := combine (s := s111111111100) (by decide +kernel) ts1111111111000 ts1111111111001
def s1111111111010 := child s111111111101 true
def s1111111111011 := child s111111111101 false
def s11111111110100 := child s1111111111010 true
def s11111111110101 := child s1111111111010 false
set_option maxHeartbeats 0 in
theorem ts11111111110100 : val s11111111110100 = 0 := certify s11111111110100 (by decide +kernel)
def s111111111101010 := child s11111111110101 true
def s111111111101011 := child s11111111110101 false
set_option maxHeartbeats 0 in
theorem ts111111111101010 : val s111111111101010 = 0 := certify s111111111101010 (by decide +kernel)
def s1111111111010110 := child s111111111101011 true
def s1111111111010111 := child s111111111101011 false
set_option maxHeartbeats 0 in
theorem ts1111111111010110 : val s1111111111010110 = 4 := certify s1111111111010110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111111010111 : val s1111111111010111 = 4 := certify s1111111111010111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111101011 : val s111111111101011 = 8 := combine (s := s111111111101011) (by decide +kernel) ts1111111111010110 ts1111111111010111
set_option maxHeartbeats 0 in
theorem ts11111111110101 : val s11111111110101 = 8 := combine (s := s11111111110101) (by decide +kernel) ts111111111101010 ts111111111101011
set_option maxHeartbeats 0 in
theorem ts1111111111010 : val s1111111111010 = 8 := combine (s := s1111111111010) (by decide +kernel) ts11111111110100 ts11111111110101
def s11111111110110 := child s1111111111011 true
def s11111111110111 := child s1111111111011 false
def s111111111101100 := child s11111111110110 true
def s111111111101101 := child s11111111110110 false
set_option maxHeartbeats 0 in
theorem ts111111111101100 : val s111111111101100 = 0 := certify s111111111101100 (by decide +kernel)
def s1111111111011010 := child s111111111101101 true
def s1111111111011011 := child s111111111101101 false
set_option maxHeartbeats 0 in
theorem ts1111111111011010 : val s1111111111011010 = 0 := certify s1111111111011010 (by decide +kernel)
def s11111111110110110 := child s1111111111011011 true
def s11111111110110111 := child s1111111111011011 false
set_option maxHeartbeats 0 in
theorem ts11111111110110110 : val s11111111110110110 = 3 := certify s11111111110110110 (by decide +kernel)
def s111111111101101110 := child s11111111110110111 true
def s111111111101101111 := child s11111111110110111 false
set_option maxHeartbeats 0 in
theorem ts111111111101101110 : val s111111111101101110 = 3 := certify s111111111101101110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111101101111 : val s111111111101101111 = 6 := certify s111111111101101111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111110110111 : val s11111111110110111 = 9 := combine (s := s11111111110110111) (by decide +kernel) ts111111111101101110 ts111111111101101111
set_option maxHeartbeats 0 in
theorem ts1111111111011011 : val s1111111111011011 = 12 := combine (s := s1111111111011011) (by decide +kernel) ts11111111110110110 ts11111111110110111
set_option maxHeartbeats 0 in
theorem ts111111111101101 : val s111111111101101 = 12 := combine (s := s111111111101101) (by decide +kernel) ts1111111111011010 ts1111111111011011
set_option maxHeartbeats 0 in
theorem ts11111111110110 : val s11111111110110 = 12 := combine (s := s11111111110110) (by decide +kernel) ts111111111101100 ts111111111101101
def s111111111101110 := child s11111111110111 true
def s111111111101111 := child s11111111110111 false
set_option maxHeartbeats 0 in
theorem ts111111111101110 : val s111111111101110 = 2 := certify s111111111101110 (by decide +kernel)
def s1111111111011110 := child s111111111101111 true
def s1111111111011111 := child s111111111101111 false
def s11111111110111100 := child s1111111111011110 true
def s11111111110111101 := child s1111111111011110 false
set_option maxHeartbeats 0 in
theorem ts11111111110111100 : val s11111111110111100 = 0 := certify s11111111110111100 (by decide +kernel)
def s111111111101111010 := child s11111111110111101 true
def s111111111101111011 := child s11111111110111101 false
set_option maxHeartbeats 0 in
theorem ts111111111101111010 : val s111111111101111010 = 1 := certify s111111111101111010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111101111011 : val s111111111101111011 = 3 := certify s111111111101111011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111110111101 : val s11111111110111101 = 4 := combine (s := s11111111110111101) (by decide +kernel) ts111111111101111010 ts111111111101111011
set_option maxHeartbeats 0 in
theorem ts1111111111011110 : val s1111111111011110 = 4 := combine (s := s1111111111011110) (by decide +kernel) ts11111111110111100 ts11111111110111101
def s11111111110111110 := child s1111111111011111 true
def s11111111110111111 := child s1111111111011111 false
set_option maxHeartbeats 0 in
theorem ts11111111110111110 : val s11111111110111110 = 5 := certify s11111111110111110 (by decide +kernel)
def s111111111101111110 := child s11111111110111111 true
def s111111111101111111 := child s11111111110111111 false
set_option maxHeartbeats 0 in
theorem ts111111111101111110 : val s111111111101111110 = 2 := certify s111111111101111110 (by decide +kernel)
def s1111111111011111110 := child s111111111101111111 true
def s1111111111011111111 := child s111111111101111111 false
set_option maxHeartbeats 0 in
theorem ts1111111111011111110 : val s1111111111011111110 = 2 := certify s1111111111011111110 (by decide +kernel)
def s11111111110111111110 := child s1111111111011111111 true
def s11111111110111111111 := child s1111111111011111111 false
set_option maxHeartbeats 0 in
theorem ts11111111110111111110 : val s11111111110111111110 = 2 := certify s11111111110111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111110111111111 : val s11111111110111111111 = 0 := certify s11111111110111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111111011111111 : val s1111111111011111111 = 2 := combine (s := s1111111111011111111) (by decide +kernel) ts11111111110111111110 ts11111111110111111111
set_option maxHeartbeats 0 in
theorem ts111111111101111111 : val s111111111101111111 = 4 := combine (s := s111111111101111111) (by decide +kernel) ts1111111111011111110 ts1111111111011111111
set_option maxHeartbeats 0 in
theorem ts11111111110111111 : val s11111111110111111 = 6 := combine (s := s11111111110111111) (by decide +kernel) ts111111111101111110 ts111111111101111111
set_option maxHeartbeats 0 in
theorem ts1111111111011111 : val s1111111111011111 = 11 := combine (s := s1111111111011111) (by decide +kernel) ts11111111110111110 ts11111111110111111
set_option maxHeartbeats 0 in
theorem ts111111111101111 : val s111111111101111 = 15 := combine (s := s111111111101111) (by decide +kernel) ts1111111111011110 ts1111111111011111
set_option maxHeartbeats 0 in
theorem ts11111111110111 : val s11111111110111 = 17 := combine (s := s11111111110111) (by decide +kernel) ts111111111101110 ts111111111101111
set_option maxHeartbeats 0 in
theorem ts1111111111011 : val s1111111111011 = 29 := combine (s := s1111111111011) (by decide +kernel) ts11111111110110 ts11111111110111
set_option maxHeartbeats 0 in
theorem ts111111111101 : val s111111111101 = 37 := combine (s := s111111111101) (by decide +kernel) ts1111111111010 ts1111111111011
set_option maxHeartbeats 0 in
theorem ts11111111110 : val s11111111110 = 42 := combine (s := s11111111110) (by decide +kernel) ts111111111100 ts111111111101
def s111111111110 := child s11111111111 true
def s111111111111 := child s11111111111 false
def s1111111111100 := child s111111111110 true
def s1111111111101 := child s111111111110 false
def s11111111111000 := child s1111111111100 true
def s11111111111001 := child s1111111111100 false
set_option maxHeartbeats 0 in
theorem ts11111111111000 : val s11111111111000 = 0 := certify s11111111111000 (by decide +kernel)
def s111111111110010 := child s11111111111001 true
def s111111111110011 := child s11111111111001 false
set_option maxHeartbeats 0 in
theorem ts111111111110010 : val s111111111110010 = 0 := certify s111111111110010 (by decide +kernel)
def s1111111111100110 := child s111111111110011 true
def s1111111111100111 := child s111111111110011 false
set_option maxHeartbeats 0 in
theorem ts1111111111100110 : val s1111111111100110 = 0 := certify s1111111111100110 (by decide +kernel)
def s11111111111001110 := child s1111111111100111 true
def s11111111111001111 := child s1111111111100111 false
set_option maxHeartbeats 0 in
theorem ts11111111111001110 : val s11111111111001110 = 3 := certify s11111111111001110 (by decide +kernel)
def s111111111110011110 := child s11111111111001111 true
def s111111111110011111 := child s11111111111001111 false
set_option maxHeartbeats 0 in
theorem ts111111111110011110 : val s111111111110011110 = 3 := certify s111111111110011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111110011111 : val s111111111110011111 = 6 := certify s111111111110011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111111001111 : val s11111111111001111 = 9 := combine (s := s11111111111001111) (by decide +kernel) ts111111111110011110 ts111111111110011111
set_option maxHeartbeats 0 in
theorem ts1111111111100111 : val s1111111111100111 = 12 := combine (s := s1111111111100111) (by decide +kernel) ts11111111111001110 ts11111111111001111
set_option maxHeartbeats 0 in
theorem ts111111111110011 : val s111111111110011 = 12 := combine (s := s111111111110011) (by decide +kernel) ts1111111111100110 ts1111111111100111
set_option maxHeartbeats 0 in
theorem ts11111111111001 : val s11111111111001 = 12 := combine (s := s11111111111001) (by decide +kernel) ts111111111110010 ts111111111110011
set_option maxHeartbeats 0 in
theorem ts1111111111100 : val s1111111111100 = 12 := combine (s := s1111111111100) (by decide +kernel) ts11111111111000 ts11111111111001
def s11111111111010 := child s1111111111101 true
def s11111111111011 := child s1111111111101 false
def s111111111110100 := child s11111111111010 true
def s111111111110101 := child s11111111111010 false
set_option maxHeartbeats 0 in
theorem ts111111111110100 : val s111111111110100 = 4 := certify s111111111110100 (by decide +kernel)
def s1111111111101010 := child s111111111110101 true
def s1111111111101011 := child s111111111110101 false
set_option maxHeartbeats 0 in
theorem ts1111111111101010 : val s1111111111101010 = 0 := certify s1111111111101010 (by decide +kernel)
def s11111111111010110 := child s1111111111101011 true
def s11111111111010111 := child s1111111111101011 false
set_option maxHeartbeats 0 in
theorem ts11111111111010110 : val s11111111111010110 = 1 := certify s11111111111010110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111111010111 : val s11111111111010111 = 3 := certify s11111111111010111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111111101011 : val s1111111111101011 = 4 := combine (s := s1111111111101011) (by decide +kernel) ts11111111111010110 ts11111111111010111
set_option maxHeartbeats 0 in
theorem ts111111111110101 : val s111111111110101 = 4 := combine (s := s111111111110101) (by decide +kernel) ts1111111111101010 ts1111111111101011
set_option maxHeartbeats 0 in
theorem ts11111111111010 : val s11111111111010 = 8 := combine (s := s11111111111010) (by decide +kernel) ts111111111110100 ts111111111110101
def s111111111110110 := child s11111111111011 true
def s111111111110111 := child s11111111111011 false
def s1111111111101100 := child s111111111110110 true
def s1111111111101101 := child s111111111110110 false
set_option maxHeartbeats 0 in
theorem ts1111111111101100 : val s1111111111101100 = 0 := certify s1111111111101100 (by decide +kernel)
def s11111111111011010 := child s1111111111101101 true
def s11111111111011011 := child s1111111111101101 false
set_option maxHeartbeats 0 in
theorem ts11111111111011010 : val s11111111111011010 = 1 := certify s11111111111011010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111111011011 : val s11111111111011011 = 3 := certify s11111111111011011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111111101101 : val s1111111111101101 = 4 := combine (s := s1111111111101101) (by decide +kernel) ts11111111111011010 ts11111111111011011
set_option maxHeartbeats 0 in
theorem ts111111111110110 : val s111111111110110 = 4 := combine (s := s111111111110110) (by decide +kernel) ts1111111111101100 ts1111111111101101
def s1111111111101110 := child s111111111110111 true
def s1111111111101111 := child s111111111110111 false
set_option maxHeartbeats 0 in
theorem ts1111111111101110 : val s1111111111101110 = 2 := certify s1111111111101110 (by decide +kernel)
def s11111111111011110 := child s1111111111101111 true
def s11111111111011111 := child s1111111111101111 false
set_option maxHeartbeats 0 in
theorem ts11111111111011110 : val s11111111111011110 = 2 := certify s11111111111011110 (by decide +kernel)
def s111111111110111110 := child s11111111111011111 true
def s111111111110111111 := child s11111111111011111 false
set_option maxHeartbeats 0 in
theorem ts111111111110111110 : val s111111111110111110 = 5 := certify s111111111110111110 (by decide +kernel)
def s1111111111101111110 := child s111111111110111111 true
def s1111111111101111111 := child s111111111110111111 false
set_option maxHeartbeats 0 in
theorem ts1111111111101111110 : val s1111111111101111110 = 2 := certify s1111111111101111110 (by decide +kernel)
def s11111111111011111110 := child s1111111111101111111 true
def s11111111111011111111 := child s1111111111101111111 false
set_option maxHeartbeats 0 in
theorem ts11111111111011111110 : val s11111111111011111110 = 2 := certify s11111111111011111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111111011111111 : val s11111111111011111111 = 0 := certify s11111111111011111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111111101111111 : val s1111111111101111111 = 2 := combine (s := s1111111111101111111) (by decide +kernel) ts11111111111011111110 ts11111111111011111111
set_option maxHeartbeats 0 in
theorem ts111111111110111111 : val s111111111110111111 = 4 := combine (s := s111111111110111111) (by decide +kernel) ts1111111111101111110 ts1111111111101111111
set_option maxHeartbeats 0 in
theorem ts11111111111011111 : val s11111111111011111 = 9 := combine (s := s11111111111011111) (by decide +kernel) ts111111111110111110 ts111111111110111111
set_option maxHeartbeats 0 in
theorem ts1111111111101111 : val s1111111111101111 = 11 := combine (s := s1111111111101111) (by decide +kernel) ts11111111111011110 ts11111111111011111
set_option maxHeartbeats 0 in
theorem ts111111111110111 : val s111111111110111 = 13 := combine (s := s111111111110111) (by decide +kernel) ts1111111111101110 ts1111111111101111
set_option maxHeartbeats 0 in
theorem ts11111111111011 : val s11111111111011 = 17 := combine (s := s11111111111011) (by decide +kernel) ts111111111110110 ts111111111110111
set_option maxHeartbeats 0 in
theorem ts1111111111101 : val s1111111111101 = 25 := combine (s := s1111111111101) (by decide +kernel) ts11111111111010 ts11111111111011
set_option maxHeartbeats 0 in
theorem ts111111111110 : val s111111111110 = 37 := combine (s := s111111111110) (by decide +kernel) ts1111111111100 ts1111111111101
def s1111111111110 := child s111111111111 true
def s1111111111111 := child s111111111111 false
def s11111111111100 := child s1111111111110 true
def s11111111111101 := child s1111111111110 false
set_option maxHeartbeats 0 in
theorem ts11111111111100 : val s11111111111100 = 3 := certify s11111111111100 (by decide +kernel)
def s111111111111010 := child s11111111111101 true
def s111111111111011 := child s11111111111101 false
set_option maxHeartbeats 0 in
theorem ts111111111111010 : val s111111111111010 = 2 := certify s111111111111010 (by decide +kernel)
def s1111111111110110 := child s111111111111011 true
def s1111111111110111 := child s111111111111011 false
def s11111111111101100 := child s1111111111110110 true
def s11111111111101101 := child s1111111111110110 false
set_option maxHeartbeats 0 in
theorem ts11111111111101100 : val s11111111111101100 = 0 := certify s11111111111101100 (by decide +kernel)
def s111111111111011010 := child s11111111111101101 true
def s111111111111011011 := child s11111111111101101 false
set_option maxHeartbeats 0 in
theorem ts111111111111011010 : val s111111111111011010 = 1 := certify s111111111111011010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111111011011 : val s111111111111011011 = 3 := certify s111111111111011011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111111101101 : val s11111111111101101 = 4 := combine (s := s11111111111101101) (by decide +kernel) ts111111111111011010 ts111111111111011011
set_option maxHeartbeats 0 in
theorem ts1111111111110110 : val s1111111111110110 = 4 := combine (s := s1111111111110110) (by decide +kernel) ts11111111111101100 ts11111111111101101
def s11111111111101110 := child s1111111111110111 true
def s11111111111101111 := child s1111111111110111 false
set_option maxHeartbeats 0 in
theorem ts11111111111101110 : val s11111111111101110 = 5 := certify s11111111111101110 (by decide +kernel)
def s111111111111011110 := child s11111111111101111 true
def s111111111111011111 := child s11111111111101111 false
set_option maxHeartbeats 0 in
theorem ts111111111111011110 : val s111111111111011110 = 2 := certify s111111111111011110 (by decide +kernel)
def s1111111111110111110 := child s111111111111011111 true
def s1111111111110111111 := child s111111111111011111 false
set_option maxHeartbeats 0 in
theorem ts1111111111110111110 : val s1111111111110111110 = 1 := certify s1111111111110111110 (by decide +kernel)
def s11111111111101111110 := child s1111111111110111111 true
def s11111111111101111111 := child s1111111111110111111 false
set_option maxHeartbeats 0 in
theorem ts11111111111101111110 : val s11111111111101111110 = 0 := certify s11111111111101111110 (by decide +kernel)
def s111111111111011111110 := child s11111111111101111111 true
def s111111111111011111111 := child s11111111111101111111 false
set_option maxHeartbeats 0 in
theorem ts111111111111011111110 : val s111111111111011111110 = 2 := certify s111111111111011111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111111011111111 : val s111111111111011111111 = 1 := certify s111111111111011111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111111101111111 : val s11111111111101111111 = 3 := combine (s := s11111111111101111111) (by decide +kernel) ts111111111111011111110 ts111111111111011111111
set_option maxHeartbeats 0 in
theorem ts1111111111110111111 : val s1111111111110111111 = 3 := combine (s := s1111111111110111111) (by decide +kernel) ts11111111111101111110 ts11111111111101111111
set_option maxHeartbeats 0 in
theorem ts111111111111011111 : val s111111111111011111 = 4 := combine (s := s111111111111011111) (by decide +kernel) ts1111111111110111110 ts1111111111110111111
set_option maxHeartbeats 0 in
theorem ts11111111111101111 : val s11111111111101111 = 6 := combine (s := s11111111111101111) (by decide +kernel) ts111111111111011110 ts111111111111011111
set_option maxHeartbeats 0 in
theorem ts1111111111110111 : val s1111111111110111 = 11 := combine (s := s1111111111110111) (by decide +kernel) ts11111111111101110 ts11111111111101111
set_option maxHeartbeats 0 in
theorem ts111111111111011 : val s111111111111011 = 15 := combine (s := s111111111111011) (by decide +kernel) ts1111111111110110 ts1111111111110111
set_option maxHeartbeats 0 in
theorem ts11111111111101 : val s11111111111101 = 17 := combine (s := s11111111111101) (by decide +kernel) ts111111111111010 ts111111111111011
set_option maxHeartbeats 0 in
theorem ts1111111111110 : val s1111111111110 = 20 := combine (s := s1111111111110) (by decide +kernel) ts11111111111100 ts11111111111101
def s11111111111110 := child s1111111111111 true
def s11111111111111 := child s1111111111111 false
def s111111111111100 := child s11111111111110 true
def s111111111111101 := child s11111111111110 false
def s1111111111111000 := child s111111111111100 true
def s1111111111111001 := child s111111111111100 false
set_option maxHeartbeats 0 in
theorem ts1111111111111000 : val s1111111111111000 = 0 := certify s1111111111111000 (by decide +kernel)
def s11111111111110010 := child s1111111111111001 true
def s11111111111110011 := child s1111111111111001 false
set_option maxHeartbeats 0 in
theorem ts11111111111110010 : val s11111111111110010 = 1 := certify s11111111111110010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111111110011 : val s11111111111110011 = 3 := certify s11111111111110011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111111111001 : val s1111111111111001 = 4 := combine (s := s1111111111111001) (by decide +kernel) ts11111111111110010 ts11111111111110011
set_option maxHeartbeats 0 in
theorem ts111111111111100 : val s111111111111100 = 4 := combine (s := s111111111111100) (by decide +kernel) ts1111111111111000 ts1111111111111001
def s1111111111111010 := child s111111111111101 true
def s1111111111111011 := child s111111111111101 false
set_option maxHeartbeats 0 in
theorem ts1111111111111010 : val s1111111111111010 = 2 := certify s1111111111111010 (by decide +kernel)
def s11111111111110110 := child s1111111111111011 true
def s11111111111110111 := child s1111111111111011 false
set_option maxHeartbeats 0 in
theorem ts11111111111110110 : val s11111111111110110 = 2 := certify s11111111111110110 (by decide +kernel)
def s111111111111101110 := child s11111111111110111 true
def s111111111111101111 := child s11111111111110111 false
set_option maxHeartbeats 0 in
theorem ts111111111111101110 : val s111111111111101110 = 5 := certify s111111111111101110 (by decide +kernel)
def s1111111111111011110 := child s111111111111101111 true
def s1111111111111011111 := child s111111111111101111 false
set_option maxHeartbeats 0 in
theorem ts1111111111111011110 : val s1111111111111011110 = 0 := certify s1111111111111011110 (by decide +kernel)
def s11111111111110111110 := child s1111111111111011111 true
def s11111111111110111111 := child s1111111111111011111 false
set_option maxHeartbeats 0 in
theorem ts11111111111110111110 : val s11111111111110111110 = 1 := certify s11111111111110111110 (by decide +kernel)
def s111111111111101111110 := child s11111111111110111111 true
def s111111111111101111111 := child s11111111111110111111 false
set_option maxHeartbeats 0 in
theorem ts111111111111101111110 : val s111111111111101111110 = 1 := certify s111111111111101111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111111101111111 : val s111111111111101111111 = 2 := certify s111111111111101111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111111110111111 : val s11111111111110111111 = 3 := combine (s := s11111111111110111111) (by decide +kernel) ts111111111111101111110 ts111111111111101111111
set_option maxHeartbeats 0 in
theorem ts1111111111111011111 : val s1111111111111011111 = 4 := combine (s := s1111111111111011111) (by decide +kernel) ts11111111111110111110 ts11111111111110111111
set_option maxHeartbeats 0 in
theorem ts111111111111101111 : val s111111111111101111 = 4 := combine (s := s111111111111101111) (by decide +kernel) ts1111111111111011110 ts1111111111111011111
set_option maxHeartbeats 0 in
theorem ts11111111111110111 : val s11111111111110111 = 9 := combine (s := s11111111111110111) (by decide +kernel) ts111111111111101110 ts111111111111101111
set_option maxHeartbeats 0 in
theorem ts1111111111111011 : val s1111111111111011 = 11 := combine (s := s1111111111111011) (by decide +kernel) ts11111111111110110 ts11111111111110111
set_option maxHeartbeats 0 in
theorem ts111111111111101 : val s111111111111101 = 13 := combine (s := s111111111111101) (by decide +kernel) ts1111111111111010 ts1111111111111011
set_option maxHeartbeats 0 in
theorem ts11111111111110 : val s11111111111110 = 17 := combine (s := s11111111111110) (by decide +kernel) ts111111111111100 ts111111111111101
def s111111111111110 := child s11111111111111 true
def s111111111111111 := child s11111111111111 false
def s1111111111111100 := child s111111111111110 true
def s1111111111111101 := child s111111111111110 false
set_option maxHeartbeats 0 in
theorem ts1111111111111100 : val s1111111111111100 = 2 := certify s1111111111111100 (by decide +kernel)
def s11111111111111010 := child s1111111111111101 true
def s11111111111111011 := child s1111111111111101 false
set_option maxHeartbeats 0 in
theorem ts11111111111111010 : val s11111111111111010 = 2 := certify s11111111111111010 (by decide +kernel)
def s111111111111110110 := child s11111111111111011 true
def s111111111111110111 := child s11111111111111011 false
set_option maxHeartbeats 0 in
theorem ts111111111111110110 : val s111111111111110110 = 0 := certify s111111111111110110 (by decide +kernel)
def s1111111111111101110 := child s111111111111110111 true
def s1111111111111101111 := child s111111111111110111 false
set_option maxHeartbeats 0 in
theorem ts1111111111111101110 : val s1111111111111101110 = 5 := certify s1111111111111101110 (by decide +kernel)
def s11111111111111011110 := child s1111111111111101111 true
def s11111111111111011111 := child s1111111111111101111 false
set_option maxHeartbeats 0 in
theorem ts11111111111111011110 : val s11111111111111011110 = 1 := certify s11111111111111011110 (by decide +kernel)
def s111111111111110111110 := child s11111111111111011111 true
def s111111111111110111111 := child s11111111111111011111 false
set_option maxHeartbeats 0 in
theorem ts111111111111110111110 : val s111111111111110111110 = 1 := certify s111111111111110111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111111110111111 : val s111111111111110111111 = 2 := certify s111111111111110111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111111111011111 : val s11111111111111011111 = 3 := combine (s := s11111111111111011111) (by decide +kernel) ts111111111111110111110 ts111111111111110111111
set_option maxHeartbeats 0 in
theorem ts1111111111111101111 : val s1111111111111101111 = 4 := combine (s := s1111111111111101111) (by decide +kernel) ts11111111111111011110 ts11111111111111011111
set_option maxHeartbeats 0 in
theorem ts111111111111110111 : val s111111111111110111 = 9 := combine (s := s111111111111110111) (by decide +kernel) ts1111111111111101110 ts1111111111111101111
set_option maxHeartbeats 0 in
theorem ts11111111111111011 : val s11111111111111011 = 9 := combine (s := s11111111111111011) (by decide +kernel) ts111111111111110110 ts111111111111110111
set_option maxHeartbeats 0 in
theorem ts1111111111111101 : val s1111111111111101 = 11 := combine (s := s1111111111111101) (by decide +kernel) ts11111111111111010 ts11111111111111011
set_option maxHeartbeats 0 in
theorem ts111111111111110 : val s111111111111110 = 13 := combine (s := s111111111111110) (by decide +kernel) ts1111111111111100 ts1111111111111101
def s1111111111111110 := child s111111111111111 true
def s1111111111111111 := child s111111111111111 false
def s11111111111111100 := child s1111111111111110 true
def s11111111111111101 := child s1111111111111110 false
set_option maxHeartbeats 0 in
theorem ts11111111111111100 : val s11111111111111100 = 0 := certify s11111111111111100 (by decide +kernel)
def s111111111111111010 := child s11111111111111101 true
def s111111111111111011 := child s11111111111111101 false
set_option maxHeartbeats 0 in
theorem ts111111111111111010 : val s111111111111111010 = 2 := certify s111111111111111010 (by decide +kernel)
def s1111111111111110110 := child s111111111111111011 true
def s1111111111111110111 := child s111111111111111011 false
set_option maxHeartbeats 0 in
theorem ts1111111111111110110 : val s1111111111111110110 = 1 := certify s1111111111111110110 (by decide +kernel)
def s11111111111111101110 := child s1111111111111110111 true
def s11111111111111101111 := child s1111111111111110111 false
set_option maxHeartbeats 0 in
theorem ts11111111111111101110 : val s11111111111111101110 = 5 := certify s11111111111111101110 (by decide +kernel)
def s111111111111111011110 := child s11111111111111101111 true
def s111111111111111011111 := child s11111111111111101111 false
set_option maxHeartbeats 0 in
theorem ts111111111111111011110 : val s111111111111111011110 = 0 := certify s111111111111111011110 (by decide +kernel)
def s1111111111111110111110 := child s111111111111111011111 true
def s1111111111111110111111 := child s111111111111111011111 false
set_option maxHeartbeats 0 in
theorem ts1111111111111110111110 : val s1111111111111110111110 = 1 := certify s1111111111111110111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111111111110111111 : val s1111111111111110111111 = 2 := certify s1111111111111110111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111111111011111 : val s111111111111111011111 = 3 := combine (s := s111111111111111011111) (by decide +kernel) ts1111111111111110111110 ts1111111111111110111111
set_option maxHeartbeats 0 in
theorem ts11111111111111101111 : val s11111111111111101111 = 3 := combine (s := s11111111111111101111) (by decide +kernel) ts111111111111111011110 ts111111111111111011111
set_option maxHeartbeats 0 in
theorem ts1111111111111110111 : val s1111111111111110111 = 8 := combine (s := s1111111111111110111) (by decide +kernel) ts11111111111111101110 ts11111111111111101111
set_option maxHeartbeats 0 in
theorem ts111111111111111011 : val s111111111111111011 = 9 := combine (s := s111111111111111011) (by decide +kernel) ts1111111111111110110 ts1111111111111110111
set_option maxHeartbeats 0 in
theorem ts11111111111111101 : val s11111111111111101 = 11 := combine (s := s11111111111111101) (by decide +kernel) ts111111111111111010 ts111111111111111011
set_option maxHeartbeats 0 in
theorem ts1111111111111110 : val s1111111111111110 = 11 := combine (s := s1111111111111110) (by decide +kernel) ts11111111111111100 ts11111111111111101
def s11111111111111110 := child s1111111111111111 true
def s11111111111111111 := child s1111111111111111 false
def s111111111111111100 := child s11111111111111110 true
def s111111111111111101 := child s11111111111111110 false
set_option maxHeartbeats 0 in
theorem ts111111111111111100 : val s111111111111111100 = 1 := certify s111111111111111100 (by decide +kernel)
def s1111111111111111010 := child s111111111111111101 true
def s1111111111111111011 := child s111111111111111101 false
set_option maxHeartbeats 0 in
theorem ts1111111111111111010 : val s1111111111111111010 = 0 := certify s1111111111111111010 (by decide +kernel)
def s11111111111111110110 := child s1111111111111111011 true
def s11111111111111110111 := child s1111111111111111011 false
set_option maxHeartbeats 0 in
theorem ts11111111111111110110 : val s11111111111111110110 = 0 := certify s11111111111111110110 (by decide +kernel)
def s111111111111111101110 := child s11111111111111110111 true
def s111111111111111101111 := child s11111111111111110111 false
set_option maxHeartbeats 0 in
theorem ts111111111111111101110 : val s111111111111111101110 = 0 := certify s111111111111111101110 (by decide +kernel)
def s1111111111111111011110 := child s111111111111111101111 true
def s1111111111111111011111 := child s111111111111111101111 false
set_option maxHeartbeats 0 in
theorem ts1111111111111111011110 : val s1111111111111111011110 = 0 := certify s1111111111111111011110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111111111111011111 : val s1111111111111111011111 = 0 := certify s1111111111111111011111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111111111101111 : val s111111111111111101111 = 0 := combine (s := s111111111111111101111) (by decide +kernel) ts1111111111111111011110 ts1111111111111111011111
set_option maxHeartbeats 0 in
theorem ts11111111111111110111 : val s11111111111111110111 = 0 := combine (s := s11111111111111110111) (by decide +kernel) ts111111111111111101110 ts111111111111111101111
set_option maxHeartbeats 0 in
theorem ts1111111111111111011 : val s1111111111111111011 = 0 := combine (s := s1111111111111111011) (by decide +kernel) ts11111111111111110110 ts11111111111111110111
set_option maxHeartbeats 0 in
theorem ts111111111111111101 : val s111111111111111101 = 0 := combine (s := s111111111111111101) (by decide +kernel) ts1111111111111111010 ts1111111111111111011
set_option maxHeartbeats 0 in
theorem ts11111111111111110 : val s11111111111111110 = 1 := combine (s := s11111111111111110) (by decide +kernel) ts111111111111111100 ts111111111111111101
def s111111111111111110 := child s11111111111111111 true
def s111111111111111111 := child s11111111111111111 false
def s1111111111111111100 := child s111111111111111110 true
def s1111111111111111101 := child s111111111111111110 false
set_option maxHeartbeats 0 in
theorem ts1111111111111111100 : val s1111111111111111100 = 0 := certify s1111111111111111100 (by decide +kernel)
def s11111111111111111010 := child s1111111111111111101 true
def s11111111111111111011 := child s1111111111111111101 false
set_option maxHeartbeats 0 in
theorem ts11111111111111111010 : val s11111111111111111010 = 0 := certify s11111111111111111010 (by decide +kernel)
def s111111111111111110110 := child s11111111111111111011 true
def s111111111111111110111 := child s11111111111111111011 false
set_option maxHeartbeats 0 in
theorem ts111111111111111110110 : val s111111111111111110110 = 0 := certify s111111111111111110110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111111111110111 : val s111111111111111110111 = 0 := certify s111111111111111110111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111111111111011 : val s11111111111111111011 = 0 := combine (s := s11111111111111111011) (by decide +kernel) ts111111111111111110110 ts111111111111111110111
set_option maxHeartbeats 0 in
theorem ts1111111111111111101 : val s1111111111111111101 = 0 := combine (s := s1111111111111111101) (by decide +kernel) ts11111111111111111010 ts11111111111111111011
set_option maxHeartbeats 0 in
theorem ts111111111111111110 : val s111111111111111110 = 0 := combine (s := s111111111111111110) (by decide +kernel) ts1111111111111111100 ts1111111111111111101
def s1111111111111111110 := child s111111111111111111 true
def s1111111111111111111 := child s111111111111111111 false
def s11111111111111111100 := child s1111111111111111110 true
def s11111111111111111101 := child s1111111111111111110 false
set_option maxHeartbeats 0 in
theorem ts11111111111111111100 : val s11111111111111111100 = 0 := certify s11111111111111111100 (by decide +kernel)
def s111111111111111111010 := child s11111111111111111101 true
def s111111111111111111011 := child s11111111111111111101 false
set_option maxHeartbeats 0 in
theorem ts111111111111111111010 : val s111111111111111111010 = 0 := certify s111111111111111111010 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111111111111011 : val s111111111111111111011 = 0 := certify s111111111111111111011 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111111111111101 : val s11111111111111111101 = 0 := combine (s := s11111111111111111101) (by decide +kernel) ts111111111111111111010 ts111111111111111111011
set_option maxHeartbeats 0 in
theorem ts1111111111111111110 : val s1111111111111111110 = 0 := combine (s := s1111111111111111110) (by decide +kernel) ts11111111111111111100 ts11111111111111111101
def s11111111111111111110 := child s1111111111111111111 true
def s11111111111111111111 := child s1111111111111111111 false
def s111111111111111111100 := child s11111111111111111110 true
def s111111111111111111101 := child s11111111111111111110 false
set_option maxHeartbeats 0 in
theorem ts111111111111111111100 : val s111111111111111111100 = 0 := certify s111111111111111111100 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts111111111111111111101 : val s111111111111111111101 = 0 := certify s111111111111111111101 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111111111111110 : val s11111111111111111110 = 0 := combine (s := s11111111111111111110) (by decide +kernel) ts111111111111111111100 ts111111111111111111101
def s111111111111111111110 := child s11111111111111111111 true
def s111111111111111111111 := child s11111111111111111111 false
set_option maxHeartbeats 0 in
theorem ts111111111111111111110 : val s111111111111111111110 = 0 := certify s111111111111111111110 (by decide +kernel)
def s1111111111111111111110 := child s111111111111111111111 true
def s1111111111111111111111 := child s111111111111111111111 false
set_option maxHeartbeats 0 in
theorem ts1111111111111111111110 : val s1111111111111111111110 = 0 := certify s1111111111111111111110 (by decide +kernel)
def s11111111111111111111110 := child s1111111111111111111111 true
def s11111111111111111111111 := child s1111111111111111111111 false
set_option maxHeartbeats 0 in
theorem ts11111111111111111111110 : val s11111111111111111111110 = 0 := certify s11111111111111111111110 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts11111111111111111111111 : val s11111111111111111111111 = 0 := certify s11111111111111111111111 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem ts1111111111111111111111 : val s1111111111111111111111 = 0 := combine (s := s1111111111111111111111) (by decide +kernel) ts11111111111111111111110 ts11111111111111111111111
set_option maxHeartbeats 0 in
theorem ts111111111111111111111 : val s111111111111111111111 = 0 := combine (s := s111111111111111111111) (by decide +kernel) ts1111111111111111111110 ts1111111111111111111111
set_option maxHeartbeats 0 in
theorem ts11111111111111111111 : val s11111111111111111111 = 0 := combine (s := s11111111111111111111) (by decide +kernel) ts111111111111111111110 ts111111111111111111111
set_option maxHeartbeats 0 in
theorem ts1111111111111111111 : val s1111111111111111111 = 0 := combine (s := s1111111111111111111) (by decide +kernel) ts11111111111111111110 ts11111111111111111111
set_option maxHeartbeats 0 in
theorem ts111111111111111111 : val s111111111111111111 = 0 := combine (s := s111111111111111111) (by decide +kernel) ts1111111111111111110 ts1111111111111111111
set_option maxHeartbeats 0 in
theorem ts11111111111111111 : val s11111111111111111 = 0 := combine (s := s11111111111111111) (by decide +kernel) ts111111111111111110 ts111111111111111111
set_option maxHeartbeats 0 in
theorem ts1111111111111111 : val s1111111111111111 = 1 := combine (s := s1111111111111111) (by decide +kernel) ts11111111111111110 ts11111111111111111
set_option maxHeartbeats 0 in
theorem ts111111111111111 : val s111111111111111 = 12 := combine (s := s111111111111111) (by decide +kernel) ts1111111111111110 ts1111111111111111
set_option maxHeartbeats 0 in
theorem ts11111111111111 : val s11111111111111 = 25 := combine (s := s11111111111111) (by decide +kernel) ts111111111111110 ts111111111111111
set_option maxHeartbeats 0 in
theorem ts1111111111111 : val s1111111111111 = 42 := combine (s := s1111111111111) (by decide +kernel) ts11111111111110 ts11111111111111
set_option maxHeartbeats 0 in
theorem ts111111111111 : val s111111111111 = 62 := combine (s := s111111111111) (by decide +kernel) ts1111111111110 ts1111111111111
set_option maxHeartbeats 0 in
theorem ts11111111111 : val s11111111111 = 99 := combine (s := s11111111111) (by decide +kernel) ts111111111110 ts111111111111
set_option maxHeartbeats 0 in
theorem ts1111111111 : val s1111111111 = 141 := combine (s := s1111111111) (by decide +kernel) ts11111111110 ts11111111111
set_option maxHeartbeats 0 in
theorem ts111111111 : val s111111111 = 197 := combine (s := s111111111) (by decide +kernel) ts1111111110 ts1111111111
set_option maxHeartbeats 0 in
theorem ts11111111 : val s11111111 = 261 := combine (s := s11111111) (by decide +kernel) ts111111110 ts111111111
set_option maxHeartbeats 0 in
theorem ts1111111 : val s1111111 = 439 := combine (s := s1111111) (by decide +kernel) ts11111110 ts11111111
set_option maxHeartbeats 0 in
theorem ts111111 : val s111111 = 634 := combine (s := s111111) (by decide +kernel) ts1111110 ts1111111
set_option maxHeartbeats 0 in
theorem ts11111 : val s11111 = 881 := combine (s := s11111) (by decide +kernel) ts111110 ts111111
set_option maxHeartbeats 0 in
theorem ts1111 : val s1111 = 1151 := combine (s := s1111) (by decide +kernel) ts11110 ts11111
set_option maxHeartbeats 0 in
theorem ts111 : val s111 = 1582 := combine (s := s111) (by decide +kernel) ts1110 ts1111
set_option maxHeartbeats 0 in
theorem ts11 : val s11 = 2049 := combine (s := s11) (by decide +kernel) ts110 ts111
set_option maxHeartbeats 0 in
theorem ts1 : val s1 = 2629 := combine (s := s1) (by decide +kernel) ts10 ts11
set_option maxHeartbeats 0 in
theorem ts : val s = 3254 := combine (s := s) (by decide +kernel) ts0 ts1

set_option maxHeartbeats 0 in
theorem initial : (rows 5).map (pack (start 6)) = input5 := by decide +kernel
end Kernel5

theorem count5 : count 5 = 3254 := by
  unfold count
  rw [Kernel5.initial]
  exact Kernel5.ts

theorem N6 : Minimum 6 3239 := minimum_of_count (by decide) count5
end OMA.S_mo_115479.Tests.Calc
