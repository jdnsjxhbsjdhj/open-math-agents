import OMAStatements.S_mo_238718

/-!
# An additivity criterion for unbounded towers
Source: https://mathoverflow.net/questions/238718/unbounded-towers-and-combinatorial-cardinal-characteristics-of-the-continuum
Credit: @Cameron-Lyons

The cardinal characteristics here are the four standard
star-invariants of filters, with a quantified filter parameter.
The question is open-ended about which invariants to use.
The equivalences leave open whether the parameter can be
eliminated in favor of a fixed list such as Cichon's diagram.

For a free filter F and a finite-to-one q let qF consist of
sets whose inverse image is in F. We obtain the following.

1. BT holds if and only if there exists a nonmeager free F
   such that b ≤ add*(F).
2. BT holds if and only if some free F has, for every such q,
   add*(qF) = cov*(qF) = non*(qF) = cof*(qF) = b.
3. In particular d ≤ add*(F) for some nonmeager F suffices.
   This hypothesis can hold with t < b = d and need not hold
   even when t = b < d. Details on the models are below.

To spell out the filter conventions, add* asks for a family
without a pseudointersection IN the filter, and cov* excludes
any infinite pseudointersection at all. Non* and cof* measure
the minimum sizes of a refining family of infinite sets and a
refining family inside the filter, all modulo finite. Equivalently
these are the invariants of the dual ideal as in Brendle, Farkas
and Verner, https://arxiv.org/abs/1605.04735, Sections 2, 4, 5.

By the usual interval characterization a filter is meager if
there is a partition into finite successive blocks met eventually
by every member. One implication follows immediately by writing
the eventual hitting condition as a countable union of closed
nowhere dense sets. For the other, cover a meager filter by
increasing closed nowhere dense sets K_n. Choose successive
blocks with a bit pattern on block n that avoids K_n after every
possible earlier prefix. There are finitely many such prefixes,
so concatenate extensions killing them one at a time. A filter
member missing infinitely many blocks could be enlarged to match
the patterns on those blocks and so escape every K_n.

The interval test for nonmeagerness is equivalent to allTall.
A partition as above gives the block index map with only cofinite
sets in its image filter. Conversely, an infinite pseudointersection
of some qF gives a common eventual bound on the next point of
each filter member, by looking up fibers above q on an initial
segment. Iterating that bound produces the forbidden partition.
The finite-fiber and interval arguments are formalized below.

For the model comparison in (3), use Ashutosh's construction at
https://mathoverflow.net/questions/238500/ . Over MA with continuum
aleph-two, a dominating decreasing tower stays dominating after
adding aleph-one random reals, by the bounding property. The ccc
preserves the indexing cardinals, so b = d = aleph-two, whereas
t = aleph-one as in that answer. The generated filter witnesses
(3). In the other direction add lambda Cohen reals over GCH for
lambda singular of uncountable cofinality. There are lambda reals
in the extension by name counting. A fresh Cohen coordinate is
unbounded over any subextension omitting it. Countable supports
therefore give b = aleph-one = t and d = lambda. But the lemma
no_small_cover below precludes (3) for singular d, by splitting
a dominating family into cf(d) many families of size less than d.
Only these consistency comparisons and the translation to category
use results outside the combinatorial Lean proof.
-/

namespace OMA.S_mo_238718

open Set Function Cardinal

variable {b d : Size} {f g h : SeqN} {X Y Z : Sub} {F : Family} {T : Index b → Sub}

/-! ## The two cardinal numbers and elementary bounds -/

lemma minimumExists {A : Type} (p : Set A → Prop) (s) (hs : p s) : ∃ κ, minimumSize κ p :=
  let ⟨c, ⟨t, ht, he⟩, hm⟩ := wellFounded_lt.has_min {c : Size | ∃ t, p t ∧ #t = c} ⟨_, s, hs, rfl⟩
  ⟨c, ⟨t, he.le, ht⟩, fun u hu => not_lt.1 (hm _ ⟨u, hu, rfl⟩)⟩

lemma dom.trans : dom f g → dom g h → dom f h
  | ⟨n, hn⟩, ⟨m, hm⟩ => ⟨n + m, fun i hi => (hn i (by omega)).trans (hm i (by omega))⟩

lemma dominating_unbounded {A : Set SeqN} (ha : ∀ f, ∃ g ∈ A, dom f g) :
    ¬ ∃ h, ∀ g ∈ A, dom g h := fun ⟨h, hh⟩ =>
  let ⟨g, hg, hd⟩ := ha (h · + 1)
  let ⟨n, hn⟩ := hd.trans (hh g hg)
  by simpa using hn n le_rfl

lemma numbers : (∃ b, bounding b) ∧ ∃ d, dominating d :=
  have h (f) : ∃ g ∈ Set.univ, dom f g := ⟨f, trivial, 0, fun _ _ => le_rfl⟩
  ⟨minimumExists _ _ (dominating_unbounded h), minimumExists _ _ h⟩

lemma b_le_d (hb : bounding b) (hd : dominating d) : b ≤ d :=
  let ⟨s, hs, hu⟩ := hd.1
  (hb.2 s (dominating_unbounded hu)).trans hs

lemma smallIndex (i : Index b) : #(Iio i) < b := by simpa using mk_Iio_lt i

lemma number_family {S : Set SeqN} (hs : #S ≤ b) :
    ∃ a : Index b → SeqN, ∀ x ∈ S, ∃ i, a i = x :=
  let ⟨e⟩ := (Cardinal.le_def _ _).1 (hs.trans_eq (mk_ord_toType b).symm)
  ⟨extend e Subtype.val 0, fun x hx => ⟨e ⟨x, hx⟩, e.injective.extend_apply _ _ _⟩⟩

lemma bounding.bound {A : Type} (hb : bounding b) (ha : #A < b) (a : A → SeqN) :
    ∃ g, ∀ i, dom (a i) g :=
  not_not.1 fun hn => ((mk_range_le (f := a)).trans_lt ha).not_ge
    (hb.2 _ fun ⟨g, hg⟩ => hn ⟨g, fun i => hg _ ⟨i, rfl⟩⟩)

lemma almost.refl (X : Sub) : almost X X := ⟨0, fun _ h _ => h⟩

lemma almost.trans : almost X Y → almost Y Z → almost X Z
  | ⟨n, hn⟩, ⟨m, hm⟩ => ⟨n + m, fun i hi hk => hm i (hn i hi (by omega)) (by omega)⟩

lemma almost.infinite : almost X Y → X.Infinite → Y.Infinite
  | ⟨n, hn⟩, hx => (hx.sdiff (finite_Iio n)).mono fun i h => hn i h.1 (not_lt.1 h.2)

/-! ## Meeting finite intervals -/

def hits (X : Sub) (h : SeqN) := ∃ N, ∀ n ≥ N, ∃ m ∈ X, n ≤ m ∧ m ≤ h n

def cuts (h : SeqN) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cuts h n + h (cuts h n) + 1

lemma cuts_mono (h : SeqN) : StrictMono (cuts h) :=
  strictMono_nat_of_lt_succ fun n => by simp [cuts]

def bin (h : SeqN) (m : ℕ) := Nat.find (⟨m, (cuts_mono h).id_le _⟩ : ∃ n, m < cuts h (n+1))

lemma bin_lt (h : SeqN) (m : ℕ) : m < cuts h (bin h m + 1) :=
  Nat.find_spec (⟨m, (cuts_mono h).id_le _⟩ : ∃ n, m < cuts h (n+1))

lemma bin_eq {n m : ℕ} (hl : cuts h n ≤ m) (hr : m < cuts h (n+1)) : bin h m = n :=
  le_antisymm (Nat.find_min' _ hr)
    (Nat.le_of_lt_succ ((cuts_mono h).lt_iff_lt.1 (hl.trans_lt (bin_lt h m))))

lemma bin_finite (h : SeqN) : finiteToOne (bin h) := fun n =>
  (finite_Iio (cuts h (n+1))).subset fun x (hx : bin h x = n) => hx ▸ bin_lt h x

lemma hits.block : hits X h → ∃ N, ∀ n ≥ N, ∃ m ∈ X, cuts h n ≤ m ∧ m < cuts h (n+1)
  | ⟨N, hn⟩ => ⟨N, fun n hl =>
    let ⟨m, hm, h1, h2⟩ := hn _ (hl.trans ((cuts_mono h).id_le n))
    ⟨m, hm, h1, by simp only [cuts]; omega⟩⟩

lemma hits.cofinite (hx : hits X h) : almost univ (bin h '' X) :=
  let ⟨N, hn⟩ := hx.block
  ⟨N, fun n _ hN => let ⟨m, hm, hl, hr⟩ := hn n hN; ⟨m, hm, bin_eq hl hr⟩⟩

lemma hits.almost : hits X h → almost X Y → hits Y h
  | ⟨N, hn⟩, ⟨K, hk⟩ => ⟨N + K, fun n hb =>
    let ⟨m, hm, h1, h2⟩ := hn n (by omega)
    ⟨m, hk m hm (by omega), h1, h2⟩⟩

lemma hits.dom : hits X f → dom f h → hits X h
  | ⟨N, hn⟩, ⟨K, hk⟩ => ⟨N + K, fun n hb =>
    let ⟨m, hm, h1, h2⟩ := hn n (by omega)
    ⟨m, hm, h1, h2.trans (hk n (by omega))⟩⟩

/-! ## Equivalence with boundedness of increasing enumerations -/

lemma hit_of_enum (hx : X.Infinite) : dom (enumeration X) h → hits X h
  | ⟨N, hn⟩ => ⟨N, fun n nh =>
    ⟨_, Nat.nth_mem_of_infinite hx n, (Nat.nth_strictMono hx).id_le n, hn n nh⟩⟩

lemma enum_dom (hh : hits X h) : dom (enumeration X) fun n => cuts h (n+n+1) := by
  obtain ⟨N, hn⟩ := hh.block
  choose a ha hlo hhi using fun i => hn (N+i) (Nat.le_add_right _ _)
  exact ⟨N, fun i hi => (Nat.nth_le_of_strictMonoOn_of_mapsTo a (fun i _ => ha i)
    ((strictMono_nat_of_lt_succ fun i => (hhi i).trans_le (hlo (i+1))).strictMonoOn _)).trans
    ((hhi i).le.trans ((cuts_mono h).monotone (by omega)))⟩

def largeFamily {I : Type} (T : I → Sub) := ¬ ∃ h, ∀ i, hits (T i) h

lemma unbounded_iff {I : Type} (T : I → Sub) (ht : ∀ i, (T i).Infinite) :
    (¬ ∃ g, ∀ i, dom (enumeration (T i)) g) ↔ largeFamily T :=
  not_congr ⟨fun ⟨g, h⟩ => ⟨g, fun i => hit_of_enum (ht i) (h i)⟩,
    fun ⟨_, h⟩ => ⟨_, fun i => enum_dom (h i)⟩⟩

/-! ## Finite-to-one images have no pseudointersection -/

def roof (q : SeqN) (n : ℕ) := max n ((Finset.range (n+1)).sup q)

lemma le_roof {i n : ℕ} (q : SeqN) (h : i ≤ n) : q i ≤ roof q n :=
  (Finset.le_sup (f := q) (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)

lemma roof_mono (q : SeqN) : Monotone (roof q) :=
  monotone_id.max fun _ _ h => Finset.sup_mono (Finset.range_subset_range.2 (by omega))

lemma finiteToOne.limit {q : SeqN} (hq : finiteToOne q) (k : ℕ) : ∃ l, ∀ n ≥ l, k ≤ q n :=
  let ⟨N, hN⟩ := ((finite_Iio k).preimage' fun i _ => hq i).bddAbove
  ⟨N + 1, fun _ hn => not_lt.1 fun h => (hN h).not_gt hn⟩

lemma almost.image (q : SeqN) : almost X Y → almost (q '' X) (q '' Y)
  | ⟨N, hn⟩ => ⟨roof q N + 1, fun _ ⟨i, hi, e⟩ hl =>
    ⟨i, hn i hi (not_lt.1 fun h => (le_roof q h.le).not_gt (e ▸ hl)), e⟩⟩

lemma image_pre {q : SeqN} (hq : finiteToOne q) : almost (q '' X) Y ↔ almost X (q ⁻¹' Y) :=
  ⟨fun ⟨k, hk⟩ => let ⟨l, hl⟩ := hq.limit k; ⟨l, fun n hn h => hk _ ⟨n, hn, rfl⟩ (hl n h)⟩,
    fun h => (h.image q).trans ⟨0, fun _ ha _ => image_preimage_subset q Y ha⟩⟩

lemma image_inf {q : SeqN} (hq : finiteToOne q) (hx : X.Infinite) : (q '' X).Infinite :=
  fun h => hx ((h.preimage' fun i _ => hq i).subset (subset_preimage_image q X))

lemma no_common_image {I : Type} {T : I → Sub} (h : largeFamily T)
    {q : SeqN} (hq : finiteToOne q) (Z : Sub) (hz : Z.Infinite) :
    ∃ i, ¬ almost Z (q '' T i) := by
  by_contra! hall
  choose z hZ hgt using fun n => hz.exists_gt (roof q n)
  choose B hB using fun i => (hq i).bddAbove
  refine h ⟨fun n => B (z n), fun i => ?_⟩
  obtain ⟨k, hk⟩ := hall i
  exact ⟨k, fun n hkn =>
    let ⟨a, ha, he⟩ := hk _ (hZ n) (hkn.trans ((le_max_left _ _).trans (hgt n).le))
    ⟨a, ha, not_lt.1 fun hlt => (hgt n).not_ge (he ▸ le_roof q hlt.le), hB _ he⟩⟩

lemma allTall.unbounded (h : allTall F) (f : SeqN) : ∃ X ∈ F, ¬ hits X f :=
  let ⟨_, hy, hn⟩ := h (bin f) (bin_finite f) univ infinite_univ
  ⟨_, hy, fun hc => hn (hc.cofinite.trans ⟨0, fun _ ha _ => image_preimage_subset _ _ ha⟩)⟩

/-! ## The filter generated by a decreasing family -/

structure Decreasing (T : Index b → Sub) : Prop where
  inf : ∀ i, (T i).Infinite
  sub : ∀ i j, i ≤ j → almost (T j) (T i)

structure WeakTower (T : Index b → Sub) : Prop extends Decreasing T where
  large : largeFamily T

def generated {I : Type} (T : I → Sub) : Family := {Y | ∃ i, almost (T i) Y}

lemma basic_mem {I : Type} (U : I → Sub) (i : I) : U i ∈ generated U := ⟨i, almost.refl _⟩

lemma Decreasing.free_gen (h : Decreasing T) : Nonempty (Index b) → free (generated T)
  | ⟨a⟩ => ⟨⟨_, basic_mem _ a⟩, fun _ ⟨i, hi⟩ => hi.infinite (h.inf i),
    fun _ ⟨i, hi⟩ _ hxy => ⟨i, hi.trans hxy⟩, fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ =>
    let ⟨n, hn⟩ := (h.sub i _ (le_max_left i j)).trans hi
    let ⟨m, hm⟩ := (h.sub j _ (le_max_right i j)).trans hj
    ⟨max i j, n + m, fun k hk hk' => ⟨hn k hk (by omega), hm k hk (by omega)⟩⟩⟩

lemma WeakTower.ne (h : WeakTower T) : Nonempty (Index b) :=
  not_not.1 fun he => h.large ⟨id, fun i => (he ⟨i⟩).elim⟩

lemma WeakTower.add_gen (h : WeakTower T) (hb : bounding b) {U : Index b → Sub}
    (hu : Decreasing U) : lowerAdd b (generated U) := by
  intro A hA hs
  choose a ha using fun x : A => hA x.2
  obtain ⟨g, hg⟩ := hb.bound hs fun x => enumeration (T (a x))
  obtain ⟨j, hj⟩ : ∃ j, ∀ x, a x < j := by
    by_contra! bad
    exact h.large ⟨g, fun i =>
      let ⟨x, hx⟩ := bad i; (hit_of_enum (h.inf _) (hg x)).almost (h.sub i _ hx)⟩
  exact ⟨U j, basic_mem U j, fun x hx => (hu.sub _ j (hj ⟨x, hx⟩).le).trans (ha ⟨x, hx⟩)⟩

lemma WeakTower.images (h : WeakTower T) {q : SeqN} (hq : finiteToOne q) :
    pushF q (generated T) = generated (q '' T ·) ∧ Decreasing (q '' T ·) ∧
      tall (generated (q '' T ·)) :=
  ⟨Set.ext fun _ => exists_congr fun _ => (image_pre hq).symm,
    ⟨fun i => image_inf hq (h.inf i), fun i j hij => (h.sub i j hij).image q⟩,
    fun Z hz => let ⟨i, hi⟩ := no_common_image h.large hq Z hz; ⟨_, basic_mem _ i, hi⟩⟩

lemma WeakTower.allTall_gen (h : WeakTower T) : allTall (generated T) := fun _ hq =>
  let ⟨e, _, t⟩ := h.images hq; e ▸ t

/-! ## A simultaneous calculation in every image -/

lemma lowerAdd.lower_add (hl : lowerAdd b F) (A : Family) (ha : addTest F A) : b ≤ #A :=
  not_lt.1 fun h => ha.2 (hl A ha.1 h)

lemma lowerAdd.lower_non (hl : lowerAdd b F) (ht : tall F)
    (A : Family) (ha : nonTest F A) : b ≤ #A := by
  by_contra! hlt
  choose f hf hm using fun a : A => ht _ (ha.1 _ a.2)
  obtain ⟨X, hx, hp⟩ := hl _ (range_subset_iff.2 hf) (mk_range_le.trans_lt hlt)
  obtain ⟨Y, hy, hyx⟩ := ha.2 X hx
  exact hm ⟨Y, hy⟩ (hyx.trans (hp _ ⟨_, rfl⟩))

lemma cov_add (h : free F) {A : Family} (ha : covTest F A) : addTest F A :=
  ⟨ha.1, fun ⟨X, hx, hp⟩ => let ⟨Y, hy, hm⟩ := ha.2 X (h.2.1 X hx); hm (hp Y hy)⟩

lemma cof_non (h : free F) {A : Family} (ha : cofTest F A) : nonTest F A :=
  ⟨fun X hx => h.2.1 X (ha.1 hx), ha.2⟩

lemma cof_cov (ht : tall F) {A : Family} (ha : cofTest F A) : covTest F A :=
  ⟨ha.1, fun Z hz => let ⟨X, hx, hm⟩ := ht Z hz; let ⟨Y, hy, hyx⟩ := ha.2 X hx
    ⟨Y, hy, fun h => hm (h.trans hyx)⟩⟩

lemma four.tall_add (h : four b F) : tall F ∧ lowerAdd b F :=
  let ⟨_, _, ha, ht⟩ := h.2.1.1
  ⟨fun X hx => let ⟨Y, hy, hn⟩ := ht X hx; ⟨Y, ha hy, hn⟩,
    fun S hs hsm => not_not.1 fun hn => hsm.not_ge (h.1.2 S ⟨hs, hn⟩)⟩

lemma WeakTower.four_images (h : WeakTower T) (hb : bounding b)
    (q : SeqN) (hq : finiteToOne q) :
    free (pushF q (generated T)) ∧ four b (pushF q (generated T)) := by
  obtain ⟨he, hu, ht⟩ := h.images hq
  rw [he]
  have hf := hu.free_gen h.ne
  have hl := h.add_gen hb hu
  have ha : cofTest (generated _) (range _) :=
    ⟨range_subset_iff.2 (basic_mem (q '' T ·)), fun _ ⟨i, hi⟩ => ⟨_, ⟨i, rfl⟩, hi⟩⟩
  have hA := (mk_range_le (f := (q '' T ·))).trans_eq (mk_ord_toType b)
  have hc := cof_cov ht ha
  exact ⟨hf, ⟨⟨_, hA, cov_add hf hc⟩, hl.lower_add⟩,
    ⟨⟨_, hA, hc⟩, fun s hs => hl.lower_add _ (cov_add hf hs)⟩,
    ⟨⟨_, hA, cof_non hf ha⟩, hl.lower_non ht⟩,
    ⟨⟨_, hA, ha⟩, fun s hs => hl.lower_non ht _ (cof_non hf hs)⟩⟩

/-! ## Making the chain strictly decreasing -/

lemma build {A : Type} (R : ∀ i : Index b, (Iio i → A) → A → Prop)
    (step : ∀ i a, ∃ x, R i a x) : ∃ a : Index b → A, ∀ i, R i (fun j => a j) (a i) := by
  choose H hH using step
  let G i (u : ∀ j < i, A) := H i fun j => u j j.2
  exact ⟨wellFounded_lt.fix G, fun i => (wellFounded_lt.fix_eq G i).symm ▸ hH i _⟩

lemma finite_id : finiteToOne id := fun n => finite_singleton n

lemma refine_large (hf : free F) (ht : tall F) (hl : lowerAdd b F)
    (A : Index b → Sub) (hA : ∀ i, A i ∈ F) (hu : largeFamily A) : BT b := by
  obtain ⟨a, ha⟩ := build (fun i (u : Iio i → F) (x : F) =>
    almost x (A i) ∧ ∀ j, almost x (u j) ∧ ¬ almost (u j) x) fun i u => by
    obtain ⟨X, hx, hp⟩ :=
      hl _ (range_subset_iff.2 fun j => (u j).2) (mk_range_le.trans_lt (smallIndex i))
    obtain ⟨Y, hy, hm⟩ := ht X (hf.2.1 X hx)
    have h1 : almost (X ∩ Y ∩ A i) X := ⟨0, fun _ h _ => h.1.1⟩
    have h2 : almost (X ∩ Y ∩ A i) Y := ⟨0, fun _ h _ => h.1.2⟩
    exact ⟨⟨_, hf.2.2.2 _ (hf.2.2.2 X hx Y hy) _ (hA i)⟩, ⟨0, fun _ h _ => h.2⟩, fun j =>
      ⟨h1.trans (hp _ ⟨j, rfl⟩), fun h => hm (((hp _ ⟨j, rfl⟩).trans h).trans h2)⟩⟩
  have hinf i : (a i : Sub).Infinite := hf.2.1 _ (a i).2
  have hlarge : largeFamily fun i => (a i : Sub) := fun ⟨h, hh⟩ =>
    hu ⟨h, fun i => (hh i).almost (ha i).1⟩
  exact ⟨_, hinf, fun i j hij => (ha j).2 ⟨i, hij⟩, fun ⟨X, hx, hxt⟩ =>
    let ⟨i, hm⟩ := no_common_image hlarge finite_id X hx; hm (by simpa using hxt i),
    (unbounded_iff _ hinf).2 hlarge⟩

lemma weak_of_BT : BT b → ∃ T : Index b → Sub, WeakTower T
  | ⟨T, hi, hs, _, hu⟩ => ⟨T, ⟨hi, fun i j h =>
    h.eq_or_lt.elim (fun e => e ▸ almost.refl _) fun h => (hs i j h).1⟩, (unbounded_iff T hi).1 hu⟩

/-! ## The unequal case via an increasing unbounded scale -/

lemma unequal_case (hb : bounding b) (hd : dominating d) (hbd : b < d) : BT b := by
  obtain ⟨U, hU, hu⟩ := hb.1
  obtain ⟨a, ha⟩ := number_family hU
  obtain ⟨f, hf⟩ := build (fun i (u : Iio i → SeqN) f =>
    Monotone f ∧ dom (a i) f ∧ ∀ j, dom (u j) f) fun i u =>
    let ⟨g, hg⟩ := hb.bound (smallIndex i) u
    ⟨roof (a i + g), roof_mono _, ⟨0, fun _ _ => le_self_add.trans (le_roof (a i + g) le_rfl)⟩,
      fun j => (hg j).trans ⟨0, fun _ _ => le_add_self.trans (le_roof (a i + g) le_rfl)⟩⟩
  obtain ⟨g, hg⟩ := not_forall.1 fun h =>
    ((mk_range_le.trans_eq (mk_ord_toType b)).trans_lt hbd).not_ge (hd.2 (range f) h)
  have h : WeakTower fun i => {n | f i n < g n} :=
    ⟨⟨fun i h => let ⟨N, hN⟩ := h.bddAbove
        hg ⟨_, ⟨i, rfl⟩, N + 1, fun n hn => not_lt.1 fun h' => (hN h').not_gt hn⟩,
      fun i j hij => let ⟨N, hN⟩ := (hij.eq_or_lt.elim (fun e => e ▸ ⟨0, fun _ _ => le_rfl⟩)
          fun h => (hf j).2.2 ⟨i, h⟩ : dom (f i) (f j))
        ⟨N, fun n h hn => (hN n hn).trans_lt h⟩⟩,
      fun ⟨h, hh⟩ => hu ⟨fun n => roof g (h n), fun x hx => let ⟨i, e⟩ := ha x hx
        e ▸ (hf i).2.1.trans (let ⟨N, hn⟩ := hh i; ⟨N, fun n hN => let ⟨m, hm, h1, h2⟩ := hn n hN
          ((hf i).1 h1).trans ((le_of_lt hm).trans (le_roof g h2))⟩)⟩⟩
  exact refine_large (h.free_gen h.ne) (h.allTall_gen id finite_id) (h.add_gen hb h.1) _
    (basic_mem _) h.large

/-! ## The equal case by diagonalizing in the filter -/

lemma from_filter (hb : bounding b) (hd : dominating d)
    (hf : free F) (ht : allTall F) (hl : lowerAdd b F) : BT b := by
  obtain rfl | hlt := (b_le_d hb hd).eq_or_lt
  · obtain ⟨D, hD, hdom⟩ := hd.1
    obtain ⟨f, hcov⟩ := number_family hD
    choose A ha hmiss using fun i => ht.unbounded (f i)
    exact refine_large hf (ht id finite_id) hl A ha fun ⟨h, hh⟩ =>
      let ⟨x, hx, hdx⟩ := hdom h; let ⟨i, e⟩ := hcov x hx; hmiss i ((hh i).dom (e ▸ hdx))
  exact unequal_case hb hd hlt

/-! ## Why the stronger sufficient inequality excludes singular d -/

lemma avoid_small (ht : allTall F) (hl : lowerAdd d F) {D : Set SeqN} (hd : #D < d) :
    ∃ X ∈ F, ∀ g ∈ D, ¬ hits X g := by
  choose A ha hgap using fun g : D => ht.unbounded g.val
  have hsub : range A ⊆ F := by
    rintro _ ⟨g, rfl⟩
    exact ha g
  obtain ⟨X, hx, hX⟩ := hl _ hsub (mk_range_le.trans_lt hd)
  refine ⟨X, hx, fun g hg h => ?_⟩
  exact hgap ⟨g, hg⟩ (h.almost (hX _ ⟨⟨g,hg⟩,rfl⟩))

lemma no_small_cover (hf : free F) (ht : allTall F) (hl : lowerAdd d F)
    {I : Type} (hi : #I < d) (D : I → Set SeqN) (hd : ∀ i, #(D i) < d) :
    ¬ ∀ g, ∃ i, ∃ f ∈ D i, dom g f := by
  choose X hx hgap using fun i => avoid_small ht hl (hd i)
  have hsub : range X ⊆ F := by
    rintro _ ⟨i, rfl⟩
    exact hx i
  obtain ⟨Y, hy, hY⟩ := hl _ hsub (mk_range_le.trans_lt hi)
  intro h
  obtain ⟨i, f, hfi, hdom⟩ := h (enumeration Y)
  exact hgap i f hfi ((hit_of_enum (hf.2.1 _ hy) hdom).almost (hY _ ⟨i, rfl⟩))

end OMA.S_mo_238718

theorem OMA.solution : type_of% @OMA.S_mo_238718.main := by
  exact ⟨S_mo_238718.numbers, fun b d hb hd =>
    ⟨⟨fun h => let ⟨T, ht⟩ := S_mo_238718.weak_of_BT h
        ⟨_, ht.free_gen ht.ne, ht.allTall_gen, ht.add_gen hb ht.1⟩,
      fun ⟨F, hf, ht, hl⟩ => S_mo_238718.from_filter hb hd hf ht hl⟩,
    ⟨fun h => let ⟨T, ht⟩ := S_mo_238718.weak_of_BT h; ⟨_, ht.free_gen ht.ne, ht.four_images hb⟩,
      fun ⟨F, hf, h⟩ => S_mo_238718.from_filter hb hd hf (fun q hq => (h q hq).2.tall_add.1)
        (h id S_mo_238718.finite_id).2.tall_add.2⟩,
    fun ⟨F, hf, ht, hl⟩ => S_mo_238718.from_filter hb hd hf ht fun A ha hs =>
      hl A ha (hs.trans_le (S_mo_238718.b_le_d hb hd))⟩⟩
