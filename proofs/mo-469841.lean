import OMAStatements.S_mo_469841

/-!
# Periodicity of common bounds in the low cumulative hierarchy

Source: https://mathoverflow.net/questions/469841
Credit: @Cameron-Lyons

We identify the tower, including the finite-subset bottom, with the actual
ranks. At odd levels use disjoint copies of the coordinates. Their even
images can overlap only at fixed points, so common trace is sufficient
for assembling a single upper bound. At positive even levels take a finite
sample of singletons from an infinite orbit, alongside an arbitrary trace.
A missing coordinate could be inserted into a singleton without changing
its pullback, which forces surjectivity. The sample size is then invariant
under passing to any upper bound. At level zero cardinality works directly.
-/

open OMA.S_mo_469841 Function Set

namespace LowRankChanges

lemma rank0 (x : HF) : x.val.rank < Ordinal.omega0 := by
  simpa [ZFSet.mem_vonNeumann] using x.property

lemma below0 (x : HF) {y : ZFSet} (h : y ∈ x.val) :
    y ∈ ZFSet.vonNeumann (Ordinal.omega0 + (0 : ℕ)) := by
  simpa [ZFSet.mem_vonNeumann] using (ZFSet.rank_lt_of_mem h).trans (rank0 x)

lemma finiteMembers (x : HF) : {y : HF | y.val ∈ x.val}.Finite := by
  obtain ⟨a, ha, hx⟩ := ZFSet.mem_vonNeumann'.mp x.property
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (by simpa using ha)
  have : Finite ↥(ZFSet.vonNeumann.{0} (n : Ordinal)) := by
    rw [← Cardinal.mk_lt_aleph0_iff, ZFSet.cardinalMk_coe_sort, ZFSet.card_vonNeumann,
      Cardinal.preBeth_nat, Cardinal.lift_natCast]
    exact Cardinal.natCast_lt_aleph0
  exact Finite.of_injective
    (fun z : {y : HF | y.val ∈ x.val} =>
      (⟨z.val.val, hx z.property⟩ : ↥(ZFSet.vonNeumann (n : Ordinal))))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : ↥(ZFSet.vonNeumann.{0} (n : Ordinal)) => t.val) h)))

noncomputable def members (x : HF) : Finset HF := (finiteMembers x).toFinset

lemma in_members (x y : HF) : y ∈ members x ↔ y.val ∈ x.val := by
  simp [members]

lemma members_bijective : Bijective members := by
  classical
  constructor
  · intro x y h
    apply Subtype.ext
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      let a : HF := ⟨z, below0 x hz⟩
      exact (in_members y a).mp (h ▸ (in_members x a).mpr hz)
    · intro hz
      let a : HF := ⟨z, below0 y hz⟩
      exact (in_members x a).mp (h.symm ▸ (in_members y a).mpr hz)
  · intro A
    induction A using Finset.induction_on with
    | empty =>
      refine ⟨⟨∅, by simp [ZFSet.mem_vonNeumann]⟩, ?_⟩
      ext y
      simp [in_members]
    | @insert a A _ ih =>
      obtain ⟨x, rfl⟩ := ih
      have ha : Order.succ a.val.rank < Ordinal.omega0 := by
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (rank0 a)
        rw [hn]
        simpa [Nat.cast_succ, Order.succ_eq_add_one] using Ordinal.natCast_lt_omega0.{0} (n + 1)
      have hi : insert a.val x.val ∈ ZFSet.vonNeumann (Ordinal.omega0 + (0 : ℕ)) := by
        simpa [ZFSet.mem_vonNeumann, ZFSet.rank_insert] using And.intro ha (rank0 x)
      refine ⟨⟨insert a.val x.val, hi⟩, ?_⟩
      ext y
      simp [in_members]


lemma subsetPrev {n : ℕ} {y : ZFSet.{0}} :
    y ∈ ZFSet.vonNeumann (Ordinal.omega0 + ((n+1 : ℕ) : Ordinal)) ↔
    y ⊆ ZFSet.vonNeumann (Ordinal.omega0 + n) := by
  rw [Nat.cast_succ, ← add_assoc, ZFSet.vonNeumann_add_one, ZFSet.mem_powerset]

def unpack (n : ℕ) (y : RankLevel (n+1)) : Set (RankLevel n) :=
  {x | x.val ∈ y.val}

lemma unpack_bijective (n : ℕ) : Bijective (unpack n) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      let a : RankLevel n := ⟨z, (subsetPrev.mp x.property) hz⟩
      have hm : a ∈ unpack n x := hz
      rw [h] at hm
      exact hm
    · intro hz
      let a : RankLevel n := ⟨z, (subsetPrev.mp y.property) hz⟩
      have hm : a ∈ unpack n y := hz
      rw [← h] at hm
      exact hm
  · intro A
    let p := fun z : ZFSet.{0} => ∃ x ∈ A, x.val = z
    refine ⟨⟨ZFSet.sep p (ZFSet.vonNeumann (Ordinal.omega0 + n)),
      subsetPrev.mpr ZFSet.sep_subset⟩, ?_⟩
    ext a
    change a.val ∈ ZFSet.sep p _ ↔ a ∈ A
    rw [ZFSet.mem_sep]
    exact ⟨fun ⟨_, x, hx, he⟩ => Subtype.ext he ▸ hx,
      fun ha => ⟨a.property, a, ha, rfl⟩⟩

noncomputable def represent : (n : ℕ) → Level n ≃ RankLevel n
  | 0 => (Equiv.ofBijective members members_bijective).symm
  | n + 1 => (Equiv.Set.congr (represent n)).trans
      (Equiv.ofBijective (unpack n) (unpack_bijective n)).symm

lemma represented : RepresentsRanks := by
  refine ⟨represent, ?_, ?_⟩
  · intro x A
    rw [← in_members]
    have h : members (represent 0 A) = A :=
      (Equiv.ofBijective members members_bijective).apply_symm_apply A
    rw [h]
  · intro n x A
    change represent n x ∈ unpack n (represent (n+1) A) ↔ x ∈ A
    have h : unpack n (represent (n+1) A) = Equiv.Set.congr (represent n) A :=
      (Equiv.ofBijective (unpack n) (unpack_bijective n)).apply_symm_apply _
    rw [h]
    simp [Equiv.Set.congr]


noncomputable def atom (n : ℕ) : HF :=
  ⟨ZFSet.vonNeumann (n : Ordinal), ZFSet.vonNeumann_mem_of_lt (by
    simp)⟩

lemma atom_inj : Injective atom := by
  intro i j h
  have h' := ZFSet.vonNeumann_injective (congrArg Subtype.val h)
  exact Nat.cast_injective (R := Ordinal.{0}) h'

lemma tags : ∃ d : ℕ → HF → HF, ∀ i j x y, d i x = d j y → i = j ∧ x = y := by
  have : Infinite HF := Infinite.of_injective atom atom_inj
  have he : Cardinal.mk (HF × HF) = Cardinal.mk HF := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk HF)]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  exact ⟨fun i a => e (atom i, a), fun _ _ _ _ h =>
    ⟨atom_inj (Prod.mk.inj (e.injective h)).1, (Prod.mk.inj (e.injective h)).2⟩⟩

lemma change_id (n : ℕ) : change n id = id := by
  classical
  induction n with
  | zero =>
    funext A
    change Finset.image id (A : Finset HF) = A
    exact Finset.image_id
  | succ n ih =>
    funext A
    change change n id ⁻¹' (A : Set (Level n)) = A
    rw [ih]
    rfl

lemma comp_even (k : ℕ) (f g : HF → HF) :
    change (2*k) (f ∘ g) = change (2*k) f ∘ change (2*k) g := by
  classical
  induction k with
  | zero =>
    funext A
    change (A : Finset HF).image (f ∘ g) = (A.image g).image f
    exact Finset.image_image.symm
  | succ k ih =>
    rw [Nat.mul_succ]
    funext A
    change (Set.preimage (change (2*k) (f ∘ g))) ⁻¹' (A : Set (Set (Level (2*k)))) = _
    rw [ih]
    rfl

lemma comp_odd (k : ℕ) (f g : HF → HF) :
    change (2*k+1) (f ∘ g) = change (2*k+1) g ∘ change (2*k+1) f := by
  funext A
  change change (2*k) (f ∘ g) ⁻¹' (A : Set (Level (2*k))) = _
  rw [comp_even]
  rfl


lemma no_fixed_atom (x : HF)
    (h : ∀ f : HF → HF, Injective f → f x = x) : False := by
  obtain ⟨d, hd⟩ := tags
  have hi (i) : Injective (d i) := fun _ _ he => (hd _ _ _ _ he).2
  exact Nat.zero_ne_one (hd 0 1 x x ((h _ (hi 0)).trans (h _ (hi 1)).symm)).1

lemma trace_zero (A B : Level 0) : TraceEq 0 A B := by
  intro x hx
  exact (no_fixed_atom x hx).elim

lemma trace_of_red (n : ℕ) (A B : Level n) (h : Red n A B) : TraceEq n A B := by
  obtain ⟨f, hf, rfl⟩ := h
  cases n with
  | zero => exact trace_zero _ _
  | succ n =>
    intro x hx
    let S : Set (Level n) := B
    change change n f x ∈ S ↔ x ∈ S
    rw [hx f hf]

lemma red_trans (n : ℕ) (A B C : Level n) (h : Red n A B) (h' : Red n B C) :
    Red n A C := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨g, hg, rfl⟩ := h'
  obtain ⟨k, hk⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
  rcases hk with rfl | rfl
  · exact ⟨f ∘ g, hf.comp hg, by rw [comp_even]; rfl⟩
  · exact ⟨g ∘ f, hg.comp hf, by rw [comp_odd]; rfl⟩

lemma change_inj (k : ℕ) {f : HF → HF} (hf : Injective f) :
    Injective (change (2*k) f) := by
  have : Nonempty HF := ⟨atom 0⟩
  have h : invFun f ∘ f = id := funext (leftInverse_invFun hf)
  have hc := comp_even k (invFun f) f
  rw [h, change_id] at hc
  exact LeftInverse.injective (g := change (2*k) (invFun f)) (fun x =>
    congrFun hc.symm x)

lemma overlap_fixed (k : ℕ) {e f : HF → HF}
    (disj : ∀ x y, e x ≠ f y) {A B : Level (2*k)}
    (eq : change (2*k) e A = change (2*k) f B) (g : HF → HF) :
    change (2*k) g (change (2*k) e A) = change (2*k) e A := by
  classical
  let t : HF → HF := fun z => if z ∈ Set.range e then g z else z
  have ht : t ∘ e = g ∘ e := by
    funext x
    exact if_pos (Set.mem_range_self x)
  have hu : t ∘ f = f := by
    funext y
    have hy : f y ∉ Set.range e := fun ⟨x, h⟩ => disj _ _ h
    exact if_neg hy
  calc
    _ = change (2*k) (g ∘ e) A := by rw [comp_even]; rfl
    _ = change (2*k) t (change (2*k) e A) := by rw [← ht, comp_even]; rfl
    _ = change (2*k) (t ∘ f) B := by rw [eq, comp_even]; rfl
    _ = _ := by rw [hu, eq]


lemma odd_bounds (k : ℕ) (F : ℕ → Level (2*k+1)) :
    (∃ B, ∀ i, Red (2*k+1) (F i) B) ↔
      ∀ i j, TraceEq (2*k+1) (F i) (F j) := by
  constructor
  · rintro ⟨B, h⟩ i j x hx
    exact (trace_of_red _ _ _ (h i) x hx).trans (trace_of_red _ _ _ (h j) x hx).symm
  · intro ht
    obtain ⟨d, hd⟩ := tags
    have hi (i) : Injective (d i) := fun _ _ he => (hd _ _ _ _ he).2
    let S : ℕ → Set (Level (2*k)) := F
    let U : Set (Level (2*k)) := {z | ∃ i, ∃ x ∈ S i, change (2*k) (d i) x = z}
    refine ⟨U, fun i => ⟨d i, hi i, ?_⟩⟩
    change change (2*k) (d i) ⁻¹' U = S i
    ext x
    constructor
    · rintro ⟨j, y, hy, he⟩
      by_cases h : i = j
      · subst j
        exact (change_inj k (hi i) he) ▸ hy
      · let z := change (2*k) (d i) x
        have fixz : ∀ f : HF → HF, change (2*k) f z = z :=
          overlap_fixed k (fun _ _ he' => h (hd _ _ _ _ he').1) he.symm
        have hx : x = z := change_inj k (hi i) (fixz (d i)).symm
        have hyz : y = z := change_inj k (hi j) (he.trans (fixz (d j)).symm)
        have hz : z ∈ S j := hyz ▸ hy
        rw [hx]
        exact (ht j i z (fun f _ => fixz f)).mp hz
    · intro hx
      exact ⟨i, x, hx, rfl⟩

lemma zero_family (A : Level 0) :
    ∃ F : ℕ → Level 0, (∀ i, TraceEq 0 (F i) A) ∧
      Pairwise (fun i j => ¬ ∃ B, Red 0 (F i) B ∧ Red 0 (F j) B) := by
  classical
  let F : ℕ → Finset HF := fun i => (Finset.range i).image atom
  have c (i) : (F i).card = i := by
    simp [F, Finset.card_image_of_injective _ atom_inj]
  have count (i) (B : Finset HF) (h : Red 0 (F i) B) : i = B.card := by
    obtain ⟨f, hf, he⟩ := h
    change B.image f = F i at he
    rw [← c i, ← he, Finset.card_image_of_injective _ hf]
  refine ⟨F, fun _ => trace_zero _ _, ?_⟩
  rintro i j hij ⟨B, hi, hj⟩
  exact hij ((count i B hi).trans (count j B hj).symm)


/-- An infinite orbit on each even level. At the next even level,
a point becomes the collection of all subsets containing it. -/
lemma orbit (k : ℕ) : ∃ z : ℕ → Level (2*k), Injective z ∧
    ∀ i j, ∃ f : HF → HF, Injective f ∧ change (2*k) f (z i) = z j := by
  classical
  induction k with
  | zero =>
    let z : ℕ → Finset HF := fun i => {atom i}
    refine ⟨z, ?_, ?_⟩
    · intro i j h
      change ({atom i} : Finset HF) = {atom j} at h
      exact atom_inj (Finset.singleton_injective h)
    · intro i j
      refine ⟨Equiv.swap (atom i) (atom j), (Equiv.swap _ _).injective, ?_⟩
      change (z i).image (Equiv.swap (atom i) (atom j)) = z j
      simp [z]
  | succ k ih =>
    obtain ⟨z, hz, hs⟩ := ih
    rw [Nat.mul_succ]
    let w : ℕ → Set (Set (Level (2*k))) := fun i => {s | z i ∈ s}
    refine ⟨w, ?_, ?_⟩
    · intro i j h
      have h' : ({z i} : Set (Level (2*k))) ∈ w j :=
        h ▸ (show ({z i} : Set (Level (2*k))) ∈ w i from Set.mem_singleton _)
      exact hz (Set.mem_singleton_iff.mp h').symm
    · intro i j
      obtain ⟨f, hf, he⟩ := hs i j
      refine ⟨f, hf, ?_⟩
      change (Set.preimage (change (2*k) f)) ⁻¹' w i = w j
      ext s
      change change (2*k) f (z i) ∈ s ↔ z j ∈ s
      rw [he]

def core (k : ℕ) : Set (Set (Level (2*k))) :=
  {P | ∀ f : HF → HF, Injective f → change (2*k) f ⁻¹' P = P}

lemma orbit_outside (k : ℕ) {z : ℕ → Level (2*k)} (hz : Injective z)
    (hs : ∀ i j, ∃ f : HF → HF, Injective f ∧ change (2*k) f (z i) = z j)
    (P : Set (Level (2*k))) (hp : P.Finite) (i : ℕ) (hi : z i ∈ P) : P ∉ core k := by
  intro he
  apply hp.not_infinite
  refine (Set.infinite_range_of_injective hz).mono ?_
  rintro _ ⟨j, rfl⟩
  obtain ⟨f, hf, hij⟩ := hs i j
  have hm : z i ∈ change (2*k) f ⁻¹' P := (he f hf).symm ▸ hi
  rw [← hij]
  exact hm


def sample (k : ℕ) (z : ℕ → Level (2*k)) (i : ℕ) : Set (Set (Level (2*k))) :=
  (fun j => ({z j} : Set (Level (2*k)))) '' Set.Iio (i+2)

lemma sample_count (k : ℕ) {z : ℕ → Level (2*k)} (hz : Injective z) (i : ℕ) :
    (sample k z i).ncard = i+2 := by
  exact (Set.ncard_image_of_injective _ (Set.singleton_injective.comp hz)).trans
    (Set.ncard_Iio_nat _)

lemma compulsory_surj (k : ℕ) {z : ℕ → Level (2*k)} (hz : Injective z)
    (hs : ∀ i j, ∃ f : HF → HF, Injective f ∧ change (2*k) f (z i) = z j)
    (A B : Set (Set (Level (2*k)))) (i : ℕ) (f : HF → HF)
    (he : (Set.preimage (change (2*k) f)) ⁻¹' B = (A ∩ core k) ∪ sample k z i) :
    Surjective (change (2*k) f) := by
  intro x
  by_contra hx
  obtain ⟨j, hj, hne⟩ : ∃ j < i+2, z j ≠ x := by
    by_cases h : z 0 = x
    · exact ⟨1, by omega, fun h' => Nat.zero_ne_one (hz (h.trans h'.symm))⟩
    · exact ⟨0, by omega, h⟩
  have eq : change (2*k) f ⁻¹' {z j, x} = change (2*k) f ⁻¹' {z j} := by
    ext u
    have h : change (2*k) f u ≠ x := fun ha => hx ⟨u, ha⟩
    simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, h, or_false]
  have hsingle : ({z j} : Set (Level (2*k))) ∈ (Set.preimage (change (2*k) f)) ⁻¹' B := by
    rw [he]
    exact Or.inr ⟨j, hj, rfl⟩
  have hpair : ({z j, x} : Set (Level (2*k))) ∈ (A ∩ core k) ∪ sample k z i := by
    rw [← he, Set.mem_preimage, eq]
    exact hsingle
  rcases hpair with ⟨_, hc⟩ | ⟨l, _, hl⟩
  · exact orbit_outside k hz hs _ ((Set.finite_singleton x).insert (z j)) j
      (Set.mem_insert _ _) hc
  · change ({z l} : Set (Level (2*k))) = {z j, x} at hl
    have hj' : z j ∈ ({z l} : Set (Level (2*k))) := by rw [hl]; simp
    have hx' : x ∈ ({z l} : Set (Level (2*k))) := by rw [hl]; simp
    exact hne ((Set.mem_singleton_iff.mp hj').trans (Set.mem_singleton_iff.mp hx').symm)


lemma outside_sample (k : ℕ) {z : ℕ → Level (2*k)} (hz : Injective z)
    (hs : ∀ i j, ∃ f : HF → HF, Injective f ∧ change (2*k) f (z i) = z j)
    (i : ℕ) {P : Set (Level (2*k))} (hm : P ∈ sample k z i) : P ∉ core k := by
  obtain ⟨j, _, rfl⟩ := hm
  exact orbit_outside k hz hs _ (Set.finite_singleton _) j (Set.mem_singleton _)

lemma bound_count (k : ℕ) {z : ℕ → Level (2*k)} (hz : Injective z)
    (hs : ∀ i j, ∃ f : HF → HF, Injective f ∧ change (2*k) f (z i) = z j)
    (A B : Set (Set (Level (2*k)))) (i : ℕ)
    (h : Red (2*k+2) (show Set (Set (Level (2*k))) from (A ∩ core k) ∪ sample k z i) B) :
    (B \ core k).ncard = i+2 := by
  obtain ⟨f, hf, he⟩ := h
  let p := Set.preimage (change (2*k) f)
  have pi : Injective p := Set.preimage_injective.mpr (compulsory_surj k hz hs A B i f he)
  have ps : Surjective p := Set.preimage_surjective.mpr (change_inj k hf)
  have core_iff (P) : p P ∈ core k ↔ P ∈ core k := by
    constructor
    · intro hp
      have hfix : p (p P) = p P := hp f hf
      exact pi hfix ▸ hp
    · intro hp
      have hfix : p P = P := hp f hf
      rwa [hfix]
  have hmem (P) : p P ∈ B ↔ P ∈ (A ∩ core k) ∪ sample k z i := by
    change p ⁻¹' B = (A ∩ core k) ∪ sample k z i at he
    rw [← he]
    rfl
  have hset : B \ core k = p '' sample k z i := by
    ext Q
    obtain ⟨P, rfl⟩ := ps Q
    have mem : p P ∈ p '' sample k z i ↔ P ∈ sample k z i :=
      ⟨fun ⟨_, h, e⟩ => pi e ▸ h, fun h => ⟨P, h, rfl⟩⟩
    rw [Set.mem_sdiff, core_iff, hmem, mem]
    exact ⟨fun ⟨hp,hc⟩ => hp.resolve_left (fun h' => hc h'.2),
      fun hm => ⟨Or.inr hm, outside_sample k hz hs i hm⟩⟩
  rw [hset, Set.ncard_image_of_injective _ pi]
  exact sample_count k hz i


lemma even_family (k : ℕ) (A : Level (2*k)) :
    ∃ F : ℕ → Level (2*k), (∀ i, TraceEq (2*k) (F i) A) ∧
      Pairwise (fun i j => ¬ ∃ B, Red (2*k) (F i) B ∧ Red (2*k) (F j) B) := by
  cases k with
  | zero => exact zero_family A
  | succ k =>
    revert A
    rw [Nat.mul_succ]
    intro A
    obtain ⟨z, hz, hs⟩ := orbit k
    let S : Set (Set (Level (2*k))) := A
    let F : ℕ → Set (Set (Level (2*k))) := fun i => (S ∩ core k) ∪ sample k z i
    refine ⟨F, ?_, ?_⟩
    · intro i P hp
      change P ∈ core k at hp
      change P ∈ (S ∩ core k) ∪ sample k z i ↔ P ∈ S
      exact ⟨fun h => (h.resolve_right (fun hm => outside_sample k hz hs i hm hp)).1,
        fun h => Or.inl ⟨h, hp⟩⟩
    · rintro i j hij ⟨B, hi, hj⟩
      have eq := (bound_count k hz hs S B i hi).symm.trans (bound_count k hz hs S B j hj)
      exact hij (Nat.add_right_cancel eq)

end LowRankChanges

open LowRankChanges

theorem OMA.solution : type_of% @OMA.S_mo_469841.main := by
  refine ⟨represented, ?_, odd_bounds, even_family⟩
  intro n
  exact ⟨fun A => ⟨id, injective_id, congrFun (change_id n) A⟩,
    red_trans n, trace_of_red n⟩

