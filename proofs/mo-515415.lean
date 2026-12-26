import OMAStatements.S_mo_515415

open Cardinal OMA.S_mo_515415
open scoped Cardinal
open scoped Ordinal

variable {D I : Type} {k : Cardinal.{0}} {U : Vote D}

private theorem monoU (h : Ultra U) {A B : Test D} (ha : U A)
    (hab : ∀ x, A x → B x) : U B := by
  have e : (fun x => A x ∧ B x) = A := funext fun x => propext
    ⟨And.left, fun hx => ⟨hx, hab x hx⟩⟩
  exact ((h.meet A B).mp (by rw [e]; exact ha)).2

private theorem both (h : Ultra U) {A B : Test D} (a : U A) (b : U B) :
    U (fun x => A x ∧ B x) := (h.meet A B).mpr ⟨a,b⟩

private theorem allEv (h : Ultra U) {J : Type} {R : D → J → Prop}
    (hr : ∀ f : D → J, U (fun x => R x (f x))) [Nonempty J] :
    U (fun x => ∀ j, R x j) := by
  classical
  have hx : ∀ x, ∃ j, R x j → ∀ i, R x i := by
    intro x
    by_cases h' : ∀ i, R x i
    · exact ⟨Classical.arbitrary _, fun _ => h'⟩
    push Not at h'
    obtain ⟨i, hi⟩ := h'
    exact ⟨i, fun a => (hi a).elim⟩
  choose f hf using hx
  exact monoU h (hr f) hf

private theorem truth (h : Ultra U) (A : Test D) :
    U (fun x => A x ↔ U A) := by
  by_cases ha : U A
  · exact monoU h ha fun _ a => iff_of_true a ha
  exact monoU h ((h.neg A).mpr ha) fun _ a => iff_of_false a ha

private theorem fine {V : Vote (Pt k I)} (h : NF V) (hk : ℵ₀ < k) (i : I) :
    V (fun x => i ∈ x.val) := by
  have hs : #({i} : Set I) < k := by simpa using one_lt_aleph0.trans hk
  exact monoU h.toUltra (h.cone ⟨{i},hs⟩) fun _ a => a (Set.mem_singleton i)
private theorem bigIndex (k b : Cardinal.{0}) (hk : ℵ₀ < k) :
    ∃ I : Type, b ≤ #I ∧ k ≤ #I ∧ Nonempty ({s : Set I // #s < k} ↪ I) := by
  let c := max b k
  have hkc : k ≤ c := le_max_right _ _
  have hc : ℵ₀ ≤ c := hk.le.trans hkc
  let I : Type := (2 ^ c : Cardinal.{0}).out
  have hI : #I = 2 ^ c := Cardinal.mk_out _
  have hci : c ≤ #I := (Cardinal.cantor c).le.trans hI.ge
  refine ⟨I, (le_max_left b k).trans hci, hkc.trans hci, (Cardinal.le_def _ _).mp ?_⟩
  calc
    #{s : Set I // #s < k} ≤ #{s : Set I // #s ≤ c} := by
      let f : {s : Set I // #s < k} → {s : Set I // #s ≤ c} :=
        fun s => ⟨s.val, s.property.le.trans hkc⟩
      exact Cardinal.mk_le_of_injective (f := f)
        (fun _ _ h => Subtype.ext (congrArg (fun t : {s : Set I // #s ≤ c} => t.val) h))
    _ ≤ max #I ℵ₀ ^ c := Cardinal.mk_bounded_set_le I c
    _ = #I := by
      rw [max_eq_left (hc.trans hci), hI, ← Cardinal.power_mul, Cardinal.mul_eq_self hc]


private theorem diagOn {J L : Type} {W : Vote (Pt k L)} (h : NF W)
    (e : J ↪ L) (R : J → Test (Pt k L)) (hr : ∀ j, W (R j)) :
    W (fun z => ∀ j, e j ∈ z.val → R j z) := by
  let T : L → Test (Pt k L) := fun l z => ∀ j, e j = l → R j z
  apply monoU h.toUltra (h.diag T)
  intro z hz j hj
  have ht : W (T (e j)) := by
    apply monoU h.toUltra (hr j)
    intro y hy i hi
    rw [e.injective hi]; exact hy
  exact hz (e j) hj ht j rfl

private theorem existsU (h : Ultra U) {A : Test D} (ha : U A) : ∃ x, A x := by
  by_contra! hn
  exact (h.neg A).mp (monoU h h.top fun x _ => hn x) ha

variable (e : Pt k I ↪ I)

private def dom (x : Pt k I) (a : Pt k I) := e a ∈ x.val

private def Local (P : Test (Pt k I)) (x : Pt k I) (F : Vote (Pt k I)) : Prop :=
  Ultra F ∧ F (dom e x) ∧ F P ∧
  (∀ a, dom e x a → F (fun s => a.val ⊆ s.val)) ∧
  (∀ R : I → Test (Pt k I),
    F (fun s => ∀ i ∈ s.val, i ∈ x.val → F (R i) → R i s))

private def good (P : Test (Pt k I)) (x : Pt k I) :=
  ∃ F, Local e P x F

private theorem agreeU (h : Ultra U) {A B : Test D}
    (he : U (fun s => A s ↔ B s)) : U A ↔ U B :=
  ⟨fun a => monoU h (both h he a) fun _ t => t.1.mp t.2,
   fun b => monoU h (both h he b) fun _ t => t.1.mpr t.2⟩

private theorem down (hk : ℵ₀ < k) {V : Vote (Pt k I)} (v : NF V)
    {P : Test (Pt k I)} (hp : V (good e P)) :
    ∃ B : Vote (Pt k I), NF B ∧ Below B V ∧ B P := by
  classical
  have h : ∀ x, ∃ F, good e P x → Local e P x F := by
    intro x
    by_cases hx : good e P x
    · obtain ⟨F,hF⟩ := hx
      exact ⟨F, fun _ => hF⟩
    exact ⟨V, fun a => (hx a).elim⟩
  choose F hf using h
  have hF := monoU v.toUltra hp hf
  let B : Vote (Pt k I) := fun A => V (fun x => F x A)
  have hb : Ultra B := by
    constructor
    · exact monoU v.toUltra hF fun _ t => t.1.top
    · intro A
      unfold B
      rw [← v.neg (fun x => F x A)]
      exact agreeU v.toUltra (monoU v.toUltra hF fun _ t => t.1.neg A)
    · intro A C
      unfold B
      rw [← v.meet (fun x => F x A) (fun x => F x C)]
      exact agreeU v.toUltra (monoU v.toUltra hF fun _ t => t.1.meet A C)
  have hd : ∀ a, V (fun x => dom e x a) := fun a => fine v hk (e a)
  have sub := diagOn v e (fun a x => a.val ⊆ x.val) v.cone
  refine ⟨B, ⟨hb, ?_, ?_⟩, ?_, monoU v.toUltra hF fun _ t => t.2.2.1⟩
  · intro a
    exact monoU v.toUltra (both v.toUltra hF (hd a)) fun _ t => t.1.2.2.2.1 a t.2
  · intro R
    apply monoU v.toUltra (both v.toUltra hF (both v.toUltra sub
      (v.diag (fun i x => F x (R i)))))
    rintro x ⟨hx,hs,hr⟩
    apply monoU hx.1 (both hx.1 hx.2.1 (hx.2.2.2.2 R))
    rintro s ⟨ha,ht⟩ i hi hi'
    have hix := hs s ha hi
    exact ht i hi hix (hr i hix hi')
  · refine ⟨dom e, fun x A => F x (fun a => dom e x a ∧ A a), hd, ?_, ?_, ?_⟩
    · intro f hfd
      by_contra! hn
      have hn' := diagOn v e (fun a x => f x ≠ a) (fun a =>
        (v.neg (fun x => f x = a)).mpr (hn a))
      obtain ⟨x,hx,hy⟩ := existsU v.toUltra (both v.toUltra hfd hn')
      exact hy (f x) hx rfl
    · intro x A C ha
      have eq : (fun a => dom e x a ∧ A a) = (fun a => dom e x a ∧ C a) :=
        funext fun a => propext (and_congr_right (ha a))
      exact iff_of_eq (congrArg (F x) eq)
    · intro A
      apply agreeU v.toUltra
      apply monoU v.toUltra hF
      intro x hx
      exact (hx.1.meet (dom e x) A).trans (and_iff_right hx.2.1) |>.symm

private theorem evIff (h : Ultra U) (A B : Test D) :
    U (fun x => A x ↔ B x) ↔ (U A ↔ U B) := by
  refine ⟨agreeU h, fun he => ?_⟩
  exact monoU h (both h (truth h A) (truth h B))
    fun _ t => t.1.trans (he.trans t.2.symm)

private theorem evImp (h : Ultra U) {A B : Test D} (hab : U A → U B) :
    U (fun x => A x → B x) := by
  exact monoU h (both h (truth h A) (truth h B))
    fun _ t a => t.2.mpr (hab (t.1.mp a))

variable {L : Type} (j : I ↪ L)

private def proj (z : Pt k L) : Pt k I :=
  ⟨j ⁻¹' z.val, lt_of_le_of_lt (Cardinal.mk_le_of_injective
    (f := fun a : (j ⁻¹' z.val) => (⟨j a.val,a.property⟩ : z.val))
    (fun _ _ h => Subtype.ext (j.injective (congrArg Subtype.val h)))) z.property⟩

private theorem project {W : Vote (Pt k L)} (w : NF W) :
    NF (fun A : Test (Pt k I) => W (fun z => A (proj j z))) := by
  refine ⟨⟨w.top, fun A => w.neg _, fun A B => w.meet _ _⟩, ?_, ?_⟩
  · intro a
    have small : #(j '' a.val) < k := lt_of_le_of_lt Cardinal.mk_image_le a.property
    exact monoU w.toUltra (w.cone ⟨_,small⟩) fun _ hz i hi =>
      hz (Set.mem_image_of_mem j hi)
  · intro R
    exact diagOn w j (fun i z =>
      W (fun y => R i (proj j y)) → R i (proj j z)) (fun i =>
        monoU w.toUltra (truth w.toUltra (fun y => R i (proj j y))) fun _ t => t.mpr)

variable (r : Test (Pt k I) ↪ L)

/-- On each sample use the traces of the sampled measure-one sets. -/
private def traceF (B : Vote (Pt k I)) (z : Pt k L) (A : Test (Pt k I)) :=
  ∃ C, r C ∈ z.val ∧ B C ∧ ∀ a, dom e (proj j z) a → (A a ↔ C a)

private theorem transfer {W : Vote (Pt k L)} (w : NF W) (hk : ℵ₀ < k)
    (B : Vote (Pt k I)) (A : Pt k L → Test (Pt k I)) :
    W (fun z => traceF e j r B z (A z)) ↔ B (fun a => W (fun z => A z a)) := by
  let T : Test (Pt k I) := fun a => W (fun z => A z a)
  have ht : W (fun z => ∀ a, dom e (proj j z) a → (A z a ↔ T a)) :=
    diagOn w (e.trans j) (fun a z => A z a ↔ T a)
      (fun a => truth w.toUltra (fun z => A z a))
  constructor
  · intro h
    have sep : ∀ C : Test (Pt k I), W (fun z =>
        (∀ a, dom e (proj j z) a → (T a ↔ C a)) → T = C) := by
      intro C
      by_cases he : T = C
      · exact monoU w.toUltra w.top fun _ _ _ => he
      have hne : ∃ a, ¬ (T a ↔ C a) := by
        by_contra! hn
        exact he (funext fun a => propext (hn a))
      obtain ⟨a,ha⟩ := hne
      exact monoU w.toUltra (fine w hk (j (e a))) fun _ hz hc =>
        (ha (hc a hz)).elim
    have hs := diagOn w r (fun C z =>
      (∀ a, dom e (proj j z) a → (T a ↔ C a)) → T = C) sep
    obtain ⟨z,⟨C,cz,bc,hc⟩,hz,sz⟩ :=
      existsU w.toUltra (both w.toUltra h (both w.toUltra ht hs))
    have eq := sz C cz fun a ha => (hz a ha).symm.trans (hc a ha)
    change B T
    rw [eq]
    exact bc
  · intro h
    exact monoU w.toUltra (both w.toUltra (fine w hk (r T)) ht)
      fun _ hz => ⟨T,hz.1,h,hz.2⟩

private theorem constU (h : Ultra U) (p : Prop) : U (fun _ => p) ↔ p := by
  exact ⟨fun a => (existsU h a).choose_spec, fun a => monoU h h.top fun _ _ => a⟩

private theorem reflectGood {W : Vote (Pt k L)} (w : NF W) (hk : ℵ₀ < k)
    {B : Vote (Pt k I)} (b : NF B) {P : Test (Pt k I)} (bp : B P)
    (r' : Test (Pt k I) ↪ L) :
    W (fun z => good e P (proj j z)) := by
  let F := traceF e j r' B
  have tr : ∀ A : Pt k L → Test (Pt k I),
      W (fun z => F z (A z)) ↔ B (fun a => W (fun z => A z a)) :=
    transfer e j r' w hk B
  have fixed : ∀ A, W (fun z => F z A) ↔ B A := by
    intro A
    exact (tr (fun _ => A)).trans (iff_of_eq (congrArg B
      (funext fun a => propext (constU w.toUltra (A a)))))
  have ht := (fixed _).mpr b.top
  have hn : W (fun z => ∀ A : Test (Pt k I),
      F z (fun s => ¬ A s) ↔ ¬ F z A) := by
    apply allEv w.toUltra
    intro A
    apply (evIff w.toUltra _ _).mpr
    rw [w.neg, tr A, tr (fun z s => ¬ A z s)]
    simp only [w.neg, b.neg]
  have hm : W (fun z => ∀ A C : Test (Pt k I),
      F z (fun s => A s ∧ C s) ↔ F z A ∧ F z C) := by
    apply allEv w.toUltra
    intro A
    apply allEv w.toUltra
    intro C
    apply (evIff w.toUltra _ _).mpr
    rw [w.meet, tr A, tr C, tr (fun z s => A z s ∧ C z s)]
    simp only [w.meet, b.meet]
  have hd : W (fun z => F z (dom e (proj j z))) := by
    apply (tr (fun z => dom e (proj j z))).mpr
    exact monoU b.toUltra b.top fun a _ => fine w hk (j (e a))
  have hc : W (fun z => ∀ a, dom e (proj j z) a →
      F z (fun s => a.val ⊆ s.val)) :=
    diagOn w (e.trans j) (fun a z => F z (fun s => a.val ⊆ s.val))
      (fun a => (fixed _).mpr (b.cone a))
  have hg : W (fun z => ∀ R : I → Test (Pt k I),
      F z (fun s => ∀ i ∈ s.val, i ∈ (proj j z).val → F z (R i) → R i s)) := by
    apply allEv w.toUltra
    intro R
    apply (tr (fun z s => ∀ i ∈ s.val, i ∈ (proj j z).val →
      F z (R z i) → R z i s)).mpr
    apply monoU b.toUltra (b.diag (fun i a => W (fun z => R z i a)))
    intro a ha
    have aux : W (fun z => ∀ i, j i ∈ z.val →
        i ∈ a.val → F z (R z i) → R z i a) := by
      apply diagOn w j (fun i z => i ∈ a.val → F z (R z i) → R z i a)
      intro i
      apply evImp w.toUltra
      intro hi
      apply evImp w.toUltra
      intro hf
      exact ha i ((constU w.toUltra _).mp hi) ((tr (fun z => R z i)).mp hf)
    exact monoU w.toUltra aux fun _ hz i hi hzi => hz i hzi hi
  apply monoU w.toUltra (both w.toUltra ht (both w.toUltra hn (both w.toUltra hm
    (both w.toUltra hd (both w.toUltra ((fixed P).mpr bp) (both w.toUltra hc hg))))))
  rintro z ⟨zt,zn,zm,zd,zp,zc,zg⟩
  exact ⟨F z, ⟨zt,zn,zm⟩, zd,zp,zc,zg⟩

/-- At every stage take a diagonal intersection of the reflected tests
for all smaller ordinals. Fineness recovers each individual condition. -/

private theorem highTest (hk : ℵ₀ < k) (enc : Pt k I ↪ I)
    (V : MeasureNF k I)
    (step : ∀ P, V.val P → V.val (good enc P))
    (wf : WellFounded (Mitchell (k := k) (I := I)))
    (β : Ordinal.{0}) (size : β.card ≤ #I) :
    ∃ P, V.val P ∧ ∀ B : MeasureNF k I, B.val P → β ≤ (wf.apply B).rank := by
  classical
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    let t : β.ToType → Ordinal.{0} := Ordinal.typein (· < ·)
    have ht : ∀ i, t i < β := by
      intro i
      have h := Ordinal.typein_lt_type (α := β.ToType) (· < ·) i
      change t i < typeLT β.ToType at h
      rwa [Ordinal.type_toType] at h
    obtain ⟨f⟩ := (Cardinal.le_def β.ToType I).mp ((Cardinal.mk_toType β).le.trans size)
    choose P hp lower using fun i => ih (t i) (ht i)
      ((Ordinal.card_le_card (ht i).le).trans size)
    let R := fun i => good enc (P i)
    refine ⟨fun x => ∀ i, f i ∈ x.val → R i x,
      diagOn V.property f R (fun i => step _ (hp i)), ?_⟩
    intro B hb
    by_contra! hlt
    have hr : (wf.apply B).rank < typeLT β.ToType := by
      rwa [Ordinal.type_toType]
    obtain ⟨i,hi⟩ := Ordinal.typein_surj (α := β.ToType) (· < ·) hr
    have hR : B.val (good enc (P i)) :=
      monoU B.property.toUltra (both B.property.toUltra hb (fine B.property hk (f i)))
        fun _ hx => hx.1 i hx.2
    obtain ⟨A,a,ab,ha⟩ := down enc hk B.property hR
    have lt : (wf.apply (⟨A,a⟩ : MeasureNF k I)).rank < (wf.apply B).rank :=
      Acc.rank_lt_of_rel (wf.apply B) (show Mitchell ⟨A,a⟩ B from ab)
    have le := lower i ⟨A,a⟩ ha
    change t i = (wf.apply B).rank at hi
    rw [hi] at le
    exact lt.not_ge le

private theorem unstable (h : Super k) : ¬ ∃ α : Ordinal.{0}, SettlesAt k α := by
  rintro ⟨α,b,hb⟩
  obtain ⟨J,hJ,_,⟨enc⟩⟩ := bigIndex k (max b α.card) h.1
  obtain ⟨wf,heq⟩ := hb J ((le_max_left _ _).trans hJ)
  let L' := J ⊕ Test (Pt k J)
  let l : J ↪ L' := ⟨Sum.inl, Sum.inl_injective⟩
  let q : Test (Pt k J) ↪ L' := ⟨Sum.inr, Sum.inr_injective⟩
  obtain ⟨W,w⟩ := h.2 L'
  let V : MeasureNF k J := ⟨_, project l w⟩
  have step : ∀ P, V.val P → V.val (good enc P) :=
    fun _ hp => reflectGood enc l w h.1 V.property hp q
  obtain ⟨P,hp,lower⟩ := highTest h.1 enc V step wf α ((le_max_right _ _).trans hJ)
  have lt : (wf.apply V).rank < α := by
    rw [← heq]
    exact (Order.lt_succ _).trans_le
      (Ordinal.le_iSup (fun U => Order.succ (wf.apply U).rank) V)
  exact lt.not_ge (lower V hp)

theorem OMA.solution : type_of% @OMA.S_mo_515415.main := by
  refine ⟨fun _ h => unstable h, ?_⟩
  rintro ⟨k,h,_,hs⟩
  exact unstable h ⟨2,hs⟩
