import OMAStatements.S_mo_490696

namespace OMA.P490696

open OMA.S_mo_490696 Relation

section general
variable {R I : Type} (D : Diagram R I)

lemma gen_over (i : I) : D.gen (D.overC i).1 = D.gen (D.overC i).2 := by
  have h : D.gen (D.overC i).1 * (D.gen (D.overC i).2)⁻¹ = 1 :=
    PresentedGroup.one_of_mem (rels := D.rels)
      (x := FreeGroup.of (D.overC i).1 * (FreeGroup.of (D.overC i).2)⁻¹) ⟨i, Or.inl rfl⟩
  exact mul_inv_eq_one.1 h

lemma gen_under (i : I) : D.gen (D.underC i).2 =
    (D.gen (D.overC i).1)⁻¹ * D.gen (D.underC i).1 * D.gen (D.overC i).1 := by
  have h : (D.gen (D.overC i).1)⁻¹ * D.gen (D.underC i).1 * D.gen (D.overC i).1 *
      (D.gen (D.underC i).2)⁻¹ = 1 :=
    PresentedGroup.one_of_mem (rels := D.rels)
      (x := (FreeGroup.of (D.overC i).1)⁻¹ * FreeGroup.of (D.underC i).1 * FreeGroup.of (D.overC i).1 *
      (FreeGroup.of (D.underC i).2)⁻¹) ⟨i, Or.inr rfl⟩
  exact (mul_inv_eq_one.1 h).symm

lemma gen_coloring : D.IsColoring D.gen := fun i => ⟨gen_over D i, gen_under D i⟩

lemma lift_ok {G : Type} [Group G] {c : R → G} (hc : D.IsColoring c) :
    ∀ w ∈ D.rels, FreeGroup.lift c w = 1 := by
  rintro w ⟨i, rfl | rfl⟩
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [(hc i).1, mul_inv_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [← (hc i).2, mul_inv_cancel]

/-- The homomorphism given by a coloring. -/
def ofCol {G : Type} [Group G] (c : R → G) (hc : D.IsColoring c) : D.Grp →* G :=
  PresentedGroup.toGroup (lift_ok D hc)

lemma ofCol_gen {G : Type} [Group G] (c : R → G) (hc : D.IsColoring c) (r : R) :
    ofCol D c hc (D.gen r) = c r := PresentedGroup.toGroup.of _

lemma hom_ext {G : Type} [Group G] {f g : D.Grp →* G} (h : ∀ r, f (D.gen r) = g (D.gen r)) :
    f = g := PresentedGroup.ext h

lemma map_col {G : Type} [Group G] (f : D.Grp →* G) : D.IsColoring fun r => f (D.gen r) := by
  intro i
  refine ⟨congrArg f (gen_over D i), ?_⟩
  show f _ = _
  rw [gen_under]; simp

/-- Homomorphisms are colorings. -/
def homEquiv (G : Type) [Group G] : (D.Grp →* G) ≃ {c : R → G // D.IsColoring c} where
  toFun f := ⟨fun r => f (D.gen r), map_col D f⟩
  invFun c := ofCol D c.1 c.2
  left_inv f := hom_ext D fun r => ofCol_gen D _ _ r
  right_inv c := Subtype.ext (funext fun r => ofCol_gen D _ _ r)

lemma const_col {G : Type} [Group G] (g : G) : D.IsColoring fun _ => g := fun i => by simp

/-- Two generators agree in any quotient where conjugation is trivial. -/
lemma conn_eq (hD : D.Connected) {G : Type} (f : R → G)
    (h : ∀ i, f (D.overC i).1 = f (D.overC i).2 ∧ f (D.underC i).1 = f (D.underC i).2) (r s : R) :
    f r = f s := by
  have := hD r s
  induction this with
  | rel x y hxy =>
    obtain ⟨i, hi | hi⟩ := hxy
    · have := (h i).1; rwa [hi] at this
    · have := (h i).2; rwa [hi] at this
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

lemma ab_eq (hD : D.Connected) (r s : R) :
    Abelianization.of (D.gen r) = Abelianization.of (D.gen s) := by
  refine conn_eq D hD (fun r => Abelianization.of (D.gen r)) (fun i => ⟨?_, ?_⟩) r s
  · exact congrArg _ (gen_over D i)
  · show _ = Abelianization.of (D.gen (D.underC i).2)
    rw [gen_under, map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]

lemma abel_iso (hD : D.Connected) (r : R) : ∃ φ : Abelianization D.Grp ≃* Multiplicative ℤ,
        ∀ s, φ (Abelianization.of (D.gen s)) = Multiplicative.ofAdd 1 := by
  let f : Abelianization D.Grp →* Multiplicative ℤ :=
    Abelianization.lift (ofCol D (fun _ => Multiplicative.ofAdd 1) (const_col D _))
  let g : Multiplicative ℤ →* Abelianization D.Grp := zpowersHom _ (Abelianization.of (D.gen r))
  have hf : ∀ s, f (Abelianization.of (D.gen s)) = Multiplicative.ofAdd 1 := fun s => by
    show Abelianization.lift _ (Abelianization.of _) = _
    rw [Abelianization.lift_apply_of, ofCol_gen]
  have hg : g (Multiplicative.ofAdd 1) = Abelianization.of (D.gen r) := by
    show zpowersHom _ _ _ = _
    rw [zpowersHom_apply]; simp
  refine ⟨MonoidHom.toMulEquiv f g ?_ ?_, hf⟩
  · refine Abelianization.hom_ext _ _ (hom_ext D fun s => ?_)
    show g (f (Abelianization.of (D.gen s))) = Abelianization.of (D.gen s)
    rw [hf, hg]; exact ab_eq D hD r s
  · refine MonoidHom.ext_mint ?_
    show f (g (Multiplicative.ofAdd 1)) = Multiplicative.ofAdd 1
    rw [hg, hf]

lemma closure_top (hD : D.Connected) (r : R) : Subgroup.normalClosure {D.gen r} = ⊤ := by
  set N := Subgroup.normalClosure {D.gen r} with hN
  have hr : D.gen r ∈ N := Subgroup.subset_normalClosure rfl
  have key : ∀ s, (D.gen s ∈ N) = (D.gen r ∈ N) := by
    intro s
    refine conn_eq D hD (fun s => D.gen s ∈ N) (fun i => ⟨?_, ?_⟩) s r
    · show (D.gen _ ∈ N) = (D.gen _ ∈ N)
      rw [gen_over]
    · show (D.gen _ ∈ N) = (D.gen _ ∈ N)
      rw [gen_under]
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · have := (Subgroup.normalClosure_normal (s := {D.gen r})).conj_mem _ h (D.gen (D.overC i).1)⁻¹
        rwa [inv_inv] at this
      · have := (Subgroup.normalClosure_normal (s := {D.gen r})).conj_mem _ h (D.gen (D.overC i).1)
        convert this using 1; group
  have hle : Subgroup.closure (Set.range (PresentedGroup.of (rels := D.rels))) ≤ N := by
    rw [Subgroup.closure_le]
    rintro _ ⟨s, rfl⟩
    show D.gen s ∈ N
    rw [key s]; exact hr
  rw [PresentedGroup.closure_range_of] at hle
  exact top_le_iff.1 hle

/-! ### The bubble move -/

lemma bubble_iso (r s : R) : ∃ e : D.Grp ≃* (D.bubble r s).Grp,
    ∀ t, e (D.gen t) = (D.bubble r s).gen (Sum.inl t) := by
  have c1 : D.IsColoring fun t => (D.bubble r s).gen (Sum.inl t) := fun i =>
    gen_coloring (D.bubble r s) (some i)
  let c : R ⊕ Bool → D.Grp := Sum.elim D.gen fun b =>
    if b then (D.gen r)⁻¹ * D.gen s * D.gen r else D.gen r
  have c2 : (D.bubble r s).IsColoring c := by
    intro o
    cases o with
    | none => exact ⟨rfl, rfl⟩
    | some i => exact gen_coloring D i
  let f := ofCol D _ c1
  let g := ofCol (D.bubble r s) c c2
  have hf : ∀ t, f (D.gen t) = (D.bubble r s).gen (Sum.inl t) := ofCol_gen D _ c1
  have hg : ∀ t, g ((D.bubble r s).gen t) = c t := ofCol_gen _ c c2
  refine ⟨MonoidHom.toMulEquiv f g ?_ ?_, hf⟩
  · refine hom_ext D fun t => ?_
    show g (f (D.gen t)) = D.gen t
    rw [hf, hg]; rfl
  · refine hom_ext _ fun t => ?_
    show f (g ((D.bubble r s).gen t)) = (D.bubble r s).gen t
    rw [hg]
    rcases t with t | b
    · exact hf t
    · cases b with
      | false =>
        show f (D.gen r) = _
        rw [hf]; exact gen_over (D.bubble r s) none
      | true =>
        show f ((D.gen r)⁻¹ * D.gen s * D.gen r) = _
        rw [map_mul, map_mul, map_inv, hf, hf]; exact (gen_under (D.bubble r s) none).symm

end general

/-! ### The spun trefoil -/

lemma chain_conn {D : Diagram (Fin 7) (Fin 3)}
    (h : ∀ k : Fin 6, D.Adj k.castSucc k.succ ∨ D.Adj k.succ k.castSucc) : D.Connected := by
  have h0 : ∀ r : Fin 7, EqvGen D.Adj 0 r := by
    intro r
    induction r using Fin.induction with
    | zero => exact EqvGen.refl _
    | succ k ih =>
      refine EqvGen.trans _ _ _ ih ?_
      rcases h k with h | h
      · exact EqvGen.rel _ _ h
      · exact EqvGen.symm _ _ (EqvGen.rel _ _ h)
  exact fun r s => EqvGen.trans _ _ _ (EqvGen.symm _ _ (h0 r)) (h0 s)

lemma conn1 : spunTrefoil.Connected := by
  apply chain_conn
  unfold Diagram.Adj
  decide

lemma conn2 : changed.Connected := by
  apply chain_conn
  unfold Diagram.Adj
  decide

def ba : Braid3 := PresentedGroup.of 0
def bb : Braid3 := PresentedGroup.of 1

lemma braid : ba * bb * ba = bb * ba * bb := by
  have h : ba * bb * ba * (bb * ba * bb)⁻¹ = 1 := PresentedGroup.one_of_mem
    (x := FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
    (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹) (Set.mem_singleton _)
  exact mul_inv_eq_one.1 h

/-- Coloring of the spun trefoil by a pair with the braid relation. -/
def tcol {G : Type} [Group G] (a b : G) : Fin 7 → G :=
  ![a, a, b, b, a⁻¹ * b * a, a⁻¹ * b * a, a]

lemma tcol_ok {G : Type} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    spunTrefoil.IsColoring (tcol a b) := by
  have h1 : a⁻¹ * b * a = b * a * b⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc,
      h]
  intro i
  fin_cases i
  · exact ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    show b = (a⁻¹ * b * a)⁻¹ * a * (a⁻¹ * b * a)
    rw [eq_comm, mul_assoc, inv_mul_eq_iff_eq_mul]
    calc a * (a⁻¹ * b * a) = b * a := by group
      _ = (b * a * b⁻¹) * b := by group
      _ = _ := by rw [h1]
  · refine ⟨rfl, ?_⟩
    show a = b⁻¹ * (a⁻¹ * b * a) * b
    rw [h1]; group

section tre
abbrev T := spunTrefoil.Grp
def t (r : Fin 7) : T := spunTrefoil.gen r

lemma t01 : t 0 = t 1 := gen_over spunTrefoil 0
lemma t45 : t 4 = t 5 := gen_over spunTrefoil 1
lemma t23 : t 2 = t 3 := gen_over spunTrefoil 2
lemma t4 : t 4 = (t 0)⁻¹ * t 3 * t 0 := gen_under spunTrefoil 0
lemma t2 : t 2 = (t 4)⁻¹ * t 1 * t 4 := gen_under spunTrefoil 1
lemma t6 : t 6 = (t 2)⁻¹ * t 5 * t 2 := gen_under spunTrefoil 2

lemma t_braid : t 0 * t 2 * t 0 = t 2 * t 0 * t 2 := by
  have h4 : t 4 = (t 0)⁻¹ * t 2 * t 0 := by rw [t23]; exact t4
  have h2 : t 4 * t 2 = t 0 * t 4 := by
    conv_lhs => rw [t2]
    rw [← t01]; group
  rw [h4] at h2
  have h3 : t 0 * ((t 0)⁻¹ * t 2 * t 0 * t 2) = t 0 * (t 0 * ((t 0)⁻¹ * t 2 * t 0)) := by rw [h2]
  have e1 : t 0 * ((t 0)⁻¹ * t 2 * t 0 * t 2) = t 2 * t 0 * t 2 := by group
  have e2 : t 0 * (t 0 * ((t 0)⁻¹ * t 2 * t 0)) = t 0 * t 2 * t 0 := by group
  rw [e1, e2] at h3
  exact h3.symm

lemma t_col (r : Fin 7) : tcol (t 0) (t 2) r = t r := by
  have h4 : (t 0)⁻¹ * t 2 * t 0 = t 4 := by rw [t23]; exact t4.symm
  fin_cases r
  · rfl
  · exact t01
  · rfl
  · exact t23
  · exact h4
  · exact h4.trans t45
  · show t 0 = t 6
    rw [t6, ← t45, ← h4]
    have h := (tcol_ok t_braid) 2
    exact h.2

def toB : T →* Braid3 := ofCol spunTrefoil (tcol ba bb) (tcol_ok braid)

def fromB : Braid3 →* T := PresentedGroup.toGroup (f := ![t 0, t 2]) (by
  rintro w rfl
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  show t 0 * t 2 * t 0 * (t 2 * t 0 * t 2)⁻¹ = 1
  rw [t_braid, mul_inv_cancel])

lemma toB_t (r) : toB (t r) = tcol ba bb r := ofCol_gen _ _ _ r
lemma fromB_a : fromB ba = t 0 := PresentedGroup.toGroup.of _
lemma fromB_b : fromB bb = t 2 := PresentedGroup.toGroup.of _

def isoB : T ≃* Braid3 := MonoidHom.toMulEquiv toB fromB
  (hom_ext _ fun r => by
    show fromB (toB (t r)) = t r
    rw [toB_t, ← t_col r]
    fin_cases r <;> simp [tcol, fromB_a, fromB_b])
  (PresentedGroup.ext fun i => by
    fin_cases i
    · show toB (fromB ba) = ba
      rw [fromB_a, toB_t]; rfl
    · show toB (fromB bb) = bb
      rw [fromB_b, toB_t]; rfl)

/-- A coloring by transpositions. -/
lemma noncomm : ∃ x y : T, x * y ≠ y * x := by
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hab : a * b * a = b * a * b := by decide
  let f := ofCol spunTrefoil (tcol a b) (tcol_ok hab)
  refine ⟨t 0, t 2, fun h => ?_⟩
  have h1 := congrArg f h
  rw [map_mul, map_mul] at h1
  have h2 : f (t 0) = a := ofCol_gen _ _ _ 0
  have h3 : f (t 2) = b := ofCol_gen _ _ _ 2
  rw [h2, h3] at h1
  exact absurd h1 (by decide)

end tre

section chg
def u (r : Fin 7) : changed.Grp := changed.gen r

lemma u34 : u 3 = u 4 := gen_over changed 0
lemma u45 : u 4 = u 5 := gen_over changed 1
lemma u23 : u 2 = u 3 := gen_over changed 2
lemma u0 : u 0 = (u 3)⁻¹ * u 1 * u 3 := gen_under changed 0
lemma u2 : u 2 = (u 4)⁻¹ * u 1 * u 4 := gen_under changed 1
lemma u6 : u 6 = (u 2)⁻¹ * u 5 * u 2 := gen_under changed 2

lemma u_all (r : Fin 7) : u r = u 2 := by
  have h3 : u 3 = u 2 := u23.symm
  have h4 : u 4 = u 2 := u34.symm.trans h3
  have h5 : u 5 = u 2 := u45.symm.trans h4
  have h1 : u 1 = u 2 := by
    have h := u2
    rw [h4] at h
    have e : u 1 = u 2 * ((u 2)⁻¹ * u 1 * u 2) * (u 2)⁻¹ := by group
    rw [← h] at e
    rw [e]; group
  fin_cases r
  · show u 0 = u 2
    rw [u0, h1, h3]; group
  · exact h1
  · rfl
  · exact h3
  · exact h4
  · exact h5
  · show u 6 = u 2
    rw [u6, h5]; group

lemma isoZ : ∃ e : changed.Grp ≃* Multiplicative ℤ, ∀ r, e (changed.gen r) = Multiplicative.ofAdd 1 := by
  let f := ofCol changed (fun _ => Multiplicative.ofAdd (1 : ℤ)) (const_col _ _)
  let g : Multiplicative ℤ →* changed.Grp := zpowersHom _ (u 2)
  have hf : ∀ r, f (u r) = Multiplicative.ofAdd 1 := ofCol_gen _ _ _
  have hg : g (Multiplicative.ofAdd 1) = u 2 := by
    show zpowersHom _ _ _ = _
    rw [zpowersHom_apply]; simp
  refine ⟨MonoidHom.toMulEquiv f g ?_ ?_, hf⟩
  · refine hom_ext _ fun r => ?_
    show g (f (u r)) = u r
    rw [hf, hg, u_all r]
  · refine MonoidHom.ext_mint ?_
    show f (g (Multiplicative.ofAdd 1)) = Multiplicative.ofAdd 1
    rw [hg, hf]

end chg

end OMA.P490696

open OMA.P490696 OMA.S_mo_490696 in
theorem OMA.solution : type_of% @OMA.S_mo_490696.main :=
  ⟨fun _ _ D hD r => ⟨abel_iso D hD r, closure_top D hD r⟩,
    fun _ _ D G _ => ⟨homEquiv D G, fun _ _ => rfl⟩,
    fun _ _ D r s => bubble_iso D r s,
    ⟨conn1, ⟨isoB, toB_t 0, toB_t 2⟩, noncomm⟩,
    ⟨conn2, by decide, isoZ⟩⟩
