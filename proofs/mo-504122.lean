import OMAStatements.S_mo_504122

namespace OMA.S_mo_504122
noncomputable section
variable {G : Type} [Group G] {D : Bundle G}

@[simp] lemma start (p : Pt D) : shift p 1 = p := by
  simp [shift,D.unit]
@[simp] lemma steps (p : Pt D) (g h : G) : shift (shift p g) h = shift p (g*h) := by
  simp [shift,D.mul]

lemma carry {p q : Pt D} (e : Route D p q) (g : G) : Route D (shift p g) (shift q g) := by
  induction e with
  | stay => exact .stay _
  | along s t x y h => exact .along s t _ _ (D.translate s x t y h g)
  | glue θ s x =>
    simp only [shift]
    rw [← D.equiv]
    exact .glue _ _ _
  | rev _ ih => exact ih.rev
  | join _ _ ih jh => exact ih.join jh

def holGroup (p : Pt D) : Subgroup G where
  carrier := hol p
  one_mem' := by change Route D p (shift p 1);rw [start];exact .stay _
  mul_mem' := by
    intro a b ha hb
    change Route D p (shift p (a*b))
    rw [←steps]
    exact Route.join hb (carry ha b)
  inv_mem' := by
    intro g hg
    have e := carry (show Route D p (shift p g) from hg).rev g⁻¹
    simpa [hol] using e

lemma move {p q : Pt D} (e : Route D p q) : hol p = hol q := by
  ext g
  exact ⟨fun h => e.rev.join (Route.join h (carry e g)),
    fun h => e.join (Route.join h (carry e.rev g))⟩

lemma conj (p : Pt D) (g h : G) : h ∈ hol (shift p g) ↔ g*h*g⁻¹ ∈ hol p := by
  change Route D (shift p g) (shift (shift p g) h) ↔ Route D p (shift p (g*h*g⁻¹))
  constructor
  · intro e
    simpa using carry e g⁻¹
  · intro e
    simpa using carry e g

lemma test {p q : Pt D} (e : Route D p q) (f : Pt D → Prop)
    (h : ∀ n (s t : Δ n) x y, D.arc s x t y → (f ⟨n,s,x⟩ ↔ f ⟨n,t,y⟩))
    (k : ∀ m n (θ : Sim m n) s x, f ⟨n,stdSimplex.map θ s,x⟩ ↔ f ⟨m,s,D.pull θ x⟩) :
    f p ↔ f q := by
  induction e with
  | stay => exact Iff.rfl
  | along s t x y a => exact h _ _ _ _ _ a
  | glue θ s x => exact k _ _ θ s x
  | rev _ ih => exact ih.symm
  | join _ _ ih jh => exact ih.trans jh

lemma char (p : Pt D) (h : G) : h ∈ hol p ↔
    ∀ (f : Pt D → Prop), (∀ n (s t : Δ n) x y, D.arc s x t y → (f ⟨n,s,x⟩ ↔ f ⟨n,t,y⟩)) →
    (∀ m n (θ : Sim m n) s x, f ⟨n,stdSimplex.map θ s,x⟩ ↔ f ⟨m,s,D.pull θ x⟩) →
    (f p ↔ f (shift p h)) := by
  have inv {a b : Pt D} (e : Route D a b) : Route D p a ↔ Route D p b :=
    ⟨fun t => t.join e,fun t => t.join e.rev⟩
  exact ⟨fun e => test e,fun a => (a (Route D p)
    (fun _ s t x y e => inv (.along s t x y e))
    (fun _ _ θ s x => inv (.glue θ s x))).mp (.stay p)⟩
end
end OMA.S_mo_504122

namespace OMA.S_mo_504122
noncomputable section
variable {G Γ : Type} [Group G] [Group Γ] (ρ : Γ →* G)

def allowed (p : Pt (bar ρ)) : Prop := p.x.2 ∈ ρ.range

lemma onlyImage {g : G} (h : g ∈ hol (tip ρ)) : g ∈ ρ.range := by
  have eq := (char (tip ρ) g).mp h (allowed ρ)
  have e : allowed ρ (tip ρ) ↔ allowed ρ (shift (tip ρ) g) := by
    apply eq
    · intro n s t x y a
      change x = y at a
      subst y
      rfl
    · intro m n θ s x
      change x.2 ∈ ρ.range ↔ (ρ (x.1.val (θ 0)))⁻¹ * x.2 ∈ ρ.range
      have hy : ρ (x.1.val (θ 0)) ∈ ρ.range := ⟨_,rfl⟩
      exact ⟨fun i => ρ.range.mul_mem (ρ.range.inv_mem hy) i,fun i =>
        by simpa using ρ.range.mul_mem hy i⟩
  have d := e.mp (show (1:G) ∈ ρ.range from ρ.range.one_mem)
  change 1*g ∈ ρ.range at d
  simpa using d

def first : Sim 0 1 := ⟨fun _ => 0,monotone_const⟩
def last : Sim 0 1 := ⟨fun _ => 1,monotone_const⟩
def edge (γ : Γ) : Word Γ 1 :=
  ⟨fun i => if i = 0 then 1 else γ⁻¹,by simp⟩

lemma allImage (γ : Γ) : ρ γ ∈ hol (tip ρ) := by
  let w : (bar ρ).E 1 := (edge γ,1)
  let s : Δ 0 := ⟨fun _ => 1,by simp [stdSimplex,Ind]⟩
  have t (θ : Sim 0 1) : restrictWord θ (edge γ) = (⟨fun _ => 1,rfl⟩ : Word Γ 0) := by
    apply Subtype.ext
    funext i
    rw [show i = 0 from Fin.eq_zero i]
    simp [restrictWord]
  have p : (⟨0,s,(bar ρ).pull first w⟩ : Pt (bar ρ)) = tip ρ := by
    change (⟨0,s,(restrictWord first (edge γ),(ρ ((edge γ).val (first 0)))⁻¹ * 1)⟩ : Pt (bar ρ)) = _
    rw [t]
    simp [edge,first,tip,s]
  have q : (⟨0,s,(bar ρ).pull last w⟩ : Pt (bar ρ)) = shift (tip ρ) (ρ γ) := by
    change (⟨0,s,(restrictWord last (edge γ),(ρ ((edge γ).val (last 0)))⁻¹ * 1)⟩ : Pt (bar ρ)) = _
    rw [t]
    simp [edge,last,tip,shift,s,bar]
  change Route (bar ρ) (tip ρ) (shift (tip ρ) (ρ γ))
  rw [← q,← p]
  exact (Route.glue first s w).rev.join
    ((Route.along _ _ w w rfl).join (Route.glue last s w))
end
end OMA.S_mo_504122

open OMA.S_mo_504122

theorem OMA.solution : type_of% @OMA.S_mo_504122.main := by
  intro G _
  refine ⟨fun D p => ⟨⟨holGroup p,rfl⟩,fun _ h => move h,conj p,char p⟩,?_⟩
  intro Γ _ ρ
  exact Set.Subset.antisymm (fun _ h => onlyImage ρ h) (by rintro _ ⟨γ,rfl⟩;exact allImage ρ γ)
