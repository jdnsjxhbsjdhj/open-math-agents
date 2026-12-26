import OMAStatements.S_mo_319127

/-!
# Reflective Set Theory: Counter-Reflection follows from Reflection

Source: https://mathoverflow.net/questions/319127
Credit: @Kay0k1

The first part is the Tarski-Vaught test: Reflection says exactly that V is an elementary
substructure of the universe.
-/

open OMA.S_mo_319127

private lemma absolute {M : Type} (E : M → M → Prop) (v : M)
    (hR : Reflection E v) (f : Fml) :
    ∀ env : ℕ → M, (∀ i, E (env i) v) →
      (Sat E (fun y => E y v) f env ↔ Sat E (fun _ => True) f env) := by
  induction f with
  | eq i j => intro env _; exact Iff.rfl
  | mem i j => intro env _; exact Iff.rfl
  | neg f ih => intro env h; exact not_congr (ih env h)
  | conj f g ihf ihg => intro env h; exact and_congr (ihf env h) (ihg env h)
  | ex f ih =>
    intro env h
    have hc : ∀ y, E y v → ∀ i, E (cons y env i) v := by
      intro y hy i
      cases i with
      | zero => exact hy
      | succ n => exact h n
    constructor
    · rintro ⟨y, hy, hs⟩
      exact ⟨y, trivial, (ih _ (hc y hy)).1 hs⟩
    · rintro ⟨y, -, hs⟩
      obtain ⟨z, hz, hs'⟩ := hR f env h ⟨y, hs⟩
      exact ⟨z, hz, (ih _ (hc z hz)).2 hs'⟩

theorem OMA.solution : type_of% @OMA.S_mo_319127.main := by
  refine ⟨fun M E v hR _ f env h => absolute E v hR f env h, ?_⟩
  intro M E v hR hne hext hsub hfound hinter hsing
  have htrans : ∀ x z : M, E x v → E z x → E z v := by
    intro x z hx hz
    by_contra hzv
    obtain ⟨t, ht⟩ := hinter x
    have htv : E t v := hsub x t (fun w hw => ((ht w).1 hw).2) hx
    have henv : ∀ i, E (cons x (fun _ => t) i) v := by
      intro i
      cases i with
      | zero => exact hx
      | succ n => exact htv
    obtain ⟨y, hyv, hy⟩ := hR (.conj (.mem 0 1) (.neg (.mem 0 2)))
      (cons x (fun _ => t)) henv ⟨z, hz, fun h => hzv ((ht z).1 h).1⟩
    exact hy.2 ((ht y).2 ⟨hyv, hy.1⟩)
  have hvv : ¬ E v v := by
    intro h
    obtain ⟨s, hs⟩ := hsing v
    have hvs : E v s := (hs v).2 ⟨h, rfl⟩
    obtain ⟨y, hy, hmin⟩ := hfound s ⟨v, hvs⟩
    have hyv : y = v := ((hs y).1 hy).2
    exact hmin v hvs (hyv.symm ▸ h)
  have hout : ∃ c d : M, E c d ∧ ¬ E c v := by
    by_contra hcon
    have hall : ∀ c d : M, E c d → E c v := by
      intro c d hcd
      by_contra hc
      exact hcon ⟨c, d, hcd, hc⟩
    obtain ⟨a, ha⟩ := hne
    let a1 : Fml := .mem 0 1
    let b1 : Fml := .ex (.mem 1 0)
    let iff1 : Fml := .conj (.neg (.conj a1 (.neg b1))) (.neg (.conj b1 (.neg a1)))
    let phi : Fml := .neg (.ex (.neg iff1))
    have key : ∀ y : M, Sat E (fun _ => True) phi (cons y (fun _ => a)) ↔
        ∀ z, (E z y ↔ ∃ w, E z w) := by
      intro y
      simp only [phi, iff1, a1, b1, Sat, cons, true_and]
      constructor
      · intro h z
        by_contra hz
        apply h
        refine ⟨z, fun hi => hz ⟨fun h1 => ?_, fun h2 => ?_⟩⟩
        · by_contra h3
          exact hi.1 ⟨h1, h3⟩
        · by_contra h3
          exact hi.2 ⟨h2, h3⟩
      · rintro h ⟨z, hz⟩
        exact hz ⟨fun hc => hc.2 ((h z).1 hc.1), fun hc => hc.2 ((h z).2 hc.1)⟩
    have hv : ∀ z, (E z v ↔ ∃ w, E z w) :=
      fun z => ⟨fun h => ⟨v, h⟩, fun ⟨w, hw⟩ => hall z w hw⟩
    obtain ⟨y, hyv, hy⟩ := hR phi (fun _ => a) (fun _ => ha) ⟨v, (key v).2 hv⟩
    have hyeq : y = v := hext y v (fun z => ((key y).1 hy z).trans (hv z).symm)
    exact hvv (hyeq ▸ hyv)
  refine ⟨htrans, hvv, hout, ?_⟩
  intro x
  obtain ⟨a, ha⟩ := hne
  let sigma : Fml := .neg (.ex (.neg (.ex (.mem 1 0))))
  have hV : Sat E (fun y => E y v) sigma (fun _ => a) := by
    simp only [sigma, Sat, cons]
    rintro ⟨z, hz, hno⟩
    apply hno
    obtain ⟨s, hs⟩ := hsing z
    have hzs : E z s := (hs z).2 ⟨hz, rfl⟩
    have henv : ∀ i : ℕ, E ((fun _ => z) i) v := fun _ => hz
    obtain ⟨y, hyv, hy⟩ := hR (.mem 1 0) (fun _ => z) henv ⟨s, hzs⟩
    exact ⟨y, hyv, hy⟩
  have hU := (absolute E v hR sigma (fun _ => a) (fun _ => ha)).1 hV
  simp only [sigma, Sat, cons, true_and] at hU
  by_contra hcon
  exact hU ⟨x, hcon⟩
