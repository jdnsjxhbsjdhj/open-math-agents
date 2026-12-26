import OMAStatements.S_mo_156577

open OMA.S_mo_156577

theorem OMA.solution : type_of% @OMA.S_mo_156577.main := by
  constructor
  · exact ⟨{ K := Bool, zero := false, one := true, add := xor, mul := Bool.and
             add_assoc := by decide
             add_comm := by decide
             zero_add := by decide
             add_self := by decide
             mul_assoc := by decide
             mul_comm := by decide
             one_mul := by decide
             zero_mul := by decide
             left_distrib := by decide
             one_ne_zero := by decide
             inv_exists := by decide
             mul_eq_zero := by decide }⟩
  intro k
  have sq (a : k.K) (h : k.mul a a = k.zero) : a = k.zero :=
    (k.mul_eq_zero a a h).elim id id
  have az (a : k.K) : k.add a k.zero = a := (k.add_comm _ _).trans (k.zero_add _)
  have mz (a : k.K) : k.mul a k.zero = k.zero := (k.mul_comm _ _).trans (k.zero_mul _)
  have cancel (a b : k.K) (h : k.add a b = k.zero) : a = b := by
    have hu := congrArg (k.add a) h
    rw [← k.add_assoc, k.add_self, k.zero_add, az] at hu
    exact hu.symm
  have he : SmoothCubics k := by
    constructor
    · intro x y z hx hy hz
      rcases k.mul_eq_zero _ _ hy with h | h
      · subst x
        rw [k.zero_mul, az] at hx
        rw [k.zero_mul, k.zero_add] at hz
        rcases k.mul_eq_zero _ _ hx with e | e
        · subst y
          rw [k.zero_mul, k.zero_add] at hz
          exact ⟨rfl, rfl, sq _ hz⟩
        · subst z
          rw [k.zero_mul, az] at hz
          exact ⟨rfl, sq _ hz, rfl⟩
      · subst z
        rw [mz, k.zero_add] at hx
        have h0 := sq _ hx
        subst x
        rw [k.zero_mul, k.zero_mul, k.zero_add, az] at hz
        exact ⟨rfl, sq _ hz, rfl⟩
    · intro x y z hx hz hy
      exact ⟨sq _ hx, sq _ hy, sq _ hz⟩
  have hd : ∀ p q, invD k p q → p = q := by
    rintro ⟨x, a, b⟩ ⟨y, c, d⟩ ⟨hp, _, hu, hv⟩
    have ha : a = k.zero := by
      have e := congrArg Prod.fst hp
      exact (az a).symm.trans e
    subst a
    simp only [plus, times, k.zero_mul, az] at hu hv
    exact Prod.ext hu.symm hv.symm
  let p : Point k := ((k.one,k.zero), k.zero,k.zero)
  let q : Point k := ((k.one,k.one), k.zero,k.zero)
  have hp : invE k p q := by
    simp only [invE, onE, invertWith, p, q, plus, times, k.zero_mul, k.one_mul,
      k.zero_add, k.add_self, az, and_self]
  have hne : p ≠ q := fun e => k.one_ne_zero (congrArg (fun a : Point k => a.1.2) e.symm)
  refine ⟨he, hd, ⟨p, q, hp, hne⟩, ?_, ?_⟩
  · rintro ⟨f,hf,hi⟩
    have h := hi p q hp
    exact hne (hf p q hp.1 hp.2.1 (Prod.ext
      (cancel _ _ (congrArg Prod.fst h)) (cancel _ _ (congrArg Prod.snd h))))
  · rintro ⟨f,hf,hi⟩
    exact hne (hf p q hp.1 hp.2.1 (hd _ _ (hi p q hp)))
