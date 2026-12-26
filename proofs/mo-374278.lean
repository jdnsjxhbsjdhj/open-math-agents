import OMAStatements.S_mo_374278

/-!
# Proof for finite-dimensional spectral sequence E_1-degeneration and Frolicher inequality

Source: https://mathoverflow.net/questions/374278
Credit: @Kay0k1
-/

private lemma cochain_finrank_eq {k A B C : Type} [Field k]
    [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [Module.Finite k B]
    [AddCommGroup C] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (hcomp : g.comp f = 0) :
    let H := LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype
    Module.finrank k H + Module.finrank k (LinearMap.range f) +
      Module.finrank k (LinearMap.range g) = Module.finrank k B := by
  intro H
  have hle : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨a, rfl⟩
    change (g.comp f) a = 0
    rw [hcomp]; rfl
  have hquot : Module.finrank k H +
      Module.finrank k ((LinearMap.range f).comap (LinearMap.ker g).subtype) =
      Module.finrank k (LinearMap.ker g) :=
    Submodule.finrank_quotient_add_finrank _
  have hcomap_equiv :
      ((LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[k] LinearMap.range f := by
    refine LinearEquiv.ofBijective
      (((LinearMap.ker g).subtype).comp ((LinearMap.range f).comap (LinearMap.ker g).subtype).subtype
        |>.codRestrict (LinearMap.range f) (fun x => x.2)) ?_
    constructor
    · intro x y hxy
      exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : LinearMap.range f → B) hxy))
    · rintro ⟨y, hy⟩
      refine ⟨⟨⟨y, hle hy⟩, hy⟩, ?_⟩
      ext; rfl
  have hcomap : Module.finrank k ((LinearMap.range f).comap (LinearMap.ker g).subtype) =
      Module.finrank k (LinearMap.range f) :=
    LinearEquiv.finrank_eq hcomap_equiv
  have hrn : Module.finrank k (LinearMap.range g) + Module.finrank k (LinearMap.ker g) =
      Module.finrank k B :=
    LinearMap.finrank_range_add_finrank_ker g
  omega

private lemma range_finrank_eq_zero_iff {k A B : Type} [Field k]
    [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [Module.Finite k B]
    (f : A →ₗ[k] B) :
    Module.finrank k (LinearMap.range f) = 0 ↔ f = 0 := by
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

private lemma range_finrank_pos_of_ne_zero {k A B : Type} [Field k]
    [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [Module.Finite k B]
    (f : A →ₗ[k] B) (hf : f ≠ 0) :
    1 ≤ Module.finrank k (LinearMap.range f) := by
  have hne : Module.finrank k (LinearMap.range f) ≠ 0 := by
    intro h
    exact hf ((range_finrank_eq_zero_iff f).mp h)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_374278.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Exact rank-nullity cohomology drop formula
    intro k A B C _ _ _ _ _ _ _ _ f g hcomp
    have heq := cochain_finrank_eq f g hcomp
    refine ⟨heq, by omega, ?_⟩
    constructor
    · intro hfin
      have hrf : Module.finrank k (LinearMap.range f) = 0 := by omega
      have hrg : Module.finrank k (LinearMap.range g) = 0 := by omega
      have : Module.Finite k (LinearMap.range g) := Module.Finite.range g
      have hg0 : g = 0 := by
        have hbot : LinearMap.range g = ⊥ := Submodule.finrank_eq_zero.mp hrg
        exact LinearMap.range_eq_bot.mp hbot
      exact ⟨(range_finrank_eq_zero_iff f).mp hrf, hg0⟩
    · rintro ⟨rfl, rfl⟩
      have hrf : Module.finrank k (LinearMap.range (0 : A →ₗ[k] B)) = 0 :=
        (range_finrank_eq_zero_iff _).mpr rfl
      have hrg : Module.finrank k (LinearMap.range (0 : B →ₗ[k] C)) = 0 := by
        rw [LinearMap.range_zero]; exact finrank_bot k C
      omega
  · -- (2) Single-page cohomology drop
    intro k V _ _ _ _ d hd
    have heq := cochain_finrank_eq d d hd
    have hdrop : Module.finrank k
        (LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype) +
        2 * Module.finrank k (LinearMap.range d) = Module.finrank k V := by
      omega
    refine ⟨hdrop, by omega, ?_, ?_⟩
    · constructor
      · intro hfin
        have hr : Module.finrank k (LinearMap.range d) = 0 := by omega
        exact (range_finrank_eq_zero_iff d).mp hr
      · intro hd0
        have hr : Module.finrank k (LinearMap.range d) = 0 :=
          (range_finrank_eq_zero_iff d).mpr hd0
        omega
    · intro hd0
      have hpos := range_finrank_pos_of_ne_zero d hd0
      omega
  · -- (3) Multi-page Frolicher inequality and E_1-degeneration criterion
    intro R hR dimV dimH rankD hdrop hstep
    have hsum : ∀ (m : ℕ) (hm : m < R),
        dimH ⟨m, hm⟩ + 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin R => j.val ≤ m), rankD j =
        dimV ⟨0, hR⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hfilt : Finset.univ.filter (fun j : Fin R => j.val ≤ 0) = {⟨0, hR⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hj; ext; exact Nat.eq_zero_of_le_zero hj
          · intro hj; subst hj; exact le_rfl
        rw [hfilt, Finset.sum_singleton]
        exact hdrop ⟨0, hR⟩
      | succ m ih =>
        intro hm
        have hm0 : m < R := by omega
        have hfilt : Finset.univ.filter (fun j : Fin R => j.val ≤ m + 1) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun j : Fin R => j.val ≤ m)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            by_cases h : j.val = m + 1
            · left; ext; exact h
            · right; exact Nat.le_of_lt_succ (lt_of_le_of_ne hj h)
          · rintro (rfl | hj)
            · exact le_rfl
            · exact le_trans hj (Nat.le_succ m)
        have hnotmem : (⟨m + 1, hm⟩ : Fin R) ∉
            Finset.univ.filter (fun j : Fin R => j.val ≤ m) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem]
        have hd := hdrop ⟨m + 1, hm⟩
        have hs : dimV ⟨m + 1, hm⟩ = dimH ⟨m, hm0⟩ := hstep ⟨m, hm0⟩ hm
        have hp := ih hm0
        rw [hs] at hd
        omega
    have htotal := hsum (R - 1) (by omega)
    have hfilt_all : Finset.univ.filter (fun j : Fin R => j.val ≤ R - 1) = Finset.univ := by
      ext j; simp; omega
    rw [hfilt_all] at htotal
    dsimp only
    refine ⟨by omega, ?_, ?_⟩
    · constructor
      · intro hfin
        have hsum_zero : ∑ j : Fin R, rankD j = 0 := by omega
        intro i
        exact (Finset.sum_eq_zero_iff.mp hsum_zero) i (Finset.mem_univ i)
      · intro hall
        have hsum_zero : ∑ j : Fin R, rankD j = 0 :=
          Finset.sum_eq_zero (fun i _ => hall i)
        omega
    · rintro ⟨i, hi⟩
      have hle : rankD i ≤ ∑ j : Fin R, rankD j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
