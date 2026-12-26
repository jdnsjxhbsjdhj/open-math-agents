import OMAStatements.S_mo_442716

open OMA.S_mo_442716

theorem OMA.solution : type_of% @OMA.S_mo_442716.main := by
  intro G _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: kernel of toProfinite is the intersection of finite-index normal subgroups
    intro g
    constructor
    · intro hg N
      have h1 := congrArg (fun x : ProfiniteCompletion G => x.1 N) hg
      change (QuotientGroup.mk g : G ⧸ N.1) = 1 at h1
      exact QuotientGroup.eq_one_iff g |>.mp h1
    · intro hall
      apply Subtype.ext
      funext N
      exact QuotientGroup.eq_one_iff g |>.mpr (hall N)
  · -- Part 2: every projection to G/N is surjective
    intro N q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨toProfinite G g, rfl⟩
  · -- Part 3: every homomorphism to a finite group factors through ProfiniteCompletion G
    intro H _ _ f
    have hnorm : f.ker.Normal := f.normal_ker
    have hfin : f.ker.FiniteIndex := by
      haveI : Finite (G ⧸ f.ker) :=
        Finite.of_injective (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f)
      exact ⟨Nat.card_pos.ne'⟩
    let Nf : FinNorm G := ⟨f.ker, hnorm, hfin⟩
    let proj : ProfiniteCompletion G →* G ⧸ f.ker :=
      { toFun := fun x => x.1 Nf
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine ⟨(QuotientGroup.kerLift f).comp proj, ?_⟩
    ext g
    rfl
  · -- Part 4: residual finiteness of Z (injectivity of toProfinite on Multiplicative Z)
    have hker : ∀ g : Multiplicative ℤ, g ∈ (toProfinite (Multiplicative ℤ)).ker → g = 1 := by
      intro g hg
      have hmem : ∀ N : FinNorm (Multiplicative ℤ), g ∈ N.1 := by
        intro N
        have h1 := congrArg (fun x : ProfiniteCompletion (Multiplicative ℤ) => x.1 N) hg
        exact QuotientGroup.eq_one_iff g |>.mp h1
      by_contra hne
      let n : ℤ := Multiplicative.toAdd g
      have hn : n ≠ 0 := by
        intro h0
        apply hne
        exact Multiplicative.toAdd.injective (by simpa [n] using h0)
      let m : ℕ := n.natAbs + 1
      have hm_pos : 0 < m := Nat.succ_pos _
      let q : Multiplicative ℤ →* Multiplicative (ZMod m) :=
        { toFun := fun x => Multiplicative.ofAdd ((Multiplicative.toAdd x : ℤ) : ZMod m)
          map_one' := by simp
          map_mul' := fun x y => by simp [map_add] }
      haveI : Finite (Multiplicative (ZMod m)) := by
        haveI : NeZero m := ⟨hm_pos.ne'⟩
        infer_instance
      haveI : Finite ((Multiplicative ℤ) ⧸ q.ker) :=
        Finite.of_injective (QuotientGroup.kerLift q) (QuotientGroup.kerLift_injective q)
      let Nm : FinNorm (Multiplicative ℤ) := ⟨q.ker, q.normal_ker, ⟨Nat.card_pos.ne'⟩⟩
      have hgm : g ∈ Nm.1 := hmem Nm
      have hzero : ((n : ℤ) : ZMod m) = 0 := by
        change Multiplicative.ofAdd ((n : ℤ) : ZMod m) = 1 at hgm
        exact Multiplicative.ofAdd.injective hgm
      have hdvd : (m : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n m).mp hzero
      have hnat_dvd : m ∣ n.natAbs := Int.natCast_dvd.mp hdvd
      have hle : m ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hnat_dvd
      omega
    exact (MonoidHom.ker_eq_bot_iff _).mp (by
      ext g
      exact ⟨hker g, fun hg => hg.symm ▸ one_mem _⟩)
