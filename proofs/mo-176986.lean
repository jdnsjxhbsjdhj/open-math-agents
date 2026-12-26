import OMAStatements.S_mo_176986

open OMA.S_mo_176986

private theorem ker_index {p : ℕ} {G Q : Type*} [Group G] [Group Q]
    [Finite Q] (h : Nat.Coprime p (Nat.card Q)) (f : G →* Q) :
    IsPrimeToPNormal p G f.ker := by
  let e := QuotientGroup.quotientKerEquivRange f
  refine ⟨inferInstance, Finite.of_injective e e.injective, ?_⟩
  rw [Nat.card_congr e.toEquiv]
  exact h.of_dvd_right (Subgroup.card_subgroup_dvd_card f.range)

private theorem residual_le {p : ℕ} {G : Type*} [Group G]
    {N : Subgroup G} (h : IsPrimeToPNormal p G N) : primeToPKer p G ≤ N :=
  (iInf_le _ N).trans (iInf_le _ h)

private theorem comap_mk_ker {G H : Type*} [Group G] [Group H]
    (f : G →* H) (N : Subgroup H) [N.Normal] :
    ((QuotientGroup.mk' N).comp f).ker = N.comap f := by
  ext x
  change (↑(f x) : H ⧸ N) = 1 ↔ f x ∈ N
  exact QuotientGroup.eq_one_iff _

private theorem lift_unique {G Q : Type*} [Group G] [Group Q]
    (N : Subgroup G) [N.Normal] {a b : G ⧸ N →* Q}
    (h : a.comp (QuotientGroup.mk' N) = b.comp (QuotientGroup.mk' N)) : a = b := by
  apply MonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
  exact DFunLike.congr_fun h g

theorem OMA.solution : type_of% @OMA.S_mo_176986.main := by
  intro p G H _ _
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro Q _ _ h f
    have hf := residual_le (ker_index h f)
    refine ⟨hf, ⟨QuotientGroup.lift _ f hf, rfl, ?_⟩⟩
    intro a ha
    exact lift_unique _ ha
  · intro f
    have hf : primeToPKer p G ≤ (primeToPKer p H).comap f := by
      intro x hx
      change f x ∈ primeToPKer p H
      simp only [primeToPKer, Subgroup.mem_iInf]
      intro N hN
      letI := hN.1
      letI := hN.2.1
      have h := residual_le (ker_index hN.2.2 ((QuotientGroup.mk' N).comp f))
      rw [comap_mk_ker] at h
      exact h hx
    let b := QuotientGroup.map (primeToPKer p G) (primeToPKer p H) f hf
    refine ⟨hf, b, rfl, ?_⟩
    intro h
    have hi : Function.Injective b := by
      apply (MonoidHom.ker_eq_bot_iff b).mp
      apply bot_unique
      intro x hx
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (primeToPKer p G) x
      have hg : f g ∈ primeToPKer p H := QuotientGroup.eq_one_iff _ |>.mp hx
      change (↑g : G ⧸ primeToPKer p G) = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      simp only [primeToPKer, Subgroup.mem_iInf]
      intro N hN
      letI := hN.1
      letI := hN.2.1
      obtain ⟨a, ha⟩ := h (G ⧸ N) hN.2.2 (QuotientGroup.mk' N)
      apply (QuotientGroup.eq_one_iff _).mp
      exact (DFunLike.congr_fun ha g).symm.trans ((residual_le (ker_index hN.2.2 a)) hg)
    refine ⟨hi, fun hs => ⟨hi, ?_⟩⟩
    intro y
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective (primeToPKer p H) y
    obtain ⟨g, rfl⟩ := hs k
    exact ⟨QuotientGroup.mk' _ g, rfl⟩
  · intro f hs hu
    let I := {N : Subgroup H // IsPrimeToPNormal p H N}
    let J := {N : Subgroup G // IsPrimeToPNormal p G N}
    let c : I → J := fun N => ⟨N.1.comap f, by
      letI := N.2.2.1
      simpa only [comap_mk_ker] using ker_index N.2.2.2 ((QuotientGroup.mk' N.1).comp f)⟩
    have hc : Function.Bijective c := by
      constructor
      · intro N M h
        obtain ⟨K, _, hk⟩ := hu (c N).1 (c N).2
        exact Subtype.ext ((hk _ ⟨N.2, rfl⟩).trans
          (hk _ ⟨M.2, congrArg Subtype.val h.symm⟩).symm)
      · intro M
        obtain ⟨N, ⟨hN, he⟩, _⟩ := hu M.1 M.2
        exact ⟨⟨N, hN⟩, Subtype.ext he⟩
    have reflect (N M : I) (h : (c N).1 ≤ (c M).1) : N.1 ≤ M.1 := by
      letI := N.2.2.1
      letI := M.2.2.1
      let a := (QuotientGroup.mk' N.1).prod (QuotientGroup.mk' M.1)
      have ha : IsPrimeToPNormal p H a.ker := ker_index
        (by rw [Nat.card_prod]; exact N.2.2.2.mul_right M.2.2.2) a
      have hk : a.ker = N.1 ⊓ M.1 := by
        ext x
        change ((↑x : H ⧸ N.1), (↑x : H ⧸ M.1)) = (1, 1) ↔ x ∈ N.1 ∧ x ∈ M.1
        rw [Prod.mk.injEq, QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff]
      intro x hx
      obtain ⟨y, hy⟩ := hs a.ker ha (QuotientGroup.mk' _ x)
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (a.ker.comap f) y
      have hm : (f g)⁻¹ * x ∈ a.ker := QuotientGroup.eq.mp hy
      rw [hk] at hm
      have hgN : f g ∈ N.1 := by
        simpa [mul_assoc] using N.1.mul_mem hx (N.1.inv_mem hm.1)
      have hgM : f g ∈ M.1 := h hgN
      simpa [mul_assoc] using M.1.mul_mem hgM hm.2
    let d (N : I) : G ⧸ (c N).1 →* H ⧸ N.1 := QuotientGroup.map _ _ f le_rfl
    have hd (N : I) : Function.Bijective (d N) := by
      refine ⟨?_, hs N.1 N.2⟩
      intro x y h
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (c N).1 x
      obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective (c N).1 y
      apply QuotientGroup.eq.mpr
      change f (g⁻¹ * k) ∈ N.1
      rw [map_mul, map_inv]
      exact QuotientGroup.eq.mp h
    have mono (N M : I) (h : N.1 ≤ M.1) : (c N).1 ≤ (c M).1 := fun _ hx => h hx
    have comm (N M : I) (h : N.1 ≤ M.1) (x) :
        QuotientGroup.map _ _ (MonoidHom.id H) h (d N x) =
          d M (QuotientGroup.map _ _ (MonoidHom.id G) (mono N M h) x) := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (c N).1 x
      rfl
    let F : profinitePrimeToPSubgroup p G →* profinitePrimeToPSubgroup p H :=
      { toFun := fun x => ⟨fun N => d N (x.val (c N)), fun N M h => by
          exact (comm N M h _).trans (congrArg (d M)
            (x.property (c N) (c M) (mono N M h)))⟩
        map_one' := Subtype.ext (funext fun N => map_one (d N))
        map_mul' := fun x y => Subtype.ext (funext fun N => map_mul (d N) _ _) }
    refine ⟨MulEquiv.ofBijective F ⟨?_, ?_⟩⟩
    · intro x y h
      apply Subtype.ext
      funext M
      obtain ⟨N, rfl⟩ := hc.2 M
      exact (hd N).1 (congrArg (fun z : profinitePrimeToPSubgroup p H => z.val N) h)
    · intro y
      let e : I ≃ J := Equiv.ofBijective c hc
      let v (N : I) := (MulEquiv.ofBijective (d N) (hd N)).symm (y.val N)
      have hv (N : I) : d N (v N) = y.val N :=
        (MulEquiv.ofBijective (d N) (hd N)).apply_symm_apply _
      let x := Equiv.piCongrLeft (fun M : J => G ⧸ M.1) e v
      have hx (N : I) : x (c N) = v N :=
        Equiv.piCongrLeft_apply_apply (fun M : J => G ⧸ M.1) e v N
      refine ⟨⟨x, ?_⟩, Subtype.ext (funext fun N => ?_)⟩
      · intro A B h
        obtain ⟨N, rfl⟩ := hc.2 A
        obtain ⟨M, rfl⟩ := hc.2 B
        rw [hx, hx]
        apply (hd M).1
        have hr := reflect N M h
        calc
          _ = QuotientGroup.map N.1 M.1 (MonoidHom.id H) hr (d N (v N)) :=
            (comm N M hr (v N)).symm
          _ = d M (v M) := by rw [hv N, hv M]; exact y.property N M hr
      · change d N (x (c N)) = y.val N
        rw [hx, hv]
