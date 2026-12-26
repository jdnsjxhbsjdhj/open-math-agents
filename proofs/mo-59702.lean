import OMAStatements.S_mo_59702
import Mathlib

open OMA.S_mo_59702

namespace OMAMo59702Proof

private lemma z2_one_left {G A : Type} [Group G] [AddCommGroup A]
    (c : z2Group G A) (g : G) : c.val (1, g) = c.val (1, 1) := by
  have h := c.prop 1 1 g
  simp only [one_mul] at h
  exact eq_of_sub_eq_zero (by
    calc c.val (1, g) - c.val (1, 1)
        = c.val (1, g) - c.val (1, g) + c.val (1, g) - c.val (1, 1) := by abel
      _ = 0 := h)

private lemma z2_one_right {G A : Type} [Group G] [AddCommGroup A]
    (c : z2Group G A) (g : G) : c.val (g, 1) = c.val (1, 1) := by
  have h := c.prop g 1 1
  simp only [mul_one] at h
  exact eq_of_sub_eq_zero (by
    calc c.val (g, 1) - c.val (1, 1)
        = -(c.val (1, 1) - c.val (g, 1) + c.val (g, 1) - c.val (g, 1)) := by abel
      _ = 0 := by rw [h, neg_zero])

private lemma h2_congr {G H A : Type} [Group G] [Group H] [AddCommGroup A]
    (e : G ≃* H) : Nonempty (H2Triv G A ≃+ H2Triv H A) := by
  let fwdZ : z2Group G A →+ z2Group H A :=
    { toFun := fun c => ⟨fun p => c.val (e.symm p.1, e.symm p.2), fun g h k => by
        simpa [map_mul] using c.prop (e.symm g) (e.symm h) (e.symm k)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let bwdZ : z2Group H A →+ z2Group G A :=
    { toFun := fun c => ⟨fun p => c.val (e p.1, e p.2), fun g h k => by
        simpa [map_mul] using c.prop (e g) (e h) (e k)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let fwd : H2Triv G A →+ H2Triv H A :=
    QuotientAddGroup.lift (b2Group G A) ((QuotientAddGroup.mk' (b2Group H A)).comp fwdZ) (by
      rintro c ⟨b, hb⟩
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      refine ⟨fun h => b (e.symm h), ?_⟩
      funext ⟨h1, h2⟩
      have := congr_fun hb (e.symm h1, e.symm h2)
      simpa [fwdZ, twoCobound, map_mul] using this)
  let bwd : H2Triv H A →+ H2Triv G A :=
    QuotientAddGroup.lift (b2Group H A) ((QuotientAddGroup.mk' (b2Group G A)).comp bwdZ) (by
      rintro c ⟨b, hb⟩
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      refine ⟨fun g => b (e g), ?_⟩
      funext ⟨g1, g2⟩
      have := congr_fun hb (e g1, e g2)
      simpa [bwdZ, twoCobound, map_mul] using this)
  have hbf : bwd.comp fwd = AddMonoidHom.id _ := by
    apply QuotientAddGroup.addMonoidHom_ext; ext ⟨c, _⟩; simp [fwd, bwd, fwdZ, bwdZ]
  have hfb : fwd.comp bwd = AddMonoidHom.id _ := by
    apply QuotientAddGroup.addMonoidHom_ext; ext ⟨c, _⟩; simp [fwd, bwd, fwdZ, bwdZ]
  exact ⟨{ toFun := fwd, invFun := bwd, map_add' := fwd.map_add,
           left_inv := fun x => DFunLike.congr_fun hbf x,
           right_inv := fun x => DFunLike.congr_fun hfb x }⟩

private lemma h2_prod_equiv (G1 G2 A : Type) [CommGroup G1] [CommGroup G2] [AddCommGroup A] :
    Nonempty (H2Triv (G1 × G2) A ≃+
      H2Triv G1 A × H2Triv G2 A × (Additive G1 →+ Additive G2 →+ A)) := by
  let in1 (g1 : G1) : G1 × G2 := (g1, 1)
  let in2 (g2 : G2) : G1 × G2 := (1, g2)
  have hβ_add1 : ∀ (c : z2Group (G1 × G2) A) (g1 h1 : G1) (g2 : G2),
      (c.val (in1 (g1 * h1), in2 g2) - c.val (in2 g2, in1 (g1 * h1))) =
      (c.val (in1 g1, in2 g2) - c.val (in2 g2, in1 g1)) +
      (c.val (in1 h1, in2 g2) - c.val (in2 g2, in1 h1)) := by
    intro c g1 h1 g2
    have t1 := c.prop (in1 g1) (in1 h1) (in2 g2)
    have t2 := c.prop (in1 g1) (in2 g2) (in1 h1)
    have t3 := c.prop (in2 g2) (in1 g1) (in1 h1)
    have hc1 : in1 h1 * in2 g2 = in2 g2 * in1 h1 := mul_comm _ _
    have hc2 : in1 g1 * in2 g2 = in2 g2 * in1 g1 := mul_comm _ _
    have hm1 : in1 g1 * in1 h1 = in1 (g1 * h1) := by ext <;> simp [in1]
    rw [hc1, hm1] at t1; rw [hc2] at t2; rw [hm1] at t3
    calc c.val (in1 (g1 * h1), in2 g2) - c.val (in2 g2, in1 (g1 * h1))
        = (c.val (in1 g1, in2 g2) - c.val (in2 g2, in1 g1)) +
          (c.val (in1 h1, in2 g2) - c.val (in2 g2, in1 h1)) -
          ((c.val (in1 h1, in2 g2) - c.val (in1 (g1 * h1), in2 g2) +
            c.val (in1 g1, in2 g2 * in1 h1) - c.val (in1 g1, in1 h1)) -
           (c.val (in2 g2, in1 h1) - c.val (in2 g2 * in1 g1, in1 h1) +
            c.val (in1 g1, in2 g2 * in1 h1) - c.val (in1 g1, in2 g2)) +
           (c.val (in1 g1, in1 h1) - c.val (in2 g2 * in1 g1, in1 h1) +
            c.val (in2 g2, in1 (g1 * h1)) - c.val (in2 g2, in1 g1))) := by abel
      _ = _ := by rw [t1, t2, t3]; abel
  have hβ_add2 : ∀ (c : z2Group (G1 × G2) A) (g1 : G1) (g2 h2 : G2),
      (c.val (in1 g1, in2 (g2 * h2)) - c.val (in2 (g2 * h2), in1 g1)) =
      (c.val (in1 g1, in2 g2) - c.val (in2 g2, in1 g1)) +
      (c.val (in1 g1, in2 h2) - c.val (in2 h2, in1 g1)) := by
    intro c g1 g2 h2
    have t1 := c.prop (in1 g1) (in2 g2) (in2 h2)
    have t2 := c.prop (in2 g2) (in1 g1) (in2 h2)
    have t3 := c.prop (in2 g2) (in2 h2) (in1 g1)
    have hc1 : in2 g2 * in1 g1 = in1 g1 * in2 g2 := mul_comm _ _
    have hc2 : in2 h2 * in1 g1 = in1 g1 * in2 h2 := mul_comm _ _
    have hm2 : in2 g2 * in2 h2 = in2 (g2 * h2) := by ext <;> simp [in2]
    rw [hm2] at t1; rw [hc1] at t2; rw [hm2, hc2] at t3
    calc c.val (in1 g1, in2 (g2 * h2)) - c.val (in2 (g2 * h2), in1 g1)
        = (c.val (in1 g1, in2 g2) - c.val (in2 g2, in1 g1)) +
          (c.val (in1 g1, in2 h2) - c.val (in2 h2, in1 g1)) +
          ((c.val (in2 g2, in2 h2) - c.val (in1 g1 * in2 g2, in2 h2) +
            c.val (in1 g1, in2 (g2 * h2)) - c.val (in1 g1, in2 g2)) -
           (c.val (in1 g1, in2 h2) - c.val (in1 g1 * in2 g2, in2 h2) +
            c.val (in2 g2, in1 g1 * in2 h2) - c.val (in2 g2, in1 g1)) +
           (c.val (in2 h2, in1 g1) - c.val (in2 (g2 * h2), in1 g1) +
            c.val (in2 g2, in1 g1 * in2 h2) - c.val (in2 g2, in2 h2))) := by abel
      _ = _ := by rw [t1, t2, t3]; abel
  let βOf (c : z2Group (G1 × G2) A) : Additive G1 →+ Additive G2 →+ A :=
    { toFun := fun g1 =>
        { toFun := fun g2 =>
            c.val (in1 (Additive.toMul g1), in2 (Additive.toMul g2)) -
            c.val (in2 (Additive.toMul g2), in1 (Additive.toMul g1))
          map_zero' := by
            have h1 := z2_one_right c (in1 (Additive.toMul g1))
            have h2 := z2_one_left c (in1 (Additive.toMul g1))
            change c.val (in1 _, 1) - c.val (1, in1 _) = 0
            rw [h1, h2, sub_self]
          map_add' := fun g2 h2 => hβ_add2 c (Additive.toMul g1) (Additive.toMul g2) (Additive.toMul h2) }
      map_zero' := by
        apply AddMonoidHom.ext; intro g2
        have h1 := z2_one_left c (in2 (Additive.toMul g2))
        have h2 := z2_one_right c (in2 (Additive.toMul g2))
        change c.val (1, in2 _) - c.val (in2 _, 1) = 0
        rw [h1, h2, sub_self]
      map_add' := fun g1 h1 => by
        apply AddMonoidHom.ext; intro g2
        exact hβ_add1 c (Additive.toMul g1) (Additive.toMul h1) (Additive.toMul g2) }
  let res1Z : z2Group (G1 × G2) A →+ z2Group G1 A :=
    { toFun := fun c => ⟨fun p => c.val (in1 p.1, in1 p.2), fun g h k => by
        simpa [in1] using c.prop (in1 g) (in1 h) (in1 k)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let res2Z : z2Group (G1 × G2) A →+ z2Group G2 A :=
    { toFun := fun c => ⟨fun p => c.val (in2 p.1, in2 p.2), fun g h k => by
        simpa [in2] using c.prop (in2 g) (in2 h) (in2 k)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let βHom : z2Group (G1 × G2) A →+ (Additive G1 →+ Additive G2 →+ A) :=
    { toFun := βOf
      map_zero' := by ext g1 g2; simp [βOf]
      map_add' := fun a b => by
        ext g1 g2
        change (a.val _ + b.val _) - (a.val _ + b.val _) =
          (a.val _ - a.val _) + (b.val _ - b.val _)
        abel }
  let φZ : z2Group (G1 × G2) A →+ H2Triv G1 A × H2Triv G2 A × (Additive G1 →+ Additive G2 →+ A) :=
    AddMonoidHom.prod ((QuotientAddGroup.mk' (b2Group G1 A)).comp res1Z)
      (AddMonoidHom.prod ((QuotientAddGroup.mk' (b2Group G2 A)).comp res2Z) βHom)
  let φ : H2Triv (G1 × G2) A →+ H2Triv G1 A × H2Triv G2 A × (Additive G1 →+ Additive G2 →+ A) :=
    QuotientAddGroup.lift (b2Group (G1 × G2) A) φZ (by
      rintro c ⟨b, hb⟩
      apply Prod.ext
      · apply (QuotientAddGroup.eq_zero_iff _).mpr
        exact ⟨fun g1 => b (in1 g1), by funext ⟨x, y⟩; have := congr_fun hb (in1 x, in1 y); simpa [res1Z, twoCobound, in1] using this⟩
      · apply Prod.ext
        · apply (QuotientAddGroup.eq_zero_iff _).mpr
          exact ⟨fun g2 => b (in2 g2), by funext ⟨x, y⟩; have := congr_fun hb (in2 x, in2 y); simpa [res2Z, twoCobound, in2] using this⟩
        · ext g1 g2
          change c.val (in1 _, in2 _) - c.val (in2 _, in1 _) = 0
          have h1 := congr_fun hb (in1 (Additive.toMul (Additive.ofMul g1)), in2 (Additive.toMul (Additive.ofMul g2)))
          have h2 := congr_fun hb (in2 (Additive.toMul (Additive.ofMul g2)), in1 (Additive.toMul (Additive.ofMul g1)))
          rw [h1, h2]; dsimp [twoCobound]
          rw [mul_comm (in1 g1) (in2 g2)]; abel)
  let ψ1Z : z2Group G1 A →+ z2Group (G1 × G2) A :=
    { toFun := fun c1 => ⟨fun p => c1.val (p.1.1, p.2.1), fun g h k => c1.prop g.1 h.1 k.1⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ψ2Z : z2Group G2 A →+ z2Group (G1 × G2) A :=
    { toFun := fun c2 => ⟨fun p => c2.val (p.1.2, p.2.2), fun g h k => c2.prop g.2 h.2 k.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ψ3Z : (Additive G1 →+ Additive G2 →+ A) →+ z2Group (G1 × G2) A :=
    { toFun := fun β => ⟨fun p => β (Additive.ofMul p.1.1) (Additive.ofMul p.2.2), fun g h k => by
        show β (Additive.ofMul h.1) (Additive.ofMul k.2) -
          β (Additive.ofMul (g.1 * h.1)) (Additive.ofMul k.2) +
          β (Additive.ofMul g.1) (Additive.ofMul (h.2 * k.2)) -
          β (Additive.ofMul g.1) (Additive.ofMul h.2) = 0
        rw [show Additive.ofMul (g.1 * h.1) = Additive.ofMul g.1 + Additive.ofMul h.1 from rfl,
          show Additive.ofMul (h.2 * k.2) = Additive.ofMul h.2 + Additive.ofMul k.2 from rfl,
          map_add, AddMonoidHom.add_apply, map_add]
        abel⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ψ1 : H2Triv G1 A →+ H2Triv (G1 × G2) A :=
    QuotientAddGroup.lift (b2Group G1 A) ((QuotientAddGroup.mk' (b2Group (G1 × G2) A)).comp ψ1Z) (by
      rintro c1 ⟨b1, hb1⟩
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      exact ⟨fun p => b1 p.1, by funext ⟨g, h⟩; exact congr_fun hb1 (g.1, h.1)⟩)
  let ψ2 : H2Triv G2 A →+ H2Triv (G1 × G2) A :=
    QuotientAddGroup.lift (b2Group G2 A) ((QuotientAddGroup.mk' (b2Group (G1 × G2) A)).comp ψ2Z) (by
      rintro c2 ⟨b2, hb2⟩
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      exact ⟨fun p => b2 p.2, by funext ⟨g, h⟩; exact congr_fun hb2 (g.2, h.2)⟩)
  let ψ3 : (Additive G1 →+ Additive G2 →+ A) →+ H2Triv (G1 × G2) A :=
    (QuotientAddGroup.mk' (b2Group (G1 × G2) A)).comp ψ3Z
  let ψ : H2Triv G1 A × H2Triv G2 A × (Additive G1 →+ Additive G2 →+ A) →+ H2Triv (G1 × G2) A :=
    { toFun := fun t => ψ1 t.1 + ψ2 t.2.1 + ψ3 t.2.2
      map_zero' := by simp
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }
  have hφψ : φ.comp ψ = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext; rintro ⟨x1, x2, β⟩
    obtain ⟨c1, rfl⟩ := QuotientAddGroup.mk_surjective x1
    obtain ⟨c2, rfl⟩ := QuotientAddGroup.mk_surjective x2
    change φ (ψ1 (QuotientAddGroup.mk c1) + ψ2 (QuotientAddGroup.mk c2) + ψ3 β) = _
    have hconst1 : ∀ a : A, (⟨fun _ => a, fun _ _ _ => by abel⟩ : z2Group G1 A) ∈ b2Group G1 A :=
      fun a => ⟨fun _ => a, by funext _; simp [twoCobound]⟩
    have hconst2 : ∀ a : A, (⟨fun _ => a, fun _ _ _ => by abel⟩ : z2Group G2 A) ∈ b2Group G2 A :=
      fun a => ⟨fun _ => a, by funext _; simp [twoCobound]⟩
    apply Prod.ext
    · change QuotientAddGroup.mk (res1Z (ψ1Z c1 + ψ2Z c2 + ψ3Z β)) = QuotientAddGroup.mk c1
      apply QuotientAddGroup.eq.mpr
      have hdiff : -(res1Z (ψ1Z c1 + ψ2Z c2 + ψ3Z β)) + c1 =
          ⟨fun _ => -c2.val (1, 1), fun _ _ _ => by abel⟩ := by
        ext ⟨g, h⟩
        change -(c1.val (g, h) + c2.val (1, 1) + β (Additive.ofMul g) 0) + c1.val (g, h) = -c2.val (1, 1)
        rw [map_zero]; abel
      rw [hdiff]; exact hconst1 (-c2.val (1, 1))
    · apply Prod.ext
      · change QuotientAddGroup.mk (res2Z (ψ1Z c1 + ψ2Z c2 + ψ3Z β)) = QuotientAddGroup.mk c2
        apply QuotientAddGroup.eq.mpr
        have hdiff : -(res2Z (ψ1Z c1 + ψ2Z c2 + ψ3Z β)) + c2 =
            ⟨fun _ => -c1.val (1, 1), fun _ _ _ => by abel⟩ := by
          ext ⟨g, h⟩
          change -(c1.val (1, 1) + c2.val (g, h) + β 0 (Additive.ofMul h)) + c2.val (g, h) = -c1.val (1, 1)
          rw [show β 0 = 0 from map_zero β, AddMonoidHom.zero_apply]; abel
        rw [hdiff]; exact hconst2 (-c1.val (1, 1))
      · apply AddMonoidHom.ext; intro g1; apply AddMonoidHom.ext; intro g2
        change (c1.val (Additive.toMul g1, 1) + c2.val (1, Additive.toMul g2) + β g1 g2) -
          (c1.val (1, Additive.toMul g1) + c2.val (Additive.toMul g2, 1) + β 0 0) = β g1 g2
        rw [z2_one_right c1 (Additive.toMul g1), z2_one_left c1 (Additive.toMul g1),
          z2_one_left c2 (Additive.toMul g2), z2_one_right c2 (Additive.toMul g2),
          show β 0 = 0 from map_zero β, AddMonoidHom.zero_apply]
        abel
  have hψφ : ψ.comp φ = AddMonoidHom.id _ := by
    apply QuotientAddGroup.addMonoidHom_ext; ext c
    let d : z2Group (G1 × G2) A := c - (ψ1Z (res1Z c) + ψ2Z (res2Z c) + ψ3Z (βOf c))
    suffices hd : d ∈ b2Group (G1 × G2) A by
      change QuotientAddGroup.mk (ψ1Z (res1Z c) + ψ2Z (res2Z c) + ψ3Z (βOf c)) = QuotientAddGroup.mk c
      exact QuotientAddGroup.eq.mpr (by
        have heq : -(ψ1Z (res1Z c) + ψ2Z (res2Z c) + ψ3Z (βOf c)) + c = d := by dsimp [d]; abel
        rwa [heq])
    let c0 : A := d.val (1, 1)
    let d0 : z2Group (G1 × G2) A := ⟨fun p => d.val p - c0, fun g h k => by
      have hprop := d.prop g h k
      calc (d.val (h, k) - c0) - (d.val (g * h, k) - c0) + (d.val (g, h * k) - c0) - (d.val (g, h) - c0)
          = d.val (h, k) - d.val (g * h, k) + d.val (g, h * k) - d.val (g, h) := by abel
        _ = 0 := hprop⟩
    have hd0_11 : d0.val (1, 1) = 0 := sub_self c0
    have hd0_1l : ∀ x : G1 × G2, d0.val (1, x) = 0 := fun x => (z2_one_left d0 x).trans hd0_11
    have hd0_1r : ∀ x : G1 × G2, d0.val (x, 1) = 0 := fun x => (z2_one_right d0 x).trans hd0_11
    have hd0_in1 : ∀ g1 h1 : G1, d0.val (in1 g1, in1 h1) = 0 := by
      intro g1 h1
      change (c.val (in1 g1, in1 h1) - (c.val (in1 g1, in1 h1) + c.val (1, 1) + βOf c (Additive.ofMul g1) 0)) -
        (c.val (1, 1) - (c.val (1, 1) + c.val (1, 1) + βOf c 0 0)) = 0
      simp only [map_zero, AddMonoidHom.zero_apply]; abel
    have hd0_in2 : ∀ g2 h2 : G2, d0.val (in2 g2, in2 h2) = 0 := by
      intro g2 h2
      change (c.val (in2 g2, in2 h2) - (c.val (1, 1) + c.val (in2 g2, in2 h2) + βOf c 0 (Additive.ofMul h2))) -
        (c.val (1, 1) - (c.val (1, 1) + c.val (1, 1) + βOf c 0 0)) = 0
      simp only [map_zero, AddMonoidHom.zero_apply]; abel
    have hd0_sym : ∀ (g1 : G1) (g2 : G2), d0.val (in1 g1, in2 g2) = d0.val (in2 g2, in1 g1) := by
      intro g1 g2
      apply eq_of_sub_eq_zero
      change (c.val (in1 g1, in2 g2) - (c.val (in1 g1, 1) + c.val (1, in2 g2) +
        (c.val (in1 g1, in2 g2) - c.val (in2 g2, in1 g1))) - c0) -
        (c.val (in2 g2, in1 g1) - (c.val (1, in1 g1) + c.val (in2 g2, 1) +
        (c.val (1, 1) - c.val (1, 1))) - c0) = 0
      rw [z2_one_right c (in1 g1), z2_one_left c (in1 g1), z2_one_left c (in2 g2), z2_one_right c (in2 g2)]
      abel
    let b0 : G1 × G2 → A := fun p => -d0.val (in1 p.1, in2 p.2)
    let e : z2Group (G1 × G2) A := d0 - ⟨twoCobound b0, fun g h k => by dsimp [twoCobound]; rw [mul_assoc]; abel⟩
    have hb0_1 : ∀ g1 : G1, b0 (in1 g1) = 0 := fun g1 => by
      dsimp only [b0]; rw [show in2 (in1 g1).2 = (1 : G1 × G2) from rfl, hd0_1r, neg_zero]
    have hb0_2 : ∀ g2 : G2, b0 (in2 g2) = 0 := fun g2 => by
      dsimp only [b0]; rw [show in1 (in2 g2).1 = (1 : G1 × G2) from rfl, hd0_1l, neg_zero]
    have he_in1 : ∀ g1 h1 : G1, e.val (in1 g1, in1 h1) = 0 := fun g1 h1 => by
      change d0.val (in1 g1, in1 h1) - (b0 (in1 h1) - b0 (in1 g1 * in1 h1) + b0 (in1 g1)) = 0
      rw [hd0_in1, hb0_1, hb0_1, show in1 g1 * in1 h1 = in1 (g1 * h1) by ext <;> simp [in1], hb0_1]; abel
    have he_in2 : ∀ g2 h2 : G2, e.val (in2 g2, in2 h2) = 0 := fun g2 h2 => by
      change d0.val (in2 g2, in2 h2) - (b0 (in2 h2) - b0 (in2 g2 * in2 h2) + b0 (in2 g2)) = 0
      rw [hd0_in2, hb0_2, hb0_2, show in2 g2 * in2 h2 = in2 (g2 * h2) by ext <;> simp [in2], hb0_2]; abel
    have he_12 : ∀ (g1 : G1) (g2 : G2), e.val (in1 g1, in2 g2) = 0 := fun g1 g2 => by
      change d0.val (in1 g1, in2 g2) - (b0 (in2 g2) - b0 (in1 g1 * in2 g2) + b0 (in1 g1)) = 0
      rw [hb0_1, hb0_2, show in1 g1 * in2 g2 = (g1, g2) by ext <;> simp [in1, in2]]; dsimp [b0]; abel
    have he_21 : ∀ (g1 : G1) (g2 : G2), e.val (in2 g2, in1 g1) = 0 := fun g1 g2 => by
      change d0.val (in2 g2, in1 g1) - (b0 (in1 g1) - b0 (in2 g2 * in1 g1) + b0 (in2 g2)) = 0
      rw [hb0_1, hb0_2, show in2 g2 * in1 g1 = (g1, g2) by ext <;> simp [in1, in2], ← hd0_sym]; dsimp [b0]; abel
    have he_zero : ∀ g h : G1 × G2, e.val (g, h) = 0 := by
      rintro ⟨g1, g2⟩ ⟨h1, h2⟩
      have s1 := e.prop (in1 h1) (in2 g2) (in2 h2)
      rw [show in1 h1 * in2 g2 = (h1, g2) by ext <;> simp [in1, in2],
        show in2 g2 * in2 h2 = in2 (g2 * h2) by ext <;> simp [in2], he_in2, he_12, he_12] at s1
      have h_s1 : e.val ((h1, g2), in2 h2) = 0 := by simpa using s1
      have s2 := e.prop (in2 g2) (in1 h1) (in2 h2)
      rw [he_12, he_21, show in2 g2 * in1 h1 = (h1, g2) by ext <;> simp [in1, in2], h_s1,
        show in1 h1 * in2 h2 = (h1, h2) by ext <;> simp [in1, in2]] at s2
      have h_s2 : e.val (in2 g2, (h1, h2)) = 0 := by simpa using s2
      have s3 := e.prop (in1 g1) (in1 h1) (in2 (g2 * h2))
      rw [he_12, he_in1, show in1 g1 * in1 h1 = in1 (g1 * h1) by ext <;> simp [in1], he_12,
        show in1 h1 * in2 (g2 * h2) = (h1, g2 * h2) by ext <;> simp [in1, in2]] at s3
      have h_s3 : e.val (in1 g1, (h1, g2 * h2)) = 0 := by simpa using s3
      have s4 := e.prop (in1 g1) (in2 g2) (h1, h2)
      rw [h_s2, he_12, show in1 g1 * in2 g2 = (g1, g2) by ext <;> simp [in1, in2],
        show in2 g2 * (h1, h2) = (h1, g2 * h2) by ext <;> simp [in2], h_s3] at s4
      simpa using s4
    refine ⟨fun p => b0 p + c0, ?_⟩
    funext ⟨g, h⟩
    have h0 : d0.val (g, h) = twoCobound b0 (g, h) := sub_eq_zero.mp (he_zero g h)
    calc d.val (g, h) = d0.val (g, h) + c0 := by dsimp [d0]; abel
      _ = twoCobound b0 (g, h) + c0 := by rw [h0]
      _ = twoCobound (fun p => b0 p + c0) (g, h) := by dsimp [twoCobound]; abel
  exact ⟨{ toFun := φ, invFun := ψ, map_add' := φ.map_add,
           left_inv := fun x => DFunLike.congr_fun hψφ x,
           right_inv := fun x => DFunLike.congr_fun hφψ x }⟩

private lemma split_unit_equiv {G H : Type} [CommGroup G] [CommGroup H]
    (π : G →* H) (s : H →* G) (hret : ∀ h : H, π (s h) = h) :
    Nonempty (G ≃* H × π.ker) := by
  refine ⟨MulEquiv.ofBijective
    ({ toFun := fun g => (π g, ⟨g * (s (π g))⁻¹, by
         show π (g * (s (π g))⁻¹) = 1
         rw [map_mul, map_inv, hret, mul_inv_cancel]⟩)
       map_one' := by ext <;> simp
       map_mul' := fun a b => by
         apply Prod.ext
         · exact map_mul π a b
         · apply Subtype.ext; change a * b * (s (π (a * b)))⁻¹ = a * (s (π a))⁻¹ * (b * (s (π b))⁻¹)
           rw [map_mul, map_mul, mul_inv]; simp only [mul_comm, mul_left_comm, mul_assoc] } : G →* H × π.ker)
    ⟨by
      intro a b h
      have h1 : π a = π b := congr_arg Prod.fst h
      have h2 : a * (s (π a))⁻¹ = b * (s (π b))⁻¹ := congr_arg (fun p => p.2.val) h
      rw [h1] at h2; exact mul_right_cancel h2,
     by
      rintro ⟨h, ⟨k, hk⟩⟩
      refine ⟨s h * k, Prod.ext ?_ ?_⟩
      · show π (s h * k) = h; rw [map_mul, hret, hk, mul_one]
      · apply Subtype.ext; change s h * k * (s (π (s h * k)))⁻¹ = k
        rw [map_mul, hret, hk, mul_one, mul_comm (s h) k, mul_inv_cancel_right]⟩⟩

private lemma trunc_part (k : Type) [Field k] (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ε : TruncXY k n →ₐ[k] k) (s : kˣ →* (TruncXY k n)ˣ),
      (∀ r : kˣ, Units.map ε.toRingHom.toMonoidHom (s r) = r) ∧
      (∀ u : (TruncXY k n)ˣ, u ∈ (Units.map ε.toRingHom.toMonoidHom).ker ↔
        ∃ f : MvPolynomial (Fin 2) k, f ∈ maxIdealXY k ∧
          u.val = 1 + Ideal.Quotient.mk (maxIdealXY k ^ n) f) ∧
      (∀ f : MvPolynomial (Fin 2) k, f ∈ maxIdealXY k →
        ∃ u : (TruncXY k n)ˣ, u ∈ (Units.map ε.toRingHom.toMonoidHom).ker ∧
          u.val = 1 + Ideal.Quotient.mk (maxIdealXY k ^ n) f) ∧
      Nonempty ((TruncXY k n)ˣ ≃* kˣ × (Units.map ε.toRingHom.toMonoidHom).ker) ∧
      (∀ (A : Type) [AddCommGroup A],
        Nonempty (H2Triv (TruncXY k n)ˣ A ≃+
          H2Triv kˣ A × H2Triv (Units.map ε.toRingHom.toMonoidHom).ker A ×
            (Additive kˣ →+ Additive (Units.map ε.toRingHom.toMonoidHom).ker →+ A))) := by
  let ev0 : MvPolynomial (Fin 2) k →ₐ[k] k := MvPolynomial.aeval (fun _ : Fin 2 => (0 : k))
  have hev0_coeff : ∀ p : MvPolynomial (Fin 2) k, ev0 p = p.coeff 0 := fun p => by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq, MvPolynomial.coeff_add]
    | monomial d c =>
      simp only [ev0, MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
        MvPolynomial.coeff_monomial]
      by_cases hd : d = 0
      · subst hd; simp
      · rw [if_neg hd]
        have hpos : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
          by_contra h; push Not at h; apply hd; ext i; fin_cases i <;> simp [h]
        rcases hpos with h0 | h1
        · rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_two, zero_pow h0, zero_mul, mul_zero]
        · rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_two, zero_pow h1, mul_zero, mul_zero]
  have hm_ker : maxIdealXY k = RingHom.ker ev0.toRingHom := by
    apply le_antisymm
    · rw [maxIdealXY, Ideal.span_le]; rintro _ (rfl | rfl) <;> simp [ev0]
    · intro p hp
      have hc0 : p.coeff 0 = 0 := by
        have : ev0 p = 0 := hp
        rw [hev0_coeff] at this
        exact this
      rw [p.as_sum]
      refine Ideal.sum_mem _ fun d hd => ?_
      have hne : d ≠ 0 := fun h => MvPolynomial.mem_support_iff.mp hd (h ▸ hc0)
      have hpos : 0 < d 0 ∨ 0 < d 1 := by
        by_contra hall; push Not at hall
        apply hne; ext i; fin_cases i <;> simp <;> omega
      rcases hpos with h0 | h1
      · have hdvd : MvPolynomial.X 0 ∣ MvPolynomial.monomial d (p.coeff d) := by
          refine ⟨MvPolynomial.monomial (d - Finsupp.single 0 1) (p.coeff d), ?_⟩
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          have hadd : Finsupp.single (0 : Fin 2) 1 + (d - Finsupp.single (0 : Fin 2) 1) = d := by
            ext i; fin_cases i <;> simp <;> omega
          rw [hadd]
        obtain ⟨q, hq⟩ := hdvd
        rw [hq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
      · have hdvd : MvPolynomial.X 1 ∣ MvPolynomial.monomial d (p.coeff d) := by
          refine ⟨MvPolynomial.monomial (d - Finsupp.single 1 1) (p.coeff d), ?_⟩
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          have hadd : Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single (1 : Fin 2) 1) = d := by
            ext i; fin_cases i <;> simp <;> omega
          rw [hadd]
        obtain ⟨q, hq⟩ := hdvd
        rw [hq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl))
  have hpow_le : maxIdealXY k ^ n ≤ RingHom.ker ev0.toRingHom :=
    (Ideal.pow_le_self (by omega)).trans hm_ker.le
  let ε : TruncXY k n →ₐ[k] k := Ideal.Quotient.liftₐ (maxIdealXY k ^ n) ev0 hpow_le
  let s : kˣ →* (TruncXY k n)ˣ := Units.map (algebraMap k (TruncXY k n)).toMonoidHom
  have hret : ∀ r : kˣ, Units.map ε.toRingHom.toMonoidHom (s r) = r := fun r => by
    apply Units.ext; exact ε.commutes (r : k)
  have hK_iff : ∀ u : (TruncXY k n)ˣ, u ∈ (Units.map ε.toRingHom.toMonoidHom).ker ↔
      ∃ f : MvPolynomial (Fin 2) k, f ∈ maxIdealXY k ∧
        u.val = 1 + Ideal.Quotient.mk (maxIdealXY k ^ n) f := by
    intro u; constructor
    · intro hu
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective u.val
      refine ⟨p - 1, ?_, ?_⟩
      · rw [hm_ker]; show ev0 (p - 1) = 0
        have he : ev0 p = 1 := by
          have : ε u.val = 1 := congr_arg Units.val hu
          rwa [← hp] at this
        rw [map_sub, he, map_one, sub_self]
      · rw [map_sub, map_one, hp]; abel
    · rintro ⟨f, hf, hval⟩
      apply Units.ext; change ε u.val = 1
      rw [hval, map_add, map_one]
      have hf0 : ev0 f = 0 := by rw [hm_ker] at hf; exact hf
      change 1 + ev0 f = 1
      rw [hf0, add_zero]
  have hmk_unit : ∀ f : MvPolynomial (Fin 2) k, f ∈ maxIdealXY k →
      ∃ u : (TruncXY k n)ˣ, u ∈ (Units.map ε.toRingHom.toMonoidHom).ker ∧
        u.val = 1 + Ideal.Quotient.mk (maxIdealXY k ^ n) f := by
    intro f hf
    let x : TruncXY k n := Ideal.Quotient.mk (maxIdealXY k ^ n) f
    have hxn : x ^ n = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hf n)
    let inv : TruncXY k n := ∑ i ∈ Finset.range n, (-x) ^ i
    have hmul : (1 + x) * inv = 1 := by
      have hg := mul_neg_geom_sum (-x) n
      rw [sub_neg_eq_add, show (-x) ^ n = 0 by rw [show -x = (-1) * x from (neg_one_mul x).symm, mul_pow, hxn, mul_zero], sub_zero] at hg
      exact hg
    let u : (TruncXY k n)ˣ := ⟨1 + x, inv, hmul, by rw [mul_comm, hmul]⟩
    exact ⟨u, (hK_iff u).mpr ⟨f, hf, rfl⟩, rfl⟩
  obtain ⟨eSplit⟩ := split_unit_equiv (G := (TruncXY k n)ˣ) (H := kˣ) (Units.map ε.toRingHom.toMonoidHom) s hret
  refine ⟨ε, s, hret, hK_iff, hmk_unit, ⟨eSplit⟩, fun A _ => ?_⟩
  obtain ⟨e1⟩ := h2_congr (A := A) eSplit
  obtain ⟨e2⟩ := h2_prod_equiv kˣ (Units.map ε.toRingHom.toMonoidHom).ker A
  exact ⟨e1.trans e2⟩

set_option maxHeartbeats 800000 in
private lemma k2_equiv (k : Type) [Field k] :
    ∃ (ε : TruncXY k 2 →ₐ[k] k),
      Nonempty ((Units.map ε.toRingHom.toMonoidHom).ker ≃* Multiplicative (k × k)) := by
  let ev0 : MvPolynomial (Fin 2) k →ₐ[k] k := MvPolynomial.aeval (fun _ : Fin 2 => (0 : k))
  have hev0_coeff : ∀ p : MvPolynomial (Fin 2) k, ev0 p = p.coeff 0 := fun p => by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq, MvPolynomial.coeff_add]
    | monomial d c =>
      simp only [ev0, MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
        MvPolynomial.coeff_monomial]
      by_cases hd : d = 0
      · subst hd; simp
      · rw [if_neg hd]
        have hpos : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
          by_contra h; push Not at h; apply hd; ext i; fin_cases i <;> simp [h]
        rcases hpos with h0 | h1
        · rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_two, zero_pow h0, zero_mul, mul_zero]
        · rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_two, zero_pow h1, mul_zero, mul_zero]
  have hm_ker : maxIdealXY k = RingHom.ker ev0.toRingHom := by
    apply le_antisymm
    · rw [maxIdealXY, Ideal.span_le]; rintro _ (rfl | rfl) <;> simp [ev0]
    · intro p hp
      have hc0 : p.coeff 0 = 0 := by
        have : ev0 p = 0 := hp
        rwa [hev0_coeff] at this
      rw [p.as_sum]; refine Ideal.sum_mem _ fun d hd => ?_
      have hne : d ≠ 0 := fun h => MvPolynomial.mem_support_iff.mp hd (h ▸ hc0)
      have hpos : 0 < d 0 ∨ 0 < d 1 := by
        by_contra hall; push Not at hall; apply hne; ext i; fin_cases i <;> simp <;> omega
      rcases hpos with h0 | h1
      · obtain ⟨q, hq⟩ : MvPolynomial.X 0 ∣ MvPolynomial.monomial d (p.coeff d) :=
          ⟨MvPolynomial.monomial (d - Finsupp.single 0 1) (p.coeff d), by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
            have hadd : Finsupp.single (0 : Fin 2) 1 + (d - Finsupp.single (0 : Fin 2) 1) = d := by
              ext i; fin_cases i <;> simp <;> omega
            rw [hadd]⟩
        rw [hq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
      · obtain ⟨q, hq⟩ : MvPolynomial.X 1 ∣ MvPolynomial.monomial d (p.coeff d) :=
          ⟨MvPolynomial.monomial (d - Finsupp.single 1 1) (p.coeff d), by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
            have hadd : Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single (1 : Fin 2) 1) = d := by
              ext i; fin_cases i <;> simp <;> omega
            rw [hadd]⟩
        rw [hq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl))
  let ε : TruncXY k 2 →ₐ[k] k :=
    Ideal.Quotient.liftₐ (maxIdealXY k ^ 2) ev0 ((Ideal.pow_le_self (by norm_num)).trans hm_ker.le)
  let I : Ideal (MvPolynomial (Fin 2) k) := maxIdealXY k ^ 2
  let x : TruncXY k 2 := Ideal.Quotient.mk I (MvPolynomial.X 0)
  let y : TruncXY k 2 := Ideal.Quotient.mk I (MvPolynomial.X 1)
  have hxx : x * x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by
    rw [sq]; exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl)))
  have hxy : x * y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by
    rw [sq]; exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl)))
  have hyy : y * y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by
    rw [sq]; exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inr rfl)))
  have hI_deg : ∀ p : MvPolynomial (Fin 2) k, p ∈ I →
      p.coeff 0 = 0 ∧ p.coeff (Finsupp.single 0 1) = 0 ∧ p.coeff (Finsupp.single 1 1) = 0 := by
    intro p hp
    have hlow : ∀ q : MvPolynomial (Fin 2) k, q ∈ I →
        ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < 2 → q.coeff d = 0 := by
      intro q hq
      have hsq : I = Ideal.span ({ MvPolynomial.X 0 * MvPolynomial.X 0,
          MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 * MvPolynomial.X 1 } : Set (MvPolynomial (Fin 2) k)) := by
        let J : Ideal (MvPolynomial (Fin 2) k) := Ideal.span ({ MvPolynomial.X 0 * MvPolynomial.X 0,
          MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 * MvPolynomial.X 1 } : Set (MvPolynomial (Fin 2) k))
        apply le_antisymm
        · change maxIdealXY k ^ 2 ≤ J
          rw [sq, maxIdealXY, Ideal.span_mul_span, Ideal.span_le]
          rintro _ ⟨a, ha, b, hb, rfl⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact Ideal.subset_span (by simp)
          · exact Ideal.subset_span (by simp)
          · dsimp only; rw [mul_comm]; exact Ideal.subset_span (by simp)
          · exact Ideal.subset_span (by simp)
        · rw [Ideal.span_le]
          intro r hr
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
          rcases hr with rfl | rfl | rfl <;>
            (change _ ∈ maxIdealXY k ^ 2; rw [sq]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
      rw [hsq] at hq
      have hmem_deg : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < 2 →
          ∀ r ∈ Ideal.span ({ MvPolynomial.X 0 * MvPolynomial.X 0,
            MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 * MvPolynomial.X 1 } : Set (MvPolynomial (Fin 2) k)),
          r.coeff d = 0 := by
        intro d hd
        let S : Submodule (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
          { carrier := { r | ∀ e : Fin 2 →₀ ℕ, e 0 + e 1 < 2 → r.coeff e = 0 }
            add_mem' := fun ha hb e he => by rw [MvPolynomial.coeff_add, ha e he, hb e he, add_zero]
            zero_mem' := fun _ _ => MvPolynomial.coeff_zero _
            smul_mem' := fun s r hr e he => by
              change (s * r).coeff e = 0
              induction s using MvPolynomial.induction_on' generalizing e with
              | add s1 s2 ih1 ih2 =>
                rw [add_mul, MvPolynomial.coeff_add, ih1 e he, ih2 e he, add_zero]
              | monomial d c =>
                rw [r.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
                refine Finset.sum_eq_zero fun m _ => ?_
                rw [MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
                split_ifs with hdm
                · have hlt : m 0 + m 1 < 2 := by
                    have h0 := congr_arg (fun t => t 0) hdm
                    have h1 := congr_arg (fun t => t 1) hdm
                    simp at h0 h1; omega
                  rw [hr m hlt, mul_zero]
                · rfl }
        intro r hr
        have hle : Ideal.span ({ MvPolynomial.X 0 * MvPolynomial.X 0,
            MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 * MvPolynomial.X 1 } : Set (MvPolynomial (Fin 2) k)) ≤ S := by
          rw [Ideal.span_le]; rintro _ (rfl | rfl | rfl) e he
          · rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg]
            intro heq; have h0 := congr_arg (fun t => t 0) heq; simp at h0; omega
          · rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg]
            intro heq; have h0 := congr_arg (fun t => t 0) heq; have h1 := congr_arg (fun t => t 1) heq; simp at h0 h1; omega
          · rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg]
            intro heq; have h1 := congr_arg (fun t => t 1) heq; simp at h1; omega
        exact hle hr d hd
      exact fun d hd => hmem_deg d hd q hq
    exact ⟨hlow p hp 0 (by simp), hlow p hp _ (by simp), hlow p hp _ (by simp)⟩
  let toK : Multiplicative (k × k) → (Units.map ε.toRingHom.toMonoidHom).ker := fun t =>
    let a := (Multiplicative.toAdd t).1; let b := (Multiplicative.toAdd t).2
    let mk (u v : k) : TruncXY k 2 := 1 + algebraMap k _ u * x + algebraMap k _ v * y
    have hmul : ∀ u1 v1 u2 v2 : k, mk u1 v1 * mk u2 v2 = mk (u1 + u2) (v1 + v2) := fun u1 v1 u2 v2 => by
      dsimp [mk]
      have hterm : (algebraMap k (TruncXY k 2) u1 * x + algebraMap k _ v1 * y) *
          (algebraMap k _ u2 * x + algebraMap k _ v2 * y) = 0 := by
        simp only [add_mul, mul_add]
        have h1 : (algebraMap k _ u1 * x) * (algebraMap k _ u2 * x) = algebraMap k _ (u1 * u2) * (x * x) := by rw [map_mul]; ring
        have h2 : (algebraMap k _ u1 * x) * (algebraMap k _ v2 * y) = algebraMap k _ (u1 * v2) * (x * y) := by rw [map_mul]; ring
        have h3 : (algebraMap k _ v1 * y) * (algebraMap k _ u2 * x) = algebraMap k _ (v1 * u2) * (x * y) := by rw [map_mul]; ring
        have h4 : (algebraMap k _ v1 * y) * (algebraMap k _ v2 * y) = algebraMap k _ (v1 * v2) * (y * y) := by rw [map_mul]; ring
        rw [h1, h2, h3, h4, hxx, hxy, hyy]; simp
      calc (1 + algebraMap k _ u1 * x + algebraMap k _ v1 * y) * (1 + algebraMap k _ u2 * x + algebraMap k _ v2 * y)
          = 1 + algebraMap k _ (u1 + u2) * x + algebraMap k _ (v1 + v2) * y +
            (algebraMap k _ u1 * x + algebraMap k _ v1 * y) * (algebraMap k _ u2 * x + algebraMap k _ v2 * y) := by
              rw [map_add, map_add]; ring
        _ = 1 + algebraMap k _ (u1 + u2) * x + algebraMap k _ (v1 + v2) * y := by rw [hterm, add_zero]
    let u : (TruncXY k 2)ˣ := ⟨mk a b, mk (-a) (-b), by rw [hmul]; simp [mk], by rw [hmul]; simp [mk]⟩
    ⟨u, by
      apply Units.ext; change ε (1 + algebraMap k _ a * x + algebraMap k _ b * y) = 1
      have hx0 : ε x = 0 := MvPolynomial.aeval_X _ 0
      have hy0 : ε y = 0 := MvPolynomial.aeval_X _ 1
      simp [hx0, hy0]⟩
  refine ⟨ε, ⟨(MulEquiv.ofBijective
    ({ toFun := toK
       map_one' := by apply Subtype.ext; apply Units.ext; change 1 + algebraMap k _ 0 * x + algebraMap k _ 0 * y = 1; simp
       map_mul' := fun t1 t2 => by
         apply Subtype.ext; apply Units.ext
         let a1 := (Multiplicative.toAdd t1).1; let b1 := (Multiplicative.toAdd t1).2
         let a2 := (Multiplicative.toAdd t2).1; let b2 := (Multiplicative.toAdd t2).2
         change (1 + algebraMap k _ (a1 + a2) * x + algebraMap k _ (b1 + b2) * y) =
           (1 + algebraMap k _ a1 * x + algebraMap k _ b1 * y) *
           (1 + algebraMap k _ a2 * x + algebraMap k _ b2 * y)
         rw [show (1 + algebraMap k _ a1 * x + algebraMap k _ b1 * y) *
             (1 + algebraMap k _ a2 * x + algebraMap k _ b2 * y) =
             1 + algebraMap k _ (a1 + a2) * x + algebraMap k _ (b1 + b2) * y +
             (algebraMap k _ (a1 * a2) * (x * x) + algebraMap k _ (a1 * b2 + b1 * a2) * (x * y) +
              algebraMap k _ (b1 * b2) * (y * y)) by simp only [map_add, map_mul]; ring,
           hxx, hxy, hyy]; simp } : Multiplicative (k × k) →* (Units.map ε.toRingHom.toMonoidHom).ker)
    ⟨by
      intro t1 t2 h
      have hv : (1 + algebraMap k _ (Multiplicative.toAdd t1).1 * x + algebraMap k _ (Multiplicative.toAdd t1).2 * y : TruncXY k 2) =
          1 + algebraMap k _ (Multiplicative.toAdd t2).1 * x + algebraMap k _ (Multiplicative.toAdd t2).2 * y :=
        congr_arg (fun z => z.val.val) h
      have hmem : MvPolynomial.C ((Multiplicative.toAdd t1).1 - (Multiplicative.toAdd t2).1) * MvPolynomial.X 0 +
          MvPolynomial.C ((Multiplicative.toAdd t1).2 - (Multiplicative.toAdd t2).2) * MvPolynomial.X 1 ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        have hmkC : ∀ c : k, Ideal.Quotient.mk I (MvPolynomial.C c) = algebraMap k (TruncXY k 2) c := fun _ => rfl
        have hmk0 : Ideal.Quotient.mk I (MvPolynomial.X 0) = x := rfl
        have hmk1 : Ideal.Quotient.mk I (MvPolynomial.X 1) = y := rfl
        rw [map_add, map_mul, map_mul, hmkC, hmkC, hmk0, hmk1, map_sub, map_sub]
        linear_combination hv
      obtain ⟨_, h1, h2⟩ := hI_deg _ hmem
      have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h => by
        have := congr_arg (fun t => t 0) h; simp at this
      have ha : (Multiplicative.toAdd t1).1 = (Multiplicative.toAdd t2).1 := sub_eq_zero.mp (by
        simpa [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, sub_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, h01, h01.symm] using h1)
      have hb : (Multiplicative.toAdd t1).2 = (Multiplicative.toAdd t2).2 := sub_eq_zero.mp (by
        simpa [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, sub_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, h01, h01.symm] using h2)
      exact Multiplicative.toAdd.injective (Prod.ext ha hb),
     by
      rintro ⟨u, hu⟩
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective u.val
      have hp0 : p.coeff 0 = 1 := by
        have : ev0 p = 1 := by
          have : ε u.val = 1 := congr_arg Units.val hu
          rwa [← hp] at this
        rwa [hev0_coeff] at this
      let a := p.coeff (Finsupp.single 0 1)
      let b := p.coeff (Finsupp.single 1 1)
      refine ⟨Multiplicative.ofAdd (a, b), Subtype.ext (Units.ext ?_)⟩
      change 1 + algebraMap k _ a * x + algebraMap k _ b * y = u.val
      rw [← hp]; symm
      apply Ideal.Quotient.eq.mpr
      show p - (1 + MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) ∈ I
      have hdecomp : p - (1 + MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) =
          ∑ d ∈ p.support.filter (fun d => 2 ≤ d 0 + d 1), MvPolynomial.monomial d (p.coeff d) := by
        ext d
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, MvPolynomial.coeff_one,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_monomial]
        by_cases h2 : 2 ≤ d 0 + d 1
        · have hne0 : (0 : Fin 2 →₀ ℕ) ≠ d := fun h => by subst h; simp at h2
          have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ d := fun h => by subst h; simp at h2
          have hne2 : Finsupp.single (1 : Fin 2) 1 ≠ d := fun h => by subst h; simp at h2
          rw [if_neg hne0, if_neg hne1, if_neg hne2]
          by_cases hmem : d ∈ p.support
          · rw [Finset.sum_eq_single d]
            · simp
            · intro e _ he; simp [he]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, h2⟩) h
          · rw [MvPolynomial.notMem_support_iff.mp hmem, Finset.sum_eq_zero]
            · simp
            · intro e he; have := (Finset.mem_filter.mp he).1
              have hne' : e ≠ d := fun h => hmem (h ▸ this); simp [hne']
        · rw [Finset.sum_eq_zero (fun e he => by
            have := (Finset.mem_filter.mp he).2
            rw [if_neg (fun h => by subst h; omega)]), sub_eq_zero]
          by_cases h0 : d = 0
          · subst h0; simp [hp0]
          · by_cases h10 : d = Finsupp.single 0 1
            · subst h10
              have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h => by
                have := congr_arg (fun t => t 0) h; simp at this
              simp [a, h01.symm, Ne.symm h0]
            · by_cases h11 : d = Finsupp.single 1 1
              · subst h11
                have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h => by
                  have := congr_arg (fun t => t 0) h; simp at this
                simp [b, h01, Ne.symm h0]
              · exfalso; apply h2; have := h0; have := h10; have := h11
                have hd0 : d 0 ≤ 1 := by omega
                have hd1 : d 1 ≤ 1 := by omega
                interval_cases d0 : d 0 <;> interval_cases d1 : d 1
                · exact absurd (by ext i; fin_cases i <;> simp [d0, d1]) h0
                · exact absurd (by ext i; fin_cases i <;> simp [d0, d1]) h11
                · exact absurd (by ext i; fin_cases i <;> simp [d0, d1]) h10
                · omega
      rw [hdecomp]
      refine Ideal.sum_mem I fun d hd => ?_
      have hge : 2 ≤ d 0 + d 1 := (Finset.mem_filter.mp hd).2
      by_cases h00 : 2 ≤ d 0
      · obtain ⟨q, hq⟩ : MvPolynomial.X 0 * MvPolynomial.X 0 ∣ MvPolynomial.monomial d (p.coeff d) :=
          ⟨MvPolynomial.monomial (d - Finsupp.single 0 2) (p.coeff d), by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul]
            exact congr_arg (fun e => MvPolynomial.monomial e (p.coeff d)) (by ext i; fin_cases i <;> simp <;> omega)⟩
        rw [hq]; exact Ideal.mul_mem_right _ _ (by rw [show I = maxIdealXY k ^ 2 from rfl, sq]; exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl)))
      · by_cases h11 : 2 ≤ d 1
        · obtain ⟨q, hq⟩ : MvPolynomial.X 1 * MvPolynomial.X 1 ∣ MvPolynomial.monomial d (p.coeff d) :=
            ⟨MvPolynomial.monomial (d - Finsupp.single 1 2) (p.coeff d), by
              rw [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul]
              exact congr_arg (fun e => MvPolynomial.monomial e (p.coeff d)) (by ext i; fin_cases i <;> simp <;> omega)⟩
          rw [hq]; exact Ideal.mul_mem_right _ _ (by rw [show I = maxIdealXY k ^ 2 from rfl, sq]; exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inr rfl)))
        · obtain ⟨q, hq⟩ : MvPolynomial.X 0 * MvPolynomial.X 1 ∣ MvPolynomial.monomial d (p.coeff d) :=
            ⟨MvPolynomial.monomial (d - Finsupp.single 0 1 - Finsupp.single 1 1) (p.coeff d), by
              rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul]
              exact congr_arg (fun e => MvPolynomial.monomial e (p.coeff d)) (by ext i; fin_cases i <;> simp <;> omega)⟩
          rw [hq]; exact Ideal.mul_mem_right _ _ (by rw [show I = maxIdealXY k ^ 2 from rfl, sq]; exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl)))⟩).symm⟩⟩

private lemma ps_part (k : Type) [Field k] :
    let ε : MvPowerSeries (Fin 2) k →+* k := MvPowerSeries.constantCoeff
    (∀ u : (MvPowerSeries (Fin 2) k)ˣ, u ∈ (Units.map ε.toMonoidHom).ker ↔
      ∃ f : MvPowerSeries (Fin 2) k, MvPowerSeries.constantCoeff f = 0 ∧ u.val = 1 + f) ∧
    (∀ f : MvPowerSeries (Fin 2) k, MvPowerSeries.constantCoeff f = 0 →
      ∃ u : (MvPowerSeries (Fin 2) k)ˣ, u ∈ (Units.map ε.toMonoidHom).ker ∧ u.val = 1 + f) ∧
    Nonempty ((MvPowerSeries (Fin 2) k)ˣ ≃* kˣ × (Units.map ε.toMonoidHom).ker) ∧
    (∀ (A : Type) [AddCommGroup A],
      Nonempty (H2Triv (MvPowerSeries (Fin 2) k)ˣ A ≃+
        H2Triv kˣ A × H2Triv (Units.map ε.toMonoidHom).ker A ×
          (Additive kˣ →+ Additive (Units.map ε.toMonoidHom).ker →+ A))) := by
  intro ε
  have hK_iff : ∀ u : (MvPowerSeries (Fin 2) k)ˣ, u ∈ (Units.map ε.toMonoidHom).ker ↔
      ∃ f : MvPowerSeries (Fin 2) k, MvPowerSeries.constantCoeff f = 0 ∧ u.val = 1 + f := by
    intro u; constructor
    · intro hu
      refine ⟨u.val - 1, ?_, by abel⟩
      rw [map_sub, show MvPowerSeries.constantCoeff u.val = 1 from congr_arg Units.val hu, map_one, sub_self]
    · rintro ⟨f, hf, hval⟩
      apply Units.ext; change MvPowerSeries.constantCoeff u.val = 1
      rw [hval, map_add, map_one, hf, add_zero]
  have hmk_unit : ∀ f : MvPowerSeries (Fin 2) k, MvPowerSeries.constantCoeff f = 0 →
      ∃ u : (MvPowerSeries (Fin 2) k)ˣ, u ∈ (Units.map ε.toMonoidHom).ker ∧ u.val = 1 + f := by
    intro f hf
    have hu : IsUnit (1 + f) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one, hf, add_zero]
      exact isUnit_one
    obtain ⟨u, hval⟩ := hu
    exact ⟨u, (hK_iff u).mpr ⟨f, hf, hval⟩, hval⟩
  let s : kˣ →* (MvPowerSeries (Fin 2) k)ˣ := Units.map MvPowerSeries.C.toMonoidHom
  have hret : ∀ r : kˣ, Units.map ε.toMonoidHom (s r) = r := fun r => by
    apply Units.ext; exact MvPowerSeries.constantCoeff_C (r : k)
  obtain ⟨eSplit⟩ := split_unit_equiv (Units.map ε.toMonoidHom) s hret
  refine ⟨hK_iff, hmk_unit, ⟨eSplit⟩, fun A _ => ?_⟩
  obtain ⟨e1⟩ := h2_congr (A := A) eSplit
  obtain ⟨e2⟩ := h2_prod_equiv kˣ (Units.map ε.toMonoidHom).ker A
  exact ⟨e1.trans e2⟩

end OMAMo59702Proof

theorem OMA.solution : type_of% @OMA.S_mo_59702.main :=
  ⟨fun G1 G2 A _ _ _ => OMAMo59702Proof.h2_prod_equiv G1 G2 A,
   fun k _ n hn => OMAMo59702Proof.trunc_part k n hn,
   fun k _ => OMAMo59702Proof.k2_equiv k,
   fun k _ => OMAMo59702Proof.ps_part k⟩
