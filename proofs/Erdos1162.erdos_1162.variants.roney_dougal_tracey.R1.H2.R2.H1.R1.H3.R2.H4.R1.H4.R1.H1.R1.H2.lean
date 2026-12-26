import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H2

open Finset
open scoped commutatorElement

private abbrev vAct {α : Type*} (g : Equiv.Perm α) (v : α → ZMod 2) : α → ZMod 2 :=
  fun x => v (g⁻¹ x)

private abbrev commSub {α : Type*} (H : Subgroup (Equiv.Perm α))
    (M : AddSubgroup (α → ZMod 2)) (hM : ∀ h : H, ∀ v ∈ M, vAct h.1 v ∈ M) :
    AddSubgroup M :=
  AddSubgroup.closure { w : M | ∃ (h : H) (v : M),
    w = ⟨vAct h.1 v.1 - v.1, M.sub_mem (hM h v.1 v.2) v.2⟩ }

private lemma commutator_eq_bot_iff {G : Type*} [Group G] :
    commutator G = ⊥ ↔ ∀ x y : G, x * y = y * x := by
  constructor
  · intro h x y
    have hc : ⁅x, y⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    rw [h, Subgroup.mem_bot, commutatorElement_def] at hc
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = y * x := by rw [hc, one_mul]
  · intro h
    rw [eq_bot_iff]
    unfold commutator
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro c ⟨x, _, y, _, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_def, h x y]
    group

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a
  decide +kernel

private lemma card_commSub_quot_le_two_pow_orbits {α : Type*} [Fintype α]
    (H : Subgroup (Equiv.Perm α)) (M : AddSubgroup (α → ZMod 2))
    (hM : ∀ h : H, ∀ v ∈ M, vAct h.1 v ∈ M) (g : H) :
    Nat.card (M ⧸ commSub H M hM) ≤
      2 ^ Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers g.1) α) := by
  classical
  let Tg : M →+ M :=
    { toFun := fun v => ⟨vAct g.1 v.1 - v.1, M.sub_mem (hM g v.1 v.2) v.2⟩
      map_zero' := by apply Subtype.ext; funext x; simp [vAct]
      map_add' := fun a b => by
        apply Subtype.ext; funext x
        change a.1 (g.1⁻¹ x) + b.1 (g.1⁻¹ x) - (a.1 x + b.1 x) =
          (a.1 (g.1⁻¹ x) - a.1 x) + (b.1 (g.1⁻¹ x) - b.1 x)
        ring }
  have hTrange : Tg.range ≤ commSub H M hM := by
    rintro _ ⟨v, rfl⟩
    exact AddSubgroup.subset_closure ⟨g, v, rfl⟩
  let qMap : (M ⧸ Tg.range) →+ (M ⧸ commSub H M hM) :=
    QuotientAddGroup.map Tg.range (commSub H M hM) (AddMonoidHom.id M) hTrange
  have hqSurj : Function.Surjective qMap := by
    intro y
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    exact ⟨QuotientAddGroup.mk' Tg.range v, rfl⟩
  have hquot_le : Nat.card (M ⧸ commSub H M hM) ≤ Nat.card Tg.ker := by
    have h1 : Nat.card (M ⧸ commSub H M hM) ≤ Nat.card (M ⧸ Tg.range) :=
      Nat.card_le_card_of_surjective qMap hqSurj
    have h2 : Nat.card (M ⧸ Tg.range) = Nat.card Tg.ker := by
      have ha := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Tg.range
      have hb := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Tg.ker
      have hc : Nat.card (M ⧸ Tg.ker) = Nat.card Tg.range :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange Tg).toEquiv
      rw [hc] at hb
      have hpos : 0 < Nat.card Tg.range := Nat.card_pos
      exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
    exact h2 ▸ h1
  let Orb := MulAction.orbitRel.Quotient (Subgroup.zpowers g.1) α
  let fKer : Tg.ker → (Orb → ZMod 2) := fun v o => v.1.1 (Quotient.exists_rep o).choose
  have hfKer_inj : Function.Injective fKer := by
    intro v₁ v₂ h
    apply Subtype.ext; apply Subtype.ext; funext x
    have hinv : ∀ (v : Tg.ker) (y : α), v.1.1 (g.1 y) = v.1.1 y := by
      intro v y
      have h0 := congrFun (congrArg Subtype.val v.2) (g.1 y)
      change v.1.1 (g.1⁻¹ (g.1 y)) - v.1.1 (g.1 y) = 0 at h0
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply, sub_eq_zero] at h0
      exact h0.symm
    have hpow : ∀ (v : Tg.ker) (j : ℤ) (y : α), v.1.1 ((g.1 ^ j) y) = v.1.1 y := by
      intro v j
      induction j using Int.induction_on with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hinv]
      | pred k ih =>
        intro y
        rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
        have h1 := hinv v (g.1⁻¹ y)
        simpa using h1.symm
    let o : Orb := Quotient.mk'' x
    let r : α := (Quotient.exists_rep o).choose
    have hr : Quotient.mk'' r = o := (Quotient.exists_rep o).choose_spec
    obtain ⟨⟨z, hz⟩, hzr⟩ := Quotient.exact' hr.symm
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    have hzr' : (g.1 ^ j) r = x := hzr
    rw [← hzr', hpow v₁ j r, hpow v₂ j r]
    exact congrFun h o
  calc Nat.card (M ⧸ commSub H M hM) ≤ Nat.card Tg.ker := hquot_le
    _ ≤ Nat.card (Orb → ZMod 2) := Nat.card_le_card_of_injective fKer hfKer_inj
    _ = 2 ^ Nat.card Orb := by
        rw [Nat.card_fun, show Nat.card (ZMod 2) = 2 by rw [Nat.card_eq_fintype_card, ZMod.card]]

private lemma four_mul_card_orbits_le {α : Type*} [Fintype α]
    (g : Equiv.Perm α) (hg2 : ∃ r : ℕ, g ^ (2 ^ r) = 1) (hfpf : ∀ x : α, (g * g) x ≠ x) :
    4 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers g) α) ≤ Fintype.card α := by
  classical
  let Z : Subgroup (Equiv.Perm α) := Subgroup.zpowers g
  have hne1 : ∀ x : α, g x ≠ x := fun x h => hfpf x (by simp [h])
  have hne3 : ∀ x : α, (g * g * g) x ≠ x := by
    intro x h3
    obtain ⟨r, hr⟩ := hg2
    have hstab3 : (g ^ 3) x = x := by simpa [pow_succ, mul_assoc] using h3
    have hstabr : (g ^ (2 ^ r)) x = x := by simp [hr]
    have hcop : Nat.Coprime 3 (2 ^ r) := Nat.Coprime.pow_right r (by decide)
    
    let a : ℤ := Nat.gcdA 3 (2 ^ r)
    let b : ℤ := Nat.gcdB 3 (2 ^ r)
    have hbez : (1 : ℤ) = (3 : ℤ) * a + (2 ^ r : ℤ) * b := by
      have h1 := Nat.gcd_eq_gcd_ab 3 (2 ^ r)
      rw [hcop.gcd_eq_one] at h1
      simpa [a, b] using h1
    have hzpow : ∀ (n : ℕ) (k : ℤ), (g ^ n) x = x → (g ^ ((n : ℤ) * k)) x = x := by
      intro n k hn
      rw [zpow_mul, zpow_natCast]
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hn, ih]
      | pred m ih =>
        rw [zpow_sub_one, Equiv.Perm.mul_apply]
        have hinv : (g ^ n)⁻¹ x = x := by
          apply (g ^ n).injective; simpa using hn.symm
        rw [hinv, ih]
    have hgx : g x = x := by
      have h2r := hzpow (2 ^ r) b hstabr
      push_cast at h2r
      calc g x = (g ^ (1 : ℤ)) x := by simp
        _ = (g ^ ((3 : ℤ) * a + (2 ^ r : ℤ) * b)) x := by rw [← hbez]
        _ = (g ^ ((3 : ℤ) * a)) ((g ^ ((2 ^ r : ℤ) * b)) x) := by rw [zpow_add]; rfl
        _ = (g ^ ((3 : ℤ) * a)) x := by rw [h2r]
        _ = x := hzpow 3 a hstab3
    exact hne1 x hgx
  have hfib : ∀ q : MulAction.orbitRel.Quotient Z α,
      4 ≤ Fintype.card {y : α // Quotient.mk'' y = q} := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    let a₀ : {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} :=
      ⟨x, rfl⟩
    let a₁ : {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} :=
      ⟨g x, Quotient.sound' ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩⟩
    let a₂ : {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} :=
      ⟨(g * g) x, Quotient.sound' ⟨⟨g * g, Z.mul_mem (Subgroup.mem_zpowers g) (Subgroup.mem_zpowers g)⟩, rfl⟩⟩
    let a₃ : {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} :=
      ⟨(g * g * g) x, Quotient.sound' ⟨⟨g * g * g, Z.mul_mem (Z.mul_mem (Subgroup.mem_zpowers g) (Subgroup.mem_zpowers g)) (Subgroup.mem_zpowers g)⟩, rfl⟩⟩
    let f : Fin 4 → {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} :=
      fun i => match i with | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f, a₀, a₁, a₂, a₃, Subtype.mk.injEq] at hij ⊢
      · exact absurd hij.symm (hne1 x)
      · exact absurd hij.symm (hfpf x)
      · exact absurd hij.symm (hne3 x)
      · exact absurd hij (hne1 x)
      · exact absurd (g.injective (by simpa using hij.symm)) (hne1 x)
      · exact absurd (g.injective (by simpa [mul_assoc] using hij.symm)) (hfpf x)
      · exact absurd hij (hfpf x)
      · exact absurd (g.injective (by simpa using hij)) (hne1 x)
      · exact absurd (g.injective (g.injective (by simpa [mul_assoc] using hij.symm))) (hne1 x)
      · exact absurd hij (hne3 x)
      · exact absurd (g.injective (by simpa [mul_assoc] using hij)) (hfpf x)
      · exact absurd (g.injective (g.injective (by simpa [mul_assoc] using hij))) (hne1 x)
    have hle := Fintype.card_le_of_injective f hfinj
    simpa using hle
  have hsum : ∑ q : MulAction.orbitRel.Quotient Z α,
      Fintype.card {y : α // Quotient.mk'' y = q} = Fintype.card α := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun p => p.2.1
        invFun := fun y => ⟨Quotient.mk'' y, ⟨y, rfl⟩⟩
        left_inv := fun ⟨q, ⟨y, hy⟩⟩ => by subst hy; rfl
        right_inv := fun _ => rfl }
  have hle : ∑ _q : MulAction.orbitRel.Quotient Z α, 4 ≤ Fintype.card α :=
    (Finset.sum_le_sum (fun q _ => hfib q)).trans hsum.le
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  rw [Nat.card_eq_fintype_card, mul_comm]
  exact hle

private lemma abelian_transitive_fpf {α : Type*} [Fintype α]
    (H : Subgroup (Equiv.Perm α)) (hcomm : commutator H = ⊥)
    (ht : MulAction.IsPretransitive H α) :
    ∀ (h : H), h ≠ 1 → ∀ x : α, h.1 x ≠ x := by
  have hc : ∀ a b : H, a * b = b * a := commutator_eq_bot_iff.mp hcomm
  intro h hne x hx
  apply hne
  apply Subtype.ext; apply Equiv.ext; intro y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq H x y
  have hhg : h * g = g * h := hc h g
  change (h * g).1 x = g.1 x
  rw [hhg]
  change g.1 (h.1 x) = g.1 x
  rw [hx]

private lemma card_elem_abelian_le_two_pow_gen {Q : Type*} [Group Q] [Finite Q]
    (hcomm : ∀ x y : Q, x * y = y * x) (hsq : ∀ x : Q, x * x = 1) :
    ∀ T : Finset Q, Nat.card (Subgroup.closure (T : Set Q)) ≤ 2 ^ T.card := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    have hbot : Subgroup.closure ((∅ : Finset Q) : Set Q) = ⊥ := by simp
    rw [hbot]
    have hsub : Subsingleton (⊥ : Subgroup Q) := ⟨fun a b => Subtype.ext (by
      rw [Subgroup.mem_bot.mp a.2, Subgroup.mem_bot.mp b.2])⟩
    simpa using (Finite.card_le_one_iff_subsingleton.mpr hsub)
  | insert a s has ih =>
    let H : Subgroup Q := Subgroup.closure (s : Set Q)
    let K : Subgroup Q := Subgroup.closure ((insert a s : Finset Q) : Set Q)
    have hHK : H ≤ K := Subgroup.closure_mono (by simp)
    have haK : a ∈ K := Subgroup.subset_closure (by simp)
    have hinv : ∀ x : Q, x⁻¹ = x := fun x => by
      calc x⁻¹ = x⁻¹ * (x * x) := by rw [hsq x, mul_one]
        _ = x := by group
    let S' : Subgroup Q :=
      { carrier := { x : Q | x ∈ H ∨ ∃ h ∈ H, x = a * h }
        one_mem' := Or.inl H.one_mem
        mul_mem' := by
          intro x y hx hy
          rcases hx with hxH | ⟨h₁, hh₁, rfl⟩
          · rcases hy with hyH | ⟨h₂, hh₂, rfl⟩
            · exact Or.inl (H.mul_mem hxH hyH)
            · exact Or.inr ⟨x * h₂, H.mul_mem hxH hh₂, by rw [hcomm x (a * h₂), mul_assoc, hcomm h₂ x, ← mul_assoc]⟩
          · rcases hy with hyH | ⟨h₂, hh₂, rfl⟩
            · exact Or.inr ⟨h₁ * y, H.mul_mem hh₁ hyH, by rw [mul_assoc]⟩
            · left
              have heq : a * h₁ * (a * h₂) = (a * a) * (h₁ * h₂) := by
                calc a * h₁ * (a * h₂) = a * (h₁ * a) * h₂ := by group
                  _ = a * (a * h₁) * h₂ := by rw [hcomm h₁ a]
                  _ = (a * a) * (h₁ * h₂) := by group
              rw [heq, hsq a, one_mul]
              exact H.mul_mem hh₁ hh₂
        inv_mem' := by
          intro x hx
          rw [hinv x]
          exact hx }
    have hKS' : K ≤ S' := by
      rw [Subgroup.closure_le]
      intro x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hxs
      · exact Or.inr ⟨1, H.one_mem, by simp⟩
      · exact Or.inl (Subgroup.subset_closure hxs)
    let f : Bool × H → K := fun p =>
      if p.1 then ⟨a * p.2.1, K.mul_mem haK (hHK p.2.2)⟩ else ⟨p.2.1, hHK p.2.2⟩
    have hsurj : Function.Surjective f := by
      intro k
      rcases hKS' k.2 with hkH | ⟨h, hhH, hkeq⟩
      · exact ⟨(false, ⟨k.1, hkH⟩), Subtype.ext rfl⟩
      · exact ⟨(true, ⟨h, hhH⟩), Subtype.ext hkeq.symm⟩
    calc Nat.card K ≤ Nat.card (Bool × H) := Nat.card_le_card_of_surjective f hsurj
      _ = 2 * Nat.card H := by
          rw [Nat.card_prod, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool]]
      _ ≤ 2 * 2 ^ s.card := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (insert a s).card := by rw [Finset.card_insert_of_notMem has, pow_succ, mul_comm]

private abbrev Mask := Fin 32

private def covers (a b : Mask) : Prop := a.val &&& b.val = a.val

private instance (a b : Mask) : Decidable (covers a b) := by
  unfold covers
  infer_instance

private def flip (i : Fin 5) (a : Mask) : Mask :=
  ⟨(a.val ^^^ 2 ^ i.val) % 32, Nat.mod_lt _ (by decide +kernel)⟩

private theorem flip_involution (i : Fin 5) : Function.Involutive (flip i) := by
  unfold Function.Involutive
  fin_cases i <;> decide +kernel

private def flipEquiv (i : Fin 5) : Mask ≃ Mask :=
  (flip_involution i).toPerm (flip i)

private def character (a b : Mask) : ZMod 2 := if covers a b then 1 else 0

private theorem character_diag (a : Mask) : character a a = 1 := by
  revert a
  decide +kernel

private theorem character_zero (a b : Mask) : b < a → character a b = 0 := by
  revert b
  fin_cases a <;> decide +kernel

private theorem character_flip (i : Fin 5) (a b : Mask) :
    character a (flip i b) - character a b =
      if a.val.testBit i.val then character (flip i a) b else 0 := by
  revert a b
  fin_cases i <;> decide +kernel

private theorem flip_step (i : Fin 5) (a : Mask) :
    a.val.testBit i.val = false →
      (flip i a).val.testBit i.val = true ∧
      ∀ b : Mask, flip i a < b → b.val.testBit i.val = true → a < flip i b := by
  revert a
  fin_cases i <;> decide +kernel

private theorem proper_step (a b : Mask) : covers a b → a < b →
    ∃ i : Fin 5, b.val.testBit i.val = true ∧ a ≤ flip i b ∧ flip i b < b ∧
      covers a (flip i b) ∧ (flip i b).val.testBit i.val = false := by
  revert b
  fin_cases a <;> decide +kernel

private theorem covers_lt (a b : Mask) : covers a b → a ≠ b → a < b := by
  revert b
  fin_cases a <;> decide +kernel

private def chain (a : Mask) : Fin 10 :=
  ![0, 0, 7, 0, 4, 4, 7, 0, 2, 2, 9, 2, 6, 4, 7, 0,
    1, 1, 8, 1, 5, 5, 8, 1, 3, 3, 9, 2, 6, 4, 7, 0] a

private theorem chain_comparable (a b : Mask) :
    chain a = chain b → a = b ∨ covers a b ∨ covers b a := by
  revert b
  fin_cases a <;> decide +kernel

private def digit (a : Mask) (i : Fin 5) : ZMod 2 :=
  if a.val.testBit i.val then 1 else 0

private theorem digit_injective : Function.Injective digit := by
  intro a
  change ∀ b : Mask, digit a = digit b → a = b
  fin_cases a <;> decide +kernel

private theorem digit_flip (i : Fin 5) (a : Mask) :
    digit (flip i a) = Pi.single i 1 + digit a := by
  funext b
  revert a b
  fin_cases i <;> decide +kernel

private noncomputable def digitEquiv : Mask ≃ (Fin 5 → ZMod 2) := by
  apply Equiv.ofBijective digit
  refine ⟨digit_injective, ?_⟩
  apply Function.Bijective.surjective ((Fintype.bijective_iff_injective_and_card digit).mpr ?_)
  exact ⟨digit_injective, by simp [Fintype.card_fun, ZMod.card]⟩

private theorem regular_coordinates {α : Type} [Fintype α]
    (hcard : Fintype.card α = 32) (S : Subgroup (Equiv.Perm α))
    (ht : MulAction.IsPretransitive S α) (hab : commutator S = ⊥)
    (hsq : ∀ s : S, s * s = 1) :
    ∃ (p : Mask ≃ α) (g : Fin 5 → S), ∀ i a,
      p (flip i a) = (g i).1⁻¹ (p a) := by
  classical
  obtain ⟨x⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let toPoint : S → α := fun s => s.1 x
  have hfree := abelian_transitive_fpf S hab ht
  have hbij : Function.Bijective toPoint := by
    refine ⟨?_, ht.exists_smul_eq x⟩
    intro s t h
    have hs : (s⁻¹ * t).1 x = x := by
      change s.1⁻¹ (t.1 x) = x
      rw [show t.1 x = s.1 x from h.symm]
      simp
    have hst : s⁻¹ * t = 1 := by
      by_contra hne
      exact hfree _ hne x hs
    exact inv_mul_eq_one.mp hst
  let pointEquiv := Equiv.ofBijective toPoint hbij
  letI : CommGroup S := { (inferInstance : Group S) with mul_comm := commutator_eq_bot_iff.mp hab }
  letI : Module (ZMod 2) (Additive S) := AddCommGroup.zmodModule (by
    intro s
    change Additive.ofMul (s.toMul ^ 2) = Additive.ofMul (1 : S)
    rw [pow_two, hsq])
  letI : Module.Finite (ZMod 2) (Additive S) := Module.Finite.of_finite
  have hd : Module.finrank (ZMod 2) (Additive S) = 5 := by
    apply Nat.pow_right_injective (by decide +kernel : 2 ≤ 2)
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive S)
    rw [show Nat.card (ZMod 2) = 2 by simp [Nat.card_eq_fintype_card, ZMod.card]] at h
    change Nat.card S = _ at h
    rw [Nat.card_congr pointEquiv, Nat.card_eq_fintype_card, hcard] at h
    exact h.symm
  let b : Module.Basis (Fin 5) (ZMod 2) (Additive S) :=
    (Module.finBasis (ZMod 2) (Additive S)).reindex (finCongr hd)
  let e : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] Additive S := b.equivFun.symm
  let p : Mask ≃ α := digitEquiv.trans (e.toEquiv.trans (Additive.toMul.trans pointEquiv))
  let g (i : Fin 5) : S := (e (Pi.single i 1)).toMul
  refine ⟨p, g, ?_⟩
  intro i a
  have hinv : (g i)⁻¹ = g i := by
    calc (g i)⁻¹ = (g i)⁻¹ * (g i * g i) := by rw [hsq, mul_one]
      _ = g i := by group
  change toPoint ((e (digit (flip i a))).toMul) = (g i).1⁻¹ (toPoint ((e (digit a)).toMul))
  rw [digit_flip, map_add]
  have hv : (e (Pi.single i 1) + e (digit a)).toMul = g i * (e (digit a)).toMul := rfl
  rw [hv, ← show ((g i)⁻¹).1 = (g i).1⁻¹ from rfl, hinv]
  rfl

set_option maxHeartbeats 1200000 in
private theorem elementary_coinvariants {α : Type} [Fintype α]
    (S : Subgroup (Equiv.Perm α))
    (M : AddSubgroup (α → ZMod 2))
    (hM : ∀ s : S, ∀ v ∈ M, vAct s.1 v ∈ M)
    (p : Mask ≃ α) (g : Fin 5 → S)
    (hg : ∀ i a, p (flip i a) = (g i).1⁻¹ (p a)) :
    Nat.card (M ⧸ commSub S M hM) ≤ 2 ^ 10 := by
  classical
  let D := commSub S M hM
  let q := QuotientAddGroup.mk' D
  let coeff (v : M) (a : Mask) : ZMod 2 :=
    ∑ b : Mask, character a b * v.1 (p b)
  have coeff_sub (x y : M) (a : Mask) : coeff (x - y) a = coeff x a - coeff y a := by
    simp only [coeff, AddSubgroup.coe_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  let leads (v : M) (a : Mask) : Prop :=
    coeff v a ≠ 0 ∧ ∀ b : Mask, a < b → coeff v b = 0
  have coeff_zero (v : M) (hv : ∀ a, coeff v a = 0) : v = 0 := by
    by_contra hne
    have hn : ∃ a : Mask, v.1 (p a) ≠ 0 := by
      by_contra! h
      apply hne
      apply Subtype.ext
      funext x
      obtain ⟨a, rfl⟩ := p.surjective x
      exact h a
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun a : Mask => v.1 (p a) ≠ 0) Fin.val (by
        obtain ⟨a, ha⟩ := hn
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)
    have heq : coeff v a = v.1 (p a) := by
      change (∑ b : Mask, character a b * v.1 (p b)) = _
      rw [Finset.sum_eq_single a, character_diag, one_mul]
      · intro b _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [character_zero a b hlt]
        · have hz : v.1 (p b) = 0 := by
            by_contra hb
            exact (not_le_of_gt hgt) (hmax b (by simpa using hb))
          simp [hz]
      · simp
    exact (Finset.mem_filter.mp ha).2 (heq ▸ hv a)
  let delta (i : Fin 5) (v : M) : M :=
    ⟨vAct (g i).1 v.1 - v.1, M.sub_mem (hM (g i) v.1 v.2) v.2⟩
  have delta_mem (i : Fin 5) (v : M) : delta i v ∈ D :=
    AddSubgroup.subset_closure ⟨g i, v, rfl⟩
  have delta_coeff (i : Fin 5) (v : M) (a : Mask) :
      coeff (delta i v) a = if a.val.testBit i.val then coeff v (flip i a) else 0 := by
    change (∑ b : Mask, character a b * (v.1 ((g i).1⁻¹ (p b)) - v.1 (p b))) = _
    simp only [← hg i, mul_sub, Finset.sum_sub_distrib]
    have hreindex : (∑ b : Mask, character a b * v.1 (p (flip i b))) =
        ∑ b : Mask, character a (flip i b) * v.1 (p b) := by
      refine Fintype.sum_equiv (flipEquiv i) _ _ ?_
      intro b
      change character a b * v.1 (p (flip i b)) =
        character a (flip i (flip i b)) * v.1 (p (flip i b))
      rw [flip_involution i b]
    rw [hreindex, ← Finset.sum_sub_distrib]
    by_cases h : a.val.testBit i.val
    · rw [if_pos h]
      apply Finset.sum_congr rfl
      intro b _
      rw [← sub_mul, character_flip, if_pos h]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro b _
      rw [← sub_mul, character_flip, if_neg h, zero_mul]
  have delta_leads (v : M) (i : Fin 5) (a : Mask) (hv : leads v a)
      (hi : a.val.testBit i.val = false) : leads (delta i v) (flip i a) := by
    obtain ⟨hbit, horder⟩ := flip_step i a hi
    change coeff (delta i v) (flip i a) ≠ 0 ∧
      ∀ b : Mask, flip i a < b → coeff (delta i v) b = 0
    refine ⟨?_, ?_⟩
    · rw [delta_coeff, if_pos hbit, flip_involution]
      exact hv.1
    · intro b hab
      rw [delta_coeff]
      split
      · rename_i hb
        exact hv.2 _ (horder b hab hb)
      · rfl
  have larger_pivot (a : Mask) : ∀ (b : Mask) (v : M),
      covers b a → b < a → leads v b → ∃ w : M, w ∈ D ∧ leads w a := by
    refine (measure (fun j : Mask => j.val)).wf.induction (C := fun a =>
      ∀ (b : Mask) (v : M), covers b a → b < a → leads v b → ∃ w : M, w ∈ D ∧ leads w a) a ?_
    intro a ih
    intro b v hcover hlt hv
    obtain ⟨i, _, hle, hstep, hcov, hzero⟩ := proper_step b a hcover hlt
    have hh : ∃ u : M, leads u (flip i a) := by
      rcases lt_or_eq_of_le hle with h | h
      · obtain ⟨u, _, hu⟩ := ih _ hstep b v hcov h hv
        exact ⟨u, hu⟩
      · exact ⟨v, h ▸ hv⟩
    obtain ⟨u, hu⟩ := hh
    have hw := delta_leads u i (flip i a) hu hzero
    rw [flip_involution i a] at hw
    exact ⟨delta i u, delta_mem i u, hw⟩
  let pivots : Finset Mask := Finset.univ.filter (fun a => ∃ v : M, leads v a)
  have isPivot (a : Mask) : a ∈ pivots ↔ ∃ v : M, leads v a := by simp [pivots]
  let minimal : Finset Mask :=
    pivots.filter (fun a => ¬ ∃ b ∈ pivots, covers b a ∧ b < a)
  have hcard : minimal.card ≤ 10 := by
    have hinj : Function.Injective (fun a : minimal => chain a.1) := by
      intro a b h
      apply Subtype.ext
      rcases chain_comparable a.1 b.1 h with he | hab | hba
      · exact he
      · by_contra hne
        exact (Finset.mem_filter.mp b.2).2
          ⟨a, (Finset.mem_filter.mp a.2).1, hab, covers_lt _ _ hab hne⟩
      · by_contra hne
        exact (Finset.mem_filter.mp a.2).2
          ⟨b, (Finset.mem_filter.mp b.2).1, hba, covers_lt _ _ hba (Ne.symm hne)⟩
    simpa using Fintype.card_le_of_injective _ hinj
  let rep (a : minimal) : M :=
    ((isPivot a.1).mp (Finset.mem_filter.mp a.2).1).choose
  let U : Finset (Multiplicative (M ⧸ D)) :=
    minimal.attach.image (fun a => Multiplicative.ofAdd (q (rep a)))
  let L := Subgroup.closure (U : Set (Multiplicative (M ⧸ D)))
  have elim (a : Mask) : ∀ v : M, leads v a → Multiplicative.ofAdd (q v) ∈ L := by
    refine (measure (fun j : Mask => j.val)).wf.induction (C := fun a =>
      ∀ v : M, leads v a → Multiplicative.ofAdd (q v) ∈ L) a ?_
    intro a ih
    intro v hv
    have hPivot := (isPivot a).mpr ⟨v, hv⟩
    have hw : ∃ w : M, leads w a ∧ Multiplicative.ofAdd (q w) ∈ L := by
      by_cases ha : a ∈ minimal
      · let j : minimal := ⟨a, ha⟩
        refine ⟨rep j, ((isPivot a).mp (Finset.mem_filter.mp ha).1).choose_spec, ?_⟩
        exact Subgroup.subset_closure (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_attach minimal j)))
      · have hn : ∃ b ∈ pivots, covers b a ∧ b < a := by
          by_contra hn
          exact ha (Finset.mem_filter.mpr ⟨hPivot, hn⟩)
        obtain ⟨b, hb, hcov, hlt⟩ := hn
        obtain ⟨u, hu⟩ := (isPivot b).mp hb
        obtain ⟨w, hwD, hw⟩ := larger_pivot a b u hcov hlt hu
        refine ⟨w, hw, ?_⟩
        have hq : q w = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hwD
        rw [hq]
        exact L.one_mem
    obtain ⟨w, hw, hwL⟩ := hw
    have hs : ∀ b : Mask, a ≤ b → coeff (v - w) b = 0 := by
      intro b hb
      rw [coeff_sub]
      rcases eq_or_lt_of_le hb with rfl | h
      · rw [zmod2_eq_one_of_ne_zero hv.1, zmod2_eq_one_of_ne_zero hw.1, sub_self]
      · rw [hv.2 _ h, hw.2 _ h, sub_self]
    have hd : Multiplicative.ofAdd (q (v - w)) ∈ L := by
      by_cases hall : ∀ b : Mask, coeff (v - w) b = 0
      · rw [coeff_zero _ hall, map_zero]
        exact L.one_mem
      · push Not at hall
        obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image
          (Finset.univ.filter fun b : Mask => coeff (v - w) b ≠ 0) Fin.val (by
            obtain ⟨j, hj⟩ := hall
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
        have hn := (Finset.mem_filter.mp hb).2
        have hba : b < a := lt_of_not_ge (fun h => hn (hs b h))
        apply ih b hba (v - w)
        refine ⟨hn, fun j hj => ?_⟩
        by_contra hne
        exact (not_le_of_gt hj) (hmax j (by simpa using hne))
    have he : (v - w) + w = v := sub_add_cancel v w
    rw [← he, map_add]
    exact L.mul_mem hd hwL
  have hL : L = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk'_surjective D y.toAdd
    have hy : y = Multiplicative.ofAdd (q v) := (congrArg Multiplicative.ofAdd hv).symm
    rw [hy]
    by_cases hall : ∀ b : Mask, coeff v b = 0
    · rw [coeff_zero _ hall, map_zero]
      exact L.one_mem
    · push Not at hall
      obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun a : Mask => coeff v a ≠ 0) Fin.val (by
              obtain ⟨j, hj⟩ := hall
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
      apply elim a v
      refine ⟨(Finset.mem_filter.mp ha).2, fun b hb => ?_⟩
      by_contra hne
      exact (not_le_of_gt hb) (hmax b (by simpa using hne))
  have hcomm (x y : Multiplicative (M ⧸ D)) : x * y = y * x := mul_comm _ _
  have hsquare (x : Multiplicative (M ⧸ D)) : x * x = 1 := by
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk'_surjective D x.toAdd
    change x.toAdd + x.toAdd = 0
    rw [← hv, ← map_add]
    have hzero : v + v = 0 := Subtype.ext (funext fun a => zmod2_add_self (v.1 a))
    rw [hzero, map_zero]
  have h := card_elem_abelian_le_two_pow_gen hcomm hsquare U
  change Nat.card L ≤ _ at h
  rw [hL, Subgroup.card_top] at h
  exact h.trans (Nat.pow_le_pow_right (by decide +kernel : 0 < 2)
    (Finset.card_image_le.trans (by simpa using hcard)))

theorem abelian32 : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1.H2 := by
  intro α _ hcard S hp ht hab M hM
  by_cases hsq : ∀ s : S, s * s = 1
  · obtain ⟨p, g, hg⟩ := regular_coordinates hcard S ht hab hsq
    exact (elementary_coinvariants S M hM p g hg).trans (by decide +kernel)
  · push Not at hsq
    obtain ⟨s, hs⟩ := hsq
    have hfix := abelian_transitive_fpf S hab ht (s * s) hs
    have hord : ∃ r : ℕ, s.1 ^ (2 ^ r) = 1 := by
      obtain ⟨r, hr⟩ := hp s
      exact ⟨r, congrArg Subtype.val hr⟩
    have h := four_mul_card_orbits_le s.1 hord hfix
    rw [hcard] at h
    exact (card_commSub_quot_le_two_pow_orbits S M hM s).trans
      (Nat.pow_le_pow_right (by decide +kernel : 0 < 2) (by omega))

end OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1.H2 :=
  OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H2.abelian32
