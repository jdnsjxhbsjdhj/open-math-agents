import OMAStatements.S_wp_mckay_conjecture

/-!
# Central quotient descent for prime-to-p character counts

A central element of prime-power order in the derived group acts trivially
on each simple representation of degree prime to that prime. The scalar
has order dividing both the element order and the representation degree.
We apply this argument in the group and its Sylow normalizer simultaneously.
-/

namespace OMA.R_wp_mckay_conjecture_R3

open CategoryTheory OMA.S_wp_mckay_conjecture Subgroup

variable {G Q : Type} [Group G] [Group Q]

private theorem scalar_action (V : FDRep ℂ G) [Simple V] {z : G} (hz : z ∈ center G) :
    ∃ c : ℂ, c • (1 : Module.End ℂ V) = V.ρ z := by
  let t : V ⟶ V := {
    hom := Action.ρ V z
    comm := fun g => by
      change Action.ρ V z * Action.ρ V g = Action.ρ V g * Action.ρ V z
      rw [← map_mul, ← map_mul, mem_center_iff.mp hz g] }
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id ℂ t
  refine ⟨c, ?_⟩
  rw [← FDRep.hom_hom_action_ρ]
  exact congrArg (fun f : V ⟶ V => f.hom.hom.hom) hc

theorem central_kernel {p : ℕ} [hp : Fact p.Prime] (V : FDRep ℂ G) [Simple V]
    (hd : ¬ p ∣ Module.finrank ℂ V) {z : G} (hz : z ∈ center G)
    (hzp : ∃ k : ℕ, z ^ (p^k) = 1) (hzD : z ∈ commutator G) :
    V.ρ z = 1 := by
  obtain ⟨c,hc⟩ := scalar_action V hz
  obtain ⟨k,hk⟩ := hzp
  have det : LinearMap.det (V.ρ z) = 1 := by
    let d : G →* ℂ := LinearMap.det.comp V.ρ
    have he := MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker d.toHomUnits hzD)
    exact congrArg Units.val he
  rw [← hc, LinearMap.det_smul, map_one, mul_one] at det
  have hd' : V.ρ z ^ Module.finrank ℂ V = 1 := by
    rw [← hc, smul_pow, det, one_smul, one_pow]
  have hpow : V.ρ z ^ p^k = 1 := by rw [← map_pow, hk, map_one]
  have h := pow_gcd_eq_one.mpr ⟨hpow,hd'⟩
  rwa [((hp.out.coprime_iff_not_dvd.mpr hd).pow_left k).gcd_eq_one, pow_one] at h

private theorem average [Fintype G] [Fintype Q] (f : G →* Q) (hf : Function.Surjective f)
    (a : Q → ℂ) :
    (Nat.card Q : ℂ) * (∑ x : G, a (f x)) = (Nat.card G : ℂ) * ∑ y : Q, a y := by
  calc
    _ = ∑ y : Q, ∑ x : G, a (f x * y) := by
      have eq (y : Q) : (∑ x : G, a (f x * y)) = ∑ x : G, a (f x) := by
        obtain ⟨z,rfl⟩ := hf y
        simp only [← map_mul]
        exact Equiv.sum_comp (Equiv.mulRight z) (a ∘ f)
      simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ = _ := by
      rw [Finset.sum_comm]
      have eq (x : G) : (∑ y : Q, a (f x * y)) = ∑ y : Q, a y :=
        Equiv.sum_comp (Equiv.mulLeft (f x)) a
      simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

private theorem simple_transfer [Finite G] [Finite Q] (f : G →* Q) (hf : Function.Surjective f)
    (U : FDRep ℂ G) (V : FDRep ℂ Q) (h : ∀ x : G, U.character x = V.character (f x)) :
    Simple U ↔ Simple V := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype Q := Fintype.ofFinite Q
  have eq := average f hf (fun y => V.character y * V.character y⁻¹)
  simp only [← map_inv, ← h] at eq
  rw [FDRep.simple_iff_char_is_norm_one, FDRep.simple_iff_char_is_norm_one]
  constructor
  · intro he
    rw [he, mul_comm] at eq
    exact mul_left_cancel₀ (by exact_mod_cast (Nat.card_pos (α := G)).ne' : (Nat.card G : ℂ) ≠ 0) eq.symm
  · intro he
    rw [he, mul_comm (Nat.card G : ℂ)] at eq
    exact mul_left_cancel₀ (by exact_mod_cast (Nat.card_pos (α := Q)).ne' : (Nat.card Q : ℂ) ≠ 0) eq

private theorem descend_rep (f : G →* Q) (hf : Function.Surjective f)
    (V : FDRep ℂ G) (hv : f.ker ≤ V.ρ.ker) :
    ∃ ρ : Representation ℂ Q V, ∀ x : G, ρ (f x) = V.ρ x := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  let ψ := QuotientGroup.lift f.ker V.ρ hv
  refine ⟨ψ.comp e.symm.toMonoidHom, fun x => ?_⟩
  change ψ (e.symm (e (QuotientGroup.mk' f.ker x))) = V.ρ x
  rw [e.symm_apply_apply]
  rfl

/-- Inflation along a surjection whose kernel is invisible in prime-to-p degrees. -/
theorem count_inflation [Finite G] [Finite Q] (p : ℕ) (f : G →* Q)
    (hf : Function.Surjective f)
    (hk : ∀ V : FDRep ℂ G, Simple V → ¬ p ∣ Module.finrank ℂ V → f.ker ≤ V.ρ.ker) :
    p'Count G p = p'Count Q p := by
  let chars (A : Type) [Group A] := {χ : A → ℂ | ∃ V : FDRep ℂ A, Simple V ∧
    V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V}
  let pull := fun χ : Q → ℂ => χ ∘ f
  have hinj : Function.Injective pull := by
    intro a b he
    funext y
    obtain ⟨x,rfl⟩ := hf y
    exact congrFun he x
  have eq : pull '' chars Q = chars G := by
    ext χ
    constructor
    · rintro ⟨_, ⟨V,hV,rfl,hd⟩,rfl⟩
      let U := FDRep.of (V.ρ.comp f)
      have h : ∀ x, U.character x = V.character (f x) := fun _ => rfl
      exact ⟨U,(simple_transfer f hf U V h).mpr hV,funext h,hd⟩
    · rintro ⟨U,hU,rfl,hd⟩
      obtain ⟨ρ,hρ⟩ := descend_rep f hf U (hk U hU hd)
      let V := FDRep.of ρ
      have h : ∀ x, U.character x = V.character (f x) := by
        intro x
        change LinearMap.trace ℂ U (U.ρ x) = LinearMap.trace ℂ U (ρ (f x))
        rw [hρ]
      exact ⟨V.character, ⟨V,(simple_transfer f hf U V h).mp hU,rfl,hd⟩,(funext h).symm⟩
  change (chars G).ncard = (chars Q).ncard
  rw [← eq, Set.ncard_image_of_injective _ hinj]

private theorem normalizer_iff {f : G →* Q} (hf : Function.Surjective f)
    {P : Subgroup G} (hP : f.ker ≤ P) (x : G) :
    f x ∈ normalizer (P.map f : Set Q) ↔ x ∈ normalizer (P : Set G) := by
  have mem (y : G) : f y ∈ P.map f ↔ y ∈ P := by
    change y ∈ (P.map f).comap f ↔ _
    rw [comap_map_eq_self hP]
  rw [mem_normalizer_iff, mem_normalizer_iff]
  constructor
  · intro h y
    simpa only [← map_inv, ← map_mul, mem] using h (f y)
  · intro h y
    obtain ⟨z,rfl⟩ := hf y
    rw [← map_inv, ← map_mul, ← map_mul, mem, mem, h]

private theorem mapped_derived (N : Subgroup G) :
    (_root_.commutator N).map N.subtype ≤ _root_.commutator G := by
  change (⁅(⊤ : Subgroup N),⊤⁆ : Subgroup N).map N.subtype ≤ ⁅(⊤ : Subgroup G),⊤⁆
  rw [map_commutator]
  exact commutator_mono le_top le_top

/-- A common central kernel inside the normalizer's derived subgroup can be
removed on both sides of the counting identity. -/
theorem quotient_counts [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (Z : Subgroup G) [Z.Normal] (hc : Z ≤ center G) (hp : Z ≤ P.toSubgroup)
    (hd : Z ≤ (_root_.commutator (normalizer (P : Set G))).map
      (normalizer (P : Set G)).subtype) :
    let S := P.mapSurjective (QuotientGroup.mk'_surjective Z)
    p'Count G p = p'Count (G ⧸ Z) p ∧
      p'Count (normalizer (P : Set G)) p = p'Count (normalizer (S : Set (G ⧸ Z))) p := by
  intro S
  let q := QuotientGroup.mk' Z
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective Z
  have ker : q.ker = Z := QuotientGroup.ker_mk' Z
  have power (z : G) (hz : z ∈ Z) : ∃ k : ℕ, z ^ (p^k) = 1 := by
    let x : P.toSubgroup := ⟨z,hp hz⟩
    obtain ⟨k,hk⟩ := P.isPGroup' x
    exact ⟨k,congrArg P.toSubgroup.subtype hk⟩
  constructor
  · apply count_inflation p q hq
    intro V hV hdeg z hz
    rw [ker] at hz
    exact central_kernel V hdeg (hc hz) (power z hz) (mapped_derived _ (hd hz))
  · let N := normalizer (P : Set G)
    let M := normalizer (S : Set (G ⧸ Z))
    have mem (x : G) : q x ∈ M ↔ x ∈ N :=
      normalizer_iff hq (show q.ker ≤ P.toSubgroup by rw [ker]; exact hp) x
    let r : N →* M := (q.comp N.subtype).codRestrict M (fun x => (mem x).mpr x.property)
    have hr : Function.Surjective r := by
      rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := hq y
      exact ⟨⟨x,(mem x).mp hy⟩,rfl⟩
    apply count_inflation p r hr
    intro V hV hdeg z hz
    have hz' : (z:G) ∈ q.ker := congrArg M.subtype (MonoidHom.mem_ker.mp hz)
    rw [ker] at hz'
    have hzC : z ∈ center N := mem_center_iff.mpr fun x =>
      Subtype.ext (mem_center_iff.mp (hc hz') x)
    have hzD : z ∈ _root_.commutator N := by
      obtain ⟨w,hw,he⟩ := hd hz'
      exact (show w = z from Subtype.ext he) ▸ hw
    obtain ⟨k,hk⟩ := power z hz'
    exact central_kernel V hdeg hzC ⟨k, Subtype.ext hk⟩ hzD

/-- No nontrivial central element in the Sylow subgroup. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
    center G ⊓ P.toSubgroup = ⊥ →
    p'Count G p = p'Count (normalizer (P : Set G)) p

/-- The nontrivial central part of the Sylow subgroup embeds in the
abelianization of its normalizer. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
    center G ⊓ P.toSubgroup ≠ ⊥ →
    (center G ⊓ P.toSubgroup) ⊓
      (_root_.commutator (normalizer (P : Set G))).map (normalizer (P : Set G)).subtype = ⊥ →
    p'Count G p = p'Count (normalizer (P : Set G)) p

theorem main : H1 → H2 → type_of% @OMA.S_wp_mckay_conjecture.main := by
  intro h1 h2 G _ _ p _ P
  generalize he : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases h : center G ⊓ P.toSubgroup = ⊥
    · exact h1 G p P h
    let N := normalizer (P : Set G)
    let Z := (center G ⊓ P.toSubgroup) ⊓ (_root_.commutator N).map N.subtype
    by_cases hZ : Z = ⊥
    · exact h2 G p P h hZ
    have hc : Z ≤ center G := inf_le_left.trans inf_le_left
    have hn : Z.Normal := by
      constructor
      intro z hz g
      rw [mem_center_iff.mp (hc hz) g, mul_assoc, mul_inv_cancel, mul_one]
      exact hz
    have small : Nat.card (G ⧸ Z) < n := by
      rw [← he, ← Z.index_eq_card, ← Z.index_mul_card]
      exact lt_mul_of_one_lt_right (show 0 < Z.index from Nat.card_pos)
        ((one_lt_card_iff_ne_bot Z).mpr hZ)
    obtain ⟨a,b⟩ := quotient_counts P Z hc (inf_le_left.trans inf_le_right) inf_le_right
    rw [a,b]
    exact ih _ small (G ⧸ Z) (P.mapSurjective (QuotientGroup.mk'_surjective Z)) rfl

end OMA.R_wp_mckay_conjecture_R3
