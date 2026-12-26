import OMAReductions.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @wholien
-- Step: Green5.green_5.variants.kedlaya.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2

/- Restrict a coprime automorphism to a minimal subgroup it moves. Its derived
   subgroup is central, and oddness makes the p-th power map a homomorphism.
   The elementary rank bound then forces the fixed subgroup to have index
   at most p², contradicting the orbit congruence for any larger odd prime.
   Induct on the derived subgroup and a Sylow normalizer to get the complement. -/

open OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 (characteristic_of_normal_hall)
open Subgroup
open scoped commutatorElement
namespace LeastPrime
variable {G : Type} [Group G] [Finite G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

def Minimal (a : MulAut G) :=
  ∀ H : Subgroup G, H ≠ ⊤ → (∀ x ∈ H, a x ∈ H) → ∀ x ∈ H, a x = x

omit [Finite G] in
lemma fixed_difference (a : MulAut G) (hG : IsPGroup p G) (hpq : p ≠ q)
    (k : ℕ) (ha : a ^ (q^k) = 1) (x : G) (h : a (x⁻¹ * a x) = x⁻¹ * a x) : a x = x := by
  let y := x⁻¹ * a x
  have induction_step (n : ℕ) : (a ^ n) x = x * y ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, show a y = y from h,
        pow_succ', ← mul_assoc, show x * y = a x by simp [y]]
  have hy := induction_step (q ^ k)
  rw [ha, MulAut.one_apply, eq_comm, mul_eq_left] at hy
  obtain ⟨m, hm⟩ := hG y
  have hcop := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hpq
  have hord := Nat.eq_one_of_dvd_coprimes (hcop.pow m k) (orderOf_dvd_of_pow_eq_one hm)
    (orderOf_dvd_of_pow_eq_one hy)
  exact (inv_mul_eq_one.mp (orderOf_eq_one_iff.mp hord)).symm

lemma fixed_normal_central (a : MulAut G) (hG : IsPGroup p G) (hpq : p ≠ q)
    (k : ℕ) (ha : a ^ (q^k) = 1) (hne : a ≠ 1) (hm : Minimal a)
    (D : Subgroup G) [D.Normal] (hd : ∀ d ∈ D, a d = d) : D ≤ center G := by
  have hc : centralizer (D : Set G) = ⊤ := by
    by_contra hlt
    have hs : ∀ x ∈ centralizer (D : Set G), a x ∈ centralizer (D : Set G) := by
      intro x hx d hd'
      simpa only [map_mul, hd d hd'] using congrArg a (hx d hd')
    apply hne
    ext x
    apply fixed_difference a hG hpq k ha
    apply hm _ hlt hs
    intro d hd'
    have eq := hd _ (Subgroup.Normal.conj_mem (inferInstance : D.Normal) d hd' x)
    rw [map_mul, map_mul, map_inv, hd d hd'] at eq
    calc
      d * (x⁻¹ * a x) = x⁻¹ * (x * d * x⁻¹) * a x := by group
      _ = _ := by rw [← eq]; group
  intro d hd'
  rw [mem_center_iff]
  intro x
  exact (show x ∈ centralizer (D : Set G) by rw [hc]; trivial : x ∈ centralizer (D : Set G)) d hd' |>.symm

def diffHom (hc : ∀ x y : G, ⁅x,y⁆ ∈ center G) (y : G) : G →* G where
  toFun x := ⁅x,y⁆
  map_one' := by simp [commutatorElement_def]
  map_mul' x z := by
    rw [commutatorElement_mul_left_eq_conj_mul, mem_center_iff.mp (hc z y) x,
      mul_inv_cancel_right, mem_center_iff.mp (hc x y)]

lemma pow_center (a : MulAut G) (hG : IsPGroup p G) (hpq : p ≠ q)
    (k : ℕ) (ha : a ^ (q^k) = 1) (hne : a ≠ 1) (hm : Minimal a)
    (hc : ∀ x y : G, ⁅x,y⁆ ∈ center G) : ∀ x : G, x^p ∈ center G := by
  let D := (Subgroup.center G)
  by_cases hD : D = ⊤
  · intro x; change x^p ∈ D; rw [hD]; trivial
  have he (x : G) : x^p ∈ D ↔ ∀ y : G, (diffHom hc y) x ^ p = 1 := by
    simp only [← map_pow]
    change x^p ∈ center G ↔ ∀ y : G, ⁅x^p,y⁆ = 1
    simp only [commutatorElement_eq_one_iff_mul_comm, mem_center_iff, eq_comm]
  let A : Subgroup G := {
    carrier := {x | x ^ p ∈ D}
    one_mem' := by simp
    mul_mem' := by
      intro x y hx hy
      apply (he _).mpr
      intro z
      rw [map_mul, (show Commute (diffHom hc z x) (diffHom hc z y) from
        mem_center_iff.mp (hc y z) _).mul_pow, (he x).mp hx, (he y).mp hy, one_mul]
    inv_mem' := by
      intro x hx
      change (x⁻¹)^p ∈ D
      rw [inv_pow]; exact D.inv_mem hx }
  have hs : ∀ x ∈ A, a x ∈ A := by
    intro x hx
    change (a x)^p ∈ D
    rw [← map_pow]
    exact characteristic_iff_map_le.mp (inferInstance : D.Characteristic) a ⟨_, hx, rfl⟩
  suffices A = ⊤ by intro x; change x ∈ A; rw [this]; trivial
  by_contra hn
  have hfix := hm A hn hs
  have : A.Normal := by
    constructor
    intro x hx g
    change (g*x*g⁻¹)^p ∈ D
    rw [conj_pow]
    exact Subgroup.Normal.conj_mem (inferInstance : D.Normal) _ hx g
  have hle := fixed_normal_central a hG hpq k ha hne hm A hfix
  let : Nontrivial (G ⧸ D) := QuotientGroup.nontrivial_iff.mpr hD
  have hdiv := (hG.to_quotient D).card_eq_or_dvd.resolve_left (Finite.one_lt_card (α := G ⧸ D)).ne'
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p hdiv
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective D z
  have hx : x ∈ A := by
    change x ^ p ∈ D
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' D (x ^ p) = 1
    rw [map_pow, ← hz, pow_orderOf_eq_one]
  exact (Fact.out : p.Prime).ne_one (hz.symm.trans (orderOf_eq_one_iff.mpr
    ((QuotientGroup.eq_one_iff _).mpr (hle hx))))

omit [Finite G] [Fact p.Prime] in
lemma odd_power (hc : ∀ x y : G, ⁅x,y⁆ ∈ center G) (ho : Odd p)
    (hp : ∀ x : G, x^p ∈ center G) (x y : G) : (x*y)^p = x^p * y^p := by
  have swap (n : ℕ) : y^n*x = ⁅y,x⁆^n * x * y^n := by
    have h : ⁅y,x⁆^n = ⁅y^n,x⁆ := (map_pow (diffHom hc x) y n).symm
    rw [h, commutatorElement_def]; group
  have step (n : ℕ) : (x*y)^n = ⁅y,x⁆^(n.choose 2) * (x^n * y^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm n,
        pow_add, pow_succ x, pow_succ y]
      have h := mem_center_iff.mp ((center G).pow_mem (hc y x) n) (x^n)
      simp only [mul_assoc]
      rw [← mul_assoc (y^n) x, swap]
      simp only [mul_assoc]
      rw [← mul_assoc (x^n) (⁅y,x⁆ ^ n), h]
      simp only [mul_assoc]
  have hc1 : ⁅y,x⁆^p = 1 := by
    rw [show ⁅y,x⁆^p = ⁅y^p,x⁆ from (map_pow (diffHom hc x) y p).symm,
      commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp (hp y) x).symm
  obtain ⟨r, hr⟩ := ho
  have hchoose : p.choose 2 = p * r := by
    rw [Nat.choose_two_right, show p-1 = r*2 by omega, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
  rw [step, hchoose, pow_mul, hc1, one_pow, one_mul]

lemma exponent_p (a : MulAut G) (hG : IsPGroup p G) (hpq : p ≠ q) (ho : Odd p)
    (k : ℕ) (ha : a ^ (q^k) = 1) (hne : a ≠ 1) (hm : Minimal a)
    (hc : ∀ x y : G, ⁅x,y⁆ ∈ center G) : ∀ x : G, x^p = 1 := by
  have hp := pow_center a hG hpq k ha hne hm hc
  let f : G →* G := { toFun := (· ^ p), map_one' := one_pow _, map_mul' := odd_power hc ho hp }
  have hr : f.range ≠ ⊤ := by
    intro h
    have hinj := Finite.injective_iff_surjective.mpr (MonoidHom.range_eq_top.mp h)
    have hnt : Nontrivial G := by
      by_contra! ht
      apply hne; ext; exact Subsingleton.elim _ _
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p
      (hG.card_eq_or_dvd.resolve_left (Finite.one_lt_card (α := G)).ne')
    have he : z = 1 := hinj (by rw [map_one]; change z^p = 1; rw [← hz, pow_orderOf_eq_one])
    exact (Fact.out : p.Prime).ne_one (hz.symm.trans (orderOf_eq_one_iff.mpr he))
  have hcomm (x : G) : f (a x) = a (f x) := (map_pow a x p).symm
  have hfix := hm f.range hr (by rintro _ ⟨x,rfl⟩; exact ⟨a x,hcomm x⟩)
  suffices f.ker = ⊤ by intro x; change x ∈ f.ker; rw [this]; trivial
  by_contra hn
  have hfix' := hm f.ker hn (by intro x hx; rw [MonoidHom.mem_ker, hcomm, MonoidHom.mem_ker.mp hx, map_one])
  apply hne
  ext x
  apply fixed_difference a hG hpq k ha
  apply hfix'
  rw [MonoidHom.mem_ker, map_mul, map_inv, hcomm, hfix _ ⟨x,rfl⟩, inv_mul_cancel]

def Small (p : ℕ) (G : Type) [Group G] := ∀ A : Subgroup G,
  (∀ a ∈ A, ∀ b ∈ A, a*b=b*a) → (∀ a ∈ A, a^p=1) → Nat.card A < p^3

lemma size_bound [Nontrivial G] (hG : IsPGroup p G) (hs : Small p G)
    (hc : ∀ x y : G, ⁅x,y⁆ ∈ center G) (he : ∀ x : G, x^p = 1)
    (F : Subgroup G) (hf : center G ≠ ⊤ → center G ≤ F) :
    Nat.card G ≤ Nat.card F * p^2 := by
  have hp := (Fact.out : p.Prime).one_lt
  have bound (S : Set G) (hs' : ∀ x ∈ S, ∀ y ∈ S, x*y=y*x) : Nat.card (closure S) ≤ p^2 := by
    have := isMulCommutative_closure hs'
    have h := hs (closure S) (fun _ hx _ hy => setLike_mul_comm hx hy)
      (fun x _ => he x)
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hG.to_subgroup (closure S))
    rw [hn] at h ⊢
    exact Nat.pow_le_pow_right hp.le (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp).mp h))
  by_cases hz : center G = ⊤
  · have h := bound Set.univ (fun x _ y _ => mem_center_iff.mp (show y ∈ center G by rw [hz]; trivial) x)
    rw [Subgroup.closure_univ, card_top] at h
    exact h.trans (Nat.le_mul_of_pos_left _ Nat.card_pos)
  obtain ⟨x, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hz)
  let A := closure (insert x (center G : Set G))
  have hza : center G ≤ A := fun _ h => subset_closure (Set.mem_insert_of_mem _ h)
  have hxa : x ∈ A := subset_closure (Set.mem_insert _ _)
  have := hG.center_nontrivial
  have hzlt : Nat.card (center G) < Nat.card A := lt_of_not_ge fun h =>
    hx.2 ((eq_of_le_of_card_ge hza h).symm ▸ hxa)
  have hzge := Nat.le_of_dvd Nat.card_pos (hG.to_subgroup (center G) |>.card_eq_or_dvd.resolve_left
    (Finite.one_lt_card (α := center G)).ne')
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hG.to_subgroup A)
  have hage : p^2 ≤ Nat.card A := by
    rw [hn]
    have h : p^1 < p^n := by rw [pow_one, ← hn]; exact hzge.trans_lt hzlt
    exact Nat.pow_le_pow_right hp.le ((Nat.pow_lt_pow_iff_right hp).mp h)
  let f := diffHom hc x
  have hker : f.ker ≤ A := by
    intro y hy
    have hyx : y*x=x*y := commutatorElement_eq_one_iff_mul_comm.mp (MonoidHom.mem_ker.mp hy)
    let S := insert y (insert x (center G : Set G))
    have hS : Nat.card (closure S) ≤ p^2 := by
      apply bound
      rintro a (rfl|rfl|ha) b (rfl|rfl|hb) <;>
        first | rfl | exact hyx | exact hyx.symm | exact mem_center_iff.mp hb _ | exact (mem_center_iff.mp ha _).symm
    have hAS : A ≤ closure S := Subgroup.closure_mono (Set.subset_insert _ _)
    rw [eq_of_le_of_card_ge hAS (hS.trans hage)]
    exact subset_closure (Set.mem_insert _ _)
  have hA : Nat.card A ≤ p^2 := by
    apply bound
    rintro a (rfl|ha) b (rfl|hb) <;>
      first | rfl | exact mem_center_iff.mp hb _ | exact (mem_center_iff.mp ha _).symm
  rw [← f.ker.index_mul_card, index_ker]
  exact Nat.mul_le_mul (card_le_of_le (show f.range ≤ F by rintro _ ⟨y,rfl⟩; exact hf hz (hc y x)))
    ((card_le_of_le hker).trans hA)

lemma no_action [Group.IsSolvable G] (a : MulAut G) (hG : IsPGroup p G) (hs : Small p G)
    (hpq : p+1 < q) (ho : Odd p) (k : ℕ) (ha : a ^ (q^k) = 1) (hm : Minimal a) : a = 1 := by
  by_contra hne
  have : Nontrivial G := by
    by_contra! ht
    apply hne; ext; exact Subsingleton.elim _ _
  have hp := (Fact.out : p.Prime).one_lt
  have hd := hm (commutator G) (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
    (fun _ hx => characteristic_iff_map_le.mp inferInstance a ⟨_, hx, rfl⟩)
  have hc : ∀ x y : G, ⁅x,y⁆ ∈ center G := fun x y =>
    fixed_normal_central a hG (by omega : p ≠ q) k ha hne hm _ hd (commutator_mem_commutator (mem_top x) (mem_top y))
  have he := exponent_p a hG (by omega : p ≠ q) ho k ha hne hm hc
  let F : Subgroup G := {
    carrier := MulAction.fixedPoints (zpowers a) G
    one_mem' := fun b => map_one (b.val : MulAut G)
    mul_mem' := by intro x y hx hy b; exact (map_mul (b.val : MulAut G) x y).trans (congrArg₂ (· * ·) (hx b) (hy b))
    inv_mem' := by intro x hx b; exact (map_inv (b.val : MulAut G) x).trans (congrArg Inv.inv (hx b)) }
  have hf : center G ≠ ⊤ → center G ≤ F := by
    intro hz x hx b
    have hax := hm (center G) hz (fun _ hy => characteristic_iff_map_le.mp inferInstance a ⟨_,hy,rfl⟩) x hx
    change b.val ∈ MulAction.stabilizer (MulAut G) x
    exact zpowers_le.mpr (show a ∈ MulAction.stabilizer (MulAut G) x from hax) b.property
  have hlt : Nat.card F < Nat.card G := by
    by_contra! h
    have ht : F = ⊤ := eq_of_le_of_card_ge le_top (by rw [card_top]; exact h)
    apply hne; ext x
    exact (show x ∈ F by rw [ht]; trivial) ⟨a, mem_zpowers a⟩
  have hz : IsPGroup q (zpowers a) := IsPGroup.of_card_dvd_pow (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one ha : Nat.card (zpowers a) ∣ q^k)
  have hcon : Nat.card G ≡ Nat.card F [MOD q] := hz.card_modEq_card_fixedPoints G
  have hb := size_bound hG hs hc he F hf
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨m, hm'⟩ := IsPGroup.iff_card.mp (hG.to_subgroup F)
  rw [hn, hm', ← pow_add, Nat.pow_le_pow_iff_right hp] at hb
  rw [hn, hm', Nat.pow_lt_pow_iff_right hp] at hlt
  have hcop := (Nat.coprime_primes (Fact.out : q.Prime) (Fact.out : p.Prime)).mpr (by omega : q ≠ p)
  have hdiv : q ∣ p^(n-m) - 1 := by
    rw [← Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ hp.le)]
    apply Nat.ModEq.cancel_left_of_coprime (hcop.pow_right m)
    rw [mul_one, ← pow_add, Nat.add_sub_of_le hlt.le, ← hn, ← hm']
    exact hcon.symm
  have hdvd : q ∣ (p-1)*(p+1) := by
    rcases (show n-m = 1 ∨ n-m = 2 by omega) with h|h <;> rw [h] at hdiv
    · rw [pow_one] at hdiv; exact dvd_mul_of_dvd_left hdiv _
    · rwa [Nat.sub_mul, one_mul, Nat.mul_add, mul_one, ← Nat.sub_sub, Nat.add_sub_cancel, ← sq]
  rcases (Fact.out : q.Prime).dvd_mul.mp hdvd with h|h <;> have := Nat.le_of_dvd (by omega) h <;> omega

omit [Finite G] [Fact p.Prime] in
lemma Small.sub (hs : Small p G) (H : Subgroup G) : Small p H := by
  intro A hc he
  rw [← card_map_of_injective (K := A) H.subtype_injective]
  apply hs
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩; exact congrArg Subtype.val (hc a ha b hb)
  · rintro _ ⟨a,ha,rfl⟩; exact congrArg Subtype.val (he a ha)

lemma trivial_action {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (a : MulAut G) (hG : IsPGroup p G) (hs : Small p G)
    (hpq : p+1 < q) (ho : Odd p) (k : ℕ) (ha : a ^ (q^k) = 1) : a = 1 := by
  apply no_action a hG hs hpq ho k ha
  intro H hn hstable x hx
  have hlt : Nat.card H < Nat.card G := lt_of_not_ge fun h => hn
    (eq_of_le_of_card_ge le_top (by rw [card_top]; exact h))
  have he : H.map a.toMonoidHom = H := eq_of_le_of_card_ge
    (by rintro _ ⟨y,hy,rfl⟩; exact hstable y hy) (by rw [card_map_of_injective a.injective])
  let b : MulAut H := (a.subgroupMap H).trans (MulEquiv.subgroupCongr he)
  have hb (n : ℕ) (y : H) : ((b^n) y : G) = (a^n) y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ' a, MulAut.mul_apply, MulAut.mul_apply, ← ih]; rfl
  have hb' : b^(q^k) = 1 := by
    ext y
    rw [hb, ha]; rfl
  have h := trivial_action b (hG.to_subgroup H) (hs.sub H) hpq ho k hb'
  exact congrArg Subtype.val (show b ⟨x,hx⟩ = ⟨x,hx⟩ by rw [h]; rfl)
termination_by Nat.card G

def HasComplement (p : ℕ) (G : Type) [Group G] :=
  ∃ K : Subgroup G, K.Normal ∧ ¬ p ∣ Nat.card K ∧ ∃ k : ℕ, K.index = p ^ k

def Least (p : ℕ) (G : Type) := ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≠ p → p+1 < q

lemma normal_case [Group.IsSolvable G] (ho : Odd p) (hl : Least p G) (hs : Small p G)
    (P : Sylow p G) [P.1.Normal] : HasComplement p G := by
  obtain ⟨K, hK⟩ := exists_left_complement'_of_coprime P.card_coprime_index
  have hnd : ¬ p ∣ Nat.card K := hK.index_eq_card ▸ P.not_dvd_index
  refine ⟨K, ?_, hnd, hK.symm.index_eq_card.symm ▸ IsPGroup.iff_card.mp P.isPGroup'⟩
  let f := P.1.normalizerMonoidHom.comp (inclusion (show K ≤ normalizer (P.1 : Set G) from le_normalizer_of_normal))
  have hf : f = 1 := by
    apply MonoidHom.range_eq_bot_iff.mp
    apply card_eq_one.mp
    by_contra hn
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn
    have : Fact q.Prime := ⟨hq⟩
    have hd' := hd.trans (card_range_dvd f)
    have hgt := hl q hq (hd'.trans K.card_subgroup_dvd_card) (by rintro rfl; contradiction)
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' q hd
    have he : (a.val : MulAut P.1) ^ (q^1) = 1 := by
      rw [pow_one, ← ha]; exact congrArg Subtype.val (pow_orderOf_eq_one a)
    have ht := trivial_action a.val P.isPGroup' (hs.sub P.1) hgt ho 1 he
    exact hq.ne_one (ha.symm.trans (orderOf_eq_one_iff.mpr (Subtype.ext ht)))
  have hle : K ≤ centralizer (P.1 : Set G) := by
    intro x hx
    have h : (⟨x,le_normalizer_of_normal (H := P.1) hx⟩ : normalizer (P.1 : Set G)) ∈ P.1.normalizerMonoidHom.ker := by
      change f ⟨x,hx⟩ = 1
      rw [hf]; rfl
    rw [normalizerMonoidHom_ker] at h
    exact h
  exact normalizer_eq_top_iff.mp (top_unique (hK.sup_eq_top ▸
    (show K ⊔ P.1 ≤ normalizer (K : Set G) from sup_le le_normalizer
      ((le_centralizer_iff.mp hle).trans (centralizer_le_normalizer _)))))

lemma assemble (K N : Subgroup G) [K.Normal] (hK : ¬p ∣ Nat.card K)
    (hKN : N ⊔ K = ⊤) (hN : HasComplement p N) : HasComplement p G := by
  obtain ⟨L, hL, hnd, k, hk⟩ := hN
  let B := L.map N.subtype
  let J := B ⊔ K
  have hBN : N ≤ normalizer (B : Set G) := by
    apply (normal_subgroupOf_iff_le_normalizer (map_subtype_le L)).mp
    change (comap N.subtype (map N.subtype L)).Normal
    rwa [comap_map_eq_self_of_injective N.subtype_injective]
  have hJ : J.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [← hKN]
    exact sup_le ((le_inf hBN le_normalizer_of_normal).trans
      (normalizer_inf_normalizer_le_normalizer_sup B K)) (le_sup_right.trans le_normalizer)
  refine ⟨J, hJ, ?_, ?_⟩
  · have hc : Nat.card J = K.relIndex J * Nat.card K := by
      apply Nat.mul_right_cancel (Nat.pos_of_ne_zero J.index_ne_zero_of_finite)
      rw [card_mul_index, mul_right_comm, relIndex_mul_index (show K ≤ J from le_sup_right), index_mul_card]
    rw [hc, show K.relIndex J = K.relIndex B from relIndex_sup_right B K]
    intro hd
    have h := (Fact.out : p.Prime).dvd_mul.mp hd |>.resolve_right hK
    have hd' := h.trans (relIndex_dvd_card K B)
    exact hnd (by simpa only [B, card_map_of_injective N.subtype_injective] using hd')
  · have hNJ : N ⊔ J = ⊤ := top_unique (hKN ▸ (show N ⊔ K ≤ N ⊔ J from sup_le_sup_left le_sup_right _))
    have hd : J.index ∣ p^k := by
      rw [← hk, ← relIndex_top_right, ← hNJ, relIndex_sup_right]
      have h := relIndex_dvd_of_le_left N (show B ≤ J from le_sup_left)
      simpa only [relIndex, subgroupOf, B, comap_map_eq_self_of_injective N.subtype_injective] using h
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
    exact ⟨i,hi⟩

lemma proper_card (H : Subgroup G) (hn : H ≠ ⊤) : Nat.card H < Nat.card G :=
  lt_of_not_ge fun h => hn (eq_of_le_of_card_ge le_top (by rw [card_top]; exact h))

lemma solve {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (ho : Odd p) (hl : Least p G) (hs : Small p G) : HasComplement p G := by
  cases subsingleton_or_nontrivial G with
  | inl h =>
    refine ⟨⊤, inferInstance, ?_, 0, by simp⟩
    rw [card_top, Nat.card_eq_one_iff_unique.mpr ⟨h, inferInstance⟩]
    exact (Fact.out : p.Prime).not_dvd_one
  | inr h =>
    have least_sub (H : Subgroup G) : Least p H := fun q hq hd => hl q hq (hd.trans H.card_subgroup_dvd_card)
    let D := commutator G
    have hlt := proper_card D (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
    obtain ⟨A,hA,hnd,k,hk⟩ := solve ho (least_sub D) (hs.sub D)
    have hcop : (Nat.card A).Coprime A.index := by
      rw [hk]; exact (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnd).pow_left k).symm
    have := characteristic_of_normal_hall A hcop
    let K := A.map D.subtype
    have : K.Normal := inferInstanceAs (A.map (commutator G).subtype).Normal
    let S : Sylow p D := Classical.choice inferInstance
    obtain ⟨P,hP⟩ := S.exists_comap_subtype_eq
    have hD : D ≤ P.1 ⊔ K := by
      have ht : S.1 ⊔ A = ⊤ := by
        apply index_eq_one.mp
        exact Nat.eq_one_of_dvd_coprimes (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr S.not_dvd_index).pow_left k)
          (hk ▸ index_dvd_of_le le_sup_right) (index_dvd_of_le le_sup_left)
      intro x hx
      have hle : S.1 ⊔ A ≤ comap D.subtype (P.1 ⊔ K) := by
        rw [← hP]
        exact sup_le (comap_mono le_sup_left) (map_le_iff_le_comap.mp (show K ≤ P.1 ⊔ K from le_sup_right))
      exact hle (show (⟨x,hx⟩ : D) ∈ S.1 ⊔ A by rw [ht]; trivial)
    have : (P.1 ⊔ K).Normal := normalizer_eq_top_iff.mp (top_unique
      (le_normalizer_iff_commutator_le_right.mpr ((commutator_mono le_top le_top).trans hD)))
    let N := normalizer (P.1 : Set G)
    by_cases hn : N = ⊤
    · have : P.1.Normal := normalizer_eq_top_iff.mp hn
      exact normal_case ho hl hs P
    have hlt' := proper_card N hn
    have ht : N ⊔ K = ⊤ := by
      rw [← sup_of_le_left (show P.1 ≤ N from le_normalizer), sup_assoc]
      exact P.normalizer_sup_eq_top' le_sup_left
    exact assemble K N (by rwa [show Nat.card K = Nat.card A from card_map_of_injective D.subtype_injective]) ht
      (solve ho (least_sub N) (hs.sub N))
termination_by Nat.card G

end LeastPrime

theorem OMA.solution : OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro G _ _ _ ho hsol hr p _
  have hp : p.Prime := Nat.minFac_prime (Finite.one_lt_card (α := G)).ne'
  have : Fact p.Prime := ⟨hp⟩
  have hop : Odd p := ho.of_dvd_nat (Nat.minFac_dvd _)
  refine LeastPrime.solve (G := G) hop ?_ ?_
  · intro q hq hd hne
    have hle : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hd
    obtain ⟨x,hx⟩ := hop
    obtain ⟨y,hy⟩ := ho.of_dvd_nat hd
    omega
  · intro A hc he
    exact lt_of_not_ge fun h => hr ⟨p,A,hp,hc,he,h⟩
