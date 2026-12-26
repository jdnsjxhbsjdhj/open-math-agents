import OMAReductions.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Odd order: non-nilpotent sigma Hall subgroup yields a normal Sylow subgroup (Theorem 15.2(c))

We reduce `H3` (existence of a nontrivial normal nilpotent Hall subgroup of `M` when `N = M_sigma`
is not nilpotent) to three clean statements following Bender and Glauberman,
*Local Analysis for the Odd Order Theorem*:

* `H1`: `N <= commutator M` (transfer / fusion control, Theorem 10.2).
* `H2`: Prime-order coprime action on a finite odd-order solvable group: if `x` of prime order
  fixes no nontrivial element of `F(N)`, then `[N, x] <= F(N)` (Theorem 3.8).
* `H3`: Type P1 complement: if `N = M_sigma` is not nilpotent, then `M = N ⋊ K` for a nontrivial
  complement `K` acting semiprimely on `N` with `|C_N(K)|` prime (Sections 11 to 14).

Proved here: the complete Theorem 15.2(c) deduction from `H1`, `H2`, `H3`:
1. `[N, K] = N` from `N <= commutator M`.
2. `C_N(K) <= F(N)` from `H2` and coprime lifting, hence `C_N(K) <= Q := O_q(N)`.
3. `N / Q` is nilpotent by a second application of `H2` and coprime lifting.
4. `Q` is a nontrivial normal Sylow `q`-subgroup of `M`, hence a normal nilpotent Hall subgroup.

Credit: @bigdegenenergy
-/

-- Credit: @bigdegenenergy

open Subgroup
open scoped commutatorElement

namespace OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

private lemma my_relIndex_mul_card {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) :
    H.relIndex K * Nat.card H = Nat.card K := by
  have h1 := (H.subgroupOf K).index_mul_card
  have h2 : Nat.card (H.subgroupOf K) = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv
  rwa [h2] at h1

private lemma card_compl_eq_index {M : Type*} [Group M] [Finite M] {N K : Subgroup M}
    [hN : N.Normal] (hsup : N ⊔ K = ⊤) (hinf : N ⊓ K = ⊥) : Nat.card K = N.index := by
  let f : K →* M ⧸ N := (QuotientGroup.mk' N).comp K.subtype
  have hfinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro k hk
    have hkN : (k : M) ∈ N := (QuotientGroup.eq_one_iff k.1).mp hk
    exact mem_bot.mpr (Subtype.ext (mem_bot.mp (hinf ▸ ⟨hkN, k.2⟩)))
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective N y
    have hm : m ∈ N ⊔ K := hsup ▸ mem_top m
    rw [Subgroup.mem_sup_of_normal_left] at hm
    obtain ⟨n, hn, k, hk, rfl⟩ := hm
    refine ⟨⟨k, hk⟩, ?_⟩
    change QuotientGroup.mk' N k = QuotientGroup.mk' N (n * k)
    have hn1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [map_mul, hn1, one_mul]
  rw [N.index_eq_card]
  exact Nat.card_congr (Equiv.ofBijective f ⟨hfinj, hfsurj⟩)

private lemma isNilpotent_of_surjective {G H : Type*} [Group G] [Group H] [Group.IsNilpotent G]
    (f : G →* H) (hf : Function.Surjective f) : Group.IsNilpotent H := by
  have h1 : Group.IsNilpotent (G ⧸ f.ker) := inferInstance
  exact Group.nilpotent_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf)

private lemma eq_of_le_of_card_ge {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hle : H ≤ K) (hcard : Nat.card K ≤ Nat.card H) : H = K := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype H := Fintype.ofFinite H
  have : Fintype K := Fintype.ofFinite K
  have hsub : (H : Set G).toFinset ⊆ (K : Set G).toFinset := by
    intro x hx
    simp only [Set.mem_toFinset, SetLike.mem_coe] at hx ⊢
    exact hle hx
  have hcle : (K : Set G).toFinset.card ≤ (H : Set G).toFinset.card := by
    rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hcard
  have heq := Finset.eq_of_subset_of_card_le hsub hcle
  ext x
  have := Finset.ext_iff.mp heq x
  simpa only [Set.mem_toFinset, SetLike.mem_coe] using this

/-- An automorphism of prime order `r` fixing a coset of an invariant subgroup of order prime to `r`
fixes an element of the coset. -/
private lemma coprime_lift {X : Type*} [Group X] [Finite X] (c : MulAut X) {r : ℕ} (hr : r.Prime)
    (hc : c ^ r = 1) (N : Subgroup X) (hN : ∀ n ∈ N, c n ∈ N) (hrN : ¬ r ∣ Nat.card N) (x : X)
    (hx : x⁻¹ * c x ∈ N) : ∃ n ∈ N, c (x * n) = x * n := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : Fintype N := Fintype.ofFinite _
  let f : Function.End N := fun n => ⟨x⁻¹ * c x * c n, mul_mem hx (hN n n.2)⟩
  have hf : ∀ k : ℕ, ∀ n : N, (((f ^ k) n : N) : X) = x⁻¹ * (c ^ k) (x * n) := by
    intro k
    induction k with
    | zero =>
      intro n
      have h0 : (f ^ 0) n = n := rfl
      rw [h0]; simp
    | succ k ih =>
      intro n
      have h1 : (f ^ (k + 1)) n = f ((f ^ k) n) := by rw [pow_succ']; rfl
      rw [h1]
      change x⁻¹ * c x * c (((f ^ k) n : N) : X) = _
      rw [ih, pow_succ', MulAut.mul_apply, map_mul c x⁻¹, map_inv]; group
  have h1 : f ^ r ^ 1 = 1 := by
    rw [pow_one]
    funext n
    apply Subtype.ext
    have h0 : (1 : Function.End N) n = n := rfl
    rw [hf, hc, h0]; simp
  have h2 := Equiv.Perm.card_fixedPoints_modEq h1
  by_contra hcon
  push Not at hcon
  have h3 : Fintype.card f.fixedPoints = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun n => hcon n.1 n.1.2 ?_⟩
    have h4 : f n.1 = n.1 := n.2
    have h5 : x⁻¹ * c x * c (n.1 : X) = (n.1 : X) := congrArg Subtype.val h4
    rw [map_mul]
    nth_rw 2 [← h5]; group
  rw [h3] at h2
  exact hrN (Nat.card_eq_fintype_card (α := N) ▸ Nat.modEq_zero_iff_dvd.mp h2)

/-- Largest normal `p`-subgroup `O_p(G)`. -/
private def pCore (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  sSup { H : Subgroup G | H.Normal ∧ IsPGroup p H }

private lemma pCore_normal (G : Type*) [Group G] (p : ℕ) : (pCore G p).Normal :=
  Subgroup.sSup_normal _ (fun _ h => h.1)

private lemma pCore_isPGroup (G : Type*) [Group G] (p : ℕ) : IsPGroup p (pCore G p) :=
  Sylow.sSup_of_normal _ (fun _ h => h.2) (fun _ h => h.1)

private lemma le_pCore {G : Type*} [Group G] {p : ℕ} {H : Subgroup G}
    (hN : H.Normal) (hP : IsPGroup p H) : H ≤ pCore G p :=
  le_sSup ⟨hN, hP⟩

private lemma pCore_characteristic (G : Type*) [Group G] (p : ℕ) : (pCore G p).Characteristic := by
  rw [characteristic_iff_map_le]
  intro e
  have hN : ((pCore G p).map e.toMonoidHom).Normal := by
    have := pCore_normal G p
    exact Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
  have hP : IsPGroup p ((pCore G p).map e.toMonoidHom) := (pCore_isPGroup G p).map e.toMonoidHom
  exact le_pCore hN hP

private lemma normal_map_of_characteristic {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (K : Subgroup N) [hK : K.Characteristic] :
    (K.map N.subtype).Normal := by
  constructor
  intro x hx g
  obtain ⟨y, hy, rfl⟩ := hx
  let e : MulAut N := MulAut.conjNormal g
  have hmem : e y ∈ K := by
    have hmap := Subgroup.characteristic_iff_map_eq.mp hK e
    rw [← hmap]
    exact Subgroup.mem_map_of_mem e.toMonoidHom hy
  exact ⟨e y, hmem, MulAut.conjNormal_apply g y⟩

/-- Two normal subgroups with trivial intersection commute elementwise and their sup is nilpotent
if both are nilpotent. -/
private lemma sup_nilpotent_of_disjoint_normal {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [hA : A.Normal] [hB : B.Normal]
    (hdisj : A ⊓ B = ⊥) (hAnil : Group.IsNilpotent A) (hBnil : Group.IsNilpotent B) :
    Group.IsNilpotent (A ⊔ B : Subgroup G) ∧ Nat.card (A ⊔ B : Subgroup G) = Nat.card A * Nat.card B := by
  have hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
    intro a ha b hb
    have h1 : a * b * a⁻¹ * b⁻¹ ∈ A := by
      have : a * (b * a⁻¹ * b⁻¹) ∈ A := A.mul_mem ha (hA.conj_mem a⁻¹ (A.inv_mem ha) b)
      simpa [mul_assoc] using this
    have h2 : a * b * a⁻¹ * b⁻¹ ∈ B := by
      have : (a * b * a⁻¹) * b⁻¹ ∈ B := B.mul_mem (hB.conj_mem b hb a) (B.inv_mem hb)
      simpa [mul_assoc] using this
    have h3 : a * b * a⁻¹ * b⁻¹ = 1 := mem_bot.mp (hdisj ▸ ⟨h1, h2⟩)
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [h3]
      _ = b * a := one_mul _
  let φ : A × B →* (A ⊔ B : Subgroup G) :=
    { toFun := fun p => ⟨(p.1 : G) * p.2, mul_mem ((le_sup_left : A ≤ A ⊔ B) p.1.2)
        ((le_sup_right : B ≤ A ⊔ B) p.2.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun p q => Subtype.ext (by
        have hc := hcomm q.1.1 q.1.2 p.2.1 p.2.2
        change (p.1 : G) * q.1 * ((p.2 : G) * q.2) = (p.1 : G) * p.2 * ((q.1 : G) * q.2)
        calc (p.1 : G) * q.1 * ((p.2 : G) * q.2) = (p.1 : G) * (q.1 * p.2) * q.2 := by group
          _ = (p.1 : G) * (p.2 * q.1) * q.2 := by rw [hc]
          _ = (p.1 : G) * p.2 * ((q.1 : G) * q.2) := by group) }
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have h1 : (p.1 : G) * p.2 = (q.1 : G) * q.2 := congrArg Subtype.val hpq
    have h2 : (q.1 : G)⁻¹ * p.1 = (q.2 : G) * (p.2 : G)⁻¹ := by
      calc (q.1 : G)⁻¹ * p.1 = (q.1 : G)⁻¹ * ((p.1 : G) * p.2) * (p.2 : G)⁻¹ := by group
        _ = (q.1 : G)⁻¹ * ((q.1 : G) * q.2) * (p.2 : G)⁻¹ := by rw [h1]
        _ = (q.2 : G) * (p.2 : G)⁻¹ := by group
    have hA' : (q.1 : G)⁻¹ * p.1 ∈ A := A.mul_mem (A.inv_mem q.1.2) p.1.2
    have hB' : (q.1 : G)⁻¹ * p.1 ∈ B := h2 ▸ B.mul_mem q.2.2 (B.inv_mem p.2.2)
    have hbot : (q.1 : G)⁻¹ * p.1 = 1 := mem_bot.mp (hdisj ▸ ⟨hA', hB'⟩)
    have hp1 : p.1 = q.1 := Subtype.ext (eq_of_inv_mul_eq_one hbot).symm
    have hp2 : p.2 = q.2 := Subtype.ext (eq_of_mul_inv_eq_one (h2.symm.trans hbot)).symm
    exact Prod.ext hp1 hp2
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    rw [Subgroup.mem_sup_of_normal_left] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
  refine ⟨isNilpotent_of_surjective φ hφ_surj, ?_⟩
  have heq := Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
  rw [Nat.card_prod] at heq
  exact heq.symm

/-- Existence and properties of the Fitting subgroup of a finite group `N`. -/
private lemma exists_fitting_max (N : Type*) [Group N] [Finite N] :
    ∃ F : Subgroup N, F.Characteristic ∧ Group.IsNilpotent F ∧
      (∀ L : Subgroup N, L.Normal → Group.IsNilpotent L → L ≤ F) ∧
      ∀ (q : ℕ), q.Prime → (pCore N q ≤ F ∧ ¬ q ∣ (pCore N q).relIndex F) := by
  classical
  have hstep : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      let Fs : Subgroup N := ⨆ p ∈ s, pCore N p
      Fs.Normal ∧ Group.IsNilpotent Fs ∧
        ∀ r : ℕ, r.Prime → r ∉ s → ¬ r ∣ Nat.card Fs := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have hbot : (⨆ p ∈ (∅ : Finset ℕ), pCore N p) = ⊥ := by simp
      dsimp only
      rw [hbot]
      refine ⟨inferInstance, inferInstance, fun r hr _ => ?_⟩
      rw [card_bot]
      exact hr.not_dvd_one
    | @insert p s hps ih =>
      intro hall
      have hp : p.Prime := hall p (Finset.mem_insert_self p s)
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨hsnorm, hsnil, hscard⟩ := ih (fun q hq => hall q (Finset.mem_insert_of_mem hq))
      have hEq : (⨆ q ∈ insert p s, pCore N q) = pCore N p ⊔ ⨆ q ∈ s, pCore N q := by
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun q hq => ?_
          rcases Finset.mem_insert.mp hq with rfl | hqs
          · exact le_sup_left
          · exact (le_iSup₂ (f := fun q _ => pCore N q) q hqs).trans le_sup_right
        · refine sup_le (le_iSup₂ (f := fun q _ => pCore N q) p (Finset.mem_insert_self p s)) ?_
          exact iSup₂_le fun q hq =>
            le_iSup₂ (f := fun q _ => pCore N q) q (Finset.mem_insert_of_mem hq)
      dsimp only
      rw [hEq]
      have : (pCore N p).Normal := pCore_normal N p
      have : (⨆ q ∈ s, pCore N q).Normal := hsnorm
      have hPnil : Group.IsNilpotent (pCore N p) := (pCore_isPGroup N p).isNilpotent
      have hcop : (Nat.card (pCore N p)).Coprime (Nat.card (⨆ q ∈ s, pCore N q : Subgroup N)) := by
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (pCore_isPGroup N p)
        rw [hk]
        exact (hp.coprime_pow_of_not_dvd (hscard p hp hps)).symm
      have hdisj : pCore N p ⊓ (⨆ q ∈ s, pCore N q) = ⊥ :=
        (disjoint_of_coprime_natCard hcop).eq_bot
      obtain ⟨hnil, hcard⟩ := sup_nilpotent_of_disjoint_normal hdisj hPnil hsnil
      refine ⟨inferInstance, hnil, fun r hr hrins => ?_⟩
      rw [hcard]
      intro hdvd
      rcases hr.dvd_mul.mp hdvd with h1 | h2
      · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (pCore_isPGroup N p)
        rw [hk] at h1
        have hrp := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)
        exact hrins (hrp ▸ Finset.mem_insert_self p s)
      · exact hscard r hr (fun h => hrins (Finset.mem_insert_of_mem h)) h2
  let s : Finset ℕ := (Nat.card N).primeFactors
  have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  obtain ⟨hFnorm, hFnil, hFnodvd⟩ := hstep s hs_prime
  let F : Subgroup N := ⨆ p ∈ s, pCore N p
  have hFmax : ∀ L : Subgroup N, L.Normal → Group.IsNilpotent L → L ≤ F := by
    intro L hLnorm hLnil
    have hLsylow : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p L),
        (P : Subgroup L).map L.subtype ≤ pCore N p := by
      intro p hp P
      have hPnorm_all : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p L), (P : Subgroup L).Normal :=
        ((Group.isNilpotent_of_finite_tfae (G := L)).out 0 3).mp hLnil
      have hPnormL : (P : Subgroup L).Normal := hPnorm_all p P
      have hPcharL : (P : Subgroup L).Characteristic := P.characteristic_of_normal hPnormL
      have := hLnorm
      have := hPcharL
      have hPN : ((P : Subgroup L).map L.subtype).Normal := normal_map_of_characteristic L P
      have hPp : IsPGroup p ((P : Subgroup L).map L.subtype) := P.isPGroup'.map L.subtype
      exact le_pCore hPN hPp
    -- Every Sylow p-subgroup of L lies in F.subgroupOf L, hence F.subgroupOf L = ⊤!
    have hFL : F.subgroupOf L = ⊤ := by
      rw [← index_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p L))
      have hpN : p ∣ Nat.card N :=
        hpd.trans ((index_dvd_card _).trans (card_subgroup_dvd_card L))
      have hps : p ∈ s := Nat.mem_primeFactors.mpr ⟨hp, hpN, Nat.card_pos.ne'⟩
      have hPF : (P : Subgroup L) ≤ F.subgroupOf L := by
        intro x hx
        change (x : N) ∈ F
        exact le_iSup₂ (f := fun p _ => pCore N p) p hps
          (hLsylow p P ⟨x, hx, rfl⟩)
      exact P.not_dvd_index (hpd.trans (index_dvd_of_le hPF))
    intro x hx
    have : (⟨x, hx⟩ : L) ∈ F.subgroupOf L := hFL ▸ mem_top _
    exact this
  have hFchar : F.Characteristic := by
    rw [characteristic_iff_map_le]
    intro e
    have := hFnorm
    have hnorm : (F.map e.toMonoidHom).Normal := Subgroup.Normal.map hFnorm e.toMonoidHom e.surjective
    have hnil : Group.IsNilpotent (F.map e.toMonoidHom) :=
      isNilpotent_of_surjective (e.toMonoidHom.subgroupMap F) (by
        rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    exact hFmax _ hnorm hnil
  refine ⟨F, hFchar, hFnil, hFmax, ?_⟩
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  have hle : pCore N q ≤ F := hFmax (pCore N q) (pCore_normal N q) (pCore_isPGroup N q).isNilpotent
  refine ⟨hle, ?_⟩
  -- Split s into {q} and s.erase q
  let s' := s.erase q
  have hs'_prime : ∀ p ∈ s', p.Prime := fun p hp => hs_prime p (Finset.mem_of_mem_erase hp)
  obtain ⟨hs'norm, hs'nil, hs'card⟩ := hstep s' hs'_prime
  let F' : Subgroup N := ⨆ p ∈ s', pCore N p
  have hF_eq : F ≤ pCore N q ⊔ F' := by
    refine iSup₂_le fun p hp => ?_
    by_cases hpq : p = q
    · rw [hpq]; exact le_sup_left
    · exact le_trans (le_iSup₂ (f := fun p _ => pCore N p) p (Finset.mem_erase.mpr ⟨hpq, hp⟩)) le_sup_right
  have : (pCore N q).Normal := pCore_normal N q
  have : F'.Normal := hs'norm
  have hcop : (Nat.card (pCore N q)).Coprime (Nat.card F') := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (pCore_isPGroup N q)
    rw [hk]
    exact (hq.coprime_pow_of_not_dvd (hs'card q hq (Finset.notMem_erase q s))).symm
  have hdisj : pCore N q ⊓ F' = ⊥ := (disjoint_of_coprime_natCard hcop).eq_bot
  obtain ⟨_, hcard_sup⟩ := sup_nilpotent_of_disjoint_normal hdisj
    (pCore_isPGroup N q).isNilpotent hs'nil
  have hF_le_sup : pCore N q ⊔ F' ≤ F := sup_le hle (iSup₂_le fun p hp =>
    le_iSup₂ (f := fun p _ => pCore N p) p (Finset.mem_of_mem_erase hp))
  have hFeq : F = pCore N q ⊔ F' := le_antisymm hF_eq hF_le_sup
  have hmul : Nat.card (pCore N q) * (pCore N q).relIndex F = Nat.card (pCore N q) * Nat.card F' := by
    rw [mul_comm, my_relIndex_mul_card hle, hFeq, hcard_sup]
  have hrel : (pCore N q).relIndex F = Nat.card F' :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
  rw [hrel]
  exact hs'card q hq (Finset.notMem_erase q s)

/-- Step A: `[N, K] = N` when `N` is a normal Hall subgroup of solvable `M = N ⋊ K` with `N <= M'`. -/
private lemma commutator_eq_self {M : Type*} [Group M] [Finite M] [Group.IsSolvable M]
    {N K : Subgroup M} [hNnorm : N.Normal] (hNcop : (Nat.card N).Coprime N.index)
    (hNKsup : N ⊔ K = ⊤) (hNKinf : N ⊓ K = ⊥) (hNcomm : N ≤ commutator M) :
    ⁅N, K⁆ = N := by
  let L : Subgroup M := ⁅N, K⁆
  have hLN : L ≤ N := by
    rw [Subgroup.commutator_le]
    intro n hn k _
    change n * k * n⁻¹ * k⁻¹ ∈ N
    have h1 : k * n⁻¹ * k⁻¹ ∈ N := hNnorm.conj_mem n⁻¹ (N.inv_mem hn) k
    have h2 : n * (k * n⁻¹ * k⁻¹) ∈ N := N.mul_mem hn h1
    simpa [mul_assoc] using h2
  have hLnorm : L.Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff, ← hNKsup]
    refine sup_le ?_ ?_
    · intro a ha
      rw [mem_normalizer_iff_map_conj_eq]
      refine eq_of_le_of_card_ge ?_ (by rw [card_map_of_injective (MulAut.conj a).injective])
      rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
      intro n hn k hk
      change a * ⁅n, k⁆ * a⁻¹ ∈ L
      have heq : a * ⁅n, k⁆ * a⁻¹ = ⁅a * n, k⁆ * ⁅a, k⁆⁻¹ := by
        simp only [commutatorElement_def]; group
      rw [heq]
      exact L.mul_mem (Subgroup.commutator_mem_commutator (N.mul_mem ha hn) hk)
        (L.inv_mem (Subgroup.commutator_mem_commutator ha hk))
    · intro b hb
      rw [mem_normalizer_iff_map_conj_eq]
      refine eq_of_le_of_card_ge ?_ (by rw [card_map_of_injective (MulAut.conj b).injective])
      rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
      intro n hn k hk
      change b * ⁅n, k⁆ * b⁻¹ ∈ L
      have heq : b * ⁅n, k⁆ * b⁻¹ = ⁅b * n * b⁻¹, b * k * b⁻¹⁆ := by
        simp only [commutatorElement_def]; group
      rw [heq]
      exact Subgroup.commutator_mem_commutator (hNnorm.conj_mem n hn b)
        (K.mul_mem (K.mul_mem hb hk) (K.inv_mem hb))
  have := hLnorm
  let π := QuotientGroup.mk' L
  have hπsurj : Function.Surjective π := QuotientGroup.mk'_surjective L
  let Nbar : Subgroup (M ⧸ L) := N.map π
  let Kbar : Subgroup (M ⧸ L) := K.map π
  have hNKbar_sup : Nbar ⊔ Kbar = ⊤ := by
    rw [← Subgroup.map_sup, hNKsup, Subgroup.map_top_of_surjective π hπsurj]
  have hKcard : Nat.card K = N.index := card_compl_eq_index hNKsup hNKinf
  have hcop_NK : (Nat.card N).Coprime (Nat.card K) := hKcard ▸ hNcop
  have hcop_bar : (Nat.card Nbar).Coprime (Nat.card Kbar) :=
    hcop_NK.coprime_dvd_left (N.card_map_dvd π) |>.coprime_dvd_right (K.card_map_dvd π)
  have hNKbar_inf : Nbar ⊓ Kbar = ⊥ := (disjoint_of_coprime_natCard hcop_bar).eq_bot
  have hcomm_bar : ∀ x ∈ Nbar, ∀ y ∈ Kbar, x * y = y * x := by
    rintro _ ⟨n, hn, rfl⟩ _ ⟨k, hk, rfl⟩
    have h1 : π (⁅n, k⁆) = 1 := (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.commutator_mem_commutator hn hk)
    simp only [commutatorElement_def, map_mul, map_inv] at h1
    calc π n * π k = (π n * π k * (π n)⁻¹ * (π k)⁻¹) * (π k * π n) := by group
      _ = 1 * (π k * π n) := by rw [h1]
      _ = π k * π n := one_mul _
  have hKbar_norm : Kbar.Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff, ← hNKbar_sup]
    refine sup_le ?_ le_normalizer
    intro x hx
    rw [mem_normalizer_iff]
    intro y
    constructor
    · intro hy
      have hc := hcomm_bar x hx y hy
      have : x * y * x⁻¹ = y := by rw [hc]; group
      rwa [this]
    · intro hy
      have hxy : x⁻¹ * (x * y * x⁻¹) * x = y := by group
      have hc := hcomm_bar x hx (x * y * x⁻¹) hy
      have : x * y * x⁻¹ = y := by
        calc x * y * x⁻¹ = x⁻¹ * (x * (x * y * x⁻¹)) := by group
          _ = x⁻¹ * ((x * y * x⁻¹) * x) := by rw [hc]
          _ = y := by group
      rwa [← this]
  have := hKbar_norm
  let Q := (M ⧸ L) ⧸ Kbar
  let ψ : M →* Abelianization Q :=
    (Abelianization.of (G := Q)).comp ((QuotientGroup.mk' Kbar).comp π)
  have hN_ker : N ≤ ψ.ker := by
    refine hNcomm.trans ?_
    change ⁅(⊤ : Subgroup M), ⊤⁆ ≤ ψ.ker
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker]
    simp [commutatorElement_def, map_mul, map_inv]
  -- Every element of Q comes from Nbar, hence from N, so Abelianization.of is trivial on Q!
  have hQ_ab : ∀ q : Q, Abelianization.of q = 1 := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective Kbar q
    have hy : y ∈ Nbar ⊔ Kbar := hNKbar_sup ▸ mem_top y
    rw [Subgroup.mem_sup_of_normal_right] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨n, hn, rfl⟩ := ha
    have hbk : QuotientGroup.mk' Kbar b = 1 := (QuotientGroup.eq_one_iff b).mpr hb
    have h1 : QuotientGroup.mk' Kbar (π n * b) = QuotientGroup.mk' Kbar (π n) := by
      rw [map_mul, hbk, mul_one]
    rw [h1]
    exact hN_ker hn
  have hQ_comm : commutator Q = ⊤ := by
    rw [eq_top_iff]
    intro q _
    have h1 : Abelianization.of q = 1 := hQ_ab q
    exact (QuotientGroup.eq_one_iff q).mp h1
  have hQ_bot : (⊤ : Subgroup Q) = ⊥ := by
    by_contra hne
    have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hne
    rw [← _root_.commutator_def, hQ_comm] at hlt
    exact lt_irrefl ⊤ hlt
  have hKbar_top : Kbar = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have h1 : QuotientGroup.mk' Kbar y = 1 := by
      have : QuotientGroup.mk' Kbar y ∈ (⊥ : Subgroup Q) := hQ_bot ▸ mem_top _
      exact mem_bot.mp this
    exact (QuotientGroup.eq_one_iff y).mp h1
  have hNbar_bot : Nbar = ⊥ := by
    rw [← inf_top_eq Nbar, ← hKbar_top, hNKbar_inf]
  refine le_antisymm hLN ?_
  intro n hn
  have h1 : π n = 1 := mem_bot.mp (hNbar_bot ▸ mem_map_of_mem π hn)
  exact (QuotientGroup.eq_one_iff n).mp h1

/-- **Transfer containment (Theorem 10.2).** The normal sigma-Hall subgroup `N` of a maximal
subgroup `M` lies in the commutator subgroup of `M`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], (Odd (Nat.card S) ∧
    (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) ∧
    (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
      (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) ∧
    (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) ∧
    (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)) →
    ∀ M : Subgroup S, IsCoatom M → ∀ N : Subgroup M,
      (N.Normal ∧ (Nat.card N).Coprime N.index ∧
        ∀ p : ℕ, p.Prime → (p ∣ Nat.card N ↔ p ∣ Nat.card M ∧ ∃ P : Sylow p M,
          normalizer (((P : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M)) →
      N ≤ commutator M

/-- **Bender-Glauberman Theorem 3.8 (prime-order case).** If an element `x` of prime order acts
coprimely on a normal subgroup `N` of a finite solvable group `G` of odd order, and `x` fixes no
nontrivial element of the Fitting subgroup `F` of `N`, then `[N, x] <= F`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G →
    ∀ (N F : Subgroup G), N.Normal → F ≤ N → F.Normal → Group.IsNilpotent F →
    (∀ L : Subgroup G, L ≤ N → (L.subgroupOf N).Normal → Group.IsNilpotent L → L ≤ F) →
    ∀ (x : G), (orderOf x).Prime → ¬ orderOf x ∣ Nat.card N →
    (∀ y ∈ F, x * y = y * x → y = 1) →
    ∀ n ∈ N, x * n * x⁻¹ * n⁻¹ ∈ F

/-- **Type P1 complement (Sections 11 to 14).** If the normal sigma-Hall subgroup `N` of a maximal
subgroup `M` is not nilpotent, then `M` splits over `N` with a nontrivial complement `K` acting
semiprimely on `N` whose centralizer in `N` has prime order. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], (Odd (Nat.card S) ∧
    (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) ∧
    (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
      (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) ∧
    (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) ∧
    (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)) →
    ∀ M : Subgroup S, IsCoatom M → ∀ N : Subgroup M,
      (N.Normal ∧ (Nat.card N).Coprime N.index ∧
        ∀ p : ℕ, p.Prime → (p ∣ Nat.card N ↔ p ∣ Nat.card M ∧ ∃ P : Sylow p M,
          normalizer (((P : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M)) →
      N ≠ ⊥ → ¬ Group.IsNilpotent N →
      ∃ K : Subgroup M, N ⊔ K = ⊤ ∧ N ⊓ K = ⊥ ∧ K ≠ ⊥ ∧
        (∀ k ∈ K, k ≠ 1 → N ⊓ centralizer {k} = N ⊓ centralizer (K : Set M)) ∧
        (Nat.card (N ⊓ centralizer (K : Set M) : Subgroup M)).Prime

theorem main : H1 → H2 → H3 →
    OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 S _ _ _ hS M hM N hN hNne hNnotnil
  have hodd : Odd (Nat.card S) := hS.1
  have hsol : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K := hS.2.1
  have hMsol : Group.IsSolvable M := hsol M hM.ne_top
  have hModd : Odd (Nat.card M) := hodd.of_dvd_nat (card_subgroup_dvd_card M)
  have hNnorm : N.Normal := hN.1
  have hNcop : (Nat.card N).Coprime N.index := hN.2.1
  have := hNnorm
  have hNcomm : N ≤ commutator M := h1 S hS M hM N hN
  obtain ⟨K, hNKsup, hNKinf, hKne, hKsemi, hKsprime⟩ := h3 S hS M hM N hN hNne hNnotnil
  let Ks : Subgroup M := N ⊓ centralizer (K : Set M)
  let q : ℕ := Nat.card Ks
  have hq : q.Prime := hKsprime
  have : Fact q.Prime := ⟨hq⟩
  -- Coprimality of |N| and |K|
  have hKcard : Nat.card K = N.index := card_compl_eq_index hNKsup hNKinf
  have hcopNK : (Nat.card N).Coprime (Nat.card K) := hKcard ▸ hNcop
  -- Step A: [N, K] = N
  have hcommNK : ⁅N, K⁆ = N := commutator_eq_self hNcop hNKsup hNKinf hNcomm
  -- Pick k ∈ K of prime order r
  have hKgt1 : 1 < Nat.card K := by
    by_contra hle
    have hpos : 0 < Nat.card K := Nat.card_pos
    have hcard1 : Nat.card K = 1 := by omega
    exact hKne (card_eq_one.mp hcard1)
  obtain ⟨r, hr, hrK⟩ := Nat.exists_prime_and_dvd hKgt1.ne'
  have : Fact r.Prime := ⟨hr⟩
  have : Fintype K := Fintype.ofFinite K
  have hrK' : r ∣ Fintype.card K := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨k0, hk0⟩ := exists_prime_orderOf_dvd_card r hrK'
  let k : M := k0.1
  have hkK : k ∈ K := k0.2
  have hkord : orderOf k = r := by simpa [k] using hk0
  have hk1 : k ≠ 1 := fun h => hr.ne_one (by rw [← hkord, h, orderOf_one])
  have hrN : ¬ r ∣ Nat.card N := fun h =>
    hr.one_lt.ne' (Nat.dvd_one.mp (hcopNK ▸ Nat.dvd_gcd h hrK))
  -- Fitting subgroup F of N (embedded in M) and Q = O_q(N) (embedded in M)
  obtain ⟨F0, hF0char, hF0nil, hF0max, hF0pCore⟩ := exists_fitting_max N
  have := hF0char
  let F : Subgroup M := F0.map N.subtype
  have hFN : F ≤ N := map_subtype_le F0
  have hFnorm : F.Normal := normal_map_of_characteristic N F0
  have := hFnorm
  have hFnil : Group.IsNilpotent F :=
    (Group.isNilpotent_congr (F0.equivMapOfInjective N.subtype N.subtype_injective)).mp hF0nil
  have hFmax : ∀ L : Subgroup M, L ≤ N → (L.subgroupOf N).Normal → Group.IsNilpotent L → L ≤ F := by
    intro L hLN hLnorm hLnil
    have hLnil' : Group.IsNilpotent (L.subgroupOf N) :=
      (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hLN).symm).mp hLnil
    have hle := hF0max (L.subgroupOf N) hLnorm hLnil'
    intro x hx
    exact ⟨⟨x, hLN hx⟩, hle hx, rfl⟩
  -- Step B: Ks <= F
  have hKsF : Ks ≤ F := by
    have hne : Ks ⊓ F ≠ ⊥ := by
      intro hbot
      have hfixF : ∀ y ∈ F, k * y = y * k → y = 1 := by
        intro y hyF hky
        have hyKs : y ∈ Ks := by
          change y ∈ N ⊓ centralizer (K : Set M)
          rw [← hKsemi k hkK hk1]
          exact ⟨hFN hyF, mem_centralizer_singleton_iff.mpr hky.symm⟩
        exact mem_bot.mp (hbot ▸ ⟨hyKs, hyF⟩)
      have hcomm_k : ∀ n ∈ N, k * n * k⁻¹ * n⁻¹ ∈ F :=
        h2 M hModd hMsol N F hNnorm hFN hFnorm hFnil hFmax k (hkord ▸ hr) (hkord ▸ hrN) hfixF
      -- Lift via coprime action of k on N mod F to get [N, K] <= F!
      let c : MulAut N := MulAut.conjNormal k
      have hcr : c ^ r = 1 := by
        apply MulEquiv.ext
        rintro ⟨n, hn⟩
        apply Subtype.ext
        have hpow : ∀ m : ℕ, ((c ^ m) ⟨n, hn⟩ : M) = k ^ m * n * (k ^ m)⁻¹ := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', MulAut.mul_apply]
            change k * ((c ^ m) ⟨n, hn⟩ : M) * k⁻¹ = _
            rw [ih, pow_succ']; group
        change ((c ^ r) ⟨n, hn⟩ : M) = n
        rw [hpow r, ← hkord, pow_orderOf_eq_one]; simp
      have hFsub_inv : ∀ x ∈ F0, c x ∈ F0 := by
        intro x hx
        have h1 : k * (x : M) * k⁻¹ ∈ F := hFnorm.conj_mem x.1 ⟨x, hx, rfl⟩ k
        obtain ⟨y, hy, hyx⟩ := h1
        have : c x = y := Subtype.ext hyx.symm
        exact this ▸ hy
      have hrF0 : ¬ r ∣ Nat.card F0 := fun h => hrN (h.trans (card_subgroup_dvd_card F0))
      have hNKF : ⁅N, K⁆ ≤ F := by
        rw [Subgroup.commutator_le]
        intro n hn g hg
        have hx : (⟨n, hn⟩ : N)⁻¹ * c ⟨n, hn⟩ ∈ F0 := by
          have h1 : n⁻¹ * (k * n * k⁻¹) ∈ F := by
            have h2 := hFnorm.conj_mem' (k * n * k⁻¹ * n⁻¹) (hcomm_k n hn) n
            have heq : n⁻¹ * (k * n * k⁻¹ * n⁻¹) * n = n⁻¹ * (k * n * k⁻¹) := by group
            rwa [heq] at h2
          obtain ⟨y, hy, hyx⟩ := h1
          have : (⟨n, hn⟩ : N)⁻¹ * c ⟨n, hn⟩ = y := Subtype.ext hyx.symm
          exact this ▸ hy
        obtain ⟨f, hfF0, hfix⟩ := coprime_lift c hr hcr F0 hFsub_inv hrF0 ⟨n, hn⟩ hx
        have hfix' : k * (n * f.1) * k⁻¹ = n * f.1 := congrArg Subtype.val hfix
        have hnf_Ks : n * f.1 ∈ Ks := by
          change n * f.1 ∈ N ⊓ centralizer (K : Set M)
          rw [← hKsemi k hkK hk1]
          exact ⟨N.mul_mem hn f.2, mem_centralizer_singleton_iff.mpr
            (mul_inv_eq_iff_eq_mul.mp hfix').symm⟩
        have hgnf : g * (n * f.1) * g⁻¹ = n * f.1 := by
          have := mem_centralizer_iff.mp hnf_Ks.2 g hg
          calc g * (n * f.1) * g⁻¹ = (n * f.1) * g * g⁻¹ := by rw [this]
            _ = n * f.1 := by group
        have hfF : (f : M) ∈ F := ⟨f, hfF0, rfl⟩
        have hgf : g * (f : M) * g⁻¹ ∈ F := hFnorm.conj_mem f.1 hfF g
        have heq : ⁅n, g⁆ = (n * (g * (f : M) * g⁻¹) * n⁻¹) * (n * (f : M)⁻¹ * n⁻¹) := by
          have hgn : g * n⁻¹ * g⁻¹ = (g * (f : M) * g⁻¹) * (f : M)⁻¹ * n⁻¹ := by
            calc g * n⁻¹ * g⁻¹ = (g * (f : M) * g⁻¹) * (g * (n * f.1) * g⁻¹)⁻¹ := by group
              _ = (g * (f : M) * g⁻¹) * (n * f.1)⁻¹ := by rw [hgnf]
              _ = (g * (f : M) * g⁻¹) * (f : M)⁻¹ * n⁻¹ := by group
          calc ⁅n, g⁆ = n * (g * n⁻¹ * g⁻¹) := by simp only [commutatorElement_def]; group
            _ = n * ((g * (f : M) * g⁻¹) * (f : M)⁻¹ * n⁻¹) := by rw [hgn]
            _ = (n * (g * (f : M) * g⁻¹) * n⁻¹) * (n * (f : M)⁻¹ * n⁻¹) := by group
        rw [heq]
        exact F.mul_mem (hFnorm.conj_mem _ hgf n) (hFnorm.conj_mem _ (F.inv_mem hfF) n)
      rw [hcommNK] at hNKF
      have hFeqN : F = N := le_antisymm hFN hNKF
      exact hNnotnil (hFeqN ▸ hFnil)
    -- Since |Ks| = q is prime and Ks ⊓ F ≠ ⊥, Ks ⊓ F = Ks, so Ks <= F!
    have hdiv : Nat.card (Ks ⊓ F : Subgroup M) ∣ q := card_dvd_of_le inf_le_left
    have hne1 : Nat.card (Ks ⊓ F : Subgroup M) ≠ 1 := fun h => hne (card_eq_one.mp h)
    have hcard_eq : Nat.card (Ks ⊓ F : Subgroup M) = q :=
      (Nat.dvd_prime hq).mp hdiv |>.resolve_left hne1
    have heq : Ks ⊓ F = Ks := eq_of_le_of_card_ge inf_le_left hcard_eq.ge
    exact heq ▸ inf_le_right
  -- Step C: Q := (pCore N q).map N.subtype has Ks <= Q, Q ≠ ⊥, Q ◁ M, nilpotent
  let Q0 : Subgroup N := pCore N q
  have hQ0char : Q0.Characteristic := pCore_characteristic N q
  have := hQ0char
  let Q : Subgroup M := Q0.map N.subtype
  have hQN : Q ≤ N := map_subtype_le Q0
  have hQnorm : Q.Normal := normal_map_of_characteristic N Q0
  have := hQnorm
  have hQp : IsPGroup q Q := (pCore_isPGroup N q).map N.subtype
  have hQnil : Group.IsNilpotent Q := hQp.isNilpotent
  obtain ⟨hQ0F0, hQ0rel⟩ := hF0pCore q hq
  have hKsQ : Ks ≤ Q := by
    -- Image of Ks.subgroupOf F in F0 / Q0 has order dividing q and coprime to q, hence trivial!
    have hQF : Q ≤ F := Subgroup.map_mono hQ0F0
    have hQrelF : ¬ q ∣ Q.relIndex F := by
      have h1 : Q.relIndex F = Q0.relIndex F0 := by
        have h2 := my_relIndex_mul_card hQF
        have h3 := my_relIndex_mul_card hQ0F0
        rw [card_map_of_injective N.subtype_injective, card_map_of_injective N.subtype_injective] at h2
        rw [← h2] at h3
        exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h3).symm
      rwa [h1]
    have : (Q.subgroupOf F).Normal := Subgroup.Normal.comap hQnorm F.subtype
    let πQF := QuotientGroup.mk' (Q.subgroupOf F)
    have hcard_im : Nat.card ((Ks.subgroupOf F).map πQF) = 1 := by
      have h1 : Nat.card ((Ks.subgroupOf F).map πQF) ∣ q := by
        have hKsF_card : Nat.card (Ks.subgroupOf F) = q :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKsF).toEquiv
        exact hKsF_card ▸ (Ks.subgroupOf F).card_map_dvd πQF
      have h2 : Nat.card ((Ks.subgroupOf F).map πQF) ∣ Q.relIndex F := by
        have hidx : Nat.card (F ⧸ Q.subgroupOf F) = Q.relIndex F := by
          rw [← Subgroup.index_eq_card]; rfl
        exact hidx ▸ card_subgroup_dvd_card _
      rcases (Nat.dvd_prime hq).mp h1 with h | h
      · exact h
      · exact absurd (h ▸ h2) hQrelF
    intro x hx
    have hxF : x ∈ F := hKsF hx
    have hmem : πQF ⟨x, hxF⟩ = 1 :=
      mem_bot.mp (card_eq_one.mp hcard_im ▸ mem_map_of_mem πQF hx)
    exact (QuotientGroup.eq_one_iff (⟨x, hxF⟩ : F)).mp hmem
  have hQne : Q ≠ ⊥ := by
    intro hbot
    rw [hbot, le_bot_iff] at hKsQ
    have hq1 : q = 1 := by simp only [q, hKsQ, card_bot]
    exact hq.ne_one hq1
  -- Step D: Nbar := N / Q is nilpotent via H2 + coprime_lift!
  let πQ := QuotientGroup.mk' Q
  let Mbar := M ⧸ Q
  have hMbar_odd : Odd (Nat.card Mbar) := by
    have hd : Nat.card Mbar ∣ Nat.card M := by
      rw [← Subgroup.index_eq_card]; exact Subgroup.index_dvd_card Q
    exact hModd.of_dvd_nat hd
  have hMbar_sol : Group.IsSolvable Mbar := inferInstance
  let Nbar : Subgroup Mbar := N.map πQ
  have hNbar_norm : Nbar.Normal := Subgroup.Normal.map hNnorm πQ (QuotientGroup.mk'_surjective Q)
  have := hNbar_norm
  have hrNbar : ¬ r ∣ Nat.card Nbar := fun h => hrN (h.trans (N.card_map_dvd πQ))
  let xbar : Mbar := πQ k
  have hxbar_ord : orderOf xbar = r := by
    have hd : orderOf xbar ∣ r := hkord ▸ orderOf_map_dvd πQ k
    rcases (Nat.dvd_prime hr).mp hd with h1 | h1
    · exfalso
      have hkQ : k ∈ Q := (QuotientGroup.eq_one_iff k).mp (orderOf_eq_one_iff.mp h1)
      have hkN : k ∈ N := hQN hkQ
      exact hk1 (mem_bot.mp (hNKinf ▸ ⟨hkN, hkK⟩))
    · exact h1
  -- xbar fixes no nontrivial element of Nbar!
  have hfixNbar : ∀ y ∈ Nbar, xbar * y = y * xbar → y = 1 := by
    rintro _ ⟨n, hn, rfl⟩ hcomm
    have hQmem : k * n * k⁻¹ * n⁻¹ ∈ Q := (QuotientGroup.eq_one_iff _).mp (by
      change πQ (k * n * k⁻¹ * n⁻¹) = 1
      simp only [map_mul, map_inv]
      change xbar * πQ n * xbar⁻¹ * (πQ n)⁻¹ = 1
      rw [hcomm]; group)
    let c : MulAut N := MulAut.conjNormal k
    have hcr : c ^ r = 1 := by
      apply MulEquiv.ext
      rintro ⟨z, hz⟩
      apply Subtype.ext
      have hpow : ∀ m : ℕ, ((c ^ m) ⟨z, hz⟩ : M) = k ^ m * z * (k ^ m)⁻¹ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', MulAut.mul_apply]
          change k * ((c ^ m) ⟨z, hz⟩ : M) * k⁻¹ = _
          rw [ih, pow_succ']; group
      change ((c ^ r) ⟨z, hz⟩ : M) = z
      rw [hpow r, ← hkord, pow_orderOf_eq_one]; simp
    have hQ0inv : ∀ z ∈ Q0, c z ∈ Q0 := by
      intro z hz
      have h1 : k * (z : M) * k⁻¹ ∈ Q := hQnorm.conj_mem z.1 ⟨z, hz, rfl⟩ k
      obtain ⟨w, hw, hwz⟩ := h1
      have : c z = w := Subtype.ext hwz.symm
      exact this ▸ hw
    have hrQ0 : ¬ r ∣ Nat.card Q0 := fun h => hrN (h.trans (card_subgroup_dvd_card Q0))
    have hx : (⟨n, hn⟩ : N)⁻¹ * c ⟨n, hn⟩ ∈ Q0 := by
      have h1 : n⁻¹ * (k * n * k⁻¹) ∈ Q := by
        have h2 := hQnorm.conj_mem' (k * n * k⁻¹ * n⁻¹) hQmem n
        have heq : n⁻¹ * (k * n * k⁻¹ * n⁻¹) * n = n⁻¹ * (k * n * k⁻¹) := by group
        rwa [heq] at h2
      obtain ⟨w, hw, hwx⟩ := h1
      have : (⟨n, hn⟩ : N)⁻¹ * c ⟨n, hn⟩ = w := Subtype.ext hwx.symm
      exact this ▸ hw
    obtain ⟨q1, hq1, hfix⟩ := coprime_lift c hr hcr Q0 hQ0inv hrQ0 ⟨n, hn⟩ hx
    have hfix' : k * (n * q1.1) * k⁻¹ = n * q1.1 := congrArg Subtype.val hfix
    have hnq1_Ks : n * q1.1 ∈ Ks := by
      change n * q1.1 ∈ N ⊓ centralizer (K : Set M)
      rw [← hKsemi k hkK hk1]
      exact ⟨N.mul_mem hn q1.2, mem_centralizer_singleton_iff.mpr
        (mul_inv_eq_iff_eq_mul.mp hfix').symm⟩
    have hnq1_Q : n * q1.1 ∈ Q := hKsQ hnq1_Ks
    have hq1_Q : (q1 : M) ∈ Q := ⟨q1, hq1, rfl⟩
    have hnQ : n ∈ Q := by
      have := Q.mul_mem hnq1_Q (Q.inv_mem hq1_Q)
      simpa [mul_assoc] using this
    exact (QuotientGroup.eq_one_iff n).mpr hnQ
  -- Apply H2 on Mbar with Nbar and its Fitting subgroup Fbar!
  obtain ⟨Fbar0, hFbar0char, hFbar0nil, hFbar0max, _⟩ := exists_fitting_max Nbar
  have := hFbar0char
  let Fbar : Subgroup Mbar := Fbar0.map Nbar.subtype
  have hFbarN : Fbar ≤ Nbar := map_subtype_le Fbar0
  have hFbar_norm : Fbar.Normal := normal_map_of_characteristic Nbar Fbar0
  have := hFbar_norm
  have hFbar_nil : Group.IsNilpotent Fbar :=
    (Group.isNilpotent_congr (Fbar0.equivMapOfInjective Nbar.subtype Nbar.subtype_injective)).mp hFbar0nil
  have hFbar_max : ∀ L : Subgroup Mbar, L ≤ Nbar → (L.subgroupOf Nbar).Normal → Group.IsNilpotent L → L ≤ Fbar := by
    intro L hLN hLnorm hLnil
    have hLnil' : Group.IsNilpotent (L.subgroupOf Nbar) :=
      (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hLN).symm).mp hLnil
    have hle := hFbar0max (L.subgroupOf Nbar) hLnorm hLnil'
    intro y hy
    exact ⟨⟨y, hLN hy⟩, hle hy, rfl⟩
  have hcomm_xbar : ∀ y ∈ Nbar, xbar * y * xbar⁻¹ * y⁻¹ ∈ Fbar :=
    h2 Mbar hMbar_odd hMbar_sol Nbar Fbar hNbar_norm hFbarN hFbar_norm hFbar_nil hFbar_max
      xbar (hxbar_ord ▸ hr) (hxbar_ord ▸ hrNbar) (fun y hy => hfixNbar y (hFbarN hy))
  -- Second coprime_lift: Nbar = Fbar, hence Nbar is nilpotent!
  have hNbar_le_Fbar : Nbar ≤ Fbar := by
    let cbar : MulAut Nbar := MulAut.conjNormal xbar
    have hcbarr : cbar ^ r = 1 := by
      apply MulEquiv.ext
      rintro ⟨z, hz⟩
      apply Subtype.ext
      have hpow : ∀ m : ℕ, ((cbar ^ m) ⟨z, hz⟩ : Mbar) = xbar ^ m * z * (xbar ^ m)⁻¹ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', MulAut.mul_apply]
          change xbar * ((cbar ^ m) ⟨z, hz⟩ : Mbar) * xbar⁻¹ = _
          rw [ih, pow_succ']; group
      change ((cbar ^ r) ⟨z, hz⟩ : Mbar) = z
      rw [hpow r, ← hxbar_ord, pow_orderOf_eq_one]; simp
    have hFbar0inv : ∀ z ∈ Fbar0, cbar z ∈ Fbar0 := by
      intro z hz
      have h1 : xbar * (z : Mbar) * xbar⁻¹ ∈ Fbar := hFbar_norm.conj_mem z.1 ⟨z, hz, rfl⟩ xbar
      obtain ⟨w, hw, hwz⟩ := h1
      have : cbar z = w := Subtype.ext hwz.symm
      exact this ▸ hw
    have hrFbar0 : ¬ r ∣ Nat.card Fbar0 := fun h => hrNbar (h.trans (card_subgroup_dvd_card Fbar0))
    intro y hy
    have hx : (⟨y, hy⟩ : Nbar)⁻¹ * cbar ⟨y, hy⟩ ∈ Fbar0 := by
      have h1 : y⁻¹ * (xbar * y * xbar⁻¹) ∈ Fbar := by
        have h2 := hFbar_norm.conj_mem' (xbar * y * xbar⁻¹ * y⁻¹) (hcomm_xbar y hy) y
        have heq : y⁻¹ * (xbar * y * xbar⁻¹ * y⁻¹) * y = y⁻¹ * (xbar * y * xbar⁻¹) := by group
        rwa [heq] at h2
      obtain ⟨w, hw, hwx⟩ := h1
      have : (⟨y, hy⟩ : Nbar)⁻¹ * cbar ⟨y, hy⟩ = w := Subtype.ext hwx.symm
      exact this ▸ hw
    obtain ⟨f, hf, hfix⟩ := coprime_lift cbar hr hcbarr Fbar0 hFbar0inv hrFbar0 ⟨y, hy⟩ hx
    have hfix' : xbar * (y * f.1) * xbar⁻¹ = y * f.1 := congrArg Subtype.val hfix
    have hyf1 : y * f.1 = 1 :=
      hfixNbar (y * f.1) (Nbar.mul_mem hy f.2) (mul_inv_eq_iff_eq_mul.mp hfix')
    have hyf : y = f.1⁻¹ := eq_inv_of_mul_eq_one_left hyf1
    rw [hyf]
    exact Fbar.inv_mem ⟨f, hf, rfl⟩
  have hNbar_nil : Group.IsNilpotent Nbar :=
    (le_antisymm hFbarN hNbar_le_Fbar) ▸ hFbar_nil
  -- Step E: Q is a Hall subgroup of M (i.e. (Nat.card Q).Coprime Q.index)!
  have hQcop : (Nat.card Q).Coprime Q.index := by
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hQp
    rw [ha]
    refine (hq.coprime_pow_of_not_dvd fun hqidx => ?_).symm
    have hmul : Q.relIndex N * N.index = Q.index := Subgroup.relIndex_mul_index hQN
    rw [← hmul] at hqidx
    have hqN : q ∣ Nat.card N := card_dvd_of_le (inf_le_left : Ks ≤ N)
    have hqNidx : ¬ q ∣ N.index := fun h =>
      hq.one_lt.ne' (Nat.dvd_one.mp (hNcop ▸ Nat.dvd_gcd hqN h))
    have hqrel : q ∣ Q.relIndex N := (hq.dvd_mul.mp hqidx).resolve_right hqNidx
    -- Note Nat.card Nbar = Q.relIndex N
    have hNbar_card : Nat.card Nbar = Q.relIndex N := by
      let φ : N →* Mbar := πQ.comp N.subtype
      have hker : φ.ker = Q.subgroupOf N := by
        ext ⟨x, hx⟩
        change πQ x = 1 ↔ x ∈ Q
        exact QuotientGroup.eq_one_iff x
      have hrange : φ.range = Nbar := by
        ext y
        simp only [MonoidHom.mem_range, Subgroup.mem_map, Nbar, φ]
        constructor
        · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
      rw [hker, hrange, ← Subgroup.index_eq_card] at heq
      exact heq.symm
    have hqNbar : q ∣ Nat.card Nbar := hNbar_card ▸ hqrel
    -- Take Sylow q-subgroup Pbar of nilpotent Nbar: it is normal and nontrivial!
    obtain ⟨Pbar⟩ := (inferInstance : Nonempty (Sylow q Nbar))
    have hPbar_norm_all : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p Nbar), (P : Subgroup Nbar).Normal :=
      ((Group.isNilpotent_of_finite_tfae (G := Nbar)).out 0 3).mp hNbar_nil
    have hPbar_norm : (Pbar : Subgroup Nbar).Normal := hPbar_norm_all q Pbar
    have hqPbar : q ∣ Nat.card Pbar := Pbar.dvd_card_of_dvd_card hqNbar
    -- Pull Pbar back to a normal q-subgroup P0 of N strictly containing Q0!
    let φN : N →* Nbar :=
      { toFun := fun x => ⟨πQ x.1, mem_map_of_mem πQ x.2⟩
        map_one' := Subtype.ext (map_one πQ)
        map_mul' := fun a b => Subtype.ext (map_mul πQ a.1 b.1) }
    have hφN_surj : Function.Surjective φN := by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
    let P0 : Subgroup N := (Pbar : Subgroup Nbar).comap φN
    have hP0_norm : P0.Normal := Subgroup.Normal.comap hPbar_norm φN
    have hQ0_le_P0 : Q0 ≤ P0 := by
      intro x hx
      change φN x ∈ (Pbar : Subgroup Nbar)
      have h1 : φN x = 1 := Subtype.ext ((QuotientGroup.eq_one_iff x.1).mpr ⟨x, hx, rfl⟩)
      rw [h1]; exact (Pbar : Subgroup Nbar).one_mem
    have hP0_card : Nat.card P0 = Nat.card Q0 * Nat.card Pbar := by
      let ψP : P0 →* Pbar :=
        { toFun := fun x => ⟨φN x.1, x.2⟩
          map_one' := Subtype.ext (map_one φN)
          map_mul' := fun a b => Subtype.ext (map_mul φN a.1 b.1) }
      have hψP_surj : Function.Surjective ψP := by
        rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := hφN_surj y
        exact ⟨⟨x, hy⟩, rfl⟩
      have hker_card : Nat.card ψP.ker = Nat.card Q0 := by
        let e : ψP.ker ≃ Q0 :=
          { toFun := fun x => ⟨x.1.1, by
              have h1 : πQ x.1.1.1 = 1 := congrArg Subtype.val (congrArg Subtype.val x.2)
              obtain ⟨w, hw, hwx⟩ := (QuotientGroup.eq_one_iff x.1.1.1).mp h1
              have : x.1.1 = w := Subtype.ext hwx.symm
              exact this ▸ hw⟩
            invFun := fun x => ⟨⟨x.1, hQ0_le_P0 x.2⟩, Subtype.ext (Subtype.ext
              ((QuotientGroup.eq_one_iff x.1.1).mpr ⟨x.1, x.2, rfl⟩))⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Nat.card_congr e
      have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψP hψP_surj).toEquiv
      rw [← Subgroup.index_eq_card] at h1
      have h2 := ψP.ker.index_mul_card
      rw [h1, hker_card, mul_comm] at h2
      exact h2.symm
    have hP0_p : IsPGroup q P0 := by
      obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (pCore_isPGroup N q)
      obtain ⟨c, hc⟩ := IsPGroup.iff_card.mp Pbar.isPGroup'
      exact IsPGroup.of_card (n := b + c) (by rw [hP0_card, hb, hc, pow_add])
    have hP0_le_Q0 : P0 ≤ Q0 := le_pCore hP0_norm hP0_p
    have hle_card : Nat.card P0 ≤ Nat.card Q0 := Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hP0_le_Q0)
    rw [hP0_card] at hle_card
    have hPbar_gt1 : 1 < Nat.card Pbar :=
      lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd Nat.card_pos hqPbar)
    have := lt_mul_of_one_lt_right (Nat.card_pos (α := Q0)) hPbar_gt1
    omega
  exact ⟨Q, hQne, hQnorm, hQnil, hQcop⟩

end OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
