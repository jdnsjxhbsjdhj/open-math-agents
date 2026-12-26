import OMAStatements.S_mo_218232
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_218232

variable {m : ℕ} {K : Type} [Field K]

def mulL (m : ℕ) (K : Type) [Field K] : A m K →ₗ[K] A m K →ₗ[K] A m K :=
  LinearMap.mk₂ K mul
    (by intro a b c; refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul] <;> ring)
    (by intro a b c; refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul] <;> ring)
    (by intro a b c; refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul] <;> ring)
    (by intro a b c; refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul] <;> ring)

lemma mulL_apply (a b : A m K) : mulL m K a b = mul a b := rfl

lemma assoc (a b c : A m K) : mul (mul a b) c = mul a (mul b c) := by
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul] <;> ring

def Coc (c : A m K →ₗ[K] A m K →ₗ[K] A m K) : Prop :=
  ∀ a b d, mul a (c b d) - c (mul a b) d + c a (mul b d) - mul (c a b) d = 0

def dl (f : A m K →ₗ[K] A m K) : A m K →ₗ[K] A m K →ₗ[K] A m K :=
  (mulL m K).compl₂ f - (mulL m K).compr₂ f + (mulL m K).comp f

lemma dl_apply (f : A m K →ₗ[K] A m K) (a b : A m K) :
    dl f a b = mul a (f b) - f (mul a b) + mul (f a) b := rfl

lemma coc_sub {c : A m K →ₗ[K] A m K →ₗ[K] A m K} (h : Coc c) (f : A m K →ₗ[K] A m K) :
    Coc (c - dl f) := by
  intro a b d
  have h1 := h a b d
  simp only [LinearMap.sub_apply, dl_apply, ← mulL_apply, map_sub, map_add,
    LinearMap.add_apply] at h1 ⊢
  simp only [mulL_apply, assoc] at h1 ⊢
  rw [← h1]
  abel

def e1 : A m K := ((1, 0), 0)
def e2 : A m K := ((0, 1), 0)

lemma e1_mul (a : A m K) : mul e1 a = ((a.1.1, 0), a.2) := by
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, e1]
lemma e2_mul (a : A m K) : mul e2 a = ((0, a.1.2), 0) := by
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, e2]
lemma mul_e1 (a : A m K) : mul a e1 = ((a.1.1, 0), 0) := by
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, e1]
lemma mul_e2 (a : A m K) : mul a e2 = ((0, a.1.2), a.2) := by
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, e2]

lemma sum_mul (a : A m K) : mul e1 a + mul e2 a = a := by
  rw [e1_mul, e2_mul]; refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp
lemma mul_sum (a : A m K) : mul a e1 + mul a e2 = a := by
  rw [mul_e1, mul_e2]; refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp

lemma e11 : mul (e1 : A m K) e1 = e1 := by rw [e1_mul]; rfl
lemma e22 : mul (e2 : A m K) e2 = e2 := by rw [e2_mul]; rfl
lemma e12 : mul (e1 : A m K) e2 = 0 := by rw [e1_mul]; rfl
lemma e21 : mul (e2 : A m K) e1 = 0 := by rw [e2_mul]; rfl

lemma mul_zero' (a : A m K) : mul a 0 = 0 := (mulL m K a).map_zero
lemma zero_mul' (a : A m K) : mul 0 a = 0 := by rw [← mulL_apply]; simp

/-- left normalisation -/
lemma step1 {c : A m K →ₗ[K] A m K →ₗ[K] A m K} (h : Coc c) :
    ∃ f : A m K →ₗ[K] A m K, ∀ d, (c - dl f) e1 d = 0 ∧ (c - dl f) e2 d = 0 := by
  refine ⟨(mulL m K e1).comp (c e1) + (mulL m K e2).comp (c e2), fun d => ?_⟩
  have key : ∀ b, (c - dl ((mulL m K e1).comp (c e1) + (mulL m K e2).comp (c e2))) b d
      = mul e1 (c (mul e1 b) d) + mul e2 (c (mul e2 b) d)
        - mul b (mul e1 (c e1 d) + mul e2 (c e2 d)) := by
    intro b
    have h1 := congrArg (mulL m K e1) (h e1 b d)
    have h2 := congrArg (mulL m K e2) (h e2 b d)
    have h3 := sum_mul (c b d)
    simp only [LinearMap.sub_apply, dl_apply, LinearMap.add_apply, LinearMap.comp_apply,
      ← mulL_apply, map_sub, map_add, map_zero] at h1 h2 h3 ⊢
    simp only [mulL_apply, ← assoc, e11, e22] at h1 h2 h3 ⊢
    linear_combination h1 + h2 - h3
  constructor
  · rw [key, e11, e21]
    simp only [← mulL_apply, map_add, map_zero, LinearMap.zero_apply]
    simp only [mulL_apply, ← assoc, e11, e12, zero_mul']
    abel
  · rw [key, e22, e12]
    simp only [← mulL_apply, map_add, map_zero, LinearMap.zero_apply]
    simp only [mulL_apply, ← assoc, e22, e21, zero_mul']
    abel

lemma step2 {c : A m K →ₗ[K] A m K →ₗ[K] A m K} (h : Coc c)
    (h1 : ∀ d, c e1 d = 0) (h2 : ∀ d, c e2 d = 0) :
    ∃ f : A m K →ₗ[K] A m K, (∀ d, (c - dl f) e1 d = 0 ∧ (c - dl f) e2 d = 0) ∧
      ∀ d, (c - dl f) d e1 = 0 ∧ (c - dl f) d e2 = 0 := by
  let f : A m K →ₗ[K] A m K :=
    ((mulL m K).flip e1).comp (c.flip e1) + ((mulL m K).flip e2).comp (c.flip e2)
  have hf : ∀ a, f a = mul (c a e1) e1 + mul (c a e2) e2 := fun a => rfl
  have key : ∀ a b, (c - dl f) a b
      = mul (c a (mul b e1)) e1 + mul (c a (mul b e2)) e2 - mul (f a) b := by
    intro a b
    have h1 := congrArg ((mulL m K).flip e1) (h a b e1)
    have h2 := congrArg ((mulL m K).flip e2) (h a b e2)
    have h3 := mul_sum (c a b)
    simp only [LinearMap.sub_apply, dl_apply, hf, LinearMap.add_apply, LinearMap.flip_apply,
      ← mulL_apply, map_sub, map_add, map_zero] at h1 h2 h3 ⊢
    simp only [mulL_apply, assoc, e11, e22] at h1 h2 h3 ⊢
    linear_combination -h1 - h2 - h3
  refine ⟨f, fun d => ⟨?_, ?_⟩, fun d => ⟨?_, ?_⟩⟩
  · rw [key, hf]; simp [h1, zero_mul']
  · rw [key, hf]; simp [h2, zero_mul']
  · rw [key, hf, e11, e12]
    simp only [← mulL_apply, map_add, map_zero, LinearMap.zero_apply, LinearMap.add_apply]
    simp only [mulL_apply, assoc, e11, e21, mul_zero']
    abel
  · rw [key, hf, e22, e21]
    simp only [← mulL_apply, map_add, map_zero, LinearMap.zero_apply, LinearMap.add_apply]
    simp only [mulL_apply, assoc, e22, e12, mul_zero']
    abel

lemma decomp (a : A m K) : a = a.1.1 • e1 + a.1.2 • e2 + ((0, 0), a.2) := by
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [e1, e2]

lemma step3 {c : A m K →ₗ[K] A m K →ₗ[K] A m K} (h : Coc c)
    (h1 : ∀ d, c e1 d = 0 ∧ c e2 d = 0) (h2 : ∀ d, c d e1 = 0 ∧ c d e2 = 0) (a b : A m K) :
    c a b = 0 := by
  have h3 := h ((0, 0), a.2) e2 ((0, 0), b.2)
  rw [mul_e2, e2_mul, (h1 _).2, (h2 _).2, mul_zero', zero_mul'] at h3
  have h4 : c ((0, 0), a.2) ((0, 0), b.2) = 0 := by
    have h5 : (((0, 0), 0) : A m K) = 0 := rfl
    simp only [h5, map_zero] at h3
    simpa using h3
  rw [decomp a, decomp b]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, (h1 _).1, (h1 _).2,
    (h2 _).1, (h2 _).2, h4]
  simp

lemma hh2 (c : A m K →ₗ[K] A m K →ₗ[K] A m K) (h : Coc c) :
    ∃ f : A m K →ₗ[K] A m K, ∀ a b, c a b = mul a (f b) - f (mul a b) + mul (f a) b := by
  obtain ⟨f, hf⟩ := step1 h
  have h' := coc_sub h f
  obtain ⟨g, hg1, hg2⟩ := step2 h' (fun d => (hf d).1) (fun d => (hf d).2)
  have h'' := step3 (coc_sub h' g) hg1 hg2
  refine ⟨f + g, fun a b => ?_⟩
  have h3 := h'' a b
  simp only [LinearMap.sub_apply, dl_apply, LinearMap.add_apply, ← mulL_apply, map_add] at h3 ⊢
  linear_combination h3

def derL (p : (Fin m → K) × ((Fin m → K) →ₗ[K] (Fin m → K))) : A m K →ₗ[K] A m K where
  toFun a := ((0, 0), fun i => p.1 i * (a.1.2 - a.1.1) + p.2 a.2 i)
  map_add' a b := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp <;> ring
  map_smul' a b := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp <;> ring

def G (m : ℕ) (K : Type) [Field K] :
    ((Fin m → K) × ((Fin m → K) →ₗ[K] (Fin m → K))) →ₗ[K] Der m K where
  toFun p := ⟨derL p, by
    intro a b
    have : (mul a b).2 = a.1.1 • b.2 + b.1.2 • a.2 := by
      funext i; simp [mul]; ring
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
    · simp [derL, mul]
    · simp [derL, mul]
    · simp only [derL, LinearMap.coe_mk, AddHom.coe_mk, this, map_add, map_smul]
      simp [mul]; ring⟩
  map_add' p q := by
    refine Subtype.ext (LinearMap.ext fun a => ?_)
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [derL] <;> ring
  map_smul' p q := by
    refine Subtype.ext (LinearMap.ext fun a => ?_)
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [derL] <;> ring

lemma G_apply (p : (Fin m → K) × ((Fin m → K) →ₗ[K] (Fin m → K))) (a : A m K) :
    (G m K p).1 a = ((0, 0), fun i => p.1 i * (a.1.2 - a.1.1) + p.2 a.2 i) := rfl

lemma G_inj : Function.Injective (G m K) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h : ∀ a, (G m K p).1 a = 0 := fun a => by rw [hp]; rfl
  refine Prod.ext (funext fun i => ?_) (LinearMap.ext fun x => funext fun i => ?_)
  · have := congrFun (congrArg Prod.snd (h e2)) i
    simpa [G_apply, e2] using this
  · have := congrFun (congrArg Prod.snd (h ((0, 0), x))) i
    simpa [G_apply] using this

lemma G_surj : Function.Surjective (G m K) := by
  intro D
  have hD : ∀ a b, D.1 (mul a b) = mul a (D.1 b) + mul (D.1 a) b := D.2
  refine ⟨((D.1 e2).2, (LinearMap.snd K (K × K) (Fin m → K)).comp
    (D.1.comp (LinearMap.inr K (K × K) (Fin m → K)))), ?_⟩
  have h11 := hD e1 e1
  have h22 := hD e2 e2
  have h12 := hD e1 e2
  rw [e11, e1_mul, mul_e1] at h11
  rw [e22, e2_mul, mul_e2] at h22
  rw [e12, e1_mul, mul_e2, map_zero] at h12
  have hx : ∀ x : Fin m → K, (D.1 ((0, 0), x)).1 = 0 := by
    intro x
    have h1 := hD e1 ((0, 0), x)
    have h2 := hD ((0, 0), x) e2
    rw [e1_mul, e1_mul] at h1
    rw [mul_e2, mul_e2] at h2
    have h3 := congrArg (fun z => z.1.2) h1
    have h4 := congrArg (fun z => z.1.1) h2
    simp [mul] at h3 h4
    refine Prod.ext ?_ ?_
    · simpa using h4
    · simpa using h3
  refine Subtype.ext (LinearMap.ext fun a => ?_)
  rw [G_apply]
  conv_rhs => rw [decomp a]
  rw [map_add, map_add, map_smul, map_smul]
  have a1 := congrArg (fun z => z.1.1) h11
  have a2 := congrArg (fun z => z.1.2) h11
  have b1 := congrArg (fun z => z.1.1) h22
  have b2 := congrArg (fun z => z.1.2) h22
  simp at a1 a2 b1 b2
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
  · simp [hx, a1, b1]
  · simp [hx, a2, b2]
  · have c1 := congrFun (congrArg Prod.snd h12) i
    simp at c1
    simp
    linear_combination a.1.1 * c1

def I (m : ℕ) (K : Type) [Field K] :
    (K × (Fin m → K)) →ₗ[K] ((Fin m → K) × ((Fin m → K) →ₗ[K] (Fin m → K))) where
  toFun p := (p.2, p.1 • LinearMap.id)
  map_add' p q := by simp [add_smul]
  map_smul' p q := by simp [mul_smul]

lemma I_inj (hm : 0 < m) : Function.Injective (I m K) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h1 := congrArg Prod.fst hp
  have h2 := congrFun (LinearMap.congr_fun (congrArg Prod.snd hp) (fun _ => 1)) ⟨0, hm⟩
  refine Prod.ext ?_ ?_
  · simpa [I] using h2
  · simpa [I] using h1

lemma inner_eq : Inner m K = LinearMap.range ((G m K).comp (I m K)) := by
  have hz : ∀ (z : A m K) a, ((G m K) (I m K (z.1.1 - z.1.2, z.2))).1 a = mul z a - mul a z := by
    intro z a
    rw [G_apply]
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [I, mul] <;> ring
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro D ⟨z, h⟩
    exact ⟨(z.1.1 - z.1.2, z.2), Subtype.ext (LinearMap.ext fun a => (hz z a).trans (h a).symm)⟩
  · rintro _ ⟨p, rfl⟩
    refine Submodule.subset_span ⟨((p.1, 0), p.2), fun a => ?_⟩
    rw [← hz]
    simp

lemma hh1 (hm : 0 < m) : Module.finrank K (Der m K ⧸ Inner m K) = m ^ 2 - 1 := by
  have e := LinearEquiv.ofBijective (G m K) ⟨G_inj, G_surj⟩
  have h1 : Module.finrank K (Der m K) = m + m * m := by
    rw [← e.finrank_eq]; simp [Module.finrank_linearMap]
  have h2 : Module.finrank K (Inner m K) = 1 + m := by
    rw [inner_eq, LinearMap.finrank_range_of_inj]
    · simp
    · exact G_inj.comp (I_inj hm)
  haveI : Module.Finite K (Der m K) := Module.Finite.equiv e
  have h3 := Submodule.finrank_quotient_add_finrank (Inner m K)
  rw [h1, h2] at h3
  rw [pow_two]
  omega

lemma hh0 (hm : 0 < m) (z : A m K) : (∀ a, mul z a = mul a z) ↔ ∃ t : K, z = t • one := by
  constructor
  · intro h
    have h1 := h e1
    have h2 := congrFun (congrArg Prod.snd (h ((0, 0), fun _ => 1))) ⟨0, hm⟩
    rw [mul_e1, e1_mul] at h1
    have h3 := congrArg Prod.snd h1
    simp [mul] at h2 h3
    refine ⟨z.1.1, Prod.ext (Prod.ext ?_ ?_) ?_⟩
    · simp [one]
    · simp [one, h2]
    · simp [one, ← h3]
  · rintro ⟨t, rfl⟩ a
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_218232.main := by
  intro K _ m hm
  refine ⟨OMA_Helpers.assoc, fun a => ⟨?_, ?_⟩, OMA_Helpers.hh0 hm, OMA_Helpers.hh1 hm,
    fun c h => OMA_Helpers.hh2 c h⟩
  · refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;>
      simp [OMA.S_mo_218232.mul, OMA.S_mo_218232.one]
  · refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;>
      simp [OMA.S_mo_218232.mul, OMA.S_mo_218232.one]
