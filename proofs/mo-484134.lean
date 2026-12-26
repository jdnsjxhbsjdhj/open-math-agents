import OMAStatements.S_mo_484134
import Mathlib.Data.Matrix.Basis

/- Crux: singleton projections have zero common annihilator. At each
output coordinate one survives. Multiplying by this projection forces
the whole character to be evaluation there. Naturality recovers the
map on compact probes, including all nonconstant families. -/

section
open OMA.S_mo_484134 CategoryTheory
open scoped Matrix.Norms.L2Operator Classical
variable {I J A : Type*} [CStarAlgebra A]

lemma applyAt {x y : B I A} (h : x = y) (i : I) : x i = y i := h ▸ rfl

lemma detects {U : Set (B I A)} (h : Detect U) (i : I) (x : A)
    (hx : ∀ a ∈ U, x * a i = 0) : x = 0 := by
  simpa using applyAt (h (lp.single ⊤ i x) fun a ha => by
    ext j
    by_cases e : j = i <;> simp [e, hx a ha]) i

lemma pulls [NormOneClass A] (f : I → J) : Normal (pb (A := A) f) := fun U h x hx => by
  ext i
  exact detects h (f i) (x i) fun a ha => applyAt (hx _ ⟨a,ha,rfl⟩) i

lemma separates {x y : J} (h : ∀ b : Z J, b x = b y) : x = y := by
  by_contra hn
  simpa [hn] using h (lp.single ⊤ y 1)

lemma faithful {f g : I → J} (e : pb (A := ℂ) f = pb g) : f = g :=
  funext fun i => separates fun b => applyAt (DFunLike.congr_fun e b) i

lemma classify (F : Z J →⋆ₐ[ℂ] Z I) : Normal F ↔ ∃! f : I → J, F = pb f := by
  refine ⟨fun hn => ?_, fun ⟨f,e,_⟩ => e ▸ pulls f⟩
  let δ : J → Z J := fun j => lp.single ⊤ j 1
  have H : Detect (Set.range δ) := fun x hx => by
    ext j : 2
    simpa [δ] using applyAt (hx _ ⟨j,rfl⟩) j
  have alive (i : I) : ∃ j, F (δ j) i ≠ 0 := by
    by_contra! h
    simpa using detects (hn _ H) i 1 (by simp [h])
  choose f hf using alive
  have he : F = pb f := by
    ext b i : 3
    have m := congrArg F (show b * δ (f i) = b (f i) • δ (f i) by
      ext j : 2
      by_cases e : j = f i <;> simp [δ, e])
    rw [map_mul,map_smul] at m
    exact mul_right_cancel₀ (hf i) (applyAt m i)
  exact ⟨f,he,fun _ e => faithful (e.symm.trans he)⟩

theorem OMA.solution : type_of% @OMA.S_mo_484134.main := by
  refine ⟨?_,fun _ _ _ _ _ => pulls,fun _ _ => classify,fun X Y F => ⟨?_,?_⟩,?_⟩
  · intro A D E _ _ _ _ _ _ f g hf hg U h
    rw [Set.image_comp]
    exact hg _ (hf _ h)
  · rintro ⟨hn,hc⟩
    choose g hg using fun S => ((classify _).1 (hn S)).exists
    refine ⟨⟨{ app := fun S => ↾(g S.unop)
               naturality := by
                 intro S T i
                 ext x
                 refine separates fun b => ?_
                 have H := hc _ _ i.unop b
                 rw [hg,hg] at H
                 exact applyAt H.symm x }⟩,hg,fun k hk => ?_⟩
    ext ⟨S⟩ x
    exact congrFun (faithful ((hk S).symm.trans (hg S))) x
  · rintro ⟨f,hf,_⟩
    refine ⟨fun S => hf S ▸ pulls _,fun S T i b => ?_⟩
    rw [hf,hf]
    ext x : 2
    exact congrArg b (NatTrans.naturality_apply f.hom i.op x).symm
  · rintro I ⟨i⟩
    refine ⟨lp.single ⊤ i (Matrix.single 0 1 1),lp.single ⊤ i (Matrix.single 1 0 1),fun h => ?_⟩
    simpa using congrFun (congrFun (applyAt h i) 0) 0

end
