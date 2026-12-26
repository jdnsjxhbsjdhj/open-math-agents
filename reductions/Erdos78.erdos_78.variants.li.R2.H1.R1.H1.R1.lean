import OMAReductions.R_Erdos78_erdos_78_variants_li_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `Erdos78.erdos_78.variants.li.R2.H1.R1.H1` separating:
- `H1`: existence of a pure Cobham-class algebraic sumset extractor on `List Bool`
  hitting both colors with factor 3 on every `T ×ˢ T` of size `w ^ D`,
- `H2`: Cobham base primitives, combinators, and `headD` extraction preserve
  `TM2ComputableInPolyTime`,
- `H3`: bounded recursion on notation preserves `TM2ComputableInPolyTime`,
- `H4`: any `TM2ComputableInPolyTime id (fun b => [b]) ext` machine satisfies
  `IsPolyTime ext` under `BitstringEncoding`.
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1

open Filter Finset ComplexityTheory Turing BitstringEncoding

/-- Purely algebraic sumset extractor: `G` belongs to Cobham's polynomial-time
function algebra and satisfies the factor-3 balance condition on every `w ^ D`
subset `T` of `w`-bit vectors. -/
def H1 : Prop :=
  ∃ D : ℕ, ∃ G : List Bool → List Bool,
    (∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) →
      P (fun _ => []) →
      (∀ b : Bool, P (fun x => b :: x)) →
      P List.tail →
      P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => List.replicate (x.length * x.length) false) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if x.headD false then t x else e x)) →
      (∀ base step bound, P base → P step → P bound →
        P (fun x => x.foldr (fun b acc =>
          (step (b :: delimit acc ++ x)).take (bound x).length)
          ((base x).take (bound x).length))) →
      P G) ∧
    ∀ᶠ w : ℕ in atTop, ∀ T : Finset (List Bool),
      (∀ a ∈ T, a.length = w) → T.card = w ^ D →
      ∀ c : Bool, T.card ^ 2 ≤ 3 * ((T ×ˢ T).filter (fun z =>
        (G (List.zipWith Bool.xor z.1 z.2)).headD false = c)).card

/-- Base primitives, delimit/undelimit, squaring, composition, concatenation,
branching, and boolean head extraction preserve `TM2ComputableInPolyTime`. -/
def H2 : Prop :=
  Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => x)) ∧
  Nonempty (TM2ComputableInPolyTime id id (fun _ : List Bool => ([] : List Bool))) ∧
  (∀ b : Bool, Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => b :: x))) ∧
  Nonempty (TM2ComputableInPolyTime id id (List.tail : List Bool → List Bool)) ∧
  Nonempty (TM2ComputableInPolyTime id id delimit) ∧
  Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => (undelimit x).elim [] Prod.fst)) ∧
  Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => (undelimit x).elim [] Prod.snd)) ∧
  Nonempty (TM2ComputableInPolyTime id id
    (fun x : List Bool => List.replicate (x.length * x.length) false)) ∧
  (∀ g f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id g) →
    Nonempty (TM2ComputableInPolyTime id id f) →
    Nonempty (TM2ComputableInPolyTime id id (fun x => g (f x)))) ∧
  (∀ f g : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id f) →
    Nonempty (TM2ComputableInPolyTime id id g) →
    Nonempty (TM2ComputableInPolyTime id id (fun x => f x ++ g x))) ∧
  (∀ t e : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id t) →
    Nonempty (TM2ComputableInPolyTime id id e) →
    Nonempty (TM2ComputableInPolyTime id id (fun x => if x.headD false then t x else e x))) ∧
  (∀ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id f) →
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) (fun x => (f x).headD false)))

/-- Bounded recursion on notation preserves `TM2ComputableInPolyTime`. -/
def H3 : Prop :=
  ∀ base step bound : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id base) →
    Nonempty (TM2ComputableInPolyTime id id step) →
    Nonempty (TM2ComputableInPolyTime id id bound) →
    Nonempty (TM2ComputableInPolyTime id id (fun x =>
      x.foldr (fun b acc => (step (b :: delimit acc ++ x)).take (bound x).length)
        ((base x).take (bound x).length)))

/-- Raw `List Bool → Bool` polynomial-time TM2 computability implies `IsPolyTime`
under `BitstringEncoding`. -/
def H4 : Prop :=
  ∀ ext : List Bool → Bool,
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) ext) →
    IsPolyTime ext

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1.H1 := by
  rintro ⟨D, G, hG, hsum⟩
    ⟨h_id, h_nil, h_cons, h_tail, h_del, h_uf, h_us, h_sq, h_comp, h_app, h_br, h_hd⟩
    h3 h4
  have hpoly : Nonempty (TM2ComputableInPolyTime id id G) :=
    hG (fun f => Nonempty (TM2ComputableInPolyTime id id f))
      h_id h_nil h_cons h_tail h_del h_uf h_us h_sq h_comp h_app h_br h3
  exact ⟨D, fun x => (G x).headD false, h4 _ (h_hd G hpoly), hsum⟩

end OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1
