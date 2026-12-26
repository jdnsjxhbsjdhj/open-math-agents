import OMAReductions.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `Erdos78.erdos_78.variants.li.R2.H1.R1.H1.R1.H1` separating:
- `H1`: existence of a flat-source factor-3 sumset extractor in the full
  bitvector and polynomial-length bounded-iteration algebra,
- `H2`: basic bitvector combinators belong to Cobham's base class,
- `H3`: bitvector combinators (`replicate`, `map not`, `zipWith xor/and`,
  `any`, `all`) belong to the enriched bitvector algebra,
- `H4`: polynomial-length bounded iteration (`foldr`, `Nat.iterate`) belongs
  to the enriched bitvector algebra.
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1

open Filter Finset BitstringEncoding
open List (replicate zipWith foldr foldl tail reverse take drop headD)

/-- Explicit factor-3 flat-source sumset extractor in the full bitvector and
polynomial-length bounded-iteration algebra. -/
def H1 : Prop :=
  ∃ D : ℕ, ∃ G : List Bool → List Bool,
    (∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b : Bool, P (fun x => b :: x)) →
      P tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => replicate (x.length * x.length) false) →
      (∀ l : List Bool, P (fun _ => l)) →
      P (fun x => [headD x false]) → P reverse →
      P (fun x => take (x.length / 2) x) → P (fun x => drop (x.length / 2) x) →
      P (fun x => [foldl xor false x]) →
      (∀ f b, P f → P b → P (fun x => take (b x).length (f x))) →
      (∀ f b, P f → P b → P (fun x => drop (b x).length (f x))) →
      (∀ c t e, P c → P t → P e → P (fun x => if headD (c x) false then t x else e x)) →
      (∀ b c, P b → P (fun x => replicate (b x).length c)) →
      (∀ f, P f → P (fun x => (f x).map not)) →
      (∀ f g, P f → P g → P (fun x => zipWith xor (f x) (g x))) →
      (∀ f g, P f → P g → P (fun x => zipWith and (f x) (g x))) →
      (∀ f, P f → P (fun x => [foldl or false (f x)])) →
      (∀ f, P f → P (fun x => [foldl and true (f x)])) →
      (∀ it b s bd, P it → P b → P s → P bd → P (fun x => foldr (fun c a => take (bd x).length (s (c :: delimit a ++ x))) (take (bd x).length (b x)) (it x))) →
      (∀ n b s bd, P n → P b → P s → P bd → P (fun x => Nat.iterate (fun a => take (bd x).length (s (delimit a ++ x))) (n x).length (take (bd x).length (b x)))) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if headD x false then t x else e x)) →
      P G) ∧
    ∀ᶠ w : ℕ in atTop, ∀ T : Finset (List Bool),
      (∀ a ∈ T, a.length = w) → T.card = w ^ D →
      ∀ c : Bool, T.card ^ 2 ≤ 3 * ((T ×ˢ T).filter (fun z =>
        headD (G (zipWith Bool.xor z.1 z.2)) false = c)).card

/-- Derived bitvector combinators belong to Cobham's base class. -/
def H2 : Prop :=
  let C (G : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b : Bool, P (fun x => b :: x)) →
      P tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => replicate (x.length * x.length) false) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if headD x false then t x else e x)) →
      (∀ b s bd, P b → P s → P bd → P (fun x => foldr (fun c a => take (bd x).length (s (c :: delimit a ++ x))) (take (bd x).length (b x)) x)) →
      P G
  (∀ l : List Bool, C (fun _ => l)) ∧ C (fun x => [headD x false]) ∧ C reverse ∧
  C (fun x => take (x.length / 2) x) ∧ C (fun x => drop (x.length / 2) x) ∧
  C (fun x => zipWith xor (take (x.length / 2) x) (drop (x.length / 2) x)) ∧
  C (fun x => zipWith and (take (x.length / 2) x) (drop (x.length / 2) x)) ∧
  C (fun x => [foldl xor false x]) ∧
  (∀ f b, C f → C b → C (fun x => take (b x).length (f x))) ∧
  (∀ f b, C f → C b → C (fun x => drop (b x).length (f x))) ∧
  (∀ c t e, C c → C t → C e → C (fun x => if headD (c x) false then t x else e x))

/-- Bitvector combinators belong to the enriched bitvector algebra. -/
def H3 : Prop :=
  let E (F : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b : Bool, P (fun x => b :: x)) →
      P tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => replicate (x.length * x.length) false) →
      (∀ l : List Bool, P (fun _ => l)) → P (fun x => [headD x false]) → P reverse →
      P (fun x => take (x.length / 2) x) → P (fun x => drop (x.length / 2) x) →
      P (fun x => zipWith xor (take (x.length / 2) x) (drop (x.length / 2) x)) →
      P (fun x => zipWith and (take (x.length / 2) x) (drop (x.length / 2) x)) →
      P (fun x => [foldl xor false x]) →
      (∀ f b, P f → P b → P (fun x => take (b x).length (f x))) →
      (∀ f b, P f → P b → P (fun x => drop (b x).length (f x))) →
      (∀ c t e, P c → P t → P e → P (fun x => if headD (c x) false then t x else e x)) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if headD x false then t x else e x)) →
      (∀ b s bd, P b → P s → P bd → P (fun x => foldr (fun c a => take (bd x).length (s (c :: delimit a ++ x))) (take (bd x).length (b x)) x)) →
      P F
  (∀ b (c : Bool), E b → E (fun x => replicate (b x).length c)) ∧
  (∀ f, E f → E (fun x => (f x).map not)) ∧
  (∀ f g, E f → E g → E (fun x => zipWith xor (f x) (g x))) ∧
  (∀ f g, E f → E g → E (fun x => zipWith and (f x) (g x))) ∧
  (∀ f, E f → E (fun x => [foldl or false (f x)])) ∧
  (∀ f, E f → E (fun x => [foldl and true (f x)]))

/-- Polynomial-length bounded iteration belongs to the enriched bitvector algebra. -/
def H4 : Prop :=
  let E (F : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b : Bool, P (fun x => b :: x)) →
      P tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => replicate (x.length * x.length) false) →
      (∀ l : List Bool, P (fun _ => l)) → P (fun x => [headD x false]) → P reverse →
      P (fun x => take (x.length / 2) x) → P (fun x => drop (x.length / 2) x) →
      P (fun x => zipWith xor (take (x.length / 2) x) (drop (x.length / 2) x)) →
      P (fun x => zipWith and (take (x.length / 2) x) (drop (x.length / 2) x)) →
      P (fun x => [foldl xor false x]) →
      (∀ f b, P f → P b → P (fun x => take (b x).length (f x))) →
      (∀ f b, P f → P b → P (fun x => drop (b x).length (f x))) →
      (∀ c t e, P c → P t → P e → P (fun x => if headD (c x) false then t x else e x)) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if headD x false then t x else e x)) →
      (∀ b s bd, P b → P s → P bd → P (fun x => foldr (fun c a => take (bd x).length (s (c :: delimit a ++ x))) (take (bd x).length (b x)) x)) →
      P F
  (∀ it b s bd, E it → E b → E s → E bd → E (fun x => foldr (fun c a => take (bd x).length (s (c :: delimit a ++ x))) (take (bd x).length (b x)) (it x))) ∧
  (∀ n b s bd, E n → E b → E s → E bd → E (fun x => Nat.iterate (fun a => take (bd x).length (s (delimit a ++ x))) (n x).length (take (bd x).length (b x))))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨D, G, hG_full, hsum⟩
    ⟨hconst, hhead, hrev, hht, hhd, hxor, hand, hpar, htake, hdrop, hcond⟩
    ⟨hrep, hnot, hzxor, hzand, hany, hall⟩ ⟨hfold, hiter⟩
  let C (F : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b : Bool, P (fun x => b :: x)) →
      P tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => replicate (x.length * x.length) false) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if headD x false then t x else e x)) →
      (∀ b s bd, P b → P s → P bd → P (fun x => foldr (fun c a => take (bd x).length (s (c :: delimit a ++ x))) (take (bd x).length (b x)) x)) →
      P F
  let E (F : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b : Bool, P (fun x => b :: x)) →
      P tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => replicate (x.length * x.length) false) →
      (∀ l : List Bool, P (fun _ => l)) → P (fun x => [headD x false]) → P reverse →
      P (fun x => take (x.length / 2) x) → P (fun x => drop (x.length / 2) x) →
      P (fun x => zipWith xor (take (x.length / 2) x) (drop (x.length / 2) x)) →
      P (fun x => zipWith and (take (x.length / 2) x) (drop (x.length / 2) x)) →
      P (fun x => [foldl xor false x]) →
      (∀ f b, P f → P b → P (fun x => take (b x).length (f x))) →
      (∀ f b, P f → P b → P (fun x => drop (b x).length (f x))) →
      (∀ c t e, P c → P t → P e → P (fun x => if headD (c x) false then t x else e x)) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) →
      (∀ t e, P t → P e → P (fun x => if headD x false then t x else e x)) →
      (∀ b s bd, P b → P s → P bd → P (fun x => foldr (fun c a => take (bd x).length (s (c :: delimit a ++ x))) (take (bd x).length (b x)) x)) →
      P F
  have hG_E : E G := by
    refine hG_full E
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₀)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₁)
      (fun b P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₂ b)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₃)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₄)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₅)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₆)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₇)
      (fun l P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₈ l)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₉)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₁₀)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₁₁)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₁₂)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec => a₁₅)
      (fun f b hf hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
        tk f b (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
               (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec))
      (fun f b hf hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
        dr f b (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
               (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec))
      (fun c t e hc ht he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
        cnd c t e (hc P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
                  (ht P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
                  (he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec))
      hrep hnot hzxor hzand hany hall hfold hiter
      (fun g f hg hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
        cmp g f (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
                (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec))
      (fun f g hf hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
        app f g (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
                (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec))
      (fun t e ht he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec =>
        br t e (ht P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec)
               (he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ tk dr cnd cmp app br rec))
  have hG_C : C G :=
    hG_E C
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec => a₀)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec => a₁)
      (fun b P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec => a₂ b)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec => a₃)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec => a₄)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec => a₅)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec => a₆)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec => a₇)
      hconst hhead hrev hht hhd hxor hand hpar htake hdrop hcond
      (fun g f hg hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec =>
        cmp g f (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec)
                (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec))
      (fun f g hf hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec =>
        app f g (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec)
                (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec))
      (fun t e ht he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec =>
        br t e (ht P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec)
               (he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec))
      (fun base step bound hb hs hbd P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec =>
        rec base step bound
          (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec)
          (hs P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec)
          (hbd P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ cmp app br rec))
  exact ⟨D, G, hG_C, hsum⟩

end OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1
