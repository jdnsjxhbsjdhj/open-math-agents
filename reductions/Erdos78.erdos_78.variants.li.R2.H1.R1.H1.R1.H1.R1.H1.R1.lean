import OMAReductions.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `Erdos78.erdos_78.variants.li.R2.H1.R1.H1.R1.H1.R1.H1`
separating:
- `H1`: existence of a flat-source factor-3 sumset extractor in the rich
  arithmetic, random-access bitvector, indexed-loop, and binary/unary
  conversion algebra,
- `H2`: unary-length comparison and arithmetic (`lenLe`, `lenMul`, `lenDiv`,
  `lenMod`) belong to the full algebra,
- `H3`: random-access bit update (`setBit`) and indexed bounded loops
  (`forIdx`) belong to the full algebra,
- `H4`: binary/unary conversions (`Nat.bits`, `binToUnaryBound`) belong to
  the full algebra.
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Finset BitstringEncoding
open List (replicate zipWith foldr foldl tail reverse take drop headD)

/-- Explicit factor-3 flat-source sumset extractor in the rich arithmetic,
indexed-loop, and random-access bitvector algebra. -/
def H1 : Prop :=
  ∃ D : ℕ, ∃ G : List Bool → List Bool,
    (∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → (∀ l, P (fun _ => l)) → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) →
      P (fun x => (undelimit x).elim [] Prod.snd) →
      (∀ f b, P f → P b → P (fun x => take (b x).length (f x))) →
      (∀ f b, P f → P b → P (fun x => drop (b x).length (f x))) →
      (∀ c t e, P c → P t → P e → P (fun x => if headD (c x) false then t x else e x)) →
      (∀ b c, P b → P (fun x => replicate (b x).length c)) →
      (∀ f g, P f → P g → P (fun x => zipWith xor (f x) (g x))) →
      (∀ f g, P f → P g → P (fun x => zipWith and (f x) (g x))) →
      (∀ f g, P f → P g → P (fun x => [decide ((f x).length ≤ (g x).length)])) →
      (∀ f g, P f → P g → P (fun x => replicate ((f x).length * (g x).length) false)) →
      (∀ f g, P f → P g → P (fun x => replicate ((f x).length / (g x).length) false)) →
      (∀ f g, P f → P g → P (fun x => replicate ((f x).length % (g x).length) false)) →
      (∀ v i b, P v → P i → P b → P (fun x => (v x).set (i x).length (headD (b x) false))) →
      (∀ n b s bd, P n → P b → P s → P bd → P (fun x => (List.range (n x).length).foldl (fun a i => take (bd x).length (s (delimit (replicate i false) ++ delimit a ++ x))) (take (bd x).length (b x)))) →
      (∀ f, P f → P (fun x => Nat.bits (f x).length)) →
      (∀ b bd, P b → P bd → P (fun x => replicate (min (foldr (fun bit a => 2 * a + if bit then 1 else 0) 0 (b x)) (bd x).length) false)) →
      (∀ g f, P g → P f → P (fun x => g (f x))) →
      (∀ f g, P f → P g → P (fun x => f x ++ g x)) → P G) ∧
    ∀ᶠ w : ℕ in atTop, ∀ T : Finset (List Bool),
      (∀ a ∈ T, a.length = w) → T.card = w ^ D →
      ∀ c : Bool, T.card ^ 2 ≤ 3 * ((T ×ˢ T).filter (fun z =>
        headD (G (zipWith Bool.xor z.1 z.2)) false = c)).card

/-- Unary-length comparison and arithmetic belong to the full algebra. -/
def H2 : Prop :=
  let F (G : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b, P (fun x => b :: x)) → P tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) → P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => replicate (x.length * x.length) false) → (∀ l, P (fun _ => l)) →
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
      (∀ t e, P t → P e → P (fun x => if headD x false then t x else e x)) → P G
  (∀ f g, F f → F g → F (fun x => [decide ((f x).length ≤ (g x).length)])) ∧
  (∀ f g, F f → F g → F (fun x => replicate ((f x).length * (g x).length) false)) ∧
  (∀ f g, F f → F g → F (fun x => replicate ((f x).length / (g x).length) false)) ∧
  (∀ f g, F f → F g → F (fun x => replicate ((f x).length % (g x).length) false))

/-- Random-access bit update and indexed bounded loops belong to the full algebra. -/
def H3 : Prop :=
  let F (G : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b, P (fun x => b :: x)) → P tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) → P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => replicate (x.length * x.length) false) → (∀ l, P (fun _ => l)) →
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
      (∀ t e, P t → P e → P (fun x => if headD x false then t x else e x)) → P G
  (∀ v i b, F v → F i → F b → F (fun x => (v x).set (i x).length (headD (b x) false))) ∧
  (∀ n b s bd, F n → F b → F s → F bd → F (fun x => (List.range (n x).length).foldl (fun a i => take (bd x).length (s (delimit (replicate i false) ++ delimit a ++ x))) (take (bd x).length (b x))))

/-- Binary/unary conversions belong to the full algebra. -/
def H4 : Prop :=
  let F (G : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b, P (fun x => b :: x)) → P tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) → P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => replicate (x.length * x.length) false) → (∀ l, P (fun _ => l)) →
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
      (∀ t e, P t → P e → P (fun x => if headD x false then t x else e x)) → P G
  (∀ f, F f → F (fun x => Nat.bits (f x).length)) ∧
  (∀ b bd, F b → F bd → F (fun x => replicate (min (foldr (fun bit a => 2 * a + if bit then 1 else 0) 0 (b x)) (bd x).length) false))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨D, G, hG, hsum⟩ ⟨hle, hmul, hdiv, hmod⟩ ⟨hset, hfor⟩ ⟨hu2b, hb2u⟩
  let F (H : List Bool → List Bool) : Prop :=
    ∀ P : (List Bool → List Bool) → Prop,
      P (fun x => x) → P (fun _ => []) → (∀ b, P (fun x => b :: x)) → P tail → P delimit →
      P (fun x => (undelimit x).elim [] Prod.fst) → P (fun x => (undelimit x).elim [] Prod.snd) →
      P (fun x => replicate (x.length * x.length) false) → (∀ l, P (fun _ => l)) →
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
      (∀ t e, P t → P e → P (fun x => if headD x false then t x else e x)) → P H
  have hG_full : F G := by
    refine hG F
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br => a₀)
      (fun l P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br => a₈ l)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br => a₄)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br => a₅)
      (fun P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br => a₆)
      (fun f b hf hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
        tk f b (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
               (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br))
      (fun f b hf hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
        dr f b (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
               (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br))
      (fun c t e hc ht he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
        cnd c t e (hc P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
                  (ht P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
                  (he P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br))
      (fun b c hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
        rep b c (hb P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br))
      (fun f g hf hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
        zx f g (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
               (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br))
      (fun f g hf hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
        za f g (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
               (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br))
      hle hmul hdiv hmod hset hfor hu2b hb2u
      (fun g f hg hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
        cmp g f (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
                (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br))
      (fun f g hf hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br =>
        app f g (hf P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br)
                (hg P a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ tk dr cnd rep mp zx za anyf allf fr it cmp app br))
  exact ⟨D, G, hG_full, hsum⟩

end OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1_H1_R1
