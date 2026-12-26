import OMAReductions.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `Erdos78.erdos_78.variants.li.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1`
(a sumset extractor in the rich bitvector algebra) to:
- `H1`: existence of a bounded-time 8-register bit-memory RAM program computing
  a flat-source factor-3 sumset extractor on `Fin w → Bool`, and
- `H2`: every bounded-time 8-register bit-memory RAM program compiles into the
  rich bitvector algebra.
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Finset BitstringEncoding
open List (replicate zipWith foldr foldl tail reverse take drop headD)

private lemma toFn_injOn (w : ℕ) :
    Set.InjOn (fun (u : List Bool) (j : Fin w) => u.getD j.val false) {u : List Bool | u.length = w} := by
  intro u hu v hv h
  apply List.ext_getElem (hu.trans hv.symm)
  intro i hi _
  have hiu : i < w := hu ▸ hi
  have hij := congrFun h ⟨i, hiu⟩
  simpa [List.getD, hi, hu ▸ hi, hv ▸ hiu] using hij

private lemma ofFn_xor_eq_zipWith {w : ℕ} (u v : List Bool) (hu : u.length = w) (hv : v.length = w) :
    List.ofFn (fun j : Fin w => Bool.xor (u.getD j.val false) (v.getD j.val false)) = zipWith Bool.xor u v := by
  apply List.ext_getElem
  · simp [hu, hv]
  · intro i hi₁ hi₂
    have hiw : i < w := by simpa using hi₁
    have hiu : i < u.length := hu.symm ▸ hiw
    have hiv : i < v.length := hv.symm ▸ hiw
    simp [List.getD, hiu, hiv]

/-- Existence of a polynomial-time 8-register bit-memory RAM program computing
a flat-source factor-3 sumset extractor on `Fin w → Bool`. -/
def H1 : Prop :=
  ∃ D K : ℕ, ∃ p : List (ℕ × ℕ × ℕ × ℕ),
    ∀ᶠ w : ℕ in atTop, ∀ T : Finset (Fin w → Bool),
      T.card = w ^ D →
      ∀ c : Bool, T.card ^ 2 ≤ 3 * ((T ×ˢ T).filter (fun z =>
        (let cap := w ^ K + w
         ((List.range cap).foldl (fun s _ =>
           match p[s.1]? with
           | none => s
           | some (o, d, a, b) =>
             let ra := s.2.1.getD (a % 8) 0
             let rb := s.2.1.getD (b % 8) 0
             let wr v := (s.1 + 1, s.2.1.set (d % 8) (min v cap), s.2.2)
             match o with
             | 0 => wr a
             | 1 => wr (ra + rb)
             | 2 => wr (ra - rb)
             | 3 => wr (ra * rb)
             | 4 => wr (ra / rb)
             | 5 => wr (ra % rb)
             | 6 => wr (if ra ≤ rb then 1 else 0)
             | 7 => wr (if s.2.2.getD ra false then 1 else 0)
             | 8 => (s.1 + 1, s.2.1, s.2.2.set (s.2.1.getD (d % 8) 0) (ra ≠ 0))
             | _ => (if ra = 0 then min b p.length else s.1 + 1, s.2.1, s.2.2))
           (0, w :: replicate 7 0, List.ofFn (fun j => Bool.xor (z.1 j) (z.2 j)) ++ replicate cap false)).2.2.headD false) = c)).card

/-- Every polynomial-time 8-register bit-memory RAM program belongs to the
rich bitvector algebra. -/
def H2 : Prop :=
  ∀ (K : ℕ) (p : List (ℕ × ℕ × ℕ × ℕ)), let F := List Bool → List Bool
  ∀ P : F → Prop, let L (f : F) x := (f x).length; let U n := replicate n false
  let h x := headD x false; let A o := ∀ f g, P f → P g → P fun x => U (o (L f x) (L g x))
  let B (k : F → F → F) := ∀ f g, P f → P g → P (k f g)
  P id → (∀ l, P fun _ => l) → P delimit →
  P (fun x => (undelimit x).elim [] Prod.fst) → P (fun x => (undelimit x).elim [] Prod.snd) →
  B (fun f b x => take (L b x) (f x)) → B (fun f b x => drop (L b x) (f x)) →
  (∀ c t e, P c → P t → P e → P fun x => if h (c x) then t x else e x) →
  (∀ b c, P b → P fun x => replicate (L b x) c) →
  B (fun f g x => zipWith xor (f x) (g x)) → B (fun f g x => zipWith and (f x) (g x)) →
  B (fun f g x => [decide (L f x ≤ L g x)]) → A (· * ·) → A (· / ·) → A (· % ·) →
  (∀ v i b, P v → P i → P b → P fun x => (v x).set (L i x) (h (b x))) →
  (∀ n b s d, P n → P b → P s → P d → P fun x => (List.range (L n x)).foldl (fun a i => take (L d x) (s (delimit (U i) ++ delimit a ++ x))) (take (L d x) (b x))) →
  (∀ f, P f → P fun x => Nat.bits (L f x)) →
  (∀ b d, P b → P d → P fun x => U (min (foldr (fun t a => 2 * a + if t then 1 else 0) 0 (b x)) (L d x))) →
  (∀ g f, P g → P f → P fun x => g (f x)) → B (fun f g x => f x ++ g x) →
  P fun x => let c := x.length ^ K + x.length; [((List.range c).foldl (fun s _ =>
    match p[s.1]? with
    | none => s
    | some (o, d, a, b) =>
      let ra := s.2.1.getD (a % 8) 0; let rb := s.2.1.getD (b % 8) 0; let w v := (s.1 + 1, s.2.1.set (d % 8) (min v c), s.2.2)
      match o with
      | 0 => w a | 1 => w (ra + rb) | 2 => w (ra - rb) | 3 => w (ra * rb) | 4 => w (ra / rb) | 5 => w (ra % rb)
      | 6 => w (if ra ≤ rb then 1 else 0) | 7 => w (if s.2.2.getD ra false then 1 else 0)
      | 8 => (s.1 + 1, s.2.1, s.2.2.set (s.2.1.getD (d % 8) 0) (ra ≠ 0))
      | _ => (if ra = 0 then min b p.length else s.1 + 1, s.2.1, s.2.2)) (0, x.length :: replicate 7 0, x ++ U c)).2.2.headD false]

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨D, K, p, hsum⟩ hcomp
  let G : List Bool → List Bool := fun x =>
    let c := x.length ^ K + x.length
    [((List.range c).foldl (fun s _ =>
      match p[s.1]? with
      | none => s
      | some (o, d, a, b) =>
        let ra := s.2.1.getD (a % 8) 0
        let rb := s.2.1.getD (b % 8) 0
        let w v := (s.1 + 1, s.2.1.set (d % 8) (min v c), s.2.2)
        match o with
        | 0 => w a
        | 1 => w (ra + rb)
        | 2 => w (ra - rb)
        | 3 => w (ra * rb)
        | 4 => w (ra / rb)
        | 5 => w (ra % rb)
        | 6 => w (if ra ≤ rb then 1 else 0)
        | 7 => w (if s.2.2.getD ra false then 1 else 0)
        | 8 => (s.1 + 1, s.2.1, s.2.2.set (s.2.1.getD (d % 8) 0) (ra ≠ 0))
        | _ => (if ra = 0 then min b p.length else s.1 + 1, s.2.1, s.2.2))
      (0, x.length :: replicate 7 0, x ++ replicate c false)).2.2.headD false]
  refine ⟨D, G, ?_, ?_⟩
  · intro P h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    exact hcomp K p P h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  · filter_upwards [hsum] with w hw
    intro T hT hTc c
    let toFn (u : List Bool) (j : Fin w) : Bool := u.getD j.val false
    let T' : Finset (Fin w → Bool) := T.image toFn
    have hinj : Set.InjOn toFn (T : Set (List Bool)) := fun a ha b hb => toFn_injOn w (hT a ha) (hT b hb)
    have hT'c : T'.card = w ^ D := (card_image_of_injOn hinj).trans hTc
    have hbase := hw T' hT'c c
    have himg : ((T' ×ˢ T').filter (fun z =>
        (let cap := w ^ K + w
         ((List.range cap).foldl (fun s _ =>
           match p[s.1]? with
           | none => s
           | some (o, d, a, b) =>
             let ra := s.2.1.getD (a % 8) 0
             let rb := s.2.1.getD (b % 8) 0
             let wr v := (s.1 + 1, s.2.1.set (d % 8) (min v cap), s.2.2)
             match o with
             | 0 => wr a
             | 1 => wr (ra + rb)
             | 2 => wr (ra - rb)
             | 3 => wr (ra * rb)
             | 4 => wr (ra / rb)
             | 5 => wr (ra % rb)
             | 6 => wr (if ra ≤ rb then 1 else 0)
             | 7 => wr (if s.2.2.getD ra false then 1 else 0)
             | 8 => (s.1 + 1, s.2.1, s.2.2.set (s.2.1.getD (d % 8) 0) (ra ≠ 0))
             | _ => (if ra = 0 then min b p.length else s.1 + 1, s.2.1, s.2.2))
           (0, w :: replicate 7 0, List.ofFn (fun j => Bool.xor (z.1 j) (z.2 j)) ++ replicate cap false)).2.2.headD false) = c)) =
        ((T ×ˢ T).filter (fun z => headD (G (zipWith Bool.xor z.1 z.2)) false = c)).image
          (fun z => (toFn z.1, toFn z.2)) := by
      ext p'
      rcases p' with ⟨p1, p2⟩
      simp only [T', mem_filter, mem_product, mem_image, Prod.exists]
      constructor
      · rintro ⟨⟨⟨u, hu, hp1⟩, ⟨v, hv, hp2⟩⟩, hcol⟩
        refine ⟨u, v, ⟨⟨hu, hv⟩, ?_⟩, Prod.ext hp1 hp2⟩
        have hlen : (zipWith Bool.xor u v).length = w := by simp [hT u hu, hT v hv]
        have hvec : List.ofFn (fun j : Fin w => Bool.xor (toFn u j) (toFn v j)) = zipWith Bool.xor u v :=
          ofFn_xor_eq_zipWith u v (hT u hu) (hT v hv)
        rw [← hp1, ← hp2] at hcol
        dsimp only [G]
        rw [show ∀ b : Bool, headD [b] false = b from fun _ => rfl, hlen, ← hvec]
        exact hcol
      · rintro ⟨u, v, ⟨⟨hu, hv⟩, hcol⟩, hp⟩
        have hp1 : toFn u = p1 := congrArg Prod.fst hp
        have hp2 : toFn v = p2 := congrArg Prod.snd hp
        refine ⟨⟨⟨u, hu, hp1⟩, ⟨v, hv, hp2⟩⟩, ?_⟩
        have hlen : (zipWith Bool.xor u v).length = w := by simp [hT u hu, hT v hv]
        have hvec : List.ofFn (fun j : Fin w => Bool.xor (toFn u j) (toFn v j)) = zipWith Bool.xor u v :=
          ofFn_xor_eq_zipWith u v (hT u hu) (hT v hv)
        rw [← hp1, ← hp2]
        dsimp only [G] at hcol
        rw [show ∀ b : Bool, headD [b] false = b from fun _ => rfl, hlen, ← hvec] at hcol
        exact hcol
    have hcard_le : ((T' ×ˢ T').filter (fun z =>
        (let cap := w ^ K + w
         ((List.range cap).foldl (fun s _ =>
           match p[s.1]? with
           | none => s
           | some (o, d, a, b) =>
             let ra := s.2.1.getD (a % 8) 0
             let rb := s.2.1.getD (b % 8) 0
             let wr v := (s.1 + 1, s.2.1.set (d % 8) (min v cap), s.2.2)
             match o with
             | 0 => wr a
             | 1 => wr (ra + rb)
             | 2 => wr (ra - rb)
             | 3 => wr (ra * rb)
             | 4 => wr (ra / rb)
             | 5 => wr (ra % rb)
             | 6 => wr (if ra ≤ rb then 1 else 0)
             | 7 => wr (if s.2.2.getD ra false then 1 else 0)
             | 8 => (s.1 + 1, s.2.1, s.2.2.set (s.2.1.getD (d % 8) 0) (ra ≠ 0))
             | _ => (if ra = 0 then min b p.length else s.1 + 1, s.2.1, s.2.2))
           (0, w :: replicate 7 0, List.ofFn (fun j => Bool.xor (z.1 j) (z.2 j)) ++ replicate cap false)).2.2.headD false) = c)).card ≤
        ((T ×ˢ T).filter (fun z => headD (G (zipWith Bool.xor z.1 z.2)) false = c)).card := by
      rw [himg]
      exact card_image_le
    rw [hTc, ← hT'c]
    exact hbase.trans (Nat.mul_le_mul_left 3 hcard_le)

end OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
