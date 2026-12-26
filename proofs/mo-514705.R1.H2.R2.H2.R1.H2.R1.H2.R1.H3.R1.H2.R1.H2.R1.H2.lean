import OMAReductions.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Source: reductions/mo-514705.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.lean
-- Credit: @bigdegenenergy

/-!
Direct proof of `mo-514705.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2`:
cube total with two common points and exactly two dead points `k₁, k₂ ∈ M`.

We pair the cube halves into 8-tuples `(q, tf₁ q, tf₂ q, tf₁ (tf₂ q), p, tf₁ p, tf₂ p, tf₁ (tf₂ p))`
where `p = swap (tf₁ (tf₂ q))` shares `I ∪ {ι k₁, ι k₂}` with `q.1`, and split on:
* Case B (`{k₁, k₂} ∈ D`): WLOG `k₁ ∈ R, k₂ ∉ R`, giving `-12 + 24 + 2 - 4 > 0`.
* Case A1 (`{k₁, k₂} ∉ D`, one of `k₁, k₂ ∈ R`): gives `-12 + 24 + 2 + 0 > 0`.
* Case A2 (`{k₁, k₂} ∉ D`, `k₁, k₂ ∉ R`): exact 4-tuple and 8-tuple bounds over `tab` plus a
  fast branch-and-bound check for `0 ≤ xs(P) ≤ 1` when `{ι k₁, ι k₂} ∉ D`.
-/
open Finset

/-- Popcount below 64, by table. -/
private def pcT : ℕ := 45832594422234749298105850410103375650784739062395034443511311641156132086032
private def pc (t : ℕ) : ℕ := Nat.land (Nat.shiftRight pcT (Nat.mul 4 t)) 15
private def bt (M t : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight M t) 1) 1

/-- Adjoin all the sets `a ∩ t`. -/
private def ins (vp vn : ℕ → ℕ) (t : ℕ) (k : List ℕ → ℕ → ℕ → ℕ → Bool) :
    List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | [], L, M, p, q => k L M p q
  | a :: as, L, M, p, q =>
    cond (bt M (Nat.land a t)) (ins vp vn t k as L M p q)
      (ins vp vn t k as (Nat.land a t :: L) (Nat.lor M (Nat.shiftLeft 1 (Nat.land a t)))
        (Nat.add p (vp (Nat.land a t))) (Nat.add q (vn (Nat.land a t))))

/-- Branch and bound over the families that are closed under intersection. -/
private def srch (vp vn : ℕ → ℕ) (leaf : ℕ → Bool) :
    List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, M, p, q, _ => cond (Nat.ble q p) true (leaf M)
  | t :: r, L, M, p, q, rn =>
    cond (Nat.ble (Nat.add q rn) p) true
      (cond (bt M t) (srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t))))
        (cond (srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t))))
          (ins vp vn t (fun L M p q => srch vp vn leaf r L M p q
              (Nat.sub rn (Nat.sub (vn t) (vp t))))
            (t :: L) L M p q) false))

/-- Start with a list of sets. -/
private def initL (vp vn : ℕ → ℕ) (ok : ℕ → Bool) (k : List ℕ → ℕ → ℕ → ℕ → Bool) :
    List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | [], L, M, p, q => k L M p q
  | a :: as, L, M, p, q =>
    cond (ok a) (initL vp vn ok k as (a :: L) (Nat.lor M (Nat.shiftLeft 1 a))
      (Nat.add p (vp a)) (Nat.add q (vn a))) (initL vp vn ok k as L M p q)

private def restL (vp vn : ℕ → ℕ) (ok : ℕ → Bool) (k : List ℕ → ℕ → Bool) :
    List ℕ → List ℕ → ℕ → Bool
  | [], r, rn => k r rn
  | a :: as, r, rn =>
    cond (ok a) (restL vp vn ok k as (a :: r) (Nat.add rn (Nat.sub (vn a) (vp a))))
      (restL vp vn ok k as r rn)

/-- The sets below 64, small sets first. -/
private def ord : List ℕ := [0, 32, 16, 8, 4, 2, 1, 48, 40, 36, 34, 33, 24, 20, 18, 17, 12, 10, 9, 6, 5, 3, 56, 52, 50, 49, 44, 42, 41, 38, 37, 35, 28, 26, 25, 22, 21, 19, 14, 13, 11, 7, 60, 58, 57, 54, 53, 51, 46, 45, 43, 39, 30, 29, 27, 23, 15, 62, 61, 59, 55, 47, 31, 63]

private def run (vp vn : ℕ → ℕ) (leaf ok0 ok1 : ℕ → Bool) (p0 q0 : ℕ) : Bool :=
  initL vp vn ok0 (fun L M p q => restL vp vn ok1 (fun r rn => srch vp vn leaf r L M p q rn) ord [] 0)
    ord [] 0 p0 q0

private def tab : List ℕ := [
  18446462603027874071, 18446603331926294807, 18446462605175226647, 18374966859431739671,
  18410715272395686167, 18374966861562511127, 17361641481391112471, 17870283317111226647,
  17361641483285950967, 14757395259826700567, 16140901060200956183, 14757395261115190751,
  12297829383904755991, 13835058050987262231, 12297829384620583871, 18446744069414650135,
  18446744069431427351, 18446744069415698711, 18446744069432475927, 18446744069414912279,
  18446744069431689495, 18446744069415960855, 18446744069414781207, 18446744069431558423,
  18446744069415829783, 18446744069415043351, 18446744069414654231, 18446744069431431447,
  18446744069415702807, 18446744069414916375, 18446744069414785303, 18446744069414651159,
  18446744069431428375, 18446744069415699735, 18446744069414913303, 18446744069414782231,
  18446744069414655255, 18446744069414650647, 18446744069431427863, 18446744069415699223,
  18446744069414912791, 18446744069414781719, 18446744069414654743, 18446744069414651671,
  18446744069414650199, 18446744069431427415, 18446744069415698775, 18446744069414912343,
  18446744069414781271, 18446744069414654295, 18446744069414651223, 18446744069414650711,
  18446744069414650167, 18446744069431427383, 18446744069415698743, 18446744069414912311,
  18446744069414781239, 18446744069414654263, 18446744069414651191, 18446744069414650679,
  18446744069414650231, 18446744069414650143, 18446744069431427359, 18446744069415698719,
  18446744069414912287, 18446744069414781215, 18446744069414654239, 18446744069414651167,
  18446744069414650655, 18446744069414650207, 18446744069414650175, 18374686488244846871,
  18410433810303746327, 18374826126221639447, 17361376571850555671, 17870001855019286807,
  17361500747945079287, 14757170086717227287, 16140619598109016343, 14757254525774319071,
  12297641739646861591, 13834776588895322391, 12297688649279712191, 18446462607322710295,
  18446463706834338071, 18446462676042187031, 18446463775553814807, 18446462624502579479,
  18446463724014207255, 18446462693222056215, 18446462615912644887, 18446463715424272663,
  18446462684632121623, 18446462633092514071, 18446462607322714391, 18446463706834342167,
  18446462676042191127, 18446462624502583575, 18446462615912648983, 18446462607322711319,
  18446463706834339095, 18446462676042188055, 18446462624502580503, 18446462615912645911,
  18446462607322715415, 18446462607322710807, 18446463706834338583, 18446462676042187543,
  18446462624502579991, 18446462615912645399, 18446462607322714903, 18446462607322711831,
  18446462607322710359, 18446463706834338135, 18446462676042187095, 18446462624502579543,
  18446462615912644951, 18446462607322714455, 18446462607322711383, 18446462607322710871,
  18446462607322710327, 18446463706834338103, 18446462676042187063, 18446462624502579511,
  18446462615912644919, 18446462607322714423, 18446462607322711351, 18446462607322710839,
  18446462607322710391, 18446462607322710303, 18446463706834338079, 18446462676042187039,
  18446462624502579487, 18446462615912644895, 18446462607322714399, 18446462607322711327,
  18446462607322710815, 18446462607322710367, 18446462607322710335, 17294086460214997271,
  17798506111406571287, 17325612688414470647, 14699973491827002647, 16069123854496300823,
  14721366466243710431, 12249977910571674391, 13763280845282606871, 12261800589749103551,
  18374966863709994775, 18375248338686705431, 18374966932429471511, 18375248407406182167,
  18374966880889863959, 18375248355866574615, 18374966949609340695, 18374966872299929367,
  18375248347276640023, 18374966941019406103, 18374966889479798551, 18374966863711043351,
  18375248338687754007, 18374966932430520087, 18374966880890912535, 18374966872300977943,
  18374966863710256919, 18375248338686967575, 18374966932429733655, 18374966880890126103,
  18374966872300191511, 18374966863711305495, 18374966863710125847, 18375248338686836503,
  18374966932429602583, 18374966880889995031, 18374966872300060439, 18374966863711174423,
  18374966863710387991, 18374966863709994839, 18375248338686705495, 18374966932429471575,
  18374966880889864023, 18374966872299929431, 18374966863711043415, 18374966863710256983,
  18374966863710125911, 18374966863709994807, 18375248338686705463, 18374966932429471543,
  18374966880889863991, 18374966872299929399, 18374966863711043383, 18374966863710256951,
  18374966863710125879, 18374966863709994871, 18374966863709994783, 18375248338686705439,
  18374966932429471519, 18374966880889863967, 18374966872299929375, 18374966863711043359,
  18374966863710256927, 18374966863710125855, 18374966863709994847, 18374966863709994815,
  13889313189205754327, 15055798476219740663, 14180934510959250911, 11574427658387300791,
  12749955467006046711, 11721368634464644031, 17361641485433434615, 17361922960410145271,
  17361642584945062391, 17361924059921773047, 17361641502613303799, 17361922977590014455,
  17361642602124931575, 17361641494023369207, 17361922969000079863, 17361642593534996983,
  17361641511203238391, 17361641485450211831, 17361922960426922487, 17361642584961839607,
  17361641502630081015, 17361641494040146423, 17361641485433696759, 17361922960410407415,
  17361642584945324535, 17361641502613565943, 17361641494023631351, 17361641485450473975,
  17361641485433565687, 17361922960410276343, 17361642584945193463, 17361641502613434871,
  17361641494023500279, 17361641485450342903, 17361641485433827831, 17361641485433435639,
  17361922960410146295, 17361642584945063415, 17361641502613304823, 17361641494023370231,
  17361641485450212855, 17361641485433697783, 17361641485433566711, 17361641485433435127,
  17361922960410145783, 17361642584945062903, 17361641502613304311, 17361641494023369719,
  17361641485450212343, 17361641485433697271, 17361641485433566199, 17361641485433436151,
  17361641485433434623, 17361922960410145279, 17361642584945062399, 17361641502613303807,
  17361641494023369215, 17361641485450211839, 17361641485433696767, 17361641485433565695,
  17361641485433435647, 17361641485433435135, 9838263510273460639, 10145709244835286495,
  9991986377554373567, 14757395263262674399, 14757676738239385055, 14757396362774302175,
  14757677837751012831, 14757395331982151135, 14757676806958861791, 14757396431493778911,
  14757395271852608991, 14757676746829319647, 14757396371364236767, 14757395340572085727,
  14757395263279451615, 14757676738256162271, 14757396362791079391, 14757395331998928351,
  14757395271869386207, 14757395263263722975, 14757676738240433631, 14757396362775350751,
  14757395331983199711, 14757395271853657567, 14757395263280500191, 14757395263262805471,
  14757676738239516127, 14757396362774433247, 14757395331982282207, 14757395271852740063,
  14757395263279582687, 14757395263263854047, 14757395263262678495, 14757676738239389151,
  14757396362774306271, 14757395331982155231, 14757395271852613087, 14757395263279455711,
  14757395263263727071, 14757395263262809567, 14757395263262674911, 14757676738239385567,
  14757396362774302687, 14757395331982151647, 14757395271852609503, 14757395263279452127,
  14757395263263723487, 14757395263262805983, 14757395263262679007, 14757395263262674431,
  14757676738239385087, 14757396362774302207, 14757395331982151167, 14757395271852609023,
  14757395263279451647, 14757395263263723007, 14757395263262805503, 14757395263262678527,
  14757395263262674943, 12297829386768067519, 12298110861744778175, 12297830486279695295,
  12298111961256405951, 12297829455487544255, 12298110930464254911, 12297830554999172031,
  12297829403947936703, 12298110878924647359, 12297830503459564479, 12297829472667413439,
  12297829386784844735, 12298110861761555391, 12297830486296472511, 12297829455504321471,
  12297829403964713919, 12297829386769116095, 12298110861745826751, 12297830486280743871,
  12297829455488592831, 12297829403948985279, 12297829386785893311, 12297829386768329663,
  12298110861745040319, 12297830486279957439, 12297829455487806399, 12297829403948198847,
  12297829386785106879, 12297829386769378239, 12297829386768071615, 12298110861744782271,
  12297830486279699391, 12297829455487548351, 12297829403947940799, 12297829386784848831,
  12297829386769120191, 12297829386768333759, 12297829386768068543, 12298110861744779199,
  12297830486279696319, 12297829455487545279, 12297829403947937727, 12297829386784845759,
  12297829386769117119, 12297829386768330687, 12297829386768072639, 12297829386768067583,
  12298110861744778239, 12297830486279695359, 12297829455487544319, 12297829403947936767,
  12297829386784844799, 12297829386769116159, 12297829386768329727, 12297829386768071679,
  12297829386768068607]
/-- Number of members of `M` that contain `k`, and the size of `M`. -/
private def inn (M k : ℕ) : ℕ := ord.foldr (fun s a => cond (bt M s) (Nat.add (Nat.land (Nat.shiftRight s k) 1) a) a) 0
private def tot (M : ℕ) : ℕ := ord.foldr (fun s a => cond (bt M s) (Nat.succ a) a) 0
private def ng (M k : ℕ) : Bool := Nat.blt (tot M) (Nat.mul 2 (inn M k))
private def zm (M i : ℕ) : ℕ := (List.range i).foldr (fun k a => cond (ng M k) (Nat.add (Nat.shiftLeft 1 k) a) a) 0
private def sin (M : ℕ) : ℕ := inn M 0 + inn M 1 + inn M 2 + inn M 3 + inn M 4 + inn M 5
private def xx (M : ℕ) : ℕ := 6 * tot M + 6 - 2 * sin M
private def tri (A : ℕ) (l : List ℕ) : ℕ := l.foldr (fun t a => cond (bt A t) (Nat.land t a) a) 63

open Finset

private theorem land_lt {a t N : ℕ} (h : a < N) : Nat.land a t < N :=
  lt_of_le_of_lt (Nat.and_le_left (n := a) (m := t)) h

private theorem bt_iff (M t : ℕ) : bt M t = M.testBit t := by
  have h1 : bt M t = Nat.beq ((M >>> t) &&& 1) 1 := rfl
  rw [h1, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (M >>> t) with h | h <;> rw [h] <;> rfl

private theorem bt_or (M c s : ℕ) :
    bt (Nat.lor M (Nat.shiftLeft 1 c)) s = true ↔ bt M s = true ∨ s = c := by
  rw [bt_iff, bt_iff]
  change ((M ||| 1 <<< c).testBit s) = true ↔ _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  rw [Bool.or_eq_true, decide_eq_true_iff, @eq_comm _ c s]

/-- The bookkeeping of the search. -/
private structure St (vp vn : ℕ → ℕ) (p0 q0 : ℕ) (b : ℕ → Bool) (L : List ℕ) (M p q : ℕ) : Prop where
  mem : ∀ a ∈ L, a < 64 ∧ b a = true
  bit : ∀ s, bt M s = true ↔ s ∈ L
  nd : L.Nodup
  hp : p = p0 + (L.map vp).sum
  hq : q = q0 + (L.map vn).sum

private theorem St.cons {vp vn p0 q0 b L M p q} (h : St vp vn p0 q0 b L M p q) {c : ℕ} (hc : c < 64)
    (hb : b c = true) (hn : ¬ bt M c = true) :
    St vp vn p0 q0 b (c :: L) (Nat.lor M (Nat.shiftLeft 1 c)) (Nat.add p (vp c)) (Nat.add q (vn c)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨hc, hb⟩
    · exact h.mem a ha
  · intro s
    rw [bt_or, h.bit, List.mem_cons, or_comm]
  · exact List.nodup_cons.mpr ⟨fun h' => hn ((h.bit c).mpr h'), h.nd⟩
  · have := h.hp
    simp only [List.map_cons, List.sum_cons, Nat.add_eq]
    omega
  · have := h.hq
    simp only [List.map_cons, List.sum_cons, Nat.add_eq]
    omega

private theorem ins_sound {vp vn p0 q0 b} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    {t : ℕ} (hbt : b t = true) {k} {C : Prop} {L0 : List ℕ}
    (hk : ∀ L M p q, L0 ⊆ L → k L M p q = true → St vp vn p0 q0 b L M p q → C) :
    ∀ as L M p q, (∀ a ∈ as, a < 64 ∧ b a = true) → L0 ⊆ L → ins vp vn t k as L M p q = true →
      St vp vn p0 q0 b L M p q → C := by
  intro as
  induction as with
  | nil => intro L M p q _ h0 h hS; exact hk L M p q h0 h hS
  | cons a as ih =>
    intro L M p q ha h0 h hS
    obtain ⟨h1, h2⟩ := ha a List.mem_cons_self
    have h3 : ∀ a ∈ as, a < 64 ∧ b a = true := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    rw [ins] at h
    cases hc : bt M (Nat.land a t) with
    | true => rw [hc] at h; exact ih L M p q h3 h0 h hS
    | false =>
      rw [hc] at h
      exact ih _ _ _ _ h3 (fun x hx => List.mem_cons_of_mem _ (h0 hx)) h
        (hS.cons (land_lt h1) (hcl a t h2 hbt) (by rw [hc]; exact Bool.false_ne_true))

/-- The members of `t :: L` contain `t` itself after the insertion. -/
private theorem ins_mem {vp vn p0 q0 b} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    {t : ℕ} (ht : t < 64) (hbt : b t = true) {k} {C : Prop} {L : List ℕ} {M p q}
    (hS : St vp vn p0 q0 b L M p q) (hn : bt M t = false)
    (h : ins vp vn t k (t :: L) L M p q = true)
    (hk : ∀ L' M p q, L ⊆ L' → t ∈ L' → k L' M p q = true → St vp vn p0 q0 b L' M p q → C) : C := by
  have e : Nat.land t t = t := Nat.and_self t
  rw [ins, e, hn] at h
  refine ins_sound hcl hbt (L0 := t :: L) (fun L' M' p' q' h0 h1 h2 => hk L' M' p' q'
    (fun x hx => h0 (List.mem_cons_of_mem _ hx)) (h0 List.mem_cons_self) h1 h2) L _ _ _ _ hS.mem
    (List.Subset.refl _) h (hS.cons ht hbt (by rw [hn]; exact Bool.false_ne_true))

private def valf (vp vn : ℕ → ℕ) (b : ℕ → Bool) : ℤ :=
  ∑ s ∈ range 64, if b s = true then ((vp s : ℤ) - vn s) else 0

private theorem prune {vp vn p0 q0 b L M p q} (hS : St vp vn p0 q0 b L M p q) (r : List ℕ) (rn : ℕ)
    (hr : (r.map fun t => vn t - vp t).sum ≤ rn)
    (H : ∀ s < 64, b s = true → s ∈ L ∨ s ∈ r ∨ vn s ≤ vp s) (h : q + rn ≤ p) :
    0 ≤ (p0 : ℤ) - q0 + valf vp vn b := by
  have h1 : (p : ℤ) - q = p0 - q0 + ∑ s ∈ L.toFinset, ((vp s : ℤ) - vn s) := by
    rw [List.sum_toFinset _ hS.nd, hS.hp, hS.hq]
    have : ∀ l : List ℕ, (l.map fun s => ((vp s : ℤ) - vn s)).sum = ((l.map vp).sum : ℕ) - ((l.map vn).sum : ℕ) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
    rw [this]; push_cast; ring
  have h2 : ∑ s ∈ r.toFinset, ((vn s - vp s : ℕ) : ℤ) ≤ rn := by
    have h3 : ∀ l : List ℕ, ∑ s ∈ l.toFinset, (vn s - vp s) ≤ (l.map fun t => vn t - vp t).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases ha : a ∈ l.toFinset
        · rw [insert_eq_of_mem ha]; omega
        · rw [sum_insert ha]; omega
    have := (h3 r).trans hr
    exact_mod_cast this
  have h3 : ∑ s ∈ L.toFinset, ((vp s : ℤ) - vn s) - ∑ s ∈ r.toFinset, ((vn s - vp s : ℕ) : ℤ)
      ≤ valf vp vn b := by
    have hL : L.toFinset ⊆ range 64 := fun s hs => mem_range.mpr (hS.mem s (List.mem_toFinset.mp hs)).1
    have e1 : ∑ s ∈ L.toFinset, ((vp s : ℤ) - vn s) =
        ∑ s ∈ range 64, if s ∈ L then ((vp s : ℤ) - vn s) else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [List.mem_toFinset, mem_filter, mem_range]
      exact ⟨fun h => ⟨(hS.mem s h).1, h⟩, fun h => h.2⟩
    have e2 : ∑ s ∈ range 64, (if s ∈ r then ((vn s - vp s : ℕ) : ℤ) else 0) ≤
        ∑ s ∈ r.toFinset, ((vn s - vp s : ℕ) : ℤ) := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun s hs => List.mem_toFinset.mpr (mem_filter.mp hs).2)
        fun _ _ _ => Int.natCast_nonneg _
    rw [e1]
    refine le_trans (sub_le_sub_left e2 _) ?_
    rw [← sum_sub_distrib, valf]
    refine sum_le_sum fun s hs => ?_
    have hs' := mem_range.mp hs
    by_cases hb : b s = true
    · rw [if_pos hb]
      rcases H s hs' hb with h | h | h
      · rw [if_pos h]; split_ifs <;> omega
      · rw [if_pos h]; split_ifs <;> omega
      · split_ifs <;> omega
    · rw [if_neg hb, if_neg fun h => hb (hS.mem s h).2]
      split_ifs <;> omega
  have h4 : (q : ℤ) + rn ≤ p := by exact_mod_cast h
  linarith

private theorem srch_sound {vp vn p0 q0 b} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    {leaf : ℕ → Bool} {K : ℕ → Prop} (hK : ∀ s, K s → vn s ≤ vp s) :
    ∀ (r L : List ℕ) (M p q rn : ℕ), (∀ t ∈ r, t < 64) → (r.map fun t => vn t - vp t).sum ≤ rn →
      (∀ s < 64, b s = true → s ∈ L ∨ s ∈ r ∨ K s) →
      srch vp vn leaf r L M p q rn = true → St vp vn p0 q0 b L M p q →
      0 ≤ (p0 : ℤ) - q0 + valf vp vn b ∨
        ∃ (L : List ℕ) (M : ℕ), leaf M = true ∧ (∀ a ∈ L, a < 64 ∧ b a = true) ∧ (∀ s, bt M s = true ↔ s ∈ L) ∧
          ∀ s < 64, b s = true → s ∈ L ∨ K s := by
  intro r
  induction r with
  | nil =>
    intro L M p q rn _ _ H h hS
    rw [srch] at h
    cases hc : Nat.ble q p with
    | true =>
      left
      refine prune hS [] 0 (by simp) (fun s hs hb => ?_) (by simpa using Nat.le_of_ble_eq_true hc)
      rcases H s hs hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hK s h))
    | false =>
      rw [hc] at h
      refine Or.inr ⟨L, M, h, hS.mem, hS.bit, fun s hs hb => ?_⟩
      rcases H s hs hb with h | h | h
      · exact Or.inl h
      · exact absurd h List.not_mem_nil
      · exact Or.inr h
  | cons t r ih =>
    intro L M p q rn hr hrn H h hS
    rw [srch] at h
    have hr' : ∀ t ∈ r, t < 64 := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    have hrn' : (r.map fun t => vn t - vp t).sum ≤ Nat.sub rn (Nat.sub (vn t) (vp t)) := by
      rw [List.map_cons, List.sum_cons] at hrn
      change _ ≤ rn - (vn t - vp t)
      omega
    cases hc : Nat.ble (Nat.add q rn) p with
    | true =>
      left
      refine prune hS (t :: r) rn hrn (fun s hs hb => ?_) (Nat.le_of_ble_eq_true hc)
      rcases H s hs hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hK s h))
    | false =>
      rw [hc] at h
      cases hm : bt M t with
      | true =>
        rw [hm] at h
        refine ih L M p q _ hr' hrn' (fun s hs hb => ?_) h hS
        rcases H s hs hb with h | h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl ((hS.bit _).mp hm)
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      | false =>
        rw [hm] at h
        change cond (srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t)))) _ false = true at h
        cases h1 : srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t))) with
        | false => rw [h1] at h; exact absurd h Bool.false_ne_true
        | true =>
          rw [h1] at h
          by_cases hb : b t = true
          · refine ins_mem hcl (hr t List.mem_cons_self) hb hS hm h fun L' M' p' q' h2 h3 h4 h5 =>
              ih L' M' p' q' _ hr' hrn' (fun s hs hb => ?_) h4 h5
            rcases H s hs hb with h | h | h
            · exact Or.inl (h2 h)
            · rcases List.mem_cons.mp h with rfl | h
              · exact Or.inl h3
              · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          · refine ih L M p q _ hr' hrn' (fun s hs hb' => ?_) h1 hS
            rcases H s hs hb' with h | h | h
            · exact Or.inl h
            · rcases List.mem_cons.mp h with rfl | h
              · exact absurd hb' hb
              · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)

private theorem initL_sound {vp vn p0 q0 b} {ok : ℕ → Bool} {k} {C : Prop} :
    ∀ as L M p q, (∀ a ∈ as, a < 64 ∧ a ∉ L) → as.Nodup → (∀ a ∈ as, ok a = true → b a = true) →
      initL vp vn ok k as L M p q = true → St vp vn p0 q0 b L M p q →
      (∀ L' M p q, L ⊆ L' → (∀ a ∈ as, ok a = true → a ∈ L') → k L' M p q = true →
        St vp vn p0 q0 b L' M p q → C) → C := by
  intro as
  induction as with
  | nil => intro L M p q _ _ _ h hS hk; exact hk L M p q (List.Subset.refl _) (by simp) h hS
  | cons a as ih =>
    intro L M p q ha hnd hok h hS hk
    rw [initL] at h
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hnd
    have hok' : ∀ a ∈ as, ok a = true → b a = true := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    cases hc : ok a with
    | true =>
      rw [hc] at h
      obtain ⟨h1, h2⟩ := ha a List.mem_cons_self
      refine ih _ _ _ _ (fun x hx => ⟨(ha x (List.mem_cons_of_mem _ hx)).1, fun h' => ?_⟩) n2 hok' h
        (hS.cons h1 (hok a List.mem_cons_self hc) fun h' => h2 ((hS.bit a).mp h')) ?_
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact n1 hx
        · exact (ha x (List.mem_cons_of_mem _ hx)).2 h'
      · intro L' M' p' q' h3 h4 h5 h6
        refine hk L' M' p' q' (fun x hx => h3 (List.mem_cons_of_mem _ hx)) (fun x hx hx' => ?_) h5 h6
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h3 List.mem_cons_self
        · exact h4 x hx hx'
    | false =>
      rw [hc] at h
      refine ih _ _ _ _ (fun x hx => ha x (List.mem_cons_of_mem _ hx)) n2 hok' h hS ?_
      intro L' M' p' q' h3 h4 h5 h6
      refine hk L' M' p' q' h3 (fun x hx hx' => ?_) h5 h6
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hc] at hx'; exact absurd hx' Bool.false_ne_true
      · exact h4 x hx hx'

private theorem restL_sound {vp vn : ℕ → ℕ} {ok : ℕ → Bool} {k} {C : Prop} :
    ∀ as r rn, (∀ a ∈ as, a < 64) → (∀ a ∈ r, a < 64) → (r.map fun t => vn t - vp t).sum ≤ rn →
      restL vp vn ok k as r rn = true →
      (∀ r' rn, r ⊆ r' → (∀ a ∈ as, ok a = true → a ∈ r') → (∀ a ∈ r', a < 64) →
        (r'.map fun t => vn t - vp t).sum ≤ rn → k r' rn = true → C) → C := by
  intro as
  induction as with
  | nil => intro r rn _ h1 h2 h hk; exact hk r rn (List.Subset.refl _) (by simp) h1 h2 h
  | cons a as ih =>
    intro r rn ha h1 h2 h hk
    rw [restL] at h
    have ha' : ∀ a ∈ as, a < 64 := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    cases hc : ok a with
    | true =>
      rw [hc] at h
      refine ih _ _ ha' (fun x hx => ?_) ?_ h ?_
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ha _ List.mem_cons_self
        · exact h1 x hx
      · rw [List.map_cons, List.sum_cons]
        change _ ≤ rn + (vn a - vp a)
        omega
      · intro r' rn' h3 h4 h5 h6 h7
        refine hk r' rn' (fun x hx => h3 (List.mem_cons_of_mem _ hx)) (fun x hx hx' => ?_) h5 h6 h7
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h3 List.mem_cons_self
        · exact h4 x hx hx'
    | false =>
      rw [hc] at h
      refine ih _ _ ha' h1 h2 h ?_
      intro r' rn' h3 h4 h5 h6 h7
      refine hk r' rn' h3 (fun x hx hx' => ?_) h5 h6 h7
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hc] at hx'; exact absurd hx' Bool.false_ne_true
      · exact h4 x hx hx'

private theorem ord_all : ∀ s < 64, s ∈ ord := by decide +kernel
private theorem ord_lt : ∀ s ∈ ord, s < 64 := by decide +kernel
private theorem ord_nd : ord.Nodup := by decide +kernel

private theorem run_sound {vp vn : ℕ → ℕ} {leaf ok0 ok1 : ℕ → Bool} {p0 q0 : ℕ} {b : ℕ → Bool}
    {K : ℕ → Prop} (h : run vp vn leaf ok0 ok1 p0 q0 = true)
    (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    (hK : ∀ s, K s → vn s ≤ vp s) (h0 : ∀ s < 64, ok0 s = true → b s = true)
    (h1 : ∀ s < 64, b s = true → ok0 s = true ∨ ok1 s = true ∨ K s) :
    0 ≤ (p0 : ℤ) - q0 + valf vp vn b ∨
      ∃ M, leaf M = true ∧ ∀ s < 64, (bt M s = true → b s = true) ∧ (b s = true → bt M s = true ∨ K s) := by
  rw [run] at h
  refine initL_sound (vp := vp) (vn := vn) (p0 := p0) (q0 := q0) (b := b) ord [] 0 p0 q0
    (fun a ha => ⟨ord_lt a ha, List.not_mem_nil⟩) ord_nd (fun a ha => h0 a (ord_lt a ha)) h
    ⟨by simp, fun s => by simp [bt_iff], List.nodup_nil, by simp, by simp⟩ ?_
  intro L M p q _ h2 h3 h4
  refine restL_sound ord [] 0 ord_lt (by simp) (by simp) h3 ?_
  intro r rn _ h5 h6 h7 h8
  have H : ∀ s < 64, b s = true → s ∈ L ∨ s ∈ r ∨ K s := by
    intro s hs hb
    rcases h1 s hs hb with h | h | h
    · exact Or.inl (h2 s (ord_all s hs) h)
    · exact Or.inr (Or.inl (h5 s (ord_all s hs) h))
    · exact Or.inr (Or.inr h)
  rcases srch_sound hcl hK r L M p q rn h6 h7 H h8 h4 with h | ⟨L', M', a1, a2, a3, a4⟩
  · exact Or.inl h
  · exact Or.inr ⟨M', a1, fun s hs => ⟨fun h => (a2 s ((a3 s).mp h)).2, fun h => (a4 s hs h).imp (a3 s).mpr id⟩⟩

/-- The search for the negative families, with the sets in `I` present and the sets in `O` absent. -/
private def runA (I O : ℕ) : Bool :=
  run (fun _ => 6) (fun t => 2 * pc t) (fun M => tab.elem M)
    (fun t => cond (Nat.ble (pc t) 1) true (bt I t))
    (fun t => cond (Nat.ble 2 (pc t)) (cond (bt I t) false (cond (bt O t) false true)) false) 0 0
private def ngs (M : ℕ) : ℕ := (List.range 6).foldr (fun k a => cond (ng M k) (tot M + a) a) 0
private def ngi (M : ℕ) : ℕ := (List.range 6).foldr (fun k a => cond (ng M k) (2 * inn M k + a) a) 0
private def kt2 (M : ℕ) : Bool := bt M 63 && Nat.blt (6 * tot M) (2 * sin M) && Nat.ble (2 * sin M) (6 * tot M + 6) &&
  (List.range 6).all (fun j => bt M (2 ^ j)) && Nat.ble (4 * sin M + ngs M) (12 * tot M + ngi M)

set_option maxHeartbeats 40000000 in
set_option maxHeartbeats 20000000 in
private theorem kA1 : runA 0 (2 ^ 61 + 2 ^ 62) = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem kA2 : runA (2 ^ 61) (2 ^ 62) = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem kA3 : runA (2 ^ 62) (2 ^ 61) = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem kA4 : runA (2 ^ 60 + 2 ^ 61 + 2 ^ 62) 0 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
private theorem kLow : (List.range 63).all (fun l => run (fun _ => pc l) (fun t => 2 * pc t) (fun _ => false)
    (fun t => cond (Nat.ble (pc t) 1) (Nat.beq (Nat.land t l) t) false)
    (fun t => cond (Nat.ble 2 (pc t)) (Nat.beq (Nat.land t l) t) false) 0 0) = true := by decide +kernel

private theorem k2 : tab.all kt2 = true := by decide +kernel

private theorem kc : ∀ M ∈ tab, ∃ j < 6, ∀ s < 64, bt M s = true → bt s j = false → pc s ≤ 2 := by decide +kernel

/-- Signed count of `j`. -/
private def EE (b : ℕ → Bool) (j : ℕ) : ℤ :=
  ∑ s ∈ range 64, if b s = true then (if bt s j = true then -1 else 1) else 0

private theorem pc_card : ∀ s < 64, pc s = ((range 6).filter fun j => bt s j = true).card := by decide +kernel
private theorem pc_and : ∀ z < 64, ∀ s < 64, (∑ j ∈ range 6, if bt z j = true then (if bt s j = true then (-1 : ℤ) else 1) else 0)
    = (pc z : ℤ) - 2 * (pc (Nat.land s z) : ℤ) := by decide +kernel
private theorem land_eq : ∀ s < 64, ∀ l < 64, (∀ j < 6, bt s j = true → bt l j = true) → Nat.land s l = s := by
  decide +kernel
private theorem pc_mono : ∀ s < 64, pc s ≤ 6 := by decide +kernel
private theorem pc_one : ∀ t < 64, pc t = 1 → ∃ j < 6, t = 2 ^ j := by decide +kernel
private theorem pc_zero : ∀ t < 64, pc t = 0 → t = 0 := by decide +kernel
private theorem bt_pow : ∀ j < 6, ∀ i < 6, bt (2 ^ j) i = true → i = j := by decide +kernel
private theorem bt_pow' : ∀ j < 6, bt (2 ^ j) j = true := by decide +kernel
private theorem all6 {p : ℕ → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) :
    ∀ j < 6, p j := by
  intro j hj
  interval_cases j <;> assumption

private def zz (g : ℕ → Bool) (i : ℕ) : ℕ :=
  (List.range i).foldr (fun k a => cond (g k) (Nat.add (Nat.shiftLeft 1 k) a) a) 0

private theorem zz_spec (g : ℕ → Bool) : ∀ i ≤ 6, zz g i < 2 ^ i ∧ ∀ j, bt (zz g i) j = true ↔ j < i ∧ g j = true := by
  have key : ∀ i, zz g i < 2 ^ i ∧ ∀ j, bt (zz g i) j = true ↔ j < i ∧ g j = true := by
    intro i
    induction i with
    | zero => exact ⟨by simp [zz], fun j => by simp [zz, bt_iff]⟩
    | succ i ih =>
      have aux : ∀ (l : List ℕ) (c : ℕ), l.foldr (fun k a => cond (g k) (Nat.add (Nat.shiftLeft 1 k) a) a) c =
          l.foldr (fun k a => cond (g k) (Nat.add (Nat.shiftLeft 1 k) a) a) 0 + c := by
        intro l c
        induction l with
        | nil => simp
        | cons x l ih =>
          rw [List.foldr_cons, List.foldr_cons, ih]
          cases g x
          · rfl
          · exact (Nat.add_assoc _ _ _).symm
      have e : zz g (i + 1) = zz g i + cond (g i) (2 ^ i) 0 := by
        rw [zz, List.range_succ, List.foldr_append, aux, List.foldr_cons, List.foldr_nil]
        have h : cond (g i) (Nat.add (Nat.shiftLeft 1 i) 0) 0 = cond (g i) (2 ^ i) 0 := by
          have h' : Nat.add (Nat.shiftLeft 1 i) 0 = 2 ^ i := Nat.one_shiftLeft i
          rw [h']
        rw [h, zz]
      obtain ⟨h1, h2⟩ := ih
      rw [e]
      cases hg : g i with
      | false =>
        refine ⟨by rw [pow_succ]; simp only [cond_false]; omega, fun j => ?_⟩
        rw [cond_false, Nat.add_zero, h2]
        constructor
        · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
        · rintro ⟨a, b⟩
          refine ⟨?_, b⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp a with h | rfl
          · exact h
          · rw [hg] at b; exact absurd b Bool.false_ne_true
      | true =>
        refine ⟨by rw [pow_succ]; simp only [cond_true]; omega, fun j => ?_⟩
        rw [cond_true, bt_iff, Nat.add_comm]
        rcases lt_trichotomy j i with h | rfl | h
        · rw [Nat.testBit_two_pow_add_gt h, ← bt_iff, h2]
          exact ⟨fun h' => ⟨by omega, h'.2⟩, fun h' => ⟨h, h'.2⟩⟩
        · rw [Nat.testBit_two_pow_add_eq, ← bt_iff]
          refine ⟨fun _ => ⟨by omega, hg⟩, fun _ => ?_⟩
          cases hb : bt (zz g j) j with
          | false => rfl
          | true => exact absurd ((h2 j).mp hb).1 (lt_irrefl _)
        · rw [Nat.testBit_lt_two_pow]
          · exact ⟨fun h' => absurd h' Bool.false_ne_true, fun h' => absurd h'.1 (by omega)⟩
          · calc 2 ^ i + zz g i < 2 ^ i + 2 ^ i := by omega
              _ = 2 ^ (i + 1) := by rw [pow_succ]; ring
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
  exact fun i _ => key i

/-- A family of subsets of six labelled points, closed under intersection; `rho` are the points which
represent an atom. -/
private structure Cod (b : ℕ → Bool) (rho : Finset ℕ) : Prop where
  cl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true
  zero : b 0 = true
  sub : rho ⊆ range 6
  live : ∀ j ∈ rho, b (2 ^ j) = true ∨ ∀ s < 64, b s = true → ¬ bt s j = true
  dead : ∀ j < 6, j ∉ rho → ∀ s < 64, b s = true → ¬ bt s j = true

private theorem Cod.mask {b rho} (h : Cod b rho) : ∃ l < 64, (∀ j < 6, bt l j = true ↔ b (2 ^ j) = true) ∧
    (∀ s < 64, b s = true → Nat.land s l = s) ∧ pc l ≤ rho.card := by
  obtain ⟨hl, hz⟩ := zz_spec (fun j => b (2 ^ j)) 6 le_rfl
  generalize zz (fun j => b (2 ^ j)) 6 = l at hl hz
  have hb : ∀ j < 6, bt l j = b (2 ^ j) := fun j hj => by
    rw [Bool.eq_iff_iff, hz]
    exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  norm_num at hl
  have hr : ∀ j < 6, ∀ s < 64, b s = true → bt s j = true → j ∈ rho ∧ b (2 ^ j) = true := by
    intro j hj s hs hbs hsj
    by_cases hjr : j ∈ rho
    · refine ⟨hjr, ?_⟩
      rcases h.live j hjr with h' | h'
      · exact h'
      · exact absurd hsj (h' s hs hbs)
    · exact absurd hsj (h.dead j hj hjr s hs hbs)
  refine ⟨l, hl, fun j hj => by rw [hb j hj], fun s hs hbs => ?_, ?_⟩
  · exact land_eq s hs l hl fun j hj hsj => by rw [hb j hj]; exact (hr j hj s hs hbs hsj).2
  · rw [pc_card l hl]
    refine card_le_card fun j hj => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    have h1' := mem_range.mp h1
    rw [hb j h1'] at h2
    exact (hr j h1' (2 ^ j) (by interval_cases j <;> norm_num) h2 (bt_pow' j h1')).1

/-- Sum of the signed counts over the representatives. -/
private theorem Cod.sum {b rho} (h : Cod b rho) :
    ∑ j ∈ rho, EE b j = ∑ s ∈ range 64, if b s = true then ((rho.card : ℤ) - 2 * pc s) else 0 := by
  simp only [EE]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.mp hs
  split_ifs with hb
  · have h1 : ∑ j ∈ rho, (if bt s j = true then (-1 : ℤ) else 1) =
        ∑ j ∈ rho, (1 - 2 * (if bt s j = true then (1 : ℤ) else 0)) :=
      sum_congr rfl fun j _ => by split_ifs <;> norm_num
    rw [h1, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const, pc_card s hs']
    have h2 : rho.filter (fun j => bt s j = true) = (range 6).filter fun j => bt s j = true := by
      ext j
      simp only [mem_filter]
      refine ⟨fun h' => ⟨h.sub h'.1, h'.2⟩, fun h' => ⟨?_, h'.2⟩⟩
      by_contra hj
      exact h.dead j (mem_range.mp h'.1) hj s hs' hb h'.2
    rw [h2]
    simp
  · simp

private theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq
private theorem beq_iff' {a b : ℕ} : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq

private theorem sing_of {b : ℕ → Bool} {l : ℕ} (h0 : b 0 = true) (hl : ∀ j < 6, bt l j = true ↔ b (2 ^ j) = true)
    (t : ℕ) (ht : t < 64) (h1 : pc t ≤ 1) (h2 : Nat.land t l = t) : b t = true := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
  · rw [pc_zero t ht h]; exact h0
  · obtain ⟨j, hj, rfl⟩ := pc_one t ht h
    refine (hl j hj).mp ?_
    have h3 := bt_pow' j hj
    rw [← h2, bt_iff] at h3
    change ((2 ^ j &&& l).testBit j) = true at h3
    rw [Nat.testBit_and, Bool.and_eq_true] at h3
    rw [bt_iff]
    exact h3.2

private theorem nope : ∀ s < 64, ¬ bt 0 s = true := by decide +kernel
private theorem mem61 : ∀ s < 64, bt (2 ^ 61) s = true → s = 61 := by decide +kernel
private theorem mem62 : ∀ s < 64, bt (2 ^ 62) s = true → s = 62 := by decide +kernel
private theorem mem2 : ∀ s < 64, bt (2 ^ 61 + 2 ^ 62) s = true → s = 61 ∨ s = 62 := by decide +kernel
private theorem mem3 : ∀ s < 64, bt (2 ^ 60 + 2 ^ 61 + 2 ^ 62) s = true → s = 60 ∨ s = 61 ∨ s = 62 := by decide +kernel

private theorem runA_sound {b : ℕ → Bool} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    (h1 : ∀ s < 64, pc s ≤ 1 → b s = true) (I O : ℕ) (hr : runA I O = true)
    (hI : ∀ s < 64, bt I s = true → b s = true) (hO : ∀ s < 64, bt O s = true → b s = false) :
    0 ≤ valf (fun _ => 6) (fun t => 2 * pc t) b ∨ ∃ M ∈ tab, ∀ s < 64, b s = bt M s := by
  rcases run_sound (b := b) (K := fun _ => False) hr hcl (fun _ h => h.elim)
    (fun s hs hs' => by
      cases hc : Nat.ble (pc s) 1 with
      | false => rw [hc] at hs'; exact hI s hs hs'
      | true => exact h1 s hs (ble_iff.mp hc))
    (fun s hs hb => by
      rcases Nat.lt_or_ge (pc s) 2 with h' | h'
      · left; rw [ble_iff.mpr (show pc s ≤ 1 by omega)]; rfl
      · cases ci : bt I s with
        | true => left; cases Nat.ble (pc s) 1 <;> rfl
        | false =>
          right; left
          have co : bt O s = false := by
            rw [← Bool.not_eq_true]; intro h; rw [hO s hs h] at hb; exact Bool.false_ne_true hb
          rw [ble_iff.mpr h', co]; rfl) with h5 | ⟨M, h5, h6⟩
  · left; simpa using h5
  · refine Or.inr ⟨M, List.elem_iff.mp h5, fun s hs => ?_⟩
    have := h6 s hs
    rw [Bool.eq_iff_iff]
    exact ⟨fun h' => (this.2 h').resolve_right id, this.1⟩

/-- The classification of the families with negative total. -/
private theorem classify {b rho} (h : Cod b rho) (hneg : ∑ j ∈ rho, EE b j < 0) :
    ∃ M ∈ tab, ∀ s < 64, b s = bt M s := by
  obtain ⟨l, hl, h1, h2, h3⟩ := h.mask
  rw [h.sum] at hneg
  have h4 : ∑ s ∈ range 64, (if b s = true then ((pc l : ℤ) - 2 * pc s) else 0) < 0 := by
    refine lt_of_le_of_lt (sum_le_sum fun s _ => ?_) hneg
    have : (pc l : ℤ) ≤ rho.card := by exact_mod_cast h3
    split_ifs <;> linarith
  by_cases h63 : l = 63
  · subst h63
    have hl' : ∀ s < 64, Nat.land s 63 = s := by decide +kernel
    have R := runA_sound h.cl (fun s hs hs' => sing_of h.zero h1 s hs hs' (hl' s hs))
    have R' : 0 ≤ valf (fun _ => 6) (fun t => 2 * pc t) b ∨ ∃ M ∈ tab, ∀ s < 64, b s = bt M s := by
      cases c2 : b 62 with
      | false =>
        cases c1 : b 61 with
        | false =>
          refine R _ _ kA1 (fun s hs hm => absurd hm (nope s hs)) fun s hs hm => ?_
          rcases mem2 s hs hm with rfl | rfl
          · exact c1
          · exact c2
        | true =>
          exact R _ _ kA2 (fun s hs hm => (mem61 s hs hm).symm ▸ c1) fun s hs hm => (mem62 s hs hm).symm ▸ c2
      | true =>
        cases c1 : b 61 with
        | false =>
          exact R _ _ kA3 (fun s hs hm => (mem62 s hs hm).symm ▸ c2) fun s hs hm => (mem61 s hs hm).symm ▸ c1
        | true =>
          refine R _ _ kA4 (fun s hs hm => ?_) fun s hs hm => absurd hm (nope s hs)
          rcases mem3 s hs hm with rfl | rfl | rfl
          · exact h.cl 61 62 c1 c2
          · exact c1
          · exact c2
    rcases R' with h5 | h5
    · exfalso
      rw [valf] at h5
      have e : pc 63 = 6 := by decide +kernel
      rw [e] at h4
      push_cast at h5 h4
      linarith
    · exact h5
  · exfalso
    have hk := List.all_eq_true.mp kLow l (List.mem_range.mpr (by omega))
    rcases run_sound (b := b) (K := fun _ => False) hk h.cl (fun _ h => h.elim)
      (fun s hs hs' => by
        cases hc : Nat.ble (pc s) 1 with
        | false => rw [hc] at hs'; exact absurd hs' Bool.false_ne_true
        | true => rw [hc] at hs'; exact sing_of h.zero h1 s hs (ble_iff.mp hc) (beq_iff'.mp hs'))
      (fun s hs hb => by
        have h7 := beq_iff'.mpr (h2 s hs hb)
        rcases Nat.lt_or_ge (pc s) 2 with h' | h'
        · left
          rw [ble_iff.mpr (show pc s ≤ 1 by omega)]
          exact h7
        · right; left
          rw [ble_iff.mpr h']
          exact h7) with h5 | ⟨M, h5, _⟩
    · rw [valf] at h5
      push_cast at h5 h4
      linarith
    · exact absurd h5 Bool.false_ne_true

private theorem fold_sum (c : ℕ → Bool) (F : ℕ → ℕ) (l : List ℕ) (hl : l.Nodup) :
    l.foldr (fun s a => cond (c s) (F s + a) a) 0 = ∑ s ∈ l.toFinset, if c s = true then F s else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
    rw [List.foldr_cons, ih h2, List.toFinset_cons, sum_insert (by simpa using h1)]
    cases c a <;> simp

private theorem ord_fin : ord.toFinset = range 64 := by decide +kernel

private theorem tot_eq (M : ℕ) : tot M = ∑ s ∈ range 64, if bt M s = true then 1 else 0 := by
  rw [← ord_fin, ← fold_sum (bt M) (fun _ => 1) ord ord_nd, tot]
  congr 1
  funext s a
  cases bt M s
  · rfl
  · change a + 1 = 1 + a
    omega

private theorem inn_eq (M j : ℕ) :
    inn M j = ∑ s ∈ range 64, if bt M s = true then (if bt s j = true then 1 else 0) else 0 := by
  rw [← ord_fin, ← fold_sum (bt M) (fun s => if bt s j = true then 1 else 0) ord ord_nd, inn]
  congr 1
  funext s a
  cases bt M s
  · rfl
  · change ((s >>> j) &&& 1) + a = _ + a
    congr 1
    have h : bt s j = Nat.beq ((s >>> j) &&& 1) 1 := rfl
    rw [h, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (s >>> j) with h | h <;> rw [h] <;> rfl

private theorem EE_eq {b : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, b s = bt M s) (j : ℕ) :
    EE b j = (tot M : ℤ) - 2 * inn M j := by
  rw [tot_eq, inn_eq, EE]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [h s (mem_range.mp hs)]
  split_ifs <;> norm_num

private theorem ng_iff {b : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, b s = bt M s) (j : ℕ) :
    ng M j = true ↔ EE b j < 0 := by
  rw [EE_eq h, ng, Nat.blt, Nat.ble_eq]
  change tot M + 1 ≤ 2 * inn M j ↔ _
  omega

private theorem six_sum (F : ℕ → ℤ) : ∑ j ∈ range 6, F j = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 := by
  simp [sum_range_succ]

private theorem EE_sum {b : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, b s = bt M s) :
    ∑ j ∈ range 6, EE b j = 6 * (tot M : ℤ) - 2 * sin M := by
  rw [six_sum, EE_eq h, EE_eq h, EE_eq h, EE_eq h, EE_eq h, EE_eq h, sin]
  push_cast
  ring


private theorem range_nd (n : ℕ) : (List.range n).Nodup := List.nodup_range
private theorem range_fin (n : ℕ) : (List.range n).toFinset = range n := by
  ext; simp

/-- Facts of the table in terms of the signed counts. -/
private theorem facts {b : ℕ → Bool} {M : ℕ} (hM : M ∈ tab) (h : ∀ s < 64, b s = bt M s) :
    b 63 = true ∧ (∀ j < 6, b (2 ^ j) = true) ∧ 2 * ((xx M : ℕ) : ℤ) - 12 = 2 * ∑ j ∈ range 6, EE b j ∧
    0 ≤ ∑ j ∈ range 6, (if EE b j < 0 then (1 : ℤ) else 2) * EE b j := by
  have h2 := List.all_eq_true.mp k2 M hM
  simp only [kt2, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h2
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h2
  have a3' := ble_iff.mp a3
  have a5' := ble_iff.mp a5
  refine ⟨by rw [h 63 (by norm_num)]; exact a1, fun j hj => ?_, ?_, ?_⟩
  · rw [h _ (by interval_cases j <;> norm_num)]; exact a4 j hj
  · rw [EE_sum h, xx]
    push_cast [Nat.cast_sub a3']
    ring
  · have e1 : ngs M = ∑ j ∈ range 6, if ng M j = true then tot M else 0 := by
      rw [← range_fin, ← fold_sum (ng M) (fun _ => tot M) _ (range_nd 6), ngs]
    have e2 : ngi M = ∑ j ∈ range 6, if ng M j = true then 2 * inn M j else 0 := by
      rw [← range_fin, ← fold_sum (ng M) (fun k => 2 * inn M k) _ (range_nd 6), ngi]
    have e3 : ∑ j ∈ range 6, (if EE b j < 0 then (1 : ℤ) else 2) * EE b j =
        2 * ∑ j ∈ range 6, EE b j - ((ngs M : ℕ) : ℤ) + ((ngi M : ℕ) : ℤ) := by
      rw [e1, e2]
      push_cast
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have h5 := ng_iff h j
      by_cases h6 : EE b j < 0
      · rw [if_pos h6, if_pos (h5.mpr h6), if_pos (h5.mpr h6), EE_eq h]; ring
      · rw [if_neg h6, if_neg fun h' => h6 (h5.mp h'), if_neg fun h' => h6 (h5.mp h')]; ring
    rw [e3, EE_sum h]
    have : (4 * (sin M : ℤ) + ngs M) ≤ 12 * tot M + ngi M := by exact_mod_cast a5'
    linarith


section Points


variable {α : Type*} [DecidableEq α]

/-- The hypotheses on the family and on the representatives of the atoms. -/
private structure Fam (D : Finset (Finset α)) (R : Finset α) : Prop where
  zero : ∅ ∈ D
  cl : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D
  atom : ∀ k, ∃ V ∈ D, k ∈ V ∧ ∀ T ∈ D, T ⊆ V → T.Nonempty → T = V
  rep : ∀ k, ∃ r ∈ R, ∀ T ∈ D, k ∈ T ↔ r ∈ T
  uni : ∀ r ∈ R, ∀ s ∈ R, (∀ T ∈ D, r ∈ T ↔ s ∈ T) → r = s

private def ee (D : Finset (Finset α)) (Q : Finset α) (k : α) : ℤ :=
  ((D.filter fun T => T ⊆ Q ∧ k ∉ T).card : ℤ) - ((D.filter fun T => T ⊆ Q ∧ k ∈ T).card : ℤ)

private def xs (D : Finset (Finset α)) (R Q : Finset α) : ℤ := ∑ k ∈ Q.filter (· ∈ R), ee D Q k

private def emb (f : ℕ → α) (s : ℕ) : Finset α := ((range 6).filter fun j => bt s j = true).image f

private def code (D : Finset (Finset α)) (R Q : Finset α) (f : ℕ → α) (s : ℕ) : Bool :=
  decide (∃ T ∈ D, T ⊆ Q ∧ T ∩ R = emb f s)

/-- `f` lists the six points of `Q`. -/
private structure En (Q : Finset α) (f : ℕ → α) : Prop where
  inj : ∀ i < 6, ∀ j < 6, f i = f j → i = j
  img : (range 6).image f = Q

private theorem En.mem {Q : Finset α} {f} (h : En Q f) {j : ℕ} (hj : j < 6) : f j ∈ Q := by
  rw [← h.img]; exact mem_image_of_mem f (mem_range.mpr hj)

private theorem En.ex {Q : Finset α} {f} (h : En Q f) {k} (hk : k ∈ Q) : ∃ j < 6, f j = k := by
  rw [← h.img] at hk
  obtain ⟨j, hj, e⟩ := mem_image.mp hk
  exact ⟨j, mem_range.mp hj, e⟩

private theorem En.mem_emb {Q : Finset α} {f} (h : En Q f) {j : ℕ} (hj : j < 6) (s : ℕ) :
    f j ∈ emb f s ↔ bt s j = true := by
  constructor
  · intro h'
    obtain ⟨i, hi, e⟩ := mem_image.mp h'
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    rwa [← h.inj i (mem_range.mp h1) j hj e]
  · exact fun h' => mem_image_of_mem f (mem_filter.mpr ⟨mem_range.mpr hj, h'⟩)

private theorem En.emb_sub {Q : Finset α} {f} (h : En Q f) (s : ℕ) : emb f s ⊆ Q := by
  rw [← h.img]; exact image_subset_image (filter_subset _ _)

private theorem bt_land (s t j : ℕ) : bt (Nat.land s t) j = true ↔ bt s j = true ∧ bt t j = true := by
  rw [bt_iff, bt_iff, bt_iff]
  change ((s &&& t).testBit j) = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true]

private theorem En.ext {Q : Finset α} {f} (h : En Q f) {A B : Finset α} (hA : A ⊆ Q) (hB : B ⊆ Q)
    (H : ∀ j < 6, f j ∈ A ↔ f j ∈ B) : A = B := by
  ext k
  constructor
  · intro hk
    obtain ⟨j, hj, rfl⟩ := h.ex (hA hk)
    exact (H j hj).mp hk
  · intro hk
    obtain ⟨j, hj, rfl⟩ := h.ex (hB hk)
    exact (H j hj).mpr hk

private theorem En.emb_land {Q : Finset α} {f} (h : En Q f) (s t : ℕ) :
    emb f (Nat.land s t) = emb f s ∩ emb f t := by
  refine h.ext (h.emb_sub _) (inter_subset_left.trans (h.emb_sub _)) fun j hj => ?_
  rw [mem_inter, h.mem_emb hj, h.mem_emb hj, h.mem_emb hj, bt_land]

private theorem En.emb_surj {Q : Finset α} {f} (h : En Q f) {S : Finset α} (hS : S ⊆ Q) :
    ∃ s < 64, emb f s = S := by
  obtain ⟨h1, h2⟩ := zz_spec (fun j => decide (f j ∈ S)) 6 le_rfl
  refine ⟨_, by simpa using h1, h.ext (h.emb_sub _) hS fun j hj => ?_⟩
  rw [h.mem_emb hj, h2]
  simp [hj]

private theorem En.emb_inj {Q : Finset α} {f} (h : En Q f) {s t : ℕ} (hs : s < 64) (ht : t < 64)
    (e : emb f s = emb f t) : s = t := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < 6
  · rw [Bool.eq_iff_iff, ← bt_iff, ← bt_iff, ← h.mem_emb hj, ← h.mem_emb hj, e]
  · have h64 : 64 ≤ 2 ^ j := (show 64 = 2 ^ 6 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

private theorem code_iff {D : Finset (Finset α)} {R Q : Finset α} {f} {s : ℕ} :
    code D R Q f s = true ↔ ∃ T ∈ D, T ⊆ Q ∧ T ∩ R = emb f s := decide_eq_true_iff

private theorem Fam.trace {D : Finset (Finset α)} {R} (F : Fam D R) {S T} (hS : S ∈ D) (hT : T ∈ D)
    (e : S ∩ R = T ∩ R) : S = T := by
  ext k
  obtain ⟨r, hr, h⟩ := F.rep k
  rw [h S hS, h T hT]
  have : r ∈ S ∩ R ↔ r ∈ T ∩ R := by rw [e]
  simpa [hr] using this

private theorem Fam.sing {D : Finset (Finset α)} {R} (F : Fam D R) {k} (hk : {k} ∈ D) : k ∈ R := by
  obtain ⟨r, hr, h⟩ := F.rep k
  have := (h _ hk).mp (mem_singleton_self k)
  rwa [mem_singleton.mp this] at hr

private theorem code_cod {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) :
    Cod (code D R Q f) ((range 6).filter fun j => f j ∈ R) := by
  refine ⟨?_, ?_, filter_subset _ _, ?_, ?_⟩
  · intro s t hs ht
    obtain ⟨S, h1, h2, h3⟩ := code_iff.mp hs
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp ht
    refine code_iff.mpr ⟨S ∩ T, F.cl S h1 T k1, inter_subset_left.trans h2, ?_⟩
    rw [h.emb_land, ← h3, ← k3]
    ext k; simp only [mem_inter]; tauto
  · refine code_iff.mpr ⟨∅, F.zero, empty_subset _, ?_⟩
    rw [empty_inter]
    refine h.ext (empty_subset _) (h.emb_sub _) fun j hj => ?_
    rw [h.mem_emb hj, bt_iff]; simp
  · intro j hj
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    have hj' := mem_range.mp h1
    obtain ⟨V, hV, hk, hVm⟩ := F.atom (f j)
    have hsub : ∀ T ∈ D, f j ∈ T → V ⊆ T := fun T hT hjT => by
      have := hVm (V ∩ T) (F.cl V hV T hT) inter_subset_left ⟨f j, mem_inter.mpr ⟨hk, hjT⟩⟩
      exact this ▸ inter_subset_right
    by_cases hVQ : V ⊆ Q
    · left
      refine code_iff.mpr ⟨V, hV, hVQ, h.ext (inter_subset_left.trans hVQ) (h.emb_sub _) fun i hi => ?_⟩
      rw [h.mem_emb hi]
      constructor
      · intro hiV
        obtain ⟨a, b⟩ := mem_inter.mp hiV
        have : f i = f j := F.uni _ b _ h2 fun T hT => by
          constructor
          · intro hiT
            have := hVm (V ∩ T) (F.cl V hV T hT) inter_subset_left ⟨f i, mem_inter.mpr ⟨a, hiT⟩⟩
            exact (mem_inter.mp (this.symm ▸ hk)).2
          · exact fun hjT => hsub T hT hjT a
        rw [h.inj i hi j hj' this]
        exact bt_pow' j hj'
      · intro hb
        rw [bt_pow j hj' i hi hb]
        exact mem_inter.mpr ⟨hk, h2⟩
    · right
      intro s _ hs hbs
      obtain ⟨T, k1, k2, k3⟩ := code_iff.mp hs
      have := (h.mem_emb hj' s).mpr hbs
      rw [← k3] at this
      exact hVQ ((hsub T k1 (mem_inter.mp this).1).trans k2)
  · intro j hj hjr s _ hs hbs
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp hs
    have := (h.mem_emb hj s).mpr hbs
    rw [← k3] at this
    exact hjr (mem_filter.mpr ⟨mem_range.mpr hj, (mem_inter.mp this).2⟩)

private theorem ee_code {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) {j : ℕ}
    (hj : j < 6) (hjR : f j ∈ R) : ee D Q (f j) = EE (code D R Q f) j := by
  have h1 : ee D Q (f j) = ∑ T ∈ D.filter (· ⊆ Q), if f j ∈ T then (-1 : ℤ) else 1 := by
    rw [ee, ← filter_filter, ← filter_filter, sum_ite, sum_const, sum_const]
    simp only [nsmul_eq_mul]
    ring
  rw [h1, EE, ← sum_filter]
  symm
  have ex : ∀ s ∈ (range 64).filter (fun s => code D R Q f s = true), ∃ T ∈ D, T ⊆ Q ∧ T ∩ R = emb f s :=
    fun s hs => code_iff.mp (mem_filter.mp hs).2
  choose! t ht using ex
  refine sum_bij (fun s _ => t s) (fun s hs => ?_) (fun s hs s' hs' e => ?_) (fun T hT => ?_) (fun s hs => ?_)
  · exact mem_filter.mpr ⟨(ht s hs).1, (ht s hs).2.1⟩
  · refine h.emb_inj (mem_range.mp (mem_filter.mp hs).1) (mem_range.mp (mem_filter.mp hs').1) ?_
    rw [← (ht s hs).2.2, ← (ht s' hs').2.2]
    exact congrArg (· ∩ R) e
  · obtain ⟨h2, h3⟩ := mem_filter.mp hT
    obtain ⟨s, hs, e⟩ := h.emb_surj (inter_subset_left.trans h3 : T ∩ R ⊆ Q)
    have hm : s ∈ (range 64).filter (fun s => code D R Q f s = true) :=
      mem_filter.mpr ⟨mem_range.mpr hs, code_iff.mpr ⟨T, h2, h3, e.symm⟩⟩
    exact ⟨s, hm, F.trace (ht s hm).1 h2 ((ht s hm).2.2.trans e)⟩
  · refine if_congr ?_ rfl rfl
    rw [← h.mem_emb hj, ← (ht s hs).2.2, mem_inter]
    simp [hjR]

private theorem En.sum {R Q : Finset α} {f} (h : En Q f) (G : α → ℤ) :
    ∑ k ∈ Q.filter (· ∈ R), G k = ∑ j ∈ (range 6).filter (fun j => f j ∈ R), G (f j) := by
  have e : Q.filter (· ∈ R) = ((range 6).filter (fun j => f j ∈ R)).image f := by
    rw [← h.img, filter_image]
  rw [e, sum_image]
  intro i hi j hj e
  exact h.inj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) e

private theorem xs_code {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) :
    xs D R Q = ∑ j ∈ (range 6).filter (fun j => f j ∈ R), EE (code D R Q f) j := by
  rw [xs, h.sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hj
  exact ee_code F h (mem_range.mp h1) h2

/-- A set with negative total contains only points that are members of `D`, and it is a member. -/
private theorem full {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f)
    (hx : xs D R Q < 0) : (∀ k ∈ Q, {k} ∈ D) ∧ Q ⊆ R ∧ Q ∈ D := by
  rw [xs_code F h] at hx
  obtain ⟨M, hM, hb⟩ := classify (code_cod F h) hx
  obtain ⟨F1, F2, _, _⟩ := facts hM hb
  have hR : Q ⊆ R := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := h.ex hk
    obtain ⟨T, _, _, k3⟩ := code_iff.mp (F2 j hj)
    have := (h.mem_emb hj _).mpr (bt_pow' j hj)
    rw [← k3] at this
    exact (mem_inter.mp this).2
  refine ⟨fun k hk => ?_, hR, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := h.ex hk
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp (F2 j hj)
    rw [inter_eq_left.mpr (k2.trans hR)] at k3
    have : T = {f j} := by
      rw [k3]
      refine h.ext (h.emb_sub _) (singleton_subset_iff.mpr (h.mem hj)) fun i hi => ?_
      rw [h.mem_emb hi, mem_singleton]
      exact ⟨fun hb => by rw [bt_pow j hj i hi hb], fun e => by rw [h.inj i hi j hj e]; exact bt_pow' j hj⟩
    exact this ▸ k1
  · obtain ⟨T, k1, k2, k3⟩ := code_iff.mp F1
    rw [inter_eq_left.mpr (k2.trans hR)] at k3
    have : T = Q := by
      rw [k3]
      refine h.ext (h.emb_sub _) (Finset.Subset.refl _) fun i hi => ?_
      rw [h.mem_emb hi]
      exact ⟨fun _ => h.mem hi, fun _ => (by decide +kernel : ∀ i < 6, bt 63 i = true) i hi⟩
    exact this ▸ k1

/-- On live points the code is membership. -/
private theorem code_live {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) {s : ℕ}
    (hl : ∀ k ∈ emb f s, {k} ∈ D) (hQ : emb f s ⊆ Q) : code D R Q f s = true ↔ emb f s ∈ D := by
  have hR : emb f s ⊆ R := fun k hk => F.sing (hl k hk)
  constructor
  · intro hs
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp hs
    have : T = emb f s := by
      refine Finset.Subset.antisymm (fun t ht => ?_) (k3 ▸ inter_subset_left)
      obtain ⟨r, hr, h⟩ := F.rep t
      have h1 : r ∈ emb f s := k3 ▸ mem_inter.mpr ⟨(h T k1).mp ht, hr⟩
      have := (h _ (hl r h1)).mpr (mem_singleton_self r)
      rw [mem_singleton.mp this]; exact h1
    exact this ▸ k1
  · exact fun hs => code_iff.mpr ⟨_, hs, hQ, inter_eq_left.mpr hR⟩

private theorem ee_nonneg {D : Finset (Finset α)} {Q : Finset α} {k} (hk : k ∉ Q) : 0 ≤ ee D Q k := by
  rw [ee, (filter_eq_empty_iff (s := D) (p := fun T => T ⊆ Q ∧ k ∈ T)).mpr fun T _ h => hk (h.1 h.2)]
  simp


private def uu (D : Finset (Finset α)) (R Q : Finset α) (k : α) : ℤ := if xs D R Q < 0 ∧ ee D Q k < 0 then 1 else 2

private def GG (D : Finset (Finset α)) (R : Finset α) (q : Finset α × Finset α) : ℤ :=
  ∑ k ∈ q.1.filter (· ∈ R), uu D R q.2 k * ee D q.1 k

private theorem GG_two {D : Finset (Finset α)} {R : Finset α} {q : Finset α × Finset α} (h : ¬ xs D R q.2 < 0) :
    GG D R q = 2 * xs D R q.1 := by
  rw [GG, xs, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [uu, if_neg fun h' => h h'.1]

omit [DecidableEq α] in
private theorem listing (S : Finset α) (x : α) : ∃ a : ℕ → α, (∀ i < S.card, ∀ j < S.card, a i = a j → i = j) ∧
    (∀ i < S.card, a i ∈ S) ∧ ∀ k ∈ S, ∃ i < S.card, a i = k := by
  refine ⟨fun i => if h : i < S.card then (S.equivFin.symm ⟨i, h⟩ : α) else x, ?_, ?_, ?_⟩
  · intro i hi j hj e
    simp only [hi, hj, dif_pos] at e
    have := S.equivFin.symm.injective (Subtype.ext e)
    exact congrArg Fin.val this
  · intro i hi
    simp only [hi, dif_pos]
    exact (S.equivFin.symm ⟨i, hi⟩).2
  · intro k hk
    refine ⟨S.equivFin ⟨k, hk⟩, (S.equivFin ⟨k, hk⟩).2, ?_⟩
    simp

private theorem listing2 {I Q : Finset α} (hIQ : I ⊆ Q) (hQ : Q.card = 6) {a : ℕ → α}
    (h1 : ∀ i < I.card, ∀ j < I.card, a i = a j → i = j) (h2 : ∀ i < I.card, a i ∈ I)
    (h3 : ∀ k ∈ I, ∃ i < I.card, a i = k) :
    ∃ f : ℕ → α, En Q f ∧ (∀ j < I.card, f j = a j) ∧ ∀ j < 6, I.card ≤ j → f j ∈ Q \ I := by
  obtain ⟨c, c1, c2, c3⟩ := listing (Q \ I) (a 0)
  have hc : (Q \ I).card = 6 - I.card := by rw [card_sdiff_of_subset hIQ, hQ]
  have hle : I.card ≤ 6 := hQ ▸ card_le_card hIQ
  rw [hc] at c1 c2 c3
  have f2 : ∀ j < 6, I.card ≤ j → (if j < I.card then a j else c (j - I.card)) ∈ Q \ I := by
    intro j hj hj'
    rw [if_neg (by omega)]
    exact c2 _ (by omega)
  refine ⟨fun j => if j < I.card then a j else c (j - I.card), ⟨?_, ?_⟩, fun j hj => if_pos hj, f2⟩
  · intro i hi j hj e
    by_cases hi' : i < I.card <;> by_cases hj' : j < I.card
    · simp only [hi', hj', if_true] at e; exact h1 i hi' j hj' e
    · exfalso
      have := f2 j hj (by omega)
      rw [← e, if_pos hi'] at this
      exact (mem_sdiff.mp this).2 (h2 i hi')
    · exfalso
      have := f2 i hi (by omega)
      rw [e, if_pos hj'] at this
      exact (mem_sdiff.mp this).2 (h2 j hj')
    · simp only [hi', hj', if_false] at e
      have := c1 _ (by omega) _ (by omega) e
      omega
  · ext k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      by_cases hj' : j < I.card
      · simp only [hj', if_true]; exact hIQ (h2 j hj')
      · exact (mem_sdiff.mp (f2 j (mem_range.mp hj) (by omega))).1
    · intro hk
      by_cases hkI : k ∈ I
      · obtain ⟨j, hj, e⟩ := h3 k hkI
        exact mem_image.mpr ⟨j, mem_range.mpr (by omega), by simp only [hj, if_true]; exact e⟩
      · obtain ⟨j, hj, e⟩ := c3 k (mem_sdiff.mpr ⟨hk, hkI⟩)
        refine mem_image.mpr ⟨I.card + j, mem_range.mpr (by omega), ?_⟩
        rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact e


/-- A negative set has a centre: the members inside it without the centre have at most two points. -/
private theorem centre {D : Finset (Finset α)} {R N : Finset α} (F : Fam D R) (hN : N.card = 6) (hx : xs D R N < 0) :
    N ⊆ R ∧ N ∈ D ∧ (∀ k ∈ N, {k} ∈ D) ∧ -6 ≤ xs D R N ∧
      ∃ c ∈ N, ∀ T ∈ D, T ⊆ N → c ∉ T → T.card ≤ 2 := by
  obtain ⟨f, h, _, _⟩ := listing2 (empty_subset N) hN (a := fun _ => (card_pos.mp (by omega : 0 < N.card)).choose)
    (by simp) (by simp) (by simp)
  obtain ⟨hs, hR, hND⟩ := full F h hx
  have hx' := hx
  rw [xs_code F h] at hx'
  obtain ⟨M, hM, hb⟩ := classify (code_cod F h) hx'
  have hrho : (range 6).filter (fun j => f j ∈ R) = range 6 :=
    filter_true_of_mem fun j hj => hR (h.mem (mem_range.mp hj))
  refine ⟨hR, hND, hs, ?_, ?_⟩
  · have h3 := (facts hM hb).2.2.1
    rw [xs_code F h, hrho]
    have : (0 : ℤ) ≤ (xx M : ℕ) := Int.natCast_nonneg _
    linarith
  · obtain ⟨j, hj, hj'⟩ := kc M hM
    refine ⟨f j, h.mem hj, fun T hT hTN hc => ?_⟩
    obtain ⟨s, hs', e⟩ := h.emb_surj hTN
    have h1 : code D R N f s = true := by
      rw [code_live F (fun k hk => hs k (h.emb_sub s hk)) (h.emb_sub s), e]; exact hT
    rw [hb s hs'] at h1
    have h2 : bt s j = false := by
      rw [← Bool.not_eq_true, ← h.mem_emb hj, e]; exact hc
    have h3 := hj' s hs' h1 h2
    rw [pc_card s hs'] at h3
    rw [← e]
    exact card_image_le.trans h3
end Points

/-- The masks with five or four points, with their submasks. -/
private def dat : List (ℕ × ℕ × ℕ × List ℕ) := [
  (62, 5, 1, [0, 32, 16, 8, 4, 2, 48, 40, 36, 34, 24, 20, 18, 12, 10, 6, 56, 52, 50, 44, 42, 38, 28, 26, 22, 14, 60, 58, 54, 46, 30, 62]),
  (61, 5, 1, [0, 32, 16, 8, 4, 1, 48, 40, 36, 33, 24, 20, 17, 12, 9, 5, 56, 52, 49, 44, 41, 37, 28, 25, 21, 13, 60, 57, 53, 45, 29, 61]),
  (59, 5, 1, [0, 32, 16, 8, 2, 1, 48, 40, 34, 33, 24, 18, 17, 10, 9, 3, 56, 50, 49, 42, 41, 35, 26, 25, 19, 11, 58, 57, 51, 43, 27, 59]),
  (55, 5, 1, [0, 32, 16, 4, 2, 1, 48, 36, 34, 33, 20, 18, 17, 6, 5, 3, 52, 50, 49, 38, 37, 35, 22, 21, 19, 7, 54, 53, 51, 39, 23, 55]),
  (47, 5, 1, [0, 32, 8, 4, 2, 1, 40, 36, 34, 33, 12, 10, 9, 6, 5, 3, 44, 42, 41, 38, 37, 35, 14, 13, 11, 7, 46, 45, 43, 39, 15, 47]),
  (31, 5, 1, [0, 16, 8, 4, 2, 1, 24, 20, 18, 17, 12, 10, 9, 6, 5, 3, 28, 26, 25, 22, 21, 19, 14, 13, 11, 7, 30, 29, 27, 23, 15, 31]),
  (60, 4, 2, [0, 32, 16, 8, 4, 48, 40, 36, 24, 20, 12, 56, 52, 44, 28, 60]),
  (58, 4, 2, [0, 32, 16, 8, 2, 48, 40, 34, 24, 18, 10, 56, 50, 42, 26, 58]),
  (54, 4, 2, [0, 32, 16, 4, 2, 48, 36, 34, 20, 18, 6, 52, 50, 38, 22, 54]),
  (46, 4, 2, [0, 32, 8, 4, 2, 40, 36, 34, 12, 10, 6, 44, 42, 38, 14, 46]),
  (30, 4, 2, [0, 16, 8, 4, 2, 24, 20, 18, 12, 10, 6, 28, 26, 22, 14, 30]),
  (57, 4, 2, [0, 32, 16, 8, 1, 48, 40, 33, 24, 17, 9, 56, 49, 41, 25, 57]),
  (53, 4, 2, [0, 32, 16, 4, 1, 48, 36, 33, 20, 17, 5, 52, 49, 37, 21, 53]),
  (45, 4, 2, [0, 32, 8, 4, 1, 40, 36, 33, 12, 9, 5, 44, 41, 37, 13, 45]),
  (29, 4, 2, [0, 16, 8, 4, 1, 24, 20, 17, 12, 9, 5, 28, 25, 21, 13, 29]),
  (51, 4, 2, [0, 32, 16, 2, 1, 48, 34, 33, 18, 17, 3, 50, 49, 35, 19, 51]),
  (43, 4, 2, [0, 32, 8, 2, 1, 40, 34, 33, 10, 9, 3, 42, 41, 35, 11, 43]),
  (27, 4, 2, [0, 16, 8, 2, 1, 24, 18, 17, 10, 9, 3, 26, 25, 19, 11, 27]),
  (39, 4, 2, [0, 32, 4, 2, 1, 36, 34, 33, 6, 5, 3, 38, 37, 35, 7, 39]),
  (23, 4, 2, [0, 16, 4, 2, 1, 20, 18, 17, 6, 5, 3, 22, 21, 19, 7, 23]),
  (15, 4, 2, [0, 8, 4, 2, 1, 12, 10, 9, 6, 5, 3, 14, 13, 11, 7, 15])]
private def cnl (M : ℕ) (l : List ℕ) : ℕ := l.foldr (fun s a => cond (bt M s) (Nat.succ a) a) 0
private def szl (M : ℕ) (l : List ℕ) : ℕ := l.foldr (fun s a => cond (bt M s) (Nat.add (pc s) a) a) 0
private def subs (m : ℕ) : List ℕ := ord.filter fun s => Nat.beq (Nat.land s m) s
private def cn (M m : ℕ) : ℕ := cnl M (subs m)
private def sz (M m : ℕ) : ℕ := szl M (subs m)

/-- A negative family with one or two points deleted has positive total. -/
private theorem kdat : (tab.all fun M => dat.all fun d =>
    Nat.ble (Nat.add (Nat.mul 2 (szl M d.2.2.2)) d.2.2.1) (Nat.mul d.2.1 (cnl M d.2.2.2))) = true := by decide +kernel
private theorem dat1 : ∀ i < 6, ∃ d ∈ dat, d.2.1 = 5 ∧ d.2.2.1 = 1 ∧ d.2.2.2 = subs (63 - 2 ^ i) := by decide +kernel
private theorem dat2 : ∀ i < 6, ∀ j < 6, i = j ∨ ∃ d ∈ dat, d.2.1 = 4 ∧ d.2.2.1 = 2 ∧ d.2.2.2 = subs (63 - 2 ^ i - 2 ^ j) := by
  decide +kernel

private theorem kdel {M : ℕ} (hM : M ∈ tab) : (∀ i < 6, 2 * sz M (63 - 2 ^ i) + 1 ≤ 5 * cn M (63 - 2 ^ i)) ∧
    ∀ i < 6, ∀ j < 6, i ≠ j → 2 * sz M (63 - 2 ^ i - 2 ^ j) + 2 ≤ 4 * cn M (63 - 2 ^ i - 2 ^ j) := by
  have K := List.all_eq_true.mp kdat M hM
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · obtain ⟨d, hd, e1, e2, e3⟩ := dat1 i hi
    have h := ble_iff.mp (List.all_eq_true.mp K d hd)
    rw [e1, e2, e3] at h
    exact h
  · obtain ⟨d, hd, e1, e2, e3⟩ := (dat2 i hi j hj).resolve_left hij
    have h := ble_iff.mp (List.all_eq_true.mp K d hd)
    rw [e1, e2, e3] at h
    exact h

private def chk4 (l z : ℕ) : Bool :=
  run (fun t => 2 * pc l + 2 * pc (Nat.land t z)) (fun t => pc z + 4 * pc t) (fun _ => false)
    (fun t => cond (Nat.ble (pc t) 1) (Nat.beq (Nat.land t l) t) false)
    (fun t => cond (Nat.ble 2 (pc t)) (Nat.beq (Nat.land t l) t) false) 0 0

/-- Families with at most four atoms. -/
private theorem klow4 : ((List.range 64).all fun l => cond (Nat.ble (pc l) 4)
    ((List.range 4).all fun z => cond (Nat.beq (Nat.land z l) z) (chk4 l z) true) true) = true := by decide +kernel

private def WW (g : ℕ → Bool) (r z : ℕ) : ℤ :=
  ∑ s ∈ range 64, if g s = true then (((2 * r + 2 * pc (Nat.land s z) : ℕ) : ℤ) - ((pc z + 4 * pc s : ℕ) : ℤ)) else 0

private theorem second {g rho} (hg : Cod g rho) (z : ℕ) (hz : z < 64) (hzr : ∀ j, bt z j = true → j ∈ rho) :
    ∑ j ∈ rho, (if bt z j = true then (1 : ℤ) else 2) * EE g j = WW g rho.card z := by
  have h1 : ∑ j ∈ rho, (if bt z j = true then (1 : ℤ) else 2) * EE g j =
      2 * ∑ j ∈ rho, EE g j - ∑ j ∈ range 6, if bt z j = true then EE g j else 0 := by
    have h2 : ∑ j ∈ range 6, (if bt z j = true then EE g j else 0) = ∑ j ∈ rho, if bt z j = true then EE g j else 0 :=
      (sum_subset hg.sub fun j _ hj => if_neg fun h => hj (hzr j h)).symm
    rw [h2, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h3 : ∑ j ∈ range 6, (if bt z j = true then EE g j else 0) =
      ∑ s ∈ range 64, if g s = true then ((pc z : ℤ) - 2 * pc (Nat.land s z)) else 0 := by
    have h4 : ∀ j ∈ range 6, (if bt z j = true then EE g j else 0) = ∑ s ∈ range 64,
        if g s = true then (if bt z j = true then (if bt s j = true then (-1 : ℤ) else 1) else 0) else 0 := by
      intro j _
      rw [EE]
      split_ifs
      · rfl
      · simp
    rw [sum_congr rfl h4, sum_comm]
    refine sum_congr rfl fun s hs => ?_
    split_ifs
    · exact pc_and z hz s (mem_range.mp hs)
    · simp
  rw [h1, hg.sum, h3, WW, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  split_ifs
  · push_cast; ring
  · ring

private theorem WW_mono {g : ℕ → Bool} {r r' z : ℕ} (h : r ≤ r') : WW g r z ≤ WW g r' z := by
  refine sum_le_sum fun s _ => ?_
  split_ifs
  · push_cast
    have : (r : ℤ) ≤ r' := by exact_mod_cast h
    linarith
  · exact le_rfl

private theorem WW_low {g rho} (hg : Cod g rho) {l z : ℕ} (hl : l < 64) (l1 : ∀ j < 6, bt l j = true ↔ g (2 ^ j) = true)
    (l2 : ∀ s < 64, g s = true → Nat.land s l = s) (l3 : pc l ≤ rho.card) (h4 : pc l ≤ 4) (hz : z < 4)
    (hzl : Nat.land z l = z) : 0 ≤ WW g rho.card z := by
  refine le_trans ?_ (WW_mono l3)
  have h := List.all_eq_true.mp klow4 l (List.mem_range.mpr hl)
  rw [ble_iff.mpr h4, cond_true] at h
  have h := List.all_eq_true.mp h z (List.mem_range.mpr hz)
  rw [beq_iff'.mpr hzl, cond_true, chk4] at h
  have H0 : ∀ s < 64, cond (Nat.ble (pc s) 1) (Nat.beq (Nat.land s l) s) false = true → g s = true := by
    intro s hs h
    cases e : Nat.ble (pc s) 1 with
    | true => rw [e, cond_true] at h; exact sing_of hg.zero l1 s hs (ble_iff.mp e) (beq_iff'.mp h)
    | false => rw [e] at h; exact absurd h Bool.false_ne_true
  have H1 : ∀ s < 64, g s = true → cond (Nat.ble (pc s) 1) (Nat.beq (Nat.land s l) s) false = true ∨
      cond (Nat.ble 2 (pc s)) (Nat.beq (Nat.land s l) s) false = true ∨ False := by
    intro s hs h
    have e := beq_iff'.mpr (l2 s hs h)
    by_cases h1 : pc s ≤ 1
    · left; rw [ble_iff.mpr h1, cond_true]; exact e
    · right; left; rw [ble_iff.mpr (by omega : 2 ≤ pc s), cond_true]; exact e
  rcases run_sound (b := g) (K := fun _ => False) h hg.cl (fun _ h => h.elim) H0 H1 with h | ⟨M, h, _⟩
  · rw [valf] at h
    rw [WW]
    simpa using h
  · exact absurd h Bool.false_ne_true

private theorem subs_sum (M m : ℕ) (F : ℕ → ℕ) : ∑ s ∈ (subs m).toFinset, (if bt M s = true then F s else 0) =
    ∑ s ∈ range 64, if bt M s = true ∧ Nat.land s m = s then F s else 0 := by
  rw [subs, List.toFinset_filter, ord_fin, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : Nat.land s m = s
  · rw [if_pos (beq_iff'.mpr h)]; simp only [h, and_true]
  · rw [if_neg fun h' => h (beq_iff'.mp h'), if_neg fun h' => h h'.2]
private theorem cn_eq (M m : ℕ) : cn M m = ∑ s ∈ range 64, if bt M s = true ∧ Nat.land s m = s then 1 else 0 := by
  rw [← subs_sum, ← fold_sum (bt M) (fun _ => 1) (subs m) (ord_nd.filter _), cn, cnl]
  simp only [Nat.succ_eq_add_one, Nat.add_comm]
private theorem sz_eq (M m : ℕ) : sz M m = ∑ s ∈ range 64, if bt M s = true ∧ Nat.land s m = s then pc s else 0 := by
  rw [← subs_sum, ← fold_sum (bt M) pc (subs m) (ord_nd.filter _), sz, szl]
  rfl

section Dead
variable {α : Type*} [DecidableEq α]
private theorem xs_sum (D : Finset (Finset α)) (R Q : Finset α) :
    xs D R Q = ∑ T ∈ D.filter (· ⊆ Q), (((Q ∩ R).card : ℤ) - 2 * (T ∩ R).card) := by
  have h1 : ∀ k, ee D Q k = ∑ T ∈ D.filter (· ⊆ Q), if k ∈ T then (-1 : ℤ) else 1 := by
    intro k
    rw [ee, ← filter_filter, ← filter_filter, sum_ite, sum_const, sum_const]
    simp only [nsmul_eq_mul]
    ring
  simp only [xs, h1]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  have hTQ := (mem_filter.mp hT).2
  have h2 : ∑ k ∈ Q.filter (· ∈ R), (if k ∈ T then (-1 : ℤ) else 1) =
      ∑ k ∈ Q.filter (· ∈ R), (1 - 2 * (if k ∈ T then (1 : ℤ) else 0)) :=
    sum_congr rfl fun k _ => by split_ifs <;> norm_num
  have h3 : (Q.filter (· ∈ R)).filter (· ∈ T) = T ∩ R := by
    ext k
    simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hTQ h.1, h.2⟩, h.1⟩⟩
  rw [h2, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const, h3, filter_mem_eq_inter]
  simp

private theorem uu_bd (D : Finset (Finset α)) (R Q : Finset α) (k : α) : 1 ≤ uu D R Q k ∧ uu D R Q k ≤ 2 := by
  rw [uu]; split_ifs <;> norm_num

private theorem uu_out {D : Finset (Finset α)} {R Q : Finset α} {k : α} (h : k ∉ Q) : uu D R Q k = 2 := by
  rw [uu, if_neg fun h' => not_lt.mpr (ee_nonneg h) h'.2]


private theorem card_emb {Q : Finset α} {f} (h : En Q f) {s : ℕ} (hs : s < 64) : (emb f s).card = pc s := by
  rw [emb, card_image_of_injOn, pc_card s hs]
  intro i hi j hj e
  exact h.inj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) e

/-- A member with exactly one point which is not a member does not exist. -/
private theorem nodead {D : Finset (Finset α)} {R : Finset α} (F : Fam D R) {T k} (hT : T ∈ D) (hk : k ∈ T)
    (hd : {k} ∉ D) (hl : ∀ x ∈ T, x ≠ k → {x} ∈ D) : False := by
  obtain ⟨V, hV, hkV, hm⟩ := F.atom k
  have e := hm (V ∩ T) (F.cl V hV T hT) inter_subset_left ⟨k, mem_inter.mpr ⟨hkV, hk⟩⟩
  have hVT : V ⊆ T := e ▸ inter_subset_right
  by_cases h : ∃ x ∈ V, x ≠ k
  · obtain ⟨x, hx, hxk⟩ := h
    have := hm {x} (hl x (hVT hx) hxk) (singleton_subset_iff.mpr hx) (singleton_nonempty x)
    rw [← this, mem_singleton] at hkV
    exact hxk hkV.symm
  · push Not at h
    exact hd ((eq_singleton_iff_unique_mem.mpr ⟨hkV, h⟩) ▸ hV)

private theorem deadpos {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) (hQ : Q.card = 6) {k} (hk : k ∈ Q)
    (hd : {k} ∉ D) : 0 ≤ xs D R Q := by
  by_contra h
  exact hd ((centre F hQ (not_le.mp h)).2.2.1 k hk)

/-- Lower bound for a set whose members lie in a set `W` of live points. -/
private theorem xs_ge {D : Finset (Finset α)} {R Q W : Finset α} (hW : W ⊆ Q) (hR : W ⊆ R)
    (h : ∀ T ∈ D, T ⊆ Q → T ⊆ W) :
    (W.card : ℤ) * (D.filter (· ⊆ W)).card - 2 * ∑ T ∈ D.filter (· ⊆ W), (T.card : ℤ) ≤ xs D R Q := by
  have e : D.filter (· ⊆ Q) = D.filter (· ⊆ W) :=
    filter_congr fun T hT => ⟨h T hT, fun h' => h'.trans hW⟩
  have hc : (W.card : ℤ) ≤ (Q ∩ R).card := by exact_mod_cast card_le_card (subset_inter hW hR)
  rw [xs_sum, e, mul_sum, mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine sum_le_sum fun T hT => ?_
  rw [inter_eq_left.mpr ((mem_filter.mp hT).2.trans hR)]
  linarith

/-- The members below `W` through the code of a negative set. -/
private theorem mask_sum {D : Finset (Finset α)} {R Q : Finset α} {f : ℕ → α} (F : Fam D R) (h : En Q f)
    (hs : ∀ k ∈ Q, {k} ∈ D) {M m : ℕ} (_ : m < 64) (hb : ∀ s < 64, code D R Q f s = bt M s) (G : ℕ → ℕ) :
    ∑ T ∈ D.filter (· ⊆ emb f m), G T.card = ∑ s ∈ range 64, if bt M s = true ∧ Nat.land s m = s then G (pc s) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun s _ => emb f s) ?_ ?_ ?_ ?_
  · intro s hs'
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hs'
    refine mem_filter.mpr ⟨(code_live F (fun k hk => hs k (h.emb_sub s hk)) (h.emb_sub s)).mp ((hb s (mem_range.mp h1)).trans h2), ?_⟩
    rw [← h3, h.emb_land]; exact inter_subset_right
  · intro s h1 t h2 e
    exact h.emb_inj (mem_range.mp (mem_filter.mp h1).1) (mem_range.mp (mem_filter.mp h2).1) e
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_filter.mp hT
    obtain ⟨s, h3, rfl⟩ := h.emb_surj (h2.trans (h.emb_sub m))
    refine ⟨s, mem_filter.mpr ⟨mem_range.mpr h3, ?_, ?_⟩, rfl⟩
    · rw [← hb s h3]; exact (code_live F (fun k hk => hs k (h.emb_sub s hk)) (h.emb_sub s)).mpr h1
    · refine h.emb_inj (land_lt h3) h3 ?_
      rw [h.emb_land, inter_eq_left.mpr h2]
  · intro s h1
    rw [card_emb h (mem_range.mp (mem_filter.mp h1).1)]

private theorem bt_mask1 : ∀ i < 6, 63 - 2 ^ i < 64 ∧ ∀ j < 6, bt (63 - 2 ^ i) j = true ↔ j ≠ i := by decide +kernel
private theorem bt_mask2 : ∀ i < 6, ∀ i' < 6, ∀ j < 6, i = i' ∨
    (bt (63 - 2 ^ i - 2 ^ i') j = true ↔ ¬ j = i ∧ ¬ j = i') := by decide +kernel

/-- One or two points of a negative set are deleted. -/
private theorem del {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) (hQ : Q.card = 6) (hx : xs D R Q < 0) :
    (∀ a ∈ Q, 2 * ∑ T ∈ D.filter (· ⊆ Q.erase a), T.card + 1 ≤ 5 * (D.filter (· ⊆ Q.erase a)).card) ∧
    (∀ a ∈ Q, ∀ a' ∈ Q, a ≠ a' → 2 * ∑ T ∈ D.filter (· ⊆ (Q.erase a).erase a'), T.card + 2 ≤
      4 * (D.filter (· ⊆ (Q.erase a).erase a')).card) := by
  obtain ⟨f, h, _, _⟩ := listing2 (empty_subset Q) hQ (a := fun _ => (card_pos.mp (by omega : 0 < Q.card)).choose)
    (by simp) (by simp) (by simp)
  obtain ⟨hs, hR, hND⟩ := full F h hx
  rw [xs_code F h] at hx
  obtain ⟨M, hM, hb⟩ := classify (code_cod F h) hx
  have key : ∀ m < 64, ∑ T ∈ D.filter (· ⊆ emb f m), T.card = sz M m ∧ (D.filter (· ⊆ emb f m)).card = cn M m := by
    intro m hm
    refine ⟨?_, ?_⟩
    · rw [mask_sum F h hs hm hb fun c => c, sz_eq]
    · rw [card_eq_sum_ones, mask_sum F h hs hm hb fun _ => 1, cn_eq]
  obtain ⟨K1, K2⟩ := kdel hM
  refine ⟨fun a ha => ?_, fun a ha a' ha' hne => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := h.ex ha
    obtain ⟨b1, b2⟩ := bt_mask1 i hi
    have e : Q.erase (f i) = emb f (63 - 2 ^ i) := by
      refine h.ext (erase_subset _ _) (h.emb_sub _) fun j hj => ?_
      rw [h.mem_emb hj, b2 j hj, mem_erase]
      exact ⟨fun h' e => h'.1 (e ▸ rfl), fun h' => ⟨fun e => h' (h.inj j hj i hi e), h.mem hj⟩⟩
    rw [e, (key _ b1).1, (key _ b1).2]
    exact K1 i hi
  · obtain ⟨i, hi, rfl⟩ := h.ex ha
    obtain ⟨i', hi', rfl⟩ := h.ex ha'
    have hii : i ≠ i' := fun e => hne (e ▸ rfl)
    have b1 : 63 - 2 ^ i - 2 ^ i' < 64 := lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) (by norm_num)
    have b2 := fun j hj => (bt_mask2 i hi i' hi' j hj).resolve_left hii
    have e : (Q.erase (f i)).erase (f i') = emb f (63 - 2 ^ i - 2 ^ i') := by
      refine h.ext ((erase_subset _ _).trans (erase_subset _ _)) (h.emb_sub _) fun j hj => ?_
      rw [h.mem_emb hj, b2 j hj, mem_erase, mem_erase]
      exact ⟨fun h' => ⟨fun e => h'.2.1 (e ▸ rfl), fun e => h'.1 (e ▸ rfl)⟩,
        fun h' => ⟨fun e => h'.2 (h.inj j hj i' hi' e), fun e => h'.1 (h.inj j hj i hi e), h.mem hj⟩⟩
    rw [e, (key _ b1).1, (key _ b1).2]
    exact K2 i hi i' hi' hii

/-- Replace a point of a negative set by a dead point. -/
private theorem flip1 {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) (hQ : Q.card = 6) (hx : xs D R Q < 0)
    {a k} (ha : a ∈ Q) (hd : {k} ∉ D) : 1 ≤ xs D R (insert k (Q.erase a)) := by
  obtain ⟨hR, _, hs, _⟩ := centre F hQ hx
  have h := xs_ge (D := D) (subset_insert k (Q.erase a)) ((erase_subset _ _).trans hR) fun T hT hTQ => by
    have hk : k ∉ T := fun hk => nodead F hT hk hd fun x hx hxk =>
      hs x (mem_of_mem_erase ((mem_insert.mp (hTQ hx)).resolve_left hxk))
    exact (subset_insert_iff_of_notMem hk).mp hTQ
  have h1 := (del F hQ hx).1 a ha
  rw [card_erase_of_mem ha, hQ] at h
  zify at h1
  push_cast at h
  linarith

/-- Replace two points of a negative set by two dead points, not in a common member. -/
private theorem flip2 {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) (hQ : Q.card = 6) (hx : xs D R Q < 0)
    {a a' k k'} (ha : a ∈ Q) (ha' : a' ∈ Q) (hne : a ≠ a') (hd : {k} ∉ D) (hd' : {k'} ∉ D)
    (hj : ∀ T ∈ D, T ⊆ insert k (insert k' ((Q.erase a).erase a')) → k ∈ T → k' ∈ T → False) :
    2 ≤ xs D R (insert k (insert k' ((Q.erase a).erase a'))) := by
  obtain ⟨hR, _, hs, _⟩ := centre F hQ hx
  have h := xs_ge (D := D) (Q := insert k (insert k' ((Q.erase a).erase a'))) (W := (Q.erase a).erase a')
    ((subset_insert k' _).trans (subset_insert k _)) (((erase_subset _ _).trans (erase_subset _ _)).trans hR) fun T hT hTQ => by
    have hl : ∀ x ∈ T, x ≠ k → x ≠ k' → {x} ∈ D := fun x hx h1 h2 =>
      hs x (mem_of_mem_erase (mem_of_mem_erase ((mem_insert.mp ((mem_insert.mp (hTQ hx)).resolve_left h1)).resolve_left h2)))
    have hk : k ∉ T := fun hk => nodead F hT hk hd fun x hx hxk => hl x hx hxk fun e => hj T hT hTQ hk (e ▸ hx)
    have hk' : k' ∉ T := fun hk' => nodead F hT hk' hd' fun x hx hxk => hl x hx (fun e => hk (e ▸ hx)) hxk
    exact (subset_insert_iff_of_notMem hk').mp ((subset_insert_iff_of_notMem hk).mp hTQ)
  have h1 := (del F hQ hx).2 a ha a' ha' hne
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, ha'⟩), card_erase_of_mem ha, hQ] at h
  zify at h1
  push_cast at h
  linarith

private def vv (z : ℤ) : ℤ := max (min z 12) (z - 12)

/-- Pair the elements of a finite set by an involution. -/
private theorem pair_sum {β : Type*} [DecidableEq β] (Z : Finset β) (P : β → Prop) [DecidablePred P] (τ : β → β) (f : β → ℤ)
    (h1 : ∀ q ∈ Z, τ q ∈ Z) (h2 : ∀ q ∈ Z, τ (τ q) = q) (h3 : ∀ q ∈ Z, P (τ q) ↔ ¬ P q) :
    ∑ q ∈ Z, f q = ∑ q ∈ Z.filter P, (f q + f (τ q)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not Z P]
  congr 1
  symm
  refine sum_nbij' τ τ ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨a, b⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h1 q a, fun h => (h3 q a).mp h b⟩
  · intro q hq
    obtain ⟨a, b⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h1 q a, (h3 q a).mpr b⟩
  · intro q hq; exact h2 q (mem_filter.mp hq).1
  · intro q hq; exact h2 q (mem_filter.mp hq).1
  · intro q _; rfl

/-- Exchange of `k` and `a` in a set. -/
private def fl (k a : α) (S : Finset α) : Finset α := S.map (Equiv.swap k a).toEmbedding

private theorem mem_fl {k a : α} {S : Finset α} {x : α} : x ∈ fl k a S ↔ Equiv.swap k a x ∈ S := by
  rw [fl, mem_map_equiv, Equiv.symm_swap]
private theorem fl_card (k a : α) (S : Finset α) : (fl k a S).card = S.card := card_map _
private theorem fl_fl (k a : α) (S : Finset α) : fl k a (fl k a S) = S := by
  ext x; rw [mem_fl, mem_fl, Equiv.swap_apply_self]
private theorem fl_eq {k a : α} {S : Finset α} (ha : a ∈ S) (hk : k ∉ S) : fl k a S = insert k (S.erase a) := by
  have hka : k ≠ a := fun e => hk (e ▸ ha)
  ext x
  rw [mem_fl, mem_insert, mem_erase]
  by_cases h1 : x = k
  · subst h1; simp [ha]
  · by_cases h2 : x = a
    · subst h2; simp [hk, h1]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
private theorem mem_fl_ne {k a : α} {S : Finset α} {x : α} (h1 : x ≠ k) (h2 : x ≠ a) : x ∈ fl k a S ↔ x ∈ S := by
  rw [mem_fl, Equiv.swap_apply_of_ne_of_ne h1 h2]
private theorem mem_fl_left {k a : α} {S : Finset α} : k ∈ fl k a S ↔ a ∈ S := by rw [mem_fl, Equiv.swap_apply_left]
private theorem mem_fl_right {k a : α} {S : Finset α} : a ∈ fl k a S ↔ k ∈ S := by rw [mem_fl, Equiv.swap_apply_right]

/-- The halves of the cube of a matching. -/
private def Hf (I U : Finset α) (ι : α → α) (q : Finset α × Finset α) : Prop :=
  q.1.card = 6 ∧ q.2.card = 6 ∧ q.1 ∩ q.2 = I ∧ q.1 ∪ q.2 = U ∧ ∀ x ∈ U \ I, (x ∈ q.1 ↔ ι x ∉ q.1)

private def tf (k a : α) (q : Finset α × Finset α) : Finset α × Finset α := (fl k a q.1, fl k a q.2)

private theorem Hf.not2 {I U : Finset α} {ι : α → α} {q : Finset α × Finset α} (h : Hf I U ι q) {x : α}
    (hx : x ∈ U \ I) : x ∈ q.2 ↔ x ∉ q.1 := by
  obtain ⟨_, _, h3, h4, _⟩ := h
  obtain ⟨a, b⟩ := mem_sdiff.mp hx
  rw [← h3, mem_inter] at b
  rw [← h4, mem_union] at a
  tauto

private theorem Hf.flip {I U : Finset α} {ι : α → α} {q : Finset α × Finset α} (h : Hf I U ι q)
    (hι : ∀ x ∈ U \ I, ι x ∈ U \ I ∧ ι (ι x) = x) {k : α} (hk : k ∈ U \ I) : Hf I U ι (tf k (ι k) q) := by
  have hq := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ha, hkk⟩ := hι k hk
  have sw : ∀ x ∈ U \ I, Equiv.swap k (ι k) x ∈ U \ I ∧ ι (Equiv.swap k (ι k) x) = Equiv.swap k (ι k) (ι x) := by
    intro x hx
    by_cases e1 : x = k
    · subst e1; rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact ⟨ha, hkk⟩
    · by_cases e2 : x = ι k
      · subst e2; rw [Equiv.swap_apply_right, hkk, Equiv.swap_apply_left]; exact ⟨hk, rfl⟩
      · have e3 : ι x ≠ k := fun e => e2 (by rw [← e, (hι x hx).2])
        have e4 : ι x ≠ ι k := fun e => e1 (by rw [← (hι x hx).2, e, hkk])
        rw [Equiv.swap_apply_of_ne_of_ne e1 e2, Equiv.swap_apply_of_ne_of_ne e3 e4]; exact ⟨hx, rfl⟩
  have fixI : ∀ x, x ∉ U \ I → Equiv.swap k (ι k) x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ hk)) fun e => hx (e ▸ ha)
  have hIU : I ⊆ U := by rw [← h3, ← h4]; exact inter_subset_left.trans subset_union_left
  have mI : ∀ x, Equiv.swap k (ι k) x ∈ I ↔ x ∈ I := by
    intro x
    by_cases hx : x ∈ U \ I
    · exact ⟨fun h => absurd h (mem_sdiff.mp (sw x hx).1).2, fun h => absurd h (mem_sdiff.mp hx).2⟩
    · rw [fixI x hx]
  have mU : ∀ x, Equiv.swap k (ι k) x ∈ U ↔ x ∈ U := by
    intro x
    by_cases hx : x ∈ U \ I
    · exact ⟨fun _ => (mem_sdiff.mp hx).1, fun _ => (mem_sdiff.mp (sw x hx).1).1⟩
    · rw [fixI x hx]
  refine ⟨(fl_card _ _ _).trans h1, (fl_card _ _ _).trans h2, ?_, ?_, fun x hx => ?_⟩
  · ext x
    rw [← mI x, ← h3, tf, mem_inter, mem_fl, mem_fl, mem_inter]
  · ext x
    rw [← mU x, ← h4, tf, mem_union, mem_fl, mem_fl, mem_union]
  · rw [tf, mem_fl, mem_fl, ← (sw x hx).2]
    exact h5 _ (sw x hx).1

private theorem tf_tf (k a : α) (q : Finset α × Finset α) : tf k a (tf k a q) = q := by
  rw [tf, tf, fl_fl, fl_fl]

private theorem vv_nonneg {z : ℤ} (h : 0 ≤ z) : 0 ≤ vv z := by rw [vv]; omega
private theorem vv_low {z : ℤ} (h : -12 ≤ z) : -12 ≤ vv z := by rw [vv]; omega
private theorem vv_two {z : ℤ} (h : 1 ≤ z) : 2 ≤ vv (2 * z) := by rw [vv]; omega
private theorem vv_four {z : ℤ} (h : 2 ≤ z) : 4 ≤ vv (2 * z) := by rw [vv]; omega

private theorem fl2 {k k' a a' : α} {Q : Finset α} (ha : a ∈ Q) (ha' : a' ∈ Q) (hne : a ≠ a') (hk : k ∉ Q) (hk' : k' ∉ Q)
    (hkk : k ≠ k') : fl k a (fl k' a' Q) = insert k (insert k' ((Q.erase a).erase a')) := by
  have h1 : a ≠ k' := fun e => hk' (e ▸ ha)
  rw [fl_eq ha' hk', fl_eq (mem_insert_of_mem (mem_erase.mpr ⟨hne, ha⟩)), erase_insert_of_ne h1.symm, erase_right_comm]
  rw [mem_insert, mem_erase]
  rintro (e | e)
  · exact hkk e
  · exact hk e.2

/-- Precomputed submasks for fast kernel evaluation. -/
private def sub62 : List ℕ :=
  [0, 32, 16, 8, 4, 2, 48, 40, 36, 34, 24, 20, 18, 12, 10, 6, 56, 52, 50, 44, 42, 38, 28, 26, 22, 14, 60, 58, 54, 46, 30, 62]
private def sub61 : List ℕ :=
  [0, 32, 16, 8, 4, 1, 48, 40, 36, 33, 24, 20, 17, 12, 9, 5, 56, 52, 49, 44, 41, 37, 28, 25, 21, 13, 60, 57, 53, 45, 29, 61]
private def sub60 : List ℕ :=
  [0, 32, 16, 8, 4, 48, 40, 36, 24, 20, 12, 56, 52, 44, 28, 60]

private theorem sub62_eq : sub62 = subs 62 := by decide +kernel
private theorem sub61_eq : sub61 = subs 61 := by decide +kernel
private theorem sub60_eq : sub60 = subs 60 := by decide +kernel

private def inn60 (M j : ℕ) : ℕ :=
  sub60.foldr (fun s a => cond (bt M s) (Nat.add (Nat.land (Nat.shiftRight s j) 1) a) a) 0

private def vvN (n : ℕ) : ℕ := max (min n 12) (n - 12)

private theorem vvN_eq (n : ℕ) : (vvN n : ℤ) = vv (n : ℤ) := by
  rw [vvN, vv]; omega

private def leaf3 (M : ℕ) : Bool :=
  bt M 3 || Nat.blt (6 * tot M) (2 * sin M) ||
  (Nat.ble (2 * szl M sub62) (5 * cnl M sub62) && Nat.ble (2 * szl M sub61) (5 * cnl M sub61) &&
   Nat.ble 4 (vvN (2 * (6 * tot M - 2 * sin M)) +
              vvN (2 * (5 * cnl M sub62 - 2 * szl M sub62)) +
              vvN (2 * (5 * cnl M sub61 - 2 * szl M sub61))))

private def runB0 : Bool :=
  run (fun _ => 6) (fun t => 2 * pc t) (fun _ => false)
    (fun t => Nat.ble (pc t) 1)
    (fun t => cond (Nat.ble 2 (pc t)) (cond (Nat.beq (Nat.land t 3) 3) false true) false) 0 2

private def runBc (I O : ℕ) : Bool :=
  run (fun _ => 6) (fun t => 2 * pc t) leaf3
    (fun t => cond (Nat.ble (pc t) 1) true (bt I t))
    (fun t => cond (Nat.ble 2 (pc t))
      (cond (Nat.beq (Nat.land t 7) 3) false (cond (bt I t) false (cond (bt O t) false true))) false) 0 2

private def chk5 (l z : ℕ) : Bool :=
  run (fun t => 2 * pc l + 2 * pc (Nat.land t z)) (fun t => pc z + 4 * pc t) (fun _ => false)
    (fun t => cond (Nat.ble (pc t) 1) (Nat.beq (Nat.land t l) t) false)
    (fun t => cond (Nat.ble 2 (pc t)) (Nat.beq (Nat.land t l) t) false) 4 0

private def gg12 (M z : ℕ) : ℤ :=
  2 * (4 * (cnl M sub60 : ℤ) - 2 * (szl M sub60 : ℤ))
  - (if bt z 2 = true then (cnl M sub60 : ℤ) - 2 * (inn60 M 2 : ℤ) else 0)
  - (if bt z 3 = true then (cnl M sub60 : ℤ) - 2 * (inn60 M 3 : ℤ) else 0)

private def side (M z : ℕ) : ℤ :=
  vv (2 * (6 * (tot M : ℤ) - 2 * (sin M : ℤ)))
  + vv (2 * (5 * (cnl M sub62 : ℤ) - 2 * (szl M sub62 : ℤ)))
  + vv (2 * (5 * (cnl M sub61 : ℤ) - 2 * (szl M sub61 : ℤ)))
  + vv (gg12 M z)

private def ktab_pred (M : ℕ) : Bool :=
  decide (-4 ≤ side M 0) &&
  (cond (bt M 3) (decide (0 ≤ side M 0)) true) &&
  (cond (bt M 15)
    (cond (!bt M 11 && bt M 7)
      (ng M 2 && !ng M 3 && decide (0 ≤ side M 4))
      (cond (!bt M 7 && bt M 11)
        (!ng M 2 && ng M 3 && decide (0 ≤ side M 8))
        (decide (0 ≤ side M 0) && decide (0 ≤ side M 4) && decide (0 ≤ side M 8) && decide (0 ≤ side M 12))))
    true)

private theorem kdel_cn_raw :
    (tab.all fun M => dat.all fun d =>
        cond (Nat.beq d.2.1 5) (Nat.ble (Nat.add (Nat.mul 2 (szl M d.2.2.2)) 18) (Nat.mul 6 (cnl M d.2.2.2))) true) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem klow5 : ((List.range 64).all fun l => cond (Nat.beq (pc l) 5)
    ((List.range 4).all fun z => cond (Nat.beq (Nat.land z l) z) (chk5 l z) true) true) = true := by
  decide +kernel

private theorem kB0 : runB0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem kBc1 : runBc 0 (2 ^ 62) = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem kBc2 : runBc (2 ^ 62) 0 = true := by decide +kernel

private theorem ktab2 : tab.all ktab_pred = true := by decide +kernel

private theorem kdel_cn {M : ℕ} (hM : M ∈ tab) (i : ℕ) (hi : i < 6) :
    2 * sz M (63 - 2 ^ i) + 18 ≤ 6 * cn M (63 - 2 ^ i) := by
  have K := List.all_eq_true.mp kdel_cn_raw M hM
  obtain ⟨d, hd, e1, _, e3⟩ := dat1 i hi
  have h := List.all_eq_true.mp K d hd
  rw [e1] at h
  change Nat.ble (Nat.add (Nat.mul 2 (szl M d.2.2.2)) 18) (Nat.mul 6 (cnl M d.2.2.2)) = true at h
  rw [e3] at h
  exact ble_iff.mp h

private theorem runB0_sound {b : ℕ → Bool} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    (h1 : ∀ s < 64, pc s ≤ 1 → b s = true)
    (hno3 : ∀ s < 64, Nat.land s 3 = 3 → b s = false) :
    2 ≤ valf (fun _ => 6) (fun t => 2 * pc t) b := by
  rcases run_sound (b := b) (K := fun _ => False) kB0 hcl (fun _ h => h.elim)
    (fun s hs hs' => h1 s hs (ble_iff.mp hs'))
    (fun s hs hb => by
      rcases Nat.lt_or_ge (pc s) 2 with h' | h'
      · left; exact ble_iff.mpr (by omega)
      · right; left
        have hne : Nat.beq (Nat.land s 3) 3 = false := by
          rw [← Bool.not_eq_true]; intro he
          rw [hno3 s hs (beq_iff'.mp he)] at hb; exact Bool.false_ne_true hb
        rw [ble_iff.mpr h', hne]; rfl) with h5 | ⟨_, h5, _⟩
  · push_cast at h5; linarith
  · exact absurd h5 Bool.false_ne_true

private theorem runBc_sound {b : ℕ → Bool} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    (h1 : ∀ s < 64, pc s ≤ 1 → b s = true)
    (hno73 : ∀ s < 64, Nat.land s 7 = 3 → b s = false)
    (I O : ℕ) (hr : runBc I O = true)
    (hI : ∀ s < 64, bt I s = true → b s = true) (hO : ∀ s < 64, bt O s = true → b s = false) :
    2 ≤ valf (fun _ => 6) (fun t => 2 * pc t) b ∨ ∃ M, leaf3 M = true ∧ ∀ s < 64, b s = bt M s := by
  rcases run_sound (b := b) (K := fun _ => False) hr hcl (fun _ h => h.elim)
    (fun s hs hs' => by
      cases hc : Nat.ble (pc s) 1 with
      | false => rw [hc] at hs'; exact hI s hs hs'
      | true => exact h1 s hs (ble_iff.mp hc))
    (fun s hs hb => by
      rcases Nat.lt_or_ge (pc s) 2 with h' | h'
      · left; rw [ble_iff.mpr (show pc s ≤ 1 by omega)]; rfl
      · cases ci : bt I s with
        | true => left; cases Nat.ble (pc s) 1 <;> rfl
        | false =>
          right; left
          have hne73 : Nat.beq (Nat.land s 7) 3 = false := by
            rw [← Bool.not_eq_true]; intro he
            rw [hno73 s hs (beq_iff'.mp he)] at hb; exact Bool.false_ne_true hb
          have co : bt O s = false := by
            rw [← Bool.not_eq_true]; intro h; rw [hO s hs h] at hb; exact Bool.false_ne_true hb
          rw [ble_iff.mpr h', hne73, co]; rfl) with h5 | ⟨M, h5, h6⟩
  · left; push_cast at h5; linarith
  · refine Or.inr ⟨M, h5, fun s hs => ?_⟩
    have := h6 s hs
    rw [Bool.eq_iff_iff]
    exact ⟨fun h' => (this.2 h').resolve_right id, this.1⟩

private theorem inter_all_mem {D : Finset (Finset α)} (hcl : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D)
    (S : Finset (Finset α)) (hne : S.Nonempty) (hS : ∀ T ∈ S, T ∈ D) :
    ∃ U ∈ D, (∀ T ∈ S, U ⊆ T) ∧ ∀ x, (∀ T ∈ S, x ∈ T) → x ∈ U := by
  induction S using Finset.induction_on with
  | empty => exact absurd hne not_nonempty_empty
  | @insert T S hTS ih =>
    by_cases hSe : S.Nonempty
    · obtain ⟨U', hU'D, hU'sub, hU'mem⟩ := ih hSe fun A hA => hS A (mem_insert_of_mem hA)
      refine ⟨T ∩ U', hcl T (hS T (mem_insert_self _ _)) U' hU'D, ?_, ?_⟩
      · intro A hA
        rcases mem_insert.mp hA with rfl | hAS
        · exact inter_subset_left
        · exact inter_subset_right.trans (hU'sub A hAS)
      · intro x hx
        exact mem_inter.mpr ⟨hx T (mem_insert_self _ _), hU'mem x fun A hA => hx A (mem_insert_of_mem hA)⟩
    · rw [not_nonempty_iff_eq_empty] at hSe
      subst hSe
      refine ⟨T, hS T (mem_insert_self _ _), fun A hA => ?_, fun x hx => hx T (mem_insert_self _ _)⟩
      rw [mem_singleton.mp hA]

private theorem WW_low5 {g rho} (hg : Cod g rho) {l z : ℕ} (hl : l < 64)
    (l1 : ∀ j < 6, bt l j = true ↔ g (2 ^ j) = true)
    (l2 : ∀ s < 64, g s = true → Nat.land s l = s) (l3 : pc l ≤ rho.card) (h5 : pc l ≤ 5) (hz : z < 4)
    (hzl : Nat.land z l = z) : -4 ≤ WW g rho.card z := by
  by_cases h4 : pc l ≤ 4
  · linarith [WW_low hg hl l1 l2 l3 h4 hz hzl]
  have h5e : pc l = 5 := by omega
  refine le_trans ?_ (WW_mono l3)
  have h := List.all_eq_true.mp klow5 l (List.mem_range.mpr hl)
  rw [beq_iff'.mpr h5e, cond_true] at h
  have h := List.all_eq_true.mp h z (List.mem_range.mpr hz)
  rw [beq_iff'.mpr hzl, cond_true, chk5] at h
  have H0 : ∀ s < 64, cond (Nat.ble (pc s) 1) (Nat.beq (Nat.land s l) s) false = true → g s = true := by
    intro s hs h
    cases e : Nat.ble (pc s) 1 with
    | true => rw [e, cond_true] at h; exact sing_of hg.zero l1 s hs (ble_iff.mp e) (beq_iff'.mp h)
    | false => rw [e] at h; exact absurd h Bool.false_ne_true
  have H1 : ∀ s < 64, g s = true → cond (Nat.ble (pc s) 1) (Nat.beq (Nat.land s l) s) false = true ∨
      cond (Nat.ble 2 (pc s)) (Nat.beq (Nat.land s l) s) false = true ∨ False := by
    intro s hs h
    have e := beq_iff'.mpr (l2 s hs h)
    by_cases h1 : pc s ≤ 1
    · left; rw [ble_iff.mpr h1, cond_true]; exact e
    · right; left; rw [ble_iff.mpr (by omega : 2 ≤ pc s), cond_true]; exact e
  rcases run_sound (b := g) (K := fun _ => False) h hg.cl (fun _ h => h.elim) H0 H1 with h | ⟨M, h, _⟩
  · rw [valf] at h
    rw [WW]
    push_cast at h ⊢; linarith
  · exact absurd h Bool.false_ne_true

private theorem inn60_eq (M j : ℕ) :
    inn60 M j = ∑ s ∈ range 64, if bt M s = true ∧ Nat.land s 60 = s then Nat.land (Nat.shiftRight s j) 1 else 0 := by
  rw [inn60, sub60_eq, ← subs_sum, ← fold_sum (bt M) (fun s => Nat.land (Nat.shiftRight s j) 1) (subs 60) (ord_nd.filter _)]
  rfl

private theorem del_cn {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) (hQ : Q.card = 6) (hx : xs D R Q < 0)
    (a : α) (ha : a ∈ Q) :
    2 * ∑ T ∈ D.filter (· ⊆ Q.erase a), T.card + 18 ≤ 6 * (D.filter (· ⊆ Q.erase a)).card := by
  obtain ⟨f, h, _, _⟩ := listing2 (empty_subset Q) hQ (a := fun _ => (card_pos.mp (by omega : 0 < Q.card)).choose)
    (by simp) (by simp) (by simp)
  obtain ⟨hs, hR, hND⟩ := full F h hx
  rw [xs_code F h] at hx
  obtain ⟨M, hM, hb⟩ := classify (code_cod F h) hx
  obtain ⟨i, hi, rfl⟩ := h.ex ha
  obtain ⟨b1, b2⟩ := bt_mask1 i hi
  have e : Q.erase (f i) = emb f (63 - 2 ^ i) := by
    refine h.ext (erase_subset _ _) (h.emb_sub _) fun j hj => ?_
    rw [h.mem_emb hj, b2 j hj, mem_erase]
    exact ⟨fun h' e => h'.1 (e ▸ rfl), fun h' => ⟨fun e => h' (h.inj j hj i hi e), h.mem hj⟩⟩
  rw [e, mask_sum F h hs b1 hb fun c => c, ← sz_eq, card_eq_sum_ones, mask_sum F h hs b1 hb fun _ => 1, ← cn_eq]
  exact kdel_cn hM i hi

private theorem flip1_rep {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) (hQ : Q.card = 6) (hx : xs D R Q < 0)
    {a k} (ha : a ∈ Q) (hkQ : k ∉ Q) (hd : {k} ∉ D) (hkR : k ∈ R) :
    18 ≤ xs D R (insert k (Q.erase a)) := by
  obtain ⟨hR, _, hs, _⟩ := centre F hQ hx
  have hsub : D.filter (· ⊆ insert k (Q.erase a)) = D.filter (· ⊆ Q.erase a) :=
    filter_congr fun T hT => ⟨fun hTQ => by
      have hk : k ∉ T := fun hk => nodead F hT hk hd fun x hx hxk =>
        hs x (mem_of_mem_erase ((mem_insert.mp (hTQ hx)).resolve_left hxk))
      exact (subset_insert_iff_of_notMem hk).mp hTQ, fun h' => h'.trans (subset_insert k _)⟩
  have hIR : insert k (Q.erase a) ∩ R = insert k (Q.erase a) :=
    inter_eq_left.mpr (insert_subset hkR ((erase_subset _ _).trans hR))
  have hcard : (insert k (Q.erase a) ∩ R).card = 6 := by
    rw [hIR, card_insert_of_notMem (fun h => hkQ (mem_of_mem_erase h)), card_erase_of_mem ha, hQ]
  rw [xs_sum, hsub, hcard]
  have h1 := del_cn F hQ hx a ha
  have h2 : ∑ T ∈ D.filter (· ⊆ Q.erase a), ((6 : ℤ) - 2 * (T ∩ R).card) =
      6 * (D.filter (· ⊆ Q.erase a)).card - 2 * ∑ T ∈ D.filter (· ⊆ Q.erase a), (T.card : ℤ) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm, ← mul_sum]
    congr 1; congr 1
    refine sum_congr rfl fun T hT => ?_
    rw [inter_eq_left.mpr ((mem_filter.mp hT).2.trans ((erase_subset _ _).trans hR))]
  push_cast
  rw [h2]
  zify at h1
  linarith

/-- No member inside `Q` contains `k₁` or `k₂` when `{k₁, k₂} ∉ D` and all other points are live. -/
private theorem nodead2 {D : Finset (Finset α)} {R : Finset α} (F : Fam D R) {T k₁ k₂}
    (hT : T ∈ D) (hk : k₁ ∈ T) (d1 : {k₁} ∉ D) (d12 : ({k₁, k₂} : Finset α) ∉ D)
    (hl : ∀ x ∈ T, x ≠ k₁ → x ≠ k₂ → {x} ∈ D) : False := by
  obtain ⟨V, hV, hkV, hm⟩ := F.atom k₁
  have e := hm (V ∩ T) (F.cl V hV T hT) inter_subset_left ⟨k₁, mem_inter.mpr ⟨hkV, hk⟩⟩
  have hVT : V ⊆ T := e ▸ inter_subset_right
  by_cases h : ∃ x ∈ V, x ≠ k₁ ∧ x ≠ k₂
  · obtain ⟨x, hx, h1, h2⟩ := h
    have := hm {x} (hl x (hVT hx) h1 h2) (singleton_subset_iff.mpr hx) (singleton_nonempty x)
    rw [← this, mem_singleton] at hkV
    exact h1 hkV.symm
  · push Not at h
    by_cases h2 : k₂ ∈ V
    · have hVeq : V = {k₁, k₂} := by
        ext x; simp only [mem_insert, mem_singleton]
        refine ⟨fun hx => ?_, by rintro (rfl | rfl) <;> assumption⟩
        by_cases e1 : x = k₁
        · exact Or.inl e1
        · exact Or.inr (h x hx e1)
      exact d12 (hVeq ▸ hV)
    · have hVeq : V = {k₁} := eq_singleton_iff_unique_mem.mpr ⟨hkV, fun x hx => by
        by_contra e1; exact h2 ((h x hx e1) ▸ hx)⟩
      exact d1 (hVeq ▸ hV)

/-- When `{k₁, k₂} ∈ D` and `{k₁}, {k₂} ∉ D`, exactly one of `k₁, k₂` is in `R`. -/
private theorem joint_rep {D : Finset (Finset α)} {R : Finset α} (F : Fam D R) {k₁ k₂ : α}
    (n12 : k₁ ≠ k₂) (d1 : {k₁} ∉ D) (d2 : {k₂} ∉ D) (h12 : ({k₁, k₂} : Finset α) ∈ D) :
    (k₁ ∈ R ∧ k₂ ∉ R) ∨ (k₂ ∈ R ∧ k₁ ∉ R) := by
  have heq : ∀ T ∈ D, k₁ ∈ T ↔ k₂ ∈ T := by
    intro T hT
    have sub : T ∩ {k₁, k₂} ∈ D := F.cl T hT _ h12
    constructor
    · intro h1
      by_contra h2
      have : T ∩ {k₁, k₂} = {k₁} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩; exact rfl; exact absurd hx h2
        · rintro rfl; exact ⟨h1, Or.inl rfl⟩
      exact d1 (this ▸ sub)
    · intro h2
      by_contra h1
      have : T ∩ {k₁, k₂} = {k₂} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩; exact absurd hx h1; exact rfl
        · rintro rfl; exact ⟨h2, Or.inr rfl⟩
      exact d2 (this ▸ sub)
  obtain ⟨r, hr, hreq⟩ := F.rep k₁
  have hr12 : r ∈ ({k₁, k₂} : Finset α) := (hreq {k₁, k₂} h12).mp (mem_insert_self _ _)
  rcases mem_insert.mp hr12 with rfl | hr2
  · left
    refine ⟨hr, fun h2R => n12 (F.uni r hr k₂ h2R fun T hT => (hreq T hT).symm.trans (heq T hT))⟩
  · rw [mem_singleton] at hr2; subst hr2
    right
    refine ⟨hr, fun h1R => n12 (F.uni k₁ h1R r hr fun T hT => heq T hT)⟩

/-- Lower bound `-4 ≤ GG D R q` when `q.1` has at least one point outside `R` and `|q.1 ∩ q.2| ≤ 2`. -/
private theorem low5_nonR {D : Finset (Finset α)} {R : Finset α} (F : Fam D R) {q : Finset α × Finset α}
    (hQ : q.1.card = 6) (hQ' : q.2.card = 6) (hI : (q.1 ∩ q.2).card ≤ 2) {k : α} (hk : k ∈ q.1) (hkR : k ∉ R) :
    -4 ≤ GG D R q := by
  obtain ⟨a, A1, A2, A3⟩ := listing (q.1 ∩ q.2) k
  obtain ⟨f, h, hf, hf'⟩ := listing2 (inter_subset_left : q.1 ∩ q.2 ⊆ q.1) hQ A1 A2 A3
  have hg := code_cod F h
  obtain ⟨l, hl, l1, l2, l3⟩ := hg.mask
  have h5 : pc l ≤ 5 := by
    obtain ⟨i, hi, rfl⟩ := h.ex hk
    have hiR : i ∉ (range 6).filter fun j => f j ∈ R := fun h' => hkR (mem_filter.mp h').2
    have hli : ¬ bt l i = true := fun hb =>
      hg.dead i hi hiR (2 ^ i) (by interval_cases i <;> norm_num) ((l1 i hi).mp hb) (bt_pow' i hi)
    rw [pc_card l hl]
    have hsub : (range 6).filter (fun j => bt l j = true) ⊆ (range 6).erase i := fun t ht => by
      obtain ⟨t1, t2⟩ := mem_filter.mp ht
      exact mem_erase.mpr ⟨fun e => hli (e ▸ t2), t1⟩
    refine (card_le_card hsub).trans ?_
    rw [card_erase_of_mem (mem_range.mpr hi), card_range]
  set g := code D R q.1 f with hgdef
  set rho := (range 6).filter fun j => f j ∈ R with hrho
  obtain ⟨z1, z2⟩ := zz_spec (fun j => bt l j && decide (uu D R q.2 (f j) = 1)) 2 (by norm_num)
  generalize zz (fun j => bt l j && decide (uu D R q.2 (f j) = 1)) 2 = z at z1 z2
  have z1' : z < 4 := by simpa using z1
  have hzl : Nat.land z l = z := land_eq z (by omega) l hl fun j _ hj => by
    have := ((z2 j).mp hj).2
    rw [Bool.and_eq_true] at this
    exact this.1
  have hlr : ∀ j < 6, bt l j = true → j ∈ rho := fun j hj hb => by
    by_contra hn
    exact hg.dead j hj hn (2 ^ j) (by interval_cases j <;> norm_num) ((l1 j hj).mp hb) (bt_pow' j hj)
  have low := WW_low5 hg hl l1 l2 l3 h5 z1' hzl
  rw [← second hg z (by omega) fun j hj => by
    have h5' := (z2 j).mp hj
    rw [Bool.and_eq_true] at h5'
    exact hlr j (by omega) h5'.2.1] at low
  rw [GG, h.sum]
  refine low.trans (sum_le_sum fun j hj => ?_)
  obtain ⟨j1, j2⟩ := mem_filter.mp hj
  have hj6 := mem_range.mp j1
  rw [ee_code F h hj6 j2]
  by_cases hb : bt z j = true
  · have h5' := ((z2 j).mp hb).2
    rw [Bool.and_eq_true, decide_eq_true_eq] at h5'
    rw [if_pos hb, h5'.2]
  · have hu : uu D R q.2 (f j) = 2 := by
      by_contra hne
      have h6 := uu_bd D R q.2 (f j)
      have h7 : uu D R q.2 (f j) = 1 := by omega
      have h8 : f j ∈ q.2 := by
        by_contra hm
        exact hne (uu_out hm)
      have h9 : xs D R q.2 < 0 := by
        by_contra hm
        exact hne (by rw [uu, if_neg fun h' => hm h'.1])
      have hj2 : j < 2 := by
        by_contra hj2
        exact (mem_sdiff.mp (hf' j hj6 (by omega))).2 (mem_inter.mpr ⟨h.mem hj6, h8⟩)
      have hs := (centre F hQ' h9).2.2.1 (f j) h8
      have hpow : emb f (2 ^ j) = {f j} := by
        refine h.ext (h.emb_sub _) (singleton_subset_iff.mpr (h.mem hj6)) fun i hi => ?_
        rw [h.mem_emb hi, mem_singleton]
        exact ⟨fun e => by rw [bt_pow j hj6 i hi e], fun e => by rw [h.inj i hi j hj6 e]; exact bt_pow' j hj6⟩
      have hlj : bt l j = true := by
        rw [l1 j hj6]
        refine code_iff.mpr ⟨{f j}, hs, singleton_subset_iff.mpr (h.mem hj6), ?_⟩
        rw [hpow]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr j2)
      exact hb ((z2 j).mpr ⟨hj2, by rw [hlj, decide_eq_true h7]; rfl⟩)
    rw [if_neg hb, hu]

/-- Lower bound `0 ≤ GG D R q` when `q.1` contains `k₁, k₂` with `{k₁}, {k₂}, {k₁, k₂} ∉ D` and all other points live. -/
private theorem low4_nojoint {D : Finset (Finset α)} {R : Finset α} (F : Fam D R) {q : Finset α × Finset α}
    (hQ : q.1.card = 6) (hQ' : q.2.card = 6) (hI : (q.1 ∩ q.2).card ≤ 2) {k₁ k₂ : α}
    (h1 : k₁ ∈ q.1) (h2 : k₂ ∈ q.1) (n12 : k₁ ≠ k₂) (d1 : {k₁} ∉ D) (d2 : {k₂} ∉ D)
    (d12 : ({k₁, k₂} : Finset α) ∉ D) (hl : ∀ x ∈ q.1, x ≠ k₁ → x ≠ k₂ → {x} ∈ D) :
    0 ≤ GG D R q := by
  obtain ⟨a, A1, A2, A3⟩ := listing (q.1 ∩ q.2) k₁
  obtain ⟨f, h, hf, hf'⟩ := listing2 (inter_subset_left : q.1 ∩ q.2 ⊆ q.1) hQ A1 A2 A3
  have hg := code_cod F h
  obtain ⟨l, hl', l1, l2, l3⟩ := hg.mask
  have hpow : ∀ j < 6, emb f (2 ^ j) = {f j} := fun j hj => by
    refine h.ext (h.emb_sub _) (singleton_subset_iff.mpr (h.mem hj)) fun i hi => ?_
    rw [h.mem_emb hi, mem_singleton]
    exact ⟨fun e => by rw [bt_pow j hj i hi e], fun e => by rw [h.inj i hi j hj e]; exact bt_pow' j hj⟩
  have h4 : pc l ≤ 4 := by
    obtain ⟨i, hi, rfl⟩ := h.ex h1
    obtain ⟨j, hj, rfl⟩ := h.ex h2
    have hij : i ≠ j := fun e => n12 (congrArg f e)
    have hli : ¬ bt l i = true := fun hb => by
      obtain ⟨T, hT, hTQ, hTR⟩ := code_iff.mp ((l1 i hi).mp hb)
      rw [hpow i hi] at hTR
      have hki : f i ∈ T := (mem_inter.mp (hTR ▸ mem_singleton_self _)).1
      exact nodead2 F hT hki d1 d12 fun x hx hx1 hx2 => hl x (hTQ hx) hx1 hx2
    have hlj : ¬ bt l j = true := fun hb => by
      obtain ⟨T, hT, hTQ, hTR⟩ := code_iff.mp ((l1 j hj).mp hb)
      rw [hpow j hj] at hTR
      have hkj : f j ∈ T := (mem_inter.mp (hTR ▸ mem_singleton_self _)).1
      have d21 : ({f j, f i} : Finset α) ∉ D := by rwa [pair_comm]
      exact nodead2 F hT hkj d2 d21 fun x hx hx1 hx2 => hl x (hTQ hx) hx2 hx1
    rw [pc_card l hl']
    have hsub : (range 6).filter (fun t => bt l t = true) ⊆ ((range 6).erase i).erase j := fun t ht => by
      obtain ⟨t1, t2⟩ := mem_filter.mp ht
      exact mem_erase.mpr ⟨fun e => hlj (e ▸ t2), mem_erase.mpr ⟨fun e => hli (e ▸ t2), t1⟩⟩
    refine (card_le_card hsub).trans ?_
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_range.mpr hj⟩), card_erase_of_mem (mem_range.mpr hi), card_range]
  set g := code D R q.1 f with hgdef
  set rho := (range 6).filter fun j => f j ∈ R with hrho
  obtain ⟨z1, z2⟩ := zz_spec (fun j => bt l j && decide (uu D R q.2 (f j) = 1)) 2 (by norm_num)
  generalize zz (fun j => bt l j && decide (uu D R q.2 (f j) = 1)) 2 = z at z1 z2
  have z1' : z < 4 := by simpa using z1
  have hzl : Nat.land z l = z := land_eq z (by omega) l hl' fun j _ hj => by
    have := ((z2 j).mp hj).2
    rw [Bool.and_eq_true] at this
    exact this.1
  have hlr : ∀ j < 6, bt l j = true → j ∈ rho := fun j hj hb => by
    by_contra hn
    exact hg.dead j hj hn (2 ^ j) (by interval_cases j <;> norm_num) ((l1 j hj).mp hb) (bt_pow' j hj)
  have low := WW_low hg hl' l1 l2 l3 h4 z1' hzl
  rw [← second hg z (by omega) fun j hj => by
    have h5 := (z2 j).mp hj
    rw [Bool.and_eq_true] at h5
    exact hlr j (by omega) h5.2.1] at low
  rw [GG, h.sum]
  refine low.trans (sum_le_sum fun j hj => ?_)
  obtain ⟨j1, j2⟩ := mem_filter.mp hj
  have hj6 := mem_range.mp j1
  rw [ee_code F h hj6 j2]
  by_cases hb : bt z j = true
  · have h5 := ((z2 j).mp hb).2
    rw [Bool.and_eq_true, decide_eq_true_eq] at h5
    rw [if_pos hb, h5.2]
  · have hu : uu D R q.2 (f j) = 2 := by
      by_contra hne
      have h6 := uu_bd D R q.2 (f j)
      have h7 : uu D R q.2 (f j) = 1 := by omega
      have h8 : f j ∈ q.2 := by
        by_contra hm
        exact hne (uu_out hm)
      have h9 : xs D R q.2 < 0 := by
        by_contra hm
        exact hne (by rw [uu, if_neg fun h' => hm h'.1])
      have hj2 : j < 2 := by
        by_contra hj2
        exact (mem_sdiff.mp (hf' j hj6 (by omega))).2 (mem_inter.mpr ⟨h.mem hj6, h8⟩)
      have hs := (centre F hQ' h9).2.2.1 (f j) h8
      have hlj : bt l j = true := by
        rw [l1 j hj6]
        refine code_iff.mpr ⟨{f j}, hs, singleton_subset_iff.mpr (h.mem hj6), ?_⟩
        rw [hpow j hj6]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr j2)
      exact hb ((z2 j).mpr ⟨hj2, by rw [hlj, decide_eq_true h7]; rfl⟩)
    rw [if_neg hb, hu]

private theorem Hf.swap {I U : Finset α} {ι : α → α} {q : Finset α × Finset α}
    (h : Hf I U ι q) (hι : ∀ x ∈ U \ I, ι x ∈ U \ I ∧ ι (ι x) = x) : Hf I U ι (q.2, q.1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h2, h1, by rw [inter_comm, h3], by rw [union_comm, h4], fun x hx => ?_⟩
  have hn1 := Hf.not2 ⟨h1, h2, h3, h4, h5⟩ hx
  have hn2 := Hf.not2 ⟨h1, h2, h3, h4, h5⟩ (hι x hx).1
  rw [hn1, hn2]
  exact not_iff_not.mpr (h5 x hx)

/-- Exact formulas for Case A2 (`{k₁, k₂} ∉ D`, `k₁, k₂ ∉ R`). -/
private theorem del1_xs_noR {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) (hQ : Q.card = 6)
    (hs : ∀ x ∈ Q, {x} ∈ D) {a k : α} (ha : a ∈ Q) (hkQ : k ∉ Q) (hd : {k} ∉ D) (hkR : k ∉ R) :
    xs D R (insert k (Q.erase a)) =
      5 * (D.filter (· ⊆ Q.erase a)).card - 2 * ∑ T ∈ D.filter (· ⊆ Q.erase a), (T.card : ℤ) := by
  have hQR : Q ⊆ R := fun x hx => F.sing (hs x hx)
  have hsub : D.filter (· ⊆ insert k (Q.erase a)) = D.filter (· ⊆ Q.erase a) :=
    filter_congr fun T hT => ⟨fun hTQ => by
      have hk : k ∉ T := fun hk => nodead F hT hk hd fun x hx hxk =>
        hs x (mem_of_mem_erase ((mem_insert.mp (hTQ hx)).resolve_left hxk))
      exact (subset_insert_iff_of_notMem hk).mp hTQ, fun h' => h'.trans (subset_insert k _)⟩
  have hIR : insert k (Q.erase a) ∩ R = Q.erase a := by
    ext x; simp only [mem_inter, mem_insert]
    exact ⟨by rintro ⟨rfl | h, hxR⟩; exact absurd hxR hkR; exact h,
      fun h => ⟨Or.inr h, hQR (mem_of_mem_erase h)⟩⟩
  rw [xs_sum, hsub, hIR, card_erase_of_mem ha, hQ]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm, ← mul_sum]
  congr 1; congr 1
  refine sum_congr rfl fun T hT => ?_
  rw [inter_eq_left.mpr ((mem_filter.mp hT).2.trans ((erase_subset _ _).trans hQR))]

private theorem land3_bt : ∀ s < 64, Nat.land s 3 = 3 ↔ bt s 0 = true ∧ bt s 1 = true := by decide +kernel
private theorem bt_bit : ∀ s < 64, ∀ j < 6, Nat.land (Nat.shiftRight s j) 1 = if bt s j = true then 1 else 0 := by decide +kernel
private theorem land73_bt : ∀ s < 64, Nat.land s 7 = 3 ↔ bt s 0 = true ∧ bt s 1 = true ∧ bt s 2 = false := by decide +kernel

/-- Case A2 Subcase 2 (`xs P ≥ 0`, `{a₁, a₂} ∉ D`, all 6 singletons of `P` in `D`):
    the first three terms of `P`'s 4-tuple sum to at least `4`. -/
private theorem case3_P {D : Finset (Finset α)} {R P : Finset α} (F : Fam D R) (hP : P.card = 6)
    (hs : ∀ x ∈ P, {x} ∈ D) (hxp : 0 ≤ xs D R P) {a₁ a₂ k₁ k₂ : α}
    (ha1 : a₁ ∈ P) (ha2 : a₂ ∈ P) (hne : a₁ ≠ a₂) (hk1 : k₁ ∉ P) (hk2 : k₂ ∉ P)
    (d1 : {k₁} ∉ D) (d2 : {k₂} ∉ D) (r1 : k₁ ∉ R) (r2 : k₂ ∉ R)
    (hab : ({a₁, a₂} : Finset α) ∉ D) :
    4 ≤ vv (2 * xs D R P) + vv (2 * xs D R (insert k₁ (P.erase a₁))) +
        vv (2 * xs D R (insert k₂ (P.erase a₂))) := by
  have hd1 := deadpos F (by rw [card_insert_of_notMem (fun h => hk1 (mem_of_mem_erase h)), card_erase_of_mem ha1, hP])
    (mem_insert_self _ _) d1
  have hd2 := deadpos F (by rw [card_insert_of_notMem (fun h => hk2 (mem_of_mem_erase h)), card_erase_of_mem ha2, hP])
    (mem_insert_self _ _) d2
  by_cases h2 : 2 ≤ xs D R P
  · have c0 := vv_four h2
    have c1 := vv_nonneg (by omega : 0 ≤ 2 * xs D R (insert k₁ (P.erase a₁)))
    have c2 := vv_nonneg (by omega : 0 ≤ 2 * xs D R (insert k₂ (P.erase a₂)))
    linarith
  have hPR : P ⊆ R := fun x hx => F.sing (hs x hx)
  set F12 := D.filter fun T => T ⊆ P ∧ a₁ ∈ T ∧ a₂ ∈ T
  by_cases hF12 : F12.Nonempty
  swap
  · -- Case 0: no member below P contains both a₁ and a₂ -> xs(P) ≥ 2 via 1-node runB0!
    have hS : ({a₁, a₂} : Finset α) ⊆ P := insert_subset ha1 (singleton_subset_iff.mpr ha2)
    let a : ℕ → α := fun i => if i = 0 then a₁ else a₂
    have A1 : ∀ i < ({a₁, a₂} : Finset α).card, ∀ j < ({a₁, a₂} : Finset α).card, a i = a j → i = j := by
      rw [card_pair hne]; intro i hi j hj e
      interval_cases i <;> interval_cases j <;> simp [a, hne, hne.symm] at e ⊢
    have A2 : ∀ i < ({a₁, a₂} : Finset α).card, a i ∈ ({a₁, a₂} : Finset α) := by
      rw [card_pair hne]; intro i hi; interval_cases i <;> simp [a]
    have A3 : ∀ x ∈ ({a₁, a₂} : Finset α), ∃ i < ({a₁, a₂} : Finset α).card, a i = x := by
      rw [card_pair hne]; intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact ⟨0, by omega, rfl⟩
      · rw [mem_singleton] at hx; subst hx; exact ⟨1, by omega, rfl⟩
    obtain ⟨f, h, hf, _⟩ := listing2 hS hP A1 A2 A3
    have hf0 : f 0 = a₁ := by simpa [card_pair hne, a] using hf 0 (by rw [card_pair hne]; omega)
    have hf1 : f 1 = a₂ := by simpa [card_pair hne, a] using hf 1 (by rw [card_pair hne]; omega)
    set b := code D R P f
    have hcod := code_cod F h
    have hrho : (range 6).filter (fun j => f j ∈ R) = range 6 :=
      filter_true_of_mem fun j hj => hPR (h.mem (mem_range.mp hj))
    have hxs_eq : xs D R P = valf (fun _ => 6) (fun t => 2 * pc t) b := by
      rw [xs_code F h, hcod.sum, hrho, card_range, valf]
      refine sum_congr rfl fun s _ => ?_
      split_ifs
      · push_cast; ring
      · rfl
    have h1 : ∀ s < 64, pc s ≤ 1 → b s = true := fun s hs' hpc => by
      rcases Nat.eq_zero_or_pos (pc s) with h0 | hp
      · rw [pc_zero s hs' h0]; exact hcod.zero
      · obtain ⟨j, hj, rfl⟩ := pc_one s hs' (by omega)
        have hpow : emb f (2 ^ j) = {f j} := by
          refine h.ext (h.emb_sub _) (singleton_subset_iff.mpr (h.mem hj)) fun i hi => ?_
          rw [h.mem_emb hi, mem_singleton]
          exact ⟨fun e => by rw [bt_pow j hj i hi e], fun e => by rw [h.inj i hi j hj e]; exact bt_pow' j hj⟩
        exact (code_live F (fun x hx => hs x (h.emb_sub _ hx)) (h.emb_sub _)).mpr (hpow ▸ hs (f j) (h.mem hj))
    have hno3 : ∀ s < 64, Nat.land s 3 = 3 → b s = false := fun s hs' h3 => by
      obtain ⟨hb0, hb1⟩ := (land3_bt s hs').mp h3
      rw [← Bool.not_eq_true]; intro hbs
      have hD := (code_live F (fun x hx => hs x (h.emb_sub _ hx)) (h.emb_sub _)).mp hbs
      have ha1m : a₁ ∈ emb f s := hf0 ▸ (h.mem_emb (by omega) s).mpr hb0
      have ha2m : a₂ ∈ emb f s := hf1 ▸ (h.mem_emb (by omega) s).mpr hb1
      exact hF12 ⟨emb f s, mem_filter.mpr ⟨hD, h.emb_sub s, ha1m, ha2m⟩⟩
    exact absurd (hxs_eq.symm ▸ runB0_sound hcod.cl h1 hno3) h2
  · -- Case c: intersect all T ∈ F12 to get U ∈ D with {a₁, a₂} ⊊ U; pick c ∈ U \ {a₁, a₂}
    obtain ⟨U, hUD, hUsub, hUmem⟩ := inter_all_mem F.cl F12 hF12 fun T hT => (mem_filter.mp hT).1
    obtain ⟨T0, hT0⟩ := hF12
    have hUP : U ⊆ P := (hUsub T0 hT0).trans (mem_filter.mp hT0).2.1
    have ha1U : a₁ ∈ U := hUmem a₁ fun T hT => (mem_filter.mp hT).2.2.1
    have ha2U : a₂ ∈ U := hUmem a₂ fun T hT => (mem_filter.mp hT).2.2.2
    have hc_ex : ∃ c ∈ U, c ≠ a₁ ∧ c ≠ a₂ := by
      by_contra hc; push Not at hc
      have hUeq : U = {a₁, a₂} := by
        ext x; simp only [mem_insert, mem_singleton]
        refine ⟨fun hx => ?_, by rintro (rfl | rfl) <;> assumption⟩
        by_cases e1 : x = a₁
        · exact Or.inl e1
        · exact Or.inr (hc x hx e1)
      exact hab (hUeq ▸ hUD)
    obtain ⟨c, hcU, hc1, hc2⟩ := hc_ex
    have hcP : c ∈ P := hUP hcU
    set S3 : Finset α := {a₁, a₂, c}
    have hS3P : S3 ⊆ P := insert_subset ha1 (insert_subset ha2 (singleton_subset_iff.mpr hcP))
    have hS3card : S3.card = 3 := by
      rw [card_insert_of_notMem (by simp [hne, hc1.symm]), card_pair hc2.symm]
    let a : ℕ → α := fun i => if i = 0 then a₁ else if i = 1 then a₂ else c
    have A1 : ∀ i < S3.card, ∀ j < S3.card, a i = a j → i = j := by
      rw [hS3card]; intro i hi j hj e
      interval_cases i <;> interval_cases j <;> simp [a, hne, hne.symm, hc1, hc1.symm, hc2, hc2.symm] at e ⊢
    have A2 : ∀ i < S3.card, a i ∈ S3 := by
      rw [hS3card]; intro i hi; interval_cases i <;> simp [a, S3]
    have A3 : ∀ x ∈ S3, ∃ i < S3.card, a i = x := by
      rw [hS3card]; intro x hx; simp only [S3, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
    obtain ⟨f, h, hf, _⟩ := listing2 hS3P hP A1 A2 A3
    have hf0 : f 0 = a₁ := by simpa [hS3card, a] using hf 0 (by rw [hS3card]; omega)
    have hf1 : f 1 = a₂ := by simpa [hS3card, a] using hf 1 (by rw [hS3card]; omega)
    have hf2 : f 2 = c := by simpa [hS3card, a] using hf 2 (by rw [hS3card]; omega)
    set b := code D R P f
    have hcod := code_cod F h
    have hrho : (range 6).filter (fun j => f j ∈ R) = range 6 :=
      filter_true_of_mem fun j hj => hPR (h.mem (mem_range.mp hj))
    have hxs_eq : xs D R P = valf (fun _ => 6) (fun t => 2 * pc t) b := by
      rw [xs_code F h, hcod.sum, hrho, card_range, valf]
      refine sum_congr rfl fun s _ => ?_
      split_ifs
      · push_cast; ring
      · rfl
    have h1 : ∀ s < 64, pc s ≤ 1 → b s = true := fun s hs' hpc => by
      rcases Nat.eq_zero_or_pos (pc s) with h0 | hp
      · rw [pc_zero s hs' h0]; exact hcod.zero
      · obtain ⟨j, hj, rfl⟩ := pc_one s hs' (by omega)
        have hpow : emb f (2 ^ j) = {f j} := by
          refine h.ext (h.emb_sub _) (singleton_subset_iff.mpr (h.mem hj)) fun i hi => ?_
          rw [h.mem_emb hi, mem_singleton]
          exact ⟨fun e => by rw [bt_pow j hj i hi e], fun e => by rw [h.inj i hi j hj e]; exact bt_pow' j hj⟩
        exact (code_live F (fun x hx => hs x (h.emb_sub _ hx)) (h.emb_sub _)).mpr (hpow ▸ hs (f j) (h.mem hj))
    have hno73 : ∀ s < 64, Nat.land s 7 = 3 → b s = false := fun s hs' h73 => by
      obtain ⟨hb0, hb1, hb2⟩ := (land73_bt s hs').mp h73
      rw [← Bool.not_eq_true]; intro hbs
      have hD := (code_live F (fun x hx => hs x (h.emb_sub _ hx)) (h.emb_sub _)).mp hbs
      have ha1m : a₁ ∈ emb f s := hf0 ▸ (h.mem_emb (by omega) s).mpr hb0
      have ha2m : a₂ ∈ emb f s := hf1 ▸ (h.mem_emb (by omega) s).mpr hb1
      have hmemF : emb f s ∈ F12 := mem_filter.mpr ⟨hD, h.emb_sub s, ha1m, ha2m⟩
      have hcm : c ∈ emb f s := hUsub _ hmemF hcU
      have hb2t : bt s 2 = true := (h.mem_emb (by omega) s).mp (hf2.symm ▸ hcm)
      rw [hb2] at hb2t; exact Bool.false_ne_true hb2t
    have hb3 : b 3 = false := hno73 3 (by omega) (by decide)
    have hRB := runBc_sound hcod.cl h1 hno73
    have R' : 2 ≤ valf (fun _ => 6) (fun t => 2 * pc t) b ∨ ∃ M, leaf3 M = true ∧ ∀ s < 64, b s = bt M s := by
      cases c2 : b 62 with
      | false =>
        exact hRB 0 (2 ^ 62) kBc1 (fun s hs' h' => absurd h' (nope s hs'))
          (fun s hs' h' => (mem62 s hs' h') ▸ c2)
      | true =>
        exact hRB (2 ^ 62) 0 kBc2 (fun s hs' h' => (mem62 s hs' h') ▸ c2)
          (fun s hs' h' => absurd h' (nope s hs'))
    rcases R' with hge | ⟨M, hleaf, hM⟩
    · exact absurd (hxs_eq.symm ▸ hge) h2
    have hM3 : bt M 3 = false := by rw [← hM 3 (by omega), hb3]
    have hxs_M : xs D R P = 6 * (tot M : ℤ) - 2 * (sin M : ℤ) := by
      rw [xs_code F h, hrho, EE_sum hM]
    have hnotlt : Nat.blt (6 * tot M) (2 * sin M) = false := by
      rw [← Bool.not_eq_true]
      intro hlt
      have := Nat.blt_eq.mp hlt
      omega
    rw [leaf3, hM3, hnotlt, Bool.false_or, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at hleaf
    obtain ⟨⟨hge62, hge61⟩, hsum4⟩ := hleaf
    have hge62' := ble_iff.mp hge62
    have hge61' := ble_iff.mp hge61
    have hsum4' := ble_iff.mp hsum4
    have e62 : P.erase a₁ = emb f 62 := by
      obtain ⟨_, b2⟩ := bt_mask1 0 (by omega)
      refine h.ext (erase_subset _ _) (h.emb_sub _) fun j hj => ?_
      rw [h.mem_emb hj, show (62 : ℕ) = 63 - 2 ^ 0 by norm_num, b2 j hj, mem_erase]
      exact ⟨fun h' e => h'.1 (by rw [e, hf0]), fun h' => ⟨fun e => h' (h.inj j hj 0 (by omega) (e.trans hf0.symm)), h.mem hj⟩⟩
    have e61 : P.erase a₂ = emb f 61 := by
      obtain ⟨_, b2⟩ := bt_mask1 1 (by omega)
      refine h.ext (erase_subset _ _) (h.emb_sub _) fun j hj => ?_
      rw [h.mem_emb hj, show (61 : ℕ) = 63 - 2 ^ 1 by norm_num, b2 j hj, mem_erase]
      exact ⟨fun h' e => h'.1 (by rw [e, hf1]), fun h' => ⟨fun e => h' (h.inj j hj 1 (by omega) (e.trans hf1.symm)), h.mem hj⟩⟩
    have hd1_M : xs D R (insert k₁ (P.erase a₁)) = 5 * (cnl M sub62 : ℤ) - 2 * (szl M sub62 : ℤ) := by
      rw [del1_xs_noR F hP hs ha1 hk1 d1 r1, e62,
        show ∑ T ∈ D.filter (· ⊆ emb f 62), (T.card : ℤ) = (∑ T ∈ D.filter (· ⊆ emb f 62), T.card : ℕ) by push_cast; rfl,
        mask_sum F h hs (by omega) hM fun c => c, ← sz_eq, card_eq_sum_ones, mask_sum F h hs (by omega) hM fun _ => 1, ← cn_eq,
        cn, sz, ← sub62_eq]
    have hd2_M : xs D R (insert k₂ (P.erase a₂)) = 5 * (cnl M sub61 : ℤ) - 2 * (szl M sub61 : ℤ) := by
      rw [del1_xs_noR F hP hs ha2 hk2 d2 r2, e61,
        show ∑ T ∈ D.filter (· ⊆ emb f 61), (T.card : ℤ) = (∑ T ∈ D.filter (· ⊆ emb f 61), T.card : ℕ) by push_cast; rfl,
        mask_sum F h hs (by omega) hM fun c => c, ← sz_eq, card_eq_sum_ones, mask_sum F h hs (by omega) hM fun _ => 1, ← cn_eq,
        cn, sz, ← sub61_eq]
    have hxs_le : 2 * sin M ≤ 6 * tot M := by omega
    have h0_eq : vv (2 * xs D R P) = (vvN (2 * (6 * tot M - 2 * sin M)) : ℤ) := by
      rw [vvN_eq, hxs_M]; congr 1; omega
    have h1_eq : vv (2 * xs D R (insert k₁ (P.erase a₁))) = (vvN (2 * (5 * cnl M sub62 - 2 * szl M sub62)) : ℤ) := by
      rw [vvN_eq, hd1_M]; congr 1; omega
    have h2_eq : vv (2 * xs D R (insert k₂ (P.erase a₂))) = (vvN (2 * (5 * cnl M sub61 - 2 * szl M sub61)) : ℤ) := by
      rw [vvN_eq, hd2_M]; congr 1; omega
    rw [h0_eq, h1_eq, h2_eq]
    exact_mod_cast hsum4'

/-- Exact evaluation of `GG D R q₁₂` in Case A2 when `Q` is encoded by `f` with `f 0 = a₁, f 1 = a₂, f 2 = i₀, f 3 = i₁`. -/
private theorem gg12_eq {D : Finset (Finset α)} {R Q P I : Finset α} {f : ℕ → α} (F : Fam D R)
    (h : En Q f) (hs : ∀ x ∈ Q, {x} ∈ D) {M : ℕ} (hM : ∀ s < 64, code D R Q f s = bt M s)
    {a₁ a₂ k₁ k₂ i₀ i₁ : α} (hf0 : f 0 = a₁) (hf1 : f 1 = a₂) (hf2 : f 2 = i₀) (hf3 : f 3 = i₁)
    (hIeq : I = {i₀, i₁}) (hQI : Q ∩ P = I ∪ {a₁, a₂})
    (hk1 : k₁ ∉ Q) (hk2 : k₂ ∉ Q) (d1 : {k₁} ∉ D) (d2 : {k₂} ∉ D) (d12 : ({k₁, k₂} : Finset α) ∉ D)
    (r1 : k₁ ∉ R) (r2 : k₂ ∉ R) :
    GG D R (insert k₁ (insert k₂ ((Q.erase a₁).erase a₂)), P) =
      gg12 M ((if xs D R P < 0 ∧ ee D P i₀ < 0 then 4 else 0) +
              (if xs D R P < 0 ∧ ee D P i₁ < 0 then 8 else 0)) := by
  have hQR : Q ⊆ R := fun x hx => F.sing (hs x hx)
  set W := (Q.erase a₁).erase a₂
  set Q12 := insert k₁ (insert k₂ W)
  have hWsub : W ⊆ Q := (erase_subset _ _).trans (erase_subset _ _)
  have hsub : D.filter (· ⊆ Q12) = D.filter (· ⊆ W) :=
    filter_congr fun T hT => ⟨fun hTQ => by
      have hl : ∀ x ∈ T, x ≠ k₁ → x ≠ k₂ → {x} ∈ D := fun x hx h1 h2 =>
        hs x (hWsub ((mem_insert.mp ((mem_insert.mp (hTQ hx)).resolve_left h1)).resolve_left h2))
      have hk1T : k₁ ∉ T := fun hk => nodead2 F hT hk d1 d12 hl
      have d21 : ({k₂, k₁} : Finset α) ∉ D := by rwa [pair_comm]
      have hk2T : k₂ ∉ T := fun hk => nodead2 F hT hk d2 d21 fun x hx h2 h1 => hl x hx h1 h2
      exact (subset_insert_iff_of_notMem hk2T).mp ((subset_insert_iff_of_notMem hk1T).mp hTQ),
      fun h' => h'.trans ((subset_insert k₂ _).trans (subset_insert k₁ _))⟩
  have hIR : Q12.filter (· ∈ R) = W := by
    ext x; simp only [mem_filter, Q12, mem_insert]
    exact ⟨by rintro ⟨rfl | rfl | hxW, hxR⟩; exact absurd hxR r1; exact absurd hxR r2; exact hxW,
      fun hxW => ⟨Or.inr (Or.inr hxW), hQR (hWsub hxW)⟩⟩
  have heeW : ∀ x, ee D Q12 x = ee D W x := fun x => by
    simp only [ee, ← filter_filter, hsub]
  have e60 : W = emb f 60 := by
    have b2 := fun j hj => (bt_mask2 0 (by omega) 1 (by omega) j hj).resolve_left (by omega)
    refine h.ext hWsub (h.emb_sub _) fun j hj => ?_
    rw [h.mem_emb hj, show (60 : ℕ) = 63 - 2 ^ 0 - 2 ^ 1 by norm_num, b2 j hj, mem_erase, mem_erase]
    exact ⟨fun h' => ⟨fun e => h'.2.1 (by rw [e, hf0]), fun e => h'.1 (by rw [e, hf1])⟩,
      fun h' => ⟨fun e => h'.2 (h.inj j hj 1 (by omega) (e.trans hf1.symm)),
        fun e => h'.1 (h.inj j hj 0 (by omega) (e.trans hf0.symm)), h.mem hj⟩⟩
  have hxsW : xs D R W = 4 * (cnl M sub60 : ℤ) - 2 * (szl M sub60 : ℤ) := by
    have hWR : W ∩ R = W := inter_eq_left.mpr (hWsub.trans hQR)
    have hQ6 : Q.card = 6 := by
      rw [← h.img, card_image_of_injOn (fun i hi j hj e => h.inj i (mem_range.mp hi) j (mem_range.mp hj) e), card_range]
    have hWcard : W.card = 4 := by
      have ha12 : a₁ ≠ a₂ := fun e => by have := h.inj 0 (by omega) 1 (by omega) (hf0.trans (e.trans hf1.symm)); omega
      rw [card_erase_of_mem (mem_erase.mpr ⟨ha12.symm, hf1 ▸ h.mem (by omega)⟩),
        card_erase_of_mem (hf0 ▸ h.mem (by omega)), hQ6]
    rw [xs_sum, hWR, hWcard, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm, ← mul_sum]
    have hsum_eq : ∑ T ∈ D.filter (· ⊆ W), ((T ∩ R).card : ℤ) = (∑ T ∈ D.filter (· ⊆ W), T.card : ℕ) := by
      push_cast; refine sum_congr rfl fun T hT => ?_
      rw [inter_eq_left.mpr ((mem_filter.mp hT).2.trans (hWsub.trans hQR))]
    rw [hsum_eq, e60, mask_sum F h hs (by omega) hM fun c => c, ← sz_eq, card_eq_sum_ones,
      mask_sum F h hs (by omega) hM fun _ => 1, ← cn_eq, cn, sz, ← sub60_eq]; push_cast; rfl
  have hee_emb : ∀ j < 6, ee D W (f j) = (cnl M sub60 : ℤ) - 2 * (inn60 M j : ℤ) := by
    intro j hj
    have h1 : ee D W (f j) = ((D.filter (· ⊆ W)).card : ℤ) - 2 * ((D.filter fun T => T ⊆ W ∧ f j ∈ T).card : ℤ) := by
      rw [ee]
      have hsplit := card_filter_add_card_filter_not (s := D.filter (· ⊆ W)) (p := fun T => f j ∈ T)
      rw [filter_filter, filter_filter] at hsplit
      zify at hsplit; linarith
    rw [h1, e60, card_eq_sum_ones, mask_sum F h hs (by omega) hM fun _ => 1, ← cn_eq, cn, ← sub60_eq]
    congr 2
    have hbij : (D.filter fun T => T ⊆ emb f 60 ∧ f j ∈ T).card =
        ∑ s ∈ range 64, if bt M s = true ∧ Nat.land s 60 = s then Nat.land (Nat.shiftRight s j) 1 else 0 := by
      rw [card_eq_sum_ones]
      symm
      have hstep : ∑ s ∈ range 64, (if bt M s = true ∧ Nat.land s 60 = s then Nat.land (Nat.shiftRight s j) 1 else 0) =
          ∑ s ∈ (range 64).filter (fun s => bt M s = true ∧ Nat.land s 60 = s ∧ bt s j = true), 1 := by
        rw [sum_filter]
        refine sum_congr rfl fun s hs' => ?_
        by_cases hA : bt M s = true ∧ Nat.land s 60 = s
        · rw [if_pos hA, bt_bit s (mem_range.mp hs') j hj]
          by_cases hB : bt s j = true
          · rw [if_pos hB, if_pos ⟨hA.1, hA.2, hB⟩]
          · rw [if_neg hB, if_neg (fun h' => hB h'.2.2)]
        · rw [if_neg hA, if_neg (fun h' => hA ⟨h'.1, h'.2.1⟩)]
      rw [hstep]
      refine sum_bij (fun s _ => emb f s) ?_ ?_ ?_ ?_
      · intro s hs'
        obtain ⟨h1, h2, h3, h4⟩ := mem_filter.mp hs'
        refine mem_filter.mpr ⟨(code_live F (fun x hx => hs x (h.emb_sub s hx)) (h.emb_sub s)).mp
          ((hM s (mem_range.mp h1)).trans h2), ?_, (h.mem_emb hj s).mpr h4⟩
        rw [← h3, h.emb_land]; exact inter_subset_right
      · intro s h1 t h2 e
        exact h.emb_inj (mem_range.mp (mem_filter.mp h1).1) (mem_range.mp (mem_filter.mp h2).1) e
      · intro T hT
        obtain ⟨h1, h2, h3⟩ := mem_filter.mp hT
        obtain ⟨s, h4, rfl⟩ := h.emb_surj (h2.trans (h.emb_sub 60))
        refine ⟨s, mem_filter.mpr ⟨mem_range.mpr h4, ?_, ?_, (h.mem_emb hj s).mp h3⟩, rfl⟩
        · rw [← hM s h4]; exact (code_live F (fun x hx => hs x (h.emb_sub s hx)) (h.emb_sub s)).mpr h1
        · refine h.emb_inj (land_lt h4) h4 ?_
          rw [h.emb_land, inter_eq_left.mpr h2]
      · intro _ _; rfl
    rw [hbij, ← inn60_eq]
  have hi0W : i₀ ∈ W := by
    have h02 : i₀ ≠ a₁ := fun e => by have := h.inj 2 (by omega) 0 (by omega) (hf2.trans (e.trans hf0.symm)); omega
    have h12 : i₀ ≠ a₂ := fun e => by have := h.inj 2 (by omega) 1 (by omega) (hf2.trans (e.trans hf1.symm)); omega
    exact mem_erase.mpr ⟨h12, mem_erase.mpr ⟨h02, hf2 ▸ h.mem (by omega)⟩⟩
  have hi1W : i₁ ∈ W := by
    have h03 : i₁ ≠ a₁ := fun e => by have := h.inj 3 (by omega) 0 (by omega) (hf3.trans (e.trans hf0.symm)); omega
    have h13 : i₁ ≠ a₂ := fun e => by have := h.inj 3 (by omega) 1 (by omega) (hf3.trans (e.trans hf1.symm)); omega
    exact mem_erase.mpr ⟨h13, mem_erase.mpr ⟨h03, hf3 ▸ h.mem (by omega)⟩⟩
  have hi01 : i₀ ≠ i₁ := fun e => by have := h.inj 2 (by omega) 3 (by omega) (hf2.trans (e.trans hf3.symm)); omega
  have hGG : GG D R (Q12, P) = 2 * xs D R W -
      (if xs D R P < 0 ∧ ee D P i₀ < 0 then ee D W i₀ else 0) -
      (if xs D R P < 0 ∧ ee D P i₁ < 0 then ee D W i₁ else 0) := by
    rw [GG, hIR]
    have hsplit : ∑ k ∈ W, uu D R P k * ee D Q12 k =
        2 * ∑ k ∈ W, ee D W k - ∑ k ∈ W, if xs D R P < 0 ∧ ee D P k < 0 then ee D W k else 0 := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [heeW k, uu]
      split_ifs <;> ring
    rw [hsplit]
    have hxsW' : ∑ k ∈ W, ee D W k = xs D R W := by
      rw [xs, filter_true_of_mem fun k hk => hQR (hWsub hk)]
    rw [hxsW']
    have hsumI : ∑ k ∈ W, (if xs D R P < 0 ∧ ee D P k < 0 then ee D W k else 0) =
        ∑ k ∈ ({i₀, i₁} : Finset α), (if xs D R P < 0 ∧ ee D P k < 0 then ee D W k else 0) := by
      symm
      refine sum_subset (insert_subset hi0W (singleton_subset_iff.mpr hi1W)) fun k hkW hkI => ?_
      have hkP : k ∉ P := fun hkP => by
        have hkQP : k ∈ Q ∩ P := mem_inter.mpr ⟨hWsub hkW, hkP⟩
        rw [hQI, hIeq, mem_union] at hkQP
        rcases hkQP with hkI' | hka
        · exact hkI hkI'
        · rcases mem_insert.mp hka with rfl | hka
          · exact (mem_erase.mp (mem_erase.mp hkW).2).1 rfl
          · rw [mem_singleton] at hka; exact (mem_erase.mp hkW).1 hka
      exact if_neg fun h' => not_lt.mpr (ee_nonneg hkP) h'.2
    rw [hsumI, sum_pair hi01]
    ring
  rw [hGG, hxsW, ← hf2, ← hf3, hee_emb 2 (by omega), hee_emb 3 (by omega), gg12]
  by_cases hc1 : xs D R P < 0 ∧ ee D P (f 2) < 0 <;> by_cases hc2 : xs D R P < 0 ∧ ee D P (f 3) < 0
  · rw [if_pos hc1, if_pos hc2, if_pos hc1, if_pos hc2, if_pos (by decide : bt (4 + 8) 2 = true), if_pos (by decide : bt (4 + 8) 3 = true)]
  · rw [if_pos hc1, if_neg hc2, if_pos hc1, if_neg hc2, if_pos (by decide : bt (4 + 0) 2 = true), if_neg (by decide : ¬ bt (4 + 0) 3 = true)]
  · rw [if_neg hc1, if_pos hc2, if_neg hc1, if_pos hc2, if_neg (by decide : ¬ bt (0 + 8) 2 = true), if_pos (by decide : bt (0 + 8) 3 = true)]
  · rw [if_neg hc1, if_neg hc2, if_neg hc1, if_neg hc2, if_neg (by decide : ¬ bt (0 + 0) 2 = true), if_neg (by decide : ¬ bt (0 + 0) 3 = true)]

private theorem fl_comm {k₁ a₁ k₂ a₂ : α} (h1 : k₁ ≠ k₂) (h2 : k₁ ≠ a₂) (h3 : a₁ ≠ k₂) (h4 : a₁ ≠ a₂)
    (S : Finset α) : fl k₁ a₁ (fl k₂ a₂ S) = fl k₂ a₂ (fl k₁ a₁ S) := by
  ext x; simp only [mem_fl]
  have sw : Equiv.swap k₂ a₂ (Equiv.swap k₁ a₁ x) = Equiv.swap k₁ a₁ (Equiv.swap k₂ a₂ x) := by
    by_cases c1 : x = k₁
    · subst c1; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
    · by_cases c2 : x = a₁
      · subst c2; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
      · by_cases c3 : x = k₂
        · subst c3; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
        · by_cases c4 : x = a₂
          · subst c4; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
          · simp [Equiv.swap_apply_of_ne_of_ne c1 c2, Equiv.swap_apply_of_ne_of_ne c3 c4]
  rw [sw]

private def τ2 (k₁ a₁ k₂ a₂ : α) (q : Finset α × Finset α) : Finset α × Finset α :=
  ((tf k₁ a₁ (tf k₂ a₂ q)).2, (tf k₁ a₁ (tf k₂ a₂ q)).1)

set_option maxHeartbeats 1200000 in
/-- Main 8-tuple nonnegativity for two dead points with `|I| = 2`. -/
private theorem eight2 {D : Finset (Finset α)} {R : Finset α} (F : Fam D R) {I U : Finset α} {ι : α → α}
    (hι : ∀ x ∈ U \ I, ι x ∈ U \ I ∧ ι (ι x) = x) (hI : I.card = 2) {k₁ k₂ : α}
    (h1 : k₁ ∈ U \ I) (h2 : k₂ ∈ U \ I) (d1 : {k₁} ∉ D) (d2 : {k₂} ∉ D) (n12 : k₁ ≠ k₂)
    (hlive : ∀ x ∈ U, x ≠ k₁ → x ≠ k₂ → {x} ∈ D)
    {q : Finset α × Finset α} (hq : Hf I U ι q) (a1 : ι k₁ ∈ q.1) (a2 : ι k₂ ∈ q.1) :
    0 ≤ ((vv (GG D R q) + vv (GG D R (tf k₁ (ι k₁) q))) +
         (vv (GG D R (tf k₂ (ι k₂) q)) + vv (GG D R (tf k₁ (ι k₁) (tf k₂ (ι k₂) q))))) +
        ((vv (GG D R (τ2 k₁ (ι k₁) k₂ (ι k₂) q)) + vv (GG D R (tf k₁ (ι k₁) (τ2 k₁ (ι k₁) k₂ (ι k₂) q)))) +
         (vv (GG D R (tf k₂ (ι k₂) (τ2 k₁ (ι k₁) k₂ (ι k₂) q))) +
          vv (GG D R (tf k₁ (ι k₁) (tf k₂ (ι k₂) (τ2 k₁ (ι k₁) k₂ (ι k₂) q)))))) := by
  set q1 := tf k₁ (ι k₁) q
  set q2 := tf k₂ (ι k₂) q
  set q12 := tf k₁ (ι k₁) (tf k₂ (ι k₂) q)
  set p := τ2 k₁ (ι k₁) k₂ (ι k₂) q
  set p1 := tf k₁ (ι k₁) p
  set p2 := tf k₂ (ι k₂) p
  set p12 := tf k₁ (ι k₁) (tf k₂ (ι k₂) p)
  have inj : ∀ x ∈ U \ I, ∀ y ∈ U \ I, x ≠ y → ι x ≠ ι y := fun x hx y hy hn e =>
    hn (by rw [← (hι x hx).2, e, (hι y hy).2])
  have m12 : ι k₁ ≠ ι k₂ := inj _ h1 _ h2 n12
  have o1 : k₁ ∉ q.1 := fun h => (hq.2.2.2.2 _ h1).mp h a1
  have o2 : k₂ ∉ q.1 := fun h => (hq.2.2.2.2 _ h2).mp h a2
  have hq1 := hq.flip hι h1
  have hq2 := hq.flip hι h2
  have hq12 := hq2.flip hι h1
  have hp : Hf I U ι p := hq12.swap hι
  have hp1 := hp.flip hι h1
  have hp2 := hp.flip hι h2
  have hp12 := hp2.flip hι h1
  have e1 : q1.1 = insert k₁ (q.1.erase (ι k₁)) := fl_eq a1 o1
  have e2 : q2.1 = insert k₂ (q.1.erase (ι k₂)) := fl_eq a2 o2
  have e12 : q12.1 = insert k₁ (insert k₂ ((q.1.erase (ι k₁)).erase (ι k₂))) := fl2 a1 a2 m12 o1 o2 n12
  have ha1k1 : ι k₁ ≠ k₁ := fun e => o1 (e ▸ a1)
  have ha1k2 : ι k₁ ≠ k₂ := fun e => o2 (e ▸ a1)
  have ha2k1 : ι k₂ ≠ k₁ := fun e => o1 (e ▸ a2)
  have ha2k2 : ι k₂ ≠ k₂ := fun e => o2 (e ▸ a2)
  have pa1 : ι k₁ ∈ p.1 := by
    change ι k₁ ∈ q12.2
    rw [hq12.not2 (hι k₁ h1).1]
    rw [e12]; simp [ha1k1, ha1k2]
  have pa2 : ι k₂ ∈ p.1 := by
    change ι k₂ ∈ q12.2
    rw [hq12.not2 (hι k₂ h2).1]
    rw [e12]; simp [ha2k1, ha2k2]
  have po1 : k₁ ∉ p.1 := fun h => (hp.2.2.2.2 _ h1).mp h pa1
  have po2 : k₂ ∉ p.1 := fun h => (hp.2.2.2.2 _ h2).mp h pa2
  have ep1 : p1.1 = insert k₁ (p.1.erase (ι k₁)) := fl_eq pa1 po1
  have ep2 : p2.1 = insert k₂ (p.1.erase (ι k₂)) := fl_eq pa2 po2
  have ep12 : p12.1 = insert k₁ (insert k₂ ((p.1.erase (ι k₁)).erase (ι k₂))) := fl2 pa1 pa2 m12 po1 po2 n12
  have hp12_2 : p12.2 = q.1 := by
    change fl k₁ (ι k₁) (fl k₂ (ι k₂) (fl k₁ (ι k₁) (fl k₂ (ι k₂) q.1))) = q.1
    rw [fl_comm n12 (fun e => o1 (e ▸ a2)) (fun e => o2 (e ▸ a1)) m12 (fl k₁ (ι k₁) (fl k₂ (ι k₂) q.1)), fl_fl, fl_fl]
  have two : ∀ r, Hf I U ι r → ∀ k ∈ U \ I, {k} ∉ D → k ∉ r.1 → GG D R r = 2 * xs D R r.1 := fun r hr k hk hd hkr =>
    GG_two (not_lt.mpr (deadpos F hr.2.1 ((hr.not2 hk).mpr hkr) hd))
  have wq0 := two _ hq _ h1 d1 o1
  have wq1 := two _ hq1 _ h2 d2 (by rw [e1]; simp [n12.symm, o2])
  have wq2 := two _ hq2 _ h1 d1 (by rw [e2]; simp [n12, o1])
  have wp0 := two _ hp _ h1 d1 po1
  have wp1 := two _ hp1 _ h2 d2 (by rw [ep1]; simp [n12.symm, po2])
  have wp2 := two _ hp2 _ h1 d1 (by rw [ep2]; simp [n12, po1])
  have bq1 : 0 ≤ xs D R q1.1 := deadpos F hq1.1 (by rw [e1]; exact mem_insert_self _ _) d1
  have bq2 : 0 ≤ xs D R q2.1 := deadpos F hq2.1 (by rw [e2]; exact mem_insert_self _ _) d2
  have bp1 : 0 ≤ xs D R p1.1 := deadpos F hp1.1 (by rw [ep1]; exact mem_insert_self _ _) d1
  have bp2 : 0 ≤ xs D R p2.1 := deadpos F hp2.1 (by rw [ep2]; exact mem_insert_self _ _) d2
  have bq12_xs : 0 ≤ xs D R q12.1 := deadpos F hq12.1 (by rw [e12]; exact mem_insert_self _ _) d1
  have bp12_xs : 0 ≤ xs D R p12.1 := deadpos F hp12.1 (by rw [ep12]; exact mem_insert_self _ _) d1
  have hlive_q : ∀ x ∈ q.1, {x} ∈ D := fun x hx =>
    hlive x (hq.2.2.2.1 ▸ mem_union_left _ hx) (fun e => o1 (e ▸ hx)) (fun e => o2 (e ▸ hx))
  have hlive_p : ∀ x ∈ p.1, {x} ∈ D := fun x hx =>
    hlive x (hp.2.2.2.1 ▸ mem_union_left _ hx) (fun e => po1 (e ▸ hx)) (fun e => po2 (e ▸ hx))
  have h_one_rep : (k₁ ∈ R ∨ k₂ ∈ R) →
      (xs D R p.1 < 0 → -4 ≤ GG D R q12) → (xs D R q.1 < 0 → -4 ≤ GG D R p12) →
      0 ≤ ((vv (GG D R q) + vv (GG D R q1)) + (vv (GG D R q2) + vv (GG D R q12))) +
          ((vv (GG D R p) + vv (GG D R p1)) + (vv (GG D R p2) + vv (GG D R p12))) := by
    intro hrep hq12_bd hp12_bd
    rw [wq0, wq1, wq2, wp0, wp1, wp2]
    have cq1 := vv_nonneg (by omega : 0 ≤ 2 * xs D R q1.1)
    have cq2 := vv_nonneg (by omega : 0 ≤ 2 * xs D R q2.1)
    have cp1 := vv_nonneg (by omega : 0 ≤ 2 * xs D R p1.1)
    have cp2 := vv_nonneg (by omega : 0 ≤ 2 * xs D R p2.1)
    have hq12_pos : ¬ xs D R p.1 < 0 → 0 ≤ vv (GG D R q12) := fun hp_nn => by
      have : GG D R q12 = 2 * xs D R q12.1 := GG_two hp_nn
      rw [this]; exact vv_nonneg (by omega)
    have hp12_pos : ¬ xs D R q.1 < 0 → 0 ≤ vv (GG D R p12) := fun hq_nn => by
      have : GG D R p12 = 2 * xs D R p12.1 := GG_two (by rw [hp12_2]; exact hq_nn)
      rw [this]; exact vv_nonneg (by omega)
    have hside : ∀ {r r1 r2 : Finset α × Finset α}, r.1.card = 6 →
        r1.1 = insert k₁ (r.1.erase (ι k₁)) → r2.1 = insert k₂ (r.1.erase (ι k₂)) →
        ι k₁ ∈ r.1 → ι k₂ ∈ r.1 → k₁ ∉ r.1 → k₂ ∉ r.1 → xs D R r.1 < 0 →
        14 ≤ vv (2 * xs D R r.1) + vv (2 * xs D R r1.1) + vv (2 * xs D R r2.1) := by
      intro r r1 r2 hr er1 er2 ra1 ra2 ro1 ro2 hxr
      have hlow := (centre F hr hxr).2.2.2.1
      have c0 := vv_low (by omega : -12 ≤ 2 * xs D R r.1)
      rcases hrep with hk1R | hk2R
      · have s1 : 24 ≤ vv (2 * xs D R r1.1) := by
          have := er1 ▸ flip1_rep F hr hxr ra1 ro1 d1 hk1R
          rw [vv]; omega
        have s2 := vv_two (er2 ▸ flip1 F hr hxr ra2 d2)
        linarith
      · have s1 := vv_two (er1 ▸ flip1 F hr hxr ra1 d1)
        have s2 : 24 ≤ vv (2 * xs D R r2.1) := by
          have := er2 ▸ flip1_rep F hr hxr ra2 ro2 d2 hk2R
          rw [vv]; omega
        linarith
    by_cases hxq : xs D R q.1 < 0
    · have hQ := hside hq.1 e1 e2 a1 a2 o1 o2 hxq
      have cp12 : -4 ≤ vv (GG D R p12) := by have := hp12_bd hxq; rw [vv]; omega
      by_cases hxp : xs D R p.1 < 0
      · have hP := hside hp.1 ep1 ep2 pa1 pa2 po1 po2 hxp
        have cq12 : -4 ≤ vv (GG D R q12) := by have := hq12_bd hxp; rw [vv]; omega
        linarith
      · have cq12 := hq12_pos hxp
        have cp0 := vv_nonneg (by omega : 0 ≤ 2 * xs D R p.1)
        linarith
    · have cp12 := hp12_pos hxq
      have cq0 := vv_nonneg (by omega : 0 ≤ 2 * xs D R q.1)
      by_cases hxp : xs D R p.1 < 0
      · have hP := hside hp.1 ep1 ep2 pa1 pa2 po1 po2 hxp
        have cq12 : -4 ≤ vv (GG D R q12) := by have := hq12_bd hxp; rw [vv]; omega
        linarith
      · have cq12 := hq12_pos hxp
        have cp0 := vv_nonneg (by omega : 0 ≤ 2 * xs D R p.1)
        linarith
  by_cases h12 : ({k₁, k₂} : Finset α) ∈ D
  · rcases joint_rep F n12 d1 d2 h12 with ⟨hk1R, hk2R⟩ | ⟨hk2R, hk1R⟩
    · refine h_one_rep (Or.inl hk1R) ?_ ?_
      · intro _; exact low5_nonR F hq12.1 hq12.2.1 (by rw [hq12.2.2.1]; omega)
          (by rw [e12]; exact mem_insert_of_mem (mem_insert_self _ _)) hk2R
      · intro _; exact low5_nonR F hp12.1 hp12.2.1 (by rw [hp12.2.2.1]; omega)
          (by rw [ep12]; exact mem_insert_of_mem (mem_insert_self _ _)) hk2R
    · refine h_one_rep (Or.inr hk2R) ?_ ?_
      · intro _; exact low5_nonR F hq12.1 hq12.2.1 (by rw [hq12.2.2.1]; omega)
          (by rw [e12]; exact mem_insert_self _ _) hk1R
      · intro _; exact low5_nonR F hp12.1 hp12.2.1 (by rw [hp12.2.2.1]; omega)
          (by rw [ep12]; exact mem_insert_self _ _) hk1R
  · have hq12_nn : 0 ≤ GG D R q12 := low4_nojoint F hq12.1 hq12.2.1 (by rw [hq12.2.2.1]; omega)
      (by rw [e12]; exact mem_insert_self _ _) (by rw [e12]; exact mem_insert_of_mem (mem_insert_self _ _))
      n12 d1 d2 h12 fun x hx hxk1 hxk2 => hlive x (hq12.2.2.2.1 ▸ mem_union_left _ hx) hxk1 hxk2
    have hp12_nn : 0 ≤ GG D R p12 := low4_nojoint F hp12.1 hp12.2.1 (by rw [hp12.2.2.1]; omega)
      (by rw [ep12]; exact mem_insert_self _ _) (by rw [ep12]; exact mem_insert_of_mem (mem_insert_self _ _))
      n12 d1 d2 h12 fun x hx hxk1 hxk2 => hlive x (hp12.2.2.2.1 ▸ mem_union_left _ hx) hxk1 hxk2
    by_cases hrep : k₁ ∈ R ∨ k₂ ∈ R
    · exact h_one_rep hrep (fun _ => by linarith) (fun _ => by linarith)
    · push Not at hrep
      obtain ⟨r1, r2⟩ := hrep
      rw [wq0, wq1, wq2, wp0, wp1, wp2]
      by_cases hxq : xs D R q.1 < 0
      swap
      · by_cases hxp : xs D R p.1 < 0
        swap
        · have := vv_nonneg (by omega : 0 ≤ 2 * xs D R q.1)
          have := vv_nonneg (by omega : 0 ≤ 2 * xs D R q1.1)
          have := vv_nonneg (by omega : 0 ≤ 2 * xs D R q2.1)
          have := vv_nonneg hq12_nn
          have := vv_nonneg (by omega : 0 ≤ 2 * xs D R p.1)
          have := vv_nonneg (by omega : 0 ≤ 2 * xs D R p1.1)
          have := vv_nonneg (by omega : 0 ≤ 2 * xs D R p2.1)
          have := vv_nonneg hp12_nn
          linarith
        · obtain ⟨i₀, i₁, hi01, hIeq⟩ := card_eq_two.mp hI
          have hIsubQ : I ⊆ q.1 := by rw [← hq.2.2.1]; exact inter_subset_left
          have hIsubP : I ⊆ p.1 := by rw [← hp.2.2.1]; exact inter_subset_left
          have hQP : q.1 ∩ p.1 = I ∪ {ι k₁, ι k₂} := by
            ext x; simp only [mem_inter, mem_union, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hxq', hxp'⟩
              by_cases hxI : x ∈ I
              · exact Or.inl hxI
              · have hxUI : x ∈ U \ I := mem_sdiff.mpr ⟨hq.2.2.2.1 ▸ mem_union_left _ hxq', hxI⟩
                have hxnot : x ∉ q12.1 := (hq12.not2 hxUI).mp hxp'
                rw [e12] at hxnot
                by_cases ex1 : x = ι k₁
                · exact Or.inr (Or.inl ex1)
                · by_cases ex2 : x = ι k₂
                  · exact Or.inr (Or.inr ex2)
                  · exfalso; exact hxnot (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ex2, mem_erase.mpr ⟨ex1, hxq'⟩⟩)))
            · rintro (hxI | rfl | rfl)
              · exact ⟨hIsubQ hxI, hIsubP hxI⟩
              · exact ⟨a1, pa1⟩
              · exact ⟨a2, pa2⟩
          have hPQ : p.1 ∩ q.1 = I ∪ {ι k₁, ι k₂} := by rw [inter_comm]; exact hQP
          set S : Finset α := I ∪ {ι k₁, ι k₂}
          have hSP : S ⊆ p.1 := by rw [← hPQ]; exact inter_subset_left
          have hdisj1 : ι k₁ ∉ I := (mem_sdiff.mp (hι k₁ h1).1).2
          have hdisj2 : ι k₂ ∉ I := (mem_sdiff.mp (hι k₂ h2).1).2
          have hi0ne1 : i₀ ≠ ι k₁ := fun e => hdisj1 (e ▸ hIeq ▸ mem_insert_self _ _)
          have hi0ne2 : i₀ ≠ ι k₂ := fun e => hdisj2 (e ▸ hIeq ▸ mem_insert_self _ _)
          have hi1ne1 : i₁ ≠ ι k₁ := fun e => hdisj1 (e ▸ hIeq ▸ mem_insert_of_mem (mem_singleton_self _))
          have hi1ne2 : i₁ ≠ ι k₂ := fun e => hdisj2 (e ▸ hIeq ▸ mem_insert_of_mem (mem_singleton_self _))
          have hScard : S.card = 4 := by
            have hdisj : Disjoint I {ι k₁, ι k₂} := disjoint_right.mpr fun x hx => by
              rcases mem_insert.mp hx with rfl | hx
              · exact hdisj1
              · rw [mem_singleton] at hx; exact hx ▸ hdisj2
            rw [card_union_of_disjoint hdisj, hI, card_pair m12]
          let a : ℕ → α := fun i => if i = 0 then ι k₁ else if i = 1 then ι k₂ else if i = 2 then i₀ else i₁
          have A1 : ∀ i < S.card, ∀ j < S.card, a i = a j → i = j := by
            rw [hScard]; intro i hi j hj e
            interval_cases i <;> interval_cases j <;>
              simp [a, m12, m12.symm, hi01, hi01.symm, hi0ne1, hi0ne1.symm, hi0ne2, hi0ne2.symm,
                hi1ne1, hi1ne1.symm, hi1ne2, hi1ne2.symm] at e ⊢
          have A2 : ∀ i < S.card, a i ∈ S := by
            rw [hScard]; intro i hi
            interval_cases i <;> simp [a, S, hIeq]
          have A3 : ∀ x ∈ S, ∃ i < S.card, a i = x := by
            rw [hScard]; intro x hx
            simp only [S, hIeq, mem_union, mem_insert, mem_singleton] at hx
            rcases hx with (rfl | rfl) | (rfl | rfl)
            · exact ⟨2, by omega, rfl⟩
            · exact ⟨3, by omega, rfl⟩
            · exact ⟨0, by omega, rfl⟩
            · exact ⟨1, by omega, rfl⟩
          obtain ⟨fP, hP', hfP, _⟩ := listing2 hSP hp.1 A1 A2 A3
          have hfP0 : fP 0 = ι k₁ := by simpa [hScard, a] using hfP 0 (by rw [hScard]; omega)
          have hfP1 : fP 1 = ι k₂ := by simpa [hScard, a] using hfP 1 (by rw [hScard]; omega)
          have hfP2 : fP 2 = i₀ := by simpa [hScard, a] using hfP 2 (by rw [hScard]; omega)
          have hfP3 : fP 3 = i₁ := by simpa [hScard, a] using hfP 3 (by rw [hScard]; omega)
          obtain ⟨hsP, hPR, _⟩ := full F hP' hxp
          have hxp' := hxp
          rw [xs_code F hP'] at hxp'
          obtain ⟨MP, hMP, hbP⟩ := classify (code_cod F hP') hxp'
          have hsideP : (vv (2 * xs D R p.1) + vv (2 * xs D R p1.1)) + (vv (2 * xs D R p2.1) + vv (GG D R p12)) = side MP 0 := by
            have hrhoP : (range 6).filter (fun j => fP j ∈ R) = range 6 :=
              filter_true_of_mem fun j hj => hPR (hP'.mem (mem_range.mp hj))
            have h0 : xs D R p.1 = 6 * (tot MP : ℤ) - 2 * (sin MP : ℤ) := by
              rw [xs_code F hP', hrhoP, EE_sum hbP]
            have e62 : p.1.erase (ι k₁) = emb fP 62 := by
              obtain ⟨_, b2⟩ := bt_mask1 0 (by omega)
              refine hP'.ext (erase_subset _ _) (hP'.emb_sub _) fun j hj => ?_
              rw [hP'.mem_emb hj, show (62 : ℕ) = 63 - 2 ^ 0 by norm_num, b2 j hj, mem_erase]
              exact ⟨fun h' e => h'.1 (by rw [e, hfP0]),
                fun h' => ⟨fun e => h' (hP'.inj j hj 0 (by omega) (e.trans hfP0.symm)), hP'.mem hj⟩⟩
            have e61 : p.1.erase (ι k₂) = emb fP 61 := by
              obtain ⟨_, b2⟩ := bt_mask1 1 (by omega)
              refine hP'.ext (erase_subset _ _) (hP'.emb_sub _) fun j hj => ?_
              rw [hP'.mem_emb hj, show (61 : ℕ) = 63 - 2 ^ 1 by norm_num, b2 j hj, mem_erase]
              exact ⟨fun h' e => h'.1 (by rw [e, hfP1]),
                fun h' => ⟨fun e => h' (hP'.inj j hj 1 (by omega) (e.trans hfP1.symm)), hP'.mem hj⟩⟩
            have h1' : xs D R p1.1 = 5 * (cnl MP sub62 : ℤ) - 2 * (szl MP sub62 : ℤ) := by
              rw [ep1, del1_xs_noR F hp.1 hsP pa1 po1 d1 r1, e62,
                show ∑ T ∈ D.filter (· ⊆ emb fP 62), (T.card : ℤ) = (∑ T ∈ D.filter (· ⊆ emb fP 62), T.card : ℕ) by push_cast; rfl,
                mask_sum F hP' hsP (by omega) hbP fun c => c, ← sz_eq, card_eq_sum_ones,
                mask_sum F hP' hsP (by omega) hbP fun _ => 1, ← cn_eq, cn, sz, ← sub62_eq]
            have h2' : xs D R p2.1 = 5 * (cnl MP sub61 : ℤ) - 2 * (szl MP sub61 : ℤ) := by
              rw [ep2, del1_xs_noR F hp.1 hsP pa2 po2 d2 r2, e61,
                show ∑ T ∈ D.filter (· ⊆ emb fP 61), (T.card : ℤ) = (∑ T ∈ D.filter (· ⊆ emb fP 61), T.card : ℕ) by push_cast; rfl,
                mask_sum F hP' hsP (by omega) hbP fun c => c, ← sz_eq, card_eq_sum_ones,
                mask_sum F hP' hsP (by omega) hbP fun _ => 1, ← cn_eq, cn, sz, ← sub61_eq]
            have h12' : GG D R p12 = gg12 MP 0 := by
              have hp12_eq : p12 = (insert k₁ (insert k₂ ((p.1.erase (ι k₁)).erase (ι k₂))), q.1) :=
                Prod.ext ep12 hp12_2
              rw [hp12_eq, gg12_eq F hP' hsP hbP hfP0 hfP1 hfP2 hfP3 hIeq hPQ po1 po2 d1 d2 h12 r1 r2]
              simp [hxq]
            rw [h0, h1', h2', h12', side]; ring
          have hKP := List.all_eq_true.mp ktab2 MP hMP
          simp only [ktab_pred, Bool.and_eq_true, decide_eq_true_eq] at hKP
          have hq0 := vv_nonneg (by omega : 0 ≤ 2 * xs D R q.1)
          have hq1_nn := vv_nonneg (by omega : 0 ≤ 2 * xs D R q1.1)
          have hq2_nn := vv_nonneg (by omega : 0 ≤ 2 * xs D R q2.1)
          have hq12_v := vv_nonneg hq12_nn
          by_cases hab : ({ι k₁, ι k₂} : Finset α) ∈ D
          · have hbt3 : bt MP 3 = true := by
              rw [← hbP 3 (by omega)]
              have he3 : emb fP 3 = {ι k₁, ι k₂} := by
                refine hP'.ext (hP'.emb_sub _) (insert_subset pa1 (singleton_subset_iff.mpr pa2)) fun j hj => ?_
                rw [hP'.mem_emb hj, mem_insert, mem_singleton]
                have : bt 3 j = true ↔ j = 0 ∨ j = 1 := by interval_cases j <;> decide
                rw [this]
                exact ⟨by rintro (rfl | rfl); exact Or.inl hfP0; exact Or.inr hfP1,
                  by rintro (e | e); exact Or.inl (hP'.inj j hj 0 (by omega) (e.trans hfP0.symm));
                     exact Or.inr (hP'.inj j hj 1 (by omega) (e.trans hfP1.symm))⟩
              exact (code_live F (fun x hx => hsP x (hP'.emb_sub _ hx)) (hP'.emb_sub _)).mpr (he3 ▸ hab)
            have hP0 := hKP.1.2
            rw [hbt3, cond_true, decide_eq_true_eq] at hP0
            rw [hsideP]; linarith
          · have hQ4 := case3_P F hq.1 hlive_q (not_lt.mp hxq) a1 a2 m12 o1 o2 d1 d2 r1 r2 hab
            rw [← e1, ← e2] at hQ4
            have hP4 := hKP.1.1
            rw [hsideP]; linarith
      · obtain ⟨i₀, i₁, hi01, hIeq⟩ := card_eq_two.mp hI
        have hIsubQ : I ⊆ q.1 := by rw [← hq.2.2.1]; exact inter_subset_left
        have hIsubP : I ⊆ p.1 := by rw [← hp.2.2.1]; exact inter_subset_left
        have hQP : q.1 ∩ p.1 = I ∪ {ι k₁, ι k₂} := by
          ext x; simp only [mem_inter, mem_union, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hxq', hxp'⟩
            by_cases hxI : x ∈ I
            · exact Or.inl hxI
            · have hxUI : x ∈ U \ I := mem_sdiff.mpr ⟨hq.2.2.2.1 ▸ mem_union_left _ hxq', hxI⟩
              have hxnot : x ∉ q12.1 := (hq12.not2 hxUI).mp hxp'
              rw [e12] at hxnot
              by_cases ex1 : x = ι k₁
              · exact Or.inr (Or.inl ex1)
              · by_cases ex2 : x = ι k₂
                · exact Or.inr (Or.inr ex2)
                · exfalso; exact hxnot (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ex2, mem_erase.mpr ⟨ex1, hxq'⟩⟩)))
          · rintro (hxI | rfl | rfl)
            · exact ⟨hIsubQ hxI, hIsubP hxI⟩
            · exact ⟨a1, pa1⟩
            · exact ⟨a2, pa2⟩
        have hPQ : p.1 ∩ q.1 = I ∪ {ι k₁, ι k₂} := by rw [inter_comm]; exact hQP
        set S : Finset α := I ∪ {ι k₁, ι k₂}
        have hSQ : S ⊆ q.1 := by rw [← hQP]; exact inter_subset_left
        have hSP : S ⊆ p.1 := by rw [← hPQ]; exact inter_subset_left
        have hdisj1 : ι k₁ ∉ I := (mem_sdiff.mp (hι k₁ h1).1).2
        have hdisj2 : ι k₂ ∉ I := (mem_sdiff.mp (hι k₂ h2).1).2
        have hi0ne1 : i₀ ≠ ι k₁ := fun e => hdisj1 (e ▸ hIeq ▸ mem_insert_self _ _)
        have hi0ne2 : i₀ ≠ ι k₂ := fun e => hdisj2 (e ▸ hIeq ▸ mem_insert_self _ _)
        have hi1ne1 : i₁ ≠ ι k₁ := fun e => hdisj1 (e ▸ hIeq ▸ mem_insert_of_mem (mem_singleton_self _))
        have hi1ne2 : i₁ ≠ ι k₂ := fun e => hdisj2 (e ▸ hIeq ▸ mem_insert_of_mem (mem_singleton_self _))
        have hScard : S.card = 4 := by
          have hdisj : Disjoint I {ι k₁, ι k₂} := disjoint_right.mpr fun x hx => by
            rcases mem_insert.mp hx with rfl | hx
            · exact hdisj1
            · rw [mem_singleton] at hx; exact hx ▸ hdisj2
          rw [card_union_of_disjoint hdisj, hI, card_pair m12]
        let a : ℕ → α := fun i => if i = 0 then ι k₁ else if i = 1 then ι k₂ else if i = 2 then i₀ else i₁
        have A1 : ∀ i < S.card, ∀ j < S.card, a i = a j → i = j := by
          rw [hScard]; intro i hi j hj e
          interval_cases i <;> interval_cases j <;>
            simp [a, m12, m12.symm, hi01, hi01.symm, hi0ne1, hi0ne1.symm, hi0ne2, hi0ne2.symm,
              hi1ne1, hi1ne1.symm, hi1ne2, hi1ne2.symm] at e ⊢
        have A2 : ∀ i < S.card, a i ∈ S := by
          rw [hScard]; intro i hi
          interval_cases i <;> simp [a, S, hIeq]
        have A3 : ∀ x ∈ S, ∃ i < S.card, a i = x := by
          rw [hScard]; intro x hx
          simp only [S, hIeq, mem_union, mem_insert, mem_singleton] at hx
          rcases hx with (rfl | rfl) | (rfl | rfl)
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
        obtain ⟨fQ, hQ', hfQ, _⟩ := listing2 hSQ hq.1 A1 A2 A3
        have hfQ0 : fQ 0 = ι k₁ := by simpa [hScard, a] using hfQ 0 (by rw [hScard]; omega)
        have hfQ1 : fQ 1 = ι k₂ := by simpa [hScard, a] using hfQ 1 (by rw [hScard]; omega)
        have hfQ2 : fQ 2 = i₀ := by simpa [hScard, a] using hfQ 2 (by rw [hScard]; omega)
        have hfQ3 : fQ 3 = i₁ := by simpa [hScard, a] using hfQ 3 (by rw [hScard]; omega)
        obtain ⟨hsQ, hQR, hQD⟩ := full F hQ' hxq
        have hxq' := hxq
        rw [xs_code F hQ'] at hxq'
        obtain ⟨MQ, hMQ, hbQ⟩ := classify (code_cod F hQ') hxq'
        have hsideQ : ∀ (z : ℕ), z = (if xs D R p.1 < 0 ∧ ee D p.1 i₀ < 0 then 4 else 0) +
            (if xs D R p.1 < 0 ∧ ee D p.1 i₁ < 0 then 8 else 0) →
            (vv (2 * xs D R q.1) + vv (2 * xs D R q1.1)) + (vv (2 * xs D R q2.1) + vv (GG D R q12)) = side MQ z := by
          intro z hz
          have hrhoQ : (range 6).filter (fun j => fQ j ∈ R) = range 6 :=
            filter_true_of_mem fun j hj => hQR (hQ'.mem (mem_range.mp hj))
          have h0 : xs D R q.1 = 6 * (tot MQ : ℤ) - 2 * (sin MQ : ℤ) := by
            rw [xs_code F hQ', hrhoQ, EE_sum hbQ]
          have e62 : q.1.erase (ι k₁) = emb fQ 62 := by
            obtain ⟨_, b2⟩ := bt_mask1 0 (by omega)
            refine hQ'.ext (erase_subset _ _) (hQ'.emb_sub _) fun j hj => ?_
            rw [hQ'.mem_emb hj, show (62 : ℕ) = 63 - 2 ^ 0 by norm_num, b2 j hj, mem_erase]
            exact ⟨fun h' e => h'.1 (by rw [e, hfQ0]),
              fun h' => ⟨fun e => h' (hQ'.inj j hj 0 (by omega) (e.trans hfQ0.symm)), hQ'.mem hj⟩⟩
          have e61 : q.1.erase (ι k₂) = emb fQ 61 := by
            obtain ⟨_, b2⟩ := bt_mask1 1 (by omega)
            refine hQ'.ext (erase_subset _ _) (hQ'.emb_sub _) fun j hj => ?_
            rw [hQ'.mem_emb hj, show (61 : ℕ) = 63 - 2 ^ 1 by norm_num, b2 j hj, mem_erase]
            exact ⟨fun h' e => h'.1 (by rw [e, hfQ1]),
              fun h' => ⟨fun e => h' (hQ'.inj j hj 1 (by omega) (e.trans hfQ1.symm)), hQ'.mem hj⟩⟩
          have h1' : xs D R q1.1 = 5 * (cnl MQ sub62 : ℤ) - 2 * (szl MQ sub62 : ℤ) := by
            rw [e1, del1_xs_noR F hq.1 hsQ a1 o1 d1 r1, e62,
              show ∑ T ∈ D.filter (· ⊆ emb fQ 62), (T.card : ℤ) = (∑ T ∈ D.filter (· ⊆ emb fQ 62), T.card : ℕ) by push_cast; rfl,
              mask_sum F hQ' hsQ (by omega) hbQ fun c => c, ← sz_eq, card_eq_sum_ones,
              mask_sum F hQ' hsQ (by omega) hbQ fun _ => 1, ← cn_eq, cn, sz, ← sub62_eq]
          have h2' : xs D R q2.1 = 5 * (cnl MQ sub61 : ℤ) - 2 * (szl MQ sub61 : ℤ) := by
            rw [e2, del1_xs_noR F hq.1 hsQ a2 o2 d2 r2, e61,
              show ∑ T ∈ D.filter (· ⊆ emb fQ 61), (T.card : ℤ) = (∑ T ∈ D.filter (· ⊆ emb fQ 61), T.card : ℕ) by push_cast; rfl,
              mask_sum F hQ' hsQ (by omega) hbQ fun c => c, ← sz_eq, card_eq_sum_ones,
              mask_sum F hQ' hsQ (by omega) hbQ fun _ => 1, ← cn_eq, cn, sz, ← sub61_eq]
          have h12' : GG D R q12 = gg12 MQ z := by
            have hq12_eq : q12 = (insert k₁ (insert k₂ ((q.1.erase (ι k₁)).erase (ι k₂))), p.1) :=
              Prod.ext e12 rfl
            rw [hq12_eq, gg12_eq F hQ' hsQ hbQ hfQ0 hfQ1 hfQ2 hfQ3 hIeq hQP o1 o2 d1 d2 h12 r1 r2, hz]
          rw [h0, h1', h2', h12', side]; ring
        have hKQ := List.all_eq_true.mp ktab2 MQ hMQ
        simp only [ktab_pred, Bool.and_eq_true, decide_eq_true_eq] at hKQ
        by_cases hxp : xs D R p.1 < 0
        swap
        · have hsq0 := hsideQ 0 (by simp [hxp])
          have hp0 := vv_nonneg (by omega : 0 ≤ 2 * xs D R p.1)
          have hp1_nn := vv_nonneg (by omega : 0 ≤ 2 * xs D R p1.1)
          have hp2_nn := vv_nonneg (by omega : 0 ≤ 2 * xs D R p2.1)
          have hp12_v := vv_nonneg hp12_nn
          by_cases hab : ({ι k₁, ι k₂} : Finset α) ∈ D
          · have hbt3 : bt MQ 3 = true := by
              rw [← hbQ 3 (by omega)]
              have he3 : emb fQ 3 = {ι k₁, ι k₂} := by
                refine hQ'.ext (hQ'.emb_sub _) (insert_subset a1 (singleton_subset_iff.mpr a2)) fun j hj => ?_
                rw [hQ'.mem_emb hj, mem_insert, mem_singleton]
                have : bt 3 j = true ↔ j = 0 ∨ j = 1 := by interval_cases j <;> decide
                rw [this]
                exact ⟨by rintro (rfl | rfl); exact Or.inl hfQ0; exact Or.inr hfQ1,
                  by rintro (e | e); exact Or.inl (hQ'.inj j hj 0 (by omega) (e.trans hfQ0.symm));
                     exact Or.inr (hQ'.inj j hj 1 (by omega) (e.trans hfQ1.symm))⟩
              exact (code_live F (fun x hx => hsQ x (hQ'.emb_sub _ hx)) (hQ'.emb_sub _)).mpr (he3 ▸ hab)
            have hQ0 := hKQ.1.2
            rw [hbt3, cond_true, decide_eq_true_eq] at hQ0
            rw [hsq0]; linarith
          · have hP4 := case3_P F hp.1 hlive_p (not_lt.mp hxp) pa1 pa2 m12 po1 po2 d1 d2 r1 r2 hab
            rw [← ep1, ← ep2] at hP4
            have hQ4 := hKQ.1.1
            rw [hsq0]; linarith
        · obtain ⟨fP, hP', hfP, _⟩ := listing2 hSP hp.1 A1 A2 A3
          have hfP0 : fP 0 = ι k₁ := by simpa [hScard, a] using hfP 0 (by rw [hScard]; omega)
          have hfP1 : fP 1 = ι k₂ := by simpa [hScard, a] using hfP 1 (by rw [hScard]; omega)
          have hfP2 : fP 2 = i₀ := by simpa [hScard, a] using hfP 2 (by rw [hScard]; omega)
          have hfP3 : fP 3 = i₁ := by simpa [hScard, a] using hfP 3 (by rw [hScard]; omega)
          obtain ⟨hsP, hPR, hPD⟩ := full F hP' hxp
          have hxp' := hxp
          rw [xs_code F hP'] at hxp'
          obtain ⟨MP, hMP, hbP⟩ := classify (code_cod F hP') hxp'
          have hsideP : ∀ (z : ℕ), z = (if xs D R q.1 < 0 ∧ ee D q.1 i₀ < 0 then 4 else 0) +
              (if xs D R q.1 < 0 ∧ ee D q.1 i₁ < 0 then 8 else 0) →
              (vv (2 * xs D R p.1) + vv (2 * xs D R p1.1)) + (vv (2 * xs D R p2.1) + vv (GG D R p12)) = side MP z := by
            intro z hz
            have hrhoP : (range 6).filter (fun j => fP j ∈ R) = range 6 :=
              filter_true_of_mem fun j hj => hPR (hP'.mem (mem_range.mp hj))
            have h0 : xs D R p.1 = 6 * (tot MP : ℤ) - 2 * (sin MP : ℤ) := by
              rw [xs_code F hP', hrhoP, EE_sum hbP]
            have e62 : p.1.erase (ι k₁) = emb fP 62 := by
              obtain ⟨_, b2⟩ := bt_mask1 0 (by omega)
              refine hP'.ext (erase_subset _ _) (hP'.emb_sub _) fun j hj => ?_
              rw [hP'.mem_emb hj, show (62 : ℕ) = 63 - 2 ^ 0 by norm_num, b2 j hj, mem_erase]
              exact ⟨fun h' e => h'.1 (by rw [e, hfP0]),
                fun h' => ⟨fun e => h' (hP'.inj j hj 0 (by omega) (e.trans hfP0.symm)), hP'.mem hj⟩⟩
            have e61 : p.1.erase (ι k₂) = emb fP 61 := by
              obtain ⟨_, b2⟩ := bt_mask1 1 (by omega)
              refine hP'.ext (erase_subset _ _) (hP'.emb_sub _) fun j hj => ?_
              rw [hP'.mem_emb hj, show (61 : ℕ) = 63 - 2 ^ 1 by norm_num, b2 j hj, mem_erase]
              exact ⟨fun h' e => h'.1 (by rw [e, hfP1]),
                fun h' => ⟨fun e => h' (hP'.inj j hj 1 (by omega) (e.trans hfP1.symm)), hP'.mem hj⟩⟩
            have h1' : xs D R p1.1 = 5 * (cnl MP sub62 : ℤ) - 2 * (szl MP sub62 : ℤ) := by
              rw [ep1, del1_xs_noR F hp.1 hsP pa1 po1 d1 r1, e62,
                show ∑ T ∈ D.filter (· ⊆ emb fP 62), (T.card : ℤ) = (∑ T ∈ D.filter (· ⊆ emb fP 62), T.card : ℕ) by push_cast; rfl,
                mask_sum F hP' hsP (by omega) hbP fun c => c, ← sz_eq, card_eq_sum_ones,
                mask_sum F hP' hsP (by omega) hbP fun _ => 1, ← cn_eq, cn, sz, ← sub62_eq]
            have h2' : xs D R p2.1 = 5 * (cnl MP sub61 : ℤ) - 2 * (szl MP sub61 : ℤ) := by
              rw [ep2, del1_xs_noR F hp.1 hsP pa2 po2 d2 r2, e61,
                show ∑ T ∈ D.filter (· ⊆ emb fP 61), (T.card : ℤ) = (∑ T ∈ D.filter (· ⊆ emb fP 61), T.card : ℕ) by push_cast; rfl,
                mask_sum F hP' hsP (by omega) hbP fun c => c, ← sz_eq, card_eq_sum_ones,
                mask_sum F hP' hsP (by omega) hbP fun _ => 1, ← cn_eq, cn, sz, ← sub61_eq]
            have h12' : GG D R p12 = gg12 MP z := by
              have hp12_eq : p12 = (insert k₁ (insert k₂ ((p.1.erase (ι k₁)).erase (ι k₂))), q.1) :=
                Prod.ext ep12 hp12_2
              rw [hp12_eq, gg12_eq F hP' hsP hbP hfP0 hfP1 hfP2 hfP3 hIeq hPQ po1 po2 d1 d2 h12 r1 r2, hz]
            rw [h0, h1', h2', h12', side]; ring
          have hKP := List.all_eq_true.mp ktab2 MP hMP
          simp only [ktab_pred, Bool.and_eq_true, decide_eq_true_eq] at hKP
          have hemb_eq : ∀ s < 16, emb fQ s = emb fP s := fun s hs' => by
            ext x; simp only [emb, mem_image, mem_filter, mem_range]
            constructor
            · rintro ⟨j, ⟨hj, hbt⟩, rfl⟩
              have hj4 : j < 4 := by
                by_contra hge
                have hbt_hi : ∀ s < 16, ∀ j < 6, 4 ≤ j → bt s j = false := by decide +kernel
                have : bt s j = false := hbt_hi s hs' j hj (by omega)
                rw [this] at hbt; exact Bool.false_ne_true hbt
              refine ⟨j, ⟨hj, hbt⟩, ?_⟩
              interval_cases j <;> simp [hfQ0, hfQ1, hfQ2, hfQ3, hfP0, hfP1, hfP2, hfP3]
            · rintro ⟨j, ⟨hj, hbt⟩, rfl⟩
              have hj4 : j < 4 := by
                by_contra hge
                have hbt_hi : ∀ s < 16, ∀ j < 6, 4 ≤ j → bt s j = false := by decide +kernel
                have : bt s j = false := hbt_hi s hs' j hj (by omega)
                rw [this] at hbt; exact Bool.false_ne_true hbt
              refine ⟨j, ⟨hj, hbt⟩, ?_⟩
              interval_cases j <;> simp [hfQ0, hfQ1, hfQ2, hfQ3, hfP0, hfP1, hfP2, hfP3]
          have hbt_eq : ∀ s < 16, bt MQ s = bt MP s := fun s hs' => by
            rw [← hbQ s (by omega), ← hbP s (by omega), Bool.eq_iff_iff,
              code_live F (fun x hx => hsQ x (hQ'.emb_sub s hx)) (hQ'.emb_sub s),
              code_live F (fun x hx => hsP x (hP'.emb_sub s hx)) (hP'.emb_sub s), hemb_eq s hs']
          have hSD : S ∈ D := hQP ▸ F.cl _ hQD _ hPD
          have he15 : emb fQ 15 = S := by
            refine hQ'.ext (hQ'.emb_sub _) hSQ fun j hj => ?_
            rw [hQ'.mem_emb hj]
            have : bt 15 j = true ↔ j < 4 := by interval_cases j <;> decide
            rw [this]
            constructor
            · intro hj4; interval_cases j <;> simp [hfQ0, hfQ1, hfQ2, hfQ3, S, hIeq]
            · intro hxS
              obtain ⟨i, hi, hi_eq⟩ := A3 (fQ j) hxS
              rw [hScard] at hi
              have : fQ i = fQ j := by rw [hfQ i (by rw [hScard]; exact hi), hi_eq]
              have := hQ'.inj i (by omega) j hj this
              omega
          have hQ15 : bt MQ 15 = true := by
            rw [← hbQ 15 (by omega)]
            exact (code_live F (fun x hx => hsQ x (hQ'.emb_sub _ hx)) (hQ'.emb_sub _)).mpr (he15 ▸ hSD)
          have hP15 : bt MP 15 = true := by rw [← hbt_eq 15 (by omega)]; exact hQ15
          have hngQ2 : ee D q.1 i₀ < 0 ↔ ng MQ 2 = true := by
            rw [← hfQ2, ee_code F hQ' (by omega) (hQR (hfQ2 ▸ hQ'.mem (by omega))), ← ng_iff hbQ 2]
          have hngQ3 : ee D q.1 i₁ < 0 ↔ ng MQ 3 = true := by
            rw [← hfQ3, ee_code F hQ' (by omega) (hQR (hfQ3 ▸ hQ'.mem (by omega))), ← ng_iff hbQ 3]
          have hngP2 : ee D p.1 i₀ < 0 ↔ ng MP 2 = true := by
            rw [← hfP2, ee_code F hP' (by omega) (hPR (hfP2 ▸ hP'.mem (by omega))), ← ng_iff hbP 2]
          have hngP3 : ee D p.1 i₁ < 0 ↔ ng MP 3 = true := by
            rw [← hfP3, ee_code F hP' (by omega) (hPR (hfP3 ▸ hP'.mem (by omega))), ← ng_iff hbP 3]
          have hKQ15 := hKQ.2; rw [hQ15, cond_true] at hKQ15
          have hKP15 := hKP.2; rw [hP15, cond_true] at hKP15
          have e7 : bt MQ 7 = bt MP 7 := hbt_eq 7 (by omega)
          have e11 : bt MQ 11 = bt MP 11 := hbt_eq 11 (by omega)
          set zP := (if xs D R p.1 < 0 ∧ ee D p.1 i₀ < 0 then 4 else 0) +
              (if xs D R p.1 < 0 ∧ ee D p.1 i₁ < 0 then 8 else 0)
          set zQ := (if xs D R q.1 < 0 ∧ ee D q.1 i₀ < 0 then 4 else 0) +
              (if xs D R q.1 < 0 ∧ ee D q.1 i₁ < 0 then 8 else 0)
          rw [hsideQ zP rfl, hsideP zQ rfl]
          cases c11 : bt MQ 11 <;> cases c7 : bt MQ 7
          · have hQall := hKQ15; rw [c11, c7] at hQall
            have hPall := hKP15; rw [← e11, ← e7, c11, c7] at hPall
            change (decide (0 ≤ side MQ 0) && decide (0 ≤ side MQ 4) && decide (0 ≤ side MQ 8) && decide (0 ≤ side MQ 12)) = true at hQall
            change (decide (0 ≤ side MP 0) && decide (0 ≤ side MP 4) && decide (0 ≤ side MP 8) && decide (0 ≤ side MP 12)) = true at hPall
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hQall hPall
            have hQ0 : 0 ≤ side MQ zP := by
              change 0 ≤ side MQ ((if xs D R p.1 < 0 ∧ ee D p.1 i₀ < 0 then 4 else 0) +
                (if xs D R p.1 < 0 ∧ ee D p.1 i₁ < 0 then 8 else 0))
              split_ifs <;> first | exact hQall.1.1.1 | exact hQall.1.1.2 | exact hQall.1.2 | exact hQall.2
            have hP0 : 0 ≤ side MP zQ := by
              change 0 ≤ side MP ((if xs D R q.1 < 0 ∧ ee D q.1 i₀ < 0 then 4 else 0) +
                (if xs D R q.1 < 0 ∧ ee D q.1 i₁ < 0 then 8 else 0))
              split_ifs <;> first | exact hPall.1.1.1 | exact hPall.1.1.2 | exact hPall.1.2 | exact hPall.2
            linarith
          · have hQbr := hKQ15; rw [c11, c7] at hQbr
            have hPbr := hKP15; rw [← e11, ← e7, c11, c7] at hPbr
            change (ng MQ 2 && !ng MQ 3 && decide (0 ≤ side MQ 4)) = true at hQbr
            change (ng MP 2 && !ng MP 3 && decide (0 ≤ side MP 4)) = true at hPbr
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hQbr hPbr
            have hzP : zP = 4 := by
              change (if xs D R p.1 < 0 ∧ ee D p.1 i₀ < 0 then 4 else 0) +
                (if xs D R p.1 < 0 ∧ ee D p.1 i₁ < 0 then 8 else 0) = 4
              rw [if_pos ⟨hxp, hngP2.mpr hPbr.1.1⟩, if_neg (fun h' => by have ht := hngP3.mp h'.2; rw [hPbr.1.2] at ht; exact Bool.false_ne_true ht)]
            have hzQ : zQ = 4 := by
              change (if xs D R q.1 < 0 ∧ ee D q.1 i₀ < 0 then 4 else 0) +
                (if xs D R q.1 < 0 ∧ ee D q.1 i₁ < 0 then 8 else 0) = 4
              rw [if_pos ⟨hxq, hngQ2.mpr hQbr.1.1⟩, if_neg (fun h' => by have ht := hngQ3.mp h'.2; rw [hQbr.1.2] at ht; exact Bool.false_ne_true ht)]
            rw [hzP, hzQ]; linarith [hQbr.2, hPbr.2]
          · have hQbr := hKQ15; rw [c11, c7] at hQbr
            have hPbr := hKP15; rw [← e11, ← e7, c11, c7] at hPbr
            change (!ng MQ 2 && ng MQ 3 && decide (0 ≤ side MQ 8)) = true at hQbr
            change (!ng MP 2 && ng MP 3 && decide (0 ≤ side MP 8)) = true at hPbr
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hQbr hPbr
            have hzP : zP = 8 := by
              change (if xs D R p.1 < 0 ∧ ee D p.1 i₀ < 0 then 4 else 0) +
                (if xs D R p.1 < 0 ∧ ee D p.1 i₁ < 0 then 8 else 0) = 8
              rw [if_neg (fun h' => by have ht := hngP2.mp h'.2; rw [hPbr.1.1] at ht; exact Bool.false_ne_true ht), if_pos ⟨hxp, hngP3.mpr hPbr.1.2⟩]
            have hzQ : zQ = 8 := by
              change (if xs D R q.1 < 0 ∧ ee D q.1 i₀ < 0 then 4 else 0) +
                (if xs D R q.1 < 0 ∧ ee D q.1 i₁ < 0 then 8 else 0) = 8
              rw [if_neg (fun h' => by have ht := hngQ2.mp h'.2; rw [hQbr.1.1] at ht; exact Bool.false_ne_true ht), if_pos ⟨hxq, hngQ3.mpr hQbr.1.2⟩]
            rw [hzP, hzQ]; linarith [hQbr.2, hPbr.2]
          · have hQall := hKQ15; rw [c11, c7] at hQall
            have hPall := hKP15; rw [← e11, ← e7, c11, c7] at hPall
            change (decide (0 ≤ side MQ 0) && decide (0 ≤ side MQ 4) && decide (0 ≤ side MQ 8) && decide (0 ≤ side MQ 12)) = true at hQall
            change (decide (0 ≤ side MP 0) && decide (0 ≤ side MP 4) && decide (0 ≤ side MP 8) && decide (0 ≤ side MP 12)) = true at hPall
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hQall hPall
            have hQ0 : 0 ≤ side MQ zP := by
              change 0 ≤ side MQ ((if xs D R p.1 < 0 ∧ ee D p.1 i₀ < 0 then 4 else 0) +
                (if xs D R p.1 < 0 ∧ ee D p.1 i₁ < 0 then 8 else 0))
              split_ifs <;> first | exact hQall.1.1.1 | exact hQall.1.1.2 | exact hQall.1.2 | exact hQall.2
            have hP0 : 0 ≤ side MP zQ := by
              change 0 ≤ side MP ((if xs D R q.1 < 0 ∧ ee D q.1 i₀ < 0 then 4 else 0) +
                (if xs D R q.1 < 0 ∧ ee D q.1 i₁ < 0 then 8 else 0))
              split_ifs <;> first | exact hPall.1.1.1 | exact hPall.1.1.2 | exact hPall.1.2 | exact hPall.2
            linarith

/-- The cube total is nonnegative for `|I| = 2` with exactly two dead points. -/
private theorem dead2 {D : Finset (Finset α)} {R : Finset α} (F : Fam D R) {I U : Finset α} {ι : α → α}
    (hι : ∀ x ∈ U \ I, ι x ∈ U \ I ∧ ι (ι x) = x) (hI : I.card = 2) {k₁ k₂ b₀ : α}
    (h1 : k₁ ∈ U \ I) (h2 : k₂ ∈ U \ I) (hb0 : b₀ ∈ U \ I)
    (d1 : {k₁} ∉ D) (d2 : {k₂} ∉ D) (n12 : k₁ ≠ k₂)
    (l1 : {ι k₁} ∈ D) (l2 : {ι k₂} ∈ D)
    (hb0_ne1 : b₀ ≠ k₁) (hb0_ne2 : b₀ ≠ k₂) (hb0_na1 : b₀ ≠ ι k₁) (hb0_na2 : b₀ ≠ ι k₂)
    (hlive : ∀ x ∈ U, x ≠ k₁ → x ≠ k₂ → {x} ∈ D)
    (Z : Finset (Finset α × Finset α)) (hZ : ∀ q ∈ Z, Hf I U ι q) (hZ' : ∀ q, Hf I U ι q → q ∈ Z) :
    0 ≤ ∑ q ∈ Z, vv (GG D R q) := by
  have inj : ∀ x ∈ U \ I, ∀ y ∈ U \ I, x ≠ y → ι x ≠ ι y := fun x hx y hy hn e =>
    hn (by rw [← (hι x hx).2, e, (hι y hy).2])
  have ne : ∀ {k k'}, {ι k} ∈ D → {k'} ∉ D → ι k ≠ k' := fun h h' e => h' (e ▸ h)
  have st : ∀ k ∈ U \ I, ∀ q ∈ Z, tf k (ι k) q ∈ Z := fun k hk q hq => hZ' _ ((hZ q hq).flip hι hk)
  have own : ∀ k ∈ U \ I, ∀ q ∈ Z, ι k ∈ (tf k (ι k) q).1 ↔ ¬ ι k ∈ q.1 := fun k hk q hq =>
    mem_fl_right.trans ((hZ q hq).2.2.2.2 k hk)
  let τ := τ2 k₁ (ι k₁) k₂ (ι k₂)
  have hτ_mem : ∀ q ∈ (Z.filter fun q => ι k₁ ∈ q.1).filter fun q => ι k₂ ∈ q.1,
      τ q ∈ (Z.filter fun q => ι k₁ ∈ q.1).filter fun q => ι k₂ ∈ q.1 := by
    intro q hq
    obtain ⟨hq, a2⟩ := mem_filter.mp hq
    obtain ⟨hq, a1⟩ := mem_filter.mp hq
    have hq' := hZ q hq
    have hq12 := (hq'.flip hι h2).flip hι h1
    have hτZ : τ q ∈ Z := hZ' _ (hq12.swap hι)
    have o1 : k₁ ∉ q.1 := fun h => (hq'.2.2.2.2 _ h1).mp h a1
    have o2 : k₂ ∉ q.1 := fun h => (hq'.2.2.2.2 _ h2).mp h a2
    have e12 := fl2 a1 a2 (inj _ h1 _ h2 n12) o1 o2 n12
    have pa1 : ι k₁ ∈ (τ q).1 := by
      change ι k₁ ∈ (tf k₁ (ι k₁) (tf k₂ (ι k₂) q)).2
      rw [hq12.not2 (hι k₁ h1).1]; change ι k₁ ∉ fl k₁ (ι k₁) (fl k₂ (ι k₂) q.1)
      rw [e12]; simp [ne l1 d1, ne l1 d2]
    have pa2 : ι k₂ ∈ (τ q).1 := by
      change ι k₂ ∈ (tf k₁ (ι k₁) (tf k₂ (ι k₂) q)).2
      rw [hq12.not2 (hι k₂ h2).1]; change ι k₂ ∉ fl k₁ (ι k₁) (fl k₂ (ι k₂) q.1)
      rw [e12]; simp [ne l2 d1, ne l2 d2]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hτZ, pa1⟩, pa2⟩
  have hcomm_fl : ∀ S : Finset α, fl k₁ (ι k₁) (fl k₂ (ι k₂) S) = fl k₂ (ι k₂) (fl k₁ (ι k₁) S) :=
    fl_comm n12 (ne l2 d1).symm (ne l1 d2) (inj _ h1 _ h2 n12)
  have hτ_inv : ∀ q, τ (τ q) = q := fun q => by
    refine Prod.ext ?_ ?_
    · change fl k₁ (ι k₁) (fl k₂ (ι k₂) (fl k₁ (ι k₁) (fl k₂ (ι k₂) q.1))) = q.1
      rw [hcomm_fl (fl k₁ (ι k₁) (fl k₂ (ι k₂) q.1)), fl_fl, fl_fl]
    · change fl k₁ (ι k₁) (fl k₂ (ι k₂) (fl k₁ (ι k₁) (fl k₂ (ι k₂) q.2))) = q.2
      rw [hcomm_fl (fl k₁ (ι k₁) (fl k₂ (ι k₂) q.2)), fl_fl, fl_fl]
  have hτ_own : ∀ q ∈ (Z.filter fun q => ι k₁ ∈ q.1).filter fun q => ι k₂ ∈ q.1,
      (b₀ ∈ (τ q).1) ↔ ¬ (b₀ ∈ q.1) := by
    intro q hq
    have hq' := hZ q (mem_filter.mp (mem_filter.mp hq).1).1
    have hq12 := (hq'.flip hι h2).flip hι h1
    change b₀ ∈ (tf k₁ (ι k₁) (tf k₂ (ι k₂) q)).2 ↔ ¬ b₀ ∈ q.1
    rw [hq12.not2 hb0]
    change ¬ b₀ ∈ fl k₁ (ι k₁) (fl k₂ (ι k₂) q.1) ↔ ¬ b₀ ∈ q.1
    rw [mem_fl_ne hb0_ne1 hb0_na1, mem_fl_ne hb0_ne2 hb0_na2]
  have hst2 : ∀ q ∈ Z.filter (fun q => ι k₁ ∈ q.1), tf k₂ (ι k₂) q ∈ Z.filter (fun q => ι k₁ ∈ q.1) := by
    intro q hq
    obtain ⟨hq, a1⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨st _ h2 q hq, (mem_fl_ne (ne l1 d2) (inj _ h1 _ h2 n12)).mpr a1⟩
  have h1s := pair_sum Z (fun q => ι k₁ ∈ q.1) (tf k₁ (ι k₁)) (fun q => vv (GG D R q))
    (st _ h1) (fun q _ => tf_tf _ _ q) (own _ h1)
  have h2s := pair_sum (Z.filter fun q => ι k₁ ∈ q.1) (fun q => ι k₂ ∈ q.1) (tf k₂ (ι k₂))
    (fun q => vv (GG D R q) + vv (GG D R (tf k₁ (ι k₁) q)))
    hst2 (fun q _ => tf_tf _ _ q) (fun q hq => own _ h2 q (mem_filter.mp hq).1)
  have h3s := pair_sum ((Z.filter fun q => ι k₁ ∈ q.1).filter fun q => ι k₂ ∈ q.1) (fun q => b₀ ∈ q.1) τ
    (fun q => (vv (GG D R q) + vv (GG D R (tf k₁ (ι k₁) q))) +
              (vv (GG D R (tf k₂ (ι k₂) q)) + vv (GG D R (tf k₁ (ι k₁) (tf k₂ (ι k₂) q)))))
    hτ_mem (fun q _ => hτ_inv q) hτ_own
  rw [h1s, h2s, h3s]
  refine sum_nonneg fun q hq => ?_
  obtain ⟨hq, _⟩ := mem_filter.mp hq
  obtain ⟨hq, a2⟩ := mem_filter.mp hq
  obtain ⟨hq, a1⟩ := mem_filter.mp hq
  exact eight2 F hι hI h1 h2 d1 d2 n12 hlive (hZ q hq) a1 a2

end Dead

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro n D R e u g ι h0 hD h6 hat hrep huni he hu hg N M hN hM hI hl hx hneg hNR hND hNs hc hι
  obtain ⟨k₁, m1, k₂, m2, n12, d1, d2, hall⟩ := hl
  have F : Fam D R := ⟨h0, hD, hat, hrep, huni⟩
  obtain rfl : e = ee D := funext fun Q => funext fun k => he Q k
  obtain rfl : u = uu D R := funext fun Q => funext fun k => hu Q k
  have hgg : ∀ q : Finset (Fin n) × Finset (Fin n),
      max (min (g q.1 q.2) 12) (g q.1 q.2 - 12) = vv (GG D R q) :=
    fun q => by rw [hg q.1 q.2]; rfl
  have mem : ∀ k ∈ M, {k} ∉ D → k ∈ (N ∪ M) \ (N ∩ M) ∧ {ι k} ∈ D := by
    intro k hk hd
    have hkN : k ∉ N := fun h => hd (hNs k h)
    have hkU : k ∈ (N ∪ M) \ (N ∩ M) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hk, fun h => hkN (Finset.mem_inter.mp h).1⟩
    refine ⟨hkU, hNs _ ?_⟩
    by_contra h
    exact hkN ((hι k hkU).2.2.mpr h)
  have hlive : ∀ x ∈ N ∪ M, x ≠ k₁ → x ≠ k₂ → {x} ∈ D := by
    intro x hx h1 h2
    rcases Finset.mem_union.mp hx with hxN | hxM
    · exact hNs x hxN
    · by_contra hd
      rcases hall x hxM hd with rfl | rfl <;> contradiction
  have hb0_ex : ∃ b₀ ∈ N, b₀ ∉ N ∩ M ∧ b₀ ≠ ι k₁ ∧ b₀ ≠ ι k₂ := by
    have hsub : (N ∩ M) ∪ {ι k₁, ι k₂} ⊆ N := by
      refine Finset.union_subset Finset.inter_subset_left ?_
      refine Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)
      · by_contra h; exact (Finset.mem_sdiff.mp (mem k₁ m1 d1).1).2
          (Finset.mem_inter.mpr ⟨(hι k₁ (mem k₁ m1 d1).1).2.2.mpr h, m1⟩)
      · by_contra h; exact (Finset.mem_sdiff.mp (mem k₂ m2 d2).1).2
          (Finset.mem_inter.mpr ⟨(hι k₂ (mem k₂ m2 d2).1).2.2.mpr h, m2⟩)
    have hcard : ((N ∩ M) ∪ {ι k₁, ι k₂}).card ≤ 4 :=
      (Finset.card_union_le _ _).trans (by rw [hI]; have := Finset.card_le_two (a := ι k₁) (b := ι k₂); omega)
    have hne : (N \ ((N ∩ M) ∪ {ι k₁, ι k₂})).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, hN]; omega
    obtain ⟨b₀, hb₀⟩ := hne
    obtain ⟨hbN, hbnot⟩ := Finset.mem_sdiff.mp hb₀
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hbnot
    exact ⟨b₀, hbN, hbnot.1, hbnot.2.1, hbnot.2.2⟩
  obtain ⟨b₀, hb0N, hb0I, hb0_na1, hb0_na2⟩ := hb0_ex
  have hb0U : b₀ ∈ (N ∪ M) \ (N ∩ M) := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hb0N, hb0I⟩
  have hb0_ne1 : b₀ ≠ k₁ := fun e => d1 (e ▸ hNs b₀ hb0N)
  have hb0_ne2 : b₀ ≠ k₂ := fun e => d2 (e ▸ hNs b₀ hb0N)
  rw [Finset.sum_congr rfl fun q _ => hgg q]
  refine dead2 F (I := N ∩ M) (U := N ∪ M) (ι := ι)
    (fun x hx => ⟨(hι x hx).1, (hι x hx).2.1⟩) hI
    (mem k₁ m1 d1).1 (mem k₂ m2 d2).1 hb0U d1 d2 n12
    (mem k₁ m1 d1).2 (mem k₂ m2 d2).2 hb0_ne1 hb0_ne2 hb0_na1 hb0_na2 hlive
    _ (fun q hq => ?_) (fun q hq => ?_)
  · obtain ⟨a, b⟩ := Finset.mem_filter.mp hq
    obtain ⟨a1, a2⟩ := Finset.mem_product.mp a
    exact ⟨(Finset.mem_powersetCard.mp a1).2, (Finset.mem_powersetCard.mp a2).2, b.1, b.2.1, b.2.2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hq.1⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hq.2.1⟩⟩, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩
