import OMAReductions.R_oeis_a387760_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a387760.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a387760.R1.H2.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ k : ℕ, 256 < k → k ≤ 556 → (∀ c ∈ ([   (2,0),(3,0),(5,3),(5,4),(8,1),(11,2),(11,10),(17,5),(17,12),(23,13),(25,5),(29,8),(39,23),(41,17),   (43,26),(51,8),(53,9),(55,22),(61,23),(65,27),(71,62),(73,59),(83,17),(83,31),(83,48),(89,84),   (93,47),(95,1),(103,37),(107,66),(113,49),(119,104),(121,85),(121,107),(125,115),(129,32),   (131,82),(131,113),(139,101),(147,64),(155,37),(161,102),(161,123),(165,67),(169,148),(169,150),   (173,25),(179,140),(191,110),(193,145),(199,57),(207,166),(209,71),(217,88),(221,25),(233,52),   (233,146),(239,38),(241,118),(247,44),(251,166),(257,201),(259,175),(271,239),(281,88),(281,125),   (293,114),(293,188),(293,252),(297,248),(299,61),(299,246),(307,224),(311,48),(311,164),(311,270),   (313,146),(321,158),(323,8),(329,191),(337,301),(341,170),(359,16),(367,173),(371,290),(389,28),   (395,261),(397,65),(413,100),(413,264),(419,11),(423,32),(431,176),(433,133),(439,186),(443,53),   (445,197),(455,140),(455,320),(463,176),(467,28),(473,66),(473,148),(485,15),(485,206),(486,7),   (491,76),(497,242),(503,222),(503,277),(503,447),(509,51),(511,269),(551,133),(553,178),(553,256),   (557,321),(559,111),(563,11),(569,370),(575,166),(581,112),(583,14),(593,481),(594,97),(601,63),   (601,512),(623,462),(631,300),(639,160),(641,396),(641,540),(643,206),(651,224),(651,542),   (653,225),(655,175),(659,476),(661,622),(671,160),(671,634),(683,341),(683,345),(685,76),   (685,287),(685,661),(705,205),(713,495),(719,249),(719,661),(723,76),(725,127),(729,14),(738,479),   (743,211),(747,532),(749,253),(752,355),(761,184),(761,270),(763,196),(767,476),(773,599),   (775,435),(785,86),(801,520),(803,349),(815,586),(825,767),(833,446),(835,572),(843,331),   (843,820),(867,358),(869,677),(873,283),(905,120),(913,705),(915,596),(921,562),(933,647),   (965,236),(985,947),(1045,402),(1105,1082),(1118,773),(1175,725),(1235,87),(1265,927),(1375,366),   (1705,671),(1815,587)] : List (ℕ × ℕ)), k % c.1 ≠ c.2) →   ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime)

namespace ResidualTwin

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for checkTree and its soundness proof.
private def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, i => checkTree f d i && checkTree f d (i + 2 ^ d)

private theorem checkTree_merge (f : ℕ → Bool) (d i : ℕ)
    (h1 : checkTree f d i = true) (h2 : checkTree f d (i + 2 ^ d) = true) :
    checkTree f (d + 1) i = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

private theorem checkTree_sound (f : ℕ → Bool) (d i : ℕ) (h : checkTree f d i = true) :
    ∀ t, i ≤ t → t < i + 2 ^ d → f t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)

-- Credit: @thread3d, modular exponentiation in base 128.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/208838 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/372322
private def pm (k b e m : ℕ) : ℕ :=
  match k with
  | 0 => 1 % m
  | d+1 =>
    let r := pm d b (e/128) m
    (r^128 % m * (b^(e%128) % m)) % m

private theorem pm_eq (k : ℕ) (b e m : ℕ) (he : e < 128^k) :
    pm k b e m = b^e % m := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp [pm]
  | succ k ih =>
    have hdiv : e / 128 < 128^k := by rw [pow_succ] at he; omega
    rw [pm,ih _ hdiv,← Nat.pow_mod,Nat.mod_mul_mod,Nat.mul_mod_mod,← pow_mul,← pow_add]
    rw [show e / 128 * 128 + e % 128 = e by omega]

private def bad (m : ℕ) : Bool :=
  decide (2 < m ∧ m - 1 < 128^128 ∧ pm 128 2 (m - 1) m ≠ 1)

private theorem bad_sound (m : ℕ) (h : bad m = true) : ¬ m.Prime := by
  intro hp
  haveI : Fact m.Prime := ⟨hp⟩
  obtain ⟨hlt,hb,hn⟩ := of_decide_eq_true h
  have hne : ((2 : ℕ) : ZMod m) ≠ 0 :=
    fun he => Nat.not_dvd_of_pos_of_lt (by decide) hlt ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have hpow : ((2 ^ (m - 1) : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    rw [Nat.cast_pow, Nat.cast_one]
    exact ZMod.pow_card_sub_one_eq_one hne
  have hm : 2 ^ (m-1) % m = 1 % m := (ZMod.natCast_eq_natCast_iff _ _ _).mp hpow
  exact hn ((pm_eq _ _ _ _ hb).trans (hm.trans (Nat.mod_eq_of_lt (by omega))))

-- These are exactly the excluded classes in the hypothesis.
private def filters : List (ℕ × ℕ) := [
  (2,0),(3,0),(5,3),(5,4),(8,1),(11,2),(11,10),(17,5),(17,12),(23,13),(25,5),(29,8),(39,23),(41,17),
  (43,26),(51,8),(53,9),(55,22),(61,23),(65,27),(71,62),(73,59),(83,17),(83,31),(83,48),(89,84),
  (93,47),(95,1),(103,37),(107,66),(113,49),(119,104),(121,85),(121,107),(125,115),(129,32),
  (131,82),(131,113),(139,101),(147,64),(155,37),(161,102),(161,123),(165,67),(169,148),(169,150),
  (173,25),(179,140),(191,110),(193,145),(199,57),(207,166),(209,71),(217,88),(221,25),(233,52),
  (233,146),(239,38),(241,118),(247,44),(251,166),(257,201),(259,175),(271,239),(281,88),(281,125),
  (293,114),(293,188),(293,252),(297,248),(299,61),(299,246),(307,224),(311,48),(311,164),(311,270),
  (313,146),(321,158),(323,8),(329,191),(337,301),(341,170),(359,16),(367,173),(371,290),(389,28),
  (395,261),(397,65),(413,100),(413,264),(419,11),(423,32),(431,176),(433,133),(439,186),(443,53),
  (445,197),(455,140),(455,320),(463,176),(467,28),(473,66),(473,148),(485,15),(485,206),(486,7),
  (491,76),(497,242),(503,222),(503,277),(503,447),(509,51),(511,269),(551,133),(553,178),(553,256),
  (557,321),(559,111),(563,11),(569,370),(575,166),(581,112),(583,14),(593,481),(594,97),(601,63),
  (601,512),(623,462),(631,300),(639,160),(641,396),(641,540),(643,206),(651,224),(651,542),
  (653,225),(655,175),(659,476),(661,622),(671,160),(671,634),(683,341),(683,345),(685,76),
  (685,287),(685,661),(705,205),(713,495),(719,249),(719,661),(723,76),(725,127),(729,14),(738,479),
  (743,211),(747,532),(749,253),(752,355),(761,184),(761,270),(763,196),(767,476),(773,599),
  (775,435),(785,86),(801,520),(803,349),(815,586),(825,767),(833,446),(835,572),(843,331),
  (843,820),(867,358),(869,677),(873,283),(905,120),(913,705),(915,596),(921,562),(933,647),
  (965,236),(985,947),(1045,402),(1105,1082),(1118,773),(1175,725),(1235,87),(1265,927),(1375,366),
  (1705,671),(1815,587)]

private def test (i : ℕ) : Bool :=
  let k := 257+i
  decide (556 < k) || filters.any (fun c => k % c.1 == c.2) ||
    bad (64*3^k+1) || bad (64*3^k-1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_0 : checkTree test 4 0 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_16 : checkTree test 4 16 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_32 : checkTree test 4 32 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_48 : checkTree test 4 48 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_64 : checkTree test 4 64 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_80 : checkTree test 4 80 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_96 : checkTree test 4 96 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_112 : checkTree test 4 112 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_128 : checkTree test 4 128 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_144 : checkTree test 4 144 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_160 : checkTree test 4 160 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_176 : checkTree test 4 176 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_192 : checkTree test 4 192 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_208 : checkTree test 4 208 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_224 : checkTree test 4 224 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_240 : checkTree test 4 240 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_256 : checkTree test 4 256 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_272 : checkTree test 4 272 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_288 : checkTree test 4 288 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_304 : checkTree test 4 304 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_320 : checkTree test 4 320 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_336 : checkTree test 4 336 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_352 : checkTree test 4 352 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_368 : checkTree test 4 368 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_384 : checkTree test 4 384 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_400 : checkTree test 4 400 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_416 : checkTree test 4 416 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_432 : checkTree test 4 432 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_448 : checkTree test 4 448 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_464 : checkTree test 4 464 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_480 : checkTree test 4 480 = true :=
  by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_496 : checkTree test 4 496 = true :=
  by decide +kernel
private theorem cert_5_0 : checkTree test 5 0 = true :=
  checkTree_merge test 4 0 cert_4_0 cert_4_16
private theorem cert_5_32 : checkTree test 5 32 = true :=
  checkTree_merge test 4 32 cert_4_32 cert_4_48
private theorem cert_5_64 : checkTree test 5 64 = true :=
  checkTree_merge test 4 64 cert_4_64 cert_4_80
private theorem cert_5_96 : checkTree test 5 96 = true :=
  checkTree_merge test 4 96 cert_4_96 cert_4_112
private theorem cert_5_128 : checkTree test 5 128 = true :=
  checkTree_merge test 4 128 cert_4_128 cert_4_144
private theorem cert_5_160 : checkTree test 5 160 = true :=
  checkTree_merge test 4 160 cert_4_160 cert_4_176
private theorem cert_5_192 : checkTree test 5 192 = true :=
  checkTree_merge test 4 192 cert_4_192 cert_4_208
private theorem cert_5_224 : checkTree test 5 224 = true :=
  checkTree_merge test 4 224 cert_4_224 cert_4_240
private theorem cert_5_256 : checkTree test 5 256 = true :=
  checkTree_merge test 4 256 cert_4_256 cert_4_272
private theorem cert_5_288 : checkTree test 5 288 = true :=
  checkTree_merge test 4 288 cert_4_288 cert_4_304
private theorem cert_5_320 : checkTree test 5 320 = true :=
  checkTree_merge test 4 320 cert_4_320 cert_4_336
private theorem cert_5_352 : checkTree test 5 352 = true :=
  checkTree_merge test 4 352 cert_4_352 cert_4_368
private theorem cert_5_384 : checkTree test 5 384 = true :=
  checkTree_merge test 4 384 cert_4_384 cert_4_400
private theorem cert_5_416 : checkTree test 5 416 = true :=
  checkTree_merge test 4 416 cert_4_416 cert_4_432
private theorem cert_5_448 : checkTree test 5 448 = true :=
  checkTree_merge test 4 448 cert_4_448 cert_4_464
private theorem cert_5_480 : checkTree test 5 480 = true :=
  checkTree_merge test 4 480 cert_4_480 cert_4_496
private theorem cert_6_0 : checkTree test 6 0 = true :=
  checkTree_merge test 5 0 cert_5_0 cert_5_32
private theorem cert_6_64 : checkTree test 6 64 = true :=
  checkTree_merge test 5 64 cert_5_64 cert_5_96
private theorem cert_6_128 : checkTree test 6 128 = true :=
  checkTree_merge test 5 128 cert_5_128 cert_5_160
private theorem cert_6_192 : checkTree test 6 192 = true :=
  checkTree_merge test 5 192 cert_5_192 cert_5_224
private theorem cert_6_256 : checkTree test 6 256 = true :=
  checkTree_merge test 5 256 cert_5_256 cert_5_288
private theorem cert_6_320 : checkTree test 6 320 = true :=
  checkTree_merge test 5 320 cert_5_320 cert_5_352
private theorem cert_6_384 : checkTree test 6 384 = true :=
  checkTree_merge test 5 384 cert_5_384 cert_5_416
private theorem cert_6_448 : checkTree test 6 448 = true :=
  checkTree_merge test 5 448 cert_5_448 cert_5_480
private theorem cert_7_0 : checkTree test 7 0 = true :=
  checkTree_merge test 6 0 cert_6_0 cert_6_64
private theorem cert_7_128 : checkTree test 7 128 = true :=
  checkTree_merge test 6 128 cert_6_128 cert_6_192
private theorem cert_7_256 : checkTree test 7 256 = true :=
  checkTree_merge test 6 256 cert_6_256 cert_6_320
private theorem cert_7_384 : checkTree test 7 384 = true :=
  checkTree_merge test 6 384 cert_6_384 cert_6_448
private theorem cert_8_0 : checkTree test 8 0 = true :=
  checkTree_merge test 7 0 cert_7_0 cert_7_128
private theorem cert_8_256 : checkTree test 8 256 = true :=
  checkTree_merge test 7 256 cert_7_256 cert_7_384
private theorem cert_9_0 : checkTree test 9 0 = true :=
  checkTree_merge test 8 0 cert_8_0 cert_8_256


private theorem cover (k : ℕ) (hl : 256 < k) (hu : k ≤ 556)
    (hf : ∀ c ∈ filters, k % c.1 ≠ c.2) :
    ¬ ((64*3^k-1).Prime ∧ (64*3^k+1).Prime) := by
  rintro ⟨hm,hp⟩
  have h := checkTree_sound test 9 0 cert_9_0 (k-257) (by omega) (by omega)
  have hk : 257+(k-257) = k := by omega
  simp only [test, hk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
  rcases h with ((h|⟨c,hc,he⟩)|b)|b
  · omega
  · exact hf c hc he
  · exact bad_sound _ b hp
  · exact bad_sound _ b hm

end ResidualTwin

theorem OMA.solution : OMA.R_oeis_a387760_R1_H2_R1_H2_R1.H1 := by
  exact ResidualTwin.cover
