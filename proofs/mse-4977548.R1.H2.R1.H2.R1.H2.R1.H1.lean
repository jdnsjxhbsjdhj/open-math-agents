import OMAReductions.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H1

private def F : Nat := 69552652756972395182576996161304600859822737286384445079765648512170655409754252841606135201119447868582283313653110524836608402323377312621401538221797049062544963932024053725046446588699545604298063804445306211789241249707316248896000

private def qlist : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421]

private def isPr (x : Nat) : Bool :=
  Nat.blt 549 x && Nat.blt x 302500 && Nat.beq (Nat.gcd x F) 1

private def okJ (j : Nat) : Bool :=
  qlist.any (fun q => isPr (2 * q + (4397 + 2 * j)))

private def allOk (lo : Nat) : Nat → Bool :=
  fun c => Nat.rec true (fun i acc => okJ (lo + i) && acc) c

private theorem qlist_minFac : ∀ q ∈ qlist, 2 ≤ q ∧ q.minFac = q := by
  decide +kernel

private theorem qlist_prime {q : Nat} (hq : q ∈ qlist) : q.Prime :=
  Nat.prime_def_minFac.mpr (qlist_minFac q hq)

private theorem dvd_foldl_lcm : ∀ (l : List Nat) (acc : Nat),
    acc ∣ l.foldl Nat.lcm acc ∧ ∀ m ∈ l, m ∣ l.foldl Nat.lcm acc
  | [], acc => ⟨dvd_rfl, fun m hm => by simp at hm⟩
  | a :: t, acc => by
    obtain ⟨h1, h2⟩ := dvd_foldl_lcm t (Nat.lcm acc a)
    rw [List.foldl_cons]
    refine ⟨(Nat.dvd_lcm_left acc a).trans h1, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (Nat.dvd_lcm_right acc m).trans h1
    · exact h2 m hm

private theorem F_eq : F = (List.range' 1 549).foldl Nat.lcm 1 := by decide +kernel

private theorem isPr_sound (x : Nat) (h : isPr x = true) : x.Prime := by
  simp only [isPr, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_contra hp
  have hx0 : 0 < x := by omega
  have hsq := Nat.minFac_sq_le_self hx0 hp
  have hm : (Nat.minFac x).Prime := Nat.minFac_prime (by omega)
  have hmpos : 0 < Nat.minFac x := hm.pos
  have hmle : Nat.minFac x ≤ 549 := by
    by_contra hc
    have hc' : 550 ≤ Nat.minFac x := by omega
    have : 550 ^ 2 ≤ Nat.minFac x ^ 2 := Nat.pow_le_pow_left hc' 2
    omega
  have hdF : Nat.minFac x ∣ F := by
    rw [F_eq]
    exact (dvd_foldl_lcm _ 1).2 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  have hdx : Nat.minFac x ∣ x := Nat.minFac_dvd x
  have hg : Nat.minFac x ∣ Nat.gcd x F := Nat.dvd_gcd hdx hdF
  rw [h3] at hg
  exact hm.one_lt.ne' (Nat.dvd_one.mp hg)

private theorem okJ_sound (j : Nat) (h : okJ j = true) :
    ∃ q : ℕ, q.Prime ∧ (2 * q + (4397 + 2 * j)).Prime := by
  unfold okJ at h
  obtain ⟨q, hq, hp⟩ := List.any_eq_true.mp h
  exact ⟨q, qlist_prime hq, isPr_sound _ hp⟩

private theorem allOk_sound (lo : Nat) : ∀ c : Nat, allOk lo c = true → ∀ i, i < c → okJ (lo + i) = true := by
  intro c
  induction c with
  | zero => intro _ i hi; omega
  | succ c ih =>
    intro h i hi
    have h' : (okJ (lo + c) && allOk lo c) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h'.2 i hlt
    · exact h'.1

private def CoveredJ (lo hi : Nat) : Prop :=
  ∀ j : Nat, lo ≤ j → j < hi → okJ j = true

private theorem CoveredJ.join {lo mid hi : Nat}
    (left : CoveredJ lo mid) (right : CoveredJ mid hi) : CoveredJ lo hi := by
  intro j hlo hhi
  by_cases hj : j < mid
  · exact left j hlo hj
  · exact right j (by omega) hhi

private theorem shard_to_covered (lo c hi : Nat) (heq : lo + c = hi) (h : allOk lo c = true) :
    CoveredJ lo hi := by
  subst heq
  intro j hlo hhi
  have := allOk_sound lo c h (j - lo) (by omega)
  rwa [show lo + (j - lo) = j by omega] at this

private theorem shard_0 : allOk 0 578 = true := by decide +kernel
private theorem shard_1 : allOk 578 578 = true := by decide +kernel
private theorem shard_2 : allOk 1156 578 = true := by decide +kernel
private theorem shard_3 : allOk 1734 578 = true := by decide +kernel
private theorem shard_4 : allOk 2312 578 = true := by decide +kernel
private theorem shard_5 : allOk 2890 578 = true := by decide +kernel
private theorem shard_6 : allOk 3468 578 = true := by decide +kernel
private theorem shard_7 : allOk 4046 578 = true := by decide +kernel
private theorem shard_8 : allOk 4624 578 = true := by decide +kernel
private theorem shard_9 : allOk 5202 578 = true := by decide +kernel
private theorem shard_10 : allOk 5780 578 = true := by decide +kernel
private theorem shard_11 : allOk 6358 578 = true := by decide +kernel
private theorem shard_12 : allOk 6936 578 = true := by decide +kernel
private theorem shard_13 : allOk 7514 578 = true := by decide +kernel
private theorem shard_14 : allOk 8092 578 = true := by decide +kernel
private theorem shard_15 : allOk 8670 578 = true := by decide +kernel
private theorem shard_16 : allOk 9248 578 = true := by decide +kernel
private theorem shard_17 : allOk 9826 578 = true := by decide +kernel
private theorem shard_18 : allOk 10404 578 = true := by decide +kernel
private theorem shard_19 : allOk 10982 578 = true := by decide +kernel
private theorem shard_20 : allOk 11560 578 = true := by decide +kernel
private theorem shard_21 : allOk 12138 578 = true := by decide +kernel
private theorem shard_22 : allOk 12716 578 = true := by decide +kernel
private theorem shard_23 : allOk 13294 578 = true := by decide +kernel
private theorem shard_24 : allOk 13872 578 = true := by decide +kernel
private theorem shard_25 : allOk 14450 578 = true := by decide +kernel
private theorem shard_26 : allOk 15028 578 = true := by decide +kernel
private theorem shard_27 : allOk 15606 578 = true := by decide +kernel
private theorem shard_28 : allOk 16184 578 = true := by decide +kernel
private theorem shard_29 : allOk 16762 578 = true := by decide +kernel
private theorem shard_30 : allOk 17340 578 = true := by decide +kernel
private theorem shard_31 : allOk 17918 578 = true := by decide +kernel
private theorem shard_32 : allOk 18496 578 = true := by decide +kernel
private theorem shard_33 : allOk 19074 578 = true := by decide +kernel
private theorem shard_34 : allOk 19652 578 = true := by decide +kernel
private theorem shard_35 : allOk 20230 578 = true := by decide +kernel
private theorem shard_36 : allOk 20808 578 = true := by decide +kernel
private theorem shard_37 : allOk 21386 578 = true := by decide +kernel
private theorem shard_38 : allOk 21964 578 = true := by decide +kernel
private theorem shard_39 : allOk 22542 578 = true := by decide +kernel
private theorem shard_40 : allOk 23120 578 = true := by decide +kernel
private theorem shard_41 : allOk 23698 578 = true := by decide +kernel
private theorem shard_42 : allOk 24276 578 = true := by decide +kernel
private theorem shard_43 : allOk 24854 578 = true := by decide +kernel
private theorem shard_44 : allOk 25432 578 = true := by decide +kernel
private theorem shard_45 : allOk 26010 578 = true := by decide +kernel
private theorem shard_46 : allOk 26588 578 = true := by decide +kernel
private theorem shard_47 : allOk 27166 578 = true := by decide +kernel
private theorem shard_48 : allOk 27744 578 = true := by decide +kernel
private theorem shard_49 : allOk 28322 578 = true := by decide +kernel
private theorem shard_50 : allOk 28900 578 = true := by decide +kernel
private theorem shard_51 : allOk 29478 578 = true := by decide +kernel
private theorem shard_52 : allOk 30056 578 = true := by decide +kernel
private theorem shard_53 : allOk 30634 578 = true := by decide +kernel
private theorem shard_54 : allOk 31212 578 = true := by decide +kernel
private theorem shard_55 : allOk 31790 578 = true := by decide +kernel
private theorem shard_56 : allOk 32368 578 = true := by decide +kernel
private theorem shard_57 : allOk 32946 578 = true := by decide +kernel
private theorem shard_58 : allOk 33524 578 = true := by decide +kernel
private theorem shard_59 : allOk 34102 578 = true := by decide +kernel
private theorem shard_60 : allOk 34680 578 = true := by decide +kernel
private theorem shard_61 : allOk 35258 578 = true := by decide +kernel
private theorem shard_62 : allOk 35836 578 = true := by decide +kernel
private theorem shard_63 : allOk 36414 578 = true := by decide +kernel
private theorem shard_64 : allOk 36992 578 = true := by decide +kernel
private theorem shard_65 : allOk 37570 578 = true := by decide +kernel
private theorem shard_66 : allOk 38148 578 = true := by decide +kernel
private theorem shard_67 : allOk 38726 578 = true := by decide +kernel
private theorem shard_68 : allOk 39304 578 = true := by decide +kernel
private theorem shard_69 : allOk 39882 578 = true := by decide +kernel
private theorem shard_70 : allOk 40460 578 = true := by decide +kernel
private theorem shard_71 : allOk 41038 578 = true := by decide +kernel
private theorem shard_72 : allOk 41616 578 = true := by decide +kernel
private theorem shard_73 : allOk 42194 578 = true := by decide +kernel
private theorem shard_74 : allOk 42772 578 = true := by decide +kernel
private theorem shard_75 : allOk 43350 578 = true := by decide +kernel
private theorem shard_76 : allOk 43928 578 = true := by decide +kernel
private theorem shard_77 : allOk 44506 578 = true := by decide +kernel
private theorem shard_78 : allOk 45084 578 = true := by decide +kernel
private theorem shard_79 : allOk 45662 578 = true := by decide +kernel
private theorem shard_80 : allOk 46240 578 = true := by decide +kernel
private theorem shard_81 : allOk 46818 578 = true := by decide +kernel
private theorem shard_82 : allOk 47396 578 = true := by decide +kernel
private theorem shard_83 : allOk 47974 578 = true := by decide +kernel
private theorem shard_84 : allOk 48552 578 = true := by decide +kernel
private theorem shard_85 : allOk 49130 578 = true := by decide +kernel
private theorem shard_86 : allOk 49708 578 = true := by decide +kernel
private theorem shard_87 : allOk 50286 578 = true := by decide +kernel
private theorem shard_88 : allOk 50864 578 = true := by decide +kernel
private theorem shard_89 : allOk 51442 578 = true := by decide +kernel
private theorem shard_90 : allOk 52020 578 = true := by decide +kernel
private theorem shard_91 : allOk 52598 578 = true := by decide +kernel
private theorem shard_92 : allOk 53176 578 = true := by decide +kernel
private theorem shard_93 : allOk 53754 578 = true := by decide +kernel
private theorem shard_94 : allOk 54332 578 = true := by decide +kernel
private theorem shard_95 : allOk 54910 578 = true := by decide +kernel
private theorem shard_96 : allOk 55488 578 = true := by decide +kernel
private theorem shard_97 : allOk 56066 578 = true := by decide +kernel
private theorem shard_98 : allOk 56644 578 = true := by decide +kernel
private theorem shard_99 : allOk 57222 578 = true := by decide +kernel
private theorem shard_100 : allOk 57800 578 = true := by decide +kernel
private theorem shard_101 : allOk 58378 578 = true := by decide +kernel
private theorem shard_102 : allOk 58956 578 = true := by decide +kernel
private theorem shard_103 : allOk 59534 578 = true := by decide +kernel
private theorem shard_104 : allOk 60112 578 = true := by decide +kernel
private theorem shard_105 : allOk 60690 578 = true := by decide +kernel
private theorem shard_106 : allOk 61268 578 = true := by decide +kernel
private theorem shard_107 : allOk 61846 578 = true := by decide +kernel
private theorem shard_108 : allOk 62424 578 = true := by decide +kernel
private theorem shard_109 : allOk 63002 578 = true := by decide +kernel
private theorem shard_110 : allOk 63580 578 = true := by decide +kernel
private theorem shard_111 : allOk 64158 578 = true := by decide +kernel
private theorem shard_112 : allOk 64736 578 = true := by decide +kernel
private theorem shard_113 : allOk 65314 578 = true := by decide +kernel
private theorem shard_114 : allOk 65892 578 = true := by decide +kernel
private theorem shard_115 : allOk 66470 578 = true := by decide +kernel
private theorem shard_116 : allOk 67048 578 = true := by decide +kernel
private theorem shard_117 : allOk 67626 578 = true := by decide +kernel
private theorem shard_118 : allOk 68204 578 = true := by decide +kernel
private theorem shard_119 : allOk 68782 578 = true := by decide +kernel
private theorem shard_120 : allOk 69360 578 = true := by decide +kernel
private theorem shard_121 : allOk 69938 578 = true := by decide +kernel
private theorem shard_122 : allOk 70516 578 = true := by decide +kernel
private theorem shard_123 : allOk 71094 578 = true := by decide +kernel
private theorem shard_124 : allOk 71672 578 = true := by decide +kernel
private theorem shard_125 : allOk 72250 578 = true := by decide +kernel
private theorem shard_126 : allOk 72828 578 = true := by decide +kernel
private theorem shard_127 : allOk 73406 578 = true := by decide +kernel
private theorem shard_128 : allOk 73984 578 = true := by decide +kernel
private theorem shard_129 : allOk 74562 578 = true := by decide +kernel
private theorem shard_130 : allOk 75140 578 = true := by decide +kernel
private theorem shard_131 : allOk 75718 578 = true := by decide +kernel
private theorem shard_132 : allOk 76296 578 = true := by decide +kernel
private theorem shard_133 : allOk 76874 578 = true := by decide +kernel
private theorem shard_134 : allOk 77452 578 = true := by decide +kernel
private theorem shard_135 : allOk 78030 578 = true := by decide +kernel
private theorem shard_136 : allOk 78608 578 = true := by decide +kernel
private theorem shard_137 : allOk 79186 578 = true := by decide +kernel
private theorem shard_138 : allOk 79764 578 = true := by decide +kernel
private theorem shard_139 : allOk 80342 578 = true := by decide +kernel
private theorem shard_140 : allOk 80920 578 = true := by decide +kernel
private theorem shard_141 : allOk 81498 578 = true := by decide +kernel
private theorem shard_142 : allOk 82076 578 = true := by decide +kernel
private theorem shard_143 : allOk 82654 578 = true := by decide +kernel
private theorem shard_144 : allOk 83232 578 = true := by decide +kernel
private theorem shard_145 : allOk 83810 578 = true := by decide +kernel
private theorem shard_146 : allOk 84388 578 = true := by decide +kernel
private theorem shard_147 : allOk 84966 578 = true := by decide +kernel
private theorem shard_148 : allOk 85544 578 = true := by decide +kernel
private theorem shard_149 : allOk 86122 578 = true := by decide +kernel
private theorem shard_150 : allOk 86700 578 = true := by decide +kernel
private theorem shard_151 : allOk 87278 578 = true := by decide +kernel
private theorem shard_152 : allOk 87856 578 = true := by decide +kernel
private theorem shard_153 : allOk 88434 578 = true := by decide +kernel
private theorem shard_154 : allOk 89012 578 = true := by decide +kernel
private theorem shard_155 : allOk 89590 578 = true := by decide +kernel
private theorem shard_156 : allOk 90168 578 = true := by decide +kernel
private theorem shard_157 : allOk 90746 578 = true := by decide +kernel
private theorem shard_158 : allOk 91324 578 = true := by decide +kernel
private theorem shard_159 : allOk 91902 578 = true := by decide +kernel
private theorem shard_160 : allOk 92480 578 = true := by decide +kernel
private theorem shard_161 : allOk 93058 578 = true := by decide +kernel
private theorem shard_162 : allOk 93636 578 = true := by decide +kernel
private theorem shard_163 : allOk 94214 578 = true := by decide +kernel
private theorem shard_164 : allOk 94792 578 = true := by decide +kernel
private theorem shard_165 : allOk 95370 578 = true := by decide +kernel
private theorem shard_166 : allOk 95948 578 = true := by decide +kernel
private theorem shard_167 : allOk 96526 578 = true := by decide +kernel
private theorem shard_168 : allOk 97104 578 = true := by decide +kernel
private theorem shard_169 : allOk 97682 578 = true := by decide +kernel
private theorem shard_170 : allOk 98260 578 = true := by decide +kernel
private theorem shard_171 : allOk 98838 578 = true := by decide +kernel
private theorem shard_172 : allOk 99416 578 = true := by decide +kernel
private theorem shard_173 : allOk 99994 578 = true := by decide +kernel
private theorem shard_174 : allOk 100572 578 = true := by decide +kernel
private theorem shard_175 : allOk 101150 578 = true := by decide +kernel
private theorem shard_176 : allOk 101728 578 = true := by decide +kernel
private theorem shard_177 : allOk 102306 578 = true := by decide +kernel
private theorem shard_178 : allOk 102884 578 = true := by decide +kernel
private theorem shard_179 : allOk 103462 578 = true := by decide +kernel
private theorem shard_180 : allOk 104040 578 = true := by decide +kernel
private theorem shard_181 : allOk 104618 578 = true := by decide +kernel
private theorem shard_182 : allOk 105196 578 = true := by decide +kernel
private theorem shard_183 : allOk 105774 578 = true := by decide +kernel
private theorem shard_184 : allOk 106352 578 = true := by decide +kernel
private theorem shard_185 : allOk 106930 578 = true := by decide +kernel
private theorem shard_186 : allOk 107508 578 = true := by decide +kernel
private theorem shard_187 : allOk 108086 578 = true := by decide +kernel
private theorem shard_188 : allOk 108664 578 = true := by decide +kernel
private theorem shard_189 : allOk 109242 578 = true := by decide +kernel
private theorem shard_190 : allOk 109820 578 = true := by decide +kernel
private theorem shard_191 : allOk 110398 578 = true := by decide +kernel
private theorem shard_192 : allOk 110976 578 = true := by decide +kernel
private theorem shard_193 : allOk 111554 578 = true := by decide +kernel
private theorem shard_194 : allOk 112132 578 = true := by decide +kernel
private theorem shard_195 : allOk 112710 578 = true := by decide +kernel
private theorem shard_196 : allOk 113288 578 = true := by decide +kernel
private theorem shard_197 : allOk 113866 578 = true := by decide +kernel
private theorem shard_198 : allOk 114444 578 = true := by decide +kernel
private theorem shard_199 : allOk 115022 578 = true := by decide +kernel
private theorem shard_200 : allOk 115600 578 = true := by decide +kernel
private theorem shard_201 : allOk 116178 578 = true := by decide +kernel
private theorem shard_202 : allOk 116756 578 = true := by decide +kernel
private theorem shard_203 : allOk 117334 578 = true := by decide +kernel
private theorem shard_204 : allOk 117912 578 = true := by decide +kernel
private theorem shard_205 : allOk 118490 578 = true := by decide +kernel
private theorem shard_206 : allOk 119068 578 = true := by decide +kernel
private theorem shard_207 : allOk 119646 578 = true := by decide +kernel
private theorem shard_208 : allOk 120224 578 = true := by decide +kernel
private theorem shard_209 : allOk 120802 578 = true := by decide +kernel
private theorem shard_210 : allOk 121380 578 = true := by decide +kernel
private theorem shard_211 : allOk 121958 578 = true := by decide +kernel
private theorem shard_212 : allOk 122536 578 = true := by decide +kernel
private theorem shard_213 : allOk 123114 578 = true := by decide +kernel
private theorem shard_214 : allOk 123692 578 = true := by decide +kernel
private theorem shard_215 : allOk 124270 578 = true := by decide +kernel
private theorem shard_216 : allOk 124848 578 = true := by decide +kernel
private theorem shard_217 : allOk 125426 578 = true := by decide +kernel
private theorem shard_218 : allOk 126004 578 = true := by decide +kernel
private theorem shard_219 : allOk 126582 578 = true := by decide +kernel
private theorem shard_220 : allOk 127160 578 = true := by decide +kernel
private theorem shard_221 : allOk 127738 578 = true := by decide +kernel
private theorem shard_222 : allOk 128316 578 = true := by decide +kernel
private theorem shard_223 : allOk 128894 578 = true := by decide +kernel
private theorem shard_224 : allOk 129472 578 = true := by decide +kernel
private theorem shard_225 : allOk 130050 578 = true := by decide +kernel
private theorem shard_226 : allOk 130628 578 = true := by decide +kernel
private theorem shard_227 : allOk 131206 578 = true := by decide +kernel
private theorem shard_228 : allOk 131784 578 = true := by decide +kernel
private theorem shard_229 : allOk 132362 578 = true := by decide +kernel
private theorem shard_230 : allOk 132940 578 = true := by decide +kernel
private theorem shard_231 : allOk 133518 578 = true := by decide +kernel
private theorem shard_232 : allOk 134096 578 = true := by decide +kernel
private theorem shard_233 : allOk 134674 578 = true := by decide +kernel
private theorem shard_234 : allOk 135252 578 = true := by decide +kernel
private theorem shard_235 : allOk 135830 578 = true := by decide +kernel
private theorem shard_236 : allOk 136408 578 = true := by decide +kernel
private theorem shard_237 : allOk 136986 578 = true := by decide +kernel
private theorem shard_238 : allOk 137564 578 = true := by decide +kernel
private theorem shard_239 : allOk 138142 578 = true := by decide +kernel
private theorem shard_240 : allOk 138720 578 = true := by decide +kernel
private theorem shard_241 : allOk 139298 578 = true := by decide +kernel
private theorem shard_242 : allOk 139876 578 = true := by decide +kernel
private theorem shard_243 : allOk 140454 578 = true := by decide +kernel
private theorem shard_244 : allOk 141032 578 = true := by decide +kernel
private theorem shard_245 : allOk 141610 578 = true := by decide +kernel
private theorem shard_246 : allOk 142188 578 = true := by decide +kernel
private theorem shard_247 : allOk 142766 578 = true := by decide +kernel
private theorem shard_248 : allOk 143344 578 = true := by decide +kernel
private theorem shard_249 : allOk 143922 578 = true := by decide +kernel
private theorem shard_250 : allOk 144500 578 = true := by decide +kernel
private theorem shard_251 : allOk 145078 578 = true := by decide +kernel
private theorem shard_252 : allOk 145656 578 = true := by decide +kernel
private theorem shard_253 : allOk 146234 578 = true := by decide +kernel
private theorem shard_254 : allOk 146812 578 = true := by decide +kernel
private theorem shard_255 : allOk 147390 412 = true := by decide +kernel

private theorem covered_all : CoveredJ 0 147802 :=
  (CoveredJ.join
    (CoveredJ.join
      (CoveredJ.join
        (CoveredJ.join
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 0 578 578 rfl shard_0)
                  (shard_to_covered 578 578 1156 rfl shard_1))
                (CoveredJ.join
                  (shard_to_covered 1156 578 1734 rfl shard_2)
                  (shard_to_covered 1734 578 2312 rfl shard_3)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 2312 578 2890 rfl shard_4)
                  (shard_to_covered 2890 578 3468 rfl shard_5))
                (CoveredJ.join
                  (shard_to_covered 3468 578 4046 rfl shard_6)
                  (shard_to_covered 4046 578 4624 rfl shard_7))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 4624 578 5202 rfl shard_8)
                  (shard_to_covered 5202 578 5780 rfl shard_9))
                (CoveredJ.join
                  (shard_to_covered 5780 578 6358 rfl shard_10)
                  (shard_to_covered 6358 578 6936 rfl shard_11)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 6936 578 7514 rfl shard_12)
                  (shard_to_covered 7514 578 8092 rfl shard_13))
                (CoveredJ.join
                  (shard_to_covered 8092 578 8670 rfl shard_14)
                  (shard_to_covered 8670 578 9248 rfl shard_15)))))
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 9248 578 9826 rfl shard_16)
                  (shard_to_covered 9826 578 10404 rfl shard_17))
                (CoveredJ.join
                  (shard_to_covered 10404 578 10982 rfl shard_18)
                  (shard_to_covered 10982 578 11560 rfl shard_19)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 11560 578 12138 rfl shard_20)
                  (shard_to_covered 12138 578 12716 rfl shard_21))
                (CoveredJ.join
                  (shard_to_covered 12716 578 13294 rfl shard_22)
                  (shard_to_covered 13294 578 13872 rfl shard_23))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 13872 578 14450 rfl shard_24)
                  (shard_to_covered 14450 578 15028 rfl shard_25))
                (CoveredJ.join
                  (shard_to_covered 15028 578 15606 rfl shard_26)
                  (shard_to_covered 15606 578 16184 rfl shard_27)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 16184 578 16762 rfl shard_28)
                  (shard_to_covered 16762 578 17340 rfl shard_29))
                (CoveredJ.join
                  (shard_to_covered 17340 578 17918 rfl shard_30)
                  (shard_to_covered 17918 578 18496 rfl shard_31))))))
        (CoveredJ.join
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 18496 578 19074 rfl shard_32)
                  (shard_to_covered 19074 578 19652 rfl shard_33))
                (CoveredJ.join
                  (shard_to_covered 19652 578 20230 rfl shard_34)
                  (shard_to_covered 20230 578 20808 rfl shard_35)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 20808 578 21386 rfl shard_36)
                  (shard_to_covered 21386 578 21964 rfl shard_37))
                (CoveredJ.join
                  (shard_to_covered 21964 578 22542 rfl shard_38)
                  (shard_to_covered 22542 578 23120 rfl shard_39))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 23120 578 23698 rfl shard_40)
                  (shard_to_covered 23698 578 24276 rfl shard_41))
                (CoveredJ.join
                  (shard_to_covered 24276 578 24854 rfl shard_42)
                  (shard_to_covered 24854 578 25432 rfl shard_43)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 25432 578 26010 rfl shard_44)
                  (shard_to_covered 26010 578 26588 rfl shard_45))
                (CoveredJ.join
                  (shard_to_covered 26588 578 27166 rfl shard_46)
                  (shard_to_covered 27166 578 27744 rfl shard_47)))))
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 27744 578 28322 rfl shard_48)
                  (shard_to_covered 28322 578 28900 rfl shard_49))
                (CoveredJ.join
                  (shard_to_covered 28900 578 29478 rfl shard_50)
                  (shard_to_covered 29478 578 30056 rfl shard_51)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 30056 578 30634 rfl shard_52)
                  (shard_to_covered 30634 578 31212 rfl shard_53))
                (CoveredJ.join
                  (shard_to_covered 31212 578 31790 rfl shard_54)
                  (shard_to_covered 31790 578 32368 rfl shard_55))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 32368 578 32946 rfl shard_56)
                  (shard_to_covered 32946 578 33524 rfl shard_57))
                (CoveredJ.join
                  (shard_to_covered 33524 578 34102 rfl shard_58)
                  (shard_to_covered 34102 578 34680 rfl shard_59)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 34680 578 35258 rfl shard_60)
                  (shard_to_covered 35258 578 35836 rfl shard_61))
                (CoveredJ.join
                  (shard_to_covered 35836 578 36414 rfl shard_62)
                  (shard_to_covered 36414 578 36992 rfl shard_63)))))))
      (CoveredJ.join
        (CoveredJ.join
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 36992 578 37570 rfl shard_64)
                  (shard_to_covered 37570 578 38148 rfl shard_65))
                (CoveredJ.join
                  (shard_to_covered 38148 578 38726 rfl shard_66)
                  (shard_to_covered 38726 578 39304 rfl shard_67)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 39304 578 39882 rfl shard_68)
                  (shard_to_covered 39882 578 40460 rfl shard_69))
                (CoveredJ.join
                  (shard_to_covered 40460 578 41038 rfl shard_70)
                  (shard_to_covered 41038 578 41616 rfl shard_71))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 41616 578 42194 rfl shard_72)
                  (shard_to_covered 42194 578 42772 rfl shard_73))
                (CoveredJ.join
                  (shard_to_covered 42772 578 43350 rfl shard_74)
                  (shard_to_covered 43350 578 43928 rfl shard_75)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 43928 578 44506 rfl shard_76)
                  (shard_to_covered 44506 578 45084 rfl shard_77))
                (CoveredJ.join
                  (shard_to_covered 45084 578 45662 rfl shard_78)
                  (shard_to_covered 45662 578 46240 rfl shard_79)))))
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 46240 578 46818 rfl shard_80)
                  (shard_to_covered 46818 578 47396 rfl shard_81))
                (CoveredJ.join
                  (shard_to_covered 47396 578 47974 rfl shard_82)
                  (shard_to_covered 47974 578 48552 rfl shard_83)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 48552 578 49130 rfl shard_84)
                  (shard_to_covered 49130 578 49708 rfl shard_85))
                (CoveredJ.join
                  (shard_to_covered 49708 578 50286 rfl shard_86)
                  (shard_to_covered 50286 578 50864 rfl shard_87))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 50864 578 51442 rfl shard_88)
                  (shard_to_covered 51442 578 52020 rfl shard_89))
                (CoveredJ.join
                  (shard_to_covered 52020 578 52598 rfl shard_90)
                  (shard_to_covered 52598 578 53176 rfl shard_91)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 53176 578 53754 rfl shard_92)
                  (shard_to_covered 53754 578 54332 rfl shard_93))
                (CoveredJ.join
                  (shard_to_covered 54332 578 54910 rfl shard_94)
                  (shard_to_covered 54910 578 55488 rfl shard_95))))))
        (CoveredJ.join
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 55488 578 56066 rfl shard_96)
                  (shard_to_covered 56066 578 56644 rfl shard_97))
                (CoveredJ.join
                  (shard_to_covered 56644 578 57222 rfl shard_98)
                  (shard_to_covered 57222 578 57800 rfl shard_99)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 57800 578 58378 rfl shard_100)
                  (shard_to_covered 58378 578 58956 rfl shard_101))
                (CoveredJ.join
                  (shard_to_covered 58956 578 59534 rfl shard_102)
                  (shard_to_covered 59534 578 60112 rfl shard_103))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 60112 578 60690 rfl shard_104)
                  (shard_to_covered 60690 578 61268 rfl shard_105))
                (CoveredJ.join
                  (shard_to_covered 61268 578 61846 rfl shard_106)
                  (shard_to_covered 61846 578 62424 rfl shard_107)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 62424 578 63002 rfl shard_108)
                  (shard_to_covered 63002 578 63580 rfl shard_109))
                (CoveredJ.join
                  (shard_to_covered 63580 578 64158 rfl shard_110)
                  (shard_to_covered 64158 578 64736 rfl shard_111)))))
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 64736 578 65314 rfl shard_112)
                  (shard_to_covered 65314 578 65892 rfl shard_113))
                (CoveredJ.join
                  (shard_to_covered 65892 578 66470 rfl shard_114)
                  (shard_to_covered 66470 578 67048 rfl shard_115)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 67048 578 67626 rfl shard_116)
                  (shard_to_covered 67626 578 68204 rfl shard_117))
                (CoveredJ.join
                  (shard_to_covered 68204 578 68782 rfl shard_118)
                  (shard_to_covered 68782 578 69360 rfl shard_119))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 69360 578 69938 rfl shard_120)
                  (shard_to_covered 69938 578 70516 rfl shard_121))
                (CoveredJ.join
                  (shard_to_covered 70516 578 71094 rfl shard_122)
                  (shard_to_covered 71094 578 71672 rfl shard_123)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 71672 578 72250 rfl shard_124)
                  (shard_to_covered 72250 578 72828 rfl shard_125))
                (CoveredJ.join
                  (shard_to_covered 72828 578 73406 rfl shard_126)
                  (shard_to_covered 73406 578 73984 rfl shard_127))))))))
    (CoveredJ.join
      (CoveredJ.join
        (CoveredJ.join
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 73984 578 74562 rfl shard_128)
                  (shard_to_covered 74562 578 75140 rfl shard_129))
                (CoveredJ.join
                  (shard_to_covered 75140 578 75718 rfl shard_130)
                  (shard_to_covered 75718 578 76296 rfl shard_131)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 76296 578 76874 rfl shard_132)
                  (shard_to_covered 76874 578 77452 rfl shard_133))
                (CoveredJ.join
                  (shard_to_covered 77452 578 78030 rfl shard_134)
                  (shard_to_covered 78030 578 78608 rfl shard_135))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 78608 578 79186 rfl shard_136)
                  (shard_to_covered 79186 578 79764 rfl shard_137))
                (CoveredJ.join
                  (shard_to_covered 79764 578 80342 rfl shard_138)
                  (shard_to_covered 80342 578 80920 rfl shard_139)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 80920 578 81498 rfl shard_140)
                  (shard_to_covered 81498 578 82076 rfl shard_141))
                (CoveredJ.join
                  (shard_to_covered 82076 578 82654 rfl shard_142)
                  (shard_to_covered 82654 578 83232 rfl shard_143)))))
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 83232 578 83810 rfl shard_144)
                  (shard_to_covered 83810 578 84388 rfl shard_145))
                (CoveredJ.join
                  (shard_to_covered 84388 578 84966 rfl shard_146)
                  (shard_to_covered 84966 578 85544 rfl shard_147)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 85544 578 86122 rfl shard_148)
                  (shard_to_covered 86122 578 86700 rfl shard_149))
                (CoveredJ.join
                  (shard_to_covered 86700 578 87278 rfl shard_150)
                  (shard_to_covered 87278 578 87856 rfl shard_151))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 87856 578 88434 rfl shard_152)
                  (shard_to_covered 88434 578 89012 rfl shard_153))
                (CoveredJ.join
                  (shard_to_covered 89012 578 89590 rfl shard_154)
                  (shard_to_covered 89590 578 90168 rfl shard_155)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 90168 578 90746 rfl shard_156)
                  (shard_to_covered 90746 578 91324 rfl shard_157))
                (CoveredJ.join
                  (shard_to_covered 91324 578 91902 rfl shard_158)
                  (shard_to_covered 91902 578 92480 rfl shard_159))))))
        (CoveredJ.join
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 92480 578 93058 rfl shard_160)
                  (shard_to_covered 93058 578 93636 rfl shard_161))
                (CoveredJ.join
                  (shard_to_covered 93636 578 94214 rfl shard_162)
                  (shard_to_covered 94214 578 94792 rfl shard_163)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 94792 578 95370 rfl shard_164)
                  (shard_to_covered 95370 578 95948 rfl shard_165))
                (CoveredJ.join
                  (shard_to_covered 95948 578 96526 rfl shard_166)
                  (shard_to_covered 96526 578 97104 rfl shard_167))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 97104 578 97682 rfl shard_168)
                  (shard_to_covered 97682 578 98260 rfl shard_169))
                (CoveredJ.join
                  (shard_to_covered 98260 578 98838 rfl shard_170)
                  (shard_to_covered 98838 578 99416 rfl shard_171)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 99416 578 99994 rfl shard_172)
                  (shard_to_covered 99994 578 100572 rfl shard_173))
                (CoveredJ.join
                  (shard_to_covered 100572 578 101150 rfl shard_174)
                  (shard_to_covered 101150 578 101728 rfl shard_175)))))
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 101728 578 102306 rfl shard_176)
                  (shard_to_covered 102306 578 102884 rfl shard_177))
                (CoveredJ.join
                  (shard_to_covered 102884 578 103462 rfl shard_178)
                  (shard_to_covered 103462 578 104040 rfl shard_179)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 104040 578 104618 rfl shard_180)
                  (shard_to_covered 104618 578 105196 rfl shard_181))
                (CoveredJ.join
                  (shard_to_covered 105196 578 105774 rfl shard_182)
                  (shard_to_covered 105774 578 106352 rfl shard_183))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 106352 578 106930 rfl shard_184)
                  (shard_to_covered 106930 578 107508 rfl shard_185))
                (CoveredJ.join
                  (shard_to_covered 107508 578 108086 rfl shard_186)
                  (shard_to_covered 108086 578 108664 rfl shard_187)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 108664 578 109242 rfl shard_188)
                  (shard_to_covered 109242 578 109820 rfl shard_189))
                (CoveredJ.join
                  (shard_to_covered 109820 578 110398 rfl shard_190)
                  (shard_to_covered 110398 578 110976 rfl shard_191)))))))
      (CoveredJ.join
        (CoveredJ.join
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 110976 578 111554 rfl shard_192)
                  (shard_to_covered 111554 578 112132 rfl shard_193))
                (CoveredJ.join
                  (shard_to_covered 112132 578 112710 rfl shard_194)
                  (shard_to_covered 112710 578 113288 rfl shard_195)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 113288 578 113866 rfl shard_196)
                  (shard_to_covered 113866 578 114444 rfl shard_197))
                (CoveredJ.join
                  (shard_to_covered 114444 578 115022 rfl shard_198)
                  (shard_to_covered 115022 578 115600 rfl shard_199))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 115600 578 116178 rfl shard_200)
                  (shard_to_covered 116178 578 116756 rfl shard_201))
                (CoveredJ.join
                  (shard_to_covered 116756 578 117334 rfl shard_202)
                  (shard_to_covered 117334 578 117912 rfl shard_203)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 117912 578 118490 rfl shard_204)
                  (shard_to_covered 118490 578 119068 rfl shard_205))
                (CoveredJ.join
                  (shard_to_covered 119068 578 119646 rfl shard_206)
                  (shard_to_covered 119646 578 120224 rfl shard_207)))))
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 120224 578 120802 rfl shard_208)
                  (shard_to_covered 120802 578 121380 rfl shard_209))
                (CoveredJ.join
                  (shard_to_covered 121380 578 121958 rfl shard_210)
                  (shard_to_covered 121958 578 122536 rfl shard_211)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 122536 578 123114 rfl shard_212)
                  (shard_to_covered 123114 578 123692 rfl shard_213))
                (CoveredJ.join
                  (shard_to_covered 123692 578 124270 rfl shard_214)
                  (shard_to_covered 124270 578 124848 rfl shard_215))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 124848 578 125426 rfl shard_216)
                  (shard_to_covered 125426 578 126004 rfl shard_217))
                (CoveredJ.join
                  (shard_to_covered 126004 578 126582 rfl shard_218)
                  (shard_to_covered 126582 578 127160 rfl shard_219)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 127160 578 127738 rfl shard_220)
                  (shard_to_covered 127738 578 128316 rfl shard_221))
                (CoveredJ.join
                  (shard_to_covered 128316 578 128894 rfl shard_222)
                  (shard_to_covered 128894 578 129472 rfl shard_223))))))
        (CoveredJ.join
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 129472 578 130050 rfl shard_224)
                  (shard_to_covered 130050 578 130628 rfl shard_225))
                (CoveredJ.join
                  (shard_to_covered 130628 578 131206 rfl shard_226)
                  (shard_to_covered 131206 578 131784 rfl shard_227)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 131784 578 132362 rfl shard_228)
                  (shard_to_covered 132362 578 132940 rfl shard_229))
                (CoveredJ.join
                  (shard_to_covered 132940 578 133518 rfl shard_230)
                  (shard_to_covered 133518 578 134096 rfl shard_231))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 134096 578 134674 rfl shard_232)
                  (shard_to_covered 134674 578 135252 rfl shard_233))
                (CoveredJ.join
                  (shard_to_covered 135252 578 135830 rfl shard_234)
                  (shard_to_covered 135830 578 136408 rfl shard_235)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 136408 578 136986 rfl shard_236)
                  (shard_to_covered 136986 578 137564 rfl shard_237))
                (CoveredJ.join
                  (shard_to_covered 137564 578 138142 rfl shard_238)
                  (shard_to_covered 138142 578 138720 rfl shard_239)))))
          (CoveredJ.join
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 138720 578 139298 rfl shard_240)
                  (shard_to_covered 139298 578 139876 rfl shard_241))
                (CoveredJ.join
                  (shard_to_covered 139876 578 140454 rfl shard_242)
                  (shard_to_covered 140454 578 141032 rfl shard_243)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 141032 578 141610 rfl shard_244)
                  (shard_to_covered 141610 578 142188 rfl shard_245))
                (CoveredJ.join
                  (shard_to_covered 142188 578 142766 rfl shard_246)
                  (shard_to_covered 142766 578 143344 rfl shard_247))))
            (CoveredJ.join
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 143344 578 143922 rfl shard_248)
                  (shard_to_covered 143922 578 144500 rfl shard_249))
                (CoveredJ.join
                  (shard_to_covered 144500 578 145078 rfl shard_250)
                  (shard_to_covered 145078 578 145656 rfl shard_251)))
              (CoveredJ.join
                (CoveredJ.join
                  (shard_to_covered 145656 578 146234 rfl shard_252)
                  (shard_to_covered 146234 578 146812 rfl shard_253))
                (CoveredJ.join
                  (shard_to_covered 146812 578 147390 rfl shard_254)
                  (shard_to_covered 147390 412 147802 rfl shard_255)))))))))

theorem verified_range : OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi ho
  obtain ⟨b, hb⟩ := ho
  let j : Nat := (m - 4397) / 2
  have hj : j < 147802 := by dsimp [j]; omega
  have hm : 4397 + 2 * j = m := by dsimp [j]; omega
  obtain ⟨q, hq, hp⟩ := okJ_sound j (covered_all j (Nat.zero_le _) hj)
  rw [hm] at hp
  exact ⟨q, hq, hp⟩

end OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H1.verified_range
