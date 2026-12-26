import OMAStatements.S_oeis_a329263

namespace OMA.R_oeis_a329263_R2

open OMA.S_oeis_a329263

def H1 : Prop := ∀ y : ℕ, 2 ≤ y → ((122644927660249705787414031025278683993310273729371291582641221281368406309348962797915575883347291779731337865768590434455550231628170084846738567441223319510935724282374959234778704794908452075055639275757205139797571119431298248357849340818525353932919990167127372015014075987664398922354176236213284304279432150408471943969165001712538019956143370180734947285557719055178970405831424718327872174873558323466163373974352716225956762245536726314665728367435990881555063019995364015596541488648927681389764335077624956179998678193671469308954300710550848359881284558464006640893455956894047259330577415015216686536499837004852339112135796778002459887396621477307762956826174539921746204230607622019829714717984256970285742941347983626134738267936935671054787699006153050061181427790198797878936591110241084244722982312475241155871088869937946163524077495088379367755526120915856452439376858373688423529526962911213251372001228080108356598146430435641721809577465889917919101415695781908450203128263649161713982541316551517172438238452346427010523408567387800187881359203716389525719222462577557915943821226185387745258668341632140302318676822046400531354648240141045147665458577964978420374548639178595442267342737709805345571473950 >>> (y % 4096)) &&& 1) = 1 → ∃ k : ℕ, (f^[k]) y < y

def H2 : Prop := ∀ y : ℕ, 2 ≤ y → ((917419958954157733645490159430981936530649920067485272244421992299424564082697773195326828193237269899759794299316701047928797860268012648040625898562227950045417682413624915059467417227237047051060044096300019383411375530953705467046271963697291540366568327226909709786914243824426281716276561413205961913131671914669048456501289008794358964935468614004764852764502193177066713031040241152265320466194823978652336441778588826210978574041359622483431341028829947827903316517187262229828783209344203660623555131862152126212392673347385148314030757929748652510264383916093996694398247759531903033823891199882148473460435108472370349396965528265554264642860321145955278945240100451287333430333880708363350284060411878880822014360950547077702524005649137983780647620847313659364947493683399052546915635658904726170665647891660752064613488322831967010426407192784830325276501520884501522817435532062885626446766937205737802655815140971849562542705784395108467641471854615219352766656929365969963151186476832643560012295963435937318803336328135170361966249917737067885232553551265730147688250812491771192118953455611482471955152001573133532842702113649482787557073431072873277982326105014834603700497327692657657938039579933400582032760832 >>> (y % 4096)) &&& 1) = 1 → ∃ k : ℕ, (f^[k]) y < y

lemma s_val (y v : ℕ) (h : (y % 8 = 0 ∧ 8 * v = y) ∨ (y % 8 ≠ 0 ∧ v = 8 * (y / 8 + y + 1))) : f y = v := by
  unfold f
  split_ifs <;> omega
lemma f_pos (y : ℕ) (hy : 1 ≤ y) : 1 ≤ f y := by
  unfold f
  split_ifs <;> omega
lemma iter_pos (k y : ℕ) (hy : 1 ≤ y) : 1 ≤ (f^[k]) y := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact f_pos _ ih
lemma dz (y : ℕ) (h : y % 8 = 0) (hy : 1 ≤ y) : ∃ k, (f^[k]) y < y :=
  ⟨1, by rw [show (f^[1]) y = f y from rfl, s_val y (y / 8) (by omega)]; omega⟩
lemma d6 (t : ℕ) : ∃ k, (f^[k]) (512*t + 6) < 512*t + 6 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 6) (4608*t + 56) (by omega),
    s_val (4608*t + 56) (576*t + 7) (by omega),
    s_val (576*t + 7) (5184*t + 64) (by omega),
    s_val (5184*t + 64) (648*t + 8) (by omega),
    s_val (648*t + 8) (81*t + 1) (by omega)]
  omega
lemma d7 (t : ℕ) : ∃ k, (f^[k]) (512*t + 7) < 512*t + 7 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 7) (4608*t + 64) (by omega),
    s_val (4608*t + 64) (576*t + 8) (by omega),
    s_val (576*t + 8) (72*t + 1) (by omega)]
  omega
lemma d12 (t : ℕ) : ∃ k, (f^[k]) (512*t + 12) < 512*t + 12 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 12) (4608*t + 112) (by omega),
    s_val (4608*t + 112) (576*t + 14) (by omega),
    s_val (576*t + 14) (5184*t + 128) (by omega),
    s_val (5184*t + 128) (648*t + 16) (by omega),
    s_val (648*t + 16) (81*t + 2) (by omega)]
  omega
lemma d14 (t : ℕ) : ∃ k, (f^[k]) (512*t + 14) < 512*t + 14 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 14) (4608*t + 128) (by omega),
    s_val (4608*t + 128) (576*t + 16) (by omega),
    s_val (576*t + 16) (72*t + 2) (by omega)]
  omega
lemma d18 (t : ℕ) : ∃ k, (f^[k]) (512*t + 18) < 512*t + 18 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 18) (4608*t + 168) (by omega),
    s_val (4608*t + 168) (576*t + 21) (by omega),
    s_val (576*t + 21) (5184*t + 192) (by omega),
    s_val (5184*t + 192) (648*t + 24) (by omega),
    s_val (648*t + 24) (81*t + 3) (by omega)]
  omega
lemma d21 (t : ℕ) : ∃ k, (f^[k]) (512*t + 21) < 512*t + 21 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 21) (4608*t + 192) (by omega),
    s_val (4608*t + 192) (576*t + 24) (by omega),
    s_val (576*t + 24) (72*t + 3) (by omega)]
  omega
lemma d28 (t : ℕ) : ∃ k, (f^[k]) (512*t + 28) < 512*t + 28 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 28) (4608*t + 256) (by omega),
    s_val (4608*t + 256) (576*t + 32) (by omega),
    s_val (576*t + 32) (72*t + 4) (by omega)]
  omega
lemma d31 (t : ℕ) : ∃ k, (f^[k]) (512*t + 31) < 512*t + 31 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 31) (4608*t + 280) (by omega),
    s_val (4608*t + 280) (576*t + 35) (by omega),
    s_val (576*t + 35) (5184*t + 320) (by omega),
    s_val (5184*t + 320) (648*t + 40) (by omega),
    s_val (648*t + 40) (81*t + 5) (by omega)]
  omega
lemma d35 (t : ℕ) : ∃ k, (f^[k]) (512*t + 35) < 512*t + 35 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 35) (4608*t + 320) (by omega),
    s_val (4608*t + 320) (576*t + 40) (by omega),
    s_val (576*t + 40) (72*t + 5) (by omega)]
  omega
lemma d37 (t : ℕ) : ∃ k, (f^[k]) (512*t + 37) < 512*t + 37 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 37) (4608*t + 336) (by omega),
    s_val (4608*t + 336) (576*t + 42) (by omega),
    s_val (576*t + 42) (5184*t + 384) (by omega),
    s_val (5184*t + 384) (648*t + 48) (by omega),
    s_val (648*t + 48) (81*t + 6) (by omega)]
  omega
lemma d42 (t : ℕ) : ∃ k, (f^[k]) (512*t + 42) < 512*t + 42 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 42) (4608*t + 384) (by omega),
    s_val (4608*t + 384) (576*t + 48) (by omega),
    s_val (576*t + 48) (72*t + 6) (by omega)]
  omega
lemma d43 (t : ℕ) : ∃ k, (f^[k]) (512*t + 43) < 512*t + 43 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 43) (4608*t + 392) (by omega),
    s_val (4608*t + 392) (576*t + 49) (by omega),
    s_val (576*t + 49) (5184*t + 448) (by omega),
    s_val (5184*t + 448) (648*t + 56) (by omega),
    s_val (648*t + 56) (81*t + 7) (by omega)]
  omega
lemma d49 (t : ℕ) : ∃ k, (f^[k]) (512*t + 49) < 512*t + 49 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 49) (4608*t + 448) (by omega),
    s_val (4608*t + 448) (576*t + 56) (by omega),
    s_val (576*t + 56) (72*t + 7) (by omega)]
  omega
lemma d63 (t : ℕ) : ∃ k, (f^[k]) (512*t + 63) < 512*t + 63 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 63) (4608*t + 568) (by omega),
    s_val (4608*t + 568) (576*t + 71) (by omega),
    s_val (576*t + 71) (5184*t + 640) (by omega),
    s_val (5184*t + 640) (648*t + 80) (by omega),
    s_val (648*t + 80) (81*t + 10) (by omega)]
  omega
lemma d69 (t : ℕ) : ∃ k, (f^[k]) (512*t + 69) < 512*t + 69 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 69) (4608*t + 624) (by omega),
    s_val (4608*t + 624) (576*t + 78) (by omega),
    s_val (576*t + 78) (5184*t + 704) (by omega),
    s_val (5184*t + 704) (648*t + 88) (by omega),
    s_val (648*t + 88) (81*t + 11) (by omega)]
  omega
lemma d71 (t : ℕ) : ∃ k, (f^[k]) (512*t + 71) < 512*t + 71 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 71) (4608*t + 640) (by omega),
    s_val (4608*t + 640) (576*t + 80) (by omega),
    s_val (576*t + 80) (72*t + 10) (by omega)]
  omega
lemma d75 (t : ℕ) : ∃ k, (f^[k]) (512*t + 75) < 512*t + 75 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 75) (4608*t + 680) (by omega),
    s_val (4608*t + 680) (576*t + 85) (by omega),
    s_val (576*t + 85) (5184*t + 768) (by omega),
    s_val (5184*t + 768) (648*t + 96) (by omega),
    s_val (648*t + 96) (81*t + 12) (by omega)]
  omega
lemma d78 (t : ℕ) : ∃ k, (f^[k]) (512*t + 78) < 512*t + 78 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 78) (4608*t + 704) (by omega),
    s_val (4608*t + 704) (576*t + 88) (by omega),
    s_val (576*t + 88) (72*t + 11) (by omega)]
  omega
lemma d81 (t : ℕ) : ∃ k, (f^[k]) (512*t + 81) < 512*t + 81 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 81) (4608*t + 736) (by omega),
    s_val (4608*t + 736) (576*t + 92) (by omega),
    s_val (576*t + 92) (5184*t + 832) (by omega),
    s_val (5184*t + 832) (648*t + 104) (by omega),
    s_val (648*t + 104) (81*t + 13) (by omega)]
  omega
lemma d85 (t : ℕ) : ∃ k, (f^[k]) (512*t + 85) < 512*t + 85 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 85) (4608*t + 768) (by omega),
    s_val (4608*t + 768) (576*t + 96) (by omega),
    s_val (576*t + 96) (72*t + 12) (by omega)]
  omega
lemma d92 (t : ℕ) : ∃ k, (f^[k]) (512*t + 92) < 512*t + 92 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 92) (4608*t + 832) (by omega),
    s_val (4608*t + 832) (576*t + 104) (by omega),
    s_val (576*t + 104) (72*t + 13) (by omega)]
  omega
lemma d94 (t : ℕ) : ∃ k, (f^[k]) (512*t + 94) < 512*t + 94 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 94) (4608*t + 848) (by omega),
    s_val (4608*t + 848) (576*t + 106) (by omega),
    s_val (576*t + 106) (5184*t + 960) (by omega),
    s_val (5184*t + 960) (648*t + 120) (by omega),
    s_val (648*t + 120) (81*t + 15) (by omega)]
  omega
lemma d99 (t : ℕ) : ∃ k, (f^[k]) (512*t + 99) < 512*t + 99 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 99) (4608*t + 896) (by omega),
    s_val (4608*t + 896) (576*t + 112) (by omega),
    s_val (576*t + 112) (72*t + 14) (by omega)]
  omega
lemma d100 (t : ℕ) : ∃ k, (f^[k]) (512*t + 100) < 512*t + 100 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 100) (4608*t + 904) (by omega),
    s_val (4608*t + 904) (576*t + 113) (by omega),
    s_val (576*t + 113) (5184*t + 1024) (by omega),
    s_val (5184*t + 1024) (648*t + 128) (by omega),
    s_val (648*t + 128) (81*t + 16) (by omega)]
  omega
lemma d106 (t : ℕ) : ∃ k, (f^[k]) (512*t + 106) < 512*t + 106 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 106) (4608*t + 960) (by omega),
    s_val (4608*t + 960) (576*t + 120) (by omega),
    s_val (576*t + 120) (72*t + 15) (by omega)]
  omega
lemma d113 (t : ℕ) : ∃ k, (f^[k]) (512*t + 113) < 512*t + 113 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 113) (4608*t + 1024) (by omega),
    s_val (4608*t + 1024) (576*t + 128) (by omega),
    s_val (576*t + 128) (72*t + 16) (by omega)]
  omega
lemma d126 (t : ℕ) : ∃ k, (f^[k]) (512*t + 126) < 512*t + 126 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 126) (4608*t + 1136) (by omega),
    s_val (4608*t + 1136) (576*t + 142) (by omega),
    s_val (576*t + 142) (5184*t + 1280) (by omega),
    s_val (5184*t + 1280) (648*t + 160) (by omega),
    s_val (648*t + 160) (81*t + 20) (by omega)]
  omega
lemma d132 (t : ℕ) : ∃ k, (f^[k]) (512*t + 132) < 512*t + 132 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 132) (4608*t + 1192) (by omega),
    s_val (4608*t + 1192) (576*t + 149) (by omega),
    s_val (576*t + 149) (5184*t + 1344) (by omega),
    s_val (5184*t + 1344) (648*t + 168) (by omega),
    s_val (648*t + 168) (81*t + 21) (by omega)]
  omega
lemma d135 (t : ℕ) : ∃ k, (f^[k]) (512*t + 135) < 512*t + 135 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 135) (4608*t + 1216) (by omega),
    s_val (4608*t + 1216) (576*t + 152) (by omega),
    s_val (576*t + 152) (72*t + 19) (by omega)]
  omega
lemma d138 (t : ℕ) : ∃ k, (f^[k]) (512*t + 138) < 512*t + 138 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 138) (4608*t + 1248) (by omega),
    s_val (4608*t + 1248) (576*t + 156) (by omega),
    s_val (576*t + 156) (5184*t + 1408) (by omega),
    s_val (5184*t + 1408) (648*t + 176) (by omega),
    s_val (648*t + 176) (81*t + 22) (by omega)]
  omega
lemma d142 (t : ℕ) : ∃ k, (f^[k]) (512*t + 142) < 512*t + 142 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 142) (4608*t + 1280) (by omega),
    s_val (4608*t + 1280) (576*t + 160) (by omega),
    s_val (576*t + 160) (72*t + 20) (by omega)]
  omega
lemma d149 (t : ℕ) : ∃ k, (f^[k]) (512*t + 149) < 512*t + 149 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 149) (4608*t + 1344) (by omega),
    s_val (4608*t + 1344) (576*t + 168) (by omega),
    s_val (576*t + 168) (72*t + 21) (by omega)]
  omega
lemma d151 (t : ℕ) : ∃ k, (f^[k]) (512*t + 151) < 512*t + 151 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 151) (4608*t + 1360) (by omega),
    s_val (4608*t + 1360) (576*t + 170) (by omega),
    s_val (576*t + 170) (5184*t + 1536) (by omega),
    s_val (5184*t + 1536) (648*t + 192) (by omega),
    s_val (648*t + 192) (81*t + 24) (by omega)]
  omega
lemma d156 (t : ℕ) : ∃ k, (f^[k]) (512*t + 156) < 512*t + 156 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 156) (4608*t + 1408) (by omega),
    s_val (4608*t + 1408) (576*t + 176) (by omega),
    s_val (576*t + 176) (72*t + 22) (by omega)]
  omega
lemma d157 (t : ℕ) : ∃ k, (f^[k]) (512*t + 157) < 512*t + 157 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 157) (4608*t + 1416) (by omega),
    s_val (4608*t + 1416) (576*t + 177) (by omega),
    s_val (576*t + 177) (5184*t + 1600) (by omega),
    s_val (5184*t + 1600) (648*t + 200) (by omega),
    s_val (648*t + 200) (81*t + 25) (by omega)]
  omega
lemma d163 (t : ℕ) : ∃ k, (f^[k]) (512*t + 163) < 512*t + 163 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 163) (4608*t + 1472) (by omega),
    s_val (4608*t + 1472) (576*t + 184) (by omega),
    s_val (576*t + 184) (72*t + 23) (by omega)]
  omega
lemma d170 (t : ℕ) : ∃ k, (f^[k]) (512*t + 170) < 512*t + 170 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 170) (4608*t + 1536) (by omega),
    s_val (4608*t + 1536) (576*t + 192) (by omega),
    s_val (576*t + 192) (72*t + 24) (by omega)]
  omega
lemma d177 (t : ℕ) : ∃ k, (f^[k]) (512*t + 177) < 512*t + 177 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 177) (4608*t + 1600) (by omega),
    s_val (4608*t + 1600) (576*t + 200) (by omega),
    s_val (576*t + 200) (72*t + 25) (by omega)]
  omega
lemma d183 (t : ℕ) : ∃ k, (f^[k]) (512*t + 183) < 512*t + 183 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 183) (4608*t + 1648) (by omega),
    s_val (4608*t + 1648) (576*t + 206) (by omega),
    s_val (576*t + 206) (5184*t + 1856) (by omega),
    s_val (5184*t + 1856) (648*t + 232) (by omega),
    s_val (648*t + 232) (81*t + 29) (by omega)]
  omega
lemma d189 (t : ℕ) : ∃ k, (f^[k]) (512*t + 189) < 512*t + 189 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 189) (4608*t + 1704) (by omega),
    s_val (4608*t + 1704) (576*t + 213) (by omega),
    s_val (576*t + 213) (5184*t + 1920) (by omega),
    s_val (5184*t + 1920) (648*t + 240) (by omega),
    s_val (648*t + 240) (81*t + 30) (by omega)]
  omega
lemma d195 (t : ℕ) : ∃ k, (f^[k]) (512*t + 195) < 512*t + 195 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 195) (4608*t + 1760) (by omega),
    s_val (4608*t + 1760) (576*t + 220) (by omega),
    s_val (576*t + 220) (5184*t + 1984) (by omega),
    s_val (5184*t + 1984) (648*t + 248) (by omega),
    s_val (648*t + 248) (81*t + 31) (by omega)]
  omega
lemma d199 (t : ℕ) : ∃ k, (f^[k]) (512*t + 199) < 512*t + 199 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 199) (4608*t + 1792) (by omega),
    s_val (4608*t + 1792) (576*t + 224) (by omega),
    s_val (576*t + 224) (72*t + 28) (by omega)]
  omega
lemma d201 (t : ℕ) : ∃ k, (f^[k]) (512*t + 201) < 512*t + 201 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 201) (4608*t + 1816) (by omega),
    s_val (4608*t + 1816) (576*t + 227) (by omega),
    s_val (576*t + 227) (5184*t + 2048) (by omega),
    s_val (5184*t + 2048) (648*t + 256) (by omega),
    s_val (648*t + 256) (81*t + 32) (by omega)]
  omega
lemma d206 (t : ℕ) : ∃ k, (f^[k]) (512*t + 206) < 512*t + 206 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 206) (4608*t + 1856) (by omega),
    s_val (4608*t + 1856) (576*t + 232) (by omega),
    s_val (576*t + 232) (72*t + 29) (by omega)]
  omega
lemma d213 (t : ℕ) : ∃ k, (f^[k]) (512*t + 213) < 512*t + 213 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 213) (4608*t + 1920) (by omega),
    s_val (4608*t + 1920) (576*t + 240) (by omega),
    s_val (576*t + 240) (72*t + 30) (by omega)]
  omega
lemma d214 (t : ℕ) : ∃ k, (f^[k]) (512*t + 214) < 512*t + 214 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 214) (4608*t + 1928) (by omega),
    s_val (4608*t + 1928) (576*t + 241) (by omega),
    s_val (576*t + 241) (5184*t + 2176) (by omega),
    s_val (5184*t + 2176) (648*t + 272) (by omega),
    s_val (648*t + 272) (81*t + 34) (by omega)]
  omega
lemma d220 (t : ℕ) : ∃ k, (f^[k]) (512*t + 220) < 512*t + 220 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 220) (4608*t + 1984) (by omega),
    s_val (4608*t + 1984) (576*t + 248) (by omega),
    s_val (576*t + 248) (72*t + 31) (by omega)]
  omega
lemma d227 (t : ℕ) : ∃ k, (f^[k]) (512*t + 227) < 512*t + 227 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 227) (4608*t + 2048) (by omega),
    s_val (4608*t + 2048) (576*t + 256) (by omega),
    s_val (576*t + 256) (72*t + 32) (by omega)]
  omega
lemma d233 (t : ℕ) : ∃ k, (f^[k]) (512*t + 233) < 512*t + 233 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 233) (4608*t + 2104) (by omega),
    s_val (4608*t + 2104) (576*t + 263) (by omega),
    s_val (576*t + 263) (5184*t + 2368) (by omega),
    s_val (5184*t + 2368) (648*t + 296) (by omega),
    s_val (648*t + 296) (81*t + 37) (by omega)]
  omega
lemma d234 (t : ℕ) : ∃ k, (f^[k]) (512*t + 234) < 512*t + 234 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 234) (4608*t + 2112) (by omega),
    s_val (4608*t + 2112) (576*t + 264) (by omega),
    s_val (576*t + 264) (72*t + 33) (by omega)]
  omega
lemma d241 (t : ℕ) : ∃ k, (f^[k]) (512*t + 241) < 512*t + 241 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 241) (4608*t + 2176) (by omega),
    s_val (4608*t + 2176) (576*t + 272) (by omega),
    s_val (576*t + 272) (72*t + 34) (by omega)]
  omega
lemma d246 (t : ℕ) : ∃ k, (f^[k]) (512*t + 246) < 512*t + 246 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 246) (4608*t + 2216) (by omega),
    s_val (4608*t + 2216) (576*t + 277) (by omega),
    s_val (576*t + 277) (5184*t + 2496) (by omega),
    s_val (5184*t + 2496) (648*t + 312) (by omega),
    s_val (648*t + 312) (81*t + 39) (by omega)]
  omega
lemma d252 (t : ℕ) : ∃ k, (f^[k]) (512*t + 252) < 512*t + 252 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 252) (4608*t + 2272) (by omega),
    s_val (4608*t + 2272) (576*t + 284) (by omega),
    s_val (576*t + 284) (5184*t + 2560) (by omega),
    s_val (5184*t + 2560) (648*t + 320) (by omega),
    s_val (648*t + 320) (81*t + 40) (by omega)]
  omega
lemma d258 (t : ℕ) : ∃ k, (f^[k]) (512*t + 258) < 512*t + 258 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 258) (4608*t + 2328) (by omega),
    s_val (4608*t + 2328) (576*t + 291) (by omega),
    s_val (576*t + 291) (5184*t + 2624) (by omega),
    s_val (5184*t + 2624) (648*t + 328) (by omega),
    s_val (648*t + 328) (81*t + 41) (by omega)]
  omega
lemma d263 (t : ℕ) : ∃ k, (f^[k]) (512*t + 263) < 512*t + 263 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 263) (4608*t + 2368) (by omega),
    s_val (4608*t + 2368) (576*t + 296) (by omega),
    s_val (576*t + 296) (72*t + 37) (by omega)]
  omega
lemma d270 (t : ℕ) : ∃ k, (f^[k]) (512*t + 270) < 512*t + 270 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 270) (4608*t + 2432) (by omega),
    s_val (4608*t + 2432) (576*t + 304) (by omega),
    s_val (576*t + 304) (72*t + 38) (by omega)]
  omega
lemma d271 (t : ℕ) : ∃ k, (f^[k]) (512*t + 271) < 512*t + 271 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 271) (4608*t + 2440) (by omega),
    s_val (4608*t + 2440) (576*t + 305) (by omega),
    s_val (576*t + 305) (5184*t + 2752) (by omega),
    s_val (5184*t + 2752) (648*t + 344) (by omega),
    s_val (648*t + 344) (81*t + 43) (by omega)]
  omega
lemma d277 (t : ℕ) : ∃ k, (f^[k]) (512*t + 277) < 512*t + 277 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 277) (4608*t + 2496) (by omega),
    s_val (4608*t + 2496) (576*t + 312) (by omega),
    s_val (576*t + 312) (72*t + 39) (by omega)]
  omega
lemma d284 (t : ℕ) : ∃ k, (f^[k]) (512*t + 284) < 512*t + 284 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 284) (4608*t + 2560) (by omega),
    s_val (4608*t + 2560) (576*t + 320) (by omega),
    s_val (576*t + 320) (72*t + 40) (by omega)]
  omega
lemma d290 (t : ℕ) : ∃ k, (f^[k]) (512*t + 290) < 512*t + 290 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 290) (4608*t + 2616) (by omega),
    s_val (4608*t + 2616) (576*t + 327) (by omega),
    s_val (576*t + 327) (5184*t + 2944) (by omega),
    s_val (5184*t + 2944) (648*t + 368) (by omega),
    s_val (648*t + 368) (81*t + 46) (by omega)]
  omega
lemma d291 (t : ℕ) : ∃ k, (f^[k]) (512*t + 291) < 512*t + 291 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 291) (4608*t + 2624) (by omega),
    s_val (4608*t + 2624) (576*t + 328) (by omega),
    s_val (576*t + 328) (72*t + 41) (by omega)]
  omega
lemma d298 (t : ℕ) : ∃ k, (f^[k]) (512*t + 298) < 512*t + 298 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 298) (4608*t + 2688) (by omega),
    s_val (4608*t + 2688) (576*t + 336) (by omega),
    s_val (576*t + 336) (72*t + 42) (by omega)]
  omega
lemma d303 (t : ℕ) : ∃ k, (f^[k]) (512*t + 303) < 512*t + 303 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 303) (4608*t + 2728) (by omega),
    s_val (4608*t + 2728) (576*t + 341) (by omega),
    s_val (576*t + 341) (5184*t + 3072) (by omega),
    s_val (5184*t + 3072) (648*t + 384) (by omega),
    s_val (648*t + 384) (81*t + 48) (by omega)]
  omega
lemma d305 (t : ℕ) : ∃ k, (f^[k]) (512*t + 305) < 512*t + 305 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 305) (4608*t + 2752) (by omega),
    s_val (4608*t + 2752) (576*t + 344) (by omega),
    s_val (576*t + 344) (72*t + 43) (by omega)]
  omega
lemma d309 (t : ℕ) : ∃ k, (f^[k]) (512*t + 309) < 512*t + 309 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 309) (4608*t + 2784) (by omega),
    s_val (4608*t + 2784) (576*t + 348) (by omega),
    s_val (576*t + 348) (5184*t + 3136) (by omega),
    s_val (5184*t + 3136) (648*t + 392) (by omega),
    s_val (648*t + 392) (81*t + 49) (by omega)]
  omega
lemma d315 (t : ℕ) : ∃ k, (f^[k]) (512*t + 315) < 512*t + 315 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 315) (4608*t + 2840) (by omega),
    s_val (4608*t + 2840) (576*t + 355) (by omega),
    s_val (576*t + 355) (5184*t + 3200) (by omega),
    s_val (5184*t + 3200) (648*t + 400) (by omega),
    s_val (648*t + 400) (81*t + 50) (by omega)]
  omega
lemma d321 (t : ℕ) : ∃ k, (f^[k]) (512*t + 321) < 512*t + 321 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 321) (4608*t + 2896) (by omega),
    s_val (4608*t + 2896) (576*t + 362) (by omega),
    s_val (576*t + 362) (5184*t + 3264) (by omega),
    s_val (5184*t + 3264) (648*t + 408) (by omega),
    s_val (648*t + 408) (81*t + 51) (by omega)]
  omega
lemma d327 (t : ℕ) : ∃ k, (f^[k]) (512*t + 327) < 512*t + 327 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 327) (4608*t + 2944) (by omega),
    s_val (4608*t + 2944) (576*t + 368) (by omega),
    s_val (576*t + 368) (72*t + 46) (by omega)]
  omega
lemma d334 (t : ℕ) : ∃ k, (f^[k]) (512*t + 334) < 512*t + 334 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 334) (4608*t + 3008) (by omega),
    s_val (4608*t + 3008) (576*t + 376) (by omega),
    s_val (576*t + 376) (72*t + 47) (by omega)]
  omega
lemma d341 (t : ℕ) : ∃ k, (f^[k]) (512*t + 341) < 512*t + 341 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 341) (4608*t + 3072) (by omega),
    s_val (4608*t + 3072) (576*t + 384) (by omega),
    s_val (576*t + 384) (72*t + 48) (by omega)]
  omega
lemma d347 (t : ℕ) : ∃ k, (f^[k]) (512*t + 347) < 512*t + 347 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 347) (4608*t + 3128) (by omega),
    s_val (4608*t + 3128) (576*t + 391) (by omega),
    s_val (576*t + 391) (5184*t + 3520) (by omega),
    s_val (5184*t + 3520) (648*t + 440) (by omega),
    s_val (648*t + 440) (81*t + 55) (by omega)]
  omega
lemma d348 (t : ℕ) : ∃ k, (f^[k]) (512*t + 348) < 512*t + 348 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 348) (4608*t + 3136) (by omega),
    s_val (4608*t + 3136) (576*t + 392) (by omega),
    s_val (576*t + 392) (72*t + 49) (by omega)]
  omega
lemma d353 (t : ℕ) : ∃ k, (f^[k]) (512*t + 353) < 512*t + 353 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 353) (4608*t + 3184) (by omega),
    s_val (4608*t + 3184) (576*t + 398) (by omega),
    s_val (576*t + 398) (5184*t + 3584) (by omega),
    s_val (5184*t + 3584) (648*t + 448) (by omega),
    s_val (648*t + 448) (81*t + 56) (by omega)]
  omega
lemma d355 (t : ℕ) : ∃ k, (f^[k]) (512*t + 355) < 512*t + 355 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 355) (4608*t + 3200) (by omega),
    s_val (4608*t + 3200) (576*t + 400) (by omega),
    s_val (576*t + 400) (72*t + 50) (by omega)]
  omega
lemma d362 (t : ℕ) : ∃ k, (f^[k]) (512*t + 362) < 512*t + 362 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 362) (4608*t + 3264) (by omega),
    s_val (4608*t + 3264) (576*t + 408) (by omega),
    s_val (576*t + 408) (72*t + 51) (by omega)]
  omega
lemma d366 (t : ℕ) : ∃ k, (f^[k]) (512*t + 366) < 512*t + 366 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 366) (4608*t + 3296) (by omega),
    s_val (4608*t + 3296) (576*t + 412) (by omega),
    s_val (576*t + 412) (5184*t + 3712) (by omega),
    s_val (5184*t + 3712) (648*t + 464) (by omega),
    s_val (648*t + 464) (81*t + 58) (by omega)]
  omega
lemma d369 (t : ℕ) : ∃ k, (f^[k]) (512*t + 369) < 512*t + 369 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 369) (4608*t + 3328) (by omega),
    s_val (4608*t + 3328) (576*t + 416) (by omega),
    s_val (576*t + 416) (72*t + 52) (by omega)]
  omega
lemma d372 (t : ℕ) : ∃ k, (f^[k]) (512*t + 372) < 512*t + 372 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 372) (4608*t + 3352) (by omega),
    s_val (4608*t + 3352) (576*t + 419) (by omega),
    s_val (576*t + 419) (5184*t + 3776) (by omega),
    s_val (5184*t + 3776) (648*t + 472) (by omega),
    s_val (648*t + 472) (81*t + 59) (by omega)]
  omega
lemma d378 (t : ℕ) : ∃ k, (f^[k]) (512*t + 378) < 512*t + 378 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 378) (4608*t + 3408) (by omega),
    s_val (4608*t + 3408) (576*t + 426) (by omega),
    s_val (576*t + 426) (5184*t + 3840) (by omega),
    s_val (5184*t + 3840) (648*t + 480) (by omega),
    s_val (648*t + 480) (81*t + 60) (by omega)]
  omega
lemma d391 (t : ℕ) : ∃ k, (f^[k]) (512*t + 391) < 512*t + 391 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 391) (4608*t + 3520) (by omega),
    s_val (4608*t + 3520) (576*t + 440) (by omega),
    s_val (576*t + 440) (72*t + 55) (by omega)]
  omega
lemma d398 (t : ℕ) : ∃ k, (f^[k]) (512*t + 398) < 512*t + 398 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 398) (4608*t + 3584) (by omega),
    s_val (4608*t + 3584) (576*t + 448) (by omega),
    s_val (576*t + 448) (72*t + 56) (by omega)]
  omega
lemma d404 (t : ℕ) : ∃ k, (f^[k]) (512*t + 404) < 512*t + 404 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 404) (4608*t + 3640) (by omega),
    s_val (4608*t + 3640) (576*t + 455) (by omega),
    s_val (576*t + 455) (5184*t + 4096) (by omega),
    s_val (5184*t + 4096) (648*t + 512) (by omega),
    s_val (648*t + 512) (81*t + 64) (by omega)]
  omega
lemma d405 (t : ℕ) : ∃ k, (f^[k]) (512*t + 405) < 512*t + 405 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 405) (4608*t + 3648) (by omega),
    s_val (4608*t + 3648) (576*t + 456) (by omega),
    s_val (576*t + 456) (72*t + 57) (by omega)]
  omega
lemma d410 (t : ℕ) : ∃ k, (f^[k]) (512*t + 410) < 512*t + 410 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 410) (4608*t + 3696) (by omega),
    s_val (4608*t + 3696) (576*t + 462) (by omega),
    s_val (576*t + 462) (5184*t + 4160) (by omega),
    s_val (5184*t + 4160) (648*t + 520) (by omega),
    s_val (648*t + 520) (81*t + 65) (by omega)]
  omega
lemma d412 (t : ℕ) : ∃ k, (f^[k]) (512*t + 412) < 512*t + 412 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 412) (4608*t + 3712) (by omega),
    s_val (4608*t + 3712) (576*t + 464) (by omega),
    s_val (576*t + 464) (72*t + 58) (by omega)]
  omega
lemma d419 (t : ℕ) : ∃ k, (f^[k]) (512*t + 419) < 512*t + 419 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 419) (4608*t + 3776) (by omega),
    s_val (4608*t + 3776) (576*t + 472) (by omega),
    s_val (576*t + 472) (72*t + 59) (by omega)]
  omega
lemma d423 (t : ℕ) : ∃ k, (f^[k]) (512*t + 423) < 512*t + 423 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 423) (4608*t + 3808) (by omega),
    s_val (4608*t + 3808) (576*t + 476) (by omega),
    s_val (576*t + 476) (5184*t + 4288) (by omega),
    s_val (5184*t + 4288) (648*t + 536) (by omega),
    s_val (648*t + 536) (81*t + 67) (by omega)]
  omega
lemma d426 (t : ℕ) : ∃ k, (f^[k]) (512*t + 426) < 512*t + 426 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 426) (4608*t + 3840) (by omega),
    s_val (4608*t + 3840) (576*t + 480) (by omega),
    s_val (576*t + 480) (72*t + 60) (by omega)]
  omega
lemma d429 (t : ℕ) : ∃ k, (f^[k]) (512*t + 429) < 512*t + 429 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 429) (4608*t + 3864) (by omega),
    s_val (4608*t + 3864) (576*t + 483) (by omega),
    s_val (576*t + 483) (5184*t + 4352) (by omega),
    s_val (5184*t + 4352) (648*t + 544) (by omega),
    s_val (648*t + 544) (81*t + 68) (by omega)]
  omega
lemma d433 (t : ℕ) : ∃ k, (f^[k]) (512*t + 433) < 512*t + 433 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 433) (4608*t + 3904) (by omega),
    s_val (4608*t + 3904) (576*t + 488) (by omega),
    s_val (576*t + 488) (72*t + 61) (by omega)]
  omega
lemma d435 (t : ℕ) : ∃ k, (f^[k]) (512*t + 435) < 512*t + 435 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 435) (4608*t + 3920) (by omega),
    s_val (4608*t + 3920) (576*t + 490) (by omega),
    s_val (576*t + 490) (5184*t + 4416) (by omega),
    s_val (5184*t + 4416) (648*t + 552) (by omega),
    s_val (648*t + 552) (81*t + 69) (by omega)]
  omega
lemma d441 (t : ℕ) : ∃ k, (f^[k]) (512*t + 441) < 512*t + 441 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 441) (4608*t + 3976) (by omega),
    s_val (4608*t + 3976) (576*t + 497) (by omega),
    s_val (576*t + 497) (5184*t + 4480) (by omega),
    s_val (5184*t + 4480) (648*t + 560) (by omega),
    s_val (648*t + 560) (81*t + 70) (by omega)]
  omega
lemma d455 (t : ℕ) : ∃ k, (f^[k]) (512*t + 455) < 512*t + 455 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 455) (4608*t + 4096) (by omega),
    s_val (4608*t + 4096) (576*t + 512) (by omega),
    s_val (576*t + 512) (72*t + 64) (by omega)]
  omega
lemma d461 (t : ℕ) : ∃ k, (f^[k]) (512*t + 461) < 512*t + 461 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 461) (4608*t + 4152) (by omega),
    s_val (4608*t + 4152) (576*t + 519) (by omega),
    s_val (576*t + 519) (5184*t + 4672) (by omega),
    s_val (5184*t + 4672) (648*t + 584) (by omega),
    s_val (648*t + 584) (81*t + 73) (by omega)]
  omega
lemma d462 (t : ℕ) : ∃ k, (f^[k]) (512*t + 462) < 512*t + 462 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 462) (4608*t + 4160) (by omega),
    s_val (4608*t + 4160) (576*t + 520) (by omega),
    s_val (576*t + 520) (72*t + 65) (by omega)]
  omega
lemma d467 (t : ℕ) : ∃ k, (f^[k]) (512*t + 467) < 512*t + 467 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 467) (4608*t + 4208) (by omega),
    s_val (4608*t + 4208) (576*t + 526) (by omega),
    s_val (576*t + 526) (5184*t + 4736) (by omega),
    s_val (5184*t + 4736) (648*t + 592) (by omega),
    s_val (648*t + 592) (81*t + 74) (by omega)]
  omega
lemma d469 (t : ℕ) : ∃ k, (f^[k]) (512*t + 469) < 512*t + 469 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 469) (4608*t + 4224) (by omega),
    s_val (4608*t + 4224) (576*t + 528) (by omega),
    s_val (576*t + 528) (72*t + 66) (by omega)]
  omega
lemma d473 (t : ℕ) : ∃ k, (f^[k]) (512*t + 473) < 512*t + 473 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 473) (4608*t + 4264) (by omega),
    s_val (4608*t + 4264) (576*t + 533) (by omega),
    s_val (576*t + 533) (5184*t + 4800) (by omega),
    s_val (5184*t + 4800) (648*t + 600) (by omega),
    s_val (648*t + 600) (81*t + 75) (by omega)]
  omega
lemma d476 (t : ℕ) : ∃ k, (f^[k]) (512*t + 476) < 512*t + 476 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 476) (4608*t + 4288) (by omega),
    s_val (4608*t + 4288) (576*t + 536) (by omega),
    s_val (576*t + 536) (72*t + 67) (by omega)]
  omega
lemma d483 (t : ℕ) : ∃ k, (f^[k]) (512*t + 483) < 512*t + 483 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 483) (4608*t + 4352) (by omega),
    s_val (4608*t + 4352) (576*t + 544) (by omega),
    s_val (576*t + 544) (72*t + 68) (by omega)]
  omega
lemma d486 (t : ℕ) : ∃ k, (f^[k]) (512*t + 486) < 512*t + 486 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 486) (4608*t + 4376) (by omega),
    s_val (4608*t + 4376) (576*t + 547) (by omega),
    s_val (576*t + 547) (5184*t + 4928) (by omega),
    s_val (5184*t + 4928) (648*t + 616) (by omega),
    s_val (648*t + 616) (81*t + 77) (by omega)]
  omega
lemma d490 (t : ℕ) : ∃ k, (f^[k]) (512*t + 490) < 512*t + 490 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 490) (4608*t + 4416) (by omega),
    s_val (4608*t + 4416) (576*t + 552) (by omega),
    s_val (576*t + 552) (72*t + 69) (by omega)]
  omega
lemma d492 (t : ℕ) : ∃ k, (f^[k]) (512*t + 492) < 512*t + 492 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 492) (4608*t + 4432) (by omega),
    s_val (4608*t + 4432) (576*t + 554) (by omega),
    s_val (576*t + 554) (5184*t + 4992) (by omega),
    s_val (5184*t + 4992) (648*t + 624) (by omega),
    s_val (648*t + 624) (81*t + 78) (by omega)]
  omega
lemma d497 (t : ℕ) : ∃ k, (f^[k]) (512*t + 497) < 512*t + 497 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 497) (4608*t + 4480) (by omega),
    s_val (4608*t + 4480) (576*t + 560) (by omega),
    s_val (576*t + 560) (72*t + 70) (by omega)]
  omega
lemma d498 (t : ℕ) : ∃ k, (f^[k]) (512*t + 498) < 512*t + 498 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (512*t + 498) (4608*t + 4488) (by omega),
    s_val (4608*t + 4488) (576*t + 561) (by omega),
    s_val (576*t + 561) (5184*t + 5056) (by omega),
    s_val (5184*t + 5056) (648*t + 632) (by omega),
    s_val (648*t + 632) (81*t + 79) (by omega)]
  omega
lemma d5 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 5) < 4096*t + 5 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 5) (36864*t + 48) (by omega),
    s_val (36864*t + 48) (4608*t + 6) (by omega),
    s_val (4608*t + 6) (41472*t + 56) (by omega),
    s_val (41472*t + 56) (5184*t + 7) (by omega),
    s_val (5184*t + 7) (46656*t + 64) (by omega),
    s_val (46656*t + 64) (5832*t + 8) (by omega),
    s_val (5832*t + 8) (729*t + 1) (by omega)]
  omega

lemma d10 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 10) < 4096*t + 10 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 10) (36864*t + 96) (by omega),
    s_val (36864*t + 96) (4608*t + 12) (by omega),
    s_val (4608*t + 12) (41472*t + 112) (by omega),
    s_val (41472*t + 112) (5184*t + 14) (by omega),
    s_val (5184*t + 14) (46656*t + 128) (by omega),
    s_val (46656*t + 128) (5832*t + 16) (by omega),
    s_val (5832*t + 16) (729*t + 2) (by omega)]
  omega

lemma d27 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 27) < 4096*t + 27 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 27) (36864*t + 248) (by omega),
    s_val (36864*t + 248) (4608*t + 31) (by omega),
    s_val (4608*t + 31) (41472*t + 280) (by omega),
    s_val (41472*t + 280) (5184*t + 35) (by omega),
    s_val (5184*t + 35) (46656*t + 320) (by omega),
    s_val (46656*t + 320) (5832*t + 40) (by omega),
    s_val (5832*t + 40) (729*t + 5) (by omega)]
  omega

lemma d38 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 38) < 4096*t + 38 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 38) (36864*t + 344) (by omega),
    s_val (36864*t + 344) (4608*t + 43) (by omega),
    s_val (4608*t + 43) (41472*t + 392) (by omega),
    s_val (41472*t + 392) (5184*t + 49) (by omega),
    s_val (5184*t + 49) (46656*t + 448) (by omega),
    s_val (46656*t + 448) (5832*t + 56) (by omega),
    s_val (5832*t + 56) (729*t + 7) (by omega)]
  omega

lemma d61 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 61) < 4096*t + 61 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 61) (36864*t + 552) (by omega),
    s_val (36864*t + 552) (4608*t + 69) (by omega),
    s_val (4608*t + 69) (41472*t + 624) (by omega),
    s_val (41472*t + 624) (5184*t + 78) (by omega),
    s_val (5184*t + 78) (46656*t + 704) (by omega),
    s_val (46656*t + 704) (5832*t + 88) (by omega),
    s_val (5832*t + 88) (729*t + 11) (by omega)]
  omega

lemma d66 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 66) < 4096*t + 66 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 66) (36864*t + 600) (by omega),
    s_val (36864*t + 600) (4608*t + 75) (by omega),
    s_val (4608*t + 75) (41472*t + 680) (by omega),
    s_val (41472*t + 680) (5184*t + 85) (by omega),
    s_val (5184*t + 85) (46656*t + 768) (by omega),
    s_val (46656*t + 768) (5832*t + 96) (by omega),
    s_val (5832*t + 96) (729*t + 12) (by omega)]
  omega

lemma d83 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 83) < 4096*t + 83 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 83) (36864*t + 752) (by omega),
    s_val (36864*t + 752) (4608*t + 94) (by omega),
    s_val (4608*t + 94) (41472*t + 848) (by omega),
    s_val (41472*t + 848) (5184*t + 106) (by omega),
    s_val (5184*t + 106) (46656*t + 960) (by omega),
    s_val (46656*t + 960) (5832*t + 120) (by omega),
    s_val (5832*t + 120) (729*t + 15) (by omega)]
  omega

lemma d117 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 117) < 4096*t + 117 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 117) (36864*t + 1056) (by omega),
    s_val (36864*t + 1056) (4608*t + 132) (by omega),
    s_val (4608*t + 132) (41472*t + 1192) (by omega),
    s_val (41472*t + 1192) (5184*t + 149) (by omega),
    s_val (5184*t + 149) (46656*t + 1344) (by omega),
    s_val (46656*t + 1344) (5832*t + 168) (by omega),
    s_val (5832*t + 168) (729*t + 21) (by omega)]
  omega

lemma d122 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 122) < 4096*t + 122 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 122) (36864*t + 1104) (by omega),
    s_val (36864*t + 1104) (4608*t + 138) (by omega),
    s_val (4608*t + 138) (41472*t + 1248) (by omega),
    s_val (41472*t + 1248) (5184*t + 156) (by omega),
    s_val (5184*t + 156) (46656*t + 1408) (by omega),
    s_val (46656*t + 1408) (5832*t + 176) (by omega),
    s_val (5832*t + 176) (729*t + 22) (by omega)]
  omega

lemma d134 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 134) < 4096*t + 134 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 134) (36864*t + 1208) (by omega),
    s_val (36864*t + 1208) (4608*t + 151) (by omega),
    s_val (4608*t + 151) (41472*t + 1360) (by omega),
    s_val (41472*t + 1360) (5184*t + 170) (by omega),
    s_val (5184*t + 170) (46656*t + 1536) (by omega),
    s_val (46656*t + 1536) (5832*t + 192) (by omega),
    s_val (5832*t + 192) (729*t + 24) (by omega)]
  omega

lemma d139 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 139) < 4096*t + 139 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 139) (36864*t + 1256) (by omega),
    s_val (36864*t + 1256) (4608*t + 157) (by omega),
    s_val (4608*t + 157) (41472*t + 1416) (by omega),
    s_val (41472*t + 1416) (5184*t + 177) (by omega),
    s_val (5184*t + 177) (46656*t + 1600) (by omega),
    s_val (46656*t + 1600) (5832*t + 200) (by omega),
    s_val (5832*t + 200) (729*t + 25) (by omega)]
  omega

lemma d162 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 162) < 4096*t + 162 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 162) (36864*t + 1464) (by omega),
    s_val (36864*t + 1464) (4608*t + 183) (by omega),
    s_val (4608*t + 183) (41472*t + 1648) (by omega),
    s_val (41472*t + 1648) (5184*t + 206) (by omega),
    s_val (5184*t + 206) (46656*t + 1856) (by omega),
    s_val (46656*t + 1856) (5832*t + 232) (by omega),
    s_val (5832*t + 232) (729*t + 29) (by omega)]
  omega

lemma d173 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 173) < 4096*t + 173 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 173) (36864*t + 1560) (by omega),
    s_val (36864*t + 1560) (4608*t + 195) (by omega),
    s_val (4608*t + 195) (41472*t + 1760) (by omega),
    s_val (41472*t + 1760) (5184*t + 220) (by omega),
    s_val (5184*t + 220) (46656*t + 1984) (by omega),
    s_val (46656*t + 1984) (5832*t + 248) (by omega),
    s_val (5832*t + 248) (729*t + 31) (by omega)]
  omega

lemma d178 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 178) < 4096*t + 178 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 178) (36864*t + 1608) (by omega),
    s_val (36864*t + 1608) (4608*t + 201) (by omega),
    s_val (4608*t + 201) (41472*t + 1816) (by omega),
    s_val (41472*t + 1816) (5184*t + 227) (by omega),
    s_val (5184*t + 227) (46656*t + 2048) (by omega),
    s_val (46656*t + 2048) (5832*t + 256) (by omega),
    s_val (5832*t + 256) (729*t + 32) (by omega)]
  omega

lemma d190 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 190) < 4096*t + 190 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 190) (36864*t + 1712) (by omega),
    s_val (36864*t + 1712) (4608*t + 214) (by omega),
    s_val (4608*t + 214) (41472*t + 1928) (by omega),
    s_val (41472*t + 1928) (5184*t + 241) (by omega),
    s_val (5184*t + 241) (46656*t + 2176) (by omega),
    s_val (46656*t + 2176) (5832*t + 272) (by omega),
    s_val (5832*t + 272) (729*t + 34) (by omega)]
  omega

lemma d207 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 207) < 4096*t + 207 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 207) (36864*t + 1864) (by omega),
    s_val (36864*t + 1864) (4608*t + 233) (by omega),
    s_val (4608*t + 233) (41472*t + 2104) (by omega),
    s_val (41472*t + 2104) (5184*t + 263) (by omega),
    s_val (5184*t + 263) (46656*t + 2368) (by omega),
    s_val (46656*t + 2368) (5832*t + 296) (by omega),
    s_val (5832*t + 296) (729*t + 37) (by omega)]
  omega

lemma d218 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 218) < 4096*t + 218 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 218) (36864*t + 1968) (by omega),
    s_val (36864*t + 1968) (4608*t + 246) (by omega),
    s_val (4608*t + 246) (41472*t + 2216) (by omega),
    s_val (41472*t + 2216) (5184*t + 277) (by omega),
    s_val (5184*t + 277) (46656*t + 2496) (by omega),
    s_val (46656*t + 2496) (5832*t + 312) (by omega),
    s_val (5832*t + 312) (729*t + 39) (by omega)]
  omega

lemma d229 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 229) < 4096*t + 229 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 229) (36864*t + 2064) (by omega),
    s_val (36864*t + 2064) (4608*t + 258) (by omega),
    s_val (4608*t + 258) (41472*t + 2328) (by omega),
    s_val (41472*t + 2328) (5184*t + 291) (by omega),
    s_val (5184*t + 291) (46656*t + 2624) (by omega),
    s_val (46656*t + 2624) (5832*t + 328) (by omega),
    s_val (5832*t + 328) (729*t + 41) (by omega)]
  omega

lemma d257 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 257) < 4096*t + 257 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 257) (36864*t + 2320) (by omega),
    s_val (36864*t + 2320) (4608*t + 290) (by omega),
    s_val (4608*t + 290) (41472*t + 2616) (by omega),
    s_val (41472*t + 2616) (5184*t + 327) (by omega),
    s_val (5184*t + 327) (46656*t + 2944) (by omega),
    s_val (46656*t + 2944) (5832*t + 368) (by omega),
    s_val (5832*t + 368) (729*t + 46) (by omega)]
  omega

lemma d269 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 269) < 4096*t + 269 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 269) (36864*t + 2424) (by omega),
    s_val (36864*t + 2424) (4608*t + 303) (by omega),
    s_val (4608*t + 303) (41472*t + 2728) (by omega),
    s_val (41472*t + 2728) (5184*t + 341) (by omega),
    s_val (5184*t + 341) (46656*t + 3072) (by omega),
    s_val (46656*t + 3072) (5832*t + 384) (by omega),
    s_val (5832*t + 384) (729*t + 48) (by omega)]
  omega

lemma d274 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 274) < 4096*t + 274 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 274) (36864*t + 2472) (by omega),
    s_val (36864*t + 2472) (4608*t + 309) (by omega),
    s_val (4608*t + 309) (41472*t + 2784) (by omega),
    s_val (41472*t + 2784) (5184*t + 348) (by omega),
    s_val (5184*t + 348) (46656*t + 3136) (by omega),
    s_val (46656*t + 3136) (5832*t + 392) (by omega),
    s_val (5832*t + 392) (729*t + 49) (by omega)]
  omega

lemma d285 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 285) < 4096*t + 285 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 285) (36864*t + 2568) (by omega),
    s_val (36864*t + 2568) (4608*t + 321) (by omega),
    s_val (4608*t + 321) (41472*t + 2896) (by omega),
    s_val (41472*t + 2896) (5184*t + 362) (by omega),
    s_val (5184*t + 362) (46656*t + 3264) (by omega),
    s_val (46656*t + 3264) (5832*t + 408) (by omega),
    s_val (5832*t + 408) (729*t + 51) (by omega)]
  omega

lemma d308 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 308) < 4096*t + 308 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 308) (36864*t + 2776) (by omega),
    s_val (36864*t + 2776) (4608*t + 347) (by omega),
    s_val (4608*t + 347) (41472*t + 3128) (by omega),
    s_val (41472*t + 3128) (5184*t + 391) (by omega),
    s_val (5184*t + 391) (46656*t + 3520) (by omega),
    s_val (46656*t + 3520) (5832*t + 440) (by omega),
    s_val (5832*t + 440) (729*t + 55) (by omega)]
  omega

lemma d313 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 313) < 4096*t + 313 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 313) (36864*t + 2824) (by omega),
    s_val (36864*t + 2824) (4608*t + 353) (by omega),
    s_val (4608*t + 353) (41472*t + 3184) (by omega),
    s_val (41472*t + 3184) (5184*t + 398) (by omega),
    s_val (5184*t + 398) (46656*t + 3584) (by omega),
    s_val (46656*t + 3584) (5832*t + 448) (by omega),
    s_val (5832*t + 448) (729*t + 56) (by omega)]
  omega

lemma d325 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 325) < 4096*t + 325 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 325) (36864*t + 2928) (by omega),
    s_val (36864*t + 2928) (4608*t + 366) (by omega),
    s_val (4608*t + 366) (41472*t + 3296) (by omega),
    s_val (41472*t + 3296) (5184*t + 412) (by omega),
    s_val (5184*t + 412) (46656*t + 3712) (by omega),
    s_val (46656*t + 3712) (5832*t + 464) (by omega),
    s_val (5832*t + 464) (729*t + 58) (by omega)]
  omega

lemma d330 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 330) < 4096*t + 330 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 330) (36864*t + 2976) (by omega),
    s_val (36864*t + 2976) (4608*t + 372) (by omega),
    s_val (4608*t + 372) (41472*t + 3352) (by omega),
    s_val (41472*t + 3352) (5184*t + 419) (by omega),
    s_val (5184*t + 419) (46656*t + 3776) (by omega),
    s_val (46656*t + 3776) (5832*t + 472) (by omega),
    s_val (5832*t + 472) (729*t + 59) (by omega)]
  omega

lemma d359 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 359) < 4096*t + 359 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 359) (36864*t + 3232) (by omega),
    s_val (36864*t + 3232) (4608*t + 404) (by omega),
    s_val (4608*t + 404) (41472*t + 3640) (by omega),
    s_val (41472*t + 3640) (5184*t + 455) (by omega),
    s_val (5184*t + 455) (46656*t + 4096) (by omega),
    s_val (46656*t + 4096) (5832*t + 512) (by omega),
    s_val (5832*t + 512) (729*t + 64) (by omega)]
  omega

lemma d364 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 364) < 4096*t + 364 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 364) (36864*t + 3280) (by omega),
    s_val (36864*t + 3280) (4608*t + 410) (by omega),
    s_val (4608*t + 410) (41472*t + 3696) (by omega),
    s_val (41472*t + 3696) (5184*t + 462) (by omega),
    s_val (5184*t + 462) (46656*t + 4160) (by omega),
    s_val (46656*t + 4160) (5832*t + 520) (by omega),
    s_val (5832*t + 520) (729*t + 65) (by omega)]
  omega

lemma d381 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 381) < 4096*t + 381 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 381) (36864*t + 3432) (by omega),
    s_val (36864*t + 3432) (4608*t + 429) (by omega),
    s_val (4608*t + 429) (41472*t + 3864) (by omega),
    s_val (41472*t + 3864) (5184*t + 483) (by omega),
    s_val (5184*t + 483) (46656*t + 4352) (by omega),
    s_val (46656*t + 4352) (5832*t + 544) (by omega),
    s_val (5832*t + 544) (729*t + 68) (by omega)]
  omega

lemma d386 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 386) < 4096*t + 386 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 386) (36864*t + 3480) (by omega),
    s_val (36864*t + 3480) (4608*t + 435) (by omega),
    s_val (4608*t + 435) (41472*t + 3920) (by omega),
    s_val (41472*t + 3920) (5184*t + 490) (by omega),
    s_val (5184*t + 490) (46656*t + 4416) (by omega),
    s_val (46656*t + 4416) (5832*t + 552) (by omega),
    s_val (5832*t + 552) (729*t + 69) (by omega)]
  omega

lemma d409 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 409) < 4096*t + 409 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 409) (36864*t + 3688) (by omega),
    s_val (36864*t + 3688) (4608*t + 461) (by omega),
    s_val (4608*t + 461) (41472*t + 4152) (by omega),
    s_val (41472*t + 4152) (5184*t + 519) (by omega),
    s_val (5184*t + 519) (46656*t + 4672) (by omega),
    s_val (46656*t + 4672) (5832*t + 584) (by omega),
    s_val (5832*t + 584) (729*t + 73) (by omega)]
  omega

lemma d415 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 415) < 4096*t + 415 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 415) (36864*t + 3736) (by omega),
    s_val (36864*t + 3736) (4608*t + 467) (by omega),
    s_val (4608*t + 467) (41472*t + 4208) (by omega),
    s_val (41472*t + 4208) (5184*t + 526) (by omega),
    s_val (5184*t + 526) (46656*t + 4736) (by omega),
    s_val (46656*t + 4736) (5832*t + 592) (by omega),
    s_val (5832*t + 592) (729*t + 74) (by omega)]
  omega

lemma d420 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 420) < 4096*t + 420 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 420) (36864*t + 3784) (by omega),
    s_val (36864*t + 3784) (4608*t + 473) (by omega),
    s_val (4608*t + 473) (41472*t + 4264) (by omega),
    s_val (41472*t + 4264) (5184*t + 533) (by omega),
    s_val (5184*t + 533) (46656*t + 4800) (by omega),
    s_val (46656*t + 4800) (5832*t + 600) (by omega),
    s_val (5832*t + 600) (729*t + 75) (by omega)]
  omega

lemma d437 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 437) < 4096*t + 437 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 437) (36864*t + 3936) (by omega),
    s_val (36864*t + 3936) (4608*t + 492) (by omega),
    s_val (4608*t + 492) (41472*t + 4432) (by omega),
    s_val (41472*t + 4432) (5184*t + 554) (by omega),
    s_val (5184*t + 554) (46656*t + 4992) (by omega),
    s_val (46656*t + 4992) (5832*t + 624) (by omega),
    s_val (5832*t + 624) (729*t + 78) (by omega)]
  omega

lemma d442 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 442) < 4096*t + 442 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 442) (36864*t + 3984) (by omega),
    s_val (36864*t + 3984) (4608*t + 498) (by omega),
    s_val (4608*t + 498) (41472*t + 4488) (by omega),
    s_val (41472*t + 4488) (5184*t + 561) (by omega),
    s_val (5184*t + 561) (46656*t + 5056) (by omega),
    s_val (46656*t + 5056) (5832*t + 632) (by omega),
    s_val (5832*t + 632) (729*t + 79) (by omega)]
  omega

lemma d460 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 460) < 4096*t + 460 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 460) (36864*t + 4144) (by omega),
    s_val (36864*t + 4144) (4608*t + 518) (by omega),
    s_val (4608*t + 518) (41472*t + 4664) (by omega),
    s_val (41472*t + 4664) (5184*t + 583) (by omega),
    s_val (5184*t + 583) (46656*t + 5248) (by omega),
    s_val (46656*t + 5248) (5832*t + 656) (by omega),
    s_val (5832*t + 656) (729*t + 82) (by omega)]
  omega

lemma d465 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 465) < 4096*t + 465 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 465) (36864*t + 4192) (by omega),
    s_val (36864*t + 4192) (4608*t + 524) (by omega),
    s_val (4608*t + 524) (41472*t + 4720) (by omega),
    s_val (41472*t + 4720) (5184*t + 590) (by omega),
    s_val (5184*t + 590) (46656*t + 5312) (by omega),
    s_val (46656*t + 5312) (5832*t + 664) (by omega),
    s_val (5832*t + 664) (729*t + 83) (by omega)]
  omega

lemma d471 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 471) < 4096*t + 471 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 471) (36864*t + 4240) (by omega),
    s_val (36864*t + 4240) (4608*t + 530) (by omega),
    s_val (4608*t + 530) (41472*t + 4776) (by omega),
    s_val (41472*t + 4776) (5184*t + 597) (by omega),
    s_val (5184*t + 597) (46656*t + 5376) (by omega),
    s_val (46656*t + 5376) (5832*t + 672) (by omega),
    s_val (5832*t + 672) (729*t + 84) (by omega)]
  omega

lemma d482 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 482) < 4096*t + 482 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 482) (36864*t + 4344) (by omega),
    s_val (36864*t + 4344) (4608*t + 543) (by omega),
    s_val (4608*t + 543) (41472*t + 4888) (by omega),
    s_val (41472*t + 4888) (5184*t + 611) (by omega),
    s_val (5184*t + 611) (46656*t + 5504) (by omega),
    s_val (46656*t + 5504) (5832*t + 688) (by omega),
    s_val (5832*t + 688) (729*t + 86) (by omega)]
  omega

lemma d493 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 493) < 4096*t + 493 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 493) (36864*t + 4440) (by omega),
    s_val (36864*t + 4440) (4608*t + 555) (by omega),
    s_val (4608*t + 555) (41472*t + 5000) (by omega),
    s_val (41472*t + 5000) (5184*t + 625) (by omega),
    s_val (5184*t + 625) (46656*t + 5632) (by omega),
    s_val (46656*t + 5632) (5832*t + 704) (by omega),
    s_val (5832*t + 704) (729*t + 88) (by omega)]
  omega

lemma d511 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 511) < 4096*t + 511 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 511) (36864*t + 4600) (by omega),
    s_val (36864*t + 4600) (4608*t + 575) (by omega),
    s_val (4608*t + 575) (41472*t + 5176) (by omega),
    s_val (41472*t + 5176) (5184*t + 647) (by omega),
    s_val (5184*t + 647) (46656*t + 5824) (by omega),
    s_val (46656*t + 5824) (5832*t + 728) (by omega),
    s_val (5832*t + 728) (729*t + 91) (by omega)]
  omega

lemma d516 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 516) < 4096*t + 516 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 516) (36864*t + 4648) (by omega),
    s_val (36864*t + 4648) (4608*t + 581) (by omega),
    s_val (4608*t + 581) (41472*t + 5232) (by omega),
    s_val (41472*t + 5232) (5184*t + 654) (by omega),
    s_val (5184*t + 654) (46656*t + 5888) (by omega),
    s_val (46656*t + 5888) (5832*t + 736) (by omega),
    s_val (5832*t + 736) (729*t + 92) (by omega)]
  omega

lemma d521 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 521) < 4096*t + 521 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 521) (36864*t + 4696) (by omega),
    s_val (36864*t + 4696) (4608*t + 587) (by omega),
    s_val (4608*t + 587) (41472*t + 5288) (by omega),
    s_val (41472*t + 5288) (5184*t + 661) (by omega),
    s_val (5184*t + 661) (46656*t + 5952) (by omega),
    s_val (46656*t + 5952) (5832*t + 744) (by omega),
    s_val (5832*t + 744) (729*t + 93) (by omega)]
  omega

lemma d527 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 527) < 4096*t + 527 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 527) (36864*t + 4744) (by omega),
    s_val (36864*t + 4744) (4608*t + 593) (by omega),
    s_val (4608*t + 593) (41472*t + 5344) (by omega),
    s_val (41472*t + 5344) (5184*t + 668) (by omega),
    s_val (5184*t + 668) (46656*t + 6016) (by omega),
    s_val (46656*t + 6016) (5832*t + 752) (by omega),
    s_val (5832*t + 752) (729*t + 94) (by omega)]
  omega

lemma d538 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 538) < 4096*t + 538 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 538) (36864*t + 4848) (by omega),
    s_val (36864*t + 4848) (4608*t + 606) (by omega),
    s_val (4608*t + 606) (41472*t + 5456) (by omega),
    s_val (41472*t + 5456) (5184*t + 682) (by omega),
    s_val (5184*t + 682) (46656*t + 6144) (by omega),
    s_val (46656*t + 6144) (5832*t + 768) (by omega),
    s_val (5832*t + 768) (729*t + 96) (by omega)]
  omega

lemma d567 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 567) < 4096*t + 567 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 567) (36864*t + 5104) (by omega),
    s_val (36864*t + 5104) (4608*t + 638) (by omega),
    s_val (4608*t + 638) (41472*t + 5744) (by omega),
    s_val (41472*t + 5744) (5184*t + 718) (by omega),
    s_val (5184*t + 718) (46656*t + 6464) (by omega),
    s_val (46656*t + 6464) (5832*t + 808) (by omega),
    s_val (5832*t + 808) (729*t + 101) (by omega)]
  omega

lemma d572 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 572) < 4096*t + 572 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 572) (36864*t + 5152) (by omega),
    s_val (36864*t + 5152) (4608*t + 644) (by omega),
    s_val (4608*t + 644) (41472*t + 5800) (by omega),
    s_val (41472*t + 5800) (5184*t + 725) (by omega),
    s_val (5184*t + 725) (46656*t + 6528) (by omega),
    s_val (46656*t + 6528) (5832*t + 816) (by omega),
    s_val (5832*t + 816) (729*t + 102) (by omega)]
  omega

lemma d577 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 577) < 4096*t + 577 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 577) (36864*t + 5200) (by omega),
    s_val (36864*t + 5200) (4608*t + 650) (by omega),
    s_val (4608*t + 650) (41472*t + 5856) (by omega),
    s_val (41472*t + 5856) (5184*t + 732) (by omega),
    s_val (5184*t + 732) (46656*t + 6592) (by omega),
    s_val (46656*t + 6592) (5832*t + 824) (by omega),
    s_val (5832*t + 824) (729*t + 103) (by omega)]
  omega

lemma d589 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 589) < 4096*t + 589 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 589) (36864*t + 5304) (by omega),
    s_val (36864*t + 5304) (4608*t + 663) (by omega),
    s_val (4608*t + 663) (41472*t + 5968) (by omega),
    s_val (41472*t + 5968) (5184*t + 746) (by omega),
    s_val (5184*t + 746) (46656*t + 6720) (by omega),
    s_val (46656*t + 6720) (5832*t + 840) (by omega),
    s_val (5832*t + 840) (729*t + 105) (by omega)]
  omega

lemma d594 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 594) < 4096*t + 594 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 594) (36864*t + 5352) (by omega),
    s_val (36864*t + 5352) (4608*t + 669) (by omega),
    s_val (4608*t + 669) (41472*t + 6024) (by omega),
    s_val (41472*t + 6024) (5184*t + 753) (by omega),
    s_val (5184*t + 753) (46656*t + 6784) (by omega),
    s_val (46656*t + 6784) (5832*t + 848) (by omega),
    s_val (5832*t + 848) (729*t + 106) (by omega)]
  omega

lemma d617 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 617) < 4096*t + 617 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 617) (36864*t + 5560) (by omega),
    s_val (36864*t + 5560) (4608*t + 695) (by omega),
    s_val (4608*t + 695) (41472*t + 6256) (by omega),
    s_val (41472*t + 6256) (5184*t + 782) (by omega),
    s_val (5184*t + 782) (46656*t + 7040) (by omega),
    s_val (46656*t + 7040) (5832*t + 880) (by omega),
    s_val (5832*t + 880) (729*t + 110) (by omega)]
  omega

lemma d623 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 623) < 4096*t + 623 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 623) (36864*t + 5608) (by omega),
    s_val (36864*t + 5608) (4608*t + 701) (by omega),
    s_val (4608*t + 701) (41472*t + 6312) (by omega),
    s_val (41472*t + 6312) (5184*t + 789) (by omega),
    s_val (5184*t + 789) (46656*t + 7104) (by omega),
    s_val (46656*t + 7104) (5832*t + 888) (by omega),
    s_val (5832*t + 888) (729*t + 111) (by omega)]
  omega

lemma d628 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 628) < 4096*t + 628 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 628) (36864*t + 5656) (by omega),
    s_val (36864*t + 5656) (4608*t + 707) (by omega),
    s_val (4608*t + 707) (41472*t + 6368) (by omega),
    s_val (41472*t + 6368) (5184*t + 796) (by omega),
    s_val (5184*t + 796) (46656*t + 7168) (by omega),
    s_val (46656*t + 7168) (5832*t + 896) (by omega),
    s_val (5832*t + 896) (729*t + 112) (by omega)]
  omega

lemma d633 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 633) < 4096*t + 633 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 633) (36864*t + 5704) (by omega),
    s_val (36864*t + 5704) (4608*t + 713) (by omega),
    s_val (4608*t + 713) (41472*t + 6424) (by omega),
    s_val (41472*t + 6424) (5184*t + 803) (by omega),
    s_val (5184*t + 803) (46656*t + 7232) (by omega),
    s_val (46656*t + 7232) (5832*t + 904) (by omega),
    s_val (5832*t + 904) (729*t + 113) (by omega)]
  omega

lemma d645 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 645) < 4096*t + 645 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 645) (36864*t + 5808) (by omega),
    s_val (36864*t + 5808) (4608*t + 726) (by omega),
    s_val (4608*t + 726) (41472*t + 6536) (by omega),
    s_val (41472*t + 6536) (5184*t + 817) (by omega),
    s_val (5184*t + 817) (46656*t + 7360) (by omega),
    s_val (46656*t + 7360) (5832*t + 920) (by omega),
    s_val (5832*t + 920) (729*t + 115) (by omega)]
  omega

lemma d662 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 662) < 4096*t + 662 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 662) (36864*t + 5960) (by omega),
    s_val (36864*t + 5960) (4608*t + 745) (by omega),
    s_val (4608*t + 745) (41472*t + 6712) (by omega),
    s_val (41472*t + 6712) (5184*t + 839) (by omega),
    s_val (5184*t + 839) (46656*t + 7552) (by omega),
    s_val (46656*t + 7552) (5832*t + 944) (by omega),
    s_val (5832*t + 944) (729*t + 118) (by omega)]
  omega

lemma d673 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 673) < 4096*t + 673 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 673) (36864*t + 6064) (by omega),
    s_val (36864*t + 6064) (4608*t + 758) (by omega),
    s_val (4608*t + 758) (41472*t + 6824) (by omega),
    s_val (41472*t + 6824) (5184*t + 853) (by omega),
    s_val (5184*t + 853) (46656*t + 7680) (by omega),
    s_val (46656*t + 7680) (5832*t + 960) (by omega),
    s_val (5832*t + 960) (729*t + 120) (by omega)]
  omega

lemma d679 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 679) < 4096*t + 679 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 679) (36864*t + 6112) (by omega),
    s_val (36864*t + 6112) (4608*t + 764) (by omega),
    s_val (4608*t + 764) (41472*t + 6880) (by omega),
    s_val (41472*t + 6880) (5184*t + 860) (by omega),
    s_val (5184*t + 860) (46656*t + 7744) (by omega),
    s_val (46656*t + 7744) (5832*t + 968) (by omega),
    s_val (5832*t + 968) (729*t + 121) (by omega)]
  omega

lemma d684 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 684) < 4096*t + 684 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 684) (36864*t + 6160) (by omega),
    s_val (36864*t + 6160) (4608*t + 770) (by omega),
    s_val (4608*t + 770) (41472*t + 6936) (by omega),
    s_val (41472*t + 6936) (5184*t + 867) (by omega),
    s_val (5184*t + 867) (46656*t + 7808) (by omega),
    s_val (46656*t + 7808) (5832*t + 976) (by omega),
    s_val (5832*t + 976) (729*t + 122) (by omega)]
  omega

lemma d724 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 724) < 4096*t + 724 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 724) (36864*t + 6520) (by omega),
    s_val (36864*t + 6520) (4608*t + 815) (by omega),
    s_val (4608*t + 815) (41472*t + 7336) (by omega),
    s_val (41472*t + 7336) (5184*t + 917) (by omega),
    s_val (5184*t + 917) (46656*t + 8256) (by omega),
    s_val (46656*t + 8256) (5832*t + 1032) (by omega),
    s_val (5832*t + 1032) (729*t + 129) (by omega)]
  omega

lemma d729 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 729) < 4096*t + 729 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 729) (36864*t + 6568) (by omega),
    s_val (36864*t + 6568) (4608*t + 821) (by omega),
    s_val (4608*t + 821) (41472*t + 7392) (by omega),
    s_val (41472*t + 7392) (5184*t + 924) (by omega),
    s_val (5184*t + 924) (46656*t + 8320) (by omega),
    s_val (46656*t + 8320) (5832*t + 1040) (by omega),
    s_val (5832*t + 1040) (729*t + 130) (by omega)]
  omega

lemma d735 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 735) < 4096*t + 735 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 735) (36864*t + 6616) (by omega),
    s_val (36864*t + 6616) (4608*t + 827) (by omega),
    s_val (4608*t + 827) (41472*t + 7448) (by omega),
    s_val (41472*t + 7448) (5184*t + 931) (by omega),
    s_val (5184*t + 931) (46656*t + 8384) (by omega),
    s_val (46656*t + 8384) (5832*t + 1048) (by omega),
    s_val (5832*t + 1048) (729*t + 131) (by omega)]
  omega

lemma d740 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 740) < 4096*t + 740 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 740) (36864*t + 6664) (by omega),
    s_val (36864*t + 6664) (4608*t + 833) (by omega),
    s_val (4608*t + 833) (41472*t + 7504) (by omega),
    s_val (41472*t + 7504) (5184*t + 938) (by omega),
    s_val (5184*t + 938) (46656*t + 8448) (by omega),
    s_val (46656*t + 8448) (5832*t + 1056) (by omega),
    s_val (5832*t + 1056) (729*t + 132) (by omega)]
  omega

lemma d763 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 763) < 4096*t + 763 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 763) (36864*t + 6872) (by omega),
    s_val (36864*t + 6872) (4608*t + 859) (by omega),
    s_val (4608*t + 859) (41472*t + 7736) (by omega),
    s_val (41472*t + 7736) (5184*t + 967) (by omega),
    s_val (5184*t + 967) (46656*t + 8704) (by omega),
    s_val (46656*t + 8704) (5832*t + 1088) (by omega),
    s_val (5832*t + 1088) (729*t + 136) (by omega)]
  omega

lemma d780 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 780) < 4096*t + 780 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 780) (36864*t + 7024) (by omega),
    s_val (36864*t + 7024) (4608*t + 878) (by omega),
    s_val (4608*t + 878) (41472*t + 7904) (by omega),
    s_val (41472*t + 7904) (5184*t + 988) (by omega),
    s_val (5184*t + 988) (46656*t + 8896) (by omega),
    s_val (46656*t + 8896) (5832*t + 1112) (by omega),
    s_val (5832*t + 1112) (729*t + 139) (by omega)]
  omega

lemma d785 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 785) < 4096*t + 785 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 785) (36864*t + 7072) (by omega),
    s_val (36864*t + 7072) (4608*t + 884) (by omega),
    s_val (4608*t + 884) (41472*t + 7960) (by omega),
    s_val (41472*t + 7960) (5184*t + 995) (by omega),
    s_val (5184*t + 995) (46656*t + 8960) (by omega),
    s_val (46656*t + 8960) (5832*t + 1120) (by omega),
    s_val (5832*t + 1120) (729*t + 140) (by omega)]
  omega

lemma d791 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 791) < 4096*t + 791 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 791) (36864*t + 7120) (by omega),
    s_val (36864*t + 7120) (4608*t + 890) (by omega),
    s_val (4608*t + 890) (41472*t + 8016) (by omega),
    s_val (41472*t + 8016) (5184*t + 1002) (by omega),
    s_val (5184*t + 1002) (46656*t + 9024) (by omega),
    s_val (46656*t + 9024) (5832*t + 1128) (by omega),
    s_val (5832*t + 1128) (729*t + 141) (by omega)]
  omega

lemma d814 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 814) < 4096*t + 814 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 814) (36864*t + 7328) (by omega),
    s_val (36864*t + 7328) (4608*t + 916) (by omega),
    s_val (4608*t + 916) (41472*t + 8248) (by omega),
    s_val (41472*t + 8248) (5184*t + 1031) (by omega),
    s_val (5184*t + 1031) (46656*t + 9280) (by omega),
    s_val (46656*t + 9280) (5832*t + 1160) (by omega),
    s_val (5832*t + 1160) (729*t + 145) (by omega)]
  omega

lemma d819 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 819) < 4096*t + 819 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 819) (36864*t + 7376) (by omega),
    s_val (36864*t + 7376) (4608*t + 922) (by omega),
    s_val (4608*t + 922) (41472*t + 8304) (by omega),
    s_val (41472*t + 8304) (5184*t + 1038) (by omega),
    s_val (5184*t + 1038) (46656*t + 9344) (by omega),
    s_val (46656*t + 9344) (5832*t + 1168) (by omega),
    s_val (5832*t + 1168) (729*t + 146) (by omega)]
  omega

lemma d831 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 831) < 4096*t + 831 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 831) (36864*t + 7480) (by omega),
    s_val (36864*t + 7480) (4608*t + 935) (by omega),
    s_val (4608*t + 935) (41472*t + 8416) (by omega),
    s_val (41472*t + 8416) (5184*t + 1052) (by omega),
    s_val (5184*t + 1052) (46656*t + 9472) (by omega),
    s_val (46656*t + 9472) (5832*t + 1184) (by omega),
    s_val (5832*t + 1184) (729*t + 148) (by omega)]
  omega

lemma d836 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 836) < 4096*t + 836 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 836) (36864*t + 7528) (by omega),
    s_val (36864*t + 7528) (4608*t + 941) (by omega),
    s_val (4608*t + 941) (41472*t + 8472) (by omega),
    s_val (41472*t + 8472) (5184*t + 1059) (by omega),
    s_val (5184*t + 1059) (46656*t + 9536) (by omega),
    s_val (46656*t + 9536) (5832*t + 1192) (by omega),
    s_val (5832*t + 1192) (729*t + 149) (by omega)]
  omega

lemma d841 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 841) < 4096*t + 841 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 841) (36864*t + 7576) (by omega),
    s_val (36864*t + 7576) (4608*t + 947) (by omega),
    s_val (4608*t + 947) (41472*t + 8528) (by omega),
    s_val (41472*t + 8528) (5184*t + 1066) (by omega),
    s_val (5184*t + 1066) (46656*t + 9600) (by omega),
    s_val (46656*t + 9600) (5832*t + 1200) (by omega),
    s_val (5832*t + 1200) (729*t + 150) (by omega)]
  omega

lemma d847 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 847) < 4096*t + 847 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 847) (36864*t + 7624) (by omega),
    s_val (36864*t + 7624) (4608*t + 953) (by omega),
    s_val (4608*t + 953) (41472*t + 8584) (by omega),
    s_val (41472*t + 8584) (5184*t + 1073) (by omega),
    s_val (5184*t + 1073) (46656*t + 9664) (by omega),
    s_val (46656*t + 9664) (5832*t + 1208) (by omega),
    s_val (5832*t + 1208) (729*t + 151) (by omega)]
  omega

lemma d870 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 870) < 4096*t + 870 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 870) (36864*t + 7832) (by omega),
    s_val (36864*t + 7832) (4608*t + 979) (by omega),
    s_val (4608*t + 979) (41472*t + 8816) (by omega),
    s_val (41472*t + 8816) (5184*t + 1102) (by omega),
    s_val (5184*t + 1102) (46656*t + 9920) (by omega),
    s_val (46656*t + 9920) (5832*t + 1240) (by omega),
    s_val (5832*t + 1240) (729*t + 155) (by omega)]
  omega

lemma d875 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 875) < 4096*t + 875 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 875) (36864*t + 7880) (by omega),
    s_val (36864*t + 7880) (4608*t + 985) (by omega),
    s_val (4608*t + 985) (41472*t + 8872) (by omega),
    s_val (41472*t + 8872) (5184*t + 1109) (by omega),
    s_val (5184*t + 1109) (46656*t + 9984) (by omega),
    s_val (46656*t + 9984) (5832*t + 1248) (by omega),
    s_val (5832*t + 1248) (729*t + 156) (by omega)]
  omega

lemma d887 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 887) < 4096*t + 887 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 887) (36864*t + 7984) (by omega),
    s_val (36864*t + 7984) (4608*t + 998) (by omega),
    s_val (4608*t + 998) (41472*t + 8984) (by omega),
    s_val (41472*t + 8984) (5184*t + 1123) (by omega),
    s_val (5184*t + 1123) (46656*t + 10112) (by omega),
    s_val (46656*t + 10112) (5832*t + 1264) (by omega),
    s_val (5832*t + 1264) (729*t + 158) (by omega)]
  omega

lemma d892 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 892) < 4096*t + 892 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 892) (36864*t + 8032) (by omega),
    s_val (36864*t + 8032) (4608*t + 1004) (by omega),
    s_val (4608*t + 1004) (41472*t + 9040) (by omega),
    s_val (41472*t + 9040) (5184*t + 1130) (by omega),
    s_val (5184*t + 1130) (46656*t + 10176) (by omega),
    s_val (46656*t + 10176) (5832*t + 1272) (by omega),
    s_val (5832*t + 1272) (729*t + 159) (by omega)]
  omega

lemma d897 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 897) < 4096*t + 897 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 897) (36864*t + 8080) (by omega),
    s_val (36864*t + 8080) (4608*t + 1010) (by omega),
    s_val (4608*t + 1010) (41472*t + 9096) (by omega),
    s_val (41472*t + 9096) (5184*t + 1137) (by omega),
    s_val (5184*t + 1137) (46656*t + 10240) (by omega),
    s_val (46656*t + 10240) (5832*t + 1280) (by omega),
    s_val (5832*t + 1280) (729*t + 160) (by omega)]
  omega

lemma d915 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 915) < 4096*t + 915 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 915) (36864*t + 8240) (by omega),
    s_val (36864*t + 8240) (4608*t + 1030) (by omega),
    s_val (4608*t + 1030) (41472*t + 9272) (by omega),
    s_val (41472*t + 9272) (5184*t + 1159) (by omega),
    s_val (5184*t + 1159) (46656*t + 10432) (by omega),
    s_val (46656*t + 10432) (5832*t + 1304) (by omega),
    s_val (5832*t + 1304) (729*t + 163) (by omega)]
  omega

lemma d926 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 926) < 4096*t + 926 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 926) (36864*t + 8336) (by omega),
    s_val (36864*t + 8336) (4608*t + 1042) (by omega),
    s_val (4608*t + 1042) (41472*t + 9384) (by omega),
    s_val (41472*t + 9384) (5184*t + 1173) (by omega),
    s_val (5184*t + 1173) (46656*t + 10560) (by omega),
    s_val (46656*t + 10560) (5832*t + 1320) (by omega),
    s_val (5832*t + 1320) (729*t + 165) (by omega)]
  omega

lemma d937 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 937) < 4096*t + 937 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 937) (36864*t + 8440) (by omega),
    s_val (36864*t + 8440) (4608*t + 1055) (by omega),
    s_val (4608*t + 1055) (41472*t + 9496) (by omega),
    s_val (41472*t + 9496) (5184*t + 1187) (by omega),
    s_val (5184*t + 1187) (46656*t + 10688) (by omega),
    s_val (46656*t + 10688) (5832*t + 1336) (by omega),
    s_val (5832*t + 1336) (729*t + 167) (by omega)]
  omega

lemma d943 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 943) < 4096*t + 943 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 943) (36864*t + 8488) (by omega),
    s_val (36864*t + 8488) (4608*t + 1061) (by omega),
    s_val (4608*t + 1061) (41472*t + 9552) (by omega),
    s_val (41472*t + 9552) (5184*t + 1194) (by omega),
    s_val (5184*t + 1194) (46656*t + 10752) (by omega),
    s_val (46656*t + 10752) (5832*t + 1344) (by omega),
    s_val (5832*t + 1344) (729*t + 168) (by omega)]
  omega

lemma d948 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 948) < 4096*t + 948 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 948) (36864*t + 8536) (by omega),
    s_val (36864*t + 8536) (4608*t + 1067) (by omega),
    s_val (4608*t + 1067) (41472*t + 9608) (by omega),
    s_val (41472*t + 9608) (5184*t + 1201) (by omega),
    s_val (5184*t + 1201) (46656*t + 10816) (by omega),
    s_val (46656*t + 10816) (5832*t + 1352) (by omega),
    s_val (5832*t + 1352) (729*t + 169) (by omega)]
  omega

lemma d966 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 966) < 4096*t + 966 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 966) (36864*t + 8696) (by omega),
    s_val (36864*t + 8696) (4608*t + 1087) (by omega),
    s_val (4608*t + 1087) (41472*t + 9784) (by omega),
    s_val (41472*t + 9784) (5184*t + 1223) (by omega),
    s_val (5184*t + 1223) (46656*t + 11008) (by omega),
    s_val (46656*t + 11008) (5832*t + 1376) (by omega),
    s_val (5832*t + 1376) (729*t + 172) (by omega)]
  omega

lemma d971 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 971) < 4096*t + 971 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 971) (36864*t + 8744) (by omega),
    s_val (36864*t + 8744) (4608*t + 1093) (by omega),
    s_val (4608*t + 1093) (41472*t + 9840) (by omega),
    s_val (41472*t + 9840) (5184*t + 1230) (by omega),
    s_val (5184*t + 1230) (46656*t + 11072) (by omega),
    s_val (46656*t + 11072) (5832*t + 1384) (by omega),
    s_val (5832*t + 1384) (729*t + 173) (by omega)]
  omega

lemma d982 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 982) < 4096*t + 982 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 982) (36864*t + 8840) (by omega),
    s_val (36864*t + 8840) (4608*t + 1105) (by omega),
    s_val (4608*t + 1105) (41472*t + 9952) (by omega),
    s_val (41472*t + 9952) (5184*t + 1244) (by omega),
    s_val (5184*t + 1244) (46656*t + 11200) (by omega),
    s_val (46656*t + 11200) (5832*t + 1400) (by omega),
    s_val (5832*t + 1400) (729*t + 175) (by omega)]
  omega

lemma d993 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 993) < 4096*t + 993 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 993) (36864*t + 8944) (by omega),
    s_val (36864*t + 8944) (4608*t + 1118) (by omega),
    s_val (4608*t + 1118) (41472*t + 10064) (by omega),
    s_val (41472*t + 10064) (5184*t + 1258) (by omega),
    s_val (5184*t + 1258) (46656*t + 11328) (by omega),
    s_val (46656*t + 11328) (5832*t + 1416) (by omega),
    s_val (5832*t + 1416) (729*t + 177) (by omega)]
  omega

lemma d999 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 999) < 4096*t + 999 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 999) (36864*t + 8992) (by omega),
    s_val (36864*t + 8992) (4608*t + 1124) (by omega),
    s_val (4608*t + 1124) (41472*t + 10120) (by omega),
    s_val (41472*t + 10120) (5184*t + 1265) (by omega),
    s_val (5184*t + 1265) (46656*t + 11392) (by omega),
    s_val (46656*t + 11392) (5832*t + 1424) (by omega),
    s_val (5832*t + 1424) (729*t + 178) (by omega)]
  omega

lemma d1022 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1022) < 4096*t + 1022 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1022) (36864*t + 9200) (by omega),
    s_val (36864*t + 9200) (4608*t + 1150) (by omega),
    s_val (4608*t + 1150) (41472*t + 10352) (by omega),
    s_val (41472*t + 10352) (5184*t + 1294) (by omega),
    s_val (5184*t + 1294) (46656*t + 11648) (by omega),
    s_val (46656*t + 11648) (5832*t + 1456) (by omega),
    s_val (5832*t + 1456) (729*t + 182) (by omega)]
  omega

lemma d1027 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1027) < 4096*t + 1027 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1027) (36864*t + 9248) (by omega),
    s_val (36864*t + 9248) (4608*t + 1156) (by omega),
    s_val (4608*t + 1156) (41472*t + 10408) (by omega),
    s_val (41472*t + 10408) (5184*t + 1301) (by omega),
    s_val (5184*t + 1301) (46656*t + 11712) (by omega),
    s_val (46656*t + 11712) (5832*t + 1464) (by omega),
    s_val (5832*t + 1464) (729*t + 183) (by omega)]
  omega

lemma d1044 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1044) < 4096*t + 1044 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1044) (36864*t + 9400) (by omega),
    s_val (36864*t + 9400) (4608*t + 1175) (by omega),
    s_val (4608*t + 1175) (41472*t + 10576) (by omega),
    s_val (41472*t + 10576) (5184*t + 1322) (by omega),
    s_val (5184*t + 1322) (46656*t + 11904) (by omega),
    s_val (46656*t + 11904) (5832*t + 1488) (by omega),
    s_val (5832*t + 1488) (729*t + 186) (by omega)]
  omega

lemma d1049 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1049) < 4096*t + 1049 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1049) (36864*t + 9448) (by omega),
    s_val (36864*t + 9448) (4608*t + 1181) (by omega),
    s_val (4608*t + 1181) (41472*t + 10632) (by omega),
    s_val (41472*t + 10632) (5184*t + 1329) (by omega),
    s_val (5184*t + 1329) (46656*t + 11968) (by omega),
    s_val (46656*t + 11968) (5832*t + 1496) (by omega),
    s_val (5832*t + 1496) (729*t + 187) (by omega)]
  omega

lemma d1078 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1078) < 4096*t + 1078 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1078) (36864*t + 9704) (by omega),
    s_val (36864*t + 9704) (4608*t + 1213) (by omega),
    s_val (4608*t + 1213) (41472*t + 10920) (by omega),
    s_val (41472*t + 10920) (5184*t + 1365) (by omega),
    s_val (5184*t + 1365) (46656*t + 12288) (by omega),
    s_val (46656*t + 12288) (5832*t + 1536) (by omega),
    s_val (5832*t + 1536) (729*t + 192) (by omega)]
  omega

lemma d1083 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1083) < 4096*t + 1083 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1083) (36864*t + 9752) (by omega),
    s_val (36864*t + 9752) (4608*t + 1219) (by omega),
    s_val (4608*t + 1219) (41472*t + 10976) (by omega),
    s_val (41472*t + 10976) (5184*t + 1372) (by omega),
    s_val (5184*t + 1372) (46656*t + 12352) (by omega),
    s_val (46656*t + 12352) (5832*t + 1544) (by omega),
    s_val (5832*t + 1544) (729*t + 193) (by omega)]
  omega

lemma d1100 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1100) < 4096*t + 1100 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1100) (36864*t + 9904) (by omega),
    s_val (36864*t + 9904) (4608*t + 1238) (by omega),
    s_val (4608*t + 1238) (41472*t + 11144) (by omega),
    s_val (41472*t + 11144) (5184*t + 1393) (by omega),
    s_val (5184*t + 1393) (46656*t + 12544) (by omega),
    s_val (46656*t + 12544) (5832*t + 1568) (by omega),
    s_val (5832*t + 1568) (729*t + 196) (by omega)]
  omega

lemma d1117 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1117) < 4096*t + 1117 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1117) (36864*t + 10056) (by omega),
    s_val (36864*t + 10056) (4608*t + 1257) (by omega),
    s_val (4608*t + 1257) (41472*t + 11320) (by omega),
    s_val (41472*t + 11320) (5184*t + 1415) (by omega),
    s_val (5184*t + 1415) (46656*t + 12736) (by omega),
    s_val (46656*t + 12736) (5832*t + 1592) (by omega),
    s_val (5832*t + 1592) (729*t + 199) (by omega)]
  omega

lemma d1134 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1134) < 4096*t + 1134 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1134) (36864*t + 10208) (by omega),
    s_val (36864*t + 10208) (4608*t + 1276) (by omega),
    s_val (4608*t + 1276) (41472*t + 11488) (by omega),
    s_val (41472*t + 11488) (5184*t + 1436) (by omega),
    s_val (5184*t + 1436) (46656*t + 12928) (by omega),
    s_val (46656*t + 12928) (5832*t + 1616) (by omega),
    s_val (5832*t + 1616) (729*t + 202) (by omega)]
  omega

lemma d1139 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1139) < 4096*t + 1139 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1139) (36864*t + 10256) (by omega),
    s_val (36864*t + 10256) (4608*t + 1282) (by omega),
    s_val (4608*t + 1282) (41472*t + 11544) (by omega),
    s_val (41472*t + 11544) (5184*t + 1443) (by omega),
    s_val (5184*t + 1443) (46656*t + 12992) (by omega),
    s_val (46656*t + 12992) (5832*t + 1624) (by omega),
    s_val (5832*t + 1624) (729*t + 203) (by omega)]
  omega

lemma d1151 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1151) < 4096*t + 1151 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1151) (36864*t + 10360) (by omega),
    s_val (36864*t + 10360) (4608*t + 1295) (by omega),
    s_val (4608*t + 1295) (41472*t + 11656) (by omega),
    s_val (41472*t + 11656) (5184*t + 1457) (by omega),
    s_val (5184*t + 1457) (46656*t + 13120) (by omega),
    s_val (46656*t + 13120) (5832*t + 1640) (by omega),
    s_val (5832*t + 1640) (729*t + 205) (by omega)]
  omega

lemma d1179 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1179) < 4096*t + 1179 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1179) (36864*t + 10616) (by omega),
    s_val (36864*t + 10616) (4608*t + 1327) (by omega),
    s_val (4608*t + 1327) (41472*t + 11944) (by omega),
    s_val (41472*t + 11944) (5184*t + 1493) (by omega),
    s_val (5184*t + 1493) (46656*t + 13440) (by omega),
    s_val (46656*t + 13440) (5832*t + 1680) (by omega),
    s_val (5832*t + 1680) (729*t + 210) (by omega)]
  omega

lemma d1190 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1190) < 4096*t + 1190 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1190) (36864*t + 10712) (by omega),
    s_val (36864*t + 10712) (4608*t + 1339) (by omega),
    s_val (4608*t + 1339) (41472*t + 12056) (by omega),
    s_val (41472*t + 12056) (5184*t + 1507) (by omega),
    s_val (5184*t + 1507) (46656*t + 13568) (by omega),
    s_val (46656*t + 13568) (5832*t + 1696) (by omega),
    s_val (5832*t + 1696) (729*t + 212) (by omega)]
  omega

lemma d1195 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1195) < 4096*t + 1195 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1195) (36864*t + 10760) (by omega),
    s_val (36864*t + 10760) (4608*t + 1345) (by omega),
    s_val (4608*t + 1345) (41472*t + 12112) (by omega),
    s_val (41472*t + 12112) (5184*t + 1514) (by omega),
    s_val (5184*t + 1514) (46656*t + 13632) (by omega),
    s_val (46656*t + 13632) (5832*t + 1704) (by omega),
    s_val (5832*t + 1704) (729*t + 213) (by omega)]
  omega

lemma d1218 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1218) < 4096*t + 1218 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1218) (36864*t + 10968) (by omega),
    s_val (36864*t + 10968) (4608*t + 1371) (by omega),
    s_val (4608*t + 1371) (41472*t + 12344) (by omega),
    s_val (41472*t + 12344) (5184*t + 1543) (by omega),
    s_val (5184*t + 1543) (46656*t + 13888) (by omega),
    s_val (46656*t + 13888) (5832*t + 1736) (by omega),
    s_val (5832*t + 1736) (729*t + 217) (by omega)]
  omega

lemma d1235 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1235) < 4096*t + 1235 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1235) (36864*t + 11120) (by omega),
    s_val (36864*t + 11120) (4608*t + 1390) (by omega),
    s_val (4608*t + 1390) (41472*t + 12512) (by omega),
    s_val (41472*t + 12512) (5184*t + 1564) (by omega),
    s_val (5184*t + 1564) (46656*t + 14080) (by omega),
    s_val (46656*t + 14080) (5832*t + 1760) (by omega),
    s_val (5832*t + 1760) (729*t + 220) (by omega)]
  omega

lemma d1246 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1246) < 4096*t + 1246 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1246) (36864*t + 11216) (by omega),
    s_val (36864*t + 11216) (4608*t + 1402) (by omega),
    s_val (4608*t + 1402) (41472*t + 12624) (by omega),
    s_val (41472*t + 12624) (5184*t + 1578) (by omega),
    s_val (5184*t + 1578) (46656*t + 14208) (by omega),
    s_val (46656*t + 14208) (5832*t + 1776) (by omega),
    s_val (5832*t + 1776) (729*t + 222) (by omega)]
  omega

lemma d1269 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1269) < 4096*t + 1269 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1269) (36864*t + 11424) (by omega),
    s_val (36864*t + 11424) (4608*t + 1428) (by omega),
    s_val (4608*t + 1428) (41472*t + 12856) (by omega),
    s_val (41472*t + 12856) (5184*t + 1607) (by omega),
    s_val (5184*t + 1607) (46656*t + 14464) (by omega),
    s_val (46656*t + 14464) (5832*t + 1808) (by omega),
    s_val (5832*t + 1808) (729*t + 226) (by omega)]
  omega

lemma d1274 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1274) < 4096*t + 1274 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1274) (36864*t + 11472) (by omega),
    s_val (36864*t + 11472) (4608*t + 1434) (by omega),
    s_val (4608*t + 1434) (41472*t + 12912) (by omega),
    s_val (41472*t + 12912) (5184*t + 1614) (by omega),
    s_val (5184*t + 1614) (46656*t + 14528) (by omega),
    s_val (46656*t + 14528) (5832*t + 1816) (by omega),
    s_val (5832*t + 1816) (729*t + 227) (by omega)]
  omega

lemma d1286 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1286) < 4096*t + 1286 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1286) (36864*t + 11576) (by omega),
    s_val (36864*t + 11576) (4608*t + 1447) (by omega),
    s_val (4608*t + 1447) (41472*t + 13024) (by omega),
    s_val (41472*t + 13024) (5184*t + 1628) (by omega),
    s_val (5184*t + 1628) (46656*t + 14656) (by omega),
    s_val (46656*t + 14656) (5832*t + 1832) (by omega),
    s_val (5832*t + 1832) (729*t + 229) (by omega)]
  omega

lemma d1291 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1291) < 4096*t + 1291 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1291) (36864*t + 11624) (by omega),
    s_val (36864*t + 11624) (4608*t + 1453) (by omega),
    s_val (4608*t + 1453) (41472*t + 13080) (by omega),
    s_val (41472*t + 13080) (5184*t + 1635) (by omega),
    s_val (5184*t + 1635) (46656*t + 14720) (by omega),
    s_val (46656*t + 14720) (5832*t + 1840) (by omega),
    s_val (5832*t + 1840) (729*t + 230) (by omega)]
  omega

lemma d1302 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1302) < 4096*t + 1302 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1302) (36864*t + 11720) (by omega),
    s_val (36864*t + 11720) (4608*t + 1465) (by omega),
    s_val (4608*t + 1465) (41472*t + 13192) (by omega),
    s_val (41472*t + 13192) (5184*t + 1649) (by omega),
    s_val (5184*t + 1649) (46656*t + 14848) (by omega),
    s_val (46656*t + 14848) (5832*t + 1856) (by omega),
    s_val (5832*t + 1856) (729*t + 232) (by omega)]
  omega

lemma d1325 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1325) < 4096*t + 1325 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1325) (36864*t + 11928) (by omega),
    s_val (36864*t + 11928) (4608*t + 1491) (by omega),
    s_val (4608*t + 1491) (41472*t + 13424) (by omega),
    s_val (41472*t + 13424) (5184*t + 1678) (by omega),
    s_val (5184*t + 1678) (46656*t + 15104) (by omega),
    s_val (46656*t + 15104) (5832*t + 1888) (by omega),
    s_val (5832*t + 1888) (729*t + 236) (by omega)]
  omega

lemma d1330 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1330) < 4096*t + 1330 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1330) (36864*t + 11976) (by omega),
    s_val (36864*t + 11976) (4608*t + 1497) (by omega),
    s_val (4608*t + 1497) (41472*t + 13480) (by omega),
    s_val (41472*t + 13480) (5184*t + 1685) (by omega),
    s_val (5184*t + 1685) (46656*t + 15168) (by omega),
    s_val (46656*t + 15168) (5832*t + 1896) (by omega),
    s_val (5832*t + 1896) (729*t + 237) (by omega)]
  omega

lemma d1342 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1342) < 4096*t + 1342 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1342) (36864*t + 12080) (by omega),
    s_val (36864*t + 12080) (4608*t + 1510) (by omega),
    s_val (4608*t + 1510) (41472*t + 13592) (by omega),
    s_val (41472*t + 13592) (5184*t + 1699) (by omega),
    s_val (5184*t + 1699) (46656*t + 15296) (by omega),
    s_val (46656*t + 15296) (5832*t + 1912) (by omega),
    s_val (5832*t + 1912) (729*t + 239) (by omega)]
  omega

lemma d1347 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1347) < 4096*t + 1347 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1347) (36864*t + 12128) (by omega),
    s_val (36864*t + 12128) (4608*t + 1516) (by omega),
    s_val (4608*t + 1516) (41472*t + 13648) (by omega),
    s_val (41472*t + 13648) (5184*t + 1706) (by omega),
    s_val (5184*t + 1706) (46656*t + 15360) (by omega),
    s_val (46656*t + 15360) (5832*t + 1920) (by omega),
    s_val (5832*t + 1920) (729*t + 240) (by omega)]
  omega

lemma d1370 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1370) < 4096*t + 1370 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1370) (36864*t + 12336) (by omega),
    s_val (36864*t + 12336) (4608*t + 1542) (by omega),
    s_val (4608*t + 1542) (41472*t + 13880) (by omega),
    s_val (41472*t + 13880) (5184*t + 1735) (by omega),
    s_val (5184*t + 1735) (46656*t + 15616) (by omega),
    s_val (46656*t + 15616) (5832*t + 1952) (by omega),
    s_val (5832*t + 1952) (729*t + 244) (by omega)]
  omega

lemma d1381 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1381) < 4096*t + 1381 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1381) (36864*t + 12432) (by omega),
    s_val (36864*t + 12432) (4608*t + 1554) (by omega),
    s_val (4608*t + 1554) (41472*t + 13992) (by omega),
    s_val (41472*t + 13992) (5184*t + 1749) (by omega),
    s_val (5184*t + 1749) (46656*t + 15744) (by omega),
    s_val (46656*t + 15744) (5832*t + 1968) (by omega),
    s_val (5832*t + 1968) (729*t + 246) (by omega)]
  omega

lemma d1398 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1398) < 4096*t + 1398 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1398) (36864*t + 12584) (by omega),
    s_val (36864*t + 12584) (4608*t + 1573) (by omega),
    s_val (4608*t + 1573) (41472*t + 14160) (by omega),
    s_val (41472*t + 14160) (5184*t + 1770) (by omega),
    s_val (5184*t + 1770) (46656*t + 15936) (by omega),
    s_val (46656*t + 15936) (5832*t + 1992) (by omega),
    s_val (5832*t + 1992) (729*t + 249) (by omega)]
  omega

lemma d1403 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1403) < 4096*t + 1403 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1403) (36864*t + 12632) (by omega),
    s_val (36864*t + 12632) (4608*t + 1579) (by omega),
    s_val (4608*t + 1579) (41472*t + 14216) (by omega),
    s_val (41472*t + 14216) (5184*t + 1777) (by omega),
    s_val (5184*t + 1777) (46656*t + 16000) (by omega),
    s_val (46656*t + 16000) (5832*t + 2000) (by omega),
    s_val (5832*t + 2000) (729*t + 250) (by omega)]
  omega

lemma d1421 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1421) < 4096*t + 1421 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1421) (36864*t + 12792) (by omega),
    s_val (36864*t + 12792) (4608*t + 1599) (by omega),
    s_val (4608*t + 1599) (41472*t + 14392) (by omega),
    s_val (41472*t + 14392) (5184*t + 1799) (by omega),
    s_val (5184*t + 1799) (46656*t + 16192) (by omega),
    s_val (46656*t + 16192) (5832*t + 2024) (by omega),
    s_val (5832*t + 2024) (729*t + 253) (by omega)]
  omega

lemma d1426 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1426) < 4096*t + 1426 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1426) (36864*t + 12840) (by omega),
    s_val (36864*t + 12840) (4608*t + 1605) (by omega),
    s_val (4608*t + 1605) (41472*t + 14448) (by omega),
    s_val (41472*t + 14448) (5184*t + 1806) (by omega),
    s_val (5184*t + 1806) (46656*t + 16256) (by omega),
    s_val (46656*t + 16256) (5832*t + 2032) (by omega),
    s_val (5832*t + 2032) (729*t + 254) (by omega)]
  omega

lemma d1437 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1437) < 4096*t + 1437 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1437) (36864*t + 12936) (by omega),
    s_val (36864*t + 12936) (4608*t + 1617) (by omega),
    s_val (4608*t + 1617) (41472*t + 14560) (by omega),
    s_val (41472*t + 14560) (5184*t + 1820) (by omega),
    s_val (5184*t + 1820) (46656*t + 16384) (by omega),
    s_val (46656*t + 16384) (5832*t + 2048) (by omega),
    s_val (5832*t + 2048) (729*t + 256) (by omega)]
  omega

lemma d1454 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1454) < 4096*t + 1454 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1454) (36864*t + 13088) (by omega),
    s_val (36864*t + 13088) (4608*t + 1636) (by omega),
    s_val (4608*t + 1636) (41472*t + 14728) (by omega),
    s_val (41472*t + 14728) (5184*t + 1841) (by omega),
    s_val (5184*t + 1841) (46656*t + 16576) (by omega),
    s_val (46656*t + 16576) (5832*t + 2072) (by omega),
    s_val (5832*t + 2072) (729*t + 259) (by omega)]
  omega

lemma d1477 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1477) < 4096*t + 1477 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1477) (36864*t + 13296) (by omega),
    s_val (36864*t + 13296) (4608*t + 1662) (by omega),
    s_val (4608*t + 1662) (41472*t + 14960) (by omega),
    s_val (41472*t + 14960) (5184*t + 1870) (by omega),
    s_val (5184*t + 1870) (46656*t + 16832) (by omega),
    s_val (46656*t + 16832) (5832*t + 2104) (by omega),
    s_val (5832*t + 2104) (729*t + 263) (by omega)]
  omega

lemma d1482 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1482) < 4096*t + 1482 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1482) (36864*t + 13344) (by omega),
    s_val (36864*t + 13344) (4608*t + 1668) (by omega),
    s_val (4608*t + 1668) (41472*t + 15016) (by omega),
    s_val (41472*t + 15016) (5184*t + 1877) (by omega),
    s_val (5184*t + 1877) (46656*t + 16896) (by omega),
    s_val (46656*t + 16896) (5832*t + 2112) (by omega),
    s_val (5832*t + 2112) (729*t + 264) (by omega)]
  omega

lemma d1499 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1499) < 4096*t + 1499 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1499) (36864*t + 13496) (by omega),
    s_val (36864*t + 13496) (4608*t + 1687) (by omega),
    s_val (4608*t + 1687) (41472*t + 15184) (by omega),
    s_val (41472*t + 15184) (5184*t + 1898) (by omega),
    s_val (5184*t + 1898) (46656*t + 17088) (by omega),
    s_val (46656*t + 17088) (5832*t + 2136) (by omega),
    s_val (5832*t + 2136) (729*t + 267) (by omega)]
  omega

lemma d1533 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1533) < 4096*t + 1533 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1533) (36864*t + 13800) (by omega),
    s_val (36864*t + 13800) (4608*t + 1725) (by omega),
    s_val (4608*t + 1725) (41472*t + 15528) (by omega),
    s_val (41472*t + 15528) (5184*t + 1941) (by omega),
    s_val (5184*t + 1941) (46656*t + 17472) (by omega),
    s_val (46656*t + 17472) (5832*t + 2184) (by omega),
    s_val (5832*t + 2184) (729*t + 273) (by omega)]
  omega

lemma d1538 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1538) < 4096*t + 1538 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1538) (36864*t + 13848) (by omega),
    s_val (36864*t + 13848) (4608*t + 1731) (by omega),
    s_val (4608*t + 1731) (41472*t + 15584) (by omega),
    s_val (41472*t + 15584) (5184*t + 1948) (by omega),
    s_val (5184*t + 1948) (46656*t + 17536) (by omega),
    s_val (46656*t + 17536) (5832*t + 2192) (by omega),
    s_val (5832*t + 2192) (729*t + 274) (by omega)]
  omega

lemma d1555 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1555) < 4096*t + 1555 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1555) (36864*t + 14000) (by omega),
    s_val (36864*t + 14000) (4608*t + 1750) (by omega),
    s_val (4608*t + 1750) (41472*t + 15752) (by omega),
    s_val (41472*t + 15752) (5184*t + 1969) (by omega),
    s_val (5184*t + 1969) (46656*t + 17728) (by omega),
    s_val (46656*t + 17728) (5832*t + 2216) (by omega),
    s_val (5832*t + 2216) (729*t + 277) (by omega)]
  omega

lemma d1572 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1572) < 4096*t + 1572 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1572) (36864*t + 14152) (by omega),
    s_val (36864*t + 14152) (4608*t + 1769) (by omega),
    s_val (4608*t + 1769) (41472*t + 15928) (by omega),
    s_val (41472*t + 15928) (5184*t + 1991) (by omega),
    s_val (5184*t + 1991) (46656*t + 17920) (by omega),
    s_val (46656*t + 17920) (5832*t + 2240) (by omega),
    s_val (5832*t + 2240) (729*t + 280) (by omega)]
  omega

lemma d1589 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1589) < 4096*t + 1589 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1589) (36864*t + 14304) (by omega),
    s_val (36864*t + 14304) (4608*t + 1788) (by omega),
    s_val (4608*t + 1788) (41472*t + 16096) (by omega),
    s_val (41472*t + 16096) (5184*t + 2012) (by omega),
    s_val (5184*t + 2012) (46656*t + 18112) (by omega),
    s_val (46656*t + 18112) (5832*t + 2264) (by omega),
    s_val (5832*t + 2264) (729*t + 283) (by omega)]
  omega

lemma d1594 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1594) < 4096*t + 1594 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1594) (36864*t + 14352) (by omega),
    s_val (36864*t + 14352) (4608*t + 1794) (by omega),
    s_val (4608*t + 1794) (41472*t + 16152) (by omega),
    s_val (41472*t + 16152) (5184*t + 2019) (by omega),
    s_val (5184*t + 2019) (46656*t + 18176) (by omega),
    s_val (46656*t + 18176) (5832*t + 2272) (by omega),
    s_val (5832*t + 2272) (729*t + 284) (by omega)]
  omega

lemma d1606 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1606) < 4096*t + 1606 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1606) (36864*t + 14456) (by omega),
    s_val (36864*t + 14456) (4608*t + 1807) (by omega),
    s_val (4608*t + 1807) (41472*t + 16264) (by omega),
    s_val (41472*t + 16264) (5184*t + 2033) (by omega),
    s_val (5184*t + 2033) (46656*t + 18304) (by omega),
    s_val (46656*t + 18304) (5832*t + 2288) (by omega),
    s_val (5832*t + 2288) (729*t + 286) (by omega)]
  omega

lemma d1623 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1623) < 4096*t + 1623 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1623) (36864*t + 14608) (by omega),
    s_val (36864*t + 14608) (4608*t + 1826) (by omega),
    s_val (4608*t + 1826) (41472*t + 16440) (by omega),
    s_val (41472*t + 16440) (5184*t + 2055) (by omega),
    s_val (5184*t + 2055) (46656*t + 18496) (by omega),
    s_val (46656*t + 18496) (5832*t + 2312) (by omega),
    s_val (5832*t + 2312) (729*t + 289) (by omega)]
  omega

lemma d1634 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1634) < 4096*t + 1634 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1634) (36864*t + 14712) (by omega),
    s_val (36864*t + 14712) (4608*t + 1839) (by omega),
    s_val (4608*t + 1839) (41472*t + 16552) (by omega),
    s_val (41472*t + 16552) (5184*t + 2069) (by omega),
    s_val (5184*t + 2069) (46656*t + 18624) (by omega),
    s_val (46656*t + 18624) (5832*t + 2328) (by omega),
    s_val (5832*t + 2328) (729*t + 291) (by omega)]
  omega

lemma d1645 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1645) < 4096*t + 1645 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1645) (36864*t + 14808) (by omega),
    s_val (36864*t + 14808) (4608*t + 1851) (by omega),
    s_val (4608*t + 1851) (41472*t + 16664) (by omega),
    s_val (41472*t + 16664) (5184*t + 2083) (by omega),
    s_val (5184*t + 2083) (46656*t + 18752) (by omega),
    s_val (46656*t + 18752) (5832*t + 2344) (by omega),
    s_val (5832*t + 2344) (729*t + 293) (by omega)]
  omega

lemma d1650 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1650) < 4096*t + 1650 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1650) (36864*t + 14856) (by omega),
    s_val (36864*t + 14856) (4608*t + 1857) (by omega),
    s_val (4608*t + 1857) (41472*t + 16720) (by omega),
    s_val (41472*t + 16720) (5184*t + 2090) (by omega),
    s_val (5184*t + 2090) (46656*t + 18816) (by omega),
    s_val (46656*t + 18816) (5832*t + 2352) (by omega),
    s_val (5832*t + 2352) (729*t + 294) (by omega)]
  omega

lemma d1673 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1673) < 4096*t + 1673 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1673) (36864*t + 15064) (by omega),
    s_val (36864*t + 15064) (4608*t + 1883) (by omega),
    s_val (4608*t + 1883) (41472*t + 16952) (by omega),
    s_val (41472*t + 16952) (5184*t + 2119) (by omega),
    s_val (5184*t + 2119) (46656*t + 19072) (by omega),
    s_val (46656*t + 19072) (5832*t + 2384) (by omega),
    s_val (5832*t + 2384) (729*t + 298) (by omega)]
  omega

lemma d1679 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1679) < 4096*t + 1679 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1679) (36864*t + 15112) (by omega),
    s_val (36864*t + 15112) (4608*t + 1889) (by omega),
    s_val (4608*t + 1889) (41472*t + 17008) (by omega),
    s_val (41472*t + 17008) (5184*t + 2126) (by omega),
    s_val (5184*t + 2126) (46656*t + 19136) (by omega),
    s_val (46656*t + 19136) (5832*t + 2392) (by omega),
    s_val (5832*t + 2392) (729*t + 299) (by omega)]
  omega

lemma d1690 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1690) < 4096*t + 1690 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1690) (36864*t + 15216) (by omega),
    s_val (36864*t + 15216) (4608*t + 1902) (by omega),
    s_val (4608*t + 1902) (41472*t + 17120) (by omega),
    s_val (41472*t + 17120) (5184*t + 2140) (by omega),
    s_val (5184*t + 2140) (46656*t + 19264) (by omega),
    s_val (46656*t + 19264) (5832*t + 2408) (by omega),
    s_val (5832*t + 2408) (729*t + 301) (by omega)]
  omega

lemma d1701 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1701) < 4096*t + 1701 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1701) (36864*t + 15312) (by omega),
    s_val (36864*t + 15312) (4608*t + 1914) (by omega),
    s_val (4608*t + 1914) (41472*t + 17232) (by omega),
    s_val (41472*t + 17232) (5184*t + 2154) (by omega),
    s_val (5184*t + 2154) (46656*t + 19392) (by omega),
    s_val (46656*t + 19392) (5832*t + 2424) (by omega),
    s_val (5832*t + 2424) (729*t + 303) (by omega)]
  omega

lemma d1724 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1724) < 4096*t + 1724 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1724) (36864*t + 15520) (by omega),
    s_val (36864*t + 15520) (4608*t + 1940) (by omega),
    s_val (4608*t + 1940) (41472*t + 17464) (by omega),
    s_val (41472*t + 17464) (5184*t + 2183) (by omega),
    s_val (5184*t + 2183) (46656*t + 19648) (by omega),
    s_val (46656*t + 19648) (5832*t + 2456) (by omega),
    s_val (5832*t + 2456) (729*t + 307) (by omega)]
  omega

lemma d1729 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1729) < 4096*t + 1729 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1729) (36864*t + 15568) (by omega),
    s_val (36864*t + 15568) (4608*t + 1946) (by omega),
    s_val (4608*t + 1946) (41472*t + 17520) (by omega),
    s_val (41472*t + 17520) (5184*t + 2190) (by omega),
    s_val (5184*t + 2190) (46656*t + 19712) (by omega),
    s_val (46656*t + 19712) (5832*t + 2464) (by omega),
    s_val (5832*t + 2464) (729*t + 308) (by omega)]
  omega

lemma d1741 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1741) < 4096*t + 1741 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1741) (36864*t + 15672) (by omega),
    s_val (36864*t + 15672) (4608*t + 1959) (by omega),
    s_val (4608*t + 1959) (41472*t + 17632) (by omega),
    s_val (41472*t + 17632) (5184*t + 2204) (by omega),
    s_val (5184*t + 2204) (46656*t + 19840) (by omega),
    s_val (46656*t + 19840) (5832*t + 2480) (by omega),
    s_val (5832*t + 2480) (729*t + 310) (by omega)]
  omega

lemma d1746 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1746) < 4096*t + 1746 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1746) (36864*t + 15720) (by omega),
    s_val (36864*t + 15720) (4608*t + 1965) (by omega),
    s_val (4608*t + 1965) (41472*t + 17688) (by omega),
    s_val (41472*t + 17688) (5184*t + 2211) (by omega),
    s_val (5184*t + 2211) (46656*t + 19904) (by omega),
    s_val (46656*t + 19904) (5832*t + 2488) (by omega),
    s_val (5832*t + 2488) (729*t + 311) (by omega)]
  omega

lemma d1757 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1757) < 4096*t + 1757 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1757) (36864*t + 15816) (by omega),
    s_val (36864*t + 15816) (4608*t + 1977) (by omega),
    s_val (4608*t + 1977) (41472*t + 17800) (by omega),
    s_val (41472*t + 17800) (5184*t + 2225) (by omega),
    s_val (5184*t + 2225) (46656*t + 20032) (by omega),
    s_val (46656*t + 20032) (5832*t + 2504) (by omega),
    s_val (5832*t + 2504) (729*t + 313) (by omega)]
  omega

lemma d1775 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1775) < 4096*t + 1775 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1775) (36864*t + 15976) (by omega),
    s_val (36864*t + 15976) (4608*t + 1997) (by omega),
    s_val (4608*t + 1997) (41472*t + 17976) (by omega),
    s_val (41472*t + 17976) (5184*t + 2247) (by omega),
    s_val (5184*t + 2247) (46656*t + 20224) (by omega),
    s_val (46656*t + 20224) (5832*t + 2528) (by omega),
    s_val (5832*t + 2528) (729*t + 316) (by omega)]
  omega

lemma d1780 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1780) < 4096*t + 1780 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1780) (36864*t + 16024) (by omega),
    s_val (36864*t + 16024) (4608*t + 2003) (by omega),
    s_val (4608*t + 2003) (41472*t + 18032) (by omega),
    s_val (41472*t + 18032) (5184*t + 2254) (by omega),
    s_val (5184*t + 2254) (46656*t + 20288) (by omega),
    s_val (46656*t + 20288) (5832*t + 2536) (by omega),
    s_val (5832*t + 2536) (729*t + 317) (by omega)]
  omega

lemma d1785 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1785) < 4096*t + 1785 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1785) (36864*t + 16072) (by omega),
    s_val (36864*t + 16072) (4608*t + 2009) (by omega),
    s_val (4608*t + 2009) (41472*t + 18088) (by omega),
    s_val (41472*t + 18088) (5184*t + 2261) (by omega),
    s_val (5184*t + 2261) (46656*t + 20352) (by omega),
    s_val (46656*t + 20352) (5832*t + 2544) (by omega),
    s_val (5832*t + 2544) (729*t + 318) (by omega)]
  omega

lemma d1797 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1797) < 4096*t + 1797 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1797) (36864*t + 16176) (by omega),
    s_val (36864*t + 16176) (4608*t + 2022) (by omega),
    s_val (4608*t + 2022) (41472*t + 18200) (by omega),
    s_val (41472*t + 18200) (5184*t + 2275) (by omega),
    s_val (5184*t + 2275) (46656*t + 20480) (by omega),
    s_val (46656*t + 20480) (5832*t + 2560) (by omega),
    s_val (5832*t + 2560) (729*t + 320) (by omega)]
  omega

lemma d1802 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1802) < 4096*t + 1802 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1802) (36864*t + 16224) (by omega),
    s_val (36864*t + 16224) (4608*t + 2028) (by omega),
    s_val (4608*t + 2028) (41472*t + 18256) (by omega),
    s_val (41472*t + 18256) (5184*t + 2282) (by omega),
    s_val (5184*t + 2282) (46656*t + 20544) (by omega),
    s_val (46656*t + 20544) (5832*t + 2568) (by omega),
    s_val (5832*t + 2568) (729*t + 321) (by omega)]
  omega

lemma d1825 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1825) < 4096*t + 1825 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1825) (36864*t + 16432) (by omega),
    s_val (36864*t + 16432) (4608*t + 2054) (by omega),
    s_val (4608*t + 2054) (41472*t + 18488) (by omega),
    s_val (41472*t + 18488) (5184*t + 2311) (by omega),
    s_val (5184*t + 2311) (46656*t + 20800) (by omega),
    s_val (46656*t + 20800) (5832*t + 2600) (by omega),
    s_val (5832*t + 2600) (729*t + 325) (by omega)]
  omega

lemma d1831 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1831) < 4096*t + 1831 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1831) (36864*t + 16480) (by omega),
    s_val (36864*t + 16480) (4608*t + 2060) (by omega),
    s_val (4608*t + 2060) (41472*t + 18544) (by omega),
    s_val (41472*t + 18544) (5184*t + 2318) (by omega),
    s_val (5184*t + 2318) (46656*t + 20864) (by omega),
    s_val (46656*t + 20864) (5832*t + 2608) (by omega),
    s_val (5832*t + 2608) (729*t + 326) (by omega)]
  omega

lemma d1836 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1836) < 4096*t + 1836 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1836) (36864*t + 16528) (by omega),
    s_val (36864*t + 16528) (4608*t + 2066) (by omega),
    s_val (4608*t + 2066) (41472*t + 18600) (by omega),
    s_val (41472*t + 18600) (5184*t + 2325) (by omega),
    s_val (5184*t + 2325) (46656*t + 20928) (by omega),
    s_val (46656*t + 20928) (5832*t + 2616) (by omega),
    s_val (5832*t + 2616) (729*t + 327) (by omega)]
  omega

lemma d1853 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1853) < 4096*t + 1853 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1853) (36864*t + 16680) (by omega),
    s_val (36864*t + 16680) (4608*t + 2085) (by omega),
    s_val (4608*t + 2085) (41472*t + 18768) (by omega),
    s_val (41472*t + 18768) (5184*t + 2346) (by omega),
    s_val (5184*t + 2346) (46656*t + 21120) (by omega),
    s_val (46656*t + 21120) (5832*t + 2640) (by omega),
    s_val (5832*t + 2640) (729*t + 330) (by omega)]
  omega

lemma d1858 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1858) < 4096*t + 1858 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1858) (36864*t + 16728) (by omega),
    s_val (36864*t + 16728) (4608*t + 2091) (by omega),
    s_val (4608*t + 2091) (41472*t + 18824) (by omega),
    s_val (41472*t + 18824) (5184*t + 2353) (by omega),
    s_val (5184*t + 2353) (46656*t + 21184) (by omega),
    s_val (46656*t + 21184) (5832*t + 2648) (by omega),
    s_val (5832*t + 2648) (729*t + 331) (by omega)]
  omega

lemma d1876 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1876) < 4096*t + 1876 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1876) (36864*t + 16888) (by omega),
    s_val (36864*t + 16888) (4608*t + 2111) (by omega),
    s_val (4608*t + 2111) (41472*t + 19000) (by omega),
    s_val (41472*t + 19000) (5184*t + 2375) (by omega),
    s_val (5184*t + 2375) (46656*t + 21376) (by omega),
    s_val (46656*t + 21376) (5832*t + 2672) (by omega),
    s_val (5832*t + 2672) (729*t + 334) (by omega)]
  omega

lemma d1881 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1881) < 4096*t + 1881 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1881) (36864*t + 16936) (by omega),
    s_val (36864*t + 16936) (4608*t + 2117) (by omega),
    s_val (4608*t + 2117) (41472*t + 19056) (by omega),
    s_val (41472*t + 19056) (5184*t + 2382) (by omega),
    s_val (5184*t + 2382) (46656*t + 21440) (by omega),
    s_val (46656*t + 21440) (5832*t + 2680) (by omega),
    s_val (5832*t + 2680) (729*t + 335) (by omega)]
  omega

lemma d1887 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1887) < 4096*t + 1887 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1887) (36864*t + 16984) (by omega),
    s_val (36864*t + 16984) (4608*t + 2123) (by omega),
    s_val (4608*t + 2123) (41472*t + 19112) (by omega),
    s_val (41472*t + 19112) (5184*t + 2389) (by omega),
    s_val (5184*t + 2389) (46656*t + 21504) (by omega),
    s_val (46656*t + 21504) (5832*t + 2688) (by omega),
    s_val (5832*t + 2688) (729*t + 336) (by omega)]
  omega

lemma d1892 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1892) < 4096*t + 1892 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1892) (36864*t + 17032) (by omega),
    s_val (36864*t + 17032) (4608*t + 2129) (by omega),
    s_val (4608*t + 2129) (41472*t + 19168) (by omega),
    s_val (41472*t + 19168) (5184*t + 2396) (by omega),
    s_val (5184*t + 2396) (46656*t + 21568) (by omega),
    s_val (46656*t + 21568) (5832*t + 2696) (by omega),
    s_val (5832*t + 2696) (729*t + 337) (by omega)]
  omega

lemma d1909 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1909) < 4096*t + 1909 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1909) (36864*t + 17184) (by omega),
    s_val (36864*t + 17184) (4608*t + 2148) (by omega),
    s_val (4608*t + 2148) (41472*t + 19336) (by omega),
    s_val (41472*t + 19336) (5184*t + 2417) (by omega),
    s_val (5184*t + 2417) (46656*t + 21760) (by omega),
    s_val (46656*t + 21760) (5832*t + 2720) (by omega),
    s_val (5832*t + 2720) (729*t + 340) (by omega)]
  omega

lemma d1932 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1932) < 4096*t + 1932 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1932) (36864*t + 17392) (by omega),
    s_val (36864*t + 17392) (4608*t + 2174) (by omega),
    s_val (4608*t + 2174) (41472*t + 19568) (by omega),
    s_val (41472*t + 19568) (5184*t + 2446) (by omega),
    s_val (5184*t + 2446) (46656*t + 22016) (by omega),
    s_val (46656*t + 22016) (5832*t + 2752) (by omega),
    s_val (5832*t + 2752) (729*t + 344) (by omega)]
  omega

lemma d1937 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1937) < 4096*t + 1937 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1937) (36864*t + 17440) (by omega),
    s_val (36864*t + 17440) (4608*t + 2180) (by omega),
    s_val (4608*t + 2180) (41472*t + 19624) (by omega),
    s_val (41472*t + 19624) (5184*t + 2453) (by omega),
    s_val (5184*t + 2453) (46656*t + 22080) (by omega),
    s_val (46656*t + 22080) (5832*t + 2760) (by omega),
    s_val (5832*t + 2760) (729*t + 345) (by omega)]
  omega

lemma d1943 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1943) < 4096*t + 1943 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1943) (36864*t + 17488) (by omega),
    s_val (36864*t + 17488) (4608*t + 2186) (by omega),
    s_val (4608*t + 2186) (41472*t + 19680) (by omega),
    s_val (41472*t + 19680) (5184*t + 2460) (by omega),
    s_val (5184*t + 2460) (46656*t + 22144) (by omega),
    s_val (46656*t + 22144) (5832*t + 2768) (by omega),
    s_val (5832*t + 2768) (729*t + 346) (by omega)]
  omega

lemma d1954 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1954) < 4096*t + 1954 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1954) (36864*t + 17592) (by omega),
    s_val (36864*t + 17592) (4608*t + 2199) (by omega),
    s_val (4608*t + 2199) (41472*t + 19792) (by omega),
    s_val (41472*t + 19792) (5184*t + 2474) (by omega),
    s_val (5184*t + 2474) (46656*t + 22272) (by omega),
    s_val (46656*t + 22272) (5832*t + 2784) (by omega),
    s_val (5832*t + 2784) (729*t + 348) (by omega)]
  omega

lemma d1983 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1983) < 4096*t + 1983 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1983) (36864*t + 17848) (by omega),
    s_val (36864*t + 17848) (4608*t + 2231) (by omega),
    s_val (4608*t + 2231) (41472*t + 20080) (by omega),
    s_val (41472*t + 20080) (5184*t + 2510) (by omega),
    s_val (5184*t + 2510) (46656*t + 22592) (by omega),
    s_val (46656*t + 22592) (5832*t + 2824) (by omega),
    s_val (5832*t + 2824) (729*t + 353) (by omega)]
  omega

lemma d1988 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1988) < 4096*t + 1988 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1988) (36864*t + 17896) (by omega),
    s_val (36864*t + 17896) (4608*t + 2237) (by omega),
    s_val (4608*t + 2237) (41472*t + 20136) (by omega),
    s_val (41472*t + 20136) (5184*t + 2517) (by omega),
    s_val (5184*t + 2517) (46656*t + 22656) (by omega),
    s_val (46656*t + 22656) (5832*t + 2832) (by omega),
    s_val (5832*t + 2832) (729*t + 354) (by omega)]
  omega

lemma d1993 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1993) < 4096*t + 1993 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1993) (36864*t + 17944) (by omega),
    s_val (36864*t + 17944) (4608*t + 2243) (by omega),
    s_val (4608*t + 2243) (41472*t + 20192) (by omega),
    s_val (41472*t + 20192) (5184*t + 2524) (by omega),
    s_val (5184*t + 2524) (46656*t + 22720) (by omega),
    s_val (46656*t + 22720) (5832*t + 2840) (by omega),
    s_val (5832*t + 2840) (729*t + 355) (by omega)]
  omega

lemma d1999 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 1999) < 4096*t + 1999 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 1999) (36864*t + 17992) (by omega),
    s_val (36864*t + 17992) (4608*t + 2249) (by omega),
    s_val (4608*t + 2249) (41472*t + 20248) (by omega),
    s_val (41472*t + 20248) (5184*t + 2531) (by omega),
    s_val (5184*t + 2531) (46656*t + 22784) (by omega),
    s_val (46656*t + 22784) (5832*t + 2848) (by omega),
    s_val (5832*t + 2848) (729*t + 356) (by omega)]
  omega

lemma d2010 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2010) < 4096*t + 2010 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2010) (36864*t + 18096) (by omega),
    s_val (36864*t + 18096) (4608*t + 2262) (by omega),
    s_val (4608*t + 2262) (41472*t + 20360) (by omega),
    s_val (41472*t + 20360) (5184*t + 2545) (by omega),
    s_val (5184*t + 2545) (46656*t + 22912) (by omega),
    s_val (46656*t + 22912) (5832*t + 2864) (by omega),
    s_val (5832*t + 2864) (729*t + 358) (by omega)]
  omega

lemma d2027 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2027) < 4096*t + 2027 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2027) (36864*t + 18248) (by omega),
    s_val (36864*t + 18248) (4608*t + 2281) (by omega),
    s_val (4608*t + 2281) (41472*t + 20536) (by omega),
    s_val (41472*t + 20536) (5184*t + 2567) (by omega),
    s_val (5184*t + 2567) (46656*t + 23104) (by omega),
    s_val (46656*t + 23104) (5832*t + 2888) (by omega),
    s_val (5832*t + 2888) (729*t + 361) (by omega)]
  omega

lemma d2039 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2039) < 4096*t + 2039 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2039) (36864*t + 18352) (by omega),
    s_val (36864*t + 18352) (4608*t + 2294) (by omega),
    s_val (4608*t + 2294) (41472*t + 20648) (by omega),
    s_val (41472*t + 20648) (5184*t + 2581) (by omega),
    s_val (5184*t + 2581) (46656*t + 23232) (by omega),
    s_val (46656*t + 23232) (5832*t + 2904) (by omega),
    s_val (5832*t + 2904) (729*t + 363) (by omega)]
  omega

lemma d2044 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2044) < 4096*t + 2044 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2044) (36864*t + 18400) (by omega),
    s_val (36864*t + 18400) (4608*t + 2300) (by omega),
    s_val (4608*t + 2300) (41472*t + 20704) (by omega),
    s_val (41472*t + 20704) (5184*t + 2588) (by omega),
    s_val (5184*t + 2588) (46656*t + 23296) (by omega),
    s_val (46656*t + 23296) (5832*t + 2912) (by omega),
    s_val (5832*t + 2912) (729*t + 364) (by omega)]
  omega

lemma d2049 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2049) < 4096*t + 2049 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2049) (36864*t + 18448) (by omega),
    s_val (36864*t + 18448) (4608*t + 2306) (by omega),
    s_val (4608*t + 2306) (41472*t + 20760) (by omega),
    s_val (41472*t + 20760) (5184*t + 2595) (by omega),
    s_val (5184*t + 2595) (46656*t + 23360) (by omega),
    s_val (46656*t + 23360) (5832*t + 2920) (by omega),
    s_val (5832*t + 2920) (729*t + 365) (by omega)]
  omega

lemma d2061 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2061) < 4096*t + 2061 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2061) (36864*t + 18552) (by omega),
    s_val (36864*t + 18552) (4608*t + 2319) (by omega),
    s_val (4608*t + 2319) (41472*t + 20872) (by omega),
    s_val (41472*t + 20872) (5184*t + 2609) (by omega),
    s_val (5184*t + 2609) (46656*t + 23488) (by omega),
    s_val (46656*t + 23488) (5832*t + 2936) (by omega),
    s_val (5832*t + 2936) (729*t + 367) (by omega)]
  omega

lemma d2078 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2078) < 4096*t + 2078 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2078) (36864*t + 18704) (by omega),
    s_val (36864*t + 18704) (4608*t + 2338) (by omega),
    s_val (4608*t + 2338) (41472*t + 21048) (by omega),
    s_val (41472*t + 21048) (5184*t + 2631) (by omega),
    s_val (5184*t + 2631) (46656*t + 23680) (by omega),
    s_val (46656*t + 23680) (5832*t + 2960) (by omega),
    s_val (5832*t + 2960) (729*t + 370) (by omega)]
  omega

lemma d2089 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2089) < 4096*t + 2089 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2089) (36864*t + 18808) (by omega),
    s_val (36864*t + 18808) (4608*t + 2351) (by omega),
    s_val (4608*t + 2351) (41472*t + 21160) (by omega),
    s_val (41472*t + 21160) (5184*t + 2645) (by omega),
    s_val (5184*t + 2645) (46656*t + 23808) (by omega),
    s_val (46656*t + 23808) (5832*t + 2976) (by omega),
    s_val (5832*t + 2976) (729*t + 372) (by omega)]
  omega

lemma d2095 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2095) < 4096*t + 2095 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2095) (36864*t + 18856) (by omega),
    s_val (36864*t + 18856) (4608*t + 2357) (by omega),
    s_val (4608*t + 2357) (41472*t + 21216) (by omega),
    s_val (41472*t + 21216) (5184*t + 2652) (by omega),
    s_val (5184*t + 2652) (46656*t + 23872) (by omega),
    s_val (46656*t + 23872) (5832*t + 2984) (by omega),
    s_val (5832*t + 2984) (729*t + 373) (by omega)]
  omega

lemma d2100 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2100) < 4096*t + 2100 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2100) (36864*t + 18904) (by omega),
    s_val (36864*t + 18904) (4608*t + 2363) (by omega),
    s_val (4608*t + 2363) (41472*t + 21272) (by omega),
    s_val (41472*t + 21272) (5184*t + 2659) (by omega),
    s_val (5184*t + 2659) (46656*t + 23936) (by omega),
    s_val (46656*t + 23936) (5832*t + 2992) (by omega),
    s_val (5832*t + 2992) (729*t + 374) (by omega)]
  omega

lemma d2105 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2105) < 4096*t + 2105 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2105) (36864*t + 18952) (by omega),
    s_val (36864*t + 18952) (4608*t + 2369) (by omega),
    s_val (4608*t + 2369) (41472*t + 21328) (by omega),
    s_val (41472*t + 21328) (5184*t + 2666) (by omega),
    s_val (5184*t + 2666) (46656*t + 24000) (by omega),
    s_val (46656*t + 24000) (5832*t + 3000) (by omega),
    s_val (5832*t + 3000) (729*t + 375) (by omega)]
  omega

lemma d2134 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2134) < 4096*t + 2134 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2134) (36864*t + 19208) (by omega),
    s_val (36864*t + 19208) (4608*t + 2401) (by omega),
    s_val (4608*t + 2401) (41472*t + 21616) (by omega),
    s_val (41472*t + 21616) (5184*t + 2702) (by omega),
    s_val (5184*t + 2702) (46656*t + 24320) (by omega),
    s_val (46656*t + 24320) (5832*t + 3040) (by omega),
    s_val (5832*t + 3040) (729*t + 380) (by omega)]
  omega

lemma d2145 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2145) < 4096*t + 2145 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2145) (36864*t + 19312) (by omega),
    s_val (36864*t + 19312) (4608*t + 2414) (by omega),
    s_val (4608*t + 2414) (41472*t + 21728) (by omega),
    s_val (41472*t + 21728) (5184*t + 2716) (by omega),
    s_val (5184*t + 2716) (46656*t + 24448) (by omega),
    s_val (46656*t + 24448) (5832*t + 3056) (by omega),
    s_val (5832*t + 3056) (729*t + 382) (by omega)]
  omega

lemma d2151 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2151) < 4096*t + 2151 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2151) (36864*t + 19360) (by omega),
    s_val (36864*t + 19360) (4608*t + 2420) (by omega),
    s_val (4608*t + 2420) (41472*t + 21784) (by omega),
    s_val (41472*t + 21784) (5184*t + 2723) (by omega),
    s_val (5184*t + 2723) (46656*t + 24512) (by omega),
    s_val (46656*t + 24512) (5832*t + 3064) (by omega),
    s_val (5832*t + 3064) (729*t + 383) (by omega)]
  omega

lemma d2156 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2156) < 4096*t + 2156 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2156) (36864*t + 19408) (by omega),
    s_val (36864*t + 19408) (4608*t + 2426) (by omega),
    s_val (4608*t + 2426) (41472*t + 21840) (by omega),
    s_val (41472*t + 21840) (5184*t + 2730) (by omega),
    s_val (5184*t + 2730) (46656*t + 24576) (by omega),
    s_val (46656*t + 24576) (5832*t + 3072) (by omega),
    s_val (5832*t + 3072) (729*t + 384) (by omega)]
  omega

lemma d2179 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2179) < 4096*t + 2179 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2179) (36864*t + 19616) (by omega),
    s_val (36864*t + 19616) (4608*t + 2452) (by omega),
    s_val (4608*t + 2452) (41472*t + 22072) (by omega),
    s_val (41472*t + 22072) (5184*t + 2759) (by omega),
    s_val (5184*t + 2759) (46656*t + 24832) (by omega),
    s_val (46656*t + 24832) (5832*t + 3104) (by omega),
    s_val (5832*t + 3104) (729*t + 388) (by omega)]
  omega

lemma d2196 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2196) < 4096*t + 2196 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2196) (36864*t + 19768) (by omega),
    s_val (36864*t + 19768) (4608*t + 2471) (by omega),
    s_val (4608*t + 2471) (41472*t + 22240) (by omega),
    s_val (41472*t + 22240) (5184*t + 2780) (by omega),
    s_val (5184*t + 2780) (46656*t + 25024) (by omega),
    s_val (46656*t + 25024) (5832*t + 3128) (by omega),
    s_val (5832*t + 3128) (729*t + 391) (by omega)]
  omega

lemma d2201 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2201) < 4096*t + 2201 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2201) (36864*t + 19816) (by omega),
    s_val (36864*t + 19816) (4608*t + 2477) (by omega),
    s_val (4608*t + 2477) (41472*t + 22296) (by omega),
    s_val (41472*t + 22296) (5184*t + 2787) (by omega),
    s_val (5184*t + 2787) (46656*t + 25088) (by omega),
    s_val (46656*t + 25088) (5832*t + 3136) (by omega),
    s_val (5832*t + 3136) (729*t + 392) (by omega)]
  omega

lemma d2207 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2207) < 4096*t + 2207 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2207) (36864*t + 19864) (by omega),
    s_val (36864*t + 19864) (4608*t + 2483) (by omega),
    s_val (4608*t + 2483) (41472*t + 22352) (by omega),
    s_val (41472*t + 22352) (5184*t + 2794) (by omega),
    s_val (5184*t + 2794) (46656*t + 25152) (by omega),
    s_val (46656*t + 25152) (5832*t + 3144) (by omega),
    s_val (5832*t + 3144) (729*t + 393) (by omega)]
  omega

lemma d2212 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2212) < 4096*t + 2212 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2212) (36864*t + 19912) (by omega),
    s_val (36864*t + 19912) (4608*t + 2489) (by omega),
    s_val (4608*t + 2489) (41472*t + 22408) (by omega),
    s_val (41472*t + 22408) (5184*t + 2801) (by omega),
    s_val (5184*t + 2801) (46656*t + 25216) (by omega),
    s_val (46656*t + 25216) (5832*t + 3152) (by omega),
    s_val (5832*t + 3152) (729*t + 394) (by omega)]
  omega

lemma d2230 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2230) < 4096*t + 2230 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2230) (36864*t + 20072) (by omega),
    s_val (36864*t + 20072) (4608*t + 2509) (by omega),
    s_val (4608*t + 2509) (41472*t + 22584) (by omega),
    s_val (41472*t + 22584) (5184*t + 2823) (by omega),
    s_val (5184*t + 2823) (46656*t + 25408) (by omega),
    s_val (46656*t + 25408) (5832*t + 3176) (by omega),
    s_val (5832*t + 3176) (729*t + 397) (by omega)]
  omega

lemma d2235 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2235) < 4096*t + 2235 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2235) (36864*t + 20120) (by omega),
    s_val (36864*t + 20120) (4608*t + 2515) (by omega),
    s_val (4608*t + 2515) (41472*t + 22640) (by omega),
    s_val (41472*t + 22640) (5184*t + 2830) (by omega),
    s_val (5184*t + 2830) (46656*t + 25472) (by omega),
    s_val (46656*t + 25472) (5832*t + 3184) (by omega),
    s_val (5832*t + 3184) (729*t + 398) (by omega)]
  omega

lemma d2252 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2252) < 4096*t + 2252 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2252) (36864*t + 20272) (by omega),
    s_val (36864*t + 20272) (4608*t + 2534) (by omega),
    s_val (4608*t + 2534) (41472*t + 22808) (by omega),
    s_val (41472*t + 22808) (5184*t + 2851) (by omega),
    s_val (5184*t + 2851) (46656*t + 25664) (by omega),
    s_val (46656*t + 25664) (5832*t + 3208) (by omega),
    s_val (5832*t + 3208) (729*t + 401) (by omega)]
  omega

lemma d2257 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2257) < 4096*t + 2257 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2257) (36864*t + 20320) (by omega),
    s_val (36864*t + 20320) (4608*t + 2540) (by omega),
    s_val (4608*t + 2540) (41472*t + 22864) (by omega),
    s_val (41472*t + 22864) (5184*t + 2858) (by omega),
    s_val (5184*t + 2858) (46656*t + 25728) (by omega),
    s_val (46656*t + 25728) (5832*t + 3216) (by omega),
    s_val (5832*t + 3216) (729*t + 402) (by omega)]
  omega

lemma d2263 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2263) < 4096*t + 2263 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2263) (36864*t + 20368) (by omega),
    s_val (36864*t + 20368) (4608*t + 2546) (by omega),
    s_val (4608*t + 2546) (41472*t + 22920) (by omega),
    s_val (41472*t + 22920) (5184*t + 2865) (by omega),
    s_val (5184*t + 2865) (46656*t + 25792) (by omega),
    s_val (46656*t + 25792) (5832*t + 3224) (by omega),
    s_val (5832*t + 3224) (729*t + 403) (by omega)]
  omega

lemma d2286 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2286) < 4096*t + 2286 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2286) (36864*t + 20576) (by omega),
    s_val (36864*t + 20576) (4608*t + 2572) (by omega),
    s_val (4608*t + 2572) (41472*t + 23152) (by omega),
    s_val (41472*t + 23152) (5184*t + 2894) (by omega),
    s_val (5184*t + 2894) (46656*t + 26048) (by omega),
    s_val (46656*t + 26048) (5832*t + 3256) (by omega),
    s_val (5832*t + 3256) (729*t + 407) (by omega)]
  omega

lemma d2291 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2291) < 4096*t + 2291 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2291) (36864*t + 20624) (by omega),
    s_val (36864*t + 20624) (4608*t + 2578) (by omega),
    s_val (4608*t + 2578) (41472*t + 23208) (by omega),
    s_val (41472*t + 23208) (5184*t + 2901) (by omega),
    s_val (5184*t + 2901) (46656*t + 26112) (by omega),
    s_val (46656*t + 26112) (5832*t + 3264) (by omega),
    s_val (5832*t + 3264) (729*t + 408) (by omega)]
  omega

lemma d2303 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2303) < 4096*t + 2303 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2303) (36864*t + 20728) (by omega),
    s_val (36864*t + 20728) (4608*t + 2591) (by omega),
    s_val (4608*t + 2591) (41472*t + 23320) (by omega),
    s_val (41472*t + 23320) (5184*t + 2915) (by omega),
    s_val (5184*t + 2915) (46656*t + 26240) (by omega),
    s_val (46656*t + 26240) (5832*t + 3280) (by omega),
    s_val (5832*t + 3280) (729*t + 410) (by omega)]
  omega

lemma d2308 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2308) < 4096*t + 2308 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2308) (36864*t + 20776) (by omega),
    s_val (36864*t + 20776) (4608*t + 2597) (by omega),
    s_val (4608*t + 2597) (41472*t + 23376) (by omega),
    s_val (41472*t + 23376) (5184*t + 2922) (by omega),
    s_val (5184*t + 2922) (46656*t + 26304) (by omega),
    s_val (46656*t + 26304) (5832*t + 3288) (by omega),
    s_val (5832*t + 3288) (729*t + 411) (by omega)]
  omega

lemma d2313 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2313) < 4096*t + 2313 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2313) (36864*t + 20824) (by omega),
    s_val (36864*t + 20824) (4608*t + 2603) (by omega),
    s_val (4608*t + 2603) (41472*t + 23432) (by omega),
    s_val (41472*t + 23432) (5184*t + 2929) (by omega),
    s_val (5184*t + 2929) (46656*t + 26368) (by omega),
    s_val (46656*t + 26368) (5832*t + 3296) (by omega),
    s_val (5832*t + 3296) (729*t + 412) (by omega)]
  omega

lemma d2331 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2331) < 4096*t + 2331 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2331) (36864*t + 20984) (by omega),
    s_val (36864*t + 20984) (4608*t + 2623) (by omega),
    s_val (4608*t + 2623) (41472*t + 23608) (by omega),
    s_val (41472*t + 23608) (5184*t + 2951) (by omega),
    s_val (5184*t + 2951) (46656*t + 26560) (by omega),
    s_val (46656*t + 26560) (5832*t + 3320) (by omega),
    s_val (5832*t + 3320) (729*t + 415) (by omega)]
  omega

lemma d2342 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2342) < 4096*t + 2342 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2342) (36864*t + 21080) (by omega),
    s_val (36864*t + 21080) (4608*t + 2635) (by omega),
    s_val (4608*t + 2635) (41472*t + 23720) (by omega),
    s_val (41472*t + 23720) (5184*t + 2965) (by omega),
    s_val (5184*t + 2965) (46656*t + 26688) (by omega),
    s_val (46656*t + 26688) (5832*t + 3336) (by omega),
    s_val (5832*t + 3336) (729*t + 417) (by omega)]
  omega

lemma d2347 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2347) < 4096*t + 2347 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2347) (36864*t + 21128) (by omega),
    s_val (36864*t + 21128) (4608*t + 2641) (by omega),
    s_val (4608*t + 2641) (41472*t + 23776) (by omega),
    s_val (41472*t + 23776) (5184*t + 2972) (by omega),
    s_val (5184*t + 2972) (46656*t + 26752) (by omega),
    s_val (46656*t + 26752) (5832*t + 3344) (by omega),
    s_val (5832*t + 3344) (729*t + 418) (by omega)]
  omega

lemma d2359 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2359) < 4096*t + 2359 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2359) (36864*t + 21232) (by omega),
    s_val (36864*t + 21232) (4608*t + 2654) (by omega),
    s_val (4608*t + 2654) (41472*t + 23888) (by omega),
    s_val (41472*t + 23888) (5184*t + 2986) (by omega),
    s_val (5184*t + 2986) (46656*t + 26880) (by omega),
    s_val (46656*t + 26880) (5832*t + 3360) (by omega),
    s_val (5832*t + 3360) (729*t + 420) (by omega)]
  omega

lemma d2364 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2364) < 4096*t + 2364 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2364) (36864*t + 21280) (by omega),
    s_val (36864*t + 21280) (4608*t + 2660) (by omega),
    s_val (4608*t + 2660) (41472*t + 23944) (by omega),
    s_val (41472*t + 23944) (5184*t + 2993) (by omega),
    s_val (5184*t + 2993) (46656*t + 26944) (by omega),
    s_val (46656*t + 26944) (5832*t + 3368) (by omega),
    s_val (5832*t + 3368) (729*t + 421) (by omega)]
  omega

lemma d2387 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2387) < 4096*t + 2387 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2387) (36864*t + 21488) (by omega),
    s_val (36864*t + 21488) (4608*t + 2686) (by omega),
    s_val (4608*t + 2686) (41472*t + 24176) (by omega),
    s_val (41472*t + 24176) (5184*t + 3022) (by omega),
    s_val (5184*t + 3022) (46656*t + 27200) (by omega),
    s_val (46656*t + 27200) (5832*t + 3400) (by omega),
    s_val (5832*t + 3400) (729*t + 425) (by omega)]
  omega

lemma d2398 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2398) < 4096*t + 2398 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2398) (36864*t + 21584) (by omega),
    s_val (36864*t + 21584) (4608*t + 2698) (by omega),
    s_val (4608*t + 2698) (41472*t + 24288) (by omega),
    s_val (41472*t + 24288) (5184*t + 3036) (by omega),
    s_val (5184*t + 3036) (46656*t + 27328) (by omega),
    s_val (46656*t + 27328) (5832*t + 3416) (by omega),
    s_val (5832*t + 3416) (729*t + 427) (by omega)]
  omega

lemma d2409 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2409) < 4096*t + 2409 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2409) (36864*t + 21688) (by omega),
    s_val (36864*t + 21688) (4608*t + 2711) (by omega),
    s_val (4608*t + 2711) (41472*t + 24400) (by omega),
    s_val (41472*t + 24400) (5184*t + 3050) (by omega),
    s_val (5184*t + 3050) (46656*t + 27456) (by omega),
    s_val (46656*t + 27456) (5832*t + 3432) (by omega),
    s_val (5832*t + 3432) (729*t + 429) (by omega)]
  omega

lemma d2415 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2415) < 4096*t + 2415 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2415) (36864*t + 21736) (by omega),
    s_val (36864*t + 21736) (4608*t + 2717) (by omega),
    s_val (4608*t + 2717) (41472*t + 24456) (by omega),
    s_val (41472*t + 24456) (5184*t + 3057) (by omega),
    s_val (5184*t + 3057) (46656*t + 27520) (by omega),
    s_val (46656*t + 27520) (5832*t + 3440) (by omega),
    s_val (5832*t + 3440) (729*t + 430) (by omega)]
  omega

lemma d2438 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2438) < 4096*t + 2438 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2438) (36864*t + 21944) (by omega),
    s_val (36864*t + 21944) (4608*t + 2743) (by omega),
    s_val (4608*t + 2743) (41472*t + 24688) (by omega),
    s_val (41472*t + 24688) (5184*t + 3086) (by omega),
    s_val (5184*t + 3086) (46656*t + 27776) (by omega),
    s_val (46656*t + 27776) (5832*t + 3472) (by omega),
    s_val (5832*t + 3472) (729*t + 434) (by omega)]
  omega

lemma d2443 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2443) < 4096*t + 2443 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2443) (36864*t + 21992) (by omega),
    s_val (36864*t + 21992) (4608*t + 2749) (by omega),
    s_val (4608*t + 2749) (41472*t + 24744) (by omega),
    s_val (41472*t + 24744) (5184*t + 3093) (by omega),
    s_val (5184*t + 3093) (46656*t + 27840) (by omega),
    s_val (46656*t + 27840) (5832*t + 3480) (by omega),
    s_val (5832*t + 3480) (729*t + 435) (by omega)]
  omega

lemma d2454 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2454) < 4096*t + 2454 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2454) (36864*t + 22088) (by omega),
    s_val (36864*t + 22088) (4608*t + 2761) (by omega),
    s_val (4608*t + 2761) (41472*t + 24856) (by omega),
    s_val (41472*t + 24856) (5184*t + 3107) (by omega),
    s_val (5184*t + 3107) (46656*t + 27968) (by omega),
    s_val (46656*t + 27968) (5832*t + 3496) (by omega),
    s_val (5832*t + 3496) (729*t + 437) (by omega)]
  omega

lemma d2465 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2465) < 4096*t + 2465 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2465) (36864*t + 22192) (by omega),
    s_val (36864*t + 22192) (4608*t + 2774) (by omega),
    s_val (4608*t + 2774) (41472*t + 24968) (by omega),
    s_val (41472*t + 24968) (5184*t + 3121) (by omega),
    s_val (5184*t + 3121) (46656*t + 28096) (by omega),
    s_val (46656*t + 28096) (5832*t + 3512) (by omega),
    s_val (5832*t + 3512) (729*t + 439) (by omega)]
  omega

lemma d2482 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2482) < 4096*t + 2482 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2482) (36864*t + 22344) (by omega),
    s_val (36864*t + 22344) (4608*t + 2793) (by omega),
    s_val (4608*t + 2793) (41472*t + 25144) (by omega),
    s_val (41472*t + 25144) (5184*t + 3143) (by omega),
    s_val (5184*t + 3143) (46656*t + 28288) (by omega),
    s_val (46656*t + 28288) (5832*t + 3536) (by omega),
    s_val (5832*t + 3536) (729*t + 442) (by omega)]
  omega

lemma d2494 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2494) < 4096*t + 2494 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2494) (36864*t + 22448) (by omega),
    s_val (36864*t + 22448) (4608*t + 2806) (by omega),
    s_val (4608*t + 2806) (41472*t + 25256) (by omega),
    s_val (41472*t + 25256) (5184*t + 3157) (by omega),
    s_val (5184*t + 3157) (46656*t + 28416) (by omega),
    s_val (46656*t + 28416) (5832*t + 3552) (by omega),
    s_val (5832*t + 3552) (729*t + 444) (by omega)]
  omega

lemma d2499 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2499) < 4096*t + 2499 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2499) (36864*t + 22496) (by omega),
    s_val (36864*t + 22496) (4608*t + 2812) (by omega),
    s_val (4608*t + 2812) (41472*t + 25312) (by omega),
    s_val (41472*t + 25312) (5184*t + 3164) (by omega),
    s_val (5184*t + 3164) (46656*t + 28480) (by omega),
    s_val (46656*t + 28480) (5832*t + 3560) (by omega),
    s_val (5832*t + 3560) (729*t + 445) (by omega)]
  omega

lemma d2516 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2516) < 4096*t + 2516 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2516) (36864*t + 22648) (by omega),
    s_val (36864*t + 22648) (4608*t + 2831) (by omega),
    s_val (4608*t + 2831) (41472*t + 25480) (by omega),
    s_val (41472*t + 25480) (5184*t + 3185) (by omega),
    s_val (5184*t + 3185) (46656*t + 28672) (by omega),
    s_val (46656*t + 28672) (5832*t + 3584) (by omega),
    s_val (5832*t + 3584) (729*t + 448) (by omega)]
  omega

lemma d2533 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2533) < 4096*t + 2533 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2533) (36864*t + 22800) (by omega),
    s_val (36864*t + 22800) (4608*t + 2850) (by omega),
    s_val (4608*t + 2850) (41472*t + 25656) (by omega),
    s_val (41472*t + 25656) (5184*t + 3207) (by omega),
    s_val (5184*t + 3207) (46656*t + 28864) (by omega),
    s_val (46656*t + 28864) (5832*t + 3608) (by omega),
    s_val (5832*t + 3608) (729*t + 451) (by omega)]
  omega

lemma d2550 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2550) < 4096*t + 2550 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2550) (36864*t + 22952) (by omega),
    s_val (36864*t + 22952) (4608*t + 2869) (by omega),
    s_val (4608*t + 2869) (41472*t + 25824) (by omega),
    s_val (41472*t + 25824) (5184*t + 3228) (by omega),
    s_val (5184*t + 3228) (46656*t + 29056) (by omega),
    s_val (46656*t + 29056) (5832*t + 3632) (by omega),
    s_val (5832*t + 3632) (729*t + 454) (by omega)]
  omega

lemma d2555 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2555) < 4096*t + 2555 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2555) (36864*t + 23000) (by omega),
    s_val (36864*t + 23000) (4608*t + 2875) (by omega),
    s_val (4608*t + 2875) (41472*t + 25880) (by omega),
    s_val (41472*t + 25880) (5184*t + 3235) (by omega),
    s_val (5184*t + 3235) (46656*t + 29120) (by omega),
    s_val (46656*t + 29120) (5832*t + 3640) (by omega),
    s_val (5832*t + 3640) (729*t + 455) (by omega)]
  omega

lemma d2589 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2589) < 4096*t + 2589 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2589) (36864*t + 23304) (by omega),
    s_val (36864*t + 23304) (4608*t + 2913) (by omega),
    s_val (4608*t + 2913) (41472*t + 26224) (by omega),
    s_val (41472*t + 26224) (5184*t + 3278) (by omega),
    s_val (5184*t + 3278) (46656*t + 29504) (by omega),
    s_val (46656*t + 29504) (5832*t + 3688) (by omega),
    s_val (5832*t + 3688) (729*t + 461) (by omega)]
  omega

lemma d2606 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2606) < 4096*t + 2606 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2606) (36864*t + 23456) (by omega),
    s_val (36864*t + 23456) (4608*t + 2932) (by omega),
    s_val (4608*t + 2932) (41472*t + 26392) (by omega),
    s_val (41472*t + 26392) (5184*t + 3299) (by omega),
    s_val (5184*t + 3299) (46656*t + 29696) (by omega),
    s_val (46656*t + 29696) (5832*t + 3712) (by omega),
    s_val (5832*t + 3712) (729*t + 464) (by omega)]
  omega

lemma d2611 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2611) < 4096*t + 2611 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2611) (36864*t + 23504) (by omega),
    s_val (36864*t + 23504) (4608*t + 2938) (by omega),
    s_val (4608*t + 2938) (41472*t + 26448) (by omega),
    s_val (41472*t + 26448) (5184*t + 3306) (by omega),
    s_val (5184*t + 3306) (46656*t + 29760) (by omega),
    s_val (46656*t + 29760) (5832*t + 3720) (by omega),
    s_val (5832*t + 3720) (729*t + 465) (by omega)]
  omega

lemma d2634 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2634) < 4096*t + 2634 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2634) (36864*t + 23712) (by omega),
    s_val (36864*t + 23712) (4608*t + 2964) (by omega),
    s_val (4608*t + 2964) (41472*t + 26680) (by omega),
    s_val (41472*t + 26680) (5184*t + 3335) (by omega),
    s_val (5184*t + 3335) (46656*t + 30016) (by omega),
    s_val (46656*t + 30016) (5832*t + 3752) (by omega),
    s_val (5832*t + 3752) (729*t + 469) (by omega)]
  omega

lemma d2651 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2651) < 4096*t + 2651 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2651) (36864*t + 23864) (by omega),
    s_val (36864*t + 23864) (4608*t + 2983) (by omega),
    s_val (4608*t + 2983) (41472*t + 26848) (by omega),
    s_val (41472*t + 26848) (5184*t + 3356) (by omega),
    s_val (5184*t + 3356) (46656*t + 30208) (by omega),
    s_val (46656*t + 30208) (5832*t + 3776) (by omega),
    s_val (5832*t + 3776) (729*t + 472) (by omega)]
  omega

lemma d2662 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2662) < 4096*t + 2662 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2662) (36864*t + 23960) (by omega),
    s_val (36864*t + 23960) (4608*t + 2995) (by omega),
    s_val (4608*t + 2995) (41472*t + 26960) (by omega),
    s_val (41472*t + 26960) (5184*t + 3370) (by omega),
    s_val (5184*t + 3370) (46656*t + 30336) (by omega),
    s_val (46656*t + 30336) (5832*t + 3792) (by omega),
    s_val (5832*t + 3792) (729*t + 474) (by omega)]
  omega

lemma d2667 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2667) < 4096*t + 2667 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2667) (36864*t + 24008) (by omega),
    s_val (36864*t + 24008) (4608*t + 3001) (by omega),
    s_val (4608*t + 3001) (41472*t + 27016) (by omega),
    s_val (41472*t + 27016) (5184*t + 3377) (by omega),
    s_val (5184*t + 3377) (46656*t + 30400) (by omega),
    s_val (46656*t + 30400) (5832*t + 3800) (by omega),
    s_val (5832*t + 3800) (729*t + 475) (by omega)]
  omega

lemma d2685 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2685) < 4096*t + 2685 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2685) (36864*t + 24168) (by omega),
    s_val (36864*t + 24168) (4608*t + 3021) (by omega),
    s_val (4608*t + 3021) (41472*t + 27192) (by omega),
    s_val (41472*t + 27192) (5184*t + 3399) (by omega),
    s_val (5184*t + 3399) (46656*t + 30592) (by omega),
    s_val (46656*t + 30592) (5832*t + 3824) (by omega),
    s_val (5832*t + 3824) (729*t + 478) (by omega)]
  omega

lemma d2690 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2690) < 4096*t + 2690 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2690) (36864*t + 24216) (by omega),
    s_val (36864*t + 24216) (4608*t + 3027) (by omega),
    s_val (4608*t + 3027) (41472*t + 27248) (by omega),
    s_val (41472*t + 27248) (5184*t + 3406) (by omega),
    s_val (5184*t + 3406) (46656*t + 30656) (by omega),
    s_val (46656*t + 30656) (5832*t + 3832) (by omega),
    s_val (5832*t + 3832) (729*t + 479) (by omega)]
  omega

lemma d2707 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2707) < 4096*t + 2707 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2707) (36864*t + 24368) (by omega),
    s_val (36864*t + 24368) (4608*t + 3046) (by omega),
    s_val (4608*t + 3046) (41472*t + 27416) (by omega),
    s_val (41472*t + 27416) (5184*t + 3427) (by omega),
    s_val (5184*t + 3427) (46656*t + 30848) (by omega),
    s_val (46656*t + 30848) (5832*t + 3856) (by omega),
    s_val (5832*t + 3856) (729*t + 482) (by omega)]
  omega

lemma d2718 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2718) < 4096*t + 2718 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2718) (36864*t + 24464) (by omega),
    s_val (36864*t + 24464) (4608*t + 3058) (by omega),
    s_val (4608*t + 3058) (41472*t + 27528) (by omega),
    s_val (41472*t + 27528) (5184*t + 3441) (by omega),
    s_val (5184*t + 3441) (46656*t + 30976) (by omega),
    s_val (46656*t + 30976) (5832*t + 3872) (by omega),
    s_val (5832*t + 3872) (729*t + 484) (by omega)]
  omega

lemma d2741 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2741) < 4096*t + 2741 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2741) (36864*t + 24672) (by omega),
    s_val (36864*t + 24672) (4608*t + 3084) (by omega),
    s_val (4608*t + 3084) (41472*t + 27760) (by omega),
    s_val (41472*t + 27760) (5184*t + 3470) (by omega),
    s_val (5184*t + 3470) (46656*t + 31232) (by omega),
    s_val (46656*t + 31232) (5832*t + 3904) (by omega),
    s_val (5832*t + 3904) (729*t + 488) (by omega)]
  omega

lemma d2746 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2746) < 4096*t + 2746 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2746) (36864*t + 24720) (by omega),
    s_val (36864*t + 24720) (4608*t + 3090) (by omega),
    s_val (4608*t + 3090) (41472*t + 27816) (by omega),
    s_val (41472*t + 27816) (5184*t + 3477) (by omega),
    s_val (5184*t + 3477) (46656*t + 31296) (by omega),
    s_val (46656*t + 31296) (5832*t + 3912) (by omega),
    s_val (5832*t + 3912) (729*t + 489) (by omega)]
  omega

lemma d2758 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2758) < 4096*t + 2758 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2758) (36864*t + 24824) (by omega),
    s_val (36864*t + 24824) (4608*t + 3103) (by omega),
    s_val (4608*t + 3103) (41472*t + 27928) (by omega),
    s_val (41472*t + 27928) (5184*t + 3491) (by omega),
    s_val (5184*t + 3491) (46656*t + 31424) (by omega),
    s_val (46656*t + 31424) (5832*t + 3928) (by omega),
    s_val (5832*t + 3928) (729*t + 491) (by omega)]
  omega

lemma d2763 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2763) < 4096*t + 2763 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2763) (36864*t + 24872) (by omega),
    s_val (36864*t + 24872) (4608*t + 3109) (by omega),
    s_val (4608*t + 3109) (41472*t + 27984) (by omega),
    s_val (41472*t + 27984) (5184*t + 3498) (by omega),
    s_val (5184*t + 3498) (46656*t + 31488) (by omega),
    s_val (46656*t + 31488) (5832*t + 3936) (by omega),
    s_val (5832*t + 3936) (729*t + 492) (by omega)]
  omega

lemma d2786 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2786) < 4096*t + 2786 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2786) (36864*t + 25080) (by omega),
    s_val (36864*t + 25080) (4608*t + 3135) (by omega),
    s_val (4608*t + 3135) (41472*t + 28216) (by omega),
    s_val (41472*t + 28216) (5184*t + 3527) (by omega),
    s_val (5184*t + 3527) (46656*t + 31744) (by omega),
    s_val (46656*t + 31744) (5832*t + 3968) (by omega),
    s_val (5832*t + 3968) (729*t + 496) (by omega)]
  omega

lemma d2797 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2797) < 4096*t + 2797 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2797) (36864*t + 25176) (by omega),
    s_val (36864*t + 25176) (4608*t + 3147) (by omega),
    s_val (4608*t + 3147) (41472*t + 28328) (by omega),
    s_val (41472*t + 28328) (5184*t + 3541) (by omega),
    s_val (5184*t + 3541) (46656*t + 31872) (by omega),
    s_val (46656*t + 31872) (5832*t + 3984) (by omega),
    s_val (5832*t + 3984) (729*t + 498) (by omega)]
  omega

lemma d2802 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2802) < 4096*t + 2802 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2802) (36864*t + 25224) (by omega),
    s_val (36864*t + 25224) (4608*t + 3153) (by omega),
    s_val (4608*t + 3153) (41472*t + 28384) (by omega),
    s_val (41472*t + 28384) (5184*t + 3548) (by omega),
    s_val (5184*t + 3548) (46656*t + 31936) (by omega),
    s_val (46656*t + 31936) (5832*t + 3992) (by omega),
    s_val (5832*t + 3992) (729*t + 499) (by omega)]
  omega

lemma d2814 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2814) < 4096*t + 2814 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2814) (36864*t + 25328) (by omega),
    s_val (36864*t + 25328) (4608*t + 3166) (by omega),
    s_val (4608*t + 3166) (41472*t + 28496) (by omega),
    s_val (41472*t + 28496) (5184*t + 3562) (by omega),
    s_val (5184*t + 3562) (46656*t + 32064) (by omega),
    s_val (46656*t + 32064) (5832*t + 4008) (by omega),
    s_val (5832*t + 4008) (729*t + 501) (by omega)]
  omega

lemma d2819 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2819) < 4096*t + 2819 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2819) (36864*t + 25376) (by omega),
    s_val (36864*t + 25376) (4608*t + 3172) (by omega),
    s_val (4608*t + 3172) (41472*t + 28552) (by omega),
    s_val (41472*t + 28552) (5184*t + 3569) (by omega),
    s_val (5184*t + 3569) (46656*t + 32128) (by omega),
    s_val (46656*t + 32128) (5832*t + 4016) (by omega),
    s_val (5832*t + 4016) (729*t + 502) (by omega)]
  omega

lemma d2842 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2842) < 4096*t + 2842 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2842) (36864*t + 25584) (by omega),
    s_val (36864*t + 25584) (4608*t + 3198) (by omega),
    s_val (4608*t + 3198) (41472*t + 28784) (by omega),
    s_val (41472*t + 28784) (5184*t + 3598) (by omega),
    s_val (5184*t + 3598) (46656*t + 32384) (by omega),
    s_val (46656*t + 32384) (5832*t + 4048) (by omega),
    s_val (5832*t + 4048) (729*t + 506) (by omega)]
  omega

lemma d2853 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2853) < 4096*t + 2853 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2853) (36864*t + 25680) (by omega),
    s_val (36864*t + 25680) (4608*t + 3210) (by omega),
    s_val (4608*t + 3210) (41472*t + 28896) (by omega),
    s_val (41472*t + 28896) (5184*t + 3612) (by omega),
    s_val (5184*t + 3612) (46656*t + 32512) (by omega),
    s_val (46656*t + 32512) (5832*t + 4064) (by omega),
    s_val (5832*t + 4064) (729*t + 508) (by omega)]
  omega

lemma d2870 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2870) < 4096*t + 2870 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2870) (36864*t + 25832) (by omega),
    s_val (36864*t + 25832) (4608*t + 3229) (by omega),
    s_val (4608*t + 3229) (41472*t + 29064) (by omega),
    s_val (41472*t + 29064) (5184*t + 3633) (by omega),
    s_val (5184*t + 3633) (46656*t + 32704) (by omega),
    s_val (46656*t + 32704) (5832*t + 4088) (by omega),
    s_val (5832*t + 4088) (729*t + 511) (by omega)]
  omega

lemma d2893 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2893) < 4096*t + 2893 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2893) (36864*t + 26040) (by omega),
    s_val (36864*t + 26040) (4608*t + 3255) (by omega),
    s_val (4608*t + 3255) (41472*t + 29296) (by omega),
    s_val (41472*t + 29296) (5184*t + 3662) (by omega),
    s_val (5184*t + 3662) (46656*t + 32960) (by omega),
    s_val (46656*t + 32960) (5832*t + 4120) (by omega),
    s_val (5832*t + 4120) (729*t + 515) (by omega)]
  omega

lemma d2898 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2898) < 4096*t + 2898 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2898) (36864*t + 26088) (by omega),
    s_val (36864*t + 26088) (4608*t + 3261) (by omega),
    s_val (4608*t + 3261) (41472*t + 29352) (by omega),
    s_val (41472*t + 29352) (5184*t + 3669) (by omega),
    s_val (5184*t + 3669) (46656*t + 33024) (by omega),
    s_val (46656*t + 33024) (5832*t + 4128) (by omega),
    s_val (5832*t + 4128) (729*t + 516) (by omega)]
  omega

lemma d2909 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2909) < 4096*t + 2909 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2909) (36864*t + 26184) (by omega),
    s_val (36864*t + 26184) (4608*t + 3273) (by omega),
    s_val (4608*t + 3273) (41472*t + 29464) (by omega),
    s_val (41472*t + 29464) (5184*t + 3683) (by omega),
    s_val (5184*t + 3683) (46656*t + 33152) (by omega),
    s_val (46656*t + 33152) (5832*t + 4144) (by omega),
    s_val (5832*t + 4144) (729*t + 518) (by omega)]
  omega

lemma d2937 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2937) < 4096*t + 2937 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2937) (36864*t + 26440) (by omega),
    s_val (36864*t + 26440) (4608*t + 3305) (by omega),
    s_val (4608*t + 3305) (41472*t + 29752) (by omega),
    s_val (41472*t + 29752) (5184*t + 3719) (by omega),
    s_val (5184*t + 3719) (46656*t + 33472) (by omega),
    s_val (46656*t + 33472) (5832*t + 4184) (by omega),
    s_val (5832*t + 4184) (729*t + 523) (by omega)]
  omega

lemma d2949 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2949) < 4096*t + 2949 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2949) (36864*t + 26544) (by omega),
    s_val (36864*t + 26544) (4608*t + 3318) (by omega),
    s_val (4608*t + 3318) (41472*t + 29864) (by omega),
    s_val (41472*t + 29864) (5184*t + 3733) (by omega),
    s_val (5184*t + 3733) (46656*t + 33600) (by omega),
    s_val (46656*t + 33600) (5832*t + 4200) (by omega),
    s_val (5832*t + 4200) (729*t + 525) (by omega)]
  omega

lemma d2954 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2954) < 4096*t + 2954 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2954) (36864*t + 26592) (by omega),
    s_val (36864*t + 26592) (4608*t + 3324) (by omega),
    s_val (4608*t + 3324) (41472*t + 29920) (by omega),
    s_val (41472*t + 29920) (5184*t + 3740) (by omega),
    s_val (5184*t + 3740) (46656*t + 33664) (by omega),
    s_val (46656*t + 33664) (5832*t + 4208) (by omega),
    s_val (5832*t + 4208) (729*t + 526) (by omega)]
  omega

lemma d2971 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2971) < 4096*t + 2971 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2971) (36864*t + 26744) (by omega),
    s_val (36864*t + 26744) (4608*t + 3343) (by omega),
    s_val (4608*t + 3343) (41472*t + 30088) (by omega),
    s_val (41472*t + 30088) (5184*t + 3761) (by omega),
    s_val (5184*t + 3761) (46656*t + 33856) (by omega),
    s_val (46656*t + 33856) (5832*t + 4232) (by omega),
    s_val (5832*t + 4232) (729*t + 529) (by omega)]
  omega

lemma d2988 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 2988) < 4096*t + 2988 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 2988) (36864*t + 26896) (by omega),
    s_val (36864*t + 26896) (4608*t + 3362) (by omega),
    s_val (4608*t + 3362) (41472*t + 30264) (by omega),
    s_val (41472*t + 30264) (5184*t + 3783) (by omega),
    s_val (5184*t + 3783) (46656*t + 34048) (by omega),
    s_val (46656*t + 34048) (5832*t + 4256) (by omega),
    s_val (5832*t + 4256) (729*t + 532) (by omega)]
  omega

lemma d3005 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3005) < 4096*t + 3005 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3005) (36864*t + 27048) (by omega),
    s_val (36864*t + 27048) (4608*t + 3381) (by omega),
    s_val (4608*t + 3381) (41472*t + 30432) (by omega),
    s_val (41472*t + 30432) (5184*t + 3804) (by omega),
    s_val (5184*t + 3804) (46656*t + 34240) (by omega),
    s_val (46656*t + 34240) (5832*t + 4280) (by omega),
    s_val (5832*t + 4280) (729*t + 535) (by omega)]
  omega

lemma d3010 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3010) < 4096*t + 3010 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3010) (36864*t + 27096) (by omega),
    s_val (36864*t + 27096) (4608*t + 3387) (by omega),
    s_val (4608*t + 3387) (41472*t + 30488) (by omega),
    s_val (41472*t + 30488) (5184*t + 3811) (by omega),
    s_val (5184*t + 3811) (46656*t + 34304) (by omega),
    s_val (46656*t + 34304) (5832*t + 4288) (by omega),
    s_val (5832*t + 4288) (729*t + 536) (by omega)]
  omega

lemma d3039 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3039) < 4096*t + 3039 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3039) (36864*t + 27352) (by omega),
    s_val (36864*t + 27352) (4608*t + 3419) (by omega),
    s_val (4608*t + 3419) (41472*t + 30776) (by omega),
    s_val (41472*t + 30776) (5184*t + 3847) (by omega),
    s_val (5184*t + 3847) (46656*t + 34624) (by omega),
    s_val (46656*t + 34624) (5832*t + 4328) (by omega),
    s_val (5832*t + 4328) (729*t + 541) (by omega)]
  omega

lemma d3044 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3044) < 4096*t + 3044 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3044) (36864*t + 27400) (by omega),
    s_val (36864*t + 27400) (4608*t + 3425) (by omega),
    s_val (4608*t + 3425) (41472*t + 30832) (by omega),
    s_val (41472*t + 30832) (5184*t + 3854) (by omega),
    s_val (5184*t + 3854) (46656*t + 34688) (by omega),
    s_val (46656*t + 34688) (5832*t + 4336) (by omega),
    s_val (5832*t + 4336) (729*t + 542) (by omega)]
  omega

lemma d3061 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3061) < 4096*t + 3061 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3061) (36864*t + 27552) (by omega),
    s_val (36864*t + 27552) (4608*t + 3444) (by omega),
    s_val (4608*t + 3444) (41472*t + 31000) (by omega),
    s_val (41472*t + 31000) (5184*t + 3875) (by omega),
    s_val (5184*t + 3875) (46656*t + 34880) (by omega),
    s_val (46656*t + 34880) (5832*t + 4360) (by omega),
    s_val (5832*t + 4360) (729*t + 545) (by omega)]
  omega

lemma d3066 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3066) < 4096*t + 3066 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3066) (36864*t + 27600) (by omega),
    s_val (36864*t + 27600) (4608*t + 3450) (by omega),
    s_val (4608*t + 3450) (41472*t + 31056) (by omega),
    s_val (41472*t + 31056) (5184*t + 3882) (by omega),
    s_val (5184*t + 3882) (46656*t + 34944) (by omega),
    s_val (46656*t + 34944) (5832*t + 4368) (by omega),
    s_val (5832*t + 4368) (729*t + 546) (by omega)]
  omega

lemma d3089 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3089) < 4096*t + 3089 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3089) (36864*t + 27808) (by omega),
    s_val (36864*t + 27808) (4608*t + 3476) (by omega),
    s_val (4608*t + 3476) (41472*t + 31288) (by omega),
    s_val (41472*t + 31288) (5184*t + 3911) (by omega),
    s_val (5184*t + 3911) (46656*t + 35200) (by omega),
    s_val (46656*t + 35200) (5832*t + 4400) (by omega),
    s_val (5832*t + 4400) (729*t + 550) (by omega)]
  omega

lemma d3095 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3095) < 4096*t + 3095 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3095) (36864*t + 27856) (by omega),
    s_val (36864*t + 27856) (4608*t + 3482) (by omega),
    s_val (4608*t + 3482) (41472*t + 31344) (by omega),
    s_val (41472*t + 31344) (5184*t + 3918) (by omega),
    s_val (5184*t + 3918) (46656*t + 35264) (by omega),
    s_val (46656*t + 35264) (5832*t + 4408) (by omega),
    s_val (5832*t + 4408) (729*t + 551) (by omega)]
  omega

lemma d3106 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3106) < 4096*t + 3106 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3106) (36864*t + 27960) (by omega),
    s_val (36864*t + 27960) (4608*t + 3495) (by omega),
    s_val (4608*t + 3495) (41472*t + 31456) (by omega),
    s_val (41472*t + 31456) (5184*t + 3932) (by omega),
    s_val (5184*t + 3932) (46656*t + 35392) (by omega),
    s_val (46656*t + 35392) (5832*t + 4424) (by omega),
    s_val (5832*t + 4424) (729*t + 553) (by omega)]
  omega

lemma d3117 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3117) < 4096*t + 3117 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3117) (36864*t + 28056) (by omega),
    s_val (36864*t + 28056) (4608*t + 3507) (by omega),
    s_val (4608*t + 3507) (41472*t + 31568) (by omega),
    s_val (41472*t + 31568) (5184*t + 3946) (by omega),
    s_val (5184*t + 3946) (46656*t + 35520) (by omega),
    s_val (46656*t + 35520) (5832*t + 4440) (by omega),
    s_val (5832*t + 4440) (729*t + 555) (by omega)]
  omega

lemma d3122 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3122) < 4096*t + 3122 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3122) (36864*t + 28104) (by omega),
    s_val (36864*t + 28104) (4608*t + 3513) (by omega),
    s_val (4608*t + 3513) (41472*t + 31624) (by omega),
    s_val (41472*t + 31624) (5184*t + 3953) (by omega),
    s_val (5184*t + 3953) (46656*t + 35584) (by omega),
    s_val (46656*t + 35584) (5832*t + 4448) (by omega),
    s_val (5832*t + 4448) (729*t + 556) (by omega)]
  omega

lemma d3140 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3140) < 4096*t + 3140 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3140) (36864*t + 28264) (by omega),
    s_val (36864*t + 28264) (4608*t + 3533) (by omega),
    s_val (4608*t + 3533) (41472*t + 31800) (by omega),
    s_val (41472*t + 31800) (5184*t + 3975) (by omega),
    s_val (5184*t + 3975) (46656*t + 35776) (by omega),
    s_val (46656*t + 35776) (5832*t + 4472) (by omega),
    s_val (5832*t + 4472) (729*t + 559) (by omega)]
  omega

lemma d3145 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3145) < 4096*t + 3145 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3145) (36864*t + 28312) (by omega),
    s_val (36864*t + 28312) (4608*t + 3539) (by omega),
    s_val (4608*t + 3539) (41472*t + 31856) (by omega),
    s_val (41472*t + 31856) (5184*t + 3982) (by omega),
    s_val (5184*t + 3982) (46656*t + 35840) (by omega),
    s_val (46656*t + 35840) (5832*t + 4480) (by omega),
    s_val (5832*t + 4480) (729*t + 560) (by omega)]
  omega

lemma d3151 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3151) < 4096*t + 3151 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3151) (36864*t + 28360) (by omega),
    s_val (36864*t + 28360) (4608*t + 3545) (by omega),
    s_val (4608*t + 3545) (41472*t + 31912) (by omega),
    s_val (41472*t + 31912) (5184*t + 3989) (by omega),
    s_val (5184*t + 3989) (46656*t + 35904) (by omega),
    s_val (46656*t + 35904) (5832*t + 4488) (by omega),
    s_val (5832*t + 4488) (729*t + 561) (by omega)]
  omega

lemma d3162 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3162) < 4096*t + 3162 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3162) (36864*t + 28464) (by omega),
    s_val (36864*t + 28464) (4608*t + 3558) (by omega),
    s_val (4608*t + 3558) (41472*t + 32024) (by omega),
    s_val (41472*t + 32024) (5184*t + 4003) (by omega),
    s_val (5184*t + 4003) (46656*t + 36032) (by omega),
    s_val (46656*t + 36032) (5832*t + 4504) (by omega),
    s_val (5832*t + 4504) (729*t + 563) (by omega)]
  omega

lemma d3173 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3173) < 4096*t + 3173 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3173) (36864*t + 28560) (by omega),
    s_val (36864*t + 28560) (4608*t + 3570) (by omega),
    s_val (4608*t + 3570) (41472*t + 32136) (by omega),
    s_val (41472*t + 32136) (5184*t + 4017) (by omega),
    s_val (5184*t + 4017) (46656*t + 36160) (by omega),
    s_val (46656*t + 36160) (5832*t + 4520) (by omega),
    s_val (5832*t + 4520) (729*t + 565) (by omega)]
  omega

lemma d3191 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3191) < 4096*t + 3191 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3191) (36864*t + 28720) (by omega),
    s_val (36864*t + 28720) (4608*t + 3590) (by omega),
    s_val (4608*t + 3590) (41472*t + 32312) (by omega),
    s_val (41472*t + 32312) (5184*t + 4039) (by omega),
    s_val (5184*t + 4039) (46656*t + 36352) (by omega),
    s_val (46656*t + 36352) (5832*t + 4544) (by omega),
    s_val (5832*t + 4544) (729*t + 568) (by omega)]
  omega

lemma d3196 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3196) < 4096*t + 3196 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3196) (36864*t + 28768) (by omega),
    s_val (36864*t + 28768) (4608*t + 3596) (by omega),
    s_val (4608*t + 3596) (41472*t + 32368) (by omega),
    s_val (41472*t + 32368) (5184*t + 4046) (by omega),
    s_val (5184*t + 4046) (46656*t + 36416) (by omega),
    s_val (46656*t + 36416) (5832*t + 4552) (by omega),
    s_val (5832*t + 4552) (729*t + 569) (by omega)]
  omega

lemma d3201 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3201) < 4096*t + 3201 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3201) (36864*t + 28816) (by omega),
    s_val (36864*t + 28816) (4608*t + 3602) (by omega),
    s_val (4608*t + 3602) (41472*t + 32424) (by omega),
    s_val (41472*t + 32424) (5184*t + 4053) (by omega),
    s_val (5184*t + 4053) (46656*t + 36480) (by omega),
    s_val (46656*t + 36480) (5832*t + 4560) (by omega),
    s_val (5832*t + 4560) (729*t + 570) (by omega)]
  omega

lemma d3213 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3213) < 4096*t + 3213 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3213) (36864*t + 28920) (by omega),
    s_val (36864*t + 28920) (4608*t + 3615) (by omega),
    s_val (4608*t + 3615) (41472*t + 32536) (by omega),
    s_val (41472*t + 32536) (5184*t + 4067) (by omega),
    s_val (5184*t + 4067) (46656*t + 36608) (by omega),
    s_val (46656*t + 36608) (5832*t + 4576) (by omega),
    s_val (5832*t + 4576) (729*t + 572) (by omega)]
  omega

lemma d3218 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3218) < 4096*t + 3218 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3218) (36864*t + 28968) (by omega),
    s_val (36864*t + 28968) (4608*t + 3621) (by omega),
    s_val (4608*t + 3621) (41472*t + 32592) (by omega),
    s_val (41472*t + 32592) (5184*t + 4074) (by omega),
    s_val (5184*t + 4074) (46656*t + 36672) (by omega),
    s_val (46656*t + 36672) (5832*t + 4584) (by omega),
    s_val (5832*t + 4584) (729*t + 573) (by omega)]
  omega

lemma d3241 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3241) < 4096*t + 3241 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3241) (36864*t + 29176) (by omega),
    s_val (36864*t + 29176) (4608*t + 3647) (by omega),
    s_val (4608*t + 3647) (41472*t + 32824) (by omega),
    s_val (41472*t + 32824) (5184*t + 4103) (by omega),
    s_val (5184*t + 4103) (46656*t + 36928) (by omega),
    s_val (46656*t + 36928) (5832*t + 4616) (by omega),
    s_val (5832*t + 4616) (729*t + 577) (by omega)]
  omega

lemma d3247 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3247) < 4096*t + 3247 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3247) (36864*t + 29224) (by omega),
    s_val (36864*t + 29224) (4608*t + 3653) (by omega),
    s_val (4608*t + 3653) (41472*t + 32880) (by omega),
    s_val (41472*t + 32880) (5184*t + 4110) (by omega),
    s_val (5184*t + 4110) (46656*t + 36992) (by omega),
    s_val (46656*t + 36992) (5832*t + 4624) (by omega),
    s_val (5832*t + 4624) (729*t + 578) (by omega)]
  omega

lemma d3252 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3252) < 4096*t + 3252 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3252) (36864*t + 29272) (by omega),
    s_val (36864*t + 29272) (4608*t + 3659) (by omega),
    s_val (4608*t + 3659) (41472*t + 32936) (by omega),
    s_val (41472*t + 32936) (5184*t + 4117) (by omega),
    s_val (5184*t + 4117) (46656*t + 37056) (by omega),
    s_val (46656*t + 37056) (5832*t + 4632) (by omega),
    s_val (5832*t + 4632) (729*t + 579) (by omega)]
  omega

lemma d3257 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3257) < 4096*t + 3257 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3257) (36864*t + 29320) (by omega),
    s_val (36864*t + 29320) (4608*t + 3665) (by omega),
    s_val (4608*t + 3665) (41472*t + 32992) (by omega),
    s_val (41472*t + 32992) (5184*t + 4124) (by omega),
    s_val (5184*t + 4124) (46656*t + 37120) (by omega),
    s_val (46656*t + 37120) (5832*t + 4640) (by omega),
    s_val (5832*t + 4640) (729*t + 580) (by omega)]
  omega

lemma d3269 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3269) < 4096*t + 3269 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3269) (36864*t + 29424) (by omega),
    s_val (36864*t + 29424) (4608*t + 3678) (by omega),
    s_val (4608*t + 3678) (41472*t + 33104) (by omega),
    s_val (41472*t + 33104) (5184*t + 4138) (by omega),
    s_val (5184*t + 4138) (46656*t + 37248) (by omega),
    s_val (46656*t + 37248) (5832*t + 4656) (by omega),
    s_val (5832*t + 4656) (729*t + 582) (by omega)]
  omega

lemma d3274 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3274) < 4096*t + 3274 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3274) (36864*t + 29472) (by omega),
    s_val (36864*t + 29472) (4608*t + 3684) (by omega),
    s_val (4608*t + 3684) (41472*t + 33160) (by omega),
    s_val (41472*t + 33160) (5184*t + 4145) (by omega),
    s_val (5184*t + 4145) (46656*t + 37312) (by omega),
    s_val (46656*t + 37312) (5832*t + 4664) (by omega),
    s_val (5832*t + 4664) (729*t + 583) (by omega)]
  omega

lemma d3297 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3297) < 4096*t + 3297 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3297) (36864*t + 29680) (by omega),
    s_val (36864*t + 29680) (4608*t + 3710) (by omega),
    s_val (4608*t + 3710) (41472*t + 33392) (by omega),
    s_val (41472*t + 33392) (5184*t + 4174) (by omega),
    s_val (5184*t + 4174) (46656*t + 37568) (by omega),
    s_val (46656*t + 37568) (5832*t + 4696) (by omega),
    s_val (5832*t + 4696) (729*t + 587) (by omega)]
  omega

lemma d3303 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3303) < 4096*t + 3303 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3303) (36864*t + 29728) (by omega),
    s_val (36864*t + 29728) (4608*t + 3716) (by omega),
    s_val (4608*t + 3716) (41472*t + 33448) (by omega),
    s_val (41472*t + 33448) (5184*t + 4181) (by omega),
    s_val (5184*t + 4181) (46656*t + 37632) (by omega),
    s_val (46656*t + 37632) (5832*t + 4704) (by omega),
    s_val (5832*t + 4704) (729*t + 588) (by omega)]
  omega

lemma d3308 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3308) < 4096*t + 3308 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3308) (36864*t + 29776) (by omega),
    s_val (36864*t + 29776) (4608*t + 3722) (by omega),
    s_val (4608*t + 3722) (41472*t + 33504) (by omega),
    s_val (41472*t + 33504) (5184*t + 4188) (by omega),
    s_val (5184*t + 4188) (46656*t + 37696) (by omega),
    s_val (46656*t + 37696) (5832*t + 4712) (by omega),
    s_val (5832*t + 4712) (729*t + 589) (by omega)]
  omega

lemma d3325 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3325) < 4096*t + 3325 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3325) (36864*t + 29928) (by omega),
    s_val (36864*t + 29928) (4608*t + 3741) (by omega),
    s_val (4608*t + 3741) (41472*t + 33672) (by omega),
    s_val (41472*t + 33672) (5184*t + 4209) (by omega),
    s_val (5184*t + 4209) (46656*t + 37888) (by omega),
    s_val (46656*t + 37888) (5832*t + 4736) (by omega),
    s_val (5832*t + 4736) (729*t + 592) (by omega)]
  omega

lemma d3348 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3348) < 4096*t + 3348 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3348) (36864*t + 30136) (by omega),
    s_val (36864*t + 30136) (4608*t + 3767) (by omega),
    s_val (4608*t + 3767) (41472*t + 33904) (by omega),
    s_val (41472*t + 33904) (5184*t + 4238) (by omega),
    s_val (5184*t + 4238) (46656*t + 38144) (by omega),
    s_val (46656*t + 38144) (5832*t + 4768) (by omega),
    s_val (5832*t + 4768) (729*t + 596) (by omega)]
  omega

lemma d3353 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3353) < 4096*t + 3353 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3353) (36864*t + 30184) (by omega),
    s_val (36864*t + 30184) (4608*t + 3773) (by omega),
    s_val (4608*t + 3773) (41472*t + 33960) (by omega),
    s_val (41472*t + 33960) (5184*t + 4245) (by omega),
    s_val (5184*t + 4245) (46656*t + 38208) (by omega),
    s_val (46656*t + 38208) (5832*t + 4776) (by omega),
    s_val (5832*t + 4776) (729*t + 597) (by omega)]
  omega

lemma d3359 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3359) < 4096*t + 3359 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3359) (36864*t + 30232) (by omega),
    s_val (36864*t + 30232) (4608*t + 3779) (by omega),
    s_val (4608*t + 3779) (41472*t + 34016) (by omega),
    s_val (41472*t + 34016) (5184*t + 4252) (by omega),
    s_val (5184*t + 4252) (46656*t + 38272) (by omega),
    s_val (46656*t + 38272) (5832*t + 4784) (by omega),
    s_val (5832*t + 4784) (729*t + 598) (by omega)]
  omega

lemma d3364 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3364) < 4096*t + 3364 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3364) (36864*t + 30280) (by omega),
    s_val (36864*t + 30280) (4608*t + 3785) (by omega),
    s_val (4608*t + 3785) (41472*t + 34072) (by omega),
    s_val (41472*t + 34072) (5184*t + 4259) (by omega),
    s_val (5184*t + 4259) (46656*t + 38336) (by omega),
    s_val (46656*t + 38336) (5832*t + 4792) (by omega),
    s_val (5832*t + 4792) (729*t + 599) (by omega)]
  omega

lemma d3404 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3404) < 4096*t + 3404 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3404) (36864*t + 30640) (by omega),
    s_val (36864*t + 30640) (4608*t + 3830) (by omega),
    s_val (4608*t + 3830) (41472*t + 34472) (by omega),
    s_val (41472*t + 34472) (5184*t + 4309) (by omega),
    s_val (5184*t + 4309) (46656*t + 38784) (by omega),
    s_val (46656*t + 38784) (5832*t + 4848) (by omega),
    s_val (5832*t + 4848) (729*t + 606) (by omega)]
  omega

lemma d3409 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3409) < 4096*t + 3409 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3409) (36864*t + 30688) (by omega),
    s_val (36864*t + 30688) (4608*t + 3836) (by omega),
    s_val (4608*t + 3836) (41472*t + 34528) (by omega),
    s_val (41472*t + 34528) (5184*t + 4316) (by omega),
    s_val (5184*t + 4316) (46656*t + 38848) (by omega),
    s_val (46656*t + 38848) (5832*t + 4856) (by omega),
    s_val (5832*t + 4856) (729*t + 607) (by omega)]
  omega

lemma d3415 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3415) < 4096*t + 3415 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3415) (36864*t + 30736) (by omega),
    s_val (36864*t + 30736) (4608*t + 3842) (by omega),
    s_val (4608*t + 3842) (41472*t + 34584) (by omega),
    s_val (41472*t + 34584) (5184*t + 4323) (by omega),
    s_val (5184*t + 4323) (46656*t + 38912) (by omega),
    s_val (46656*t + 38912) (5832*t + 4864) (by omega),
    s_val (5832*t + 4864) (729*t + 608) (by omega)]
  omega

lemma d3426 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3426) < 4096*t + 3426 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3426) (36864*t + 30840) (by omega),
    s_val (36864*t + 30840) (4608*t + 3855) (by omega),
    s_val (4608*t + 3855) (41472*t + 34696) (by omega),
    s_val (41472*t + 34696) (5184*t + 4337) (by omega),
    s_val (5184*t + 4337) (46656*t + 39040) (by omega),
    s_val (46656*t + 39040) (5832*t + 4880) (by omega),
    s_val (5832*t + 4880) (729*t + 610) (by omega)]
  omega

lemma d3443 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3443) < 4096*t + 3443 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3443) (36864*t + 30992) (by omega),
    s_val (36864*t + 30992) (4608*t + 3874) (by omega),
    s_val (4608*t + 3874) (41472*t + 34872) (by omega),
    s_val (41472*t + 34872) (5184*t + 4359) (by omega),
    s_val (5184*t + 4359) (46656*t + 39232) (by omega),
    s_val (46656*t + 39232) (5832*t + 4904) (by omega),
    s_val (5832*t + 4904) (729*t + 613) (by omega)]
  omega

lemma d3455 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3455) < 4096*t + 3455 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3455) (36864*t + 31096) (by omega),
    s_val (36864*t + 31096) (4608*t + 3887) (by omega),
    s_val (4608*t + 3887) (41472*t + 34984) (by omega),
    s_val (41472*t + 34984) (5184*t + 4373) (by omega),
    s_val (5184*t + 4373) (46656*t + 39360) (by omega),
    s_val (46656*t + 39360) (5832*t + 4920) (by omega),
    s_val (5832*t + 4920) (729*t + 615) (by omega)]
  omega

lemma d3460 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3460) < 4096*t + 3460 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3460) (36864*t + 31144) (by omega),
    s_val (36864*t + 31144) (4608*t + 3893) (by omega),
    s_val (4608*t + 3893) (41472*t + 35040) (by omega),
    s_val (41472*t + 35040) (5184*t + 4380) (by omega),
    s_val (5184*t + 4380) (46656*t + 39424) (by omega),
    s_val (46656*t + 39424) (5832*t + 4928) (by omega),
    s_val (5832*t + 4928) (729*t + 616) (by omega)]
  omega

lemma d3465 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3465) < 4096*t + 3465 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3465) (36864*t + 31192) (by omega),
    s_val (36864*t + 31192) (4608*t + 3899) (by omega),
    s_val (4608*t + 3899) (41472*t + 35096) (by omega),
    s_val (41472*t + 35096) (5184*t + 4387) (by omega),
    s_val (5184*t + 4387) (46656*t + 39488) (by omega),
    s_val (46656*t + 39488) (5832*t + 4936) (by omega),
    s_val (5832*t + 4936) (729*t + 617) (by omega)]
  omega

lemma d3471 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3471) < 4096*t + 3471 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3471) (36864*t + 31240) (by omega),
    s_val (36864*t + 31240) (4608*t + 3905) (by omega),
    s_val (4608*t + 3905) (41472*t + 35152) (by omega),
    s_val (41472*t + 35152) (5184*t + 4394) (by omega),
    s_val (5184*t + 4394) (46656*t + 39552) (by omega),
    s_val (46656*t + 39552) (5832*t + 4944) (by omega),
    s_val (5832*t + 4944) (729*t + 618) (by omega)]
  omega

lemma d3494 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3494) < 4096*t + 3494 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3494) (36864*t + 31448) (by omega),
    s_val (36864*t + 31448) (4608*t + 3931) (by omega),
    s_val (4608*t + 3931) (41472*t + 35384) (by omega),
    s_val (41472*t + 35384) (5184*t + 4423) (by omega),
    s_val (5184*t + 4423) (46656*t + 39808) (by omega),
    s_val (46656*t + 39808) (5832*t + 4976) (by omega),
    s_val (5832*t + 4976) (729*t + 622) (by omega)]
  omega

lemma d3499 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3499) < 4096*t + 3499 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3499) (36864*t + 31496) (by omega),
    s_val (36864*t + 31496) (4608*t + 3937) (by omega),
    s_val (4608*t + 3937) (41472*t + 35440) (by omega),
    s_val (41472*t + 35440) (5184*t + 4430) (by omega),
    s_val (5184*t + 4430) (46656*t + 39872) (by omega),
    s_val (46656*t + 39872) (5832*t + 4984) (by omega),
    s_val (5832*t + 4984) (729*t + 623) (by omega)]
  omega

lemma d3511 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3511) < 4096*t + 3511 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3511) (36864*t + 31600) (by omega),
    s_val (36864*t + 31600) (4608*t + 3950) (by omega),
    s_val (4608*t + 3950) (41472*t + 35552) (by omega),
    s_val (41472*t + 35552) (5184*t + 4444) (by omega),
    s_val (5184*t + 4444) (46656*t + 40000) (by omega),
    s_val (46656*t + 40000) (5832*t + 5000) (by omega),
    s_val (5832*t + 5000) (729*t + 625) (by omega)]
  omega

lemma d3516 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3516) < 4096*t + 3516 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3516) (36864*t + 31648) (by omega),
    s_val (36864*t + 31648) (4608*t + 3956) (by omega),
    s_val (4608*t + 3956) (41472*t + 35608) (by omega),
    s_val (41472*t + 35608) (5184*t + 4451) (by omega),
    s_val (5184*t + 4451) (46656*t + 40064) (by omega),
    s_val (46656*t + 40064) (5832*t + 5008) (by omega),
    s_val (5832*t + 5008) (729*t + 626) (by omega)]
  omega

lemma d3521 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3521) < 4096*t + 3521 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3521) (36864*t + 31696) (by omega),
    s_val (36864*t + 31696) (4608*t + 3962) (by omega),
    s_val (4608*t + 3962) (41472*t + 35664) (by omega),
    s_val (41472*t + 35664) (5184*t + 4458) (by omega),
    s_val (5184*t + 4458) (46656*t + 40128) (by omega),
    s_val (46656*t + 40128) (5832*t + 5016) (by omega),
    s_val (5832*t + 5016) (729*t + 627) (by omega)]
  omega

lemma d3550 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3550) < 4096*t + 3550 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3550) (36864*t + 31952) (by omega),
    s_val (36864*t + 31952) (4608*t + 3994) (by omega),
    s_val (4608*t + 3994) (41472*t + 35952) (by omega),
    s_val (41472*t + 35952) (5184*t + 4494) (by omega),
    s_val (5184*t + 4494) (46656*t + 40448) (by omega),
    s_val (46656*t + 40448) (5832*t + 5056) (by omega),
    s_val (5832*t + 5056) (729*t + 632) (by omega)]
  omega

lemma d3561 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3561) < 4096*t + 3561 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3561) (36864*t + 32056) (by omega),
    s_val (36864*t + 32056) (4608*t + 4007) (by omega),
    s_val (4608*t + 4007) (41472*t + 36064) (by omega),
    s_val (41472*t + 36064) (5184*t + 4508) (by omega),
    s_val (5184*t + 4508) (46656*t + 40576) (by omega),
    s_val (46656*t + 40576) (5832*t + 5072) (by omega),
    s_val (5832*t + 5072) (729*t + 634) (by omega)]
  omega

lemma d3567 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3567) < 4096*t + 3567 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3567) (36864*t + 32104) (by omega),
    s_val (36864*t + 32104) (4608*t + 4013) (by omega),
    s_val (4608*t + 4013) (41472*t + 36120) (by omega),
    s_val (41472*t + 36120) (5184*t + 4515) (by omega),
    s_val (5184*t + 4515) (46656*t + 40640) (by omega),
    s_val (46656*t + 40640) (5832*t + 5080) (by omega),
    s_val (5832*t + 5080) (729*t + 635) (by omega)]
  omega

lemma d3572 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3572) < 4096*t + 3572 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3572) (36864*t + 32152) (by omega),
    s_val (36864*t + 32152) (4608*t + 4019) (by omega),
    s_val (4608*t + 4019) (41472*t + 36176) (by omega),
    s_val (41472*t + 36176) (5184*t + 4522) (by omega),
    s_val (5184*t + 4522) (46656*t + 40704) (by omega),
    s_val (46656*t + 40704) (5832*t + 5088) (by omega),
    s_val (5832*t + 5088) (729*t + 636) (by omega)]
  omega

lemma d3577 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3577) < 4096*t + 3577 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3577) (36864*t + 32200) (by omega),
    s_val (36864*t + 32200) (4608*t + 4025) (by omega),
    s_val (4608*t + 4025) (41472*t + 36232) (by omega),
    s_val (41472*t + 36232) (5184*t + 4529) (by omega),
    s_val (5184*t + 4529) (46656*t + 40768) (by omega),
    s_val (46656*t + 40768) (5832*t + 5096) (by omega),
    s_val (5832*t + 5096) (729*t + 637) (by omega)]
  omega

lemma d3595 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3595) < 4096*t + 3595 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3595) (36864*t + 32360) (by omega),
    s_val (36864*t + 32360) (4608*t + 4045) (by omega),
    s_val (4608*t + 4045) (41472*t + 36408) (by omega),
    s_val (41472*t + 36408) (5184*t + 4551) (by omega),
    s_val (5184*t + 4551) (46656*t + 40960) (by omega),
    s_val (46656*t + 40960) (5832*t + 5120) (by omega),
    s_val (5832*t + 5120) (729*t + 640) (by omega)]
  omega

lemma d3606 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3606) < 4096*t + 3606 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3606) (36864*t + 32456) (by omega),
    s_val (36864*t + 32456) (4608*t + 4057) (by omega),
    s_val (4608*t + 4057) (41472*t + 36520) (by omega),
    s_val (41472*t + 36520) (5184*t + 4565) (by omega),
    s_val (5184*t + 4565) (46656*t + 41088) (by omega),
    s_val (46656*t + 41088) (5832*t + 5136) (by omega),
    s_val (5832*t + 5136) (729*t + 642) (by omega)]
  omega

lemma d3617 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3617) < 4096*t + 3617 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3617) (36864*t + 32560) (by omega),
    s_val (36864*t + 32560) (4608*t + 4070) (by omega),
    s_val (4608*t + 4070) (41472*t + 36632) (by omega),
    s_val (41472*t + 36632) (5184*t + 4579) (by omega),
    s_val (5184*t + 4579) (46656*t + 41216) (by omega),
    s_val (46656*t + 41216) (5832*t + 5152) (by omega),
    s_val (5832*t + 5152) (729*t + 644) (by omega)]
  omega

lemma d3623 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3623) < 4096*t + 3623 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3623) (36864*t + 32608) (by omega),
    s_val (36864*t + 32608) (4608*t + 4076) (by omega),
    s_val (4608*t + 4076) (41472*t + 36688) (by omega),
    s_val (41472*t + 36688) (5184*t + 4586) (by omega),
    s_val (5184*t + 4586) (46656*t + 41280) (by omega),
    s_val (46656*t + 41280) (5832*t + 5160) (by omega),
    s_val (5832*t + 5160) (729*t + 645) (by omega)]
  omega

lemma d3628 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3628) < 4096*t + 3628 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3628) (36864*t + 32656) (by omega),
    s_val (36864*t + 32656) (4608*t + 4082) (by omega),
    s_val (4608*t + 4082) (41472*t + 36744) (by omega),
    s_val (41472*t + 36744) (5184*t + 4593) (by omega),
    s_val (5184*t + 4593) (46656*t + 41344) (by omega),
    s_val (46656*t + 41344) (5832*t + 5168) (by omega),
    s_val (5832*t + 5168) (729*t + 646) (by omega)]
  omega

lemma d3646 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3646) < 4096*t + 3646 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3646) (36864*t + 32816) (by omega),
    s_val (36864*t + 32816) (4608*t + 4102) (by omega),
    s_val (4608*t + 4102) (41472*t + 36920) (by omega),
    s_val (41472*t + 36920) (5184*t + 4615) (by omega),
    s_val (5184*t + 4615) (46656*t + 41536) (by omega),
    s_val (46656*t + 41536) (5832*t + 5192) (by omega),
    s_val (5832*t + 5192) (729*t + 649) (by omega)]
  omega

lemma d3651 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3651) < 4096*t + 3651 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3651) (36864*t + 32864) (by omega),
    s_val (36864*t + 32864) (4608*t + 4108) (by omega),
    s_val (4608*t + 4108) (41472*t + 36976) (by omega),
    s_val (41472*t + 36976) (5184*t + 4622) (by omega),
    s_val (5184*t + 4622) (46656*t + 41600) (by omega),
    s_val (46656*t + 41600) (5832*t + 5200) (by omega),
    s_val (5832*t + 5200) (729*t + 650) (by omega)]
  omega

lemma d3668 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3668) < 4096*t + 3668 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3668) (36864*t + 33016) (by omega),
    s_val (36864*t + 33016) (4608*t + 4127) (by omega),
    s_val (4608*t + 4127) (41472*t + 37144) (by omega),
    s_val (41472*t + 37144) (5184*t + 4643) (by omega),
    s_val (5184*t + 4643) (46656*t + 41792) (by omega),
    s_val (46656*t + 41792) (5832*t + 5224) (by omega),
    s_val (5832*t + 5224) (729*t + 653) (by omega)]
  omega

lemma d3673 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3673) < 4096*t + 3673 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3673) (36864*t + 33064) (by omega),
    s_val (36864*t + 33064) (4608*t + 4133) (by omega),
    s_val (4608*t + 4133) (41472*t + 37200) (by omega),
    s_val (41472*t + 37200) (5184*t + 4650) (by omega),
    s_val (5184*t + 4650) (46656*t + 41856) (by omega),
    s_val (46656*t + 41856) (5832*t + 5232) (by omega),
    s_val (5832*t + 5232) (729*t + 654) (by omega)]
  omega

lemma d3679 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3679) < 4096*t + 3679 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3679) (36864*t + 33112) (by omega),
    s_val (36864*t + 33112) (4608*t + 4139) (by omega),
    s_val (4608*t + 4139) (41472*t + 37256) (by omega),
    s_val (41472*t + 37256) (5184*t + 4657) (by omega),
    s_val (5184*t + 4657) (46656*t + 41920) (by omega),
    s_val (46656*t + 41920) (5832*t + 5240) (by omega),
    s_val (5832*t + 5240) (729*t + 655) (by omega)]
  omega

lemma d3702 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3702) < 4096*t + 3702 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3702) (36864*t + 33320) (by omega),
    s_val (36864*t + 33320) (4608*t + 4165) (by omega),
    s_val (4608*t + 4165) (41472*t + 37488) (by omega),
    s_val (41472*t + 37488) (5184*t + 4686) (by omega),
    s_val (5184*t + 4686) (46656*t + 42176) (by omega),
    s_val (46656*t + 42176) (5832*t + 5272) (by omega),
    s_val (5832*t + 5272) (729*t + 659) (by omega)]
  omega

lemma d3707 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3707) < 4096*t + 3707 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3707) (36864*t + 33368) (by omega),
    s_val (36864*t + 33368) (4608*t + 4171) (by omega),
    s_val (4608*t + 4171) (41472*t + 37544) (by omega),
    s_val (41472*t + 37544) (5184*t + 4693) (by omega),
    s_val (5184*t + 4693) (46656*t + 42240) (by omega),
    s_val (46656*t + 42240) (5832*t + 5280) (by omega),
    s_val (5832*t + 5280) (729*t + 660) (by omega)]
  omega

lemma d3724 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3724) < 4096*t + 3724 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3724) (36864*t + 33520) (by omega),
    s_val (36864*t + 33520) (4608*t + 4190) (by omega),
    s_val (4608*t + 4190) (41472*t + 37712) (by omega),
    s_val (41472*t + 37712) (5184*t + 4714) (by omega),
    s_val (5184*t + 4714) (46656*t + 42432) (by omega),
    s_val (46656*t + 42432) (5832*t + 5304) (by omega),
    s_val (5832*t + 5304) (729*t + 663) (by omega)]
  omega

lemma d3729 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3729) < 4096*t + 3729 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3729) (36864*t + 33568) (by omega),
    s_val (36864*t + 33568) (4608*t + 4196) (by omega),
    s_val (4608*t + 4196) (41472*t + 37768) (by omega),
    s_val (41472*t + 37768) (5184*t + 4721) (by omega),
    s_val (5184*t + 4721) (46656*t + 42496) (by omega),
    s_val (46656*t + 42496) (5832*t + 5312) (by omega),
    s_val (5832*t + 5312) (729*t + 664) (by omega)]
  omega

lemma d3758 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3758) < 4096*t + 3758 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3758) (36864*t + 33824) (by omega),
    s_val (36864*t + 33824) (4608*t + 4228) (by omega),
    s_val (4608*t + 4228) (41472*t + 38056) (by omega),
    s_val (41472*t + 38056) (5184*t + 4757) (by omega),
    s_val (5184*t + 4757) (46656*t + 42816) (by omega),
    s_val (46656*t + 42816) (5832*t + 5352) (by omega),
    s_val (5832*t + 5352) (729*t + 669) (by omega)]
  omega

lemma d3763 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3763) < 4096*t + 3763 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3763) (36864*t + 33872) (by omega),
    s_val (36864*t + 33872) (4608*t + 4234) (by omega),
    s_val (4608*t + 4234) (41472*t + 38112) (by omega),
    s_val (41472*t + 38112) (5184*t + 4764) (by omega),
    s_val (5184*t + 4764) (46656*t + 42880) (by omega),
    s_val (46656*t + 42880) (5832*t + 5360) (by omega),
    s_val (5832*t + 5360) (729*t + 670) (by omega)]
  omega

lemma d3775 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3775) < 4096*t + 3775 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3775) (36864*t + 33976) (by omega),
    s_val (36864*t + 33976) (4608*t + 4247) (by omega),
    s_val (4608*t + 4247) (41472*t + 38224) (by omega),
    s_val (41472*t + 38224) (5184*t + 4778) (by omega),
    s_val (5184*t + 4778) (46656*t + 43008) (by omega),
    s_val (46656*t + 43008) (5832*t + 5376) (by omega),
    s_val (5832*t + 5376) (729*t + 672) (by omega)]
  omega

lemma d3780 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3780) < 4096*t + 3780 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3780) (36864*t + 34024) (by omega),
    s_val (36864*t + 34024) (4608*t + 4253) (by omega),
    s_val (4608*t + 4253) (41472*t + 38280) (by omega),
    s_val (41472*t + 38280) (5184*t + 4785) (by omega),
    s_val (5184*t + 4785) (46656*t + 43072) (by omega),
    s_val (46656*t + 43072) (5832*t + 5384) (by omega),
    s_val (5832*t + 5384) (729*t + 673) (by omega)]
  omega

lemma d3803 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3803) < 4096*t + 3803 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3803) (36864*t + 34232) (by omega),
    s_val (36864*t + 34232) (4608*t + 4279) (by omega),
    s_val (4608*t + 4279) (41472*t + 38512) (by omega),
    s_val (41472*t + 38512) (5184*t + 4814) (by omega),
    s_val (5184*t + 4814) (46656*t + 43328) (by omega),
    s_val (46656*t + 43328) (5832*t + 5416) (by omega),
    s_val (5832*t + 5416) (729*t + 677) (by omega)]
  omega

lemma d3814 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3814) < 4096*t + 3814 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3814) (36864*t + 34328) (by omega),
    s_val (36864*t + 34328) (4608*t + 4291) (by omega),
    s_val (4608*t + 4291) (41472*t + 38624) (by omega),
    s_val (41472*t + 38624) (5184*t + 4828) (by omega),
    s_val (5184*t + 4828) (46656*t + 43456) (by omega),
    s_val (46656*t + 43456) (5832*t + 5432) (by omega),
    s_val (5832*t + 5432) (729*t + 679) (by omega)]
  omega

lemma d3819 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3819) < 4096*t + 3819 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3819) (36864*t + 34376) (by omega),
    s_val (36864*t + 34376) (4608*t + 4297) (by omega),
    s_val (4608*t + 4297) (41472*t + 38680) (by omega),
    s_val (41472*t + 38680) (5184*t + 4835) (by omega),
    s_val (5184*t + 4835) (46656*t + 43520) (by omega),
    s_val (46656*t + 43520) (5832*t + 5440) (by omega),
    s_val (5832*t + 5440) (729*t + 680) (by omega)]
  omega

lemma d3831 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3831) < 4096*t + 3831 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3831) (36864*t + 34480) (by omega),
    s_val (36864*t + 34480) (4608*t + 4310) (by omega),
    s_val (4608*t + 4310) (41472*t + 38792) (by omega),
    s_val (41472*t + 38792) (5184*t + 4849) (by omega),
    s_val (5184*t + 4849) (46656*t + 43648) (by omega),
    s_val (46656*t + 43648) (5832*t + 5456) (by omega),
    s_val (5832*t + 5456) (729*t + 682) (by omega)]
  omega

lemma d3859 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3859) < 4096*t + 3859 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3859) (36864*t + 34736) (by omega),
    s_val (36864*t + 34736) (4608*t + 4342) (by omega),
    s_val (4608*t + 4342) (41472*t + 39080) (by omega),
    s_val (41472*t + 39080) (5184*t + 4885) (by omega),
    s_val (5184*t + 4885) (46656*t + 43968) (by omega),
    s_val (46656*t + 43968) (5832*t + 5496) (by omega),
    s_val (5832*t + 5496) (729*t + 687) (by omega)]
  omega

lemma d3870 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3870) < 4096*t + 3870 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3870) (36864*t + 34832) (by omega),
    s_val (36864*t + 34832) (4608*t + 4354) (by omega),
    s_val (4608*t + 4354) (41472*t + 39192) (by omega),
    s_val (41472*t + 39192) (5184*t + 4899) (by omega),
    s_val (5184*t + 4899) (46656*t + 44096) (by omega),
    s_val (46656*t + 44096) (5832*t + 5512) (by omega),
    s_val (5832*t + 5512) (729*t + 689) (by omega)]
  omega

lemma d3881 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3881) < 4096*t + 3881 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3881) (36864*t + 34936) (by omega),
    s_val (36864*t + 34936) (4608*t + 4367) (by omega),
    s_val (4608*t + 4367) (41472*t + 39304) (by omega),
    s_val (41472*t + 39304) (5184*t + 4913) (by omega),
    s_val (5184*t + 4913) (46656*t + 44224) (by omega),
    s_val (46656*t + 44224) (5832*t + 5528) (by omega),
    s_val (5832*t + 5528) (729*t + 691) (by omega)]
  omega

lemma d3898 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3898) < 4096*t + 3898 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3898) (36864*t + 35088) (by omega),
    s_val (36864*t + 35088) (4608*t + 4386) (by omega),
    s_val (4608*t + 4386) (41472*t + 39480) (by omega),
    s_val (41472*t + 39480) (5184*t + 4935) (by omega),
    s_val (5184*t + 4935) (46656*t + 44416) (by omega),
    s_val (46656*t + 44416) (5832*t + 5552) (by omega),
    s_val (5832*t + 5552) (729*t + 694) (by omega)]
  omega

lemma d3910 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3910) < 4096*t + 3910 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3910) (36864*t + 35192) (by omega),
    s_val (36864*t + 35192) (4608*t + 4399) (by omega),
    s_val (4608*t + 4399) (41472*t + 39592) (by omega),
    s_val (41472*t + 39592) (5184*t + 4949) (by omega),
    s_val (5184*t + 4949) (46656*t + 44544) (by omega),
    s_val (46656*t + 44544) (5832*t + 5568) (by omega),
    s_val (5832*t + 5568) (729*t + 696) (by omega)]
  omega

lemma d3915 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3915) < 4096*t + 3915 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3915) (36864*t + 35240) (by omega),
    s_val (36864*t + 35240) (4608*t + 4405) (by omega),
    s_val (4608*t + 4405) (41472*t + 39648) (by omega),
    s_val (41472*t + 39648) (5184*t + 4956) (by omega),
    s_val (5184*t + 4956) (46656*t + 44608) (by omega),
    s_val (46656*t + 44608) (5832*t + 5576) (by omega),
    s_val (5832*t + 5576) (729*t + 697) (by omega)]
  omega

lemma d3926 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3926) < 4096*t + 3926 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3926) (36864*t + 35336) (by omega),
    s_val (36864*t + 35336) (4608*t + 4417) (by omega),
    s_val (4608*t + 4417) (41472*t + 39760) (by omega),
    s_val (41472*t + 39760) (5184*t + 4970) (by omega),
    s_val (5184*t + 4970) (46656*t + 44736) (by omega),
    s_val (46656*t + 44736) (5832*t + 5592) (by omega),
    s_val (5832*t + 5592) (729*t + 699) (by omega)]
  omega

lemma d3949 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3949) < 4096*t + 3949 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3949) (36864*t + 35544) (by omega),
    s_val (36864*t + 35544) (4608*t + 4443) (by omega),
    s_val (4608*t + 4443) (41472*t + 39992) (by omega),
    s_val (41472*t + 39992) (5184*t + 4999) (by omega),
    s_val (5184*t + 4999) (46656*t + 44992) (by omega),
    s_val (46656*t + 44992) (5832*t + 5624) (by omega),
    s_val (5832*t + 5624) (729*t + 703) (by omega)]
  omega

lemma d3954 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3954) < 4096*t + 3954 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3954) (36864*t + 35592) (by omega),
    s_val (36864*t + 35592) (4608*t + 4449) (by omega),
    s_val (4608*t + 4449) (41472*t + 40048) (by omega),
    s_val (41472*t + 40048) (5184*t + 5006) (by omega),
    s_val (5184*t + 5006) (46656*t + 45056) (by omega),
    s_val (46656*t + 45056) (5832*t + 5632) (by omega),
    s_val (5832*t + 5632) (729*t + 704) (by omega)]
  omega

lemma d3966 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3966) < 4096*t + 3966 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3966) (36864*t + 35696) (by omega),
    s_val (36864*t + 35696) (4608*t + 4462) (by omega),
    s_val (4608*t + 4462) (41472*t + 40160) (by omega),
    s_val (41472*t + 40160) (5184*t + 5020) (by omega),
    s_val (5184*t + 5020) (46656*t + 45184) (by omega),
    s_val (46656*t + 45184) (5832*t + 5648) (by omega),
    s_val (5832*t + 5648) (729*t + 706) (by omega)]
  omega

lemma d3971 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 3971) < 4096*t + 3971 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 3971) (36864*t + 35744) (by omega),
    s_val (36864*t + 35744) (4608*t + 4468) (by omega),
    s_val (4608*t + 4468) (41472*t + 40216) (by omega),
    s_val (41472*t + 40216) (5184*t + 5027) (by omega),
    s_val (5184*t + 5027) (46656*t + 45248) (by omega),
    s_val (46656*t + 45248) (5832*t + 5656) (by omega),
    s_val (5832*t + 5656) (729*t + 707) (by omega)]
  omega

lemma d4005 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 4005) < 4096*t + 4005 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 4005) (36864*t + 36048) (by omega),
    s_val (36864*t + 36048) (4608*t + 4506) (by omega),
    s_val (4608*t + 4506) (41472*t + 40560) (by omega),
    s_val (41472*t + 40560) (5184*t + 5070) (by omega),
    s_val (5184*t + 5070) (46656*t + 45632) (by omega),
    s_val (46656*t + 45632) (5832*t + 5704) (by omega),
    s_val (5832*t + 5704) (729*t + 713) (by omega)]
  omega

lemma d4022 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 4022) < 4096*t + 4022 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 4022) (36864*t + 36200) (by omega),
    s_val (36864*t + 36200) (4608*t + 4525) (by omega),
    s_val (4608*t + 4525) (41472*t + 40728) (by omega),
    s_val (41472*t + 40728) (5184*t + 5091) (by omega),
    s_val (5184*t + 5091) (46656*t + 45824) (by omega),
    s_val (46656*t + 45824) (5832*t + 5728) (by omega),
    s_val (5832*t + 5728) (729*t + 716) (by omega)]
  omega

lemma d4027 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 4027) < 4096*t + 4027 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 4027) (36864*t + 36248) (by omega),
    s_val (36864*t + 36248) (4608*t + 4531) (by omega),
    s_val (4608*t + 4531) (41472*t + 40784) (by omega),
    s_val (41472*t + 40784) (5184*t + 5098) (by omega),
    s_val (5184*t + 5098) (46656*t + 45888) (by omega),
    s_val (46656*t + 45888) (5832*t + 5736) (by omega),
    s_val (5832*t + 5736) (729*t + 717) (by omega)]
  omega

lemma d4050 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 4050) < 4096*t + 4050 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 4050) (36864*t + 36456) (by omega),
    s_val (36864*t + 36456) (4608*t + 4557) (by omega),
    s_val (4608*t + 4557) (41472*t + 41016) (by omega),
    s_val (41472*t + 41016) (5184*t + 5127) (by omega),
    s_val (5184*t + 5127) (46656*t + 46144) (by omega),
    s_val (46656*t + 46144) (5832*t + 5768) (by omega),
    s_val (5832*t + 5768) (729*t + 721) (by omega)]
  omega

lemma d4061 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 4061) < 4096*t + 4061 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 4061) (36864*t + 36552) (by omega),
    s_val (36864*t + 36552) (4608*t + 4569) (by omega),
    s_val (4608*t + 4569) (41472*t + 41128) (by omega),
    s_val (41472*t + 41128) (5184*t + 5141) (by omega),
    s_val (5184*t + 5141) (46656*t + 46272) (by omega),
    s_val (46656*t + 46272) (5832*t + 5784) (by omega),
    s_val (5832*t + 5784) (729*t + 723) (by omega)]
  omega

lemma d4078 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 4078) < 4096*t + 4078 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 4078) (36864*t + 36704) (by omega),
    s_val (36864*t + 36704) (4608*t + 4588) (by omega),
    s_val (4608*t + 4588) (41472*t + 41296) (by omega),
    s_val (41472*t + 41296) (5184*t + 5162) (by omega),
    s_val (5184*t + 5162) (46656*t + 46464) (by omega),
    s_val (46656*t + 46464) (5832*t + 5808) (by omega),
    s_val (5832*t + 5808) (729*t + 726) (by omega)]
  omega

lemma d4083 (t : ℕ) : ∃ k, (f^[k]) (4096*t + 4083) < 4096*t + 4083 := by
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (4096*t + 4083) (36864*t + 36752) (by omega),
    s_val (36864*t + 36752) (4608*t + 4594) (by omega),
    s_val (4608*t + 4594) (41472*t + 41352) (by omega),
    s_val (41472*t + 41352) (5184*t + 5169) (by omega),
    s_val (5184*t + 5169) (46656*t + 46528) (by omega),
    s_val (46656*t + 46528) (5832*t + 5816) (by omega),
    s_val (5832*t + 5816) (729*t + 727) (by omega)]
  omega
lemma L (S R t r : ℕ) (hSR : 512 * S + R = 4096*t + r)
    (h : ∃ k, (f^[k]) (512 * S + R) < 512 * S + R) :
    ∃ k, (f^[k]) (4096*t + r) < 4096*t + r := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rwa [hSR] at hk⟩
lemma b0 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 0 ≤ r) (hr2 : r < 128) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1) % 4096 = 1 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2) % 4096 = 2 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3) % 4096 = 3 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4) % 4096 = 4 by omega]; decide)
  · exact d5 t
  · exact L (8*t + 0) 6 t 6 (by omega) (d6 (8*t + 0))
  · exact L (8*t + 0) 7 t 7 (by omega) (d7 (8*t + 0))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 9) % 4096 = 9 by omega]; decide)
  · exact d10 t
  · exact h1 _ hy (by rw [show (4096*t + 11) % 4096 = 11 by omega]; decide)
  · exact L (8*t + 0) 12 t 12 (by omega) (d12 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 13) % 4096 = 13 by omega]; decide)
  · exact L (8*t + 0) 14 t 14 (by omega) (d14 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 15) % 4096 = 15 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 17) % 4096 = 17 by omega]; decide)
  · exact L (8*t + 0) 18 t 18 (by omega) (d18 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 19) % 4096 = 19 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 20) % 4096 = 20 by omega]; decide)
  · exact L (8*t + 0) 21 t 21 (by omega) (d21 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 22) % 4096 = 22 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 23) % 4096 = 23 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 25) % 4096 = 25 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 26) % 4096 = 26 by omega]; decide)
  · exact d27 t
  · exact L (8*t + 0) 28 t 28 (by omega) (d28 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 29) % 4096 = 29 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 30) % 4096 = 30 by omega]; decide)
  · exact L (8*t + 0) 31 t 31 (by omega) (d31 (8*t + 0))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 33) % 4096 = 33 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 34) % 4096 = 34 by omega]; decide)
  · exact L (8*t + 0) 35 t 35 (by omega) (d35 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 36) % 4096 = 36 by omega]; decide)
  · exact L (8*t + 0) 37 t 37 (by omega) (d37 (8*t + 0))
  · exact d38 t
  · exact h2 _ hy (by rw [show (4096*t + 39) % 4096 = 39 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 41) % 4096 = 41 by omega]; decide)
  · exact L (8*t + 0) 42 t 42 (by omega) (d42 (8*t + 0))
  · exact L (8*t + 0) 43 t 43 (by omega) (d43 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 44) % 4096 = 44 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 45) % 4096 = 45 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 46) % 4096 = 46 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 47) % 4096 = 47 by omega]; decide)
  · omega
  · exact L (8*t + 0) 49 t 49 (by omega) (d49 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 50) % 4096 = 50 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 51) % 4096 = 51 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 52) % 4096 = 52 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 53) % 4096 = 53 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 54) % 4096 = 54 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 55) % 4096 = 55 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 57) % 4096 = 57 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 58) % 4096 = 58 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 59) % 4096 = 59 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 60) % 4096 = 60 by omega]; decide)
  · exact d61 t
  · exact h2 _ hy (by rw [show (4096*t + 62) % 4096 = 62 by omega]; decide)
  · exact L (8*t + 0) 63 t 63 (by omega) (d63 (8*t + 0))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 65) % 4096 = 65 by omega]; decide)
  · exact d66 t
  · exact h1 _ hy (by rw [show (4096*t + 67) % 4096 = 67 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 68) % 4096 = 68 by omega]; decide)
  · exact L (8*t + 0) 69 t 69 (by omega) (d69 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 70) % 4096 = 70 by omega]; decide)
  · exact L (8*t + 0) 71 t 71 (by omega) (d71 (8*t + 0))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 73) % 4096 = 73 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 74) % 4096 = 74 by omega]; decide)
  · exact L (8*t + 0) 75 t 75 (by omega) (d75 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 76) % 4096 = 76 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 77) % 4096 = 77 by omega]; decide)
  · exact L (8*t + 0) 78 t 78 (by omega) (d78 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 79) % 4096 = 79 by omega]; decide)
  · omega
  · exact L (8*t + 0) 81 t 81 (by omega) (d81 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 82) % 4096 = 82 by omega]; decide)
  · exact d83 t
  · exact h1 _ hy (by rw [show (4096*t + 84) % 4096 = 84 by omega]; decide)
  · exact L (8*t + 0) 85 t 85 (by omega) (d85 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 86) % 4096 = 86 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 87) % 4096 = 87 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 89) % 4096 = 89 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 90) % 4096 = 90 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 91) % 4096 = 91 by omega]; decide)
  · exact L (8*t + 0) 92 t 92 (by omega) (d92 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 93) % 4096 = 93 by omega]; decide)
  · exact L (8*t + 0) 94 t 94 (by omega) (d94 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 95) % 4096 = 95 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 97) % 4096 = 97 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 98) % 4096 = 98 by omega]; decide)
  · exact L (8*t + 0) 99 t 99 (by omega) (d99 (8*t + 0))
  · exact L (8*t + 0) 100 t 100 (by omega) (d100 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 101) % 4096 = 101 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 102) % 4096 = 102 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 103) % 4096 = 103 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 105) % 4096 = 105 by omega]; decide)
  · exact L (8*t + 0) 106 t 106 (by omega) (d106 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 107) % 4096 = 107 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 108) % 4096 = 108 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 109) % 4096 = 109 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 110) % 4096 = 110 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 111) % 4096 = 111 by omega]; decide)
  · omega
  · exact L (8*t + 0) 113 t 113 (by omega) (d113 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 114) % 4096 = 114 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 115) % 4096 = 115 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 116) % 4096 = 116 by omega]; decide)
  · exact d117 t
  · exact h2 _ hy (by rw [show (4096*t + 118) % 4096 = 118 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 119) % 4096 = 119 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 121) % 4096 = 121 by omega]; decide)
  · exact d122 t
  · exact h1 _ hy (by rw [show (4096*t + 123) % 4096 = 123 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 124) % 4096 = 124 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 125) % 4096 = 125 by omega]; decide)
  · exact L (8*t + 0) 126 t 126 (by omega) (d126 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 127) % 4096 = 127 by omega]; decide)
lemma b1 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 128 ≤ r) (hr2 : r < 256) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 129) % 4096 = 129 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 130) % 4096 = 130 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 131) % 4096 = 131 by omega]; decide)
  · exact L (8*t + 0) 132 t 132 (by omega) (d132 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 133) % 4096 = 133 by omega]; decide)
  · exact d134 t
  · exact L (8*t + 0) 135 t 135 (by omega) (d135 (8*t + 0))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 137) % 4096 = 137 by omega]; decide)
  · exact L (8*t + 0) 138 t 138 (by omega) (d138 (8*t + 0))
  · exact d139 t
  · exact h1 _ hy (by rw [show (4096*t + 140) % 4096 = 140 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 141) % 4096 = 141 by omega]; decide)
  · exact L (8*t + 0) 142 t 142 (by omega) (d142 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 143) % 4096 = 143 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 145) % 4096 = 145 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 146) % 4096 = 146 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 147) % 4096 = 147 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 148) % 4096 = 148 by omega]; decide)
  · exact L (8*t + 0) 149 t 149 (by omega) (d149 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 150) % 4096 = 150 by omega]; decide)
  · exact L (8*t + 0) 151 t 151 (by omega) (d151 (8*t + 0))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 153) % 4096 = 153 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 154) % 4096 = 154 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 155) % 4096 = 155 by omega]; decide)
  · exact L (8*t + 0) 156 t 156 (by omega) (d156 (8*t + 0))
  · exact L (8*t + 0) 157 t 157 (by omega) (d157 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 158) % 4096 = 158 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 159) % 4096 = 159 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 161) % 4096 = 161 by omega]; decide)
  · exact d162 t
  · exact L (8*t + 0) 163 t 163 (by omega) (d163 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 164) % 4096 = 164 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 165) % 4096 = 165 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 166) % 4096 = 166 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 167) % 4096 = 167 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 169) % 4096 = 169 by omega]; decide)
  · exact L (8*t + 0) 170 t 170 (by omega) (d170 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 171) % 4096 = 171 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 172) % 4096 = 172 by omega]; decide)
  · exact d173 t
  · exact h2 _ hy (by rw [show (4096*t + 174) % 4096 = 174 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 175) % 4096 = 175 by omega]; decide)
  · omega
  · exact L (8*t + 0) 177 t 177 (by omega) (d177 (8*t + 0))
  · exact d178 t
  · exact h1 _ hy (by rw [show (4096*t + 179) % 4096 = 179 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 180) % 4096 = 180 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 181) % 4096 = 181 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 182) % 4096 = 182 by omega]; decide)
  · exact L (8*t + 0) 183 t 183 (by omega) (d183 (8*t + 0))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 185) % 4096 = 185 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 186) % 4096 = 186 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 187) % 4096 = 187 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 188) % 4096 = 188 by omega]; decide)
  · exact L (8*t + 0) 189 t 189 (by omega) (d189 (8*t + 0))
  · exact d190 t
  · exact h2 _ hy (by rw [show (4096*t + 191) % 4096 = 191 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 193) % 4096 = 193 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 194) % 4096 = 194 by omega]; decide)
  · exact L (8*t + 0) 195 t 195 (by omega) (d195 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 196) % 4096 = 196 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 197) % 4096 = 197 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 198) % 4096 = 198 by omega]; decide)
  · exact L (8*t + 0) 199 t 199 (by omega) (d199 (8*t + 0))
  · omega
  · exact L (8*t + 0) 201 t 201 (by omega) (d201 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 202) % 4096 = 202 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 203) % 4096 = 203 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 204) % 4096 = 204 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 205) % 4096 = 205 by omega]; decide)
  · exact L (8*t + 0) 206 t 206 (by omega) (d206 (8*t + 0))
  · exact d207 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 209) % 4096 = 209 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 210) % 4096 = 210 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 211) % 4096 = 211 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 212) % 4096 = 212 by omega]; decide)
  · exact L (8*t + 0) 213 t 213 (by omega) (d213 (8*t + 0))
  · exact L (8*t + 0) 214 t 214 (by omega) (d214 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 215) % 4096 = 215 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 217) % 4096 = 217 by omega]; decide)
  · exact d218 t
  · exact h1 _ hy (by rw [show (4096*t + 219) % 4096 = 219 by omega]; decide)
  · exact L (8*t + 0) 220 t 220 (by omega) (d220 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 221) % 4096 = 221 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 222) % 4096 = 222 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 223) % 4096 = 223 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 225) % 4096 = 225 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 226) % 4096 = 226 by omega]; decide)
  · exact L (8*t + 0) 227 t 227 (by omega) (d227 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 228) % 4096 = 228 by omega]; decide)
  · exact d229 t
  · exact h2 _ hy (by rw [show (4096*t + 230) % 4096 = 230 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 231) % 4096 = 231 by omega]; decide)
  · omega
  · exact L (8*t + 0) 233 t 233 (by omega) (d233 (8*t + 0))
  · exact L (8*t + 0) 234 t 234 (by omega) (d234 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 235) % 4096 = 235 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 236) % 4096 = 236 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 237) % 4096 = 237 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 238) % 4096 = 238 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 239) % 4096 = 239 by omega]; decide)
  · omega
  · exact L (8*t + 0) 241 t 241 (by omega) (d241 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 242) % 4096 = 242 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 243) % 4096 = 243 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 244) % 4096 = 244 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 245) % 4096 = 245 by omega]; decide)
  · exact L (8*t + 0) 246 t 246 (by omega) (d246 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 247) % 4096 = 247 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 249) % 4096 = 249 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 250) % 4096 = 250 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 251) % 4096 = 251 by omega]; decide)
  · exact L (8*t + 0) 252 t 252 (by omega) (d252 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 253) % 4096 = 253 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 254) % 4096 = 254 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 255) % 4096 = 255 by omega]; decide)
lemma b2 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 256 ≤ r) (hr2 : r < 384) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact d257 t
  · exact L (8*t + 0) 258 t 258 (by omega) (d258 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 259) % 4096 = 259 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 260) % 4096 = 260 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 261) % 4096 = 261 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 262) % 4096 = 262 by omega]; decide)
  · exact L (8*t + 0) 263 t 263 (by omega) (d263 (8*t + 0))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 265) % 4096 = 265 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 266) % 4096 = 266 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 267) % 4096 = 267 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 268) % 4096 = 268 by omega]; decide)
  · exact d269 t
  · exact L (8*t + 0) 270 t 270 (by omega) (d270 (8*t + 0))
  · exact L (8*t + 0) 271 t 271 (by omega) (d271 (8*t + 0))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 273) % 4096 = 273 by omega]; decide)
  · exact d274 t
  · exact h1 _ hy (by rw [show (4096*t + 275) % 4096 = 275 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 276) % 4096 = 276 by omega]; decide)
  · exact L (8*t + 0) 277 t 277 (by omega) (d277 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 278) % 4096 = 278 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 279) % 4096 = 279 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 281) % 4096 = 281 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 282) % 4096 = 282 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 283) % 4096 = 283 by omega]; decide)
  · exact L (8*t + 0) 284 t 284 (by omega) (d284 (8*t + 0))
  · exact d285 t
  · exact h2 _ hy (by rw [show (4096*t + 286) % 4096 = 286 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 287) % 4096 = 287 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 289) % 4096 = 289 by omega]; decide)
  · exact L (8*t + 0) 290 t 290 (by omega) (d290 (8*t + 0))
  · exact L (8*t + 0) 291 t 291 (by omega) (d291 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 292) % 4096 = 292 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 293) % 4096 = 293 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 294) % 4096 = 294 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 295) % 4096 = 295 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 297) % 4096 = 297 by omega]; decide)
  · exact L (8*t + 0) 298 t 298 (by omega) (d298 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 299) % 4096 = 299 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 300) % 4096 = 300 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 301) % 4096 = 301 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 302) % 4096 = 302 by omega]; decide)
  · exact L (8*t + 0) 303 t 303 (by omega) (d303 (8*t + 0))
  · omega
  · exact L (8*t + 0) 305 t 305 (by omega) (d305 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 306) % 4096 = 306 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 307) % 4096 = 307 by omega]; decide)
  · exact d308 t
  · exact L (8*t + 0) 309 t 309 (by omega) (d309 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 310) % 4096 = 310 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 311) % 4096 = 311 by omega]; decide)
  · omega
  · exact d313 t
  · exact h1 _ hy (by rw [show (4096*t + 314) % 4096 = 314 by omega]; decide)
  · exact L (8*t + 0) 315 t 315 (by omega) (d315 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 316) % 4096 = 316 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 317) % 4096 = 317 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 318) % 4096 = 318 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 319) % 4096 = 319 by omega]; decide)
  · omega
  · exact L (8*t + 0) 321 t 321 (by omega) (d321 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 322) % 4096 = 322 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 323) % 4096 = 323 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 324) % 4096 = 324 by omega]; decide)
  · exact d325 t
  · exact h2 _ hy (by rw [show (4096*t + 326) % 4096 = 326 by omega]; decide)
  · exact L (8*t + 0) 327 t 327 (by omega) (d327 (8*t + 0))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 329) % 4096 = 329 by omega]; decide)
  · exact d330 t
  · exact h1 _ hy (by rw [show (4096*t + 331) % 4096 = 331 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 332) % 4096 = 332 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 333) % 4096 = 333 by omega]; decide)
  · exact L (8*t + 0) 334 t 334 (by omega) (d334 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 335) % 4096 = 335 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 337) % 4096 = 337 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 338) % 4096 = 338 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 339) % 4096 = 339 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 340) % 4096 = 340 by omega]; decide)
  · exact L (8*t + 0) 341 t 341 (by omega) (d341 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 342) % 4096 = 342 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 343) % 4096 = 343 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 345) % 4096 = 345 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 346) % 4096 = 346 by omega]; decide)
  · exact L (8*t + 0) 347 t 347 (by omega) (d347 (8*t + 0))
  · exact L (8*t + 0) 348 t 348 (by omega) (d348 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 349) % 4096 = 349 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 350) % 4096 = 350 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 351) % 4096 = 351 by omega]; decide)
  · omega
  · exact L (8*t + 0) 353 t 353 (by omega) (d353 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 354) % 4096 = 354 by omega]; decide)
  · exact L (8*t + 0) 355 t 355 (by omega) (d355 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 356) % 4096 = 356 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 357) % 4096 = 357 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 358) % 4096 = 358 by omega]; decide)
  · exact d359 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 361) % 4096 = 361 by omega]; decide)
  · exact L (8*t + 0) 362 t 362 (by omega) (d362 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 363) % 4096 = 363 by omega]; decide)
  · exact d364 t
  · exact h2 _ hy (by rw [show (4096*t + 365) % 4096 = 365 by omega]; decide)
  · exact L (8*t + 0) 366 t 366 (by omega) (d366 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 367) % 4096 = 367 by omega]; decide)
  · omega
  · exact L (8*t + 0) 369 t 369 (by omega) (d369 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 370) % 4096 = 370 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 371) % 4096 = 371 by omega]; decide)
  · exact L (8*t + 0) 372 t 372 (by omega) (d372 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 373) % 4096 = 373 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 374) % 4096 = 374 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 375) % 4096 = 375 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 377) % 4096 = 377 by omega]; decide)
  · exact L (8*t + 0) 378 t 378 (by omega) (d378 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 379) % 4096 = 379 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 380) % 4096 = 380 by omega]; decide)
  · exact d381 t
  · exact h2 _ hy (by rw [show (4096*t + 382) % 4096 = 382 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 383) % 4096 = 383 by omega]; decide)
lemma b3 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 384 ≤ r) (hr2 : r < 512) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 385) % 4096 = 385 by omega]; decide)
  · exact d386 t
  · exact h1 _ hy (by rw [show (4096*t + 387) % 4096 = 387 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 388) % 4096 = 388 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 389) % 4096 = 389 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 390) % 4096 = 390 by omega]; decide)
  · exact L (8*t + 0) 391 t 391 (by omega) (d391 (8*t + 0))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 393) % 4096 = 393 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 394) % 4096 = 394 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 395) % 4096 = 395 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 396) % 4096 = 396 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 397) % 4096 = 397 by omega]; decide)
  · exact L (8*t + 0) 398 t 398 (by omega) (d398 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 399) % 4096 = 399 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 401) % 4096 = 401 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 402) % 4096 = 402 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 403) % 4096 = 403 by omega]; decide)
  · exact L (8*t + 0) 404 t 404 (by omega) (d404 (8*t + 0))
  · exact L (8*t + 0) 405 t 405 (by omega) (d405 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 406) % 4096 = 406 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 407) % 4096 = 407 by omega]; decide)
  · omega
  · exact d409 t
  · exact L (8*t + 0) 410 t 410 (by omega) (d410 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 411) % 4096 = 411 by omega]; decide)
  · exact L (8*t + 0) 412 t 412 (by omega) (d412 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 413) % 4096 = 413 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 414) % 4096 = 414 by omega]; decide)
  · exact d415 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 417) % 4096 = 417 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 418) % 4096 = 418 by omega]; decide)
  · exact L (8*t + 0) 419 t 419 (by omega) (d419 (8*t + 0))
  · exact d420 t
  · exact h2 _ hy (by rw [show (4096*t + 421) % 4096 = 421 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 422) % 4096 = 422 by omega]; decide)
  · exact L (8*t + 0) 423 t 423 (by omega) (d423 (8*t + 0))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 425) % 4096 = 425 by omega]; decide)
  · exact L (8*t + 0) 426 t 426 (by omega) (d426 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 427) % 4096 = 427 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 428) % 4096 = 428 by omega]; decide)
  · exact L (8*t + 0) 429 t 429 (by omega) (d429 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 430) % 4096 = 430 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 431) % 4096 = 431 by omega]; decide)
  · omega
  · exact L (8*t + 0) 433 t 433 (by omega) (d433 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 434) % 4096 = 434 by omega]; decide)
  · exact L (8*t + 0) 435 t 435 (by omega) (d435 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 436) % 4096 = 436 by omega]; decide)
  · exact d437 t
  · exact h2 _ hy (by rw [show (4096*t + 438) % 4096 = 438 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 439) % 4096 = 439 by omega]; decide)
  · omega
  · exact L (8*t + 0) 441 t 441 (by omega) (d441 (8*t + 0))
  · exact d442 t
  · exact h1 _ hy (by rw [show (4096*t + 443) % 4096 = 443 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 444) % 4096 = 444 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 445) % 4096 = 445 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 446) % 4096 = 446 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 447) % 4096 = 447 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 449) % 4096 = 449 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 450) % 4096 = 450 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 451) % 4096 = 451 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 452) % 4096 = 452 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 453) % 4096 = 453 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 454) % 4096 = 454 by omega]; decide)
  · exact L (8*t + 0) 455 t 455 (by omega) (d455 (8*t + 0))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 457) % 4096 = 457 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 458) % 4096 = 458 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 459) % 4096 = 459 by omega]; decide)
  · exact d460 t
  · exact L (8*t + 0) 461 t 461 (by omega) (d461 (8*t + 0))
  · exact L (8*t + 0) 462 t 462 (by omega) (d462 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 463) % 4096 = 463 by omega]; decide)
  · omega
  · exact d465 t
  · exact h1 _ hy (by rw [show (4096*t + 466) % 4096 = 466 by omega]; decide)
  · exact L (8*t + 0) 467 t 467 (by omega) (d467 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 468) % 4096 = 468 by omega]; decide)
  · exact L (8*t + 0) 469 t 469 (by omega) (d469 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 470) % 4096 = 470 by omega]; decide)
  · exact d471 t
  · omega
  · exact L (8*t + 0) 473 t 473 (by omega) (d473 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 474) % 4096 = 474 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 475) % 4096 = 475 by omega]; decide)
  · exact L (8*t + 0) 476 t 476 (by omega) (d476 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 477) % 4096 = 477 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 478) % 4096 = 478 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 479) % 4096 = 479 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 481) % 4096 = 481 by omega]; decide)
  · exact d482 t
  · exact L (8*t + 0) 483 t 483 (by omega) (d483 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 484) % 4096 = 484 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 485) % 4096 = 485 by omega]; decide)
  · exact L (8*t + 0) 486 t 486 (by omega) (d486 (8*t + 0))
  · exact h2 _ hy (by rw [show (4096*t + 487) % 4096 = 487 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 489) % 4096 = 489 by omega]; decide)
  · exact L (8*t + 0) 490 t 490 (by omega) (d490 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 491) % 4096 = 491 by omega]; decide)
  · exact L (8*t + 0) 492 t 492 (by omega) (d492 (8*t + 0))
  · exact d493 t
  · exact h2 _ hy (by rw [show (4096*t + 494) % 4096 = 494 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 495) % 4096 = 495 by omega]; decide)
  · omega
  · exact L (8*t + 0) 497 t 497 (by omega) (d497 (8*t + 0))
  · exact L (8*t + 0) 498 t 498 (by omega) (d498 (8*t + 0))
  · exact h1 _ hy (by rw [show (4096*t + 499) % 4096 = 499 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 500) % 4096 = 500 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 501) % 4096 = 501 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 502) % 4096 = 502 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 503) % 4096 = 503 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 505) % 4096 = 505 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 506) % 4096 = 506 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 507) % 4096 = 507 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 508) % 4096 = 508 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 509) % 4096 = 509 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 510) % 4096 = 510 by omega]; decide)
  · exact d511 t
lemma b4 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 512 ≤ r) (hr2 : r < 640) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 513) % 4096 = 513 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 514) % 4096 = 514 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 515) % 4096 = 515 by omega]; decide)
  · exact d516 t
  · exact h2 _ hy (by rw [show (4096*t + 517) % 4096 = 517 by omega]; decide)
  · exact L (8*t + 1) 6 t 518 (by omega) (d6 (8*t + 1))
  · exact L (8*t + 1) 7 t 519 (by omega) (d7 (8*t + 1))
  · omega
  · exact d521 t
  · exact h1 _ hy (by rw [show (4096*t + 522) % 4096 = 522 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 523) % 4096 = 523 by omega]; decide)
  · exact L (8*t + 1) 12 t 524 (by omega) (d12 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 525) % 4096 = 525 by omega]; decide)
  · exact L (8*t + 1) 14 t 526 (by omega) (d14 (8*t + 1))
  · exact d527 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 529) % 4096 = 529 by omega]; decide)
  · exact L (8*t + 1) 18 t 530 (by omega) (d18 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 531) % 4096 = 531 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 532) % 4096 = 532 by omega]; decide)
  · exact L (8*t + 1) 21 t 533 (by omega) (d21 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 534) % 4096 = 534 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 535) % 4096 = 535 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 537) % 4096 = 537 by omega]; decide)
  · exact d538 t
  · exact h1 _ hy (by rw [show (4096*t + 539) % 4096 = 539 by omega]; decide)
  · exact L (8*t + 1) 28 t 540 (by omega) (d28 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 541) % 4096 = 541 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 542) % 4096 = 542 by omega]; decide)
  · exact L (8*t + 1) 31 t 543 (by omega) (d31 (8*t + 1))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 545) % 4096 = 545 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 546) % 4096 = 546 by omega]; decide)
  · exact L (8*t + 1) 35 t 547 (by omega) (d35 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 548) % 4096 = 548 by omega]; decide)
  · exact L (8*t + 1) 37 t 549 (by omega) (d37 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 550) % 4096 = 550 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 551) % 4096 = 551 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 553) % 4096 = 553 by omega]; decide)
  · exact L (8*t + 1) 42 t 554 (by omega) (d42 (8*t + 1))
  · exact L (8*t + 1) 43 t 555 (by omega) (d43 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 556) % 4096 = 556 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 557) % 4096 = 557 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 558) % 4096 = 558 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 559) % 4096 = 559 by omega]; decide)
  · omega
  · exact L (8*t + 1) 49 t 561 (by omega) (d49 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 562) % 4096 = 562 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 563) % 4096 = 563 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 564) % 4096 = 564 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 565) % 4096 = 565 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 566) % 4096 = 566 by omega]; decide)
  · exact d567 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 569) % 4096 = 569 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 570) % 4096 = 570 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 571) % 4096 = 571 by omega]; decide)
  · exact d572 t
  · exact h2 _ hy (by rw [show (4096*t + 573) % 4096 = 573 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 574) % 4096 = 574 by omega]; decide)
  · exact L (8*t + 1) 63 t 575 (by omega) (d63 (8*t + 1))
  · omega
  · exact d577 t
  · exact h1 _ hy (by rw [show (4096*t + 578) % 4096 = 578 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 579) % 4096 = 579 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 580) % 4096 = 580 by omega]; decide)
  · exact L (8*t + 1) 69 t 581 (by omega) (d69 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 582) % 4096 = 582 by omega]; decide)
  · exact L (8*t + 1) 71 t 583 (by omega) (d71 (8*t + 1))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 585) % 4096 = 585 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 586) % 4096 = 586 by omega]; decide)
  · exact L (8*t + 1) 75 t 587 (by omega) (d75 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 588) % 4096 = 588 by omega]; decide)
  · exact d589 t
  · exact L (8*t + 1) 78 t 590 (by omega) (d78 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 591) % 4096 = 591 by omega]; decide)
  · omega
  · exact L (8*t + 1) 81 t 593 (by omega) (d81 (8*t + 1))
  · exact d594 t
  · exact h1 _ hy (by rw [show (4096*t + 595) % 4096 = 595 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 596) % 4096 = 596 by omega]; decide)
  · exact L (8*t + 1) 85 t 597 (by omega) (d85 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 598) % 4096 = 598 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 599) % 4096 = 599 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 601) % 4096 = 601 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 602) % 4096 = 602 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 603) % 4096 = 603 by omega]; decide)
  · exact L (8*t + 1) 92 t 604 (by omega) (d92 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 605) % 4096 = 605 by omega]; decide)
  · exact L (8*t + 1) 94 t 606 (by omega) (d94 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 607) % 4096 = 607 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 609) % 4096 = 609 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 610) % 4096 = 610 by omega]; decide)
  · exact L (8*t + 1) 99 t 611 (by omega) (d99 (8*t + 1))
  · exact L (8*t + 1) 100 t 612 (by omega) (d100 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 613) % 4096 = 613 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 614) % 4096 = 614 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 615) % 4096 = 615 by omega]; decide)
  · omega
  · exact d617 t
  · exact L (8*t + 1) 106 t 618 (by omega) (d106 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 619) % 4096 = 619 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 620) % 4096 = 620 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 621) % 4096 = 621 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 622) % 4096 = 622 by omega]; decide)
  · exact d623 t
  · omega
  · exact L (8*t + 1) 113 t 625 (by omega) (d113 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 626) % 4096 = 626 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 627) % 4096 = 627 by omega]; decide)
  · exact d628 t
  · exact h2 _ hy (by rw [show (4096*t + 629) % 4096 = 629 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 630) % 4096 = 630 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 631) % 4096 = 631 by omega]; decide)
  · omega
  · exact d633 t
  · exact h1 _ hy (by rw [show (4096*t + 634) % 4096 = 634 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 635) % 4096 = 635 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 636) % 4096 = 636 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 637) % 4096 = 637 by omega]; decide)
  · exact L (8*t + 1) 126 t 638 (by omega) (d126 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 639) % 4096 = 639 by omega]; decide)
lemma b5 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 640 ≤ r) (hr2 : r < 768) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 641) % 4096 = 641 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 642) % 4096 = 642 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 643) % 4096 = 643 by omega]; decide)
  · exact L (8*t + 1) 132 t 644 (by omega) (d132 (8*t + 1))
  · exact d645 t
  · exact h2 _ hy (by rw [show (4096*t + 646) % 4096 = 646 by omega]; decide)
  · exact L (8*t + 1) 135 t 647 (by omega) (d135 (8*t + 1))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 649) % 4096 = 649 by omega]; decide)
  · exact L (8*t + 1) 138 t 650 (by omega) (d138 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 651) % 4096 = 651 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 652) % 4096 = 652 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 653) % 4096 = 653 by omega]; decide)
  · exact L (8*t + 1) 142 t 654 (by omega) (d142 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 655) % 4096 = 655 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 657) % 4096 = 657 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 658) % 4096 = 658 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 659) % 4096 = 659 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 660) % 4096 = 660 by omega]; decide)
  · exact L (8*t + 1) 149 t 661 (by omega) (d149 (8*t + 1))
  · exact d662 t
  · exact L (8*t + 1) 151 t 663 (by omega) (d151 (8*t + 1))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 665) % 4096 = 665 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 666) % 4096 = 666 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 667) % 4096 = 667 by omega]; decide)
  · exact L (8*t + 1) 156 t 668 (by omega) (d156 (8*t + 1))
  · exact L (8*t + 1) 157 t 669 (by omega) (d157 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 670) % 4096 = 670 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 671) % 4096 = 671 by omega]; decide)
  · omega
  · exact d673 t
  · exact h1 _ hy (by rw [show (4096*t + 674) % 4096 = 674 by omega]; decide)
  · exact L (8*t + 1) 163 t 675 (by omega) (d163 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 676) % 4096 = 676 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 677) % 4096 = 677 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 678) % 4096 = 678 by omega]; decide)
  · exact d679 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 681) % 4096 = 681 by omega]; decide)
  · exact L (8*t + 1) 170 t 682 (by omega) (d170 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 683) % 4096 = 683 by omega]; decide)
  · exact d684 t
  · exact h2 _ hy (by rw [show (4096*t + 685) % 4096 = 685 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 686) % 4096 = 686 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 687) % 4096 = 687 by omega]; decide)
  · omega
  · exact L (8*t + 1) 177 t 689 (by omega) (d177 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 690) % 4096 = 690 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 691) % 4096 = 691 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 692) % 4096 = 692 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 693) % 4096 = 693 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 694) % 4096 = 694 by omega]; decide)
  · exact L (8*t + 1) 183 t 695 (by omega) (d183 (8*t + 1))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 697) % 4096 = 697 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 698) % 4096 = 698 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 699) % 4096 = 699 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 700) % 4096 = 700 by omega]; decide)
  · exact L (8*t + 1) 189 t 701 (by omega) (d189 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 702) % 4096 = 702 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 703) % 4096 = 703 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 705) % 4096 = 705 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 706) % 4096 = 706 by omega]; decide)
  · exact L (8*t + 1) 195 t 707 (by omega) (d195 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 708) % 4096 = 708 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 709) % 4096 = 709 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 710) % 4096 = 710 by omega]; decide)
  · exact L (8*t + 1) 199 t 711 (by omega) (d199 (8*t + 1))
  · omega
  · exact L (8*t + 1) 201 t 713 (by omega) (d201 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 714) % 4096 = 714 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 715) % 4096 = 715 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 716) % 4096 = 716 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 717) % 4096 = 717 by omega]; decide)
  · exact L (8*t + 1) 206 t 718 (by omega) (d206 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 719) % 4096 = 719 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 721) % 4096 = 721 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 722) % 4096 = 722 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 723) % 4096 = 723 by omega]; decide)
  · exact d724 t
  · exact L (8*t + 1) 213 t 725 (by omega) (d213 (8*t + 1))
  · exact L (8*t + 1) 214 t 726 (by omega) (d214 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 727) % 4096 = 727 by omega]; decide)
  · omega
  · exact d729 t
  · exact h1 _ hy (by rw [show (4096*t + 730) % 4096 = 730 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 731) % 4096 = 731 by omega]; decide)
  · exact L (8*t + 1) 220 t 732 (by omega) (d220 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 733) % 4096 = 733 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 734) % 4096 = 734 by omega]; decide)
  · exact d735 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 737) % 4096 = 737 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 738) % 4096 = 738 by omega]; decide)
  · exact L (8*t + 1) 227 t 739 (by omega) (d227 (8*t + 1))
  · exact d740 t
  · exact h2 _ hy (by rw [show (4096*t + 741) % 4096 = 741 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 742) % 4096 = 742 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 743) % 4096 = 743 by omega]; decide)
  · omega
  · exact L (8*t + 1) 233 t 745 (by omega) (d233 (8*t + 1))
  · exact L (8*t + 1) 234 t 746 (by omega) (d234 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 747) % 4096 = 747 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 748) % 4096 = 748 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 749) % 4096 = 749 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 750) % 4096 = 750 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 751) % 4096 = 751 by omega]; decide)
  · omega
  · exact L (8*t + 1) 241 t 753 (by omega) (d241 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 754) % 4096 = 754 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 755) % 4096 = 755 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 756) % 4096 = 756 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 757) % 4096 = 757 by omega]; decide)
  · exact L (8*t + 1) 246 t 758 (by omega) (d246 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 759) % 4096 = 759 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 761) % 4096 = 761 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 762) % 4096 = 762 by omega]; decide)
  · exact d763 t
  · exact L (8*t + 1) 252 t 764 (by omega) (d252 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 765) % 4096 = 765 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 766) % 4096 = 766 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 767) % 4096 = 767 by omega]; decide)
lemma b6 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 768 ≤ r) (hr2 : r < 896) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 769) % 4096 = 769 by omega]; decide)
  · exact L (8*t + 1) 258 t 770 (by omega) (d258 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 771) % 4096 = 771 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 772) % 4096 = 772 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 773) % 4096 = 773 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 774) % 4096 = 774 by omega]; decide)
  · exact L (8*t + 1) 263 t 775 (by omega) (d263 (8*t + 1))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 777) % 4096 = 777 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 778) % 4096 = 778 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 779) % 4096 = 779 by omega]; decide)
  · exact d780 t
  · exact h2 _ hy (by rw [show (4096*t + 781) % 4096 = 781 by omega]; decide)
  · exact L (8*t + 1) 270 t 782 (by omega) (d270 (8*t + 1))
  · exact L (8*t + 1) 271 t 783 (by omega) (d271 (8*t + 1))
  · omega
  · exact d785 t
  · exact h1 _ hy (by rw [show (4096*t + 786) % 4096 = 786 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 787) % 4096 = 787 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 788) % 4096 = 788 by omega]; decide)
  · exact L (8*t + 1) 277 t 789 (by omega) (d277 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 790) % 4096 = 790 by omega]; decide)
  · exact d791 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 793) % 4096 = 793 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 794) % 4096 = 794 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 795) % 4096 = 795 by omega]; decide)
  · exact L (8*t + 1) 284 t 796 (by omega) (d284 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 797) % 4096 = 797 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 798) % 4096 = 798 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 799) % 4096 = 799 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 801) % 4096 = 801 by omega]; decide)
  · exact L (8*t + 1) 290 t 802 (by omega) (d290 (8*t + 1))
  · exact L (8*t + 1) 291 t 803 (by omega) (d291 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 804) % 4096 = 804 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 805) % 4096 = 805 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 806) % 4096 = 806 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 807) % 4096 = 807 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 809) % 4096 = 809 by omega]; decide)
  · exact L (8*t + 1) 298 t 810 (by omega) (d298 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 811) % 4096 = 811 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 812) % 4096 = 812 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 813) % 4096 = 813 by omega]; decide)
  · exact d814 t
  · exact L (8*t + 1) 303 t 815 (by omega) (d303 (8*t + 1))
  · omega
  · exact L (8*t + 1) 305 t 817 (by omega) (d305 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 818) % 4096 = 818 by omega]; decide)
  · exact d819 t
  · exact h1 _ hy (by rw [show (4096*t + 820) % 4096 = 820 by omega]; decide)
  · exact L (8*t + 1) 309 t 821 (by omega) (d309 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 822) % 4096 = 822 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 823) % 4096 = 823 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 825) % 4096 = 825 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 826) % 4096 = 826 by omega]; decide)
  · exact L (8*t + 1) 315 t 827 (by omega) (d315 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 828) % 4096 = 828 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 829) % 4096 = 829 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 830) % 4096 = 830 by omega]; decide)
  · exact d831 t
  · omega
  · exact L (8*t + 1) 321 t 833 (by omega) (d321 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 834) % 4096 = 834 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 835) % 4096 = 835 by omega]; decide)
  · exact d836 t
  · exact h2 _ hy (by rw [show (4096*t + 837) % 4096 = 837 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 838) % 4096 = 838 by omega]; decide)
  · exact L (8*t + 1) 327 t 839 (by omega) (d327 (8*t + 1))
  · omega
  · exact d841 t
  · exact h1 _ hy (by rw [show (4096*t + 842) % 4096 = 842 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 843) % 4096 = 843 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 844) % 4096 = 844 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 845) % 4096 = 845 by omega]; decide)
  · exact L (8*t + 1) 334 t 846 (by omega) (d334 (8*t + 1))
  · exact d847 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 849) % 4096 = 849 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 850) % 4096 = 850 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 851) % 4096 = 851 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 852) % 4096 = 852 by omega]; decide)
  · exact L (8*t + 1) 341 t 853 (by omega) (d341 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 854) % 4096 = 854 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 855) % 4096 = 855 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 857) % 4096 = 857 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 858) % 4096 = 858 by omega]; decide)
  · exact L (8*t + 1) 347 t 859 (by omega) (d347 (8*t + 1))
  · exact L (8*t + 1) 348 t 860 (by omega) (d348 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 861) % 4096 = 861 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 862) % 4096 = 862 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 863) % 4096 = 863 by omega]; decide)
  · omega
  · exact L (8*t + 1) 353 t 865 (by omega) (d353 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 866) % 4096 = 866 by omega]; decide)
  · exact L (8*t + 1) 355 t 867 (by omega) (d355 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 868) % 4096 = 868 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 869) % 4096 = 869 by omega]; decide)
  · exact d870 t
  · exact h2 _ hy (by rw [show (4096*t + 871) % 4096 = 871 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 873) % 4096 = 873 by omega]; decide)
  · exact L (8*t + 1) 362 t 874 (by omega) (d362 (8*t + 1))
  · exact d875 t
  · exact h1 _ hy (by rw [show (4096*t + 876) % 4096 = 876 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 877) % 4096 = 877 by omega]; decide)
  · exact L (8*t + 1) 366 t 878 (by omega) (d366 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 879) % 4096 = 879 by omega]; decide)
  · omega
  · exact L (8*t + 1) 369 t 881 (by omega) (d369 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 882) % 4096 = 882 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 883) % 4096 = 883 by omega]; decide)
  · exact L (8*t + 1) 372 t 884 (by omega) (d372 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 885) % 4096 = 885 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 886) % 4096 = 886 by omega]; decide)
  · exact d887 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 889) % 4096 = 889 by omega]; decide)
  · exact L (8*t + 1) 378 t 890 (by omega) (d378 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 891) % 4096 = 891 by omega]; decide)
  · exact d892 t
  · exact h2 _ hy (by rw [show (4096*t + 893) % 4096 = 893 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 894) % 4096 = 894 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 895) % 4096 = 895 by omega]; decide)
lemma b7 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 896 ≤ r) (hr2 : r < 1024) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact d897 t
  · exact h1 _ hy (by rw [show (4096*t + 898) % 4096 = 898 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 899) % 4096 = 899 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 900) % 4096 = 900 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 901) % 4096 = 901 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 902) % 4096 = 902 by omega]; decide)
  · exact L (8*t + 1) 391 t 903 (by omega) (d391 (8*t + 1))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 905) % 4096 = 905 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 906) % 4096 = 906 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 907) % 4096 = 907 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 908) % 4096 = 908 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 909) % 4096 = 909 by omega]; decide)
  · exact L (8*t + 1) 398 t 910 (by omega) (d398 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 911) % 4096 = 911 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 913) % 4096 = 913 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 914) % 4096 = 914 by omega]; decide)
  · exact d915 t
  · exact L (8*t + 1) 404 t 916 (by omega) (d404 (8*t + 1))
  · exact L (8*t + 1) 405 t 917 (by omega) (d405 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 918) % 4096 = 918 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 919) % 4096 = 919 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 921) % 4096 = 921 by omega]; decide)
  · exact L (8*t + 1) 410 t 922 (by omega) (d410 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 923) % 4096 = 923 by omega]; decide)
  · exact L (8*t + 1) 412 t 924 (by omega) (d412 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 925) % 4096 = 925 by omega]; decide)
  · exact d926 t
  · exact h2 _ hy (by rw [show (4096*t + 927) % 4096 = 927 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 929) % 4096 = 929 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 930) % 4096 = 930 by omega]; decide)
  · exact L (8*t + 1) 419 t 931 (by omega) (d419 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 932) % 4096 = 932 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 933) % 4096 = 933 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 934) % 4096 = 934 by omega]; decide)
  · exact L (8*t + 1) 423 t 935 (by omega) (d423 (8*t + 1))
  · omega
  · exact d937 t
  · exact L (8*t + 1) 426 t 938 (by omega) (d426 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 939) % 4096 = 939 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 940) % 4096 = 940 by omega]; decide)
  · exact L (8*t + 1) 429 t 941 (by omega) (d429 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 942) % 4096 = 942 by omega]; decide)
  · exact d943 t
  · omega
  · exact L (8*t + 1) 433 t 945 (by omega) (d433 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 946) % 4096 = 946 by omega]; decide)
  · exact L (8*t + 1) 435 t 947 (by omega) (d435 (8*t + 1))
  · exact d948 t
  · exact h2 _ hy (by rw [show (4096*t + 949) % 4096 = 949 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 950) % 4096 = 950 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 951) % 4096 = 951 by omega]; decide)
  · omega
  · exact L (8*t + 1) 441 t 953 (by omega) (d441 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 954) % 4096 = 954 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 955) % 4096 = 955 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 956) % 4096 = 956 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 957) % 4096 = 957 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 958) % 4096 = 958 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 959) % 4096 = 959 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 961) % 4096 = 961 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 962) % 4096 = 962 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 963) % 4096 = 963 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 964) % 4096 = 964 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 965) % 4096 = 965 by omega]; decide)
  · exact d966 t
  · exact L (8*t + 1) 455 t 967 (by omega) (d455 (8*t + 1))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 969) % 4096 = 969 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 970) % 4096 = 970 by omega]; decide)
  · exact d971 t
  · exact h1 _ hy (by rw [show (4096*t + 972) % 4096 = 972 by omega]; decide)
  · exact L (8*t + 1) 461 t 973 (by omega) (d461 (8*t + 1))
  · exact L (8*t + 1) 462 t 974 (by omega) (d462 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 975) % 4096 = 975 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 977) % 4096 = 977 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 978) % 4096 = 978 by omega]; decide)
  · exact L (8*t + 1) 467 t 979 (by omega) (d467 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 980) % 4096 = 980 by omega]; decide)
  · exact L (8*t + 1) 469 t 981 (by omega) (d469 (8*t + 1))
  · exact d982 t
  · exact h2 _ hy (by rw [show (4096*t + 983) % 4096 = 983 by omega]; decide)
  · omega
  · exact L (8*t + 1) 473 t 985 (by omega) (d473 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 986) % 4096 = 986 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 987) % 4096 = 987 by omega]; decide)
  · exact L (8*t + 1) 476 t 988 (by omega) (d476 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 989) % 4096 = 989 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 990) % 4096 = 990 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 991) % 4096 = 991 by omega]; decide)
  · omega
  · exact d993 t
  · exact h1 _ hy (by rw [show (4096*t + 994) % 4096 = 994 by omega]; decide)
  · exact L (8*t + 1) 483 t 995 (by omega) (d483 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 996) % 4096 = 996 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 997) % 4096 = 997 by omega]; decide)
  · exact L (8*t + 1) 486 t 998 (by omega) (d486 (8*t + 1))
  · exact d999 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1001) % 4096 = 1001 by omega]; decide)
  · exact L (8*t + 1) 490 t 1002 (by omega) (d490 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 1003) % 4096 = 1003 by omega]; decide)
  · exact L (8*t + 1) 492 t 1004 (by omega) (d492 (8*t + 1))
  · exact h2 _ hy (by rw [show (4096*t + 1005) % 4096 = 1005 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1006) % 4096 = 1006 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1007) % 4096 = 1007 by omega]; decide)
  · omega
  · exact L (8*t + 1) 497 t 1009 (by omega) (d497 (8*t + 1))
  · exact L (8*t + 1) 498 t 1010 (by omega) (d498 (8*t + 1))
  · exact h1 _ hy (by rw [show (4096*t + 1011) % 4096 = 1011 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1012) % 4096 = 1012 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1013) % 4096 = 1013 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1014) % 4096 = 1014 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1015) % 4096 = 1015 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1017) % 4096 = 1017 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1018) % 4096 = 1018 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1019) % 4096 = 1019 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1020) % 4096 = 1020 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1021) % 4096 = 1021 by omega]; decide)
  · exact d1022 t
  · exact h2 _ hy (by rw [show (4096*t + 1023) % 4096 = 1023 by omega]; decide)
lemma b8 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 1024 ≤ r) (hr2 : r < 1152) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1025) % 4096 = 1025 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1026) % 4096 = 1026 by omega]; decide)
  · exact d1027 t
  · exact h1 _ hy (by rw [show (4096*t + 1028) % 4096 = 1028 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1029) % 4096 = 1029 by omega]; decide)
  · exact L (8*t + 2) 6 t 1030 (by omega) (d6 (8*t + 2))
  · exact L (8*t + 2) 7 t 1031 (by omega) (d7 (8*t + 2))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1033) % 4096 = 1033 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1034) % 4096 = 1034 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1035) % 4096 = 1035 by omega]; decide)
  · exact L (8*t + 2) 12 t 1036 (by omega) (d12 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1037) % 4096 = 1037 by omega]; decide)
  · exact L (8*t + 2) 14 t 1038 (by omega) (d14 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1039) % 4096 = 1039 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1041) % 4096 = 1041 by omega]; decide)
  · exact L (8*t + 2) 18 t 1042 (by omega) (d18 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1043) % 4096 = 1043 by omega]; decide)
  · exact d1044 t
  · exact L (8*t + 2) 21 t 1045 (by omega) (d21 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1046) % 4096 = 1046 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1047) % 4096 = 1047 by omega]; decide)
  · omega
  · exact d1049 t
  · exact h1 _ hy (by rw [show (4096*t + 1050) % 4096 = 1050 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1051) % 4096 = 1051 by omega]; decide)
  · exact L (8*t + 2) 28 t 1052 (by omega) (d28 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1053) % 4096 = 1053 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1054) % 4096 = 1054 by omega]; decide)
  · exact L (8*t + 2) 31 t 1055 (by omega) (d31 (8*t + 2))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1057) % 4096 = 1057 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1058) % 4096 = 1058 by omega]; decide)
  · exact L (8*t + 2) 35 t 1059 (by omega) (d35 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1060) % 4096 = 1060 by omega]; decide)
  · exact L (8*t + 2) 37 t 1061 (by omega) (d37 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1062) % 4096 = 1062 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1063) % 4096 = 1063 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1065) % 4096 = 1065 by omega]; decide)
  · exact L (8*t + 2) 42 t 1066 (by omega) (d42 (8*t + 2))
  · exact L (8*t + 2) 43 t 1067 (by omega) (d43 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1068) % 4096 = 1068 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1069) % 4096 = 1069 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1070) % 4096 = 1070 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1071) % 4096 = 1071 by omega]; decide)
  · omega
  · exact L (8*t + 2) 49 t 1073 (by omega) (d49 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1074) % 4096 = 1074 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1075) % 4096 = 1075 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1076) % 4096 = 1076 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1077) % 4096 = 1077 by omega]; decide)
  · exact d1078 t
  · exact h2 _ hy (by rw [show (4096*t + 1079) % 4096 = 1079 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1081) % 4096 = 1081 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1082) % 4096 = 1082 by omega]; decide)
  · exact d1083 t
  · exact h1 _ hy (by rw [show (4096*t + 1084) % 4096 = 1084 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1085) % 4096 = 1085 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1086) % 4096 = 1086 by omega]; decide)
  · exact L (8*t + 2) 63 t 1087 (by omega) (d63 (8*t + 2))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1089) % 4096 = 1089 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1090) % 4096 = 1090 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1091) % 4096 = 1091 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1092) % 4096 = 1092 by omega]; decide)
  · exact L (8*t + 2) 69 t 1093 (by omega) (d69 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1094) % 4096 = 1094 by omega]; decide)
  · exact L (8*t + 2) 71 t 1095 (by omega) (d71 (8*t + 2))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1097) % 4096 = 1097 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1098) % 4096 = 1098 by omega]; decide)
  · exact L (8*t + 2) 75 t 1099 (by omega) (d75 (8*t + 2))
  · exact d1100 t
  · exact h2 _ hy (by rw [show (4096*t + 1101) % 4096 = 1101 by omega]; decide)
  · exact L (8*t + 2) 78 t 1102 (by omega) (d78 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1103) % 4096 = 1103 by omega]; decide)
  · omega
  · exact L (8*t + 2) 81 t 1105 (by omega) (d81 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1106) % 4096 = 1106 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1107) % 4096 = 1107 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1108) % 4096 = 1108 by omega]; decide)
  · exact L (8*t + 2) 85 t 1109 (by omega) (d85 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1110) % 4096 = 1110 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1111) % 4096 = 1111 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1113) % 4096 = 1113 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1114) % 4096 = 1114 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1115) % 4096 = 1115 by omega]; decide)
  · exact L (8*t + 2) 92 t 1116 (by omega) (d92 (8*t + 2))
  · exact d1117 t
  · exact L (8*t + 2) 94 t 1118 (by omega) (d94 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1119) % 4096 = 1119 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1121) % 4096 = 1121 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1122) % 4096 = 1122 by omega]; decide)
  · exact L (8*t + 2) 99 t 1123 (by omega) (d99 (8*t + 2))
  · exact L (8*t + 2) 100 t 1124 (by omega) (d100 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1125) % 4096 = 1125 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1126) % 4096 = 1126 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1127) % 4096 = 1127 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1129) % 4096 = 1129 by omega]; decide)
  · exact L (8*t + 2) 106 t 1130 (by omega) (d106 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1131) % 4096 = 1131 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1132) % 4096 = 1132 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1133) % 4096 = 1133 by omega]; decide)
  · exact d1134 t
  · exact h2 _ hy (by rw [show (4096*t + 1135) % 4096 = 1135 by omega]; decide)
  · omega
  · exact L (8*t + 2) 113 t 1137 (by omega) (d113 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1138) % 4096 = 1138 by omega]; decide)
  · exact d1139 t
  · exact h1 _ hy (by rw [show (4096*t + 1140) % 4096 = 1140 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1141) % 4096 = 1141 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1142) % 4096 = 1142 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1143) % 4096 = 1143 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1145) % 4096 = 1145 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1146) % 4096 = 1146 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1147) % 4096 = 1147 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1148) % 4096 = 1148 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1149) % 4096 = 1149 by omega]; decide)
  · exact L (8*t + 2) 126 t 1150 (by omega) (d126 (8*t + 2))
  · exact d1151 t
lemma b9 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 1152 ≤ r) (hr2 : r < 1280) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1153) % 4096 = 1153 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1154) % 4096 = 1154 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1155) % 4096 = 1155 by omega]; decide)
  · exact L (8*t + 2) 132 t 1156 (by omega) (d132 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1157) % 4096 = 1157 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1158) % 4096 = 1158 by omega]; decide)
  · exact L (8*t + 2) 135 t 1159 (by omega) (d135 (8*t + 2))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1161) % 4096 = 1161 by omega]; decide)
  · exact L (8*t + 2) 138 t 1162 (by omega) (d138 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1163) % 4096 = 1163 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1164) % 4096 = 1164 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1165) % 4096 = 1165 by omega]; decide)
  · exact L (8*t + 2) 142 t 1166 (by omega) (d142 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1167) % 4096 = 1167 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1169) % 4096 = 1169 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1170) % 4096 = 1170 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1171) % 4096 = 1171 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1172) % 4096 = 1172 by omega]; decide)
  · exact L (8*t + 2) 149 t 1173 (by omega) (d149 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1174) % 4096 = 1174 by omega]; decide)
  · exact L (8*t + 2) 151 t 1175 (by omega) (d151 (8*t + 2))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1177) % 4096 = 1177 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1178) % 4096 = 1178 by omega]; decide)
  · exact d1179 t
  · exact L (8*t + 2) 156 t 1180 (by omega) (d156 (8*t + 2))
  · exact L (8*t + 2) 157 t 1181 (by omega) (d157 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1182) % 4096 = 1182 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1183) % 4096 = 1183 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1185) % 4096 = 1185 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1186) % 4096 = 1186 by omega]; decide)
  · exact L (8*t + 2) 163 t 1187 (by omega) (d163 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1188) % 4096 = 1188 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1189) % 4096 = 1189 by omega]; decide)
  · exact d1190 t
  · exact h2 _ hy (by rw [show (4096*t + 1191) % 4096 = 1191 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1193) % 4096 = 1193 by omega]; decide)
  · exact L (8*t + 2) 170 t 1194 (by omega) (d170 (8*t + 2))
  · exact d1195 t
  · exact h1 _ hy (by rw [show (4096*t + 1196) % 4096 = 1196 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1197) % 4096 = 1197 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1198) % 4096 = 1198 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1199) % 4096 = 1199 by omega]; decide)
  · omega
  · exact L (8*t + 2) 177 t 1201 (by omega) (d177 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1202) % 4096 = 1202 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1203) % 4096 = 1203 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1204) % 4096 = 1204 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1205) % 4096 = 1205 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1206) % 4096 = 1206 by omega]; decide)
  · exact L (8*t + 2) 183 t 1207 (by omega) (d183 (8*t + 2))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1209) % 4096 = 1209 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1210) % 4096 = 1210 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1211) % 4096 = 1211 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1212) % 4096 = 1212 by omega]; decide)
  · exact L (8*t + 2) 189 t 1213 (by omega) (d189 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1214) % 4096 = 1214 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1215) % 4096 = 1215 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1217) % 4096 = 1217 by omega]; decide)
  · exact d1218 t
  · exact L (8*t + 2) 195 t 1219 (by omega) (d195 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1220) % 4096 = 1220 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1221) % 4096 = 1221 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1222) % 4096 = 1222 by omega]; decide)
  · exact L (8*t + 2) 199 t 1223 (by omega) (d199 (8*t + 2))
  · omega
  · exact L (8*t + 2) 201 t 1225 (by omega) (d201 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1226) % 4096 = 1226 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1227) % 4096 = 1227 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1228) % 4096 = 1228 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1229) % 4096 = 1229 by omega]; decide)
  · exact L (8*t + 2) 206 t 1230 (by omega) (d206 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1231) % 4096 = 1231 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1233) % 4096 = 1233 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1234) % 4096 = 1234 by omega]; decide)
  · exact d1235 t
  · exact h1 _ hy (by rw [show (4096*t + 1236) % 4096 = 1236 by omega]; decide)
  · exact L (8*t + 2) 213 t 1237 (by omega) (d213 (8*t + 2))
  · exact L (8*t + 2) 214 t 1238 (by omega) (d214 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1239) % 4096 = 1239 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1241) % 4096 = 1241 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1242) % 4096 = 1242 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1243) % 4096 = 1243 by omega]; decide)
  · exact L (8*t + 2) 220 t 1244 (by omega) (d220 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1245) % 4096 = 1245 by omega]; decide)
  · exact d1246 t
  · exact h2 _ hy (by rw [show (4096*t + 1247) % 4096 = 1247 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1249) % 4096 = 1249 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1250) % 4096 = 1250 by omega]; decide)
  · exact L (8*t + 2) 227 t 1251 (by omega) (d227 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1252) % 4096 = 1252 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1253) % 4096 = 1253 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1254) % 4096 = 1254 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1255) % 4096 = 1255 by omega]; decide)
  · omega
  · exact L (8*t + 2) 233 t 1257 (by omega) (d233 (8*t + 2))
  · exact L (8*t + 2) 234 t 1258 (by omega) (d234 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1259) % 4096 = 1259 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1260) % 4096 = 1260 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1261) % 4096 = 1261 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1262) % 4096 = 1262 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1263) % 4096 = 1263 by omega]; decide)
  · omega
  · exact L (8*t + 2) 241 t 1265 (by omega) (d241 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1266) % 4096 = 1266 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1267) % 4096 = 1267 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1268) % 4096 = 1268 by omega]; decide)
  · exact d1269 t
  · exact L (8*t + 2) 246 t 1270 (by omega) (d246 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1271) % 4096 = 1271 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1273) % 4096 = 1273 by omega]; decide)
  · exact d1274 t
  · exact h1 _ hy (by rw [show (4096*t + 1275) % 4096 = 1275 by omega]; decide)
  · exact L (8*t + 2) 252 t 1276 (by omega) (d252 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1277) % 4096 = 1277 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1278) % 4096 = 1278 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1279) % 4096 = 1279 by omega]; decide)
lemma b10 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 1280 ≤ r) (hr2 : r < 1408) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1281) % 4096 = 1281 by omega]; decide)
  · exact L (8*t + 2) 258 t 1282 (by omega) (d258 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1283) % 4096 = 1283 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1284) % 4096 = 1284 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1285) % 4096 = 1285 by omega]; decide)
  · exact d1286 t
  · exact L (8*t + 2) 263 t 1287 (by omega) (d263 (8*t + 2))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1289) % 4096 = 1289 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1290) % 4096 = 1290 by omega]; decide)
  · exact d1291 t
  · exact h1 _ hy (by rw [show (4096*t + 1292) % 4096 = 1292 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1293) % 4096 = 1293 by omega]; decide)
  · exact L (8*t + 2) 270 t 1294 (by omega) (d270 (8*t + 2))
  · exact L (8*t + 2) 271 t 1295 (by omega) (d271 (8*t + 2))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1297) % 4096 = 1297 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1298) % 4096 = 1298 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1299) % 4096 = 1299 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1300) % 4096 = 1300 by omega]; decide)
  · exact L (8*t + 2) 277 t 1301 (by omega) (d277 (8*t + 2))
  · exact d1302 t
  · exact h2 _ hy (by rw [show (4096*t + 1303) % 4096 = 1303 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1305) % 4096 = 1305 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1306) % 4096 = 1306 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1307) % 4096 = 1307 by omega]; decide)
  · exact L (8*t + 2) 284 t 1308 (by omega) (d284 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1309) % 4096 = 1309 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1310) % 4096 = 1310 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1311) % 4096 = 1311 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1313) % 4096 = 1313 by omega]; decide)
  · exact L (8*t + 2) 290 t 1314 (by omega) (d290 (8*t + 2))
  · exact L (8*t + 2) 291 t 1315 (by omega) (d291 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1316) % 4096 = 1316 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1317) % 4096 = 1317 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1318) % 4096 = 1318 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1319) % 4096 = 1319 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1321) % 4096 = 1321 by omega]; decide)
  · exact L (8*t + 2) 298 t 1322 (by omega) (d298 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1323) % 4096 = 1323 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1324) % 4096 = 1324 by omega]; decide)
  · exact d1325 t
  · exact h2 _ hy (by rw [show (4096*t + 1326) % 4096 = 1326 by omega]; decide)
  · exact L (8*t + 2) 303 t 1327 (by omega) (d303 (8*t + 2))
  · omega
  · exact L (8*t + 2) 305 t 1329 (by omega) (d305 (8*t + 2))
  · exact d1330 t
  · exact h1 _ hy (by rw [show (4096*t + 1331) % 4096 = 1331 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1332) % 4096 = 1332 by omega]; decide)
  · exact L (8*t + 2) 309 t 1333 (by omega) (d309 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1334) % 4096 = 1334 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1335) % 4096 = 1335 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1337) % 4096 = 1337 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1338) % 4096 = 1338 by omega]; decide)
  · exact L (8*t + 2) 315 t 1339 (by omega) (d315 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1340) % 4096 = 1340 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1341) % 4096 = 1341 by omega]; decide)
  · exact d1342 t
  · exact h2 _ hy (by rw [show (4096*t + 1343) % 4096 = 1343 by omega]; decide)
  · omega
  · exact L (8*t + 2) 321 t 1345 (by omega) (d321 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1346) % 4096 = 1346 by omega]; decide)
  · exact d1347 t
  · exact h1 _ hy (by rw [show (4096*t + 1348) % 4096 = 1348 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1349) % 4096 = 1349 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1350) % 4096 = 1350 by omega]; decide)
  · exact L (8*t + 2) 327 t 1351 (by omega) (d327 (8*t + 2))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1353) % 4096 = 1353 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1354) % 4096 = 1354 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1355) % 4096 = 1355 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1356) % 4096 = 1356 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1357) % 4096 = 1357 by omega]; decide)
  · exact L (8*t + 2) 334 t 1358 (by omega) (d334 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1359) % 4096 = 1359 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1361) % 4096 = 1361 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1362) % 4096 = 1362 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1363) % 4096 = 1363 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1364) % 4096 = 1364 by omega]; decide)
  · exact L (8*t + 2) 341 t 1365 (by omega) (d341 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1366) % 4096 = 1366 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1367) % 4096 = 1367 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1369) % 4096 = 1369 by omega]; decide)
  · exact d1370 t
  · exact L (8*t + 2) 347 t 1371 (by omega) (d347 (8*t + 2))
  · exact L (8*t + 2) 348 t 1372 (by omega) (d348 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1373) % 4096 = 1373 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1374) % 4096 = 1374 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1375) % 4096 = 1375 by omega]; decide)
  · omega
  · exact L (8*t + 2) 353 t 1377 (by omega) (d353 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1378) % 4096 = 1378 by omega]; decide)
  · exact L (8*t + 2) 355 t 1379 (by omega) (d355 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1380) % 4096 = 1380 by omega]; decide)
  · exact d1381 t
  · exact h2 _ hy (by rw [show (4096*t + 1382) % 4096 = 1382 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1383) % 4096 = 1383 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1385) % 4096 = 1385 by omega]; decide)
  · exact L (8*t + 2) 362 t 1386 (by omega) (d362 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1387) % 4096 = 1387 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1388) % 4096 = 1388 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1389) % 4096 = 1389 by omega]; decide)
  · exact L (8*t + 2) 366 t 1390 (by omega) (d366 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1391) % 4096 = 1391 by omega]; decide)
  · omega
  · exact L (8*t + 2) 369 t 1393 (by omega) (d369 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1394) % 4096 = 1394 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1395) % 4096 = 1395 by omega]; decide)
  · exact L (8*t + 2) 372 t 1396 (by omega) (d372 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1397) % 4096 = 1397 by omega]; decide)
  · exact d1398 t
  · exact h2 _ hy (by rw [show (4096*t + 1399) % 4096 = 1399 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1401) % 4096 = 1401 by omega]; decide)
  · exact L (8*t + 2) 378 t 1402 (by omega) (d378 (8*t + 2))
  · exact d1403 t
  · exact h1 _ hy (by rw [show (4096*t + 1404) % 4096 = 1404 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1405) % 4096 = 1405 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1406) % 4096 = 1406 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1407) % 4096 = 1407 by omega]; decide)
lemma b11 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 1408 ≤ r) (hr2 : r < 1536) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1409) % 4096 = 1409 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1410) % 4096 = 1410 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1411) % 4096 = 1411 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1412) % 4096 = 1412 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1413) % 4096 = 1413 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1414) % 4096 = 1414 by omega]; decide)
  · exact L (8*t + 2) 391 t 1415 (by omega) (d391 (8*t + 2))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1417) % 4096 = 1417 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1418) % 4096 = 1418 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1419) % 4096 = 1419 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1420) % 4096 = 1420 by omega]; decide)
  · exact d1421 t
  · exact L (8*t + 2) 398 t 1422 (by omega) (d398 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1423) % 4096 = 1423 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1425) % 4096 = 1425 by omega]; decide)
  · exact d1426 t
  · exact h1 _ hy (by rw [show (4096*t + 1427) % 4096 = 1427 by omega]; decide)
  · exact L (8*t + 2) 404 t 1428 (by omega) (d404 (8*t + 2))
  · exact L (8*t + 2) 405 t 1429 (by omega) (d405 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1430) % 4096 = 1430 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1431) % 4096 = 1431 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1433) % 4096 = 1433 by omega]; decide)
  · exact L (8*t + 2) 410 t 1434 (by omega) (d410 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1435) % 4096 = 1435 by omega]; decide)
  · exact L (8*t + 2) 412 t 1436 (by omega) (d412 (8*t + 2))
  · exact d1437 t
  · exact h2 _ hy (by rw [show (4096*t + 1438) % 4096 = 1438 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1439) % 4096 = 1439 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1441) % 4096 = 1441 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1442) % 4096 = 1442 by omega]; decide)
  · exact L (8*t + 2) 419 t 1443 (by omega) (d419 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1444) % 4096 = 1444 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1445) % 4096 = 1445 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1446) % 4096 = 1446 by omega]; decide)
  · exact L (8*t + 2) 423 t 1447 (by omega) (d423 (8*t + 2))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1449) % 4096 = 1449 by omega]; decide)
  · exact L (8*t + 2) 426 t 1450 (by omega) (d426 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1451) % 4096 = 1451 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1452) % 4096 = 1452 by omega]; decide)
  · exact L (8*t + 2) 429 t 1453 (by omega) (d429 (8*t + 2))
  · exact d1454 t
  · exact h2 _ hy (by rw [show (4096*t + 1455) % 4096 = 1455 by omega]; decide)
  · omega
  · exact L (8*t + 2) 433 t 1457 (by omega) (d433 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1458) % 4096 = 1458 by omega]; decide)
  · exact L (8*t + 2) 435 t 1459 (by omega) (d435 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1460) % 4096 = 1460 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1461) % 4096 = 1461 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1462) % 4096 = 1462 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1463) % 4096 = 1463 by omega]; decide)
  · omega
  · exact L (8*t + 2) 441 t 1465 (by omega) (d441 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1466) % 4096 = 1466 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1467) % 4096 = 1467 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1468) % 4096 = 1468 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1469) % 4096 = 1469 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1470) % 4096 = 1470 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1471) % 4096 = 1471 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1473) % 4096 = 1473 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1474) % 4096 = 1474 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1475) % 4096 = 1475 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1476) % 4096 = 1476 by omega]; decide)
  · exact d1477 t
  · exact h2 _ hy (by rw [show (4096*t + 1478) % 4096 = 1478 by omega]; decide)
  · exact L (8*t + 2) 455 t 1479 (by omega) (d455 (8*t + 2))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1481) % 4096 = 1481 by omega]; decide)
  · exact d1482 t
  · exact h1 _ hy (by rw [show (4096*t + 1483) % 4096 = 1483 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1484) % 4096 = 1484 by omega]; decide)
  · exact L (8*t + 2) 461 t 1485 (by omega) (d461 (8*t + 2))
  · exact L (8*t + 2) 462 t 1486 (by omega) (d462 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1487) % 4096 = 1487 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1489) % 4096 = 1489 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1490) % 4096 = 1490 by omega]; decide)
  · exact L (8*t + 2) 467 t 1491 (by omega) (d467 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1492) % 4096 = 1492 by omega]; decide)
  · exact L (8*t + 2) 469 t 1493 (by omega) (d469 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1494) % 4096 = 1494 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1495) % 4096 = 1495 by omega]; decide)
  · omega
  · exact L (8*t + 2) 473 t 1497 (by omega) (d473 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1498) % 4096 = 1498 by omega]; decide)
  · exact d1499 t
  · exact L (8*t + 2) 476 t 1500 (by omega) (d476 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1501) % 4096 = 1501 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1502) % 4096 = 1502 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1503) % 4096 = 1503 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1505) % 4096 = 1505 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1506) % 4096 = 1506 by omega]; decide)
  · exact L (8*t + 2) 483 t 1507 (by omega) (d483 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1508) % 4096 = 1508 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1509) % 4096 = 1509 by omega]; decide)
  · exact L (8*t + 2) 486 t 1510 (by omega) (d486 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1511) % 4096 = 1511 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1513) % 4096 = 1513 by omega]; decide)
  · exact L (8*t + 2) 490 t 1514 (by omega) (d490 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1515) % 4096 = 1515 by omega]; decide)
  · exact L (8*t + 2) 492 t 1516 (by omega) (d492 (8*t + 2))
  · exact h2 _ hy (by rw [show (4096*t + 1517) % 4096 = 1517 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1518) % 4096 = 1518 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1519) % 4096 = 1519 by omega]; decide)
  · omega
  · exact L (8*t + 2) 497 t 1521 (by omega) (d497 (8*t + 2))
  · exact L (8*t + 2) 498 t 1522 (by omega) (d498 (8*t + 2))
  · exact h1 _ hy (by rw [show (4096*t + 1523) % 4096 = 1523 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1524) % 4096 = 1524 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1525) % 4096 = 1525 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1526) % 4096 = 1526 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1527) % 4096 = 1527 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1529) % 4096 = 1529 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1530) % 4096 = 1530 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1531) % 4096 = 1531 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1532) % 4096 = 1532 by omega]; decide)
  · exact d1533 t
  · exact h2 _ hy (by rw [show (4096*t + 1534) % 4096 = 1534 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1535) % 4096 = 1535 by omega]; decide)
lemma b12 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 1536 ≤ r) (hr2 : r < 1664) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1537) % 4096 = 1537 by omega]; decide)
  · exact d1538 t
  · exact h1 _ hy (by rw [show (4096*t + 1539) % 4096 = 1539 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1540) % 4096 = 1540 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1541) % 4096 = 1541 by omega]; decide)
  · exact L (8*t + 3) 6 t 1542 (by omega) (d6 (8*t + 3))
  · exact L (8*t + 3) 7 t 1543 (by omega) (d7 (8*t + 3))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1545) % 4096 = 1545 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1546) % 4096 = 1546 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1547) % 4096 = 1547 by omega]; decide)
  · exact L (8*t + 3) 12 t 1548 (by omega) (d12 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1549) % 4096 = 1549 by omega]; decide)
  · exact L (8*t + 3) 14 t 1550 (by omega) (d14 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1551) % 4096 = 1551 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1553) % 4096 = 1553 by omega]; decide)
  · exact L (8*t + 3) 18 t 1554 (by omega) (d18 (8*t + 3))
  · exact d1555 t
  · exact h1 _ hy (by rw [show (4096*t + 1556) % 4096 = 1556 by omega]; decide)
  · exact L (8*t + 3) 21 t 1557 (by omega) (d21 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1558) % 4096 = 1558 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1559) % 4096 = 1559 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1561) % 4096 = 1561 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1562) % 4096 = 1562 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1563) % 4096 = 1563 by omega]; decide)
  · exact L (8*t + 3) 28 t 1564 (by omega) (d28 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1565) % 4096 = 1565 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1566) % 4096 = 1566 by omega]; decide)
  · exact L (8*t + 3) 31 t 1567 (by omega) (d31 (8*t + 3))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1569) % 4096 = 1569 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1570) % 4096 = 1570 by omega]; decide)
  · exact L (8*t + 3) 35 t 1571 (by omega) (d35 (8*t + 3))
  · exact d1572 t
  · exact L (8*t + 3) 37 t 1573 (by omega) (d37 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1574) % 4096 = 1574 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1575) % 4096 = 1575 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1577) % 4096 = 1577 by omega]; decide)
  · exact L (8*t + 3) 42 t 1578 (by omega) (d42 (8*t + 3))
  · exact L (8*t + 3) 43 t 1579 (by omega) (d43 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1580) % 4096 = 1580 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1581) % 4096 = 1581 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1582) % 4096 = 1582 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1583) % 4096 = 1583 by omega]; decide)
  · omega
  · exact L (8*t + 3) 49 t 1585 (by omega) (d49 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1586) % 4096 = 1586 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1587) % 4096 = 1587 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1588) % 4096 = 1588 by omega]; decide)
  · exact d1589 t
  · exact h2 _ hy (by rw [show (4096*t + 1590) % 4096 = 1590 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1591) % 4096 = 1591 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1593) % 4096 = 1593 by omega]; decide)
  · exact d1594 t
  · exact h1 _ hy (by rw [show (4096*t + 1595) % 4096 = 1595 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1596) % 4096 = 1596 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1597) % 4096 = 1597 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1598) % 4096 = 1598 by omega]; decide)
  · exact L (8*t + 3) 63 t 1599 (by omega) (d63 (8*t + 3))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1601) % 4096 = 1601 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1602) % 4096 = 1602 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1603) % 4096 = 1603 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1604) % 4096 = 1604 by omega]; decide)
  · exact L (8*t + 3) 69 t 1605 (by omega) (d69 (8*t + 3))
  · exact d1606 t
  · exact L (8*t + 3) 71 t 1607 (by omega) (d71 (8*t + 3))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1609) % 4096 = 1609 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1610) % 4096 = 1610 by omega]; decide)
  · exact L (8*t + 3) 75 t 1611 (by omega) (d75 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1612) % 4096 = 1612 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1613) % 4096 = 1613 by omega]; decide)
  · exact L (8*t + 3) 78 t 1614 (by omega) (d78 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1615) % 4096 = 1615 by omega]; decide)
  · omega
  · exact L (8*t + 3) 81 t 1617 (by omega) (d81 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1618) % 4096 = 1618 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1619) % 4096 = 1619 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1620) % 4096 = 1620 by omega]; decide)
  · exact L (8*t + 3) 85 t 1621 (by omega) (d85 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1622) % 4096 = 1622 by omega]; decide)
  · exact d1623 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1625) % 4096 = 1625 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1626) % 4096 = 1626 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1627) % 4096 = 1627 by omega]; decide)
  · exact L (8*t + 3) 92 t 1628 (by omega) (d92 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1629) % 4096 = 1629 by omega]; decide)
  · exact L (8*t + 3) 94 t 1630 (by omega) (d94 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1631) % 4096 = 1631 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1633) % 4096 = 1633 by omega]; decide)
  · exact d1634 t
  · exact L (8*t + 3) 99 t 1635 (by omega) (d99 (8*t + 3))
  · exact L (8*t + 3) 100 t 1636 (by omega) (d100 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1637) % 4096 = 1637 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1638) % 4096 = 1638 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1639) % 4096 = 1639 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1641) % 4096 = 1641 by omega]; decide)
  · exact L (8*t + 3) 106 t 1642 (by omega) (d106 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1643) % 4096 = 1643 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1644) % 4096 = 1644 by omega]; decide)
  · exact d1645 t
  · exact h2 _ hy (by rw [show (4096*t + 1646) % 4096 = 1646 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1647) % 4096 = 1647 by omega]; decide)
  · omega
  · exact L (8*t + 3) 113 t 1649 (by omega) (d113 (8*t + 3))
  · exact d1650 t
  · exact h1 _ hy (by rw [show (4096*t + 1651) % 4096 = 1651 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1652) % 4096 = 1652 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1653) % 4096 = 1653 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1654) % 4096 = 1654 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1655) % 4096 = 1655 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1657) % 4096 = 1657 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1658) % 4096 = 1658 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1659) % 4096 = 1659 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1660) % 4096 = 1660 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1661) % 4096 = 1661 by omega]; decide)
  · exact L (8*t + 3) 126 t 1662 (by omega) (d126 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1663) % 4096 = 1663 by omega]; decide)
lemma b13 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 1664 ≤ r) (hr2 : r < 1792) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1665) % 4096 = 1665 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1666) % 4096 = 1666 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1667) % 4096 = 1667 by omega]; decide)
  · exact L (8*t + 3) 132 t 1668 (by omega) (d132 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1669) % 4096 = 1669 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1670) % 4096 = 1670 by omega]; decide)
  · exact L (8*t + 3) 135 t 1671 (by omega) (d135 (8*t + 3))
  · omega
  · exact d1673 t
  · exact L (8*t + 3) 138 t 1674 (by omega) (d138 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1675) % 4096 = 1675 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1676) % 4096 = 1676 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1677) % 4096 = 1677 by omega]; decide)
  · exact L (8*t + 3) 142 t 1678 (by omega) (d142 (8*t + 3))
  · exact d1679 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1681) % 4096 = 1681 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1682) % 4096 = 1682 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1683) % 4096 = 1683 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1684) % 4096 = 1684 by omega]; decide)
  · exact L (8*t + 3) 149 t 1685 (by omega) (d149 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1686) % 4096 = 1686 by omega]; decide)
  · exact L (8*t + 3) 151 t 1687 (by omega) (d151 (8*t + 3))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1689) % 4096 = 1689 by omega]; decide)
  · exact d1690 t
  · exact h1 _ hy (by rw [show (4096*t + 1691) % 4096 = 1691 by omega]; decide)
  · exact L (8*t + 3) 156 t 1692 (by omega) (d156 (8*t + 3))
  · exact L (8*t + 3) 157 t 1693 (by omega) (d157 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1694) % 4096 = 1694 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1695) % 4096 = 1695 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1697) % 4096 = 1697 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1698) % 4096 = 1698 by omega]; decide)
  · exact L (8*t + 3) 163 t 1699 (by omega) (d163 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1700) % 4096 = 1700 by omega]; decide)
  · exact d1701 t
  · exact h2 _ hy (by rw [show (4096*t + 1702) % 4096 = 1702 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1703) % 4096 = 1703 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1705) % 4096 = 1705 by omega]; decide)
  · exact L (8*t + 3) 170 t 1706 (by omega) (d170 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1707) % 4096 = 1707 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1708) % 4096 = 1708 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1709) % 4096 = 1709 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1710) % 4096 = 1710 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1711) % 4096 = 1711 by omega]; decide)
  · omega
  · exact L (8*t + 3) 177 t 1713 (by omega) (d177 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1714) % 4096 = 1714 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1715) % 4096 = 1715 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1716) % 4096 = 1716 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1717) % 4096 = 1717 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1718) % 4096 = 1718 by omega]; decide)
  · exact L (8*t + 3) 183 t 1719 (by omega) (d183 (8*t + 3))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1721) % 4096 = 1721 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1722) % 4096 = 1722 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1723) % 4096 = 1723 by omega]; decide)
  · exact d1724 t
  · exact L (8*t + 3) 189 t 1725 (by omega) (d189 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1726) % 4096 = 1726 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1727) % 4096 = 1727 by omega]; decide)
  · omega
  · exact d1729 t
  · exact h1 _ hy (by rw [show (4096*t + 1730) % 4096 = 1730 by omega]; decide)
  · exact L (8*t + 3) 195 t 1731 (by omega) (d195 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1732) % 4096 = 1732 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1733) % 4096 = 1733 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1734) % 4096 = 1734 by omega]; decide)
  · exact L (8*t + 3) 199 t 1735 (by omega) (d199 (8*t + 3))
  · omega
  · exact L (8*t + 3) 201 t 1737 (by omega) (d201 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1738) % 4096 = 1738 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1739) % 4096 = 1739 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1740) % 4096 = 1740 by omega]; decide)
  · exact d1741 t
  · exact L (8*t + 3) 206 t 1742 (by omega) (d206 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1743) % 4096 = 1743 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1745) % 4096 = 1745 by omega]; decide)
  · exact d1746 t
  · exact h1 _ hy (by rw [show (4096*t + 1747) % 4096 = 1747 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1748) % 4096 = 1748 by omega]; decide)
  · exact L (8*t + 3) 213 t 1749 (by omega) (d213 (8*t + 3))
  · exact L (8*t + 3) 214 t 1750 (by omega) (d214 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1751) % 4096 = 1751 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1753) % 4096 = 1753 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1754) % 4096 = 1754 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1755) % 4096 = 1755 by omega]; decide)
  · exact L (8*t + 3) 220 t 1756 (by omega) (d220 (8*t + 3))
  · exact d1757 t
  · exact h2 _ hy (by rw [show (4096*t + 1758) % 4096 = 1758 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1759) % 4096 = 1759 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1761) % 4096 = 1761 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1762) % 4096 = 1762 by omega]; decide)
  · exact L (8*t + 3) 227 t 1763 (by omega) (d227 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1764) % 4096 = 1764 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1765) % 4096 = 1765 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1766) % 4096 = 1766 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1767) % 4096 = 1767 by omega]; decide)
  · omega
  · exact L (8*t + 3) 233 t 1769 (by omega) (d233 (8*t + 3))
  · exact L (8*t + 3) 234 t 1770 (by omega) (d234 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1771) % 4096 = 1771 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1772) % 4096 = 1772 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1773) % 4096 = 1773 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1774) % 4096 = 1774 by omega]; decide)
  · exact d1775 t
  · omega
  · exact L (8*t + 3) 241 t 1777 (by omega) (d241 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1778) % 4096 = 1778 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1779) % 4096 = 1779 by omega]; decide)
  · exact d1780 t
  · exact h2 _ hy (by rw [show (4096*t + 1781) % 4096 = 1781 by omega]; decide)
  · exact L (8*t + 3) 246 t 1782 (by omega) (d246 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1783) % 4096 = 1783 by omega]; decide)
  · omega
  · exact d1785 t
  · exact h1 _ hy (by rw [show (4096*t + 1786) % 4096 = 1786 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1787) % 4096 = 1787 by omega]; decide)
  · exact L (8*t + 3) 252 t 1788 (by omega) (d252 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1789) % 4096 = 1789 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1790) % 4096 = 1790 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1791) % 4096 = 1791 by omega]; decide)
lemma b14 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 1792 ≤ r) (hr2 : r < 1920) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1793) % 4096 = 1793 by omega]; decide)
  · exact L (8*t + 3) 258 t 1794 (by omega) (d258 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1795) % 4096 = 1795 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1796) % 4096 = 1796 by omega]; decide)
  · exact d1797 t
  · exact h2 _ hy (by rw [show (4096*t + 1798) % 4096 = 1798 by omega]; decide)
  · exact L (8*t + 3) 263 t 1799 (by omega) (d263 (8*t + 3))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1801) % 4096 = 1801 by omega]; decide)
  · exact d1802 t
  · exact h1 _ hy (by rw [show (4096*t + 1803) % 4096 = 1803 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1804) % 4096 = 1804 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1805) % 4096 = 1805 by omega]; decide)
  · exact L (8*t + 3) 270 t 1806 (by omega) (d270 (8*t + 3))
  · exact L (8*t + 3) 271 t 1807 (by omega) (d271 (8*t + 3))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1809) % 4096 = 1809 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1810) % 4096 = 1810 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1811) % 4096 = 1811 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1812) % 4096 = 1812 by omega]; decide)
  · exact L (8*t + 3) 277 t 1813 (by omega) (d277 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1814) % 4096 = 1814 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1815) % 4096 = 1815 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1817) % 4096 = 1817 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1818) % 4096 = 1818 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1819) % 4096 = 1819 by omega]; decide)
  · exact L (8*t + 3) 284 t 1820 (by omega) (d284 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1821) % 4096 = 1821 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1822) % 4096 = 1822 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1823) % 4096 = 1823 by omega]; decide)
  · omega
  · exact d1825 t
  · exact L (8*t + 3) 290 t 1826 (by omega) (d290 (8*t + 3))
  · exact L (8*t + 3) 291 t 1827 (by omega) (d291 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1828) % 4096 = 1828 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1829) % 4096 = 1829 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1830) % 4096 = 1830 by omega]; decide)
  · exact d1831 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1833) % 4096 = 1833 by omega]; decide)
  · exact L (8*t + 3) 298 t 1834 (by omega) (d298 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1835) % 4096 = 1835 by omega]; decide)
  · exact d1836 t
  · exact h2 _ hy (by rw [show (4096*t + 1837) % 4096 = 1837 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1838) % 4096 = 1838 by omega]; decide)
  · exact L (8*t + 3) 303 t 1839 (by omega) (d303 (8*t + 3))
  · omega
  · exact L (8*t + 3) 305 t 1841 (by omega) (d305 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1842) % 4096 = 1842 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1843) % 4096 = 1843 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1844) % 4096 = 1844 by omega]; decide)
  · exact L (8*t + 3) 309 t 1845 (by omega) (d309 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1846) % 4096 = 1846 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1847) % 4096 = 1847 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1849) % 4096 = 1849 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1850) % 4096 = 1850 by omega]; decide)
  · exact L (8*t + 3) 315 t 1851 (by omega) (d315 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1852) % 4096 = 1852 by omega]; decide)
  · exact d1853 t
  · exact h2 _ hy (by rw [show (4096*t + 1854) % 4096 = 1854 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1855) % 4096 = 1855 by omega]; decide)
  · omega
  · exact L (8*t + 3) 321 t 1857 (by omega) (d321 (8*t + 3))
  · exact d1858 t
  · exact h1 _ hy (by rw [show (4096*t + 1859) % 4096 = 1859 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1860) % 4096 = 1860 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1861) % 4096 = 1861 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1862) % 4096 = 1862 by omega]; decide)
  · exact L (8*t + 3) 327 t 1863 (by omega) (d327 (8*t + 3))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1865) % 4096 = 1865 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1866) % 4096 = 1866 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1867) % 4096 = 1867 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1868) % 4096 = 1868 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1869) % 4096 = 1869 by omega]; decide)
  · exact L (8*t + 3) 334 t 1870 (by omega) (d334 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1871) % 4096 = 1871 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1873) % 4096 = 1873 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1874) % 4096 = 1874 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1875) % 4096 = 1875 by omega]; decide)
  · exact d1876 t
  · exact L (8*t + 3) 341 t 1877 (by omega) (d341 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1878) % 4096 = 1878 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1879) % 4096 = 1879 by omega]; decide)
  · omega
  · exact d1881 t
  · exact h1 _ hy (by rw [show (4096*t + 1882) % 4096 = 1882 by omega]; decide)
  · exact L (8*t + 3) 347 t 1883 (by omega) (d347 (8*t + 3))
  · exact L (8*t + 3) 348 t 1884 (by omega) (d348 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1885) % 4096 = 1885 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1886) % 4096 = 1886 by omega]; decide)
  · exact d1887 t
  · omega
  · exact L (8*t + 3) 353 t 1889 (by omega) (d353 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1890) % 4096 = 1890 by omega]; decide)
  · exact L (8*t + 3) 355 t 1891 (by omega) (d355 (8*t + 3))
  · exact d1892 t
  · exact h2 _ hy (by rw [show (4096*t + 1893) % 4096 = 1893 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1894) % 4096 = 1894 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1895) % 4096 = 1895 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1897) % 4096 = 1897 by omega]; decide)
  · exact L (8*t + 3) 362 t 1898 (by omega) (d362 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1899) % 4096 = 1899 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1900) % 4096 = 1900 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1901) % 4096 = 1901 by omega]; decide)
  · exact L (8*t + 3) 366 t 1902 (by omega) (d366 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1903) % 4096 = 1903 by omega]; decide)
  · omega
  · exact L (8*t + 3) 369 t 1905 (by omega) (d369 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1906) % 4096 = 1906 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1907) % 4096 = 1907 by omega]; decide)
  · exact L (8*t + 3) 372 t 1908 (by omega) (d372 (8*t + 3))
  · exact d1909 t
  · exact h2 _ hy (by rw [show (4096*t + 1910) % 4096 = 1910 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1911) % 4096 = 1911 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1913) % 4096 = 1913 by omega]; decide)
  · exact L (8*t + 3) 378 t 1914 (by omega) (d378 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1915) % 4096 = 1915 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1916) % 4096 = 1916 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1917) % 4096 = 1917 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1918) % 4096 = 1918 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1919) % 4096 = 1919 by omega]; decide)
lemma b15 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 1920 ≤ r) (hr2 : r < 2048) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1921) % 4096 = 1921 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1922) % 4096 = 1922 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1923) % 4096 = 1923 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1924) % 4096 = 1924 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1925) % 4096 = 1925 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1926) % 4096 = 1926 by omega]; decide)
  · exact L (8*t + 3) 391 t 1927 (by omega) (d391 (8*t + 3))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1929) % 4096 = 1929 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1930) % 4096 = 1930 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1931) % 4096 = 1931 by omega]; decide)
  · exact d1932 t
  · exact h2 _ hy (by rw [show (4096*t + 1933) % 4096 = 1933 by omega]; decide)
  · exact L (8*t + 3) 398 t 1934 (by omega) (d398 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1935) % 4096 = 1935 by omega]; decide)
  · omega
  · exact d1937 t
  · exact h1 _ hy (by rw [show (4096*t + 1938) % 4096 = 1938 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1939) % 4096 = 1939 by omega]; decide)
  · exact L (8*t + 3) 404 t 1940 (by omega) (d404 (8*t + 3))
  · exact L (8*t + 3) 405 t 1941 (by omega) (d405 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1942) % 4096 = 1942 by omega]; decide)
  · exact d1943 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1945) % 4096 = 1945 by omega]; decide)
  · exact L (8*t + 3) 410 t 1946 (by omega) (d410 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1947) % 4096 = 1947 by omega]; decide)
  · exact L (8*t + 3) 412 t 1948 (by omega) (d412 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1949) % 4096 = 1949 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1950) % 4096 = 1950 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1951) % 4096 = 1951 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1953) % 4096 = 1953 by omega]; decide)
  · exact d1954 t
  · exact L (8*t + 3) 419 t 1955 (by omega) (d419 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1956) % 4096 = 1956 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1957) % 4096 = 1957 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1958) % 4096 = 1958 by omega]; decide)
  · exact L (8*t + 3) 423 t 1959 (by omega) (d423 (8*t + 3))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1961) % 4096 = 1961 by omega]; decide)
  · exact L (8*t + 3) 426 t 1962 (by omega) (d426 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1963) % 4096 = 1963 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1964) % 4096 = 1964 by omega]; decide)
  · exact L (8*t + 3) 429 t 1965 (by omega) (d429 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 1966) % 4096 = 1966 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1967) % 4096 = 1967 by omega]; decide)
  · omega
  · exact L (8*t + 3) 433 t 1969 (by omega) (d433 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1970) % 4096 = 1970 by omega]; decide)
  · exact L (8*t + 3) 435 t 1971 (by omega) (d435 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1972) % 4096 = 1972 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1973) % 4096 = 1973 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1974) % 4096 = 1974 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1975) % 4096 = 1975 by omega]; decide)
  · omega
  · exact L (8*t + 3) 441 t 1977 (by omega) (d441 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 1978) % 4096 = 1978 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1979) % 4096 = 1979 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1980) % 4096 = 1980 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1981) % 4096 = 1981 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1982) % 4096 = 1982 by omega]; decide)
  · exact d1983 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 1985) % 4096 = 1985 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1986) % 4096 = 1986 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1987) % 4096 = 1987 by omega]; decide)
  · exact d1988 t
  · exact h2 _ hy (by rw [show (4096*t + 1989) % 4096 = 1989 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 1990) % 4096 = 1990 by omega]; decide)
  · exact L (8*t + 3) 455 t 1991 (by omega) (d455 (8*t + 3))
  · omega
  · exact d1993 t
  · exact h1 _ hy (by rw [show (4096*t + 1994) % 4096 = 1994 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1995) % 4096 = 1995 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 1996) % 4096 = 1996 by omega]; decide)
  · exact L (8*t + 3) 461 t 1997 (by omega) (d461 (8*t + 3))
  · exact L (8*t + 3) 462 t 1998 (by omega) (d462 (8*t + 3))
  · exact d1999 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2001) % 4096 = 2001 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2002) % 4096 = 2002 by omega]; decide)
  · exact L (8*t + 3) 467 t 2003 (by omega) (d467 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 2004) % 4096 = 2004 by omega]; decide)
  · exact L (8*t + 3) 469 t 2005 (by omega) (d469 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 2006) % 4096 = 2006 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2007) % 4096 = 2007 by omega]; decide)
  · omega
  · exact L (8*t + 3) 473 t 2009 (by omega) (d473 (8*t + 3))
  · exact d2010 t
  · exact h1 _ hy (by rw [show (4096*t + 2011) % 4096 = 2011 by omega]; decide)
  · exact L (8*t + 3) 476 t 2012 (by omega) (d476 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 2013) % 4096 = 2013 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2014) % 4096 = 2014 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2015) % 4096 = 2015 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2017) % 4096 = 2017 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2018) % 4096 = 2018 by omega]; decide)
  · exact L (8*t + 3) 483 t 2019 (by omega) (d483 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 2020) % 4096 = 2020 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2021) % 4096 = 2021 by omega]; decide)
  · exact L (8*t + 3) 486 t 2022 (by omega) (d486 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 2023) % 4096 = 2023 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2025) % 4096 = 2025 by omega]; decide)
  · exact L (8*t + 3) 490 t 2026 (by omega) (d490 (8*t + 3))
  · exact d2027 t
  · exact L (8*t + 3) 492 t 2028 (by omega) (d492 (8*t + 3))
  · exact h2 _ hy (by rw [show (4096*t + 2029) % 4096 = 2029 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2030) % 4096 = 2030 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2031) % 4096 = 2031 by omega]; decide)
  · omega
  · exact L (8*t + 3) 497 t 2033 (by omega) (d497 (8*t + 3))
  · exact L (8*t + 3) 498 t 2034 (by omega) (d498 (8*t + 3))
  · exact h1 _ hy (by rw [show (4096*t + 2035) % 4096 = 2035 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2036) % 4096 = 2036 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2037) % 4096 = 2037 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2038) % 4096 = 2038 by omega]; decide)
  · exact d2039 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2041) % 4096 = 2041 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2042) % 4096 = 2042 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2043) % 4096 = 2043 by omega]; decide)
  · exact d2044 t
  · exact h2 _ hy (by rw [show (4096*t + 2045) % 4096 = 2045 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2046) % 4096 = 2046 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2047) % 4096 = 2047 by omega]; decide)
lemma b16 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 2048 ≤ r) (hr2 : r < 2176) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact d2049 t
  · exact h1 _ hy (by rw [show (4096*t + 2050) % 4096 = 2050 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2051) % 4096 = 2051 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2052) % 4096 = 2052 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2053) % 4096 = 2053 by omega]; decide)
  · exact L (8*t + 4) 6 t 2054 (by omega) (d6 (8*t + 4))
  · exact L (8*t + 4) 7 t 2055 (by omega) (d7 (8*t + 4))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2057) % 4096 = 2057 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2058) % 4096 = 2058 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2059) % 4096 = 2059 by omega]; decide)
  · exact L (8*t + 4) 12 t 2060 (by omega) (d12 (8*t + 4))
  · exact d2061 t
  · exact L (8*t + 4) 14 t 2062 (by omega) (d14 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2063) % 4096 = 2063 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2065) % 4096 = 2065 by omega]; decide)
  · exact L (8*t + 4) 18 t 2066 (by omega) (d18 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2067) % 4096 = 2067 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2068) % 4096 = 2068 by omega]; decide)
  · exact L (8*t + 4) 21 t 2069 (by omega) (d21 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2070) % 4096 = 2070 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2071) % 4096 = 2071 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2073) % 4096 = 2073 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2074) % 4096 = 2074 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2075) % 4096 = 2075 by omega]; decide)
  · exact L (8*t + 4) 28 t 2076 (by omega) (d28 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2077) % 4096 = 2077 by omega]; decide)
  · exact d2078 t
  · exact L (8*t + 4) 31 t 2079 (by omega) (d31 (8*t + 4))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2081) % 4096 = 2081 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2082) % 4096 = 2082 by omega]; decide)
  · exact L (8*t + 4) 35 t 2083 (by omega) (d35 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2084) % 4096 = 2084 by omega]; decide)
  · exact L (8*t + 4) 37 t 2085 (by omega) (d37 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2086) % 4096 = 2086 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2087) % 4096 = 2087 by omega]; decide)
  · omega
  · exact d2089 t
  · exact L (8*t + 4) 42 t 2090 (by omega) (d42 (8*t + 4))
  · exact L (8*t + 4) 43 t 2091 (by omega) (d43 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2092) % 4096 = 2092 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2093) % 4096 = 2093 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2094) % 4096 = 2094 by omega]; decide)
  · exact d2095 t
  · omega
  · exact L (8*t + 4) 49 t 2097 (by omega) (d49 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2098) % 4096 = 2098 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2099) % 4096 = 2099 by omega]; decide)
  · exact d2100 t
  · exact h2 _ hy (by rw [show (4096*t + 2101) % 4096 = 2101 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2102) % 4096 = 2102 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2103) % 4096 = 2103 by omega]; decide)
  · omega
  · exact d2105 t
  · exact h1 _ hy (by rw [show (4096*t + 2106) % 4096 = 2106 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2107) % 4096 = 2107 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2108) % 4096 = 2108 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2109) % 4096 = 2109 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2110) % 4096 = 2110 by omega]; decide)
  · exact L (8*t + 4) 63 t 2111 (by omega) (d63 (8*t + 4))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2113) % 4096 = 2113 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2114) % 4096 = 2114 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2115) % 4096 = 2115 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2116) % 4096 = 2116 by omega]; decide)
  · exact L (8*t + 4) 69 t 2117 (by omega) (d69 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2118) % 4096 = 2118 by omega]; decide)
  · exact L (8*t + 4) 71 t 2119 (by omega) (d71 (8*t + 4))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2121) % 4096 = 2121 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2122) % 4096 = 2122 by omega]; decide)
  · exact L (8*t + 4) 75 t 2123 (by omega) (d75 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2124) % 4096 = 2124 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2125) % 4096 = 2125 by omega]; decide)
  · exact L (8*t + 4) 78 t 2126 (by omega) (d78 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2127) % 4096 = 2127 by omega]; decide)
  · omega
  · exact L (8*t + 4) 81 t 2129 (by omega) (d81 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2130) % 4096 = 2130 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2131) % 4096 = 2131 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2132) % 4096 = 2132 by omega]; decide)
  · exact L (8*t + 4) 85 t 2133 (by omega) (d85 (8*t + 4))
  · exact d2134 t
  · exact h2 _ hy (by rw [show (4096*t + 2135) % 4096 = 2135 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2137) % 4096 = 2137 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2138) % 4096 = 2138 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2139) % 4096 = 2139 by omega]; decide)
  · exact L (8*t + 4) 92 t 2140 (by omega) (d92 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2141) % 4096 = 2141 by omega]; decide)
  · exact L (8*t + 4) 94 t 2142 (by omega) (d94 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2143) % 4096 = 2143 by omega]; decide)
  · omega
  · exact d2145 t
  · exact h1 _ hy (by rw [show (4096*t + 2146) % 4096 = 2146 by omega]; decide)
  · exact L (8*t + 4) 99 t 2147 (by omega) (d99 (8*t + 4))
  · exact L (8*t + 4) 100 t 2148 (by omega) (d100 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2149) % 4096 = 2149 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2150) % 4096 = 2150 by omega]; decide)
  · exact d2151 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2153) % 4096 = 2153 by omega]; decide)
  · exact L (8*t + 4) 106 t 2154 (by omega) (d106 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2155) % 4096 = 2155 by omega]; decide)
  · exact d2156 t
  · exact h2 _ hy (by rw [show (4096*t + 2157) % 4096 = 2157 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2158) % 4096 = 2158 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2159) % 4096 = 2159 by omega]; decide)
  · omega
  · exact L (8*t + 4) 113 t 2161 (by omega) (d113 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2162) % 4096 = 2162 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2163) % 4096 = 2163 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2164) % 4096 = 2164 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2165) % 4096 = 2165 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2166) % 4096 = 2166 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2167) % 4096 = 2167 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2169) % 4096 = 2169 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2170) % 4096 = 2170 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2171) % 4096 = 2171 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2172) % 4096 = 2172 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2173) % 4096 = 2173 by omega]; decide)
  · exact L (8*t + 4) 126 t 2174 (by omega) (d126 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2175) % 4096 = 2175 by omega]; decide)
lemma b17 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 2176 ≤ r) (hr2 : r < 2304) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2177) % 4096 = 2177 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2178) % 4096 = 2178 by omega]; decide)
  · exact d2179 t
  · exact L (8*t + 4) 132 t 2180 (by omega) (d132 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2181) % 4096 = 2181 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2182) % 4096 = 2182 by omega]; decide)
  · exact L (8*t + 4) 135 t 2183 (by omega) (d135 (8*t + 4))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2185) % 4096 = 2185 by omega]; decide)
  · exact L (8*t + 4) 138 t 2186 (by omega) (d138 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2187) % 4096 = 2187 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2188) % 4096 = 2188 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2189) % 4096 = 2189 by omega]; decide)
  · exact L (8*t + 4) 142 t 2190 (by omega) (d142 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2191) % 4096 = 2191 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2193) % 4096 = 2193 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2194) % 4096 = 2194 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2195) % 4096 = 2195 by omega]; decide)
  · exact d2196 t
  · exact L (8*t + 4) 149 t 2197 (by omega) (d149 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2198) % 4096 = 2198 by omega]; decide)
  · exact L (8*t + 4) 151 t 2199 (by omega) (d151 (8*t + 4))
  · omega
  · exact d2201 t
  · exact h1 _ hy (by rw [show (4096*t + 2202) % 4096 = 2202 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2203) % 4096 = 2203 by omega]; decide)
  · exact L (8*t + 4) 156 t 2204 (by omega) (d156 (8*t + 4))
  · exact L (8*t + 4) 157 t 2205 (by omega) (d157 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2206) % 4096 = 2206 by omega]; decide)
  · exact d2207 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2209) % 4096 = 2209 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2210) % 4096 = 2210 by omega]; decide)
  · exact L (8*t + 4) 163 t 2211 (by omega) (d163 (8*t + 4))
  · exact d2212 t
  · exact h2 _ hy (by rw [show (4096*t + 2213) % 4096 = 2213 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2214) % 4096 = 2214 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2215) % 4096 = 2215 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2217) % 4096 = 2217 by omega]; decide)
  · exact L (8*t + 4) 170 t 2218 (by omega) (d170 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2219) % 4096 = 2219 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2220) % 4096 = 2220 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2221) % 4096 = 2221 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2222) % 4096 = 2222 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2223) % 4096 = 2223 by omega]; decide)
  · omega
  · exact L (8*t + 4) 177 t 2225 (by omega) (d177 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2226) % 4096 = 2226 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2227) % 4096 = 2227 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2228) % 4096 = 2228 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2229) % 4096 = 2229 by omega]; decide)
  · exact d2230 t
  · exact L (8*t + 4) 183 t 2231 (by omega) (d183 (8*t + 4))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2233) % 4096 = 2233 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2234) % 4096 = 2234 by omega]; decide)
  · exact d2235 t
  · exact h1 _ hy (by rw [show (4096*t + 2236) % 4096 = 2236 by omega]; decide)
  · exact L (8*t + 4) 189 t 2237 (by omega) (d189 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2238) % 4096 = 2238 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2239) % 4096 = 2239 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2241) % 4096 = 2241 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2242) % 4096 = 2242 by omega]; decide)
  · exact L (8*t + 4) 195 t 2243 (by omega) (d195 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2244) % 4096 = 2244 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2245) % 4096 = 2245 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2246) % 4096 = 2246 by omega]; decide)
  · exact L (8*t + 4) 199 t 2247 (by omega) (d199 (8*t + 4))
  · omega
  · exact L (8*t + 4) 201 t 2249 (by omega) (d201 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2250) % 4096 = 2250 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2251) % 4096 = 2251 by omega]; decide)
  · exact d2252 t
  · exact h2 _ hy (by rw [show (4096*t + 2253) % 4096 = 2253 by omega]; decide)
  · exact L (8*t + 4) 206 t 2254 (by omega) (d206 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2255) % 4096 = 2255 by omega]; decide)
  · omega
  · exact d2257 t
  · exact h1 _ hy (by rw [show (4096*t + 2258) % 4096 = 2258 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2259) % 4096 = 2259 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2260) % 4096 = 2260 by omega]; decide)
  · exact L (8*t + 4) 213 t 2261 (by omega) (d213 (8*t + 4))
  · exact L (8*t + 4) 214 t 2262 (by omega) (d214 (8*t + 4))
  · exact d2263 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2265) % 4096 = 2265 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2266) % 4096 = 2266 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2267) % 4096 = 2267 by omega]; decide)
  · exact L (8*t + 4) 220 t 2268 (by omega) (d220 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2269) % 4096 = 2269 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2270) % 4096 = 2270 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2271) % 4096 = 2271 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2273) % 4096 = 2273 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2274) % 4096 = 2274 by omega]; decide)
  · exact L (8*t + 4) 227 t 2275 (by omega) (d227 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2276) % 4096 = 2276 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2277) % 4096 = 2277 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2278) % 4096 = 2278 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2279) % 4096 = 2279 by omega]; decide)
  · omega
  · exact L (8*t + 4) 233 t 2281 (by omega) (d233 (8*t + 4))
  · exact L (8*t + 4) 234 t 2282 (by omega) (d234 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2283) % 4096 = 2283 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2284) % 4096 = 2284 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2285) % 4096 = 2285 by omega]; decide)
  · exact d2286 t
  · exact h2 _ hy (by rw [show (4096*t + 2287) % 4096 = 2287 by omega]; decide)
  · omega
  · exact L (8*t + 4) 241 t 2289 (by omega) (d241 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2290) % 4096 = 2290 by omega]; decide)
  · exact d2291 t
  · exact h1 _ hy (by rw [show (4096*t + 2292) % 4096 = 2292 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2293) % 4096 = 2293 by omega]; decide)
  · exact L (8*t + 4) 246 t 2294 (by omega) (d246 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2295) % 4096 = 2295 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2297) % 4096 = 2297 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2298) % 4096 = 2298 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2299) % 4096 = 2299 by omega]; decide)
  · exact L (8*t + 4) 252 t 2300 (by omega) (d252 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2301) % 4096 = 2301 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2302) % 4096 = 2302 by omega]; decide)
  · exact d2303 t
lemma b18 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 2304 ≤ r) (hr2 : r < 2432) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2305) % 4096 = 2305 by omega]; decide)
  · exact L (8*t + 4) 258 t 2306 (by omega) (d258 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2307) % 4096 = 2307 by omega]; decide)
  · exact d2308 t
  · exact h2 _ hy (by rw [show (4096*t + 2309) % 4096 = 2309 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2310) % 4096 = 2310 by omega]; decide)
  · exact L (8*t + 4) 263 t 2311 (by omega) (d263 (8*t + 4))
  · omega
  · exact d2313 t
  · exact h1 _ hy (by rw [show (4096*t + 2314) % 4096 = 2314 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2315) % 4096 = 2315 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2316) % 4096 = 2316 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2317) % 4096 = 2317 by omega]; decide)
  · exact L (8*t + 4) 270 t 2318 (by omega) (d270 (8*t + 4))
  · exact L (8*t + 4) 271 t 2319 (by omega) (d271 (8*t + 4))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2321) % 4096 = 2321 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2322) % 4096 = 2322 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2323) % 4096 = 2323 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2324) % 4096 = 2324 by omega]; decide)
  · exact L (8*t + 4) 277 t 2325 (by omega) (d277 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2326) % 4096 = 2326 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2327) % 4096 = 2327 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2329) % 4096 = 2329 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2330) % 4096 = 2330 by omega]; decide)
  · exact d2331 t
  · exact L (8*t + 4) 284 t 2332 (by omega) (d284 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2333) % 4096 = 2333 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2334) % 4096 = 2334 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2335) % 4096 = 2335 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2337) % 4096 = 2337 by omega]; decide)
  · exact L (8*t + 4) 290 t 2338 (by omega) (d290 (8*t + 4))
  · exact L (8*t + 4) 291 t 2339 (by omega) (d291 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2340) % 4096 = 2340 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2341) % 4096 = 2341 by omega]; decide)
  · exact d2342 t
  · exact h2 _ hy (by rw [show (4096*t + 2343) % 4096 = 2343 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2345) % 4096 = 2345 by omega]; decide)
  · exact L (8*t + 4) 298 t 2346 (by omega) (d298 (8*t + 4))
  · exact d2347 t
  · exact h1 _ hy (by rw [show (4096*t + 2348) % 4096 = 2348 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2349) % 4096 = 2349 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2350) % 4096 = 2350 by omega]; decide)
  · exact L (8*t + 4) 303 t 2351 (by omega) (d303 (8*t + 4))
  · omega
  · exact L (8*t + 4) 305 t 2353 (by omega) (d305 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2354) % 4096 = 2354 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2355) % 4096 = 2355 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2356) % 4096 = 2356 by omega]; decide)
  · exact L (8*t + 4) 309 t 2357 (by omega) (d309 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2358) % 4096 = 2358 by omega]; decide)
  · exact d2359 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2361) % 4096 = 2361 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2362) % 4096 = 2362 by omega]; decide)
  · exact L (8*t + 4) 315 t 2363 (by omega) (d315 (8*t + 4))
  · exact d2364 t
  · exact h2 _ hy (by rw [show (4096*t + 2365) % 4096 = 2365 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2366) % 4096 = 2366 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2367) % 4096 = 2367 by omega]; decide)
  · omega
  · exact L (8*t + 4) 321 t 2369 (by omega) (d321 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2370) % 4096 = 2370 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2371) % 4096 = 2371 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2372) % 4096 = 2372 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2373) % 4096 = 2373 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2374) % 4096 = 2374 by omega]; decide)
  · exact L (8*t + 4) 327 t 2375 (by omega) (d327 (8*t + 4))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2377) % 4096 = 2377 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2378) % 4096 = 2378 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2379) % 4096 = 2379 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2380) % 4096 = 2380 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2381) % 4096 = 2381 by omega]; decide)
  · exact L (8*t + 4) 334 t 2382 (by omega) (d334 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2383) % 4096 = 2383 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2385) % 4096 = 2385 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2386) % 4096 = 2386 by omega]; decide)
  · exact d2387 t
  · exact h1 _ hy (by rw [show (4096*t + 2388) % 4096 = 2388 by omega]; decide)
  · exact L (8*t + 4) 341 t 2389 (by omega) (d341 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2390) % 4096 = 2390 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2391) % 4096 = 2391 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2393) % 4096 = 2393 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2394) % 4096 = 2394 by omega]; decide)
  · exact L (8*t + 4) 347 t 2395 (by omega) (d347 (8*t + 4))
  · exact L (8*t + 4) 348 t 2396 (by omega) (d348 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2397) % 4096 = 2397 by omega]; decide)
  · exact d2398 t
  · exact h2 _ hy (by rw [show (4096*t + 2399) % 4096 = 2399 by omega]; decide)
  · omega
  · exact L (8*t + 4) 353 t 2401 (by omega) (d353 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2402) % 4096 = 2402 by omega]; decide)
  · exact L (8*t + 4) 355 t 2403 (by omega) (d355 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2404) % 4096 = 2404 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2405) % 4096 = 2405 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2406) % 4096 = 2406 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2407) % 4096 = 2407 by omega]; decide)
  · omega
  · exact d2409 t
  · exact L (8*t + 4) 362 t 2410 (by omega) (d362 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2411) % 4096 = 2411 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2412) % 4096 = 2412 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2413) % 4096 = 2413 by omega]; decide)
  · exact L (8*t + 4) 366 t 2414 (by omega) (d366 (8*t + 4))
  · exact d2415 t
  · omega
  · exact L (8*t + 4) 369 t 2417 (by omega) (d369 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2418) % 4096 = 2418 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2419) % 4096 = 2419 by omega]; decide)
  · exact L (8*t + 4) 372 t 2420 (by omega) (d372 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2421) % 4096 = 2421 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2422) % 4096 = 2422 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2423) % 4096 = 2423 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2425) % 4096 = 2425 by omega]; decide)
  · exact L (8*t + 4) 378 t 2426 (by omega) (d378 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2427) % 4096 = 2427 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2428) % 4096 = 2428 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2429) % 4096 = 2429 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2430) % 4096 = 2430 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2431) % 4096 = 2431 by omega]; decide)
lemma b19 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 2432 ≤ r) (hr2 : r < 2560) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2433) % 4096 = 2433 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2434) % 4096 = 2434 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2435) % 4096 = 2435 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2436) % 4096 = 2436 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2437) % 4096 = 2437 by omega]; decide)
  · exact d2438 t
  · exact L (8*t + 4) 391 t 2439 (by omega) (d391 (8*t + 4))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2441) % 4096 = 2441 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2442) % 4096 = 2442 by omega]; decide)
  · exact d2443 t
  · exact h1 _ hy (by rw [show (4096*t + 2444) % 4096 = 2444 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2445) % 4096 = 2445 by omega]; decide)
  · exact L (8*t + 4) 398 t 2446 (by omega) (d398 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2447) % 4096 = 2447 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2449) % 4096 = 2449 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2450) % 4096 = 2450 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2451) % 4096 = 2451 by omega]; decide)
  · exact L (8*t + 4) 404 t 2452 (by omega) (d404 (8*t + 4))
  · exact L (8*t + 4) 405 t 2453 (by omega) (d405 (8*t + 4))
  · exact d2454 t
  · exact h2 _ hy (by rw [show (4096*t + 2455) % 4096 = 2455 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2457) % 4096 = 2457 by omega]; decide)
  · exact L (8*t + 4) 410 t 2458 (by omega) (d410 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2459) % 4096 = 2459 by omega]; decide)
  · exact L (8*t + 4) 412 t 2460 (by omega) (d412 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2461) % 4096 = 2461 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2462) % 4096 = 2462 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2463) % 4096 = 2463 by omega]; decide)
  · omega
  · exact d2465 t
  · exact h1 _ hy (by rw [show (4096*t + 2466) % 4096 = 2466 by omega]; decide)
  · exact L (8*t + 4) 419 t 2467 (by omega) (d419 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2468) % 4096 = 2468 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2469) % 4096 = 2469 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2470) % 4096 = 2470 by omega]; decide)
  · exact L (8*t + 4) 423 t 2471 (by omega) (d423 (8*t + 4))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2473) % 4096 = 2473 by omega]; decide)
  · exact L (8*t + 4) 426 t 2474 (by omega) (d426 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2475) % 4096 = 2475 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2476) % 4096 = 2476 by omega]; decide)
  · exact L (8*t + 4) 429 t 2477 (by omega) (d429 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2478) % 4096 = 2478 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2479) % 4096 = 2479 by omega]; decide)
  · omega
  · exact L (8*t + 4) 433 t 2481 (by omega) (d433 (8*t + 4))
  · exact d2482 t
  · exact L (8*t + 4) 435 t 2483 (by omega) (d435 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2484) % 4096 = 2484 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2485) % 4096 = 2485 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2486) % 4096 = 2486 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2487) % 4096 = 2487 by omega]; decide)
  · omega
  · exact L (8*t + 4) 441 t 2489 (by omega) (d441 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2490) % 4096 = 2490 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2491) % 4096 = 2491 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2492) % 4096 = 2492 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2493) % 4096 = 2493 by omega]; decide)
  · exact d2494 t
  · exact h2 _ hy (by rw [show (4096*t + 2495) % 4096 = 2495 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2497) % 4096 = 2497 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2498) % 4096 = 2498 by omega]; decide)
  · exact d2499 t
  · exact h1 _ hy (by rw [show (4096*t + 2500) % 4096 = 2500 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2501) % 4096 = 2501 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2502) % 4096 = 2502 by omega]; decide)
  · exact L (8*t + 4) 455 t 2503 (by omega) (d455 (8*t + 4))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2505) % 4096 = 2505 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2506) % 4096 = 2506 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2507) % 4096 = 2507 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2508) % 4096 = 2508 by omega]; decide)
  · exact L (8*t + 4) 461 t 2509 (by omega) (d461 (8*t + 4))
  · exact L (8*t + 4) 462 t 2510 (by omega) (d462 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2511) % 4096 = 2511 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2513) % 4096 = 2513 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2514) % 4096 = 2514 by omega]; decide)
  · exact L (8*t + 4) 467 t 2515 (by omega) (d467 (8*t + 4))
  · exact d2516 t
  · exact L (8*t + 4) 469 t 2517 (by omega) (d469 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2518) % 4096 = 2518 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2519) % 4096 = 2519 by omega]; decide)
  · omega
  · exact L (8*t + 4) 473 t 2521 (by omega) (d473 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2522) % 4096 = 2522 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2523) % 4096 = 2523 by omega]; decide)
  · exact L (8*t + 4) 476 t 2524 (by omega) (d476 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2525) % 4096 = 2525 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2526) % 4096 = 2526 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2527) % 4096 = 2527 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2529) % 4096 = 2529 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2530) % 4096 = 2530 by omega]; decide)
  · exact L (8*t + 4) 483 t 2531 (by omega) (d483 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2532) % 4096 = 2532 by omega]; decide)
  · exact d2533 t
  · exact L (8*t + 4) 486 t 2534 (by omega) (d486 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2535) % 4096 = 2535 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2537) % 4096 = 2537 by omega]; decide)
  · exact L (8*t + 4) 490 t 2538 (by omega) (d490 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2539) % 4096 = 2539 by omega]; decide)
  · exact L (8*t + 4) 492 t 2540 (by omega) (d492 (8*t + 4))
  · exact h2 _ hy (by rw [show (4096*t + 2541) % 4096 = 2541 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2542) % 4096 = 2542 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2543) % 4096 = 2543 by omega]; decide)
  · omega
  · exact L (8*t + 4) 497 t 2545 (by omega) (d497 (8*t + 4))
  · exact L (8*t + 4) 498 t 2546 (by omega) (d498 (8*t + 4))
  · exact h1 _ hy (by rw [show (4096*t + 2547) % 4096 = 2547 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2548) % 4096 = 2548 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2549) % 4096 = 2549 by omega]; decide)
  · exact d2550 t
  · exact h2 _ hy (by rw [show (4096*t + 2551) % 4096 = 2551 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2553) % 4096 = 2553 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2554) % 4096 = 2554 by omega]; decide)
  · exact d2555 t
  · exact h1 _ hy (by rw [show (4096*t + 2556) % 4096 = 2556 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2557) % 4096 = 2557 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2558) % 4096 = 2558 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2559) % 4096 = 2559 by omega]; decide)
lemma b20 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 2560 ≤ r) (hr2 : r < 2688) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2561) % 4096 = 2561 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2562) % 4096 = 2562 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2563) % 4096 = 2563 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2564) % 4096 = 2564 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2565) % 4096 = 2565 by omega]; decide)
  · exact L (8*t + 5) 6 t 2566 (by omega) (d6 (8*t + 5))
  · exact L (8*t + 5) 7 t 2567 (by omega) (d7 (8*t + 5))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2569) % 4096 = 2569 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2570) % 4096 = 2570 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2571) % 4096 = 2571 by omega]; decide)
  · exact L (8*t + 5) 12 t 2572 (by omega) (d12 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2573) % 4096 = 2573 by omega]; decide)
  · exact L (8*t + 5) 14 t 2574 (by omega) (d14 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2575) % 4096 = 2575 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2577) % 4096 = 2577 by omega]; decide)
  · exact L (8*t + 5) 18 t 2578 (by omega) (d18 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2579) % 4096 = 2579 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2580) % 4096 = 2580 by omega]; decide)
  · exact L (8*t + 5) 21 t 2581 (by omega) (d21 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2582) % 4096 = 2582 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2583) % 4096 = 2583 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2585) % 4096 = 2585 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2586) % 4096 = 2586 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2587) % 4096 = 2587 by omega]; decide)
  · exact L (8*t + 5) 28 t 2588 (by omega) (d28 (8*t + 5))
  · exact d2589 t
  · exact h2 _ hy (by rw [show (4096*t + 2590) % 4096 = 2590 by omega]; decide)
  · exact L (8*t + 5) 31 t 2591 (by omega) (d31 (8*t + 5))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2593) % 4096 = 2593 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2594) % 4096 = 2594 by omega]; decide)
  · exact L (8*t + 5) 35 t 2595 (by omega) (d35 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2596) % 4096 = 2596 by omega]; decide)
  · exact L (8*t + 5) 37 t 2597 (by omega) (d37 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2598) % 4096 = 2598 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2599) % 4096 = 2599 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2601) % 4096 = 2601 by omega]; decide)
  · exact L (8*t + 5) 42 t 2602 (by omega) (d42 (8*t + 5))
  · exact L (8*t + 5) 43 t 2603 (by omega) (d43 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2604) % 4096 = 2604 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2605) % 4096 = 2605 by omega]; decide)
  · exact d2606 t
  · exact h2 _ hy (by rw [show (4096*t + 2607) % 4096 = 2607 by omega]; decide)
  · omega
  · exact L (8*t + 5) 49 t 2609 (by omega) (d49 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2610) % 4096 = 2610 by omega]; decide)
  · exact d2611 t
  · exact h1 _ hy (by rw [show (4096*t + 2612) % 4096 = 2612 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2613) % 4096 = 2613 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2614) % 4096 = 2614 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2615) % 4096 = 2615 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2617) % 4096 = 2617 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2618) % 4096 = 2618 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2619) % 4096 = 2619 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2620) % 4096 = 2620 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2621) % 4096 = 2621 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2622) % 4096 = 2622 by omega]; decide)
  · exact L (8*t + 5) 63 t 2623 (by omega) (d63 (8*t + 5))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2625) % 4096 = 2625 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2626) % 4096 = 2626 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2627) % 4096 = 2627 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2628) % 4096 = 2628 by omega]; decide)
  · exact L (8*t + 5) 69 t 2629 (by omega) (d69 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2630) % 4096 = 2630 by omega]; decide)
  · exact L (8*t + 5) 71 t 2631 (by omega) (d71 (8*t + 5))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2633) % 4096 = 2633 by omega]; decide)
  · exact d2634 t
  · exact L (8*t + 5) 75 t 2635 (by omega) (d75 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2636) % 4096 = 2636 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2637) % 4096 = 2637 by omega]; decide)
  · exact L (8*t + 5) 78 t 2638 (by omega) (d78 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2639) % 4096 = 2639 by omega]; decide)
  · omega
  · exact L (8*t + 5) 81 t 2641 (by omega) (d81 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2642) % 4096 = 2642 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2643) % 4096 = 2643 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2644) % 4096 = 2644 by omega]; decide)
  · exact L (8*t + 5) 85 t 2645 (by omega) (d85 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2646) % 4096 = 2646 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2647) % 4096 = 2647 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2649) % 4096 = 2649 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2650) % 4096 = 2650 by omega]; decide)
  · exact d2651 t
  · exact L (8*t + 5) 92 t 2652 (by omega) (d92 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2653) % 4096 = 2653 by omega]; decide)
  · exact L (8*t + 5) 94 t 2654 (by omega) (d94 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2655) % 4096 = 2655 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2657) % 4096 = 2657 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2658) % 4096 = 2658 by omega]; decide)
  · exact L (8*t + 5) 99 t 2659 (by omega) (d99 (8*t + 5))
  · exact L (8*t + 5) 100 t 2660 (by omega) (d100 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2661) % 4096 = 2661 by omega]; decide)
  · exact d2662 t
  · exact h2 _ hy (by rw [show (4096*t + 2663) % 4096 = 2663 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2665) % 4096 = 2665 by omega]; decide)
  · exact L (8*t + 5) 106 t 2666 (by omega) (d106 (8*t + 5))
  · exact d2667 t
  · exact h1 _ hy (by rw [show (4096*t + 2668) % 4096 = 2668 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2669) % 4096 = 2669 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2670) % 4096 = 2670 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2671) % 4096 = 2671 by omega]; decide)
  · omega
  · exact L (8*t + 5) 113 t 2673 (by omega) (d113 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2674) % 4096 = 2674 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2675) % 4096 = 2675 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2676) % 4096 = 2676 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2677) % 4096 = 2677 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2678) % 4096 = 2678 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2679) % 4096 = 2679 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2681) % 4096 = 2681 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2682) % 4096 = 2682 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2683) % 4096 = 2683 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2684) % 4096 = 2684 by omega]; decide)
  · exact d2685 t
  · exact L (8*t + 5) 126 t 2686 (by omega) (d126 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2687) % 4096 = 2687 by omega]; decide)
lemma b21 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 2688 ≤ r) (hr2 : r < 2816) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2689) % 4096 = 2689 by omega]; decide)
  · exact d2690 t
  · exact h1 _ hy (by rw [show (4096*t + 2691) % 4096 = 2691 by omega]; decide)
  · exact L (8*t + 5) 132 t 2692 (by omega) (d132 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2693) % 4096 = 2693 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2694) % 4096 = 2694 by omega]; decide)
  · exact L (8*t + 5) 135 t 2695 (by omega) (d135 (8*t + 5))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2697) % 4096 = 2697 by omega]; decide)
  · exact L (8*t + 5) 138 t 2698 (by omega) (d138 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2699) % 4096 = 2699 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2700) % 4096 = 2700 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2701) % 4096 = 2701 by omega]; decide)
  · exact L (8*t + 5) 142 t 2702 (by omega) (d142 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2703) % 4096 = 2703 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2705) % 4096 = 2705 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2706) % 4096 = 2706 by omega]; decide)
  · exact d2707 t
  · exact h1 _ hy (by rw [show (4096*t + 2708) % 4096 = 2708 by omega]; decide)
  · exact L (8*t + 5) 149 t 2709 (by omega) (d149 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2710) % 4096 = 2710 by omega]; decide)
  · exact L (8*t + 5) 151 t 2711 (by omega) (d151 (8*t + 5))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2713) % 4096 = 2713 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2714) % 4096 = 2714 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2715) % 4096 = 2715 by omega]; decide)
  · exact L (8*t + 5) 156 t 2716 (by omega) (d156 (8*t + 5))
  · exact L (8*t + 5) 157 t 2717 (by omega) (d157 (8*t + 5))
  · exact d2718 t
  · exact h2 _ hy (by rw [show (4096*t + 2719) % 4096 = 2719 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2721) % 4096 = 2721 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2722) % 4096 = 2722 by omega]; decide)
  · exact L (8*t + 5) 163 t 2723 (by omega) (d163 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2724) % 4096 = 2724 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2725) % 4096 = 2725 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2726) % 4096 = 2726 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2727) % 4096 = 2727 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2729) % 4096 = 2729 by omega]; decide)
  · exact L (8*t + 5) 170 t 2730 (by omega) (d170 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2731) % 4096 = 2731 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2732) % 4096 = 2732 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2733) % 4096 = 2733 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2734) % 4096 = 2734 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2735) % 4096 = 2735 by omega]; decide)
  · omega
  · exact L (8*t + 5) 177 t 2737 (by omega) (d177 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2738) % 4096 = 2738 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2739) % 4096 = 2739 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2740) % 4096 = 2740 by omega]; decide)
  · exact d2741 t
  · exact h2 _ hy (by rw [show (4096*t + 2742) % 4096 = 2742 by omega]; decide)
  · exact L (8*t + 5) 183 t 2743 (by omega) (d183 (8*t + 5))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2745) % 4096 = 2745 by omega]; decide)
  · exact d2746 t
  · exact h1 _ hy (by rw [show (4096*t + 2747) % 4096 = 2747 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2748) % 4096 = 2748 by omega]; decide)
  · exact L (8*t + 5) 189 t 2749 (by omega) (d189 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2750) % 4096 = 2750 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2751) % 4096 = 2751 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2753) % 4096 = 2753 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2754) % 4096 = 2754 by omega]; decide)
  · exact L (8*t + 5) 195 t 2755 (by omega) (d195 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2756) % 4096 = 2756 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2757) % 4096 = 2757 by omega]; decide)
  · exact d2758 t
  · exact L (8*t + 5) 199 t 2759 (by omega) (d199 (8*t + 5))
  · omega
  · exact L (8*t + 5) 201 t 2761 (by omega) (d201 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2762) % 4096 = 2762 by omega]; decide)
  · exact d2763 t
  · exact h1 _ hy (by rw [show (4096*t + 2764) % 4096 = 2764 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2765) % 4096 = 2765 by omega]; decide)
  · exact L (8*t + 5) 206 t 2766 (by omega) (d206 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2767) % 4096 = 2767 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2769) % 4096 = 2769 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2770) % 4096 = 2770 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2771) % 4096 = 2771 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2772) % 4096 = 2772 by omega]; decide)
  · exact L (8*t + 5) 213 t 2773 (by omega) (d213 (8*t + 5))
  · exact L (8*t + 5) 214 t 2774 (by omega) (d214 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2775) % 4096 = 2775 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2777) % 4096 = 2777 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2778) % 4096 = 2778 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2779) % 4096 = 2779 by omega]; decide)
  · exact L (8*t + 5) 220 t 2780 (by omega) (d220 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2781) % 4096 = 2781 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2782) % 4096 = 2782 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2783) % 4096 = 2783 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2785) % 4096 = 2785 by omega]; decide)
  · exact d2786 t
  · exact L (8*t + 5) 227 t 2787 (by omega) (d227 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2788) % 4096 = 2788 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2789) % 4096 = 2789 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2790) % 4096 = 2790 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2791) % 4096 = 2791 by omega]; decide)
  · omega
  · exact L (8*t + 5) 233 t 2793 (by omega) (d233 (8*t + 5))
  · exact L (8*t + 5) 234 t 2794 (by omega) (d234 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2795) % 4096 = 2795 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2796) % 4096 = 2796 by omega]; decide)
  · exact d2797 t
  · exact h2 _ hy (by rw [show (4096*t + 2798) % 4096 = 2798 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2799) % 4096 = 2799 by omega]; decide)
  · omega
  · exact L (8*t + 5) 241 t 2801 (by omega) (d241 (8*t + 5))
  · exact d2802 t
  · exact h1 _ hy (by rw [show (4096*t + 2803) % 4096 = 2803 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2804) % 4096 = 2804 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2805) % 4096 = 2805 by omega]; decide)
  · exact L (8*t + 5) 246 t 2806 (by omega) (d246 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2807) % 4096 = 2807 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2809) % 4096 = 2809 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2810) % 4096 = 2810 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2811) % 4096 = 2811 by omega]; decide)
  · exact L (8*t + 5) 252 t 2812 (by omega) (d252 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2813) % 4096 = 2813 by omega]; decide)
  · exact d2814 t
  · exact h2 _ hy (by rw [show (4096*t + 2815) % 4096 = 2815 by omega]; decide)
lemma b22 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 2816 ≤ r) (hr2 : r < 2944) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2817) % 4096 = 2817 by omega]; decide)
  · exact L (8*t + 5) 258 t 2818 (by omega) (d258 (8*t + 5))
  · exact d2819 t
  · exact h1 _ hy (by rw [show (4096*t + 2820) % 4096 = 2820 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2821) % 4096 = 2821 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2822) % 4096 = 2822 by omega]; decide)
  · exact L (8*t + 5) 263 t 2823 (by omega) (d263 (8*t + 5))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2825) % 4096 = 2825 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2826) % 4096 = 2826 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2827) % 4096 = 2827 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2828) % 4096 = 2828 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2829) % 4096 = 2829 by omega]; decide)
  · exact L (8*t + 5) 270 t 2830 (by omega) (d270 (8*t + 5))
  · exact L (8*t + 5) 271 t 2831 (by omega) (d271 (8*t + 5))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2833) % 4096 = 2833 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2834) % 4096 = 2834 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2835) % 4096 = 2835 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2836) % 4096 = 2836 by omega]; decide)
  · exact L (8*t + 5) 277 t 2837 (by omega) (d277 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2838) % 4096 = 2838 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2839) % 4096 = 2839 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2841) % 4096 = 2841 by omega]; decide)
  · exact d2842 t
  · exact h1 _ hy (by rw [show (4096*t + 2843) % 4096 = 2843 by omega]; decide)
  · exact L (8*t + 5) 284 t 2844 (by omega) (d284 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2845) % 4096 = 2845 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2846) % 4096 = 2846 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2847) % 4096 = 2847 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2849) % 4096 = 2849 by omega]; decide)
  · exact L (8*t + 5) 290 t 2850 (by omega) (d290 (8*t + 5))
  · exact L (8*t + 5) 291 t 2851 (by omega) (d291 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2852) % 4096 = 2852 by omega]; decide)
  · exact d2853 t
  · exact h2 _ hy (by rw [show (4096*t + 2854) % 4096 = 2854 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2855) % 4096 = 2855 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2857) % 4096 = 2857 by omega]; decide)
  · exact L (8*t + 5) 298 t 2858 (by omega) (d298 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2859) % 4096 = 2859 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2860) % 4096 = 2860 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2861) % 4096 = 2861 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2862) % 4096 = 2862 by omega]; decide)
  · exact L (8*t + 5) 303 t 2863 (by omega) (d303 (8*t + 5))
  · omega
  · exact L (8*t + 5) 305 t 2865 (by omega) (d305 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2866) % 4096 = 2866 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2867) % 4096 = 2867 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2868) % 4096 = 2868 by omega]; decide)
  · exact L (8*t + 5) 309 t 2869 (by omega) (d309 (8*t + 5))
  · exact d2870 t
  · exact h2 _ hy (by rw [show (4096*t + 2871) % 4096 = 2871 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2873) % 4096 = 2873 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2874) % 4096 = 2874 by omega]; decide)
  · exact L (8*t + 5) 315 t 2875 (by omega) (d315 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2876) % 4096 = 2876 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2877) % 4096 = 2877 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2878) % 4096 = 2878 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2879) % 4096 = 2879 by omega]; decide)
  · omega
  · exact L (8*t + 5) 321 t 2881 (by omega) (d321 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2882) % 4096 = 2882 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2883) % 4096 = 2883 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2884) % 4096 = 2884 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2885) % 4096 = 2885 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2886) % 4096 = 2886 by omega]; decide)
  · exact L (8*t + 5) 327 t 2887 (by omega) (d327 (8*t + 5))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2889) % 4096 = 2889 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2890) % 4096 = 2890 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2891) % 4096 = 2891 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2892) % 4096 = 2892 by omega]; decide)
  · exact d2893 t
  · exact L (8*t + 5) 334 t 2894 (by omega) (d334 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2895) % 4096 = 2895 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2897) % 4096 = 2897 by omega]; decide)
  · exact d2898 t
  · exact h1 _ hy (by rw [show (4096*t + 2899) % 4096 = 2899 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2900) % 4096 = 2900 by omega]; decide)
  · exact L (8*t + 5) 341 t 2901 (by omega) (d341 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2902) % 4096 = 2902 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2903) % 4096 = 2903 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2905) % 4096 = 2905 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2906) % 4096 = 2906 by omega]; decide)
  · exact L (8*t + 5) 347 t 2907 (by omega) (d347 (8*t + 5))
  · exact L (8*t + 5) 348 t 2908 (by omega) (d348 (8*t + 5))
  · exact d2909 t
  · exact h2 _ hy (by rw [show (4096*t + 2910) % 4096 = 2910 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2911) % 4096 = 2911 by omega]; decide)
  · omega
  · exact L (8*t + 5) 353 t 2913 (by omega) (d353 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2914) % 4096 = 2914 by omega]; decide)
  · exact L (8*t + 5) 355 t 2915 (by omega) (d355 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2916) % 4096 = 2916 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2917) % 4096 = 2917 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2918) % 4096 = 2918 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2919) % 4096 = 2919 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2921) % 4096 = 2921 by omega]; decide)
  · exact L (8*t + 5) 362 t 2922 (by omega) (d362 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2923) % 4096 = 2923 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2924) % 4096 = 2924 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2925) % 4096 = 2925 by omega]; decide)
  · exact L (8*t + 5) 366 t 2926 (by omega) (d366 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2927) % 4096 = 2927 by omega]; decide)
  · omega
  · exact L (8*t + 5) 369 t 2929 (by omega) (d369 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2930) % 4096 = 2930 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2931) % 4096 = 2931 by omega]; decide)
  · exact L (8*t + 5) 372 t 2932 (by omega) (d372 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2933) % 4096 = 2933 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2934) % 4096 = 2934 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2935) % 4096 = 2935 by omega]; decide)
  · omega
  · exact d2937 t
  · exact L (8*t + 5) 378 t 2938 (by omega) (d378 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2939) % 4096 = 2939 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2940) % 4096 = 2940 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2941) % 4096 = 2941 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2942) % 4096 = 2942 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2943) % 4096 = 2943 by omega]; decide)
lemma b23 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 2944 ≤ r) (hr2 : r < 3072) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2945) % 4096 = 2945 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2946) % 4096 = 2946 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2947) % 4096 = 2947 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2948) % 4096 = 2948 by omega]; decide)
  · exact d2949 t
  · exact h2 _ hy (by rw [show (4096*t + 2950) % 4096 = 2950 by omega]; decide)
  · exact L (8*t + 5) 391 t 2951 (by omega) (d391 (8*t + 5))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2953) % 4096 = 2953 by omega]; decide)
  · exact d2954 t
  · exact h1 _ hy (by rw [show (4096*t + 2955) % 4096 = 2955 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2956) % 4096 = 2956 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2957) % 4096 = 2957 by omega]; decide)
  · exact L (8*t + 5) 398 t 2958 (by omega) (d398 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2959) % 4096 = 2959 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2961) % 4096 = 2961 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2962) % 4096 = 2962 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2963) % 4096 = 2963 by omega]; decide)
  · exact L (8*t + 5) 404 t 2964 (by omega) (d404 (8*t + 5))
  · exact L (8*t + 5) 405 t 2965 (by omega) (d405 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2966) % 4096 = 2966 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2967) % 4096 = 2967 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2969) % 4096 = 2969 by omega]; decide)
  · exact L (8*t + 5) 410 t 2970 (by omega) (d410 (8*t + 5))
  · exact d2971 t
  · exact L (8*t + 5) 412 t 2972 (by omega) (d412 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2973) % 4096 = 2973 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2974) % 4096 = 2974 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2975) % 4096 = 2975 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2977) % 4096 = 2977 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 2978) % 4096 = 2978 by omega]; decide)
  · exact L (8*t + 5) 419 t 2979 (by omega) (d419 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2980) % 4096 = 2980 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2981) % 4096 = 2981 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2982) % 4096 = 2982 by omega]; decide)
  · exact L (8*t + 5) 423 t 2983 (by omega) (d423 (8*t + 5))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 2985) % 4096 = 2985 by omega]; decide)
  · exact L (8*t + 5) 426 t 2986 (by omega) (d426 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2987) % 4096 = 2987 by omega]; decide)
  · exact d2988 t
  · exact L (8*t + 5) 429 t 2989 (by omega) (d429 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 2990) % 4096 = 2990 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2991) % 4096 = 2991 by omega]; decide)
  · omega
  · exact L (8*t + 5) 433 t 2993 (by omega) (d433 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2994) % 4096 = 2994 by omega]; decide)
  · exact L (8*t + 5) 435 t 2995 (by omega) (d435 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 2996) % 4096 = 2996 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2997) % 4096 = 2997 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2998) % 4096 = 2998 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 2999) % 4096 = 2999 by omega]; decide)
  · omega
  · exact L (8*t + 5) 441 t 3001 (by omega) (d441 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 3002) % 4096 = 3002 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3003) % 4096 = 3003 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3004) % 4096 = 3004 by omega]; decide)
  · exact d3005 t
  · exact h2 _ hy (by rw [show (4096*t + 3006) % 4096 = 3006 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3007) % 4096 = 3007 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3009) % 4096 = 3009 by omega]; decide)
  · exact d3010 t
  · exact h1 _ hy (by rw [show (4096*t + 3011) % 4096 = 3011 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3012) % 4096 = 3012 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3013) % 4096 = 3013 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3014) % 4096 = 3014 by omega]; decide)
  · exact L (8*t + 5) 455 t 3015 (by omega) (d455 (8*t + 5))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3017) % 4096 = 3017 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3018) % 4096 = 3018 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3019) % 4096 = 3019 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3020) % 4096 = 3020 by omega]; decide)
  · exact L (8*t + 5) 461 t 3021 (by omega) (d461 (8*t + 5))
  · exact L (8*t + 5) 462 t 3022 (by omega) (d462 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 3023) % 4096 = 3023 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3025) % 4096 = 3025 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3026) % 4096 = 3026 by omega]; decide)
  · exact L (8*t + 5) 467 t 3027 (by omega) (d467 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 3028) % 4096 = 3028 by omega]; decide)
  · exact L (8*t + 5) 469 t 3029 (by omega) (d469 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 3030) % 4096 = 3030 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3031) % 4096 = 3031 by omega]; decide)
  · omega
  · exact L (8*t + 5) 473 t 3033 (by omega) (d473 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 3034) % 4096 = 3034 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3035) % 4096 = 3035 by omega]; decide)
  · exact L (8*t + 5) 476 t 3036 (by omega) (d476 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 3037) % 4096 = 3037 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3038) % 4096 = 3038 by omega]; decide)
  · exact d3039 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3041) % 4096 = 3041 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3042) % 4096 = 3042 by omega]; decide)
  · exact L (8*t + 5) 483 t 3043 (by omega) (d483 (8*t + 5))
  · exact d3044 t
  · exact h2 _ hy (by rw [show (4096*t + 3045) % 4096 = 3045 by omega]; decide)
  · exact L (8*t + 5) 486 t 3046 (by omega) (d486 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 3047) % 4096 = 3047 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3049) % 4096 = 3049 by omega]; decide)
  · exact L (8*t + 5) 490 t 3050 (by omega) (d490 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 3051) % 4096 = 3051 by omega]; decide)
  · exact L (8*t + 5) 492 t 3052 (by omega) (d492 (8*t + 5))
  · exact h2 _ hy (by rw [show (4096*t + 3053) % 4096 = 3053 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3054) % 4096 = 3054 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3055) % 4096 = 3055 by omega]; decide)
  · omega
  · exact L (8*t + 5) 497 t 3057 (by omega) (d497 (8*t + 5))
  · exact L (8*t + 5) 498 t 3058 (by omega) (d498 (8*t + 5))
  · exact h1 _ hy (by rw [show (4096*t + 3059) % 4096 = 3059 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3060) % 4096 = 3060 by omega]; decide)
  · exact d3061 t
  · exact h2 _ hy (by rw [show (4096*t + 3062) % 4096 = 3062 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3063) % 4096 = 3063 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3065) % 4096 = 3065 by omega]; decide)
  · exact d3066 t
  · exact h1 _ hy (by rw [show (4096*t + 3067) % 4096 = 3067 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3068) % 4096 = 3068 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3069) % 4096 = 3069 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3070) % 4096 = 3070 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3071) % 4096 = 3071 by omega]; decide)
lemma b24 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 3072 ≤ r) (hr2 : r < 3200) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3073) % 4096 = 3073 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3074) % 4096 = 3074 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3075) % 4096 = 3075 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3076) % 4096 = 3076 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3077) % 4096 = 3077 by omega]; decide)
  · exact L (8*t + 6) 6 t 3078 (by omega) (d6 (8*t + 6))
  · exact L (8*t + 6) 7 t 3079 (by omega) (d7 (8*t + 6))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3081) % 4096 = 3081 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3082) % 4096 = 3082 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3083) % 4096 = 3083 by omega]; decide)
  · exact L (8*t + 6) 12 t 3084 (by omega) (d12 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3085) % 4096 = 3085 by omega]; decide)
  · exact L (8*t + 6) 14 t 3086 (by omega) (d14 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3087) % 4096 = 3087 by omega]; decide)
  · omega
  · exact d3089 t
  · exact L (8*t + 6) 18 t 3090 (by omega) (d18 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3091) % 4096 = 3091 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3092) % 4096 = 3092 by omega]; decide)
  · exact L (8*t + 6) 21 t 3093 (by omega) (d21 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3094) % 4096 = 3094 by omega]; decide)
  · exact d3095 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3097) % 4096 = 3097 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3098) % 4096 = 3098 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3099) % 4096 = 3099 by omega]; decide)
  · exact L (8*t + 6) 28 t 3100 (by omega) (d28 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3101) % 4096 = 3101 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3102) % 4096 = 3102 by omega]; decide)
  · exact L (8*t + 6) 31 t 3103 (by omega) (d31 (8*t + 6))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3105) % 4096 = 3105 by omega]; decide)
  · exact d3106 t
  · exact L (8*t + 6) 35 t 3107 (by omega) (d35 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3108) % 4096 = 3108 by omega]; decide)
  · exact L (8*t + 6) 37 t 3109 (by omega) (d37 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3110) % 4096 = 3110 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3111) % 4096 = 3111 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3113) % 4096 = 3113 by omega]; decide)
  · exact L (8*t + 6) 42 t 3114 (by omega) (d42 (8*t + 6))
  · exact L (8*t + 6) 43 t 3115 (by omega) (d43 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3116) % 4096 = 3116 by omega]; decide)
  · exact d3117 t
  · exact h2 _ hy (by rw [show (4096*t + 3118) % 4096 = 3118 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3119) % 4096 = 3119 by omega]; decide)
  · omega
  · exact L (8*t + 6) 49 t 3121 (by omega) (d49 (8*t + 6))
  · exact d3122 t
  · exact h1 _ hy (by rw [show (4096*t + 3123) % 4096 = 3123 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3124) % 4096 = 3124 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3125) % 4096 = 3125 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3126) % 4096 = 3126 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3127) % 4096 = 3127 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3129) % 4096 = 3129 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3130) % 4096 = 3130 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3131) % 4096 = 3131 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3132) % 4096 = 3132 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3133) % 4096 = 3133 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3134) % 4096 = 3134 by omega]; decide)
  · exact L (8*t + 6) 63 t 3135 (by omega) (d63 (8*t + 6))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3137) % 4096 = 3137 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3138) % 4096 = 3138 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3139) % 4096 = 3139 by omega]; decide)
  · exact d3140 t
  · exact L (8*t + 6) 69 t 3141 (by omega) (d69 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3142) % 4096 = 3142 by omega]; decide)
  · exact L (8*t + 6) 71 t 3143 (by omega) (d71 (8*t + 6))
  · omega
  · exact d3145 t
  · exact h1 _ hy (by rw [show (4096*t + 3146) % 4096 = 3146 by omega]; decide)
  · exact L (8*t + 6) 75 t 3147 (by omega) (d75 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3148) % 4096 = 3148 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3149) % 4096 = 3149 by omega]; decide)
  · exact L (8*t + 6) 78 t 3150 (by omega) (d78 (8*t + 6))
  · exact d3151 t
  · omega
  · exact L (8*t + 6) 81 t 3153 (by omega) (d81 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3154) % 4096 = 3154 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3155) % 4096 = 3155 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3156) % 4096 = 3156 by omega]; decide)
  · exact L (8*t + 6) 85 t 3157 (by omega) (d85 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3158) % 4096 = 3158 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3159) % 4096 = 3159 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3161) % 4096 = 3161 by omega]; decide)
  · exact d3162 t
  · exact h1 _ hy (by rw [show (4096*t + 3163) % 4096 = 3163 by omega]; decide)
  · exact L (8*t + 6) 92 t 3164 (by omega) (d92 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3165) % 4096 = 3165 by omega]; decide)
  · exact L (8*t + 6) 94 t 3166 (by omega) (d94 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3167) % 4096 = 3167 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3169) % 4096 = 3169 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3170) % 4096 = 3170 by omega]; decide)
  · exact L (8*t + 6) 99 t 3171 (by omega) (d99 (8*t + 6))
  · exact L (8*t + 6) 100 t 3172 (by omega) (d100 (8*t + 6))
  · exact d3173 t
  · exact h2 _ hy (by rw [show (4096*t + 3174) % 4096 = 3174 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3175) % 4096 = 3175 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3177) % 4096 = 3177 by omega]; decide)
  · exact L (8*t + 6) 106 t 3178 (by omega) (d106 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3179) % 4096 = 3179 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3180) % 4096 = 3180 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3181) % 4096 = 3181 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3182) % 4096 = 3182 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3183) % 4096 = 3183 by omega]; decide)
  · omega
  · exact L (8*t + 6) 113 t 3185 (by omega) (d113 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3186) % 4096 = 3186 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3187) % 4096 = 3187 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3188) % 4096 = 3188 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3189) % 4096 = 3189 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3190) % 4096 = 3190 by omega]; decide)
  · exact d3191 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3193) % 4096 = 3193 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3194) % 4096 = 3194 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3195) % 4096 = 3195 by omega]; decide)
  · exact d3196 t
  · exact h2 _ hy (by rw [show (4096*t + 3197) % 4096 = 3197 by omega]; decide)
  · exact L (8*t + 6) 126 t 3198 (by omega) (d126 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3199) % 4096 = 3199 by omega]; decide)
lemma b25 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 3200 ≤ r) (hr2 : r < 3328) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact d3201 t
  · exact h1 _ hy (by rw [show (4096*t + 3202) % 4096 = 3202 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3203) % 4096 = 3203 by omega]; decide)
  · exact L (8*t + 6) 132 t 3204 (by omega) (d132 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3205) % 4096 = 3205 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3206) % 4096 = 3206 by omega]; decide)
  · exact L (8*t + 6) 135 t 3207 (by omega) (d135 (8*t + 6))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3209) % 4096 = 3209 by omega]; decide)
  · exact L (8*t + 6) 138 t 3210 (by omega) (d138 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3211) % 4096 = 3211 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3212) % 4096 = 3212 by omega]; decide)
  · exact d3213 t
  · exact L (8*t + 6) 142 t 3214 (by omega) (d142 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3215) % 4096 = 3215 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3217) % 4096 = 3217 by omega]; decide)
  · exact d3218 t
  · exact h1 _ hy (by rw [show (4096*t + 3219) % 4096 = 3219 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3220) % 4096 = 3220 by omega]; decide)
  · exact L (8*t + 6) 149 t 3221 (by omega) (d149 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3222) % 4096 = 3222 by omega]; decide)
  · exact L (8*t + 6) 151 t 3223 (by omega) (d151 (8*t + 6))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3225) % 4096 = 3225 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3226) % 4096 = 3226 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3227) % 4096 = 3227 by omega]; decide)
  · exact L (8*t + 6) 156 t 3228 (by omega) (d156 (8*t + 6))
  · exact L (8*t + 6) 157 t 3229 (by omega) (d157 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3230) % 4096 = 3230 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3231) % 4096 = 3231 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3233) % 4096 = 3233 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3234) % 4096 = 3234 by omega]; decide)
  · exact L (8*t + 6) 163 t 3235 (by omega) (d163 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3236) % 4096 = 3236 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3237) % 4096 = 3237 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3238) % 4096 = 3238 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3239) % 4096 = 3239 by omega]; decide)
  · omega
  · exact d3241 t
  · exact L (8*t + 6) 170 t 3242 (by omega) (d170 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3243) % 4096 = 3243 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3244) % 4096 = 3244 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3245) % 4096 = 3245 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3246) % 4096 = 3246 by omega]; decide)
  · exact d3247 t
  · omega
  · exact L (8*t + 6) 177 t 3249 (by omega) (d177 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3250) % 4096 = 3250 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3251) % 4096 = 3251 by omega]; decide)
  · exact d3252 t
  · exact h2 _ hy (by rw [show (4096*t + 3253) % 4096 = 3253 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3254) % 4096 = 3254 by omega]; decide)
  · exact L (8*t + 6) 183 t 3255 (by omega) (d183 (8*t + 6))
  · omega
  · exact d3257 t
  · exact h1 _ hy (by rw [show (4096*t + 3258) % 4096 = 3258 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3259) % 4096 = 3259 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3260) % 4096 = 3260 by omega]; decide)
  · exact L (8*t + 6) 189 t 3261 (by omega) (d189 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3262) % 4096 = 3262 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3263) % 4096 = 3263 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3265) % 4096 = 3265 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3266) % 4096 = 3266 by omega]; decide)
  · exact L (8*t + 6) 195 t 3267 (by omega) (d195 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3268) % 4096 = 3268 by omega]; decide)
  · exact d3269 t
  · exact h2 _ hy (by rw [show (4096*t + 3270) % 4096 = 3270 by omega]; decide)
  · exact L (8*t + 6) 199 t 3271 (by omega) (d199 (8*t + 6))
  · omega
  · exact L (8*t + 6) 201 t 3273 (by omega) (d201 (8*t + 6))
  · exact d3274 t
  · exact h1 _ hy (by rw [show (4096*t + 3275) % 4096 = 3275 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3276) % 4096 = 3276 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3277) % 4096 = 3277 by omega]; decide)
  · exact L (8*t + 6) 206 t 3278 (by omega) (d206 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3279) % 4096 = 3279 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3281) % 4096 = 3281 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3282) % 4096 = 3282 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3283) % 4096 = 3283 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3284) % 4096 = 3284 by omega]; decide)
  · exact L (8*t + 6) 213 t 3285 (by omega) (d213 (8*t + 6))
  · exact L (8*t + 6) 214 t 3286 (by omega) (d214 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3287) % 4096 = 3287 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3289) % 4096 = 3289 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3290) % 4096 = 3290 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3291) % 4096 = 3291 by omega]; decide)
  · exact L (8*t + 6) 220 t 3292 (by omega) (d220 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3293) % 4096 = 3293 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3294) % 4096 = 3294 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3295) % 4096 = 3295 by omega]; decide)
  · omega
  · exact d3297 t
  · exact h1 _ hy (by rw [show (4096*t + 3298) % 4096 = 3298 by omega]; decide)
  · exact L (8*t + 6) 227 t 3299 (by omega) (d227 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3300) % 4096 = 3300 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3301) % 4096 = 3301 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3302) % 4096 = 3302 by omega]; decide)
  · exact d3303 t
  · omega
  · exact L (8*t + 6) 233 t 3305 (by omega) (d233 (8*t + 6))
  · exact L (8*t + 6) 234 t 3306 (by omega) (d234 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3307) % 4096 = 3307 by omega]; decide)
  · exact d3308 t
  · exact h2 _ hy (by rw [show (4096*t + 3309) % 4096 = 3309 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3310) % 4096 = 3310 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3311) % 4096 = 3311 by omega]; decide)
  · omega
  · exact L (8*t + 6) 241 t 3313 (by omega) (d241 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3314) % 4096 = 3314 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3315) % 4096 = 3315 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3316) % 4096 = 3316 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3317) % 4096 = 3317 by omega]; decide)
  · exact L (8*t + 6) 246 t 3318 (by omega) (d246 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3319) % 4096 = 3319 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3321) % 4096 = 3321 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3322) % 4096 = 3322 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3323) % 4096 = 3323 by omega]; decide)
  · exact L (8*t + 6) 252 t 3324 (by omega) (d252 (8*t + 6))
  · exact d3325 t
  · exact h2 _ hy (by rw [show (4096*t + 3326) % 4096 = 3326 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3327) % 4096 = 3327 by omega]; decide)
lemma b26 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 3328 ≤ r) (hr2 : r < 3456) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3329) % 4096 = 3329 by omega]; decide)
  · exact L (8*t + 6) 258 t 3330 (by omega) (d258 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3331) % 4096 = 3331 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3332) % 4096 = 3332 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3333) % 4096 = 3333 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3334) % 4096 = 3334 by omega]; decide)
  · exact L (8*t + 6) 263 t 3335 (by omega) (d263 (8*t + 6))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3337) % 4096 = 3337 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3338) % 4096 = 3338 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3339) % 4096 = 3339 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3340) % 4096 = 3340 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3341) % 4096 = 3341 by omega]; decide)
  · exact L (8*t + 6) 270 t 3342 (by omega) (d270 (8*t + 6))
  · exact L (8*t + 6) 271 t 3343 (by omega) (d271 (8*t + 6))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3345) % 4096 = 3345 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3346) % 4096 = 3346 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3347) % 4096 = 3347 by omega]; decide)
  · exact d3348 t
  · exact L (8*t + 6) 277 t 3349 (by omega) (d277 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3350) % 4096 = 3350 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3351) % 4096 = 3351 by omega]; decide)
  · omega
  · exact d3353 t
  · exact h1 _ hy (by rw [show (4096*t + 3354) % 4096 = 3354 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3355) % 4096 = 3355 by omega]; decide)
  · exact L (8*t + 6) 284 t 3356 (by omega) (d284 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3357) % 4096 = 3357 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3358) % 4096 = 3358 by omega]; decide)
  · exact d3359 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3361) % 4096 = 3361 by omega]; decide)
  · exact L (8*t + 6) 290 t 3362 (by omega) (d290 (8*t + 6))
  · exact L (8*t + 6) 291 t 3363 (by omega) (d291 (8*t + 6))
  · exact d3364 t
  · exact h2 _ hy (by rw [show (4096*t + 3365) % 4096 = 3365 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3366) % 4096 = 3366 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3367) % 4096 = 3367 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3369) % 4096 = 3369 by omega]; decide)
  · exact L (8*t + 6) 298 t 3370 (by omega) (d298 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3371) % 4096 = 3371 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3372) % 4096 = 3372 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3373) % 4096 = 3373 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3374) % 4096 = 3374 by omega]; decide)
  · exact L (8*t + 6) 303 t 3375 (by omega) (d303 (8*t + 6))
  · omega
  · exact L (8*t + 6) 305 t 3377 (by omega) (d305 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3378) % 4096 = 3378 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3379) % 4096 = 3379 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3380) % 4096 = 3380 by omega]; decide)
  · exact L (8*t + 6) 309 t 3381 (by omega) (d309 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3382) % 4096 = 3382 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3383) % 4096 = 3383 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3385) % 4096 = 3385 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3386) % 4096 = 3386 by omega]; decide)
  · exact L (8*t + 6) 315 t 3387 (by omega) (d315 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3388) % 4096 = 3388 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3389) % 4096 = 3389 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3390) % 4096 = 3390 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3391) % 4096 = 3391 by omega]; decide)
  · omega
  · exact L (8*t + 6) 321 t 3393 (by omega) (d321 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3394) % 4096 = 3394 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3395) % 4096 = 3395 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3396) % 4096 = 3396 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3397) % 4096 = 3397 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3398) % 4096 = 3398 by omega]; decide)
  · exact L (8*t + 6) 327 t 3399 (by omega) (d327 (8*t + 6))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3401) % 4096 = 3401 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3402) % 4096 = 3402 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3403) % 4096 = 3403 by omega]; decide)
  · exact d3404 t
  · exact h2 _ hy (by rw [show (4096*t + 3405) % 4096 = 3405 by omega]; decide)
  · exact L (8*t + 6) 334 t 3406 (by omega) (d334 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3407) % 4096 = 3407 by omega]; decide)
  · omega
  · exact d3409 t
  · exact h1 _ hy (by rw [show (4096*t + 3410) % 4096 = 3410 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3411) % 4096 = 3411 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3412) % 4096 = 3412 by omega]; decide)
  · exact L (8*t + 6) 341 t 3413 (by omega) (d341 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3414) % 4096 = 3414 by omega]; decide)
  · exact d3415 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3417) % 4096 = 3417 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3418) % 4096 = 3418 by omega]; decide)
  · exact L (8*t + 6) 347 t 3419 (by omega) (d347 (8*t + 6))
  · exact L (8*t + 6) 348 t 3420 (by omega) (d348 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3421) % 4096 = 3421 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3422) % 4096 = 3422 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3423) % 4096 = 3423 by omega]; decide)
  · omega
  · exact L (8*t + 6) 353 t 3425 (by omega) (d353 (8*t + 6))
  · exact d3426 t
  · exact L (8*t + 6) 355 t 3427 (by omega) (d355 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3428) % 4096 = 3428 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3429) % 4096 = 3429 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3430) % 4096 = 3430 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3431) % 4096 = 3431 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3433) % 4096 = 3433 by omega]; decide)
  · exact L (8*t + 6) 362 t 3434 (by omega) (d362 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3435) % 4096 = 3435 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3436) % 4096 = 3436 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3437) % 4096 = 3437 by omega]; decide)
  · exact L (8*t + 6) 366 t 3438 (by omega) (d366 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3439) % 4096 = 3439 by omega]; decide)
  · omega
  · exact L (8*t + 6) 369 t 3441 (by omega) (d369 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3442) % 4096 = 3442 by omega]; decide)
  · exact d3443 t
  · exact L (8*t + 6) 372 t 3444 (by omega) (d372 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3445) % 4096 = 3445 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3446) % 4096 = 3446 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3447) % 4096 = 3447 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3449) % 4096 = 3449 by omega]; decide)
  · exact L (8*t + 6) 378 t 3450 (by omega) (d378 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3451) % 4096 = 3451 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3452) % 4096 = 3452 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3453) % 4096 = 3453 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3454) % 4096 = 3454 by omega]; decide)
  · exact d3455 t
lemma b27 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 3456 ≤ r) (hr2 : r < 3584) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3457) % 4096 = 3457 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3458) % 4096 = 3458 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3459) % 4096 = 3459 by omega]; decide)
  · exact d3460 t
  · exact h2 _ hy (by rw [show (4096*t + 3461) % 4096 = 3461 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3462) % 4096 = 3462 by omega]; decide)
  · exact L (8*t + 6) 391 t 3463 (by omega) (d391 (8*t + 6))
  · omega
  · exact d3465 t
  · exact h1 _ hy (by rw [show (4096*t + 3466) % 4096 = 3466 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3467) % 4096 = 3467 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3468) % 4096 = 3468 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3469) % 4096 = 3469 by omega]; decide)
  · exact L (8*t + 6) 398 t 3470 (by omega) (d398 (8*t + 6))
  · exact d3471 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3473) % 4096 = 3473 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3474) % 4096 = 3474 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3475) % 4096 = 3475 by omega]; decide)
  · exact L (8*t + 6) 404 t 3476 (by omega) (d404 (8*t + 6))
  · exact L (8*t + 6) 405 t 3477 (by omega) (d405 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3478) % 4096 = 3478 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3479) % 4096 = 3479 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3481) % 4096 = 3481 by omega]; decide)
  · exact L (8*t + 6) 410 t 3482 (by omega) (d410 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3483) % 4096 = 3483 by omega]; decide)
  · exact L (8*t + 6) 412 t 3484 (by omega) (d412 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3485) % 4096 = 3485 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3486) % 4096 = 3486 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3487) % 4096 = 3487 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3489) % 4096 = 3489 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3490) % 4096 = 3490 by omega]; decide)
  · exact L (8*t + 6) 419 t 3491 (by omega) (d419 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3492) % 4096 = 3492 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3493) % 4096 = 3493 by omega]; decide)
  · exact d3494 t
  · exact L (8*t + 6) 423 t 3495 (by omega) (d423 (8*t + 6))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3497) % 4096 = 3497 by omega]; decide)
  · exact L (8*t + 6) 426 t 3498 (by omega) (d426 (8*t + 6))
  · exact d3499 t
  · exact h1 _ hy (by rw [show (4096*t + 3500) % 4096 = 3500 by omega]; decide)
  · exact L (8*t + 6) 429 t 3501 (by omega) (d429 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3502) % 4096 = 3502 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3503) % 4096 = 3503 by omega]; decide)
  · omega
  · exact L (8*t + 6) 433 t 3505 (by omega) (d433 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3506) % 4096 = 3506 by omega]; decide)
  · exact L (8*t + 6) 435 t 3507 (by omega) (d435 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3508) % 4096 = 3508 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3509) % 4096 = 3509 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3510) % 4096 = 3510 by omega]; decide)
  · exact d3511 t
  · omega
  · exact L (8*t + 6) 441 t 3513 (by omega) (d441 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3514) % 4096 = 3514 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3515) % 4096 = 3515 by omega]; decide)
  · exact d3516 t
  · exact h2 _ hy (by rw [show (4096*t + 3517) % 4096 = 3517 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3518) % 4096 = 3518 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3519) % 4096 = 3519 by omega]; decide)
  · omega
  · exact d3521 t
  · exact h1 _ hy (by rw [show (4096*t + 3522) % 4096 = 3522 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3523) % 4096 = 3523 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3524) % 4096 = 3524 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3525) % 4096 = 3525 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3526) % 4096 = 3526 by omega]; decide)
  · exact L (8*t + 6) 455 t 3527 (by omega) (d455 (8*t + 6))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3529) % 4096 = 3529 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3530) % 4096 = 3530 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3531) % 4096 = 3531 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3532) % 4096 = 3532 by omega]; decide)
  · exact L (8*t + 6) 461 t 3533 (by omega) (d461 (8*t + 6))
  · exact L (8*t + 6) 462 t 3534 (by omega) (d462 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3535) % 4096 = 3535 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3537) % 4096 = 3537 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3538) % 4096 = 3538 by omega]; decide)
  · exact L (8*t + 6) 467 t 3539 (by omega) (d467 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3540) % 4096 = 3540 by omega]; decide)
  · exact L (8*t + 6) 469 t 3541 (by omega) (d469 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3542) % 4096 = 3542 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3543) % 4096 = 3543 by omega]; decide)
  · omega
  · exact L (8*t + 6) 473 t 3545 (by omega) (d473 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3546) % 4096 = 3546 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3547) % 4096 = 3547 by omega]; decide)
  · exact L (8*t + 6) 476 t 3548 (by omega) (d476 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3549) % 4096 = 3549 by omega]; decide)
  · exact d3550 t
  · exact h2 _ hy (by rw [show (4096*t + 3551) % 4096 = 3551 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3553) % 4096 = 3553 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3554) % 4096 = 3554 by omega]; decide)
  · exact L (8*t + 6) 483 t 3555 (by omega) (d483 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3556) % 4096 = 3556 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3557) % 4096 = 3557 by omega]; decide)
  · exact L (8*t + 6) 486 t 3558 (by omega) (d486 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3559) % 4096 = 3559 by omega]; decide)
  · omega
  · exact d3561 t
  · exact L (8*t + 6) 490 t 3562 (by omega) (d490 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3563) % 4096 = 3563 by omega]; decide)
  · exact L (8*t + 6) 492 t 3564 (by omega) (d492 (8*t + 6))
  · exact h2 _ hy (by rw [show (4096*t + 3565) % 4096 = 3565 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3566) % 4096 = 3566 by omega]; decide)
  · exact d3567 t
  · omega
  · exact L (8*t + 6) 497 t 3569 (by omega) (d497 (8*t + 6))
  · exact L (8*t + 6) 498 t 3570 (by omega) (d498 (8*t + 6))
  · exact h1 _ hy (by rw [show (4096*t + 3571) % 4096 = 3571 by omega]; decide)
  · exact d3572 t
  · exact h2 _ hy (by rw [show (4096*t + 3573) % 4096 = 3573 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3574) % 4096 = 3574 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3575) % 4096 = 3575 by omega]; decide)
  · omega
  · exact d3577 t
  · exact h1 _ hy (by rw [show (4096*t + 3578) % 4096 = 3578 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3579) % 4096 = 3579 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3580) % 4096 = 3580 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3581) % 4096 = 3581 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3582) % 4096 = 3582 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3583) % 4096 = 3583 by omega]; decide)
lemma b28 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 3584 ≤ r) (hr2 : r < 3712) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3585) % 4096 = 3585 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3586) % 4096 = 3586 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3587) % 4096 = 3587 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3588) % 4096 = 3588 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3589) % 4096 = 3589 by omega]; decide)
  · exact L (8*t + 7) 6 t 3590 (by omega) (d6 (8*t + 7))
  · exact L (8*t + 7) 7 t 3591 (by omega) (d7 (8*t + 7))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3593) % 4096 = 3593 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3594) % 4096 = 3594 by omega]; decide)
  · exact d3595 t
  · exact L (8*t + 7) 12 t 3596 (by omega) (d12 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3597) % 4096 = 3597 by omega]; decide)
  · exact L (8*t + 7) 14 t 3598 (by omega) (d14 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3599) % 4096 = 3599 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3601) % 4096 = 3601 by omega]; decide)
  · exact L (8*t + 7) 18 t 3602 (by omega) (d18 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3603) % 4096 = 3603 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3604) % 4096 = 3604 by omega]; decide)
  · exact L (8*t + 7) 21 t 3605 (by omega) (d21 (8*t + 7))
  · exact d3606 t
  · exact h2 _ hy (by rw [show (4096*t + 3607) % 4096 = 3607 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3609) % 4096 = 3609 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3610) % 4096 = 3610 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3611) % 4096 = 3611 by omega]; decide)
  · exact L (8*t + 7) 28 t 3612 (by omega) (d28 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3613) % 4096 = 3613 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3614) % 4096 = 3614 by omega]; decide)
  · exact L (8*t + 7) 31 t 3615 (by omega) (d31 (8*t + 7))
  · omega
  · exact d3617 t
  · exact h1 _ hy (by rw [show (4096*t + 3618) % 4096 = 3618 by omega]; decide)
  · exact L (8*t + 7) 35 t 3619 (by omega) (d35 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3620) % 4096 = 3620 by omega]; decide)
  · exact L (8*t + 7) 37 t 3621 (by omega) (d37 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3622) % 4096 = 3622 by omega]; decide)
  · exact d3623 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3625) % 4096 = 3625 by omega]; decide)
  · exact L (8*t + 7) 42 t 3626 (by omega) (d42 (8*t + 7))
  · exact L (8*t + 7) 43 t 3627 (by omega) (d43 (8*t + 7))
  · exact d3628 t
  · exact h2 _ hy (by rw [show (4096*t + 3629) % 4096 = 3629 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3630) % 4096 = 3630 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3631) % 4096 = 3631 by omega]; decide)
  · omega
  · exact L (8*t + 7) 49 t 3633 (by omega) (d49 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3634) % 4096 = 3634 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3635) % 4096 = 3635 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3636) % 4096 = 3636 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3637) % 4096 = 3637 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3638) % 4096 = 3638 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3639) % 4096 = 3639 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3641) % 4096 = 3641 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3642) % 4096 = 3642 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3643) % 4096 = 3643 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3644) % 4096 = 3644 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3645) % 4096 = 3645 by omega]; decide)
  · exact d3646 t
  · exact L (8*t + 7) 63 t 3647 (by omega) (d63 (8*t + 7))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3649) % 4096 = 3649 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3650) % 4096 = 3650 by omega]; decide)
  · exact d3651 t
  · exact h1 _ hy (by rw [show (4096*t + 3652) % 4096 = 3652 by omega]; decide)
  · exact L (8*t + 7) 69 t 3653 (by omega) (d69 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3654) % 4096 = 3654 by omega]; decide)
  · exact L (8*t + 7) 71 t 3655 (by omega) (d71 (8*t + 7))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3657) % 4096 = 3657 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3658) % 4096 = 3658 by omega]; decide)
  · exact L (8*t + 7) 75 t 3659 (by omega) (d75 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3660) % 4096 = 3660 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3661) % 4096 = 3661 by omega]; decide)
  · exact L (8*t + 7) 78 t 3662 (by omega) (d78 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3663) % 4096 = 3663 by omega]; decide)
  · omega
  · exact L (8*t + 7) 81 t 3665 (by omega) (d81 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3666) % 4096 = 3666 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3667) % 4096 = 3667 by omega]; decide)
  · exact d3668 t
  · exact L (8*t + 7) 85 t 3669 (by omega) (d85 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3670) % 4096 = 3670 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3671) % 4096 = 3671 by omega]; decide)
  · omega
  · exact d3673 t
  · exact h1 _ hy (by rw [show (4096*t + 3674) % 4096 = 3674 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3675) % 4096 = 3675 by omega]; decide)
  · exact L (8*t + 7) 92 t 3676 (by omega) (d92 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3677) % 4096 = 3677 by omega]; decide)
  · exact L (8*t + 7) 94 t 3678 (by omega) (d94 (8*t + 7))
  · exact d3679 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3681) % 4096 = 3681 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3682) % 4096 = 3682 by omega]; decide)
  · exact L (8*t + 7) 99 t 3683 (by omega) (d99 (8*t + 7))
  · exact L (8*t + 7) 100 t 3684 (by omega) (d100 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3685) % 4096 = 3685 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3686) % 4096 = 3686 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3687) % 4096 = 3687 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3689) % 4096 = 3689 by omega]; decide)
  · exact L (8*t + 7) 106 t 3690 (by omega) (d106 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3691) % 4096 = 3691 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3692) % 4096 = 3692 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3693) % 4096 = 3693 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3694) % 4096 = 3694 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3695) % 4096 = 3695 by omega]; decide)
  · omega
  · exact L (8*t + 7) 113 t 3697 (by omega) (d113 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3698) % 4096 = 3698 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3699) % 4096 = 3699 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3700) % 4096 = 3700 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3701) % 4096 = 3701 by omega]; decide)
  · exact d3702 t
  · exact h2 _ hy (by rw [show (4096*t + 3703) % 4096 = 3703 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3705) % 4096 = 3705 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3706) % 4096 = 3706 by omega]; decide)
  · exact d3707 t
  · exact h1 _ hy (by rw [show (4096*t + 3708) % 4096 = 3708 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3709) % 4096 = 3709 by omega]; decide)
  · exact L (8*t + 7) 126 t 3710 (by omega) (d126 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3711) % 4096 = 3711 by omega]; decide)
lemma b29 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 3712 ≤ r) (hr2 : r < 3840) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3713) % 4096 = 3713 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3714) % 4096 = 3714 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3715) % 4096 = 3715 by omega]; decide)
  · exact L (8*t + 7) 132 t 3716 (by omega) (d132 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3717) % 4096 = 3717 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3718) % 4096 = 3718 by omega]; decide)
  · exact L (8*t + 7) 135 t 3719 (by omega) (d135 (8*t + 7))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3721) % 4096 = 3721 by omega]; decide)
  · exact L (8*t + 7) 138 t 3722 (by omega) (d138 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3723) % 4096 = 3723 by omega]; decide)
  · exact d3724 t
  · exact h2 _ hy (by rw [show (4096*t + 3725) % 4096 = 3725 by omega]; decide)
  · exact L (8*t + 7) 142 t 3726 (by omega) (d142 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3727) % 4096 = 3727 by omega]; decide)
  · omega
  · exact d3729 t
  · exact h1 _ hy (by rw [show (4096*t + 3730) % 4096 = 3730 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3731) % 4096 = 3731 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3732) % 4096 = 3732 by omega]; decide)
  · exact L (8*t + 7) 149 t 3733 (by omega) (d149 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3734) % 4096 = 3734 by omega]; decide)
  · exact L (8*t + 7) 151 t 3735 (by omega) (d151 (8*t + 7))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3737) % 4096 = 3737 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3738) % 4096 = 3738 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3739) % 4096 = 3739 by omega]; decide)
  · exact L (8*t + 7) 156 t 3740 (by omega) (d156 (8*t + 7))
  · exact L (8*t + 7) 157 t 3741 (by omega) (d157 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3742) % 4096 = 3742 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3743) % 4096 = 3743 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3745) % 4096 = 3745 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3746) % 4096 = 3746 by omega]; decide)
  · exact L (8*t + 7) 163 t 3747 (by omega) (d163 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3748) % 4096 = 3748 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3749) % 4096 = 3749 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3750) % 4096 = 3750 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3751) % 4096 = 3751 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3753) % 4096 = 3753 by omega]; decide)
  · exact L (8*t + 7) 170 t 3754 (by omega) (d170 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3755) % 4096 = 3755 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3756) % 4096 = 3756 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3757) % 4096 = 3757 by omega]; decide)
  · exact d3758 t
  · exact h2 _ hy (by rw [show (4096*t + 3759) % 4096 = 3759 by omega]; decide)
  · omega
  · exact L (8*t + 7) 177 t 3761 (by omega) (d177 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3762) % 4096 = 3762 by omega]; decide)
  · exact d3763 t
  · exact h1 _ hy (by rw [show (4096*t + 3764) % 4096 = 3764 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3765) % 4096 = 3765 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3766) % 4096 = 3766 by omega]; decide)
  · exact L (8*t + 7) 183 t 3767 (by omega) (d183 (8*t + 7))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3769) % 4096 = 3769 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3770) % 4096 = 3770 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3771) % 4096 = 3771 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3772) % 4096 = 3772 by omega]; decide)
  · exact L (8*t + 7) 189 t 3773 (by omega) (d189 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3774) % 4096 = 3774 by omega]; decide)
  · exact d3775 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3777) % 4096 = 3777 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3778) % 4096 = 3778 by omega]; decide)
  · exact L (8*t + 7) 195 t 3779 (by omega) (d195 (8*t + 7))
  · exact d3780 t
  · exact h2 _ hy (by rw [show (4096*t + 3781) % 4096 = 3781 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3782) % 4096 = 3782 by omega]; decide)
  · exact L (8*t + 7) 199 t 3783 (by omega) (d199 (8*t + 7))
  · omega
  · exact L (8*t + 7) 201 t 3785 (by omega) (d201 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3786) % 4096 = 3786 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3787) % 4096 = 3787 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3788) % 4096 = 3788 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3789) % 4096 = 3789 by omega]; decide)
  · exact L (8*t + 7) 206 t 3790 (by omega) (d206 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3791) % 4096 = 3791 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3793) % 4096 = 3793 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3794) % 4096 = 3794 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3795) % 4096 = 3795 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3796) % 4096 = 3796 by omega]; decide)
  · exact L (8*t + 7) 213 t 3797 (by omega) (d213 (8*t + 7))
  · exact L (8*t + 7) 214 t 3798 (by omega) (d214 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3799) % 4096 = 3799 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3801) % 4096 = 3801 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3802) % 4096 = 3802 by omega]; decide)
  · exact d3803 t
  · exact L (8*t + 7) 220 t 3804 (by omega) (d220 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3805) % 4096 = 3805 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3806) % 4096 = 3806 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3807) % 4096 = 3807 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3809) % 4096 = 3809 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3810) % 4096 = 3810 by omega]; decide)
  · exact L (8*t + 7) 227 t 3811 (by omega) (d227 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3812) % 4096 = 3812 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3813) % 4096 = 3813 by omega]; decide)
  · exact d3814 t
  · exact h2 _ hy (by rw [show (4096*t + 3815) % 4096 = 3815 by omega]; decide)
  · omega
  · exact L (8*t + 7) 233 t 3817 (by omega) (d233 (8*t + 7))
  · exact L (8*t + 7) 234 t 3818 (by omega) (d234 (8*t + 7))
  · exact d3819 t
  · exact h1 _ hy (by rw [show (4096*t + 3820) % 4096 = 3820 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3821) % 4096 = 3821 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3822) % 4096 = 3822 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3823) % 4096 = 3823 by omega]; decide)
  · omega
  · exact L (8*t + 7) 241 t 3825 (by omega) (d241 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3826) % 4096 = 3826 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3827) % 4096 = 3827 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3828) % 4096 = 3828 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3829) % 4096 = 3829 by omega]; decide)
  · exact L (8*t + 7) 246 t 3830 (by omega) (d246 (8*t + 7))
  · exact d3831 t
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3833) % 4096 = 3833 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3834) % 4096 = 3834 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3835) % 4096 = 3835 by omega]; decide)
  · exact L (8*t + 7) 252 t 3836 (by omega) (d252 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3837) % 4096 = 3837 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3838) % 4096 = 3838 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3839) % 4096 = 3839 by omega]; decide)
lemma b30 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 3840 ≤ r) (hr2 : r < 3968) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3841) % 4096 = 3841 by omega]; decide)
  · exact L (8*t + 7) 258 t 3842 (by omega) (d258 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3843) % 4096 = 3843 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3844) % 4096 = 3844 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3845) % 4096 = 3845 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3846) % 4096 = 3846 by omega]; decide)
  · exact L (8*t + 7) 263 t 3847 (by omega) (d263 (8*t + 7))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3849) % 4096 = 3849 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3850) % 4096 = 3850 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3851) % 4096 = 3851 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3852) % 4096 = 3852 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3853) % 4096 = 3853 by omega]; decide)
  · exact L (8*t + 7) 270 t 3854 (by omega) (d270 (8*t + 7))
  · exact L (8*t + 7) 271 t 3855 (by omega) (d271 (8*t + 7))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3857) % 4096 = 3857 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3858) % 4096 = 3858 by omega]; decide)
  · exact d3859 t
  · exact h1 _ hy (by rw [show (4096*t + 3860) % 4096 = 3860 by omega]; decide)
  · exact L (8*t + 7) 277 t 3861 (by omega) (d277 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3862) % 4096 = 3862 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3863) % 4096 = 3863 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3865) % 4096 = 3865 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3866) % 4096 = 3866 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3867) % 4096 = 3867 by omega]; decide)
  · exact L (8*t + 7) 284 t 3868 (by omega) (d284 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3869) % 4096 = 3869 by omega]; decide)
  · exact d3870 t
  · exact h2 _ hy (by rw [show (4096*t + 3871) % 4096 = 3871 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3873) % 4096 = 3873 by omega]; decide)
  · exact L (8*t + 7) 290 t 3874 (by omega) (d290 (8*t + 7))
  · exact L (8*t + 7) 291 t 3875 (by omega) (d291 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3876) % 4096 = 3876 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3877) % 4096 = 3877 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3878) % 4096 = 3878 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3879) % 4096 = 3879 by omega]; decide)
  · omega
  · exact d3881 t
  · exact L (8*t + 7) 298 t 3882 (by omega) (d298 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3883) % 4096 = 3883 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3884) % 4096 = 3884 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3885) % 4096 = 3885 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3886) % 4096 = 3886 by omega]; decide)
  · exact L (8*t + 7) 303 t 3887 (by omega) (d303 (8*t + 7))
  · omega
  · exact L (8*t + 7) 305 t 3889 (by omega) (d305 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3890) % 4096 = 3890 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3891) % 4096 = 3891 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3892) % 4096 = 3892 by omega]; decide)
  · exact L (8*t + 7) 309 t 3893 (by omega) (d309 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3894) % 4096 = 3894 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3895) % 4096 = 3895 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3897) % 4096 = 3897 by omega]; decide)
  · exact d3898 t
  · exact L (8*t + 7) 315 t 3899 (by omega) (d315 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3900) % 4096 = 3900 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3901) % 4096 = 3901 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3902) % 4096 = 3902 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3903) % 4096 = 3903 by omega]; decide)
  · omega
  · exact L (8*t + 7) 321 t 3905 (by omega) (d321 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3906) % 4096 = 3906 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3907) % 4096 = 3907 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3908) % 4096 = 3908 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3909) % 4096 = 3909 by omega]; decide)
  · exact d3910 t
  · exact L (8*t + 7) 327 t 3911 (by omega) (d327 (8*t + 7))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3913) % 4096 = 3913 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3914) % 4096 = 3914 by omega]; decide)
  · exact d3915 t
  · exact h1 _ hy (by rw [show (4096*t + 3916) % 4096 = 3916 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3917) % 4096 = 3917 by omega]; decide)
  · exact L (8*t + 7) 334 t 3918 (by omega) (d334 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3919) % 4096 = 3919 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3921) % 4096 = 3921 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3922) % 4096 = 3922 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3923) % 4096 = 3923 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3924) % 4096 = 3924 by omega]; decide)
  · exact L (8*t + 7) 341 t 3925 (by omega) (d341 (8*t + 7))
  · exact d3926 t
  · exact h2 _ hy (by rw [show (4096*t + 3927) % 4096 = 3927 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3929) % 4096 = 3929 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3930) % 4096 = 3930 by omega]; decide)
  · exact L (8*t + 7) 347 t 3931 (by omega) (d347 (8*t + 7))
  · exact L (8*t + 7) 348 t 3932 (by omega) (d348 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3933) % 4096 = 3933 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3934) % 4096 = 3934 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3935) % 4096 = 3935 by omega]; decide)
  · omega
  · exact L (8*t + 7) 353 t 3937 (by omega) (d353 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3938) % 4096 = 3938 by omega]; decide)
  · exact L (8*t + 7) 355 t 3939 (by omega) (d355 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3940) % 4096 = 3940 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3941) % 4096 = 3941 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3942) % 4096 = 3942 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3943) % 4096 = 3943 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3945) % 4096 = 3945 by omega]; decide)
  · exact L (8*t + 7) 362 t 3946 (by omega) (d362 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3947) % 4096 = 3947 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3948) % 4096 = 3948 by omega]; decide)
  · exact d3949 t
  · exact L (8*t + 7) 366 t 3950 (by omega) (d366 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3951) % 4096 = 3951 by omega]; decide)
  · omega
  · exact L (8*t + 7) 369 t 3953 (by omega) (d369 (8*t + 7))
  · exact d3954 t
  · exact h1 _ hy (by rw [show (4096*t + 3955) % 4096 = 3955 by omega]; decide)
  · exact L (8*t + 7) 372 t 3956 (by omega) (d372 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3957) % 4096 = 3957 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3958) % 4096 = 3958 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3959) % 4096 = 3959 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3961) % 4096 = 3961 by omega]; decide)
  · exact L (8*t + 7) 378 t 3962 (by omega) (d378 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3963) % 4096 = 3963 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3964) % 4096 = 3964 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3965) % 4096 = 3965 by omega]; decide)
  · exact d3966 t
  · exact h2 _ hy (by rw [show (4096*t + 3967) % 4096 = 3967 by omega]; decide)
lemma b31 (h1 : H1) (h2 : H2) (t r : ℕ) (hr1 : 3968 ≤ r) (hr2 : r < 4096) (h0 : r % 8 ≠ 0) (hy : 2 ≤ 4096*t + r) : ∃ k : ℕ, (f^[k]) (4096*t + r) < 4096*t + r := by
  interval_cases r
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3969) % 4096 = 3969 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3970) % 4096 = 3970 by omega]; decide)
  · exact d3971 t
  · exact h1 _ hy (by rw [show (4096*t + 3972) % 4096 = 3972 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3973) % 4096 = 3973 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3974) % 4096 = 3974 by omega]; decide)
  · exact L (8*t + 7) 391 t 3975 (by omega) (d391 (8*t + 7))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3977) % 4096 = 3977 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3978) % 4096 = 3978 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3979) % 4096 = 3979 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3980) % 4096 = 3980 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3981) % 4096 = 3981 by omega]; decide)
  · exact L (8*t + 7) 398 t 3982 (by omega) (d398 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3983) % 4096 = 3983 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3985) % 4096 = 3985 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3986) % 4096 = 3986 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 3987) % 4096 = 3987 by omega]; decide)
  · exact L (8*t + 7) 404 t 3988 (by omega) (d404 (8*t + 7))
  · exact L (8*t + 7) 405 t 3989 (by omega) (d405 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3990) % 4096 = 3990 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3991) % 4096 = 3991 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 3993) % 4096 = 3993 by omega]; decide)
  · exact L (8*t + 7) 410 t 3994 (by omega) (d410 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 3995) % 4096 = 3995 by omega]; decide)
  · exact L (8*t + 7) 412 t 3996 (by omega) (d412 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 3997) % 4096 = 3997 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3998) % 4096 = 3998 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 3999) % 4096 = 3999 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 4001) % 4096 = 4001 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4002) % 4096 = 4002 by omega]; decide)
  · exact L (8*t + 7) 419 t 4003 (by omega) (d419 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 4004) % 4096 = 4004 by omega]; decide)
  · exact d4005 t
  · exact h2 _ hy (by rw [show (4096*t + 4006) % 4096 = 4006 by omega]; decide)
  · exact L (8*t + 7) 423 t 4007 (by omega) (d423 (8*t + 7))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 4009) % 4096 = 4009 by omega]; decide)
  · exact L (8*t + 7) 426 t 4010 (by omega) (d426 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 4011) % 4096 = 4011 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4012) % 4096 = 4012 by omega]; decide)
  · exact L (8*t + 7) 429 t 4013 (by omega) (d429 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 4014) % 4096 = 4014 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4015) % 4096 = 4015 by omega]; decide)
  · omega
  · exact L (8*t + 7) 433 t 4017 (by omega) (d433 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 4018) % 4096 = 4018 by omega]; decide)
  · exact L (8*t + 7) 435 t 4019 (by omega) (d435 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 4020) % 4096 = 4020 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4021) % 4096 = 4021 by omega]; decide)
  · exact d4022 t
  · exact h2 _ hy (by rw [show (4096*t + 4023) % 4096 = 4023 by omega]; decide)
  · omega
  · exact L (8*t + 7) 441 t 4025 (by omega) (d441 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 4026) % 4096 = 4026 by omega]; decide)
  · exact d4027 t
  · exact h1 _ hy (by rw [show (4096*t + 4028) % 4096 = 4028 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4029) % 4096 = 4029 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4030) % 4096 = 4030 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4031) % 4096 = 4031 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 4033) % 4096 = 4033 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4034) % 4096 = 4034 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4035) % 4096 = 4035 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4036) % 4096 = 4036 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4037) % 4096 = 4037 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4038) % 4096 = 4038 by omega]; decide)
  · exact L (8*t + 7) 455 t 4039 (by omega) (d455 (8*t + 7))
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 4041) % 4096 = 4041 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4042) % 4096 = 4042 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4043) % 4096 = 4043 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4044) % 4096 = 4044 by omega]; decide)
  · exact L (8*t + 7) 461 t 4045 (by omega) (d461 (8*t + 7))
  · exact L (8*t + 7) 462 t 4046 (by omega) (d462 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 4047) % 4096 = 4047 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 4049) % 4096 = 4049 by omega]; decide)
  · exact d4050 t
  · exact L (8*t + 7) 467 t 4051 (by omega) (d467 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 4052) % 4096 = 4052 by omega]; decide)
  · exact L (8*t + 7) 469 t 4053 (by omega) (d469 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 4054) % 4096 = 4054 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4055) % 4096 = 4055 by omega]; decide)
  · omega
  · exact L (8*t + 7) 473 t 4057 (by omega) (d473 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 4058) % 4096 = 4058 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4059) % 4096 = 4059 by omega]; decide)
  · exact L (8*t + 7) 476 t 4060 (by omega) (d476 (8*t + 7))
  · exact d4061 t
  · exact h2 _ hy (by rw [show (4096*t + 4062) % 4096 = 4062 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4063) % 4096 = 4063 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 4065) % 4096 = 4065 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4066) % 4096 = 4066 by omega]; decide)
  · exact L (8*t + 7) 483 t 4067 (by omega) (d483 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 4068) % 4096 = 4068 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4069) % 4096 = 4069 by omega]; decide)
  · exact L (8*t + 7) 486 t 4070 (by omega) (d486 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 4071) % 4096 = 4071 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 4073) % 4096 = 4073 by omega]; decide)
  · exact L (8*t + 7) 490 t 4074 (by omega) (d490 (8*t + 7))
  · exact h1 _ hy (by rw [show (4096*t + 4075) % 4096 = 4075 by omega]; decide)
  · exact L (8*t + 7) 492 t 4076 (by omega) (d492 (8*t + 7))
  · exact h2 _ hy (by rw [show (4096*t + 4077) % 4096 = 4077 by omega]; decide)
  · exact d4078 t
  · exact h2 _ hy (by rw [show (4096*t + 4079) % 4096 = 4079 by omega]; decide)
  · omega
  · exact L (8*t + 7) 497 t 4081 (by omega) (d497 (8*t + 7))
  · exact L (8*t + 7) 498 t 4082 (by omega) (d498 (8*t + 7))
  · exact d4083 t
  · exact h1 _ hy (by rw [show (4096*t + 4084) % 4096 = 4084 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4085) % 4096 = 4085 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4086) % 4096 = 4086 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4087) % 4096 = 4087 by omega]; decide)
  · omega
  · exact h1 _ hy (by rw [show (4096*t + 4089) % 4096 = 4089 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4090) % 4096 = 4090 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4091) % 4096 = 4091 by omega]; decide)
  · exact h1 _ hy (by rw [show (4096*t + 4092) % 4096 = 4092 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4093) % 4096 = 4093 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4094) % 4096 = 4094 by omega]; decide)
  · exact h2 _ hy (by rw [show (4096*t + 4095) % 4096 = 4095 by omega]; decide)
lemma dsc (h1 : H1) (h2 : H2) (y : ℕ) (hy : 2 ≤ y) : ∃ k : ℕ, (f^[k]) y < y := by
  by_cases h0 : y % 8 = 0
  · exact dz y h0 (by omega)
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 4096 ∧ y = 4096*t + r :=
    ⟨y / 4096, y % 4096, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod y 4096).symm⟩
  have h0' : r % 8 ≠ 0 := by omega
  rcases Nat.lt_or_ge r 128 with hlt0 | _
  · exact b0 h1 h2 t r (by omega) hlt0 h0' hy
  rcases Nat.lt_or_ge r 256 with hlt1 | _
  · exact b1 h1 h2 t r (by omega) hlt1 h0' hy
  rcases Nat.lt_or_ge r 384 with hlt2 | _
  · exact b2 h1 h2 t r (by omega) hlt2 h0' hy
  rcases Nat.lt_or_ge r 512 with hlt3 | _
  · exact b3 h1 h2 t r (by omega) hlt3 h0' hy
  rcases Nat.lt_or_ge r 640 with hlt4 | _
  · exact b4 h1 h2 t r (by omega) hlt4 h0' hy
  rcases Nat.lt_or_ge r 768 with hlt5 | _
  · exact b5 h1 h2 t r (by omega) hlt5 h0' hy
  rcases Nat.lt_or_ge r 896 with hlt6 | _
  · exact b6 h1 h2 t r (by omega) hlt6 h0' hy
  rcases Nat.lt_or_ge r 1024 with hlt7 | _
  · exact b7 h1 h2 t r (by omega) hlt7 h0' hy
  rcases Nat.lt_or_ge r 1152 with hlt8 | _
  · exact b8 h1 h2 t r (by omega) hlt8 h0' hy
  rcases Nat.lt_or_ge r 1280 with hlt9 | _
  · exact b9 h1 h2 t r (by omega) hlt9 h0' hy
  rcases Nat.lt_or_ge r 1408 with hlt10 | _
  · exact b10 h1 h2 t r (by omega) hlt10 h0' hy
  rcases Nat.lt_or_ge r 1536 with hlt11 | _
  · exact b11 h1 h2 t r (by omega) hlt11 h0' hy
  rcases Nat.lt_or_ge r 1664 with hlt12 | _
  · exact b12 h1 h2 t r (by omega) hlt12 h0' hy
  rcases Nat.lt_or_ge r 1792 with hlt13 | _
  · exact b13 h1 h2 t r (by omega) hlt13 h0' hy
  rcases Nat.lt_or_ge r 1920 with hlt14 | _
  · exact b14 h1 h2 t r (by omega) hlt14 h0' hy
  rcases Nat.lt_or_ge r 2048 with hlt15 | _
  · exact b15 h1 h2 t r (by omega) hlt15 h0' hy
  rcases Nat.lt_or_ge r 2176 with hlt16 | _
  · exact b16 h1 h2 t r (by omega) hlt16 h0' hy
  rcases Nat.lt_or_ge r 2304 with hlt17 | _
  · exact b17 h1 h2 t r (by omega) hlt17 h0' hy
  rcases Nat.lt_or_ge r 2432 with hlt18 | _
  · exact b18 h1 h2 t r (by omega) hlt18 h0' hy
  rcases Nat.lt_or_ge r 2560 with hlt19 | _
  · exact b19 h1 h2 t r (by omega) hlt19 h0' hy
  rcases Nat.lt_or_ge r 2688 with hlt20 | _
  · exact b20 h1 h2 t r (by omega) hlt20 h0' hy
  rcases Nat.lt_or_ge r 2816 with hlt21 | _
  · exact b21 h1 h2 t r (by omega) hlt21 h0' hy
  rcases Nat.lt_or_ge r 2944 with hlt22 | _
  · exact b22 h1 h2 t r (by omega) hlt22 h0' hy
  rcases Nat.lt_or_ge r 3072 with hlt23 | _
  · exact b23 h1 h2 t r (by omega) hlt23 h0' hy
  rcases Nat.lt_or_ge r 3200 with hlt24 | _
  · exact b24 h1 h2 t r (by omega) hlt24 h0' hy
  rcases Nat.lt_or_ge r 3328 with hlt25 | _
  · exact b25 h1 h2 t r (by omega) hlt25 h0' hy
  rcases Nat.lt_or_ge r 3456 with hlt26 | _
  · exact b26 h1 h2 t r (by omega) hlt26 h0' hy
  rcases Nat.lt_or_ge r 3584 with hlt27 | _
  · exact b27 h1 h2 t r (by omega) hlt27 h0' hy
  rcases Nat.lt_or_ge r 3712 with hlt28 | _
  · exact b28 h1 h2 t r (by omega) hlt28 h0' hy
  rcases Nat.lt_or_ge r 3840 with hlt29 | _
  · exact b29 h1 h2 t r (by omega) hlt29 h0' hy
  rcases Nat.lt_or_ge r 3968 with hlt30 | _
  · exact b30 h1 h2 t r (by omega) hlt30 h0' hy
  exact b31 h1 h2 t r (by omega) hr h0' hy
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329263.main := by
  intro h1 h2
  have key : ∀ y : ℕ, 1 ≤ y → ∃ j, (f^[j]) y = 1 := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro hy
      rcases Nat.lt_or_ge y 2 with hl | hl
      · exact ⟨0, by simp only [Function.iterate_zero, id]; omega⟩
      · obtain ⟨k, hk⟩ := dsc h1 h2 y hl
        obtain ⟨j, hj⟩ := ih _ hk (iter_pos k y hy)
        exact ⟨j + k, by rw [Function.iterate_add_apply, hj]⟩
  exact key

end OMA.R_oeis_a329263_R2
