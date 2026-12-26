import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H1_R2_H1_R1

-- Step JugglerConjecture.juggler_conjecture.R2.H1.R2.H1.R1.H1: for every n in the window an explicit k with an even iterate (k = 0 for even n; up to k = 15); each Nat.sqrt step is certified by b^2 <= a^3 < (b+1)^2.

private theorem step (a b : ℕ) (h1 : b * b ≤ a ^ 3) (h2 : a ^ 3 < (b + 1) * (b + 1)) :
    Nat.sqrt (a ^ 3) = b := (Nat.eq_sqrt.2 ⟨h1, h2⟩).symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R2_H1_R1.H1 := by
  intro n h1 h2 _ _ _
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100003 ^ 3)) ^ 3)) ^ 3))
      rw [step 100003 31624199 (by norm_num) (by norm_num),
        step 31624199 177839939239 (by norm_num) (by norm_num),
        step 177839939239 74997010481949018 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100005 ^ 3))
      rw [step 100005 31625148 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100007 ^ 3)) ^ 3))
      rw [step 100007 31626097 (by norm_num) (by norm_num),
        step 31626097 177855949696 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100009 ^ 3)) ^ 3))
      rw [step 100009 31627045 (by norm_num) (by norm_num),
        step 31627045 177863946670 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100011 ^ 3))
      rw [step 100011 31627994 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100013 ^ 3)) ^ 3))
      rw [step 100013 31628943 (by norm_num) (by norm_num),
        step 31628943 177879957848 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100015 ^ 3)) ^ 3)) ^ 3))
      rw [step 100015 31629891 (by norm_num) (by norm_num),
        step 31629891 177887955181 (by norm_num) (by norm_num),
        step 177887955181 75027385788896702 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100017 ^ 3))
      rw [step 100017 31630840 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100019 ^ 3)) ^ 3))
      rw [step 100019 31631789 (by norm_num) (by norm_num),
        step 31631789 177903967080 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100021 ^ 3))
      rw [step 100021 31632738 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100023 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100023 31633687 (by norm_num) (by norm_num),
        step 31633687 177919979459 (by norm_num) (by norm_num),
        step 177919979459 75047646907679403 (by norm_num) (by norm_num),
        step 75047646907679403 20559171979350647664443334 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100025 ^ 3)) ^ 3))
      rw [step 100025 31634635 (by norm_num) (by norm_num),
        step 31634635 177927977392 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100027 ^ 3))
      rw [step 100027 31635584 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨6, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100029 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100029 31636533 (by norm_num) (by norm_num),
        step 31636533 177943990491 (by norm_num) (by norm_num),
        step 177943990491 75062839402513871 (by norm_num) (by norm_num),
        step 75062839402513871 20565415231485737664428449 (by norm_num) (by norm_num),
        step 20565415231485737664428449 93262321978904113302003944594909878973 (by norm_num) (by norm_num),
        step 93262321978904113302003944594909878973 900656807676871011448628887150346509260369289587331001600 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100031 ^ 3))
      rw [step 100031 31637482 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100033 ^ 3)) ^ 3))
      rw [step 100033 31638431 (by norm_num) (by norm_num),
        step 31638431 177960004070 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100035 ^ 3))
      rw [step 100035 31639380 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100037 ^ 3))
      rw [step 100037 31640328 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100039 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100039 31641277 (by norm_num) (by norm_num),
        step 31641277 177984016903 (by norm_num) (by norm_num),
        step 177984016903 75088167583682497 (by norm_num) (by norm_num),
        step 75088167583682497 20575825079511335411798746 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100041 ^ 3))
      rw [step 100041 31642226 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100043 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100043 31643175 (by norm_num) (by norm_num),
        step 31643175 178000031683 (by norm_num) (by norm_num),
        step 178000031683 75098302321244599 (by norm_num) (by norm_num),
        step 75098302321244599 20579990934737154390030863 (by norm_num) (by norm_num),
        step 20579990934737154390030863 93361488814171669034688704787010995106 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100045 ^ 3))
      rw [step 100045 31644124 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100047 ^ 3)) ^ 3)) ^ 3))
      rw [step 100047 31645073 (by norm_num) (by norm_num),
        step 31645073 178016046943 (by norm_num) (by norm_num),
        step 178016046943 75108437818513486 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100049 ^ 3))
      rw [step 100049 31646022 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100051 ^ 3)) ^ 3))
      rw [step 100051 31646971 (by norm_num) (by norm_num),
        step 31646971 178032062684 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100053 ^ 3))
      rw [step 100053 31647920 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100055 ^ 3))
      rw [step 100055 31648868 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100057 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100057 31649817 (by norm_num) (by norm_num),
        step 31649817 178056078757 (by norm_num) (by norm_num),
        step 178056078757 75133774545967893 (by norm_num) (by norm_num),
        step 75133774545967893 20594573906098333372782770 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100059 ^ 3))
      rw [step 100059 31650766 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100061 ^ 3)) ^ 3))
      rw [step 100061 31651715 (by norm_num) (by norm_num),
        step 31651715 178072095698 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100063 ^ 3))
      rw [step 100063 31652664 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100065 ^ 3)) ^ 3))
      rw [step 100065 31653613 (by norm_num) (by norm_num),
        step 31653613 178088113120 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100067 ^ 3))
      rw [step 100067 31654562 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100069 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100069 31655511 (by norm_num) (by norm_num),
        step 31655511 178104131021 (by norm_num) (by norm_num),
        step 178104131021 75164191296408851 (by norm_num) (by norm_num),
        step 75164191296408851 20607081265409844328182060 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100071 ^ 3))
      rw [step 100071 31656460 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100073 ^ 3)) ^ 3)) ^ 3))
      rw [step 100073 31657409 (by norm_num) (by norm_num),
        step 31657409 178120149403 (by norm_num) (by norm_num),
        step 178120149403 75174331733297278 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100075 ^ 3))
      rw [step 100075 31658358 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100077 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100077 31659307 (by norm_num) (by norm_num),
        step 31659307 178136168265 (by norm_num) (by norm_num),
        step 178136168265 75184472930046255 (by norm_num) (by norm_num),
        step 75184472930046255 20615422473990792461451039 (by norm_num) (by norm_num),
        step 20615422473990792461451039 93602696254721114748514279775906171330 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100079 ^ 3))
      rw [step 100079 31660256 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100081 ^ 3))
      rw [step 100081 31661206 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100083 ^ 3)) ^ 3)) ^ 3))
      rw [step 100083 31662155 (by norm_num) (by norm_num),
        step 31662155 178160205899 (by norm_num) (by norm_num),
        step 178160205899 75199691494249104 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100085 ^ 3))
      rw [step 100085 31663104 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100087 ^ 3)) ^ 3)) ^ 3))
      rw [step 100087 31664053 (by norm_num) (by norm_num),
        step 31664053 178176225961 (by norm_num) (by norm_num),
        step 178176225961 75209834590979360 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100089 ^ 3))
      rw [step 100089 31665002 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100091 ^ 3)) ^ 3))
      rw [step 100091 31665951 (by norm_num) (by norm_num),
        step 31665951 178192246504 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100093 ^ 3))
      rw [step 100093 31666900 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100095 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100095 31667849 (by norm_num) (by norm_num),
        step 31667849 178208267527 (by norm_num) (by norm_num),
        step 178208267527 75230123065523561 (by norm_num) (by norm_num),
        step 75230123065523561 20634201078741584845501646 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100097 ^ 3))
      rw [step 100097 31668798 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100099 ^ 3))
      rw [step 100099 31669748 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100101 ^ 3)) ^ 3)) ^ 3))
      rw [step 100101 31670697 (by norm_num) (by norm_num),
        step 31670697 178232308403 (by norm_num) (by norm_num),
        step 178232308403 75245346762046624 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100103 ^ 3))
      rw [step 100103 31671646 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100105 ^ 3)) ^ 3)) ^ 3))
      rw [step 100105 31672595 (by norm_num) (by norm_num),
        step 31672595 178248330627 (by norm_num) (by norm_num),
        step 178248330627 75255493280140324 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100107 ^ 3))
      rw [step 100107 31673544 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100109 ^ 3)) ^ 3))
      rw [step 100109 31674493 (by norm_num) (by norm_num),
        step 31674493 178264353330 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100111 ^ 3)) ^ 3))
      rw [step 100111 31675443 (by norm_num) (by norm_num),
        step 31675443 178272373304 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100113 ^ 3))
      rw [step 100113 31676392 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100115 ^ 3)) ^ 3))
      rw [step 100115 31677341 (by norm_num) (by norm_num),
        step 31677341 178288396728 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100117 ^ 3))
      rw [step 100117 31678290 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100119 ^ 3))
      rw [step 100119 31679240 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100121 ^ 3)) ^ 3)) ^ 3))
      rw [step 100121 31680189 (by norm_num) (by norm_num),
        step 31680189 178312441207 (by norm_num) (by norm_num),
        step 178312441207 75296097647390086 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100123 ^ 3))
      rw [step 100123 31681138 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100125 ^ 3)) ^ 3)) ^ 3))
      rw [step 100125 31682087 (by norm_num) (by norm_num),
        step 31682087 178328465831 (by norm_num) (by norm_num),
        step 178328465831 75306247966292048 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100127 ^ 3)) ^ 3))
      rw [step 100127 31683037 (by norm_num) (by norm_num),
        step 31683037 178336486766 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100129 ^ 3))
      rw [step 100129 31683986 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100131 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100131 31684935 (by norm_num) (by norm_num),
        step 31684935 178352512111 (by norm_num) (by norm_num),
        step 178352512111 75321480218969551 (by norm_num) (by norm_num),
        step 75321480218969551 20671798798470793696069900 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100133 ^ 3)) ^ 3))
      rw [step 100133 31685885 (by norm_num) (by norm_num),
        step 31685885 178360533406 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100135 ^ 3))
      rw [step 100135 31686834 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100137 ^ 3)) ^ 3)) ^ 3))
      rw [step 100137 31687783 (by norm_num) (by norm_num),
        step 31687783 178376559471 (by norm_num) (by norm_num),
        step 178376559471 75336714182723056 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100139 ^ 3))
      rw [step 100139 31688732 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100141 ^ 3))
      rw [step 100141 31689682 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100143 ^ 3)) ^ 3))
      rw [step 100143 31690631 (by norm_num) (by norm_num),
        step 31690631 178400607912 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨15, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100145 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100145 31691581 (by norm_num) (by norm_num),
        step 31691581 178408629929 (by norm_num) (by norm_num),
        step 178408629929 75357032364069157 (by norm_num) (by norm_num),
        step 75357032364069157 20686436326246694380160949 (by norm_num) (by norm_num),
        step 20686436326246694380160949 94086761696550818469559306344509302573 (by norm_num) (by norm_num),
        step 94086761696550818469559306344509302573 912625883090226884872916984193440824318309681375604264153 (by norm_num) (by norm_num),
        step 912625883090226884872916984193440824318309681375604264153 27570152765853006979377317765798767167460603195546665922052475008027605418283575673671 (by norm_num) (by norm_num),
        step 27570152765853006979377317765798767167460603195546665922052475008027605418283575673671 144763394714100671565255831450009640546270378894476975689613752051255923404899541049323591188317894927489324630243959093620626427 (by norm_num) (by norm_num),
        step 144763394714100671565255831450009640546270378894476975689613752051255923404899541049323591188317894927489324630243959093620626427 1741759300403738472878874867199215172407622101139146533092081700428586394356175492197848724994626148863593874947427495657110108806812068971210049678159034189261613579935983385642331356314900499 (by norm_num) (by norm_num),
        step 1741759300403738472878874867199215172407622101139146533092081700428586394356175492197848724994626148863593874947427495657110108806812068971210049678159034189261613579935983385642331356314900499 2298699531424724173867016035331868723686008527967030090991804465613707747169480771472227343740325394419856781830232973602668976758239853642608515004090497471607188290012399146223771462028188512787803698927193185902076516582079569373689182518252268612326708109862250524530419726862925009487 (by norm_num) (by norm_num),
        step 2298699531424724173867016035331868723686008527967030090991804465613707747169480771472227343740325394419856781830232973602668976758239853642608515004090497471607188290012399146223771462028188512787803698927193185902076516582079569373689182518252268612326708109862250524530419726862925009487 3485164735119238454416251842873095007664736985664284013227007376788034932125757283829890582910504020575765322897562786930497146542459568454446874812434151086108325980625857792219943130976312411536312051647225634500869653290126575117454008614024593928555410759279023032850762863968707031629836519669858075182983273045376536915740326647080987532285952574856162772275588946801551840648394572107969163347350067178644580507545091125716629 (by norm_num) (by norm_num),
        step 3485164735119238454416251842873095007664736985664284013227007376788034932125757283829890582910504020575765322897562786930497146542459568454446874812434151086108325980625857792219943130976312411536312051647225634500869653290126575117454008614024593928555410759279023032850762863968707031629836519669858075182983273045376536915740326647080987532285952574856162772275588946801551840648394572107969163347350067178644580507545091125716629 6506313214409091086556151857115307723432934605896040987659654236824318438544240792275964795395570798936851354505784848450302914230697741901423376097031088342392008648675353102636660488706742043487138787912854687404526305483321461767611555842890540670237741934579215492203322068167062655053866395820852885660955862993413665114920531144460780457183852807667980934243099725416176349166507475104229517366268988275095081412258224611355546054107011747397045150828908074904476116839439715532200021041112235422525828734059170656856968368782540493039544736677267805243476281082011444996121501732343142672713259816749547224846372419936948606479439451510911007 (by norm_num) (by norm_num),
        step 6506313214409091086556151857115307723432934605896040987659654236824318438544240792275964795395570798936851354505784848450302914230697741901423376097031088342392008648675353102636660488706742043487138787912854687404526305483321461767611555842890540670237741934579215492203322068167062655053866395820852885660955862993413665114920531144460780457183852807667980934243099725416176349166507475104229517366268988275095081412258224611355546054107011747397045150828908074904476116839439715532200021041112235422525828734059170656856968368782540493039544736677267805243476281082011444996121501732343142672713259816749547224846372419936948606479439451510911007 16595962683229962393079836873110156969191185018858047773135036066669511143906980346596109014264415353149702157078594007915963145880536851200022363810455788425099086727056380803299344124718858576774304183591137648555739324615352900215913199470421537724258951094167621383738368923666592054762190754040937691663543993549851652404625766169728239748185802573971199340756909805834113381036228106646968880835436811951613993447750595297550482704469055699971874953054791816315397575009385909463138007019631530230417861037945407112583866996770071595714168156394437162866655842711053450515807737323052911663631252328670525993579974005962025120194751789957478383423332804836957004848495068773563927163737398492042727665776969200659042391291376807756103634986124108566424199406989575357746637608852428480563492286503127650466826120371058612759591819142525188725997865867889890219725852189845951251784806805675172975486878979235964418926934074027327929720604974322372994396845932367775493 (by norm_num) (by norm_num),
        step 16595962683229962393079836873110156969191185018858047773135036066669511143906980346596109014264415353149702157078594007915963145880536851200022363810455788425099086727056380803299344124718858576774304183591137648555739324615352900215913199470421537724258951094167621383738368923666592054762190754040937691663543993549851652404625766169728239748185802573971199340756909805834113381036228106646968880835436811951613993447750595297550482704469055699971874953054791816315397575009385909463138007019631530230417861037945407112583866996770071595714168156394437162866655842711053450515807737323052911663631252328670525993579974005962025120194751789957478383423332804836957004848495068773563927163737398492042727665776969200659042391291376807756103634986124108566424199406989575357746637608852428480563492286503127650466826120371058612759591819142525188725997865867889890219725852189845951251784806805675172975486878979235964418926934074027327929720604974322372994396845932367775493 67608869556021176567442650607518724782703859426860179257659459812152292302366679753023391174083493354121766383883127982862547710335608338658347110367247577076854509250004544494821426038423632708640050028052222938728989050019334302762394457175829153791702911606135632190097471638982932884844082870517541918467878507872540494501102485267541661710878803034295219715465768184318408412558679541607022099583645042689898785747295851279671759618705416919130721537710621128543485938766689977842897230865210064857087966280792138729933976683932699851852573291267505370525403814749023712035430756129014225601305051838859251286165897633848717508028716808171050158963806761401338155080413673812536230176745388006879302793658235597412163443713263419765217181981177237848986861474117847594353997034517080732035080738910828455970677950446781364157993075701169943877140186525908340731654775516763777081469783352877649115420766659523872819021332501851504648391043815772387327940466713507369261765479168785021415827473900297244286003516220170114119604167221649987098226357689355403185834235965563374077613226350419213764786851730260881697823703184607778264403792188238778402946021381839619624530450877924510414802202057393880949254034845264532096568479649787533234101036176762688885066275432058675246150642547988843750190333771012097645544772481523369258048616020413611532872971679072213589639024914214649387285569315834511131403772142682575105630712256651250238336366016833139449 (by norm_num) (by norm_num),
        step 67608869556021176567442650607518724782703859426860179257659459812152292302366679753023391174083493354121766383883127982862547710335608338658347110367247577076854509250004544494821426038423632708640050028052222938728989050019334302762394457175829153791702911606135632190097471638982932884844082870517541918467878507872540494501102485267541661710878803034295219715465768184318408412558679541607022099583645042689898785747295851279671759618705416919130721537710621128543485938766689977842897230865210064857087966280792138729933976683932699851852573291267505370525403814749023712035430756129014225601305051838859251286165897633848717508028716808171050158963806761401338155080413673812536230176745388006879302793658235597412163443713263419765217181981177237848986861474117847594353997034517080732035080738910828455970677950446781364157993075701169943877140186525908340731654775516763777081469783352877649115420766659523872819021332501851504648391043815772387327940466713507369261765479168785021415827473900297244286003516220170114119604167221649987098226357689355403185834235965563374077613226350419213764786851730260881697823703184607778264403792188238778402946021381839619624530450877924510414802202057393880949254034845264532096568479649787533234101036176762688885066275432058675246150642547988843750190333771012097645544772481523369258048616020413611532872971679072213589639024914214649387285569315834511131403772142682575105630712256651250238336366016833139449 555911312334751670325585356246687607237939626948534860955294155174955140670111718837527554142747184809022682362435982199875744186025641563498592928484553508725376263673573841728016536646604713077516626486143060123808361670841770401882250595690699880124688944304600376321766007672558157418751585377474145547261132404328817191202725418724407860304348969767326588168910766281383695399146834007917467007950129721833501870471684351370218801863333235866570392864049782468469376755534084535791238120380994784784889764985219039343910433394984460955937195955338840207571937669080031651422731565465460068628335809396324721845375861015627611315948714400989447041360855452616678925122959630276728408841111353272978738514857260447249246778530272443316146220305302059312373917490330706272656244406921941126091318727917166189951914957394573800146250056103858485882304149183545465754713031743691401388461094001229317109437893328242480924107299435365255324860966473548540642476060698081131670469257878104049749508539348747986898983630525145377570976677326383530402107094032315618176262760651875730105117049231245748089829656316670866519898450057838192702334332866265690852943337530255568425494367424362078872203510706962078939398937499748140869622692320008775220200955748239465425975079053007505343865439289248092197615326782878734190330810921696875886367112249505999541561258598090062177162473573686618062450210230316875276930914001922555930248945260425353920667088090434906334998769364890464664600618734464376902157888518882898314293643858986899090446418411754884795238131396908626314531689674758553502103972552726960625582585279676123504757297794264999911438531093365407676766765097611654618179578712683123119362645753260168001719888010770686458223606973278406741488860004834851318095653852499285950376514713725823675684873208792620451144368479609156791843013654338576601119602580034529649199974322005147332283814318524382382870642110238882292903136717796343769686683649996243328532070084243457731777867761351650885502162997692893724855206622109917316376845760153840526674945879904284351992034317916567063016237927678971155195882979550233342870301183082117052564446049764650811210953814451918497076741896 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100147 ^ 3))
      rw [step 100147 31692530 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100149 ^ 3)) ^ 3))
      rw [step 100149 31693479 (by norm_num) (by norm_num),
        step 31693479 178424657434 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100151 ^ 3)) ^ 3)) ^ 3))
      rw [step 100151 31694429 (by norm_num) (by norm_num),
        step 31694429 178432679811 (by norm_num) (by norm_num),
        step 178432679811 75372270322109912 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100153 ^ 3))
      rw [step 100153 31695378 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100155 ^ 3))
      rw [step 100155 31696328 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100157 ^ 3)) ^ 3))
      rw [step 100157 31697277 (by norm_num) (by norm_num),
        step 31697277 178456730774 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100159 ^ 3))
      rw [step 100159 31698226 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100161 ^ 3))
      rw [step 100161 31699176 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100163 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100163 31700125 (by norm_num) (by norm_num),
        step 31700125 178480782817 (by norm_num) (by norm_num),
        step 178480782817 75402751373447861 (by norm_num) (by norm_num),
        step 75402751373447861 20705264830645851595630333 (by norm_num) (by norm_num),
        step 20705264830645851595630333 94215245599167691995810023805706696256 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100165 ^ 3)) ^ 3)) ^ 3))
      rw [step 100165 31701075 (by norm_num) (by norm_num),
        step 31701075 178488806035 (by norm_num) (by norm_num),
        step 178488806035 75407835782267230 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100167 ^ 3))
      rw [step 100167 31702024 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100169 ^ 3))
      rw [step 100169 31702974 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100171 ^ 3)) ^ 3))
      rw [step 100171 31703923 (by norm_num) (by norm_num),
        step 31703923 178512859520 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100173 ^ 3)) ^ 3))
      rw [step 100173 31704873 (by norm_num) (by norm_num),
        step 31704873 178520883218 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100175 ^ 3))
      rw [step 100175 31705822 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100177 ^ 3))
      rw [step 100177 31706772 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100179 ^ 3)) ^ 3)) ^ 3))
      rw [step 100179 31707721 (by norm_num) (by norm_num),
        step 31707721 178544938143 (by norm_num) (by norm_num),
        step 178544938143 75443410564074486 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨7, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100181 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100181 31708671 (by norm_num) (by norm_num),
        step 31708671 178552962323 (by norm_num) (by norm_num),
        step 178552962323 75448496496339677 (by norm_num) (by norm_num),
        step 75448496496339677 20724109803307074756422463 (by norm_num) (by norm_num),
        step 20724109803307074756422463 94343900388536925408350383321757551357 (by norm_num) (by norm_num),
        step 94343900388536925408350383321757551357 916369741752830193602177458954758024548499945582834538103 (by norm_num) (by norm_num),
        step 916369741752830193602177458954758024548499945582834538103 27739977898968621356400030486239344493521026428730079964077006060118286934387483354150 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100183 ^ 3))
      rw [step 100183 31709620 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100185 ^ 3))
      rw [step 100185 31710570 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100187 ^ 3)) ^ 3))
      rw [step 100187 31711519 (by norm_num) (by norm_num),
        step 31711519 178577018688 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100189 ^ 3)) ^ 3))
      rw [step 100189 31712469 (by norm_num) (by norm_num),
        step 31712469 178585043348 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨6, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100191 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100191 31713419 (by norm_num) (by norm_num),
        step 31713419 178593068129 (by norm_num) (by norm_num),
        step 178593068129 75473918303700485 (by norm_num) (by norm_num),
        step 75473918303700485 20734584936573835572942137 (by norm_num) (by norm_num),
        step 20734584936573835572942137 94415439514429822716118041674529825137 (by norm_num) (by norm_num),
        step 94415439514429822716118041674529825137 917412237070353043746764938843169371412601936694372001872 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100193 ^ 3))
      rw [step 100193 31714368 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100195 ^ 3))
      rw [step 100195 31715318 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨6, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100197 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100197 31716267 (by norm_num) (by norm_num),
        step 31716267 178617126295 (by norm_num) (by norm_num),
        step 178617126295 75489169387264325 (by norm_num) (by norm_num),
        step 75489169387264325 20740870038813028575207015 (by norm_num) (by norm_num),
        step 20740870038813028575207015 94458371817542842733927477856434346747 (by norm_num) (by norm_num),
        step 94458371817542842733927477856434346747 918038052575942316052152486424208539141291258688082641054 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100199 ^ 3)) ^ 3))
      rw [step 100199 31717217 (by norm_num) (by norm_num),
        step 31717217 178625151556 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100201 ^ 3)) ^ 3)) ^ 3))
      rw [step 100201 31718167 (by norm_num) (by norm_num),
        step 31718167 178633176937 (by norm_num) (by norm_num),
        step 178633176937 75499344868843236 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100203 ^ 3))
      rw [step 100203 31719116 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100205 ^ 3))
      rw [step 100205 31720066 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100207 ^ 3))
      rw [step 100207 31721016 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100209 ^ 3)) ^ 3)) ^ 3))
      rw [step 100209 31721965 (by norm_num) (by norm_num),
        step 31721965 178665262765 (by norm_num) (by norm_num),
        step 178665262765 75519687403848376 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100211 ^ 3)) ^ 3)) ^ 3))
      rw [step 100211 31722915 (by norm_num) (by norm_num),
        step 31722915 178673288747 (by norm_num) (by norm_num),
        step 178673288747 75524776192088420 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100213 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100213 31723865 (by norm_num) (by norm_num),
        step 31723865 178681314849 (by norm_num) (by norm_num),
        step 178681314849 75529865170710899 (by norm_num) (by norm_num),
        step 75529865170710899 20757644227283102055860868 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100215 ^ 3))
      rw [step 100215 31724814 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100217 ^ 3))
      rw [step 100217 31725764 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100219 ^ 3))
      rw [step 100219 31726714 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100221 ^ 3))
      rw [step 100221 31727664 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100223 ^ 3)) ^ 3)) ^ 3))
      rw [step 100223 31728613 (by norm_num) (by norm_num),
        step 31728613 178721430261 (by norm_num) (by norm_num),
        step 178721430261 75555302204088954 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100225 ^ 3)) ^ 3))
      rw [step 100225 31729563 (by norm_num) (by norm_num),
        step 31729563 178729457084 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100227 ^ 3)) ^ 3)) ^ 3))
      rw [step 100227 31730513 (by norm_num) (by norm_num),
        step 31730513 178737484027 (by norm_num) (by norm_num),
        step 178737484027 75565482637218054 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100229 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100229 31731463 (by norm_num) (by norm_num),
        step 31731463 178745511089 (by norm_num) (by norm_num),
        step 178745511089 75570573138751563 (by norm_num) (by norm_num),
        step 75570573138751563 20774427959696807302681327 (by norm_num) (by norm_num),
        step 20774427959696807302681327 94687709476532802277155235554349652080 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100231 ^ 3))
      rw [step 100231 31732412 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100233 ^ 3))
      rw [step 100233 31733362 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100235 ^ 3))
      rw [step 100235 31734312 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100237 ^ 3))
      rw [step 100237 31735262 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100239 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100239 31736211 (by norm_num) (by norm_num),
        step 31736211 178785631305 (by norm_num) (by norm_num),
        step 178785631305 75596017787604467 (by norm_num) (by norm_num),
        step 75596017787604467 20784920982871789096028752 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100241 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100241 31737161 (by norm_num) (by norm_num),
        step 31737161 178793659089 (by norm_num) (by norm_num),
        step 178793659089 75601109432637177 (by norm_num) (by norm_num),
        step 75601109432637177 20787020919311831525441494 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100243 ^ 3)) ^ 3)) ^ 3))
      rw [step 100243 31738111 (by norm_num) (by norm_num),
        step 31738111 178801686993 (by norm_num) (by norm_num),
        step 178801686993 75606201268090778 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100245 ^ 3)) ^ 3))
      rw [step 100245 31739061 (by norm_num) (by norm_num),
        step 31739061 178809715016 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100247 ^ 3)) ^ 3))
      rw [step 100247 31740011 (by norm_num) (by norm_num),
        step 31740011 178817743160 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100249 ^ 3)) ^ 3))
      rw [step 100249 31740961 (by norm_num) (by norm_num),
        step 31740961 178825771424 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100251 ^ 3)) ^ 3)) ^ 3))
      rw [step 100251 31741911 (by norm_num) (by norm_num),
        step 31741911 178833799809 (by norm_num) (by norm_num),
        step 178833799809 75626570514165290 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100253 ^ 3))
      rw [step 100253 31742860 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100255 ^ 3))
      rw [step 100255 31743810 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100257 ^ 3))
      rw [step 100257 31744760 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100259 ^ 3))
      rw [step 100259 31745710 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100261 ^ 3))
      rw [step 100261 31746660 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100263 ^ 3))
      rw [step 100263 31747610 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100265 ^ 3))
      rw [step 100265 31748560 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100267 ^ 3))
      rw [step 100267 31749510 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100269 ^ 3))
      rw [step 100269 31750460 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100271 ^ 3))
      rw [step 100271 31751410 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100273 ^ 3))
      rw [step 100273 31752360 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100275 ^ 3))
      rw [step 100275 31753310 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100277 ^ 3))
      rw [step 100277 31754260 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100279 ^ 3))
      rw [step 100279 31755210 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100281 ^ 3))
      rw [step 100281 31756160 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100283 ^ 3))
      rw [step 100283 31757110 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100285 ^ 3))
      rw [step 100285 31758060 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100287 ^ 3))
      rw [step 100287 31759010 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100289 ^ 3))
      rw [step 100289 31759960 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100291 ^ 3))
      rw [step 100291 31760910 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100293 ^ 3))
      rw [step 100293 31761860 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100295 ^ 3))
      rw [step 100295 31762810 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100297 ^ 3))
      rw [step 100297 31763760 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100299 ^ 3))
      rw [step 100299 31764710 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100301 ^ 3))
      rw [step 100301 31765660 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100303 ^ 3))
      rw [step 100303 31766610 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100305 ^ 3)) ^ 3)) ^ 3))
      rw [step 100305 31767561 (by norm_num) (by norm_num),
        step 31767561 179050611591 (by norm_num) (by norm_num),
        step 179050611591 75764142664156336 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100307 ^ 3)) ^ 3))
      rw [step 100307 31768511 (by norm_num) (by norm_num),
        step 31768511 179058643338 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100309 ^ 3)) ^ 3))
      rw [step 100309 31769461 (by norm_num) (by norm_num),
        step 31769461 179066675206 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100311 ^ 3)) ^ 3)) ^ 3))
      rw [step 100311 31770411 (by norm_num) (by norm_num),
        step 31770411 179074707193 (by norm_num) (by norm_num),
        step 179074707193 75779437032846374 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨10, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100313 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100313 31771361 (by norm_num) (by norm_num),
        step 31771361 179082739301 (by norm_num) (by norm_num),
        step 179082739301 75784535537184005 (by norm_num) (by norm_num),
        step 75784535537184005 20862718103605789645108591 (by norm_num) (by norm_num),
        step 20862718103605789645108591 95291976482356188417450424075449498221 (by norm_num) (by norm_num),
        step 95291976482356188417450424075449498221 930217493104030834113904553324972788708970092208251653581 (by norm_num) (by norm_num),
        step 930217493104030834113904553324972788708970092208251653581 28371137822501678364240646744647487149987531246426977548132037422720389180155294508405 (by norm_num) (by norm_num),
        step 28371137822501678364240646744647487149987531246426977548132037422720389180155294508405 151117628740205689502527278981756127182025149677865980736283285070621037556772479629569018206456198220957829506245145851237316279 (by norm_num) (by norm_num),
        step 151117628740205689502527278981756127182025149677865980736283285070621037556772479629569018206456198220957829506245145851237316279 1857687656278002751042569924469693783200253508911848139147064446335179202137579133886574504354941944402275304886204707512319963691961943729253165403718152200084024390079993189232274080593154791 (by norm_num) (by norm_num),
        step 1857687656278002751042569924469693783200253508911848139147064446335179202137579133886574504354941944402275304886204707512319963691961943729253165403718152200084024390079993189232274080593154791 2531972841580859767217504934003294161419207230200789994093729791687566606643705776891241591264439132112928496654117554730677721750027675109337848817190726453834922866028547774661497952537948978156245930255723233678194415730239912222883961886034421320258820846320441578710113863068554601602 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100315 ^ 3)) ^ 3)) ^ 3))
      rw [step 100315 31772311 (by norm_num) (by norm_num),
        step 31772311 179090771529 (by norm_num) (by norm_num),
        step 179090771529 75789634232034808 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100317 ^ 3))
      rw [step 100317 31773262 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100319 ^ 3))
      rw [step 100319 31774212 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100321 ^ 3))
      rw [step 100321 31775162 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100323 ^ 3))
      rw [step 100323 31776112 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100325 ^ 3))
      rw [step 100325 31777062 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨9, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100327 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100327 31778013 (by norm_num) (by norm_num),
        step 31778013 179138984329 (by norm_num) (by norm_num),
        step 179138984329 75820241139018073 (by norm_num) (by norm_num),
        step 75820241139018073 20877463928094323068228283 (by norm_num) (by norm_num),
        step 20877463928094323068228283 95393023264705331895041122213639193891 (by norm_num) (by norm_num),
        step 95393023264705331895041122213639193891 931697477069577036254760935250710047499517315730776089767 (by norm_num) (by norm_num),
        step 931697477069577036254760935250710047499517315730776089767 28438872829787593916601445135331904928335992576984257735032046857554137644920969422877 (by norm_num) (by norm_num),
        step 28438872829787593916601445135331904928335992576984257735032046857554137644920969422877 151659132969223356635252924973829693948550580337147224008522545294679852116580015319245380863191805140508121428667440655541143093 (by norm_num) (by norm_num),
        step 151659132969223356635252924973829693948550580337147224008522545294679852116580015319245380863191805140508121428667440655541143093 1867681655836736362408966150830132803409438667637756174804273401198097667226401326140090984082132790585980658395150510859145060303784818012525765165160361783519339953001118946207842699562746898 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100329 ^ 3)) ^ 3))
      rw [step 100329 31778963 (by norm_num) (by norm_num),
        step 31778963 179147017398 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100331 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100331 31779913 (by norm_num) (by norm_num),
        step 31779913 179155050587 (by norm_num) (by norm_num),
        step 179155050587 75830441388332399 (by norm_num) (by norm_num),
        step 75830441388332399 20881677100515398284784474 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100333 ^ 3)) ^ 3))
      rw [step 100333 31780863 (by norm_num) (by norm_num),
        step 31780863 179163083896 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100335 ^ 3))
      rw [step 100335 31781814 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100337 ^ 3))
      rw [step 100337 31782764 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100339 ^ 3))
      rw [step 100339 31783714 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100341 ^ 3))
      rw [step 100341 31784664 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100343 ^ 3)) ^ 3))
      rw [step 100343 31785615 (by norm_num) (by norm_num),
        step 31785615 179203269154 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100345 ^ 3)) ^ 3))
      rw [step 100345 31786565 (by norm_num) (by norm_num),
        step 31786565 179211303184 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100347 ^ 3)) ^ 3)) ^ 3))
      rw [step 100347 31787515 (by norm_num) (by norm_num),
        step 31787515 179219337333 (by norm_num) (by norm_num),
        step 179219337333 75871260747880564 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100349 ^ 3))
      rw [step 100349 31788466 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100351 ^ 3))
      rw [step 100351 31789416 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100353 ^ 3))
      rw [step 100353 31790366 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100355 ^ 3)) ^ 3)) ^ 3))
      rw [step 100355 31791317 (by norm_num) (by norm_num),
        step 31791317 179251492047 (by norm_num) (by norm_num),
        step 179251492047 75891680375719076 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100357 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100357 31792267 (by norm_num) (by norm_num),
        step 31792267 179259526797 (by norm_num) (by norm_num),
        step 179259526797 75896783073930609 (by norm_num) (by norm_num),
        step 75896783073930609 20909086184162533619372085 (by norm_num) (by norm_num),
        step 20909086184162533619372085 95609837284117454537223359421265208436 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100359 ^ 3)) ^ 3)) ^ 3))
      rw [step 100359 31793217 (by norm_num) (by norm_num),
        step 31793217 179267561667 (by norm_num) (by norm_num),
        step 179267561667 75901885962711702 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100361 ^ 3))
      rw [step 100361 31794168 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100363 ^ 3))
      rw [step 100363 31795118 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100365 ^ 3)) ^ 3))
      rw [step 100365 31796069 (by norm_num) (by norm_num),
        step 31796069 179291683914 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100367 ^ 3)) ^ 3))
      rw [step 100367 31797019 (by norm_num) (by norm_num),
        step 31797019 179299719264 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100369 ^ 3))
      rw [step 100369 31797970 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100371 ^ 3))
      rw [step 100371 31798920 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100373 ^ 3))
      rw [step 100373 31799870 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100375 ^ 3)) ^ 3))
      rw [step 100375 31800821 (by norm_num) (by norm_num),
        step 31800821 179331878784 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨7, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100377 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100377 31801771 (by norm_num) (by norm_num),
        step 31801771 179339914735 (by norm_num) (by norm_num),
        step 179339914735 75947842032643555 (by norm_num) (by norm_num),
        step 75947842032643555 20930189365200822030799315 (by norm_num) (by norm_num),
        step 20930189365200822030799315 95754619846746242545025809716162897397 (by norm_num) (by norm_num),
        step 95754619846746242545025809716162897397 937000029688900630693224467739720691114943708804127790127 (by norm_num) (by norm_num),
        step 937000029688900630693224467739720691114943708804127790127 28681998382222352938861419864973931833505473836187996003958144476048844696373309365046 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100379 ^ 3))
      rw [step 100379 31802722 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100381 ^ 3))
      rw [step 100381 31803672 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100383 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100383 31804623 (by norm_num) (by norm_num),
        step 31804623 179364040227 (by norm_num) (by norm_num),
        step 179364040227 75963167739790235 (by norm_num) (by norm_num),
        step 75963167739790235 20936525018575250502398062 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100385 ^ 3)) ^ 3))
      rw [step 100385 31805573 (by norm_num) (by norm_num),
        step 31805573 179372076658 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100387 ^ 3))
      rw [step 100387 31806524 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100389 ^ 3))
      rw [step 100389 31807474 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100391 ^ 3)) ^ 3)) ^ 3))
      rw [step 100391 31808425 (by norm_num) (by norm_num),
        step 31808425 179396203591 (by norm_num) (by norm_num),
        step 179396203591 75983601104284220 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100393 ^ 3)) ^ 3)) ^ 3))
      rw [step 100393 31809375 (by norm_num) (by norm_num),
        step 31809375 179404240503 (by norm_num) (by norm_num),
        step 179404240503 75988707235373570 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100395 ^ 3))
      rw [step 100395 31810326 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100397 ^ 3)) ^ 3))
      rw [step 100397 31811277 (by norm_num) (by norm_num),
        step 31811277 179420331606 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100399 ^ 3)) ^ 3))
      rw [step 100399 31812227 (by norm_num) (by norm_num),
        step 31812227 179428368878 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100401 ^ 3))
      rw [step 100401 31813178 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100403 ^ 3))
      rw [step 100403 31814128 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨7, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100405 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100405 31815079 (by norm_num) (by norm_num),
        step 31815079 179452498335 (by norm_num) (by norm_num),
        step 179452498335 76019369527795163 (by norm_num) (by norm_num),
        step 76019369527795163 20959764328961907835308395 (by norm_num) (by norm_num),
        step 20959764328961907835308395 95957647602261540038720835766545769377 (by norm_num) (by norm_num),
        step 95957647602261540038720835766545769377 939981679302490239680517433474845495181824027826501717715 (by norm_num) (by norm_num),
        step 939981679302490239680517433474845495181824027826501717715 28819011718682551267360992324427502994320800376627233074973214088159817484533976084448 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100407 ^ 3)) ^ 3))
      rw [step 100407 31816029 (by norm_num) (by norm_num),
        step 31816029 179460536088 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100409 ^ 3))
      rw [step 100409 31816980 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100411 ^ 3)) ^ 3))
      rw [step 100411 31817931 (by norm_num) (by norm_num),
        step 31817931 179476628874 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100413 ^ 3)) ^ 3))
      rw [step 100413 31818881 (by norm_num) (by norm_num),
        step 31818881 179484666986 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100415 ^ 3))
      rw [step 100415 31819832 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100417 ^ 3)) ^ 3))
      rw [step 100417 31820783 (by norm_num) (by norm_num),
        step 31820783 179500760494 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100419 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100419 31821733 (by norm_num) (by norm_num),
        step 31821733 179508798967 (by norm_num) (by norm_num),
        step 179508798967 76055147304056789 (by norm_num) (by norm_num),
        step 76055147304056789 20974562833388075324279034 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100421 ^ 3))
      rw [step 100421 31822684 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100423 ^ 3)) ^ 3))
      rw [step 100423 31823635 (by norm_num) (by norm_num),
        step 31823635 179524893196 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100425 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100425 31824585 (by norm_num) (by norm_num),
        step 31824585 179532932029 (by norm_num) (by norm_num),
        step 179532932029 76070485036386535 (by norm_num) (by norm_num),
        step 76070485036386535 20980907935470434208928585 (by norm_num) (by norm_num),
        step 20980907935470434208928585 96102883180499110024244937730186932728 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100427 ^ 3))
      rw [step 100427 31825536 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100429 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100429 31826487 (by norm_num) (by norm_num),
        step 31826487 179549026979 (by norm_num) (by norm_num),
        step 179549026979 76080714731401363 (by norm_num) (by norm_num),
        step 76080714731401363 20985140237354667060906561 (by norm_num) (by norm_num),
        step 20985140237354667060906561 96131963684975210567543437323998051722 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100431 ^ 3)) ^ 3))
      rw [step 100431 31827437 (by norm_num) (by norm_num),
        step 31827437 179557066172 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100433 ^ 3))
      rw [step 100433 31828388 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100435 ^ 3)) ^ 3)) ^ 3))
      rw [step 100435 31829339 (by norm_num) (by norm_num),
        step 31829339 179573161843 (by norm_num) (by norm_num),
        step 179573161843 76096055327541360 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100437 ^ 3))
      rw [step 100437 31830290 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100439 ^ 3))
      rw [step 100439 31831240 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100441 ^ 3)) ^ 3)) ^ 3))
      rw [step 100441 31832191 (by norm_num) (by norm_num),
        step 31832191 179597297789 (by norm_num) (by norm_num),
        step 179597297789 76111397642423822 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100443 ^ 3))
      rw [step 100443 31833142 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100445 ^ 3)) ^ 3))
      rw [step 100445 31834093 (by norm_num) (by norm_num),
        step 31834093 179613394662 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100447 ^ 3))
      rw [step 100447 31835044 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100449 ^ 3))
      rw [step 100449 31835994 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100451 ^ 3)) ^ 3))
      rw [step 100451 31836945 (by norm_num) (by norm_num),
        step 31836945 179637532410 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100453 ^ 3))
      rw [step 100453 31837896 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100455 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100455 31838847 (by norm_num) (by norm_num),
        step 31838847 179653630485 (by norm_num) (by norm_num),
        step 179653630485 76147210233740731 (by norm_num) (by norm_num),
        step 76147210233740731 21012658162995371355920292 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100457 ^ 3))
      rw [step 100457 31839798 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨9, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100459 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100459 31840749 (by norm_num) (by norm_num),
        step 31840749 179669729041 (by norm_num) (by norm_num),
        step 179669729041 76157445659430035 (by norm_num) (by norm_num),
        step 76157445659430035 21016894970772418670123553 (by norm_num) (by norm_num),
        step 21016894970772418670123553 96350246672630616806197549953003664849 (by norm_num) (by norm_num),
        step 96350246672630616806197549953003664849 945756307257495253809048348194348964510244274102107578209 (by norm_num) (by norm_num),
        step 945756307257495253809048348194348964510244274102107578209 29084986692800383612145012467766996486297247196001996488573815088896028219822276932451 (by norm_num) (by norm_num),
        step 29084986692800383612145012467766996486297247196001996488573815088896028219822276932451 156856783143012030930888859621386468443741918948144022820536922895274868559979284884586996225614538423870509943176195536301227087 (by norm_num) (by norm_num),
        step 156856783143012030930888859621386468443741918948144022820536922895274868559979284884586996225614538423870509943176195536301227087 1964513222366260139389259523634734099390755900669653241489253204820194762768870455123665692424348709093194852677125396918718606412675865015736374607043210208261227144634505169523342920981715548 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100461 ^ 3)) ^ 3)) ^ 3))
      rw [step 100461 31841699 (by norm_num) (by norm_num),
        step 31841699 179677770035 (by norm_num) (by norm_num),
        step 179677770035 76162558277052088 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100463 ^ 3))
      rw [step 100463 31842650 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100465 ^ 3)) ^ 3))
      rw [step 100465 31843601 (by norm_num) (by norm_num),
        step 31843601 179693869312 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100467 ^ 3))
      rw [step 100467 31844552 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100469 ^ 3)) ^ 3))
      rw [step 100469 31845503 (by norm_num) (by norm_num),
        step 31845503 179709969070 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100471 ^ 3))
      rw [step 100471 31846454 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100473 ^ 3)) ^ 3))
      rw [step 100473 31847405 (by norm_num) (by norm_num),
        step 31847405 179726069308 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100475 ^ 3))
      rw [step 100475 31848356 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100477 ^ 3)) ^ 3))
      rw [step 100477 31849307 (by norm_num) (by norm_num),
        step 31849307 179742170028 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100479 ^ 3))
      rw [step 100479 31850258 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100481 ^ 3)) ^ 3))
      rw [step 100481 31851209 (by norm_num) (by norm_num),
        step 31851209 179758271228 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100483 ^ 3))
      rw [step 100483 31852160 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100485 ^ 3)) ^ 3)) ^ 3))
      rw [step 100485 31853111 (by norm_num) (by norm_num),
        step 31853111 179774372909 (by norm_num) (by norm_num),
        step 179774372909 76223989172465476 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100487 ^ 3))
      rw [step 100487 31854062 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100489 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100489 31855013 (by norm_num) (by norm_num),
        step 31855013 179790475071 (by norm_num) (by norm_num),
        step 179790475071 76234230330466909 (by norm_num) (by norm_num),
        step 76234230330466909 21048687963252859348698512 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100491 ^ 3))
      rw [step 100491 31855964 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨11, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100493 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100493 31856915 (by norm_num) (by norm_num),
        step 31856915 179806577713 (by norm_num) (by norm_num),
        step 179806577713 76244472252387247 (by norm_num) (by norm_num),
        step 76244472252387247 21052929881710059289836577 (by norm_num) (by norm_num),
        step 21052929881710059289836577 96598151539504662389541804469990412035 (by norm_num) (by norm_num),
        step 96598151539504662389541804469990412035 949408737020112167374068724521876627851111130211338181069 (by norm_num) (by norm_num),
        step 949408737020112167374068724521876627851111130211338181069 29253634844446260496181419145254217253989711790013544418466213600328247465839116159193 (by norm_num) (by norm_num),
        step 29253634844446260496181419145254217253989711790013544418466213600328247465839116159193 158223050767623447048032557843736750122391269675621679562393979103172556325817656977950878600159816901630086433584012752945179843 (by norm_num) (by norm_num),
        step 158223050767623447048032557843736750122391269675621679562393979103172556325817656977950878600159816901630086433584012752945179843 1990236245139178978969343218585153605227352855628322958310415442422992324042944271150800102474033705017208512510744962188010973562918031384340462519069848619229428607479889990737976762596036747 (by norm_num) (by norm_num),
        step 1990236245139178978969343218585153605227352855628322958310415442422992324042944271150800102474033705017208512510744962188010973562918031384340462519069848619229428607479889990737976762596036747 2807740371960415969476218584768441813653778708412661812179763143613684120648806137758968957256204417091464651418945369469628236560004559932551878570582088047999170064133933467488028035088049778096827244823916806199171649471104715318172590470488998751133616474059882713004760319660227494873 (by norm_num) (by norm_num),
        step 2807740371960415969476218584768441813653778708412661812179763143613684120648806137758968957256204417091464651418945369469628236560004559932551878570582088047999170064133933467488028035088049778096827244823916806199171649471104715318172590470488998751133616474059882713004760319660227494873 4704737748745255999462387861916253825269276898962661304074237209544627777834707167610339415694995075797680729515501651491242374576153167430583951792514514827297422305999586379383071313217761630305233176410728540560884642800800190106958711554919791827241505394912016126147669999590694281035832223496440203629967131699173243642488854357451127203225875174033227958138270238630073794002672989265948777516479451535676405189830826690326460 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100495 ^ 3))
      rw [step 100495 31857866 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100497 ^ 3)) ^ 3))
      rw [step 100497 31858817 (by norm_num) (by norm_num),
        step 31858817 179822680836 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100499 ^ 3))
      rw [step 100499 31859768 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100501 ^ 3)) ^ 3))
      rw [step 100501 31860719 (by norm_num) (by norm_num),
        step 31860719 179838784440 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100503 ^ 3))
      rw [step 100503 31861670 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100505 ^ 3)) ^ 3))
      rw [step 100505 31862621 (by norm_num) (by norm_num),
        step 31862621 179854888524 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100507 ^ 3))
      rw [step 100507 31863572 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100509 ^ 3)) ^ 3)) ^ 3))
      rw [step 100509 31864523 (by norm_num) (by norm_num),
        step 31864523 179870993089 (by norm_num) (by norm_num),
        step 179870993089 76285447584756506 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100511 ^ 3))
      rw [step 100511 31865474 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100513 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100513 31866425 (by norm_num) (by norm_num),
        step 31866425 179887098135 (by norm_num) (by norm_num),
        step 179887098135 76295693329123525 (by norm_num) (by norm_num),
        step 76295693329123525 21074148498506377340073029 (by norm_num) (by norm_num),
        step 21074148498506377340073029 96744225900989598670449802162579777536 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100515 ^ 3))
      rw [step 100515 31867376 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100517 ^ 3)) ^ 3))
      rw [step 100517 31868327 (by norm_num) (by norm_num),
        step 31868327 179903203662 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100519 ^ 3)) ^ 3)) ^ 3))
      rw [step 100519 31869279 (by norm_num) (by norm_num),
        step 31869279 179911265073 (by norm_num) (by norm_num),
        step 179911265073 76311068766569092 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100521 ^ 3))
      rw [step 100521 31870230 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100523 ^ 3)) ^ 3))
      rw [step 100523 31871181 (by norm_num) (by norm_num),
        step 31871181 179927371320 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100525 ^ 3))
      rw [step 100525 31872132 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100527 ^ 3)) ^ 3)) ^ 3))
      rw [step 100527 31873083 (by norm_num) (by norm_num),
        step 31873083 179943478049 (by norm_num) (by norm_num),
        step 179943478049 76331564842710632 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100529 ^ 3))
      rw [step 100529 31874034 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100531 ^ 3))
      rw [step 100531 31874986 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨7, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100533 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100533 31875937 (by norm_num) (by norm_num),
        step 31875937 179967647511 (by norm_num) (by norm_num),
        step 179967647511 76346944295396991 (by norm_num) (by norm_num),
        step 76346944295396991 21095386627196478685244099 (by norm_num) (by norm_num),
        step 21095386627196478685244099 96890508245190619223059320028967377213 (by norm_num) (by norm_num),
        step 96890508245190619223059320028967377213 953722110240541622359742728506426719841746275046680935923 (by norm_num) (by norm_num),
        step 953722110240541622359742728506426719841746275046680935923 29453219675291919255668511849955446324719175834382021733196240893792940888090755436328 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100535 ^ 3))
      rw [step 100535 31876888 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100537 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100537 31877839 (by norm_num) (by norm_num),
        step 31877839 179983755441 (by norm_num) (by norm_num),
        step 179983755441 76357194627351191 (by norm_num) (by norm_num),
        step 76357194627351191 21099635166061581666620080 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100539 ^ 3))
      rw [step 100539 31878790 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100541 ^ 3))
      rw [step 100541 31879742 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100543 ^ 3)) ^ 3))
      rw [step 100543 31880693 (by norm_num) (by norm_num),
        step 31880693 180007926706 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100545 ^ 3))
      rw [step 100545 31881644 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100547 ^ 3)) ^ 3)) ^ 3))
      rw [step 100547 31882595 (by norm_num) (by norm_num),
        step 31882595 180024035837 (by norm_num) (by norm_num),
        step 180024035837 76382829191774996 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100549 ^ 3)) ^ 3)) ^ 3))
      rw [step 100549 31883547 (by norm_num) (by norm_num),
        step 31883547 180032099053 (by norm_num) (by norm_num),
        step 180032099053 76387960991070072 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100551 ^ 3))
      rw [step 100551 31884498 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100553 ^ 3)) ^ 3))
      rw [step 100553 31885449 (by norm_num) (by norm_num),
        step 31885449 180048208906 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100555 ^ 3)) ^ 3))
      rw [step 100555 31886401 (by norm_num) (by norm_num),
        step 31886401 180056272482 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100557 ^ 3))
      rw [step 100557 31887352 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100559 ^ 3)) ^ 3))
      rw [step 100559 31888303 (by norm_num) (by norm_num),
        step 31888303 180072383056 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100561 ^ 3)) ^ 3)) ^ 3))
      rw [step 100561 31889255 (by norm_num) (by norm_num),
        step 31889255 180080446993 (by norm_num) (by norm_num),
        step 180080446993 76418734240815052 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100563 ^ 3))
      rw [step 100563 31890206 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100565 ^ 3)) ^ 3))
      rw [step 100565 31891157 (by norm_num) (by norm_num),
        step 31891157 180096558288 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100567 ^ 3)) ^ 3))
      rw [step 100567 31892109 (by norm_num) (by norm_num),
        step 31892109 180104622586 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100569 ^ 3))
      rw [step 100569 31893060 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100571 ^ 3)) ^ 3)) ^ 3))
      rw [step 100571 31894011 (by norm_num) (by norm_num),
        step 31894011 180120734601 (by norm_num) (by norm_num),
        step 180120734601 76444380280520450 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100573 ^ 3)) ^ 3))
      rw [step 100573 31894963 (by norm_num) (by norm_num),
        step 31894963 180128799260 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100575 ^ 3))
      rw [step 100575 31895914 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100577 ^ 3))
      rw [step 100577 31896866 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100579 ^ 3)) ^ 3)) ^ 3))
      rw [step 100579 31897817 (by norm_num) (by norm_num),
        step 31897817 180152977017 (by norm_num) (by norm_num),
        step 180152977017 76464907027308530 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100581 ^ 3)) ^ 3)) ^ 3))
      rw [step 100581 31898769 (by norm_num) (by norm_num),
        step 31898769 180161042157 (by norm_num) (by norm_num),
        step 180161042157 76470041889018074 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100583 ^ 3))
      rw [step 100583 31899720 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100585 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100585 31900671 (by norm_num) (by norm_num),
        step 31900671 180177155855 (by norm_num) (by norm_num),
        step 180177155855 76480301399329311 (by norm_num) (by norm_num),
        step 76480301399329311 21150682510005047847529904 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100587 ^ 3)) ^ 3))
      rw [step 100587 31901623 (by norm_num) (by norm_num),
        step 31901623 180185221356 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100589 ^ 3))
      rw [step 100589 31902574 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100591 ^ 3))
      rw [step 100591 31903526 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100593 ^ 3)) ^ 3))
      rw [step 100593 31904477 (by norm_num) (by norm_num),
        step 31904477 180209401636 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100595 ^ 3)) ^ 3))
      rw [step 100595 31905429 (by norm_num) (by norm_num),
        step 31905429 180217467618 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100597 ^ 3))
      rw [step 100597 31906380 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100599 ^ 3))
      rw [step 100599 31907332 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100601 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100601 31908283 (by norm_num) (by norm_num),
        step 31908283 180241649341 (by norm_num) (by norm_num),
        step 180241649341 76521368669374519 (by norm_num) (by norm_num),
        step 76521368669374519 21167720571428930456342410 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100603 ^ 3)) ^ 3))
      rw [step 100603 31909235 (by norm_num) (by norm_num),
        step 31909235 180249715804 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100605 ^ 3))
      rw [step 100605 31910186 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100607 ^ 3))
      rw [step 100607 31911138 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100609 ^ 3))
      rw [step 100609 31912090 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100611 ^ 3)) ^ 3)) ^ 3))
      rw [step 100611 31913041 (by norm_num) (by norm_num),
        step 31913041 180281965913 (by norm_num) (by norm_num),
        step 180281965913 76547044631000140 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100613 ^ 3)) ^ 3))
      rw [step 100613 31913993 (by norm_num) (by norm_num),
        step 31913993 180290032978 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100615 ^ 3))
      rw [step 100615 31914944 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100617 ^ 3))
      rw [step 100617 31915896 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100619 ^ 3)) ^ 3))
      rw [step 100619 31916847 (by norm_num) (by norm_num),
        step 31916847 180314217946 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100621 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100621 31917799 (by norm_num) (by norm_num),
        step 31917799 180322285491 (by norm_num) (by norm_num),
        step 180322285491 76572725378470709 (by norm_num) (by norm_num),
        step 76572725378470709 21189033967931934895707760 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100623 ^ 3)) ^ 3)) ^ 3))
      rw [step 100623 31918751 (by norm_num) (by norm_num),
        step 31918751 180330353157 (by norm_num) (by norm_num),
        step 180330353157 76577864261452234 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100625 ^ 3))
      rw [step 100625 31919702 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100627 ^ 3))
      rw [step 100627 31920654 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100629 ^ 3))
      rw [step 100629 31921606 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100631 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100631 31922557 (by norm_num) (by norm_num),
        step 31922557 180362608075 (by norm_num) (by norm_num),
        step 180362608075 76598410912107395 (by norm_num) (by norm_num),
        step 76598410912107395 21199696327415202458186262 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100633 ^ 3)) ^ 3))
      rw [step 100633 31923509 (by norm_num) (by norm_num),
        step 31923509 180370676342 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100635 ^ 3)) ^ 3))
      rw [step 100635 31924461 (by norm_num) (by norm_num),
        step 31924461 180378744730 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100637 ^ 3))
      rw [step 100637 31925412 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100639 ^ 3))
      rw [step 100639 31926364 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100641 ^ 3))
      rw [step 100641 31927316 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100643 ^ 3))
      rw [step 100643 31928268 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100645 ^ 3)) ^ 3)) ^ 3))
      rw [step 100645 31929219 (by norm_num) (by norm_num),
        step 31929219 180419071521 (by norm_num) (by norm_num),
        step 180419071521 76634383019284362 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100647 ^ 3)) ^ 3))
      rw [step 100647 31930171 (by norm_num) (by norm_num),
        step 31930171 180427140630 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100649 ^ 3)) ^ 3)) ^ 3))
      rw [step 100649 31931123 (by norm_num) (by norm_num),
        step 31931123 180435209859 (by norm_num) (by norm_num),
        step 180435209859 76644665573296126 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100651 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100651 31932075 (by norm_num) (by norm_num),
        step 31932075 180443279209 (by norm_num) (by norm_num),
        step 180443279209 76649807138077295 (by norm_num) (by norm_num),
        step 76649807138077295 21221036857642704256792234 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100653 ^ 3))
      rw [step 100653 31933026 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100655 ^ 3))
      rw [step 100655 31933978 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100657 ^ 3))
      rw [step 100657 31934930 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100659 ^ 3))
      rw [step 100659 31935882 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100661 ^ 3)) ^ 3)) ^ 3))
      rw [step 100661 31936833 (by norm_num) (by norm_num),
        step 31936833 180483610809 (by norm_num) (by norm_num),
        step 180483610809 76675507032071766 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100663 ^ 3)) ^ 3))
      rw [step 100663 31937785 (by norm_num) (by norm_num),
        step 31937785 180491680880 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100665 ^ 3)) ^ 3)) ^ 3))
      rw [step 100665 31938737 (by norm_num) (by norm_num),
        step 31938737 180499751071 (by norm_num) (by norm_num),
        step 180499751071 76685792651092794 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100667 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100667 31939689 (by norm_num) (by norm_num),
        step 31939689 180507821383 (by norm_num) (by norm_num),
        step 180507821383 76690935748409499 (by norm_num) (by norm_num),
        step 76690935748409499 21238119265116313485937571 (by norm_num) (by norm_num),
        step 21238119265116313485937571 97875520119774744574486442553860304250 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100669 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100669 31940641 (by norm_num) (by norm_num),
        step 31940641 180515891815 (by norm_num) (by norm_num),
        step 180515891815 76696079037175575 (by norm_num) (by norm_num),
        step 76696079037175575 21240255807275837696485906 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100671 ^ 3)) ^ 3)) ^ 3))
      rw [step 100671 31941593 (by norm_num) (by norm_num),
        step 31941593 180523962367 (by norm_num) (by norm_num),
        step 180523962367 76701222517393582 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100673 ^ 3)) ^ 3))
      rw [step 100673 31942545 (by norm_num) (by norm_num),
        step 31942545 180532033040 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100675 ^ 3))
      rw [step 100675 31943496 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100677 ^ 3))
      rw [step 100677 31944448 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100679 ^ 3))
      rw [step 100679 31945400 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100681 ^ 3))
      rw [step 100681 31946352 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100683 ^ 3))
      rw [step 100683 31947304 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100685 ^ 3))
      rw [step 100685 31948256 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100687 ^ 3))
      rw [step 100687 31949208 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100689 ^ 3))
      rw [step 100689 31950160 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100691 ^ 3))
      rw [step 100691 31951112 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100693 ^ 3))
      rw [step 100693 31952064 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100695 ^ 3))
      rw [step 100695 31953016 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100697 ^ 3))
      rw [step 100697 31953968 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100699 ^ 3))
      rw [step 100699 31954920 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100701 ^ 3))
      rw [step 100701 31955872 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100703 ^ 3))
      rw [step 100703 31956824 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100705 ^ 3))
      rw [step 100705 31957776 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100707 ^ 3))
      rw [step 100707 31958728 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100709 ^ 3))
      rw [step 100709 31959680 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100711 ^ 3))
      rw [step 100711 31960632 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100713 ^ 3))
      rw [step 100713 31961584 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100715 ^ 3))
      rw [step 100715 31962536 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100717 ^ 3))
      rw [step 100717 31963488 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100719 ^ 3))
      rw [step 100719 31964440 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100721 ^ 3))
      rw [step 100721 31965392 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100723 ^ 3))
      rw [step 100723 31966344 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100725 ^ 3))
      rw [step 100725 31967296 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100727 ^ 3))
      rw [step 100727 31968248 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100729 ^ 3)) ^ 3)) ^ 3))
      rw [step 100729 31969201 (by norm_num) (by norm_num),
        step 31969201 180758060695 (by norm_num) (by norm_num),
        step 180758060695 76850466813334868 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100731 ^ 3)) ^ 3))
      rw [step 100731 31970153 (by norm_num) (by norm_num),
        step 31970153 180766134854 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100733 ^ 3)) ^ 3))
      rw [step 100733 31971105 (by norm_num) (by norm_num),
        step 31971105 180774209134 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100735 ^ 3)) ^ 3))
      rw [step 100735 31972057 (by norm_num) (by norm_num),
        step 31972057 180782283534 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100737 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100737 31973009 (by norm_num) (by norm_num),
        step 31973009 180790358055 (by norm_num) (by norm_num),
        step 180790358055 76871064882811699 (by norm_num) (by norm_num),
        step 76871064882811699 21312988273168238506956374 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100739 ^ 3)) ^ 3)) ^ 3))
      rw [step 100739 31973961 (by norm_num) (by norm_num),
        step 31973961 180798432695 (by norm_num) (by norm_num),
        step 180798432695 76876214879022408 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100741 ^ 3))
      rw [step 100741 31974914 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100743 ^ 3))
      rw [step 100743 31975866 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100745 ^ 3))
      rw [step 100745 31976818 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100747 ^ 3))
      rw [step 100747 31977770 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100749 ^ 3))
      rw [step 100749 31978722 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100751 ^ 3)) ^ 3))
      rw [step 100751 31979675 (by norm_num) (by norm_num),
        step 31979675 180846900028 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100753 ^ 3)) ^ 3))
      rw [step 100753 31980627 (by norm_num) (by norm_num),
        step 31980627 180854975510 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100755 ^ 3)) ^ 3))
      rw [step 100755 31981579 (by norm_num) (by norm_num),
        step 31981579 180863051112 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨6, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100757 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100757 31982531 (by norm_num) (by norm_num),
        step 31982531 180871126835 (by norm_num) (by norm_num),
        step 180871126835 76922584296725591 (by norm_num) (by norm_num),
        step 76922584296725591 21334417987117393920081167 (by norm_num) (by norm_num),
        step 21334417987117393920081167 98541960739063551271862019491165856635 (by norm_num) (by norm_num),
        step 98541960739063551271862019491165856635 978209326322101148918718039373389145092208700703602858848 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100759 ^ 3))
      rw [step 100759 31983484 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100761 ^ 3))
      rw [step 100761 31984436 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100763 ^ 3))
      rw [step 100763 31985388 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100765 ^ 3)) ^ 3))
      rw [step 100765 31986341 (by norm_num) (by norm_num),
        step 31986341 180903447894 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100767 ^ 3)) ^ 3)) ^ 3))
      rw [step 100767 31987293 (by norm_num) (by norm_num),
        step 31987293 180911524217 (by norm_num) (by norm_num),
        step 180911524217 76948356606956682 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100769 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100769 31988245 (by norm_num) (by norm_num),
        step 31988245 180919600661 (by norm_num) (by norm_num),
        step 180919600661 76953509479597633 (by norm_num) (by norm_num),
        step 76953509479597633 21347284892679924010214177 (by norm_num) (by norm_num),
        step 21347284892679924010214177 98631120981792839679915834625023829354 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100771 ^ 3))
      rw [step 100771 31989198 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100773 ^ 3))
      rw [step 100773 31990150 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100775 ^ 3))
      rw [step 100775 31991102 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100777 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100777 31992055 (by norm_num) (by norm_num),
        step 31992055 180951924607 (by norm_num) (by norm_num),
        step 180951924607 76974133714149975 (by norm_num) (by norm_num),
        step 76974133714149975 21355867364971041474951107 (by norm_num) (by norm_num),
        step 21355867364971041474951107 98690607512032344372434717346603873382 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100779 ^ 3)) ^ 3)) ^ 3))
      rw [step 100779 31993007 (by norm_num) (by norm_num),
        step 31993007 180960001653 (by norm_num) (by norm_num),
        step 180960001653 76979287546235462 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100781 ^ 3)) ^ 3))
      rw [step 100781 31993959 (by norm_num) (by norm_num),
        step 31993959 180968078818 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100783 ^ 3))
      rw [step 100783 31994912 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100785 ^ 3))
      rw [step 100785 31995864 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100787 ^ 3)) ^ 3))
      rw [step 100787 31996817 (by norm_num) (by norm_num),
        step 31996817 180992328004 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100789 ^ 3)) ^ 3))
      rw [step 100789 31997769 (by norm_num) (by norm_num),
        step 31997769 181000405650 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨7, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100791 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100791 31998721 (by norm_num) (by norm_num),
        step 31998721 181008483417 (by norm_num) (by norm_num),
        step 181008483417 77010225390868991 (by norm_num) (by norm_num),
        step 77010225390868991 21370889152805429108997009 (by norm_num) (by norm_num),
        step 21370889152805429108997009 98794754771323921191188147704986811669 (by norm_num) (by norm_num),
        step 98794754771323921191188147704986811669 981975904592121168743295176739853585557533458078489584203 (by norm_num) (by norm_num),
        step 981975904592121168743295176739853585557533458078489584203 30771682800426729766568863921986425422000007179563270777855633743004403869015344525710 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100793 ^ 3))
      rw [step 100793 31999674 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100795 ^ 3))
      rw [step 100795 32000626 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100797 ^ 3)) ^ 3))
      rw [step 100797 32001579 (by norm_num) (by norm_num),
        step 32001579 181032734408 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨7, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100799 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100799 32002531 (by norm_num) (by norm_num),
        step 32002531 181040812655 (by norm_num) (by norm_num),
        step 181040812655 77030858068047511 (by norm_num) (by norm_num),
        step 77030858068047511 21379478301601485904000357 (by norm_num) (by norm_num),
        step 21379478301601485904000357 98854320479969364245255512837511847301 (by norm_num) (by norm_num),
        step 98854320479969364245255512837511847301 982864123401628468915339651207119314771092608965508086203 (by norm_num) (by norm_num),
        step 982864123401628468915339651207119314771092608965508086203 30813442736185207153230897191165537558087300079681207379222941365622575742827672556478 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100801 ^ 3))
      rw [step 100801 32003484 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100803 ^ 3))
      rw [step 100803 32004436 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100805 ^ 3)) ^ 3))
      rw [step 100805 32005389 (by norm_num) (by norm_num),
        step 32005389 181065065090 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100807 ^ 3)) ^ 3))
      rw [step 100807 32006341 (by norm_num) (by norm_num),
        step 32006341 181073143818 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100809 ^ 3))
      rw [step 100809 32007294 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100811 ^ 3))
      rw [step 100811 32008246 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100813 ^ 3)) ^ 3))
      rw [step 100813 32009199 (by norm_num) (by norm_num),
        step 32009199 181097397696 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100815 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100815 32010151 (by norm_num) (by norm_num),
        step 32010151 181105476905 (by norm_num) (by norm_num),
        step 181105476905 77072132635003435 (by norm_num) (by norm_num),
        step 77072132635003435 21396663886553790434820485 (by norm_num) (by norm_num),
        step 21396663886553790434820485 98973538357204900253998179645119992958 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100817 ^ 3))
      rw [step 100817 32011104 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100819 ^ 3))
      rw [step 100819 32012056 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100821 ^ 3)) ^ 3)) ^ 3))
      rw [step 100821 32013009 (by norm_num) (by norm_num),
        step 32013009 181129732227 (by norm_num) (by norm_num),
        step 181129732227 77087616473623278 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100823 ^ 3)) ^ 3))
      rw [step 100823 32013961 (by norm_num) (by norm_num),
        step 32013961 181137811916 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100825 ^ 3))
      rw [step 100825 32014914 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100827 ^ 3)) ^ 3)) ^ 3))
      rw [step 100827 32015867 (by norm_num) (by norm_num),
        step 32015867 181153988631 (by norm_num) (by norm_num),
        step 181153988631 77103102039792804 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨9, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100829 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100829 32016819 (by norm_num) (by norm_num),
        step 32016819 181162068681 (by norm_num) (by norm_num),
        step 181162068681 77108260666477283 (by norm_num) (by norm_num),
        step 77108260666477283 21411710374218053508351297 (by norm_num) (by norm_num),
        step 21411710374218053508351297 99077956450799217606051077529671119441 (by norm_num) (by norm_num),
        step 99077956450799217606051077529671119441 986201277086705398564758711803428562115488907052709998515 (by norm_num) (by norm_num),
        step 986201277086705398564758711803428562115488907052709998515 30970508845993917529688849125937906581286558173075008947310568009362618520374374650171 (by norm_num) (by norm_num),
        step 30970508845993917529688849125937906581286558173075008947310568009362618520374374650171 172354454140502228467190958096847411461244128008388671797348504196561264315559120429503158521719485083010293130964984385498087953 (by norm_num) (by norm_num),
        step 172354454140502228467190958096847411461244128008388671797348504196561264315559120429503158521719485083010293130964984385498087953 2262735377255443277865185743818835446831564065247145928944288255936482703983963717402800447470696137863405732161997025090857163606547120883914597436136936913632663046743177074582123798298140980 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100831 ^ 3))
      rw [step 100831 32017772 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100833 ^ 3))
      rw [step 100833 32018724 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100835 ^ 3)) ^ 3)) ^ 3))
      rw [step 100835 32019677 (by norm_num) (by norm_num),
        step 32019677 181186326529 (by norm_num) (by norm_num),
        step 181186326529 77123748536763690 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100837 ^ 3))
      rw [step 100837 32020630 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100839 ^ 3))
      rw [step 100839 32021582 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100841 ^ 3)) ^ 3))
      rw [step 100841 32022535 (by norm_num) (by norm_num),
        step 32022535 181210585460 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100843 ^ 3))
      rw [step 100843 32023488 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100845 ^ 3))
      rw [step 100845 32024440 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100847 ^ 3)) ^ 3))
      rw [step 100847 32025393 (by norm_num) (by norm_num),
        step 32025393 181234845472 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100849 ^ 3))
      rw [step 100849 32026346 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100851 ^ 3))
      rw [step 100851 32027298 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100853 ^ 3)) ^ 3))
      rw [step 100853 32028251 (by norm_num) (by norm_num),
        step 32028251 181259106568 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100855 ^ 3))
      rw [step 100855 32029204 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100857 ^ 3)) ^ 3))
      rw [step 100857 32030157 (by norm_num) (by norm_num),
        step 32030157 181275286892 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100859 ^ 3)) ^ 3))
      rw [step 100859 32031109 (by norm_num) (by norm_num),
        step 32031109 181283368746 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100861 ^ 3))
      rw [step 100861 32032062 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100863 ^ 3)) ^ 3))
      rw [step 100863 32033015 (by norm_num) (by norm_num),
        step 32033015 181299549792 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100865 ^ 3))
      rw [step 100865 32033968 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100867 ^ 3))
      rw [step 100867 32034920 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100869 ^ 3)) ^ 3))
      rw [step 100869 32035873 (by norm_num) (by norm_num),
        step 32035873 181323813774 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100871 ^ 3))
      rw [step 100871 32036826 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100873 ^ 3)) ^ 3))
      rw [step 100873 32037779 (by norm_num) (by norm_num),
        step 32037779 181339996024 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100875 ^ 3))
      rw [step 100875 32038732 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100877 ^ 3))
      rw [step 100877 32039684 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100879 ^ 3)) ^ 3))
      rw [step 100879 32040637 (by norm_num) (by norm_num),
        step 32040637 181364261810 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100881 ^ 3))
      rw [step 100881 32041590 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100883 ^ 3)) ^ 3)) ^ 3))
      rw [step 100883 32042543 (by norm_num) (by norm_num),
        step 32042543 181380445263 (by norm_num) (by norm_num),
        step 181380445263 77247724561357356 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100885 ^ 3))
      rw [step 100885 32043496 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨6, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100887 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100887 32044449 (by norm_num) (by norm_num),
        step 32044449 181396629197 (by norm_num) (by norm_num),
        step 181396629197 77258063602819315 (by norm_num) (by norm_num),
        step 77258063602819315 21474137429841026820852557 (by norm_num) (by norm_num),
        step 21474137429841026820852557 99511573225488718869793564711787161157 (by norm_num) (by norm_num),
        step 99511573225488718869793564711787161157 992682551704944253406614219812618617677627555961336438114 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100889 ^ 3))
      rw [step 100889 32045402 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100891 ^ 3)) ^ 3)) ^ 3))
      rw [step 100891 32046355 (by norm_num) (by norm_num),
        step 32046355 181412813613 (by norm_num) (by norm_num),
        step 181412813613 77268403413452790 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100893 ^ 3)) ^ 3)) ^ 3))
      rw [step 100893 32047307 (by norm_num) (by norm_num),
        step 32047307 181420897509 (by norm_num) (by norm_num),
        step 181420897509 77273568181171938 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100895 ^ 3))
      rw [step 100895 32048260 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100897 ^ 3)) ^ 3))
      rw [step 100897 32049213 (by norm_num) (by norm_num),
        step 32049213 181437082646 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100899 ^ 3))
      rw [step 100899 32050166 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨6, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100901 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100901 32051119 (by norm_num) (by norm_num),
        step 32051119 181453268265 (by norm_num) (by norm_num),
        step 181453268265 77294250876214017 (by norm_num) (by norm_num),
        step 77294250876214017 21489226757123340828922661 (by norm_num) (by norm_num),
        step 21489226757123340828922661 99616478005591899648406418844009772613 (by norm_num) (by norm_num),
        step 99616478005591899648406418844009772613 994252689456710841996526589583734339955166979657351004430 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100903 ^ 3))
      rw [step 100903 32052072 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100905 ^ 3)) ^ 3)) ^ 3))
      rw [step 100905 32053025 (by norm_num) (by norm_num),
        step 32053025 181469454365 (by norm_num) (by norm_num),
        step 181469454365 77304593376951192 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100907 ^ 3))
      rw [step 100907 32053978 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100909 ^ 3)) ^ 3)) ^ 3))
      rw [step 100909 32054931 (by norm_num) (by norm_num),
        step 32054931 181485640945 (by norm_num) (by norm_num),
        step 181485640945 77314936645674540 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100911 ^ 3))
      rw [step 100911 32055884 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100913 ^ 3)) ^ 3))
      rw [step 100913 32056837 (by norm_num) (by norm_num),
        step 32056837 181501828008 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100915 ^ 3))
      rw [step 100915 32057790 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100917 ^ 3)) ^ 3)) ^ 3))
      rw [step 100917 32058743 (by norm_num) (by norm_num),
        step 32058743 181518015551 (by norm_num) (by norm_num),
        step 181518015551 77335625490996054 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100919 ^ 3))
      rw [step 100919 32059696 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100921 ^ 3)) ^ 3))
      rw [step 100921 32060649 (by norm_num) (by norm_num),
        step 32060649 181534203576 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100923 ^ 3))
      rw [step 100923 32061602 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100925 ^ 3)) ^ 3)) ^ 3))
      rw [step 100925 32062555 (by norm_num) (by norm_num),
        step 32062555 181550392081 (by norm_num) (by norm_num),
        step 181550392081 77356317411065048 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100927 ^ 3))
      rw [step 100927 32063508 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100929 ^ 3)) ^ 3))
      rw [step 100929 32064461 (by norm_num) (by norm_num),
        step 32064461 181566581068 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100931 ^ 3))
      rw [step 100931 32065414 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100933 ^ 3))
      rw [step 100933 32066368 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100935 ^ 3)) ^ 3)) ^ 3))
      rw [step 100935 32067321 (by norm_num) (by norm_num),
        step 32067321 181590873945 (by norm_num) (by norm_num),
        step 181590873945 77382192065847424 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100937 ^ 3))
      rw [step 100937 32068274 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100939 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100939 32069227 (by norm_num) (by norm_num),
        step 32069227 181607064135 (by norm_num) (by norm_num),
        step 181607064135 77392541101754765 (by norm_num) (by norm_num),
        step 77392541101754765 21530229527580866157109846 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100941 ^ 3))
      rw [step 100941 32070180 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100943 ^ 3)) ^ 3))
      rw [step 100943 32071133 (by norm_num) (by norm_num),
        step 32071133 181623254806 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100945 ^ 3))
      rw [step 100945 32072086 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨7, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100947 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100947 32073039 (by norm_num) (by norm_num),
        step 32073039 181639445959 (by norm_num) (by norm_num),
        step 181639445959 77413241480629165 (by norm_num) (by norm_num),
        step 77413241480629165 21538868222657632410756981 (by norm_num) (by norm_num),
        step 21538868222657632410756981 99961857771544299728690299991923810987 (by norm_num) (by norm_num),
        step 99961857771544299728690299991923810987 999427921132742828508032151468693012130155130020014588943 (by norm_num) (by norm_num),
        step 999427921132742828508032151468693012130155130020014588943 31595644399722137986861936798502080460001557639330021765640747858704482529626576705396 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100949 ^ 3)) ^ 3))
      rw [step 100949 32073993 (by norm_num) (by norm_num),
        step 32073993 181647550210 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100951 ^ 3))
      rw [step 100951 32074946 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100953 ^ 3)) ^ 3)) ^ 3))
      rw [step 100953 32075899 (by norm_num) (by norm_num),
        step 32075899 181663742085 (by norm_num) (by norm_num),
        step 181663742085 77428774214335672 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100955 ^ 3))
      rw [step 100955 32076852 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100957 ^ 3)) ^ 3))
      rw [step 100957 32077805 (by norm_num) (by norm_num),
        step 32077805 181679934440 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100959 ^ 3)) ^ 3))
      rw [step 100959 32078759 (by norm_num) (by norm_num),
        step 32078759 181688039294 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100961 ^ 3))
      rw [step 100961 32079712 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨6, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100963 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100963 32080665 (by norm_num) (by norm_num),
        step 32080665 181704232371 (by norm_num) (by norm_num),
        step 181704232371 77454662329348807 (by norm_num) (by norm_num),
        step 77454662329348807 21556157465061587437035953 (by norm_num) (by norm_num),
        step 21556157465061587437035953 100082240946646750399550833245357354279 (by norm_num) (by norm_num),
        step 100082240946646750399550833245357354279 1001233867798945757089997413815700868546168364774877319762 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100965 ^ 3))
      rw [step 100965 32081618 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100967 ^ 3))
      rw [step 100967 32082572 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100969 ^ 3)) ^ 3)) ^ 3))
      rw [step 100969 32083525 (by norm_num) (by norm_num),
        step 32083525 181728531385 (by norm_num) (by norm_num),
        step 181728531385 77470199679414532 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100971 ^ 3))
      rw [step 100971 32084478 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨6, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100973 ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100973 32085431 (by norm_num) (by norm_num),
        step 32085431 181744725665 (by norm_num) (by norm_num),
        step 181744725665 77480555252462197 (by norm_num) (by norm_num),
        step 77480555252462197 21566967632372063980802409 (by norm_num) (by norm_num),
        step 21566967632372063980802409 100157535539436279904915501690094205019 (by norm_num) (by norm_num),
        step 100157535539436279904915501690094205019 1002363963501568532580329982513241787264046009771066670408 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100975 ^ 3)) ^ 3))
      rw [step 100975 32086385 (by norm_num) (by norm_num),
        step 32086385 181752831482 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100977 ^ 3))
      rw [step 100977 32087338 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100979 ^ 3)) ^ 3))
      rw [step 100979 32088291 (by norm_num) (by norm_num),
        step 32088291 181769026484 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100981 ^ 3)) ^ 3))
      rw [step 100981 32089245 (by norm_num) (by norm_num),
        step 32089245 181777132662 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100983 ^ 3))
      rw [step 100983 32090198 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100985 ^ 3)) ^ 3))
      rw [step 100985 32091151 (by norm_num) (by norm_num),
        step 32091151 181793328386 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100987 ^ 3)) ^ 3)) ^ 3)) ^ 3))
      rw [step 100987 32092105 (by norm_num) (by norm_num),
        step 32092105 181801434925 (by norm_num) (by norm_num),
        step 181801434925 77516822118006475 (by norm_num) (by norm_num),
        step 77516822118006475 21582111906328563999755732 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100989 ^ 3))
      rw [step 100989 32093058 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100991 ^ 3)) ^ 3)) ^ 3))
      rw [step 100991 32094011 (by norm_num) (by norm_num),
        step 32094011 181817631371 (by norm_num) (by norm_num),
        step 181817631371 77527181153288004 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by
      show Even (Nat.sqrt ((Nat.sqrt ((Nat.sqrt (100993 ^ 3)) ^ 3)) ^ 3))
      rw [step 100993 32094965 (by norm_num) (by norm_num),
        step 32094965 181825738271 (by norm_num) (by norm_num),
        step 181825738271 77532366393900204 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100995 ^ 3))
      rw [step 100995 32095918 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (100997 ^ 3))
      rw [step 100997 32096872 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by
      show Even (Nat.sqrt ((Nat.sqrt (100999 ^ 3)) ^ 3))
      rw [step 100999 32097825 (by norm_num) (by norm_num),
        step 32097825 181850042700 (by norm_num) (by norm_num)]
      decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by
      show Even (Nat.sqrt (101001 ^ 3))
      rw [step 101001 32098778 (by norm_num) (by norm_num)]
      decide⟩
