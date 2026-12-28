import Upper
namespace MO386588

/-- Bits 2x and 2x+1 encode the colour of x in the supplied partition. -/
def decode (w x : Nat) := (w.shiftRight (x*2)).land 3

theorem witnessOK (n w : Nat) (lo : 2 ≤ n)
    (test : verify n (value n) (decode w) = true) : Possible n (value n) :=
  verified lo test

theorem ok2 : Possible 2 (value 2) :=
  witnessOK 2 0 (by decide) (by decide +kernel)
theorem ok3 : Possible 3 (value 3) :=
  witnessOK 3 16 (by decide) (by decide +kernel)
theorem ok4 : Possible 4 (value 4) :=
  witnessOK 4 64 (by decide) (by decide +kernel)
theorem ok5 : Possible 5 (value 5) :=
  witnessOK 5 320 (by decide) (by decide +kernel)
theorem ok6 : Possible 6 (value 6) :=
  witnessOK 6 1344 (by decide) (by decide +kernel)
theorem ok7 : Possible 7 (value 7) :=
  witnessOK 7 5376 (by decide) (by decide +kernel)
theorem ok8 : Possible 8 (value 8) :=
  witnessOK 8 21760 (by decide) (by decide +kernel)
theorem ok9 : Possible 9 (value 9) :=
  witnessOK 9 70672 (by decide) (by decide +kernel)
theorem ok10 : Possible 10 (value 10) :=
  witnessOK 10 283664 (by decide) (by decide +kernel)
theorem ok11 : Possible 11 (value 11) :=
  witnessOK 11 1134608 (by decide) (by decide +kernel)
theorem ok12 : Possible 12 (value 12) :=
  witnessOK 12 5608448 (by decide) (by decide +kernel)
theorem ok13 : Possible 13 (value 13) :=
  witnessOK 13 22451200 (by decide) (by decide +kernel)
theorem ok14 : Possible 14 (value 14) :=
  witnessOK 14 89805824 (by decide) (by decide +kernel)
theorem ok15 : Possible 15 (value 15) :=
  witnessOK 15 359289856 (by decide) (by decide +kernel)
theorem ok16 : Possible 16 (value 16) :=
  witnessOK 16 1432965120 (by decide) (by decide +kernel)
theorem ok17 : Possible 17 (value 17) :=
  witnessOK 17 5732126720 (by decide) (by decide +kernel)
theorem ok18 : Possible 18 (value 18) :=
  witnessOK 18 22928510976 (by decide) (by decide +kernel)
theorem ok19 : Possible 19 (value 19) :=
  witnessOK 19 91715096576 (by decide) (by decide +kernel)
theorem ok20 : Possible 20 (value 20) :=
  witnessOK 20 366860390400 (by decide) (by decide +kernel)
theorem ok21 : Possible 21 (value 21) :=
  witnessOK 21 1467378716672 (by decide) (by decide +kernel)
theorem ok22 : Possible 22 (value 22) :=
  witnessOK 22 5865488072704 (by decide) (by decide +kernel)
theorem ok23 : Possible 23 (value 23) :=
  witnessOK 23 23461969084416 (by decide) (by decide +kernel)
theorem ok24 : Possible 24 (value 24) :=
  witnessOK 24 93846802874368 (by decide) (by decide +kernel)
theorem ok25 : Possible 25 (value 25) :=
  witnessOK 25 375390499848192 (by decide) (by decide +kernel)
theorem ok26 : Possible 26 (value 26) :=
  witnessOK 26 1501560926715904 (by decide) (by decide +kernel)
theorem ok27 : Possible 27 (value 27) :=
  witnessOK 27 6006242902622208 (by decide) (by decide +kernel)
theorem ok28 : Possible 28 (value 28) :=
  witnessOK 28 24025039256240128 (by decide) (by decide +kernel)
theorem ok29 : Possible 29 (value 29) :=
  witnessOK 29 96082569876275200 (by decide) (by decide +kernel)
theorem ok30 : Possible 30 (value 30) :=
  witnessOK 30 384330262329491456 (by decide) (by decide +kernel)
theorem ok31 : Possible 31 (value 31) :=
  witnessOK 31 1537322135944757248 (by decide) (by decide +kernel)
theorem ok32 : Possible 32 (value 32) :=
  witnessOK 32 6149288526616002560 (by decide) (by decide +kernel)
theorem ok33 : Possible 33 (value 33) :=
  witnessOK 33 24597154106480852992 (by decide) (by decide +kernel)
theorem ok34 : Possible 34 (value 34) :=
  witnessOK 34 98388634018109521920 (by decide) (by decide +kernel)
theorem ok35 : Possible 35 (value 35) :=
  witnessOK 35 393553427747538534400 (by decide) (by decide +kernel)
theorem ok36 : Possible 36 (value 36) :=
  witnessOK 36 1574483860790198747136 (by decide) (by decide +kernel)
theorem ok37 : Possible 37 (value 37) :=
  witnessOK 37 6296584626884788355072 (by decide) (by decide +kernel)
theorem ok38 : Possible 38 (value 38) :=
  witnessOK 38 25186338507539422117888 (by decide) (by decide +kernel)
theorem ok39 : Possible 39 (value 39) :=
  witnessOK 39 100745282253762948497408 (by decide) (by decide +kernel)
theorem ok40 : Possible 40 (value 40) :=
  witnessOK 40 402980267698328803999744 (by decide) (by decide +kernel)
theorem ok41 : Possible 41 (value 41) :=
  witnessOK 41 1611980644773864544993280 (by decide) (by decide +kernel)
theorem ok42 : Possible 42 (value 42) :=
  witnessOK 42 6447701581657760343523328 (by decide) (by decide +kernel)
theorem ok43 : Possible 43 (value 43) :=
  witnessOK 43 25810566248772332871028736 (by decide) (by decide +kernel)
theorem ok44 : Possible 44 (value 44) :=
  witnessOK 44 103163238276961547035344896 (by decide) (by decide +kernel)
theorem ok45 : Possible 45 (value 45) :=
  witnessOK 45 412652951954709213682597888 (by decide) (by decide +kernel)
theorem ok46 : Possible 46 (value 46) :=
  witnessOK 46 1650592941367442632118108160 (by decide) (by decide +kernel)
theorem ok47 : Possible 47 (value 47) :=
  witnessOK 47 5446936172855673209412981008 (by decide) (by decide +kernel)
theorem ok48 : Possible 48 (value 48) :=
  witnessOK 48 26409487878148633619315294208 (by decide) (by decide +kernel)
theorem ok49 : Possible 49 (value 49) :=
  witnessOK 49 105637951443415796407533043712 (by decide) (by decide +kernel)
theorem ok50 : Possible 50 (value 50) :=
  witnessOK 50 422551805699583405540796006400 (by decide) (by decide +kernel)
theorem ok51 : Possible 51 (value 51) :=
  witnessOK 51 1690207241633636076008007270400 (by decide) (by decide +kernel)
theorem ok52 : Possible 52 (value 52) :=
  witnessOK 52 6760828966474520257830765723648 (by decide) (by decide +kernel)
theorem ok53 : Possible 53 (value 53) :=
  witnessOK 53 27043315865819628255721477373952 (by decide) (by decide +kernel)
theorem ok54 : Possible 54 (value 54) :=
  witnessOK 54 108173263463278440824830335909888 (by decide) (by decide +kernel)
theorem ok55 : Possible 55 (value 55) :=
  witnessOK 55 432693055062039965719918845886464 (by decide) (by decide +kernel)
theorem ok56 : Possible 56 (value 56) :=
  witnessOK 56 1730767268487724867549748227211264 (by decide) (by decide +kernel)
theorem ok57 : Possible 57 (value 57) :=
  witnessOK 57 6923069073947283042544621285539840 (by decide) (by decide +kernel)
theorem ok58 : Possible 58 (value 58) :=
  witnessOK 58 27692276295784408648522315375575040 (by decide) (by decide +kernel)
theorem ok59 : Possible 59 (value 59) :=
  witnessOK 59 110769105260508893172073620144390144 (by decide) (by decide +kernel)
theorem ok60 : Possible 60 (value 60) :=
  witnessOK 60 443076421042035554241554822098583552 (by decide) (by decide +kernel)
theorem ok61 : Possible 61 (value 61) :=
  witnessOK 61 1772305684168142203131161250296233984 (by decide) (by decide +kernel)
theorem ok62 : Possible 62 (value 62) :=
  witnessOK 62 7089222736672568794077918536845492224 (by decide) (by decide +kernel)
theorem ok63 : Possible 63 (value 63) :=
  witnessOK 63 28356890951642040153800009201886429184 (by decide) (by decide +kernel)
theorem ok64 : Possible 64 (value 64) :=
  witnessOK 64 113427563806568146152952683087980920832 (by decide) (by decide +kernel)
theorem ok65 : Possible 65 (value 65) :=
  witnessOK 65 453710253958621965143915562790851444736 (by decide) (by decide +kernel)
theorem ok66 : Possible 66 (value 66) :=
  witnessOK 66 1814841019716667824005199164537177112576 (by decide) (by decide +kernel)
theorem ok67 : Possible 67 (value 67) :=
  witnessOK 67 7259358891640028307362783134880505004032 (by decide) (by decide +kernel)
theorem ok68 : Possible 68 (value 68) :=
  witnessOK 68 29037435566560113224728766338402246197248 (by decide) (by decide +kernel)
theorem ok69 : Possible 69 (value 69) :=
  witnessOK 69 116149742266240452895373290773206622273536 (by decide) (by decide +kernel)
theorem ok70 : Possible 70 (value 70) :=
  witnessOK 70 464598968745513860319994857195740329934848 (by decide) (by decide +kernel)
theorem ok71 : Possible 71 (value 71) :=
  witnessOK 71 1858395875955611102252898427017993994108928 (by decide) (by decide +kernel)
theorem ok72 : Possible 72 (value 72) :=
  witnessOK 72 7433583503518208264978069302011597714096128 (by decide) (by decide +kernel)
theorem ok73 : Possible 73 (value 73) :=
  witnessOK 73 29734334013748393734435254211536722203770880 (by decide) (by decide +kernel)
theorem ok74 : Possible 74 (value 74) :=
  witnessOK 74 118937336054668739445336735691907729293574144 (by decide) (by decide +kernel)
theorem ok75 : Possible 75 (value 75) :=
  witnessOK 75 475749344218676225431796055269580602427310080 (by decide) (by decide +kernel)
theorem ok76 : Possible 76 (value 76) :=
  witnessOK 76 1902997377207011901060269454602853268481638400 (by decide) (by decide +kernel)
theorem ok77 : Possible 77 (value 77) :=
  witnessOK 77 7611989508828052674842874268419211814888275968 (by decide) (by decide +kernel)
theorem ok78 : Possible 78 (value 78) :=
  witnessOK 78 30447958035312210699371497073658837327826386944 (by decide) (by decide +kernel)
theorem ok79 : Possible 79 (value 79) :=
  witnessOK 79 121791810363176548561037762720186272199949156352 (by decide) (by decide +kernel)
theorem ok80 : Possible 80 (value 80) :=
  witnessOK 80 487167241452706194343186153285894038500839260160 (by decide) (by decide +kernel)
theorem ok81 : Possible 81 (value 81) :=
  witnessOK 81 1948668965895895693250141607243051843077420351488 (by decide) (by decide +kernel)
theorem ok82 : Possible 82 (value 82) :=
  witnessOK 82 7794675863583582773000566428972135332582774538240 (by decide) (by decide +kernel)
theorem ok83 : Possible 83 (value 83) :=
  witnessOK 83 31178703454334332390076441663969220795096534876160 (by decide) (by decide +kernel)
theorem ok84 : Possible 84 (value 84) :=
  witnessOK 84 124714813817337303605476638021060255266781184131072 (by decide) (by decide +kernel)
theorem ok85 : Possible 85 (value 85) :=
  witnessOK 85 498859255269349214401624123137775660436594261753856 (by decide) (by decide +kernel)
theorem ok86 : Possible 86 (value 86) :=
  witnessOK 86 1995437021099175349641713440456559058553302629220352 (by decide) (by decide +kernel)
theorem ok87 : Possible 87 (value 87) :=
  witnessOK 87 7981748084309587430344856641275991992484239574564864 (by decide) (by decide +kernel)
theorem ok88 : Possible 88 (value 88) :=
  witnessOK 88 31926992337586798865481692129359495210386378670997504 (by decide) (by decide +kernel)
theorem ok89 : Possible 89 (value 89) :=
  witnessOK 89 127707969254175231793222882734771705270835829196980224 (by decide) (by decide +kernel)
theorem ok90 : Possible 90 (value 90) :=
  witnessOK 90 510838058361036687257494130028331671016105581970980864 (by decide) (by decide +kernel)
theorem ok91 : Possible 91 (value 91) :=
  witnessOK 91 2043327777554955099739701689392345197022340867434741760 (by decide) (by decide +kernel)
theorem ok92 : Possible 92 (value 92) :=
  witnessOK 92 8173309673046809475316707566925669583823024439102013440 (by decide) (by decide +kernel)
theorem ok93 : Possible 93 (value 93) :=
  witnessOK 93 32693238692276440882084967153046608878989472380135407616 (by decide) (by decide +kernel)
theorem ok94 : Possible 94 (value 94) :=
  witnessOK 94 130772954769105763528256791882256918902467490375975043072 (by decide) (by decide +kernel)
theorem ok95 : Possible 95 (value 95) :=
  witnessOK 95 523091818983651954087129390032696642120844468808925052928 (by decide) (by decide +kernel)
theorem ok96 : Possible 96 (value 96) :=
  witnessOK 96 2092469014420500325587451813589214526757158269570596274176 (by decide) (by decide +kernel)
theorem ok97 : Possible 97 (value 97) :=
  witnessOK 97 6800193546766337603288168732529438203944018501235394163504 (by decide) (by decide +kernel)
theorem ok98 : Possible 98 (value 98) :=
  witnessOK 98 33477973223367838653221184339462482493953227753471409402048 (by decide) (by decide +kernel)
theorem ok99 : Possible 99 (value 99) :=
  witnessOK 99 108803096748261401652610699717935710063828428837765189415728 (by decide) (by decide +kernel)
theorem ok100 : Possible 100 (value 100) :=
  witnessOK 100 535646020834420701166055904062155396151520033190551558566080 (by decide) (by decide +kernel)

theorem ok2to3 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 3) : Possible n (value n) := by
  by_cases h : n ≤ 2
  · have : n = 2 := by omega
    subst n
    exact ok2
  · have : n = 3 := by omega
    subst n
    exact ok3

theorem ok4to5 (n : Nat) (lo : 4 ≤ n) (hi : n ≤ 5) : Possible n (value n) := by
  by_cases h : n ≤ 4
  · have : n = 4 := by omega
    subst n
    exact ok4
  · have : n = 5 := by omega
    subst n
    exact ok5

theorem ok2to5 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 5) : Possible n (value n) := by
  by_cases h : n ≤ 3
  · exact ok2to3 n (by omega) (by omega)
  · exact ok4to5 n (by omega) (by omega)

theorem ok6to7 (n : Nat) (lo : 6 ≤ n) (hi : n ≤ 7) : Possible n (value n) := by
  by_cases h : n ≤ 6
  · have : n = 6 := by omega
    subst n
    exact ok6
  · have : n = 7 := by omega
    subst n
    exact ok7

theorem ok6to8 (n : Nat) (lo : 6 ≤ n) (hi : n ≤ 8) : Possible n (value n) := by
  by_cases h : n ≤ 7
  · exact ok6to7 n (by omega) (by omega)
  · have : n = 8 := by omega
    subst n
    exact ok8

theorem ok2to8 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 8) : Possible n (value n) := by
  by_cases h : n ≤ 5
  · exact ok2to5 n (by omega) (by omega)
  · exact ok6to8 n (by omega) (by omega)

theorem ok9to10 (n : Nat) (lo : 9 ≤ n) (hi : n ≤ 10) : Possible n (value n) := by
  by_cases h : n ≤ 9
  · have : n = 9 := by omega
    subst n
    exact ok9
  · have : n = 10 := by omega
    subst n
    exact ok10

theorem ok9to11 (n : Nat) (lo : 9 ≤ n) (hi : n ≤ 11) : Possible n (value n) := by
  by_cases h : n ≤ 10
  · exact ok9to10 n (by omega) (by omega)
  · have : n = 11 := by omega
    subst n
    exact ok11

theorem ok12to13 (n : Nat) (lo : 12 ≤ n) (hi : n ≤ 13) : Possible n (value n) := by
  by_cases h : n ≤ 12
  · have : n = 12 := by omega
    subst n
    exact ok12
  · have : n = 13 := by omega
    subst n
    exact ok13

theorem ok12to14 (n : Nat) (lo : 12 ≤ n) (hi : n ≤ 14) : Possible n (value n) := by
  by_cases h : n ≤ 13
  · exact ok12to13 n (by omega) (by omega)
  · have : n = 14 := by omega
    subst n
    exact ok14

theorem ok9to14 (n : Nat) (lo : 9 ≤ n) (hi : n ≤ 14) : Possible n (value n) := by
  by_cases h : n ≤ 11
  · exact ok9to11 n (by omega) (by omega)
  · exact ok12to14 n (by omega) (by omega)

theorem ok2to14 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 14) : Possible n (value n) := by
  by_cases h : n ≤ 8
  · exact ok2to8 n (by omega) (by omega)
  · exact ok9to14 n (by omega) (by omega)

theorem ok15to16 (n : Nat) (lo : 15 ≤ n) (hi : n ≤ 16) : Possible n (value n) := by
  by_cases h : n ≤ 15
  · have : n = 15 := by omega
    subst n
    exact ok15
  · have : n = 16 := by omega
    subst n
    exact ok16

theorem ok15to17 (n : Nat) (lo : 15 ≤ n) (hi : n ≤ 17) : Possible n (value n) := by
  by_cases h : n ≤ 16
  · exact ok15to16 n (by omega) (by omega)
  · have : n = 17 := by omega
    subst n
    exact ok17

theorem ok18to19 (n : Nat) (lo : 18 ≤ n) (hi : n ≤ 19) : Possible n (value n) := by
  by_cases h : n ≤ 18
  · have : n = 18 := by omega
    subst n
    exact ok18
  · have : n = 19 := by omega
    subst n
    exact ok19

theorem ok18to20 (n : Nat) (lo : 18 ≤ n) (hi : n ≤ 20) : Possible n (value n) := by
  by_cases h : n ≤ 19
  · exact ok18to19 n (by omega) (by omega)
  · have : n = 20 := by omega
    subst n
    exact ok20

theorem ok15to20 (n : Nat) (lo : 15 ≤ n) (hi : n ≤ 20) : Possible n (value n) := by
  by_cases h : n ≤ 17
  · exact ok15to17 n (by omega) (by omega)
  · exact ok18to20 n (by omega) (by omega)

theorem ok21to22 (n : Nat) (lo : 21 ≤ n) (hi : n ≤ 22) : Possible n (value n) := by
  by_cases h : n ≤ 21
  · have : n = 21 := by omega
    subst n
    exact ok21
  · have : n = 22 := by omega
    subst n
    exact ok22

theorem ok21to23 (n : Nat) (lo : 21 ≤ n) (hi : n ≤ 23) : Possible n (value n) := by
  by_cases h : n ≤ 22
  · exact ok21to22 n (by omega) (by omega)
  · have : n = 23 := by omega
    subst n
    exact ok23

theorem ok24to25 (n : Nat) (lo : 24 ≤ n) (hi : n ≤ 25) : Possible n (value n) := by
  by_cases h : n ≤ 24
  · have : n = 24 := by omega
    subst n
    exact ok24
  · have : n = 25 := by omega
    subst n
    exact ok25

theorem ok24to26 (n : Nat) (lo : 24 ≤ n) (hi : n ≤ 26) : Possible n (value n) := by
  by_cases h : n ≤ 25
  · exact ok24to25 n (by omega) (by omega)
  · have : n = 26 := by omega
    subst n
    exact ok26

theorem ok21to26 (n : Nat) (lo : 21 ≤ n) (hi : n ≤ 26) : Possible n (value n) := by
  by_cases h : n ≤ 23
  · exact ok21to23 n (by omega) (by omega)
  · exact ok24to26 n (by omega) (by omega)

theorem ok15to26 (n : Nat) (lo : 15 ≤ n) (hi : n ≤ 26) : Possible n (value n) := by
  by_cases h : n ≤ 20
  · exact ok15to20 n (by omega) (by omega)
  · exact ok21to26 n (by omega) (by omega)

theorem ok2to26 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 26) : Possible n (value n) := by
  by_cases h : n ≤ 14
  · exact ok2to14 n (by omega) (by omega)
  · exact ok15to26 n (by omega) (by omega)

theorem ok27to28 (n : Nat) (lo : 27 ≤ n) (hi : n ≤ 28) : Possible n (value n) := by
  by_cases h : n ≤ 27
  · have : n = 27 := by omega
    subst n
    exact ok27
  · have : n = 28 := by omega
    subst n
    exact ok28

theorem ok29to30 (n : Nat) (lo : 29 ≤ n) (hi : n ≤ 30) : Possible n (value n) := by
  by_cases h : n ≤ 29
  · have : n = 29 := by omega
    subst n
    exact ok29
  · have : n = 30 := by omega
    subst n
    exact ok30

theorem ok27to30 (n : Nat) (lo : 27 ≤ n) (hi : n ≤ 30) : Possible n (value n) := by
  by_cases h : n ≤ 28
  · exact ok27to28 n (by omega) (by omega)
  · exact ok29to30 n (by omega) (by omega)

theorem ok31to32 (n : Nat) (lo : 31 ≤ n) (hi : n ≤ 32) : Possible n (value n) := by
  by_cases h : n ≤ 31
  · have : n = 31 := by omega
    subst n
    exact ok31
  · have : n = 32 := by omega
    subst n
    exact ok32

theorem ok31to33 (n : Nat) (lo : 31 ≤ n) (hi : n ≤ 33) : Possible n (value n) := by
  by_cases h : n ≤ 32
  · exact ok31to32 n (by omega) (by omega)
  · have : n = 33 := by omega
    subst n
    exact ok33

theorem ok27to33 (n : Nat) (lo : 27 ≤ n) (hi : n ≤ 33) : Possible n (value n) := by
  by_cases h : n ≤ 30
  · exact ok27to30 n (by omega) (by omega)
  · exact ok31to33 n (by omega) (by omega)

theorem ok34to35 (n : Nat) (lo : 34 ≤ n) (hi : n ≤ 35) : Possible n (value n) := by
  by_cases h : n ≤ 34
  · have : n = 34 := by omega
    subst n
    exact ok34
  · have : n = 35 := by omega
    subst n
    exact ok35

theorem ok34to36 (n : Nat) (lo : 34 ≤ n) (hi : n ≤ 36) : Possible n (value n) := by
  by_cases h : n ≤ 35
  · exact ok34to35 n (by omega) (by omega)
  · have : n = 36 := by omega
    subst n
    exact ok36

theorem ok37to38 (n : Nat) (lo : 37 ≤ n) (hi : n ≤ 38) : Possible n (value n) := by
  by_cases h : n ≤ 37
  · have : n = 37 := by omega
    subst n
    exact ok37
  · have : n = 38 := by omega
    subst n
    exact ok38

theorem ok37to39 (n : Nat) (lo : 37 ≤ n) (hi : n ≤ 39) : Possible n (value n) := by
  by_cases h : n ≤ 38
  · exact ok37to38 n (by omega) (by omega)
  · have : n = 39 := by omega
    subst n
    exact ok39

theorem ok34to39 (n : Nat) (lo : 34 ≤ n) (hi : n ≤ 39) : Possible n (value n) := by
  by_cases h : n ≤ 36
  · exact ok34to36 n (by omega) (by omega)
  · exact ok37to39 n (by omega) (by omega)

theorem ok27to39 (n : Nat) (lo : 27 ≤ n) (hi : n ≤ 39) : Possible n (value n) := by
  by_cases h : n ≤ 33
  · exact ok27to33 n (by omega) (by omega)
  · exact ok34to39 n (by omega) (by omega)

theorem ok40to41 (n : Nat) (lo : 40 ≤ n) (hi : n ≤ 41) : Possible n (value n) := by
  by_cases h : n ≤ 40
  · have : n = 40 := by omega
    subst n
    exact ok40
  · have : n = 41 := by omega
    subst n
    exact ok41

theorem ok40to42 (n : Nat) (lo : 40 ≤ n) (hi : n ≤ 42) : Possible n (value n) := by
  by_cases h : n ≤ 41
  · exact ok40to41 n (by omega) (by omega)
  · have : n = 42 := by omega
    subst n
    exact ok42

theorem ok43to44 (n : Nat) (lo : 43 ≤ n) (hi : n ≤ 44) : Possible n (value n) := by
  by_cases h : n ≤ 43
  · have : n = 43 := by omega
    subst n
    exact ok43
  · have : n = 44 := by omega
    subst n
    exact ok44

theorem ok43to45 (n : Nat) (lo : 43 ≤ n) (hi : n ≤ 45) : Possible n (value n) := by
  by_cases h : n ≤ 44
  · exact ok43to44 n (by omega) (by omega)
  · have : n = 45 := by omega
    subst n
    exact ok45

theorem ok40to45 (n : Nat) (lo : 40 ≤ n) (hi : n ≤ 45) : Possible n (value n) := by
  by_cases h : n ≤ 42
  · exact ok40to42 n (by omega) (by omega)
  · exact ok43to45 n (by omega) (by omega)

theorem ok46to47 (n : Nat) (lo : 46 ≤ n) (hi : n ≤ 47) : Possible n (value n) := by
  by_cases h : n ≤ 46
  · have : n = 46 := by omega
    subst n
    exact ok46
  · have : n = 47 := by omega
    subst n
    exact ok47

theorem ok46to48 (n : Nat) (lo : 46 ≤ n) (hi : n ≤ 48) : Possible n (value n) := by
  by_cases h : n ≤ 47
  · exact ok46to47 n (by omega) (by omega)
  · have : n = 48 := by omega
    subst n
    exact ok48

theorem ok49to50 (n : Nat) (lo : 49 ≤ n) (hi : n ≤ 50) : Possible n (value n) := by
  by_cases h : n ≤ 49
  · have : n = 49 := by omega
    subst n
    exact ok49
  · have : n = 50 := by omega
    subst n
    exact ok50

theorem ok49to51 (n : Nat) (lo : 49 ≤ n) (hi : n ≤ 51) : Possible n (value n) := by
  by_cases h : n ≤ 50
  · exact ok49to50 n (by omega) (by omega)
  · have : n = 51 := by omega
    subst n
    exact ok51

theorem ok46to51 (n : Nat) (lo : 46 ≤ n) (hi : n ≤ 51) : Possible n (value n) := by
  by_cases h : n ≤ 48
  · exact ok46to48 n (by omega) (by omega)
  · exact ok49to51 n (by omega) (by omega)

theorem ok40to51 (n : Nat) (lo : 40 ≤ n) (hi : n ≤ 51) : Possible n (value n) := by
  by_cases h : n ≤ 45
  · exact ok40to45 n (by omega) (by omega)
  · exact ok46to51 n (by omega) (by omega)

theorem ok27to51 (n : Nat) (lo : 27 ≤ n) (hi : n ≤ 51) : Possible n (value n) := by
  by_cases h : n ≤ 39
  · exact ok27to39 n (by omega) (by omega)
  · exact ok40to51 n (by omega) (by omega)

theorem ok2to51 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 51) : Possible n (value n) := by
  by_cases h : n ≤ 26
  · exact ok2to26 n (by omega) (by omega)
  · exact ok27to51 n (by omega) (by omega)

theorem ok52to53 (n : Nat) (lo : 52 ≤ n) (hi : n ≤ 53) : Possible n (value n) := by
  by_cases h : n ≤ 52
  · have : n = 52 := by omega
    subst n
    exact ok52
  · have : n = 53 := by omega
    subst n
    exact ok53

theorem ok54to55 (n : Nat) (lo : 54 ≤ n) (hi : n ≤ 55) : Possible n (value n) := by
  by_cases h : n ≤ 54
  · have : n = 54 := by omega
    subst n
    exact ok54
  · have : n = 55 := by omega
    subst n
    exact ok55

theorem ok52to55 (n : Nat) (lo : 52 ≤ n) (hi : n ≤ 55) : Possible n (value n) := by
  by_cases h : n ≤ 53
  · exact ok52to53 n (by omega) (by omega)
  · exact ok54to55 n (by omega) (by omega)

theorem ok56to57 (n : Nat) (lo : 56 ≤ n) (hi : n ≤ 57) : Possible n (value n) := by
  by_cases h : n ≤ 56
  · have : n = 56 := by omega
    subst n
    exact ok56
  · have : n = 57 := by omega
    subst n
    exact ok57

theorem ok56to58 (n : Nat) (lo : 56 ≤ n) (hi : n ≤ 58) : Possible n (value n) := by
  by_cases h : n ≤ 57
  · exact ok56to57 n (by omega) (by omega)
  · have : n = 58 := by omega
    subst n
    exact ok58

theorem ok52to58 (n : Nat) (lo : 52 ≤ n) (hi : n ≤ 58) : Possible n (value n) := by
  by_cases h : n ≤ 55
  · exact ok52to55 n (by omega) (by omega)
  · exact ok56to58 n (by omega) (by omega)

theorem ok59to60 (n : Nat) (lo : 59 ≤ n) (hi : n ≤ 60) : Possible n (value n) := by
  by_cases h : n ≤ 59
  · have : n = 59 := by omega
    subst n
    exact ok59
  · have : n = 60 := by omega
    subst n
    exact ok60

theorem ok59to61 (n : Nat) (lo : 59 ≤ n) (hi : n ≤ 61) : Possible n (value n) := by
  by_cases h : n ≤ 60
  · exact ok59to60 n (by omega) (by omega)
  · have : n = 61 := by omega
    subst n
    exact ok61

theorem ok62to63 (n : Nat) (lo : 62 ≤ n) (hi : n ≤ 63) : Possible n (value n) := by
  by_cases h : n ≤ 62
  · have : n = 62 := by omega
    subst n
    exact ok62
  · have : n = 63 := by omega
    subst n
    exact ok63

theorem ok62to64 (n : Nat) (lo : 62 ≤ n) (hi : n ≤ 64) : Possible n (value n) := by
  by_cases h : n ≤ 63
  · exact ok62to63 n (by omega) (by omega)
  · have : n = 64 := by omega
    subst n
    exact ok64

theorem ok59to64 (n : Nat) (lo : 59 ≤ n) (hi : n ≤ 64) : Possible n (value n) := by
  by_cases h : n ≤ 61
  · exact ok59to61 n (by omega) (by omega)
  · exact ok62to64 n (by omega) (by omega)

theorem ok52to64 (n : Nat) (lo : 52 ≤ n) (hi : n ≤ 64) : Possible n (value n) := by
  by_cases h : n ≤ 58
  · exact ok52to58 n (by omega) (by omega)
  · exact ok59to64 n (by omega) (by omega)

theorem ok65to66 (n : Nat) (lo : 65 ≤ n) (hi : n ≤ 66) : Possible n (value n) := by
  by_cases h : n ≤ 65
  · have : n = 65 := by omega
    subst n
    exact ok65
  · have : n = 66 := by omega
    subst n
    exact ok66

theorem ok65to67 (n : Nat) (lo : 65 ≤ n) (hi : n ≤ 67) : Possible n (value n) := by
  by_cases h : n ≤ 66
  · exact ok65to66 n (by omega) (by omega)
  · have : n = 67 := by omega
    subst n
    exact ok67

theorem ok68to69 (n : Nat) (lo : 68 ≤ n) (hi : n ≤ 69) : Possible n (value n) := by
  by_cases h : n ≤ 68
  · have : n = 68 := by omega
    subst n
    exact ok68
  · have : n = 69 := by omega
    subst n
    exact ok69

theorem ok68to70 (n : Nat) (lo : 68 ≤ n) (hi : n ≤ 70) : Possible n (value n) := by
  by_cases h : n ≤ 69
  · exact ok68to69 n (by omega) (by omega)
  · have : n = 70 := by omega
    subst n
    exact ok70

theorem ok65to70 (n : Nat) (lo : 65 ≤ n) (hi : n ≤ 70) : Possible n (value n) := by
  by_cases h : n ≤ 67
  · exact ok65to67 n (by omega) (by omega)
  · exact ok68to70 n (by omega) (by omega)

theorem ok71to72 (n : Nat) (lo : 71 ≤ n) (hi : n ≤ 72) : Possible n (value n) := by
  by_cases h : n ≤ 71
  · have : n = 71 := by omega
    subst n
    exact ok71
  · have : n = 72 := by omega
    subst n
    exact ok72

theorem ok71to73 (n : Nat) (lo : 71 ≤ n) (hi : n ≤ 73) : Possible n (value n) := by
  by_cases h : n ≤ 72
  · exact ok71to72 n (by omega) (by omega)
  · have : n = 73 := by omega
    subst n
    exact ok73

theorem ok74to75 (n : Nat) (lo : 74 ≤ n) (hi : n ≤ 75) : Possible n (value n) := by
  by_cases h : n ≤ 74
  · have : n = 74 := by omega
    subst n
    exact ok74
  · have : n = 75 := by omega
    subst n
    exact ok75

theorem ok74to76 (n : Nat) (lo : 74 ≤ n) (hi : n ≤ 76) : Possible n (value n) := by
  by_cases h : n ≤ 75
  · exact ok74to75 n (by omega) (by omega)
  · have : n = 76 := by omega
    subst n
    exact ok76

theorem ok71to76 (n : Nat) (lo : 71 ≤ n) (hi : n ≤ 76) : Possible n (value n) := by
  by_cases h : n ≤ 73
  · exact ok71to73 n (by omega) (by omega)
  · exact ok74to76 n (by omega) (by omega)

theorem ok65to76 (n : Nat) (lo : 65 ≤ n) (hi : n ≤ 76) : Possible n (value n) := by
  by_cases h : n ≤ 70
  · exact ok65to70 n (by omega) (by omega)
  · exact ok71to76 n (by omega) (by omega)

theorem ok52to76 (n : Nat) (lo : 52 ≤ n) (hi : n ≤ 76) : Possible n (value n) := by
  by_cases h : n ≤ 64
  · exact ok52to64 n (by omega) (by omega)
  · exact ok65to76 n (by omega) (by omega)

theorem ok77to78 (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 78) : Possible n (value n) := by
  by_cases h : n ≤ 77
  · have : n = 77 := by omega
    subst n
    exact ok77
  · have : n = 78 := by omega
    subst n
    exact ok78

theorem ok77to79 (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 79) : Possible n (value n) := by
  by_cases h : n ≤ 78
  · exact ok77to78 n (by omega) (by omega)
  · have : n = 79 := by omega
    subst n
    exact ok79

theorem ok80to81 (n : Nat) (lo : 80 ≤ n) (hi : n ≤ 81) : Possible n (value n) := by
  by_cases h : n ≤ 80
  · have : n = 80 := by omega
    subst n
    exact ok80
  · have : n = 81 := by omega
    subst n
    exact ok81

theorem ok80to82 (n : Nat) (lo : 80 ≤ n) (hi : n ≤ 82) : Possible n (value n) := by
  by_cases h : n ≤ 81
  · exact ok80to81 n (by omega) (by omega)
  · have : n = 82 := by omega
    subst n
    exact ok82

theorem ok77to82 (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 82) : Possible n (value n) := by
  by_cases h : n ≤ 79
  · exact ok77to79 n (by omega) (by omega)
  · exact ok80to82 n (by omega) (by omega)

theorem ok83to84 (n : Nat) (lo : 83 ≤ n) (hi : n ≤ 84) : Possible n (value n) := by
  by_cases h : n ≤ 83
  · have : n = 83 := by omega
    subst n
    exact ok83
  · have : n = 84 := by omega
    subst n
    exact ok84

theorem ok83to85 (n : Nat) (lo : 83 ≤ n) (hi : n ≤ 85) : Possible n (value n) := by
  by_cases h : n ≤ 84
  · exact ok83to84 n (by omega) (by omega)
  · have : n = 85 := by omega
    subst n
    exact ok85

theorem ok86to87 (n : Nat) (lo : 86 ≤ n) (hi : n ≤ 87) : Possible n (value n) := by
  by_cases h : n ≤ 86
  · have : n = 86 := by omega
    subst n
    exact ok86
  · have : n = 87 := by omega
    subst n
    exact ok87

theorem ok86to88 (n : Nat) (lo : 86 ≤ n) (hi : n ≤ 88) : Possible n (value n) := by
  by_cases h : n ≤ 87
  · exact ok86to87 n (by omega) (by omega)
  · have : n = 88 := by omega
    subst n
    exact ok88

theorem ok83to88 (n : Nat) (lo : 83 ≤ n) (hi : n ≤ 88) : Possible n (value n) := by
  by_cases h : n ≤ 85
  · exact ok83to85 n (by omega) (by omega)
  · exact ok86to88 n (by omega) (by omega)

theorem ok77to88 (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 88) : Possible n (value n) := by
  by_cases h : n ≤ 82
  · exact ok77to82 n (by omega) (by omega)
  · exact ok83to88 n (by omega) (by omega)

theorem ok89to90 (n : Nat) (lo : 89 ≤ n) (hi : n ≤ 90) : Possible n (value n) := by
  by_cases h : n ≤ 89
  · have : n = 89 := by omega
    subst n
    exact ok89
  · have : n = 90 := by omega
    subst n
    exact ok90

theorem ok89to91 (n : Nat) (lo : 89 ≤ n) (hi : n ≤ 91) : Possible n (value n) := by
  by_cases h : n ≤ 90
  · exact ok89to90 n (by omega) (by omega)
  · have : n = 91 := by omega
    subst n
    exact ok91

theorem ok92to93 (n : Nat) (lo : 92 ≤ n) (hi : n ≤ 93) : Possible n (value n) := by
  by_cases h : n ≤ 92
  · have : n = 92 := by omega
    subst n
    exact ok92
  · have : n = 93 := by omega
    subst n
    exact ok93

theorem ok92to94 (n : Nat) (lo : 92 ≤ n) (hi : n ≤ 94) : Possible n (value n) := by
  by_cases h : n ≤ 93
  · exact ok92to93 n (by omega) (by omega)
  · have : n = 94 := by omega
    subst n
    exact ok94

theorem ok89to94 (n : Nat) (lo : 89 ≤ n) (hi : n ≤ 94) : Possible n (value n) := by
  by_cases h : n ≤ 91
  · exact ok89to91 n (by omega) (by omega)
  · exact ok92to94 n (by omega) (by omega)

theorem ok95to96 (n : Nat) (lo : 95 ≤ n) (hi : n ≤ 96) : Possible n (value n) := by
  by_cases h : n ≤ 95
  · have : n = 95 := by omega
    subst n
    exact ok95
  · have : n = 96 := by omega
    subst n
    exact ok96

theorem ok95to97 (n : Nat) (lo : 95 ≤ n) (hi : n ≤ 97) : Possible n (value n) := by
  by_cases h : n ≤ 96
  · exact ok95to96 n (by omega) (by omega)
  · have : n = 97 := by omega
    subst n
    exact ok97

theorem ok98to99 (n : Nat) (lo : 98 ≤ n) (hi : n ≤ 99) : Possible n (value n) := by
  by_cases h : n ≤ 98
  · have : n = 98 := by omega
    subst n
    exact ok98
  · have : n = 99 := by omega
    subst n
    exact ok99

theorem ok98to100 (n : Nat) (lo : 98 ≤ n) (hi : n ≤ 100) : Possible n (value n) := by
  by_cases h : n ≤ 99
  · exact ok98to99 n (by omega) (by omega)
  · have : n = 100 := by omega
    subst n
    exact ok100

theorem ok95to100 (n : Nat) (lo : 95 ≤ n) (hi : n ≤ 100) : Possible n (value n) := by
  by_cases h : n ≤ 97
  · exact ok95to97 n (by omega) (by omega)
  · exact ok98to100 n (by omega) (by omega)

theorem ok89to100 (n : Nat) (lo : 89 ≤ n) (hi : n ≤ 100) : Possible n (value n) := by
  by_cases h : n ≤ 94
  · exact ok89to94 n (by omega) (by omega)
  · exact ok95to100 n (by omega) (by omega)

theorem ok77to100 (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 100) : Possible n (value n) := by
  by_cases h : n ≤ 88
  · exact ok77to88 n (by omega) (by omega)
  · exact ok89to100 n (by omega) (by omega)

theorem ok52to100 (n : Nat) (lo : 52 ≤ n) (hi : n ≤ 100) : Possible n (value n) := by
  by_cases h : n ≤ 76
  · exact ok52to76 n (by omega) (by omega)
  · exact ok77to100 n (by omega) (by omega)

theorem ok2to100 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 100) : Possible n (value n) := by
  by_cases h : n ≤ 51
  · exact ok2to51 n (by omega) (by omega)
  · exact ok52to100 n (by omega) (by omega)

theorem upperBound {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 100) : Possible n (value n) :=
  ok2to100 n lo hi

#print axioms upperBound
end MO386588
