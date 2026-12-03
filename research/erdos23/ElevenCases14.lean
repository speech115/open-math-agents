import ElevenPalettes14
namespace Erdos23AdjacentNine.ElevenCases14
open TripleModel14
open FourWingPalette14 (Starts)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
private theorem e1_0g1820668 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1820668 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_0g1820638 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1820638 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_0g1804282 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1804282 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_0g1804274 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1804274 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_0g1804258 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1804258 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_0g1804230 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1804230 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_0g1673062 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1673062 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_0g1672934 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1672934 :=
  leaf ElevenPalettes14.second 35 55 (by decide +kernel)
private theorem e1_0g1640422 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1640422 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_0g1673190 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1673190 :=
  split ElevenPalettes14.second 1 3 4 (by decide) e1_0g1673062 e1_0g1672934 e1_0g1640422
private theorem e1_0g1804262 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1804262 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_0g1804258 e1_0g1804230 e1_0g1673190
private theorem e1_0g1738742 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1738742 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_0g1804278 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1804278 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_0g1804274 e1_0g1804262 e1_0g1738742
private theorem e1_0g1771518 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1771518 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_0g1804286 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1804286 :=
  split ElevenPalettes14.second 0 3 4 (by decide) e1_0g1804282 e1_0g1804278 e1_0g1771518
private theorem e1_0g1820670 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] 1820670 :=
  split ElevenPalettes14.second 0 2 6 (by decide) e1_0g1820668 e1_0g1820638 e1_0g1804286
theorem e1_0 : Good ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 257, 16] :=
  ⟨1820670,by decide +kernel,e1_0g1820670⟩
private theorem e1_1g1820668 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1820668 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_1g1820638 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1820638 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_1g1804282 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1804282 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_1g1804274 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1804274 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_1g1804258 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1804258 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_1g1804230 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1804230 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_1g1673062 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1673062 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_1g1672934 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1672934 :=
  leaf ElevenPalettes14.second 35 55 (by decide +kernel)
private theorem e1_1g1640422 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1640422 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_1g1673190 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1673190 :=
  split ElevenPalettes14.second 1 3 4 (by decide) e1_1g1673062 e1_1g1672934 e1_1g1640422
private theorem e1_1g1804262 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1804262 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_1g1804258 e1_1g1804230 e1_1g1673190
private theorem e1_1g1738742 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1738742 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_1g1804278 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1804278 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_1g1804274 e1_1g1804262 e1_1g1738742
private theorem e1_1g1771518 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1771518 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_1g1804286 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1804286 :=
  split ElevenPalettes14.second 0 3 4 (by decide) e1_1g1804282 e1_1g1804278 e1_1g1771518
private theorem e1_1g1820670 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] 1820670 :=
  split ElevenPalettes14.second 0 2 6 (by decide) e1_1g1820668 e1_1g1820638 e1_1g1804286
theorem e1_1 : Good ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 272, 1] :=
  ⟨1820670,by decide +kernel,e1_1g1820670⟩
private theorem e1_2g1820668 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1820668 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_2g1820634 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1820634 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_2g1820626 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1820626 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_2g1820614 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1820614 :=
  leaf ElevenPalettes14.second 39 14 (by decide +kernel)
private theorem e1_2g1755030 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1755030 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_2g1754070 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1754070 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_2g1738582 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1738582 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_2g1738454 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1738454 :=
  leaf ElevenPalettes14.second 88 50 (by decide +kernel)
private theorem e1_2g1705942 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1705942 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_2g1738710 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1738710 :=
  split ElevenPalettes14.second 1 3 4 (by decide) e1_2g1738582 e1_2g1738454 e1_2g1705942
private theorem e1_2g1755094 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1755094 :=
  split ElevenPalettes14.second 1 2 6 (by decide) e1_2g1755030 e1_2g1754070 e1_2g1738710
private theorem e1_2g1820630 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1820630 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_2g1820626 e1_2g1820614 e1_2g1755094
private theorem e1_2g1787866 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1787866 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_2g1787854 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1787854 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_2g1722334 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1722334 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_2g1787870 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1787870 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_2g1787866 e1_2g1787854 e1_2g1722334
private theorem e1_2g1820638 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1820638 :=
  split ElevenPalettes14.second 0 3 4 (by decide) e1_2g1820634 e1_2g1820630 e1_2g1787870
private theorem e1_2g1804282 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1804282 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_2g1804274 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1804274 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_2g1804262 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1804262 :=
  leaf ElevenPalettes14.second 88 49 (by decide +kernel)
private theorem e1_2g1738738 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1738738 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_2g1607670 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1607670 :=
  leaf ElevenPalettes14.second 88 49 (by decide +kernel)
private theorem e1_2g1738742 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1738742 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_2g1738738 e1_2g1738710 e1_2g1607670
private theorem e1_2g1804278 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1804278 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_2g1804274 e1_2g1804262 e1_2g1738742
private theorem e1_2g1771514 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1771514 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_2g1771502 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1771502 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_2g1705978 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1705978 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_2g1705950 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1705950 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_2g1574910 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1574910 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_2g1705982 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1705982 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_2g1705978 e1_2g1705950 e1_2g1574910
private theorem e1_2g1771518 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1771518 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_2g1771514 e1_2g1771502 e1_2g1705982
private theorem e1_2g1804286 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1804286 :=
  split ElevenPalettes14.second 0 3 4 (by decide) e1_2g1804282 e1_2g1804278 e1_2g1771518
private theorem e1_2g1820670 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] 1820670 :=
  split ElevenPalettes14.second 0 2 6 (by decide) e1_2g1820668 e1_2g1820638 e1_2g1804286
theorem e1_2 : Good ElevenPalettes14.second [17825792, 17825792, 69888, 65536, 4352, 273, 0] :=
  ⟨1820670,by decide +kernel,e1_2g1820670⟩
private theorem e1_3g2017276 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 2017276 :=
  leaf ElevenPalettes14.second 7 23 (by decide +kernel)
private theorem e1_3g2017246 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 2017246 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_3g2000882 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 2000882 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_3g2000866 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 2000866 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_3g2000842 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 2000842 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_3g1476458 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 1476458 :=
  leaf ElevenPalettes14.second 35 47 (by decide +kernel)
private theorem e1_3g1476330 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 1476330 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_3g1443818 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 1443818 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_3g1476586 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 1476586 :=
  split ElevenPalettes14.second 1 3 4 (by decide) e1_3g1476458 e1_3g1476330 e1_3g1443818
private theorem e1_3g2000874 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 2000874 :=
  split ElevenPalettes14.second 0 4 6 (by decide) e1_3g2000866 e1_3g2000842 e1_3g1476586
private theorem e1_3g1738746 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 1738746 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_3g2000890 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 2000890 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_3g2000882 e1_3g2000874 e1_3g1738746
private theorem e1_3g2000886 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 2000886 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_3g1968126 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 1968126 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_3g2000894 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 2000894 :=
  split ElevenPalettes14.second 0 3 4 (by decide) e1_3g2000890 e1_3g2000886 e1_3g1968126
private theorem e1_3g2017278 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] 2017278 :=
  split ElevenPalettes14.second 0 2 6 (by decide) e1_3g2017276 e1_3g2017246 e1_3g2000894
theorem e1_3 : Good ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 257, 16] :=
  ⟨2017278,by decide +kernel,e1_3g2017278⟩
private theorem e1_4g2017276 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 2017276 :=
  leaf ElevenPalettes14.second 7 23 (by decide +kernel)
private theorem e1_4g2017246 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 2017246 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_4g2000882 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 2000882 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_4g2000866 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 2000866 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_4g2000842 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 2000842 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_4g1476458 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 1476458 :=
  leaf ElevenPalettes14.second 35 47 (by decide +kernel)
private theorem e1_4g1476330 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 1476330 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_4g1443818 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 1443818 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_4g1476586 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 1476586 :=
  split ElevenPalettes14.second 1 3 4 (by decide) e1_4g1476458 e1_4g1476330 e1_4g1443818
private theorem e1_4g2000874 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 2000874 :=
  split ElevenPalettes14.second 0 4 6 (by decide) e1_4g2000866 e1_4g2000842 e1_4g1476586
private theorem e1_4g1738746 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 1738746 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_4g2000890 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 2000890 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_4g2000882 e1_4g2000874 e1_4g1738746
private theorem e1_4g2000886 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 2000886 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_4g1968126 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 1968126 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_4g2000894 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 2000894 :=
  split ElevenPalettes14.second 0 3 4 (by decide) e1_4g2000890 e1_4g2000886 e1_4g1968126
private theorem e1_4g2017278 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] 2017278 :=
  split ElevenPalettes14.second 0 2 6 (by decide) e1_4g2017276 e1_4g2017246 e1_4g2000894
theorem e1_4 : Good ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 272, 1] :=
  ⟨2017278,by decide +kernel,e1_4g2017278⟩
private theorem e1_5g2017276 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 2017276 :=
  leaf ElevenPalettes14.second 7 23 (by decide +kernel)
private theorem e1_5g2017234 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 2017234 :=
  leaf ElevenPalettes14.second 7 23 (by decide +kernel)
private theorem e1_5g2017226 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 2017226 :=
  leaf ElevenPalettes14.second 39 22 (by decide +kernel)
private theorem e1_5g1755034 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1755034 :=
  leaf ElevenPalettes14.second 7 23 (by decide +kernel)
private theorem e1_5g1754074 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1754074 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_5g1738586 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1738586 :=
  leaf ElevenPalettes14.second 88 42 (by decide +kernel)
private theorem e1_5g1738458 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1738458 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_5g1705946 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1705946 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_5g1738714 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1738714 :=
  split ElevenPalettes14.second 1 3 4 (by decide) e1_5g1738586 e1_5g1738458 e1_5g1705946
private theorem e1_5g1755098 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1755098 :=
  split ElevenPalettes14.second 1 2 6 (by decide) e1_5g1755034 e1_5g1754074 e1_5g1738714
private theorem e1_5g2017242 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 2017242 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_5g2017234 e1_5g2017226 e1_5g1755098
private theorem e1_5g2017238 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 2017238 :=
  leaf ElevenPalettes14.second 7 23 (by decide +kernel)
private theorem e1_5g1984470 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1984470 :=
  leaf ElevenPalettes14.second 7 23 (by decide +kernel)
private theorem e1_5g1984462 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1984462 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_5g1722334 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1722334 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_5g1984478 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1984478 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_5g1984470 e1_5g1984462 e1_5g1722334
private theorem e1_5g2017246 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 2017246 :=
  split ElevenPalettes14.second 0 3 4 (by decide) e1_5g2017242 e1_5g2017238 e1_5g1984478
private theorem e1_5g2000882 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 2000882 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_5g2000874 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 2000874 :=
  leaf ElevenPalettes14.second 88 41 (by decide +kernel)
private theorem e1_5g1738738 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1738738 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_5g1214458 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1214458 :=
  leaf ElevenPalettes14.second 88 41 (by decide +kernel)
private theorem e1_5g1738746 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1738746 :=
  split ElevenPalettes14.second 0 4 6 (by decide) e1_5g1738738 e1_5g1738714 e1_5g1214458
private theorem e1_5g2000890 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 2000890 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_5g2000882 e1_5g2000874 e1_5g1738746
private theorem e1_5g2000886 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 2000886 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_5g1968114 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1968114 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_5g1968106 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1968106 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_5g1705970 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1705970 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_5g1181690 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1181690 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_5g1705978 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1705978 :=
  split ElevenPalettes14.second 0 4 6 (by decide) e1_5g1705970 e1_5g1705946 e1_5g1181690
private theorem e1_5g1968122 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1968122 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_5g1968114 e1_5g1968106 e1_5g1705978
private theorem e1_5g1968086 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1968086 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_5g1968078 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1968078 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_5g1705950 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1705950 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_5g1968094 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1968094 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_5g1968086 e1_5g1968078 e1_5g1705950
private theorem e1_5g1837054 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1837054 :=
  leaf ElevenPalettes14.second 7 19 (by decide +kernel)
private theorem e1_5g1968126 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 1968126 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_5g1968122 e1_5g1968094 e1_5g1837054
private theorem e1_5g2000894 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 2000894 :=
  split ElevenPalettes14.second 0 3 4 (by decide) e1_5g2000890 e1_5g2000886 e1_5g1968126
private theorem e1_5g2017278 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] 2017278 :=
  split ElevenPalettes14.second 0 2 6 (by decide) e1_5g2017276 e1_5g2017246 e1_5g2000894
theorem e1_5 : Good ElevenPalettes14.second [17825792, 17825792, 69888, 65792, 4096, 273, 0] :=
  ⟨2017278,by decide +kernel,e1_5g2017278⟩
private theorem e1_6g2058232 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2058232 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_6g2058216 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2058216 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_6g2058188 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2058188 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_6g1927148 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1927148 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_6g2058220 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2058220 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_6g2058216 e1_6g2058188 e1_6g1927148
private theorem e1_6g1992696 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1992696 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_6g1992660 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1992660 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_6g1992652 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1992652 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_6g1730524 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1730524 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_6g1992668 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1992668 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_6g1992660 e1_6g1992652 e1_6g1730524
private theorem e1_6g1861620 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1861620 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_6g1861612 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1861612 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_6g1599484 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1599484 :=
  leaf ElevenPalettes14.second 7 7 (by decide +kernel)
private theorem e1_6g1861628 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1861628 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_6g1861620 e1_6g1861612 e1_6g1599484
private theorem e1_6g1992700 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1992700 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_6g1992696 e1_6g1992668 e1_6g1861628
private theorem e1_6g2058236 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2058236 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_6g2058232 e1_6g2058220 e1_6g1992700
private theorem e1_6g2058190 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2058190 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_6g2041838 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2041838 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_6g2058222 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2058222 :=
  split ElevenPalettes14.second 0 2 6 (by decide) e1_6g2058220 e1_6g2058190 e1_6g2041838
private theorem e1_6g2050040 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2050040 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_6g2050024 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2050024 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_6g2049996 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2049996 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_6g1918956 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1918956 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_6g2050028 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2050028 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_6g2050024 e1_6g2049996 e1_6g1918956
private theorem e1_6g1984504 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1984504 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_6g1984468 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1984468 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_6g1984460 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1984460 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_6g1722332 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1722332 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_6g1984476 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1984476 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_6g1984468 e1_6g1984460 e1_6g1722332
private theorem e1_6g1853428 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1853428 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_6g1853420 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1853420 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_6g1591292 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1591292 :=
  leaf ElevenPalettes14.second 7 7 (by decide +kernel)
private theorem e1_6g1853436 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1853436 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_6g1853428 e1_6g1853420 e1_6g1591292
private theorem e1_6g1984508 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1984508 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_6g1984504 e1_6g1984476 e1_6g1853436
private theorem e1_6g2050044 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2050044 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_6g2050040 e1_6g2050028 e1_6g1984508
private theorem e1_6g2050002 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2050002 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_6g2049994 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2049994 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_6g1787866 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1787866 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_6g2050010 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2050010 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_6g2050002 e1_6g2049994 e1_6g1787866
private theorem e1_6g2049998 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2049998 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_6g1984406 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1984406 :=
  leaf ElevenPalettes14.second 35 30 (by decide +kernel)
private theorem e1_6g1983446 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1983446 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_6g1967958 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1967958 :=
  leaf ElevenPalettes14.second 35 30 (by decide +kernel)
private theorem e1_6g1967062 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1967062 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_6g1837014 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1837014 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_6g1968086 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1968086 :=
  split ElevenPalettes14.second 1 3 6 (by decide) e1_6g1967958 e1_6g1967062 e1_6g1837014
private theorem e1_6g1984470 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1984470 :=
  split ElevenPalettes14.second 1 2 6 (by decide) e1_6g1984406 e1_6g1983446 e1_6g1968086
private theorem e1_6g1984462 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1984462 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_6g1722334 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1722334 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_6g1984478 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1984478 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_6g1984470 e1_6g1984462 e1_6g1722334
private theorem e1_6g2050014 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2050014 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_6g2050010 e1_6g2049998 e1_6g1984478
private theorem e1_6g2033650 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2033650 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_6g2033642 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2033642 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_6g1771514 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1771514 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_6g2033658 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2033658 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_6g2033650 e1_6g2033642 e1_6g1771514
private theorem e1_6g2033646 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2033646 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_6g1968114 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1968114 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_6g1968106 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1968106 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_6g1705978 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1705978 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_6g1968122 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1968122 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_6g1968114 e1_6g1968106 e1_6g1705978
private theorem e1_6g1968078 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1968078 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_6g1705950 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1705950 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_6g1968094 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1968094 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_6g1968086 e1_6g1968078 e1_6g1705950
private theorem e1_6g1837054 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1837054 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_6g1968126 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 1968126 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_6g1968122 e1_6g1968094 e1_6g1837054
private theorem e1_6g2033662 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2033662 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_6g2033658 e1_6g2033646 e1_6g1968126
private theorem e1_6g2050046 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2050046 :=
  split ElevenPalettes14.second 0 2 6 (by decide) e1_6g2050044 e1_6g2050014 e1_6g2033662
private theorem e1_6g2058238 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] 2058238 :=
  split ElevenPalettes14.second 0 2 5 (by decide) e1_6g2058236 e1_6g2058222 e1_6g2050046
theorem e1_6 : Good ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 257, 16, 0] :=
  ⟨2058238,by decide +kernel,e1_6g2058238⟩
private theorem e1_7g2058232 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2058232 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_7g2058216 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2058216 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_7g2058188 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2058188 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_7g1927148 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1927148 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_7g2058220 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2058220 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_7g2058216 e1_7g2058188 e1_7g1927148
private theorem e1_7g1992696 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1992696 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_7g1992660 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1992660 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_7g1992652 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1992652 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_7g1730524 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1730524 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_7g1992668 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1992668 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_7g1992660 e1_7g1992652 e1_7g1730524
private theorem e1_7g1861620 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1861620 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_7g1861612 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1861612 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_7g1599484 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1599484 :=
  leaf ElevenPalettes14.second 7 7 (by decide +kernel)
private theorem e1_7g1861628 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1861628 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_7g1861620 e1_7g1861612 e1_7g1599484
private theorem e1_7g1992700 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1992700 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_7g1992696 e1_7g1992668 e1_7g1861628
private theorem e1_7g2058236 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2058236 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_7g2058232 e1_7g2058220 e1_7g1992700
private theorem e1_7g2058190 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2058190 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_7g2041838 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2041838 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_7g2058222 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2058222 :=
  split ElevenPalettes14.second 0 2 6 (by decide) e1_7g2058220 e1_7g2058190 e1_7g2041838
private theorem e1_7g2050040 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2050040 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_7g2050024 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2050024 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_7g2049996 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2049996 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_7g1918956 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1918956 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_7g2050028 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2050028 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_7g2050024 e1_7g2049996 e1_7g1918956
private theorem e1_7g1984504 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1984504 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_7g1984468 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1984468 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_7g1984460 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1984460 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_7g1722332 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1722332 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_7g1984476 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1984476 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_7g1984468 e1_7g1984460 e1_7g1722332
private theorem e1_7g1853428 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1853428 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_7g1853420 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1853420 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_7g1591292 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1591292 :=
  leaf ElevenPalettes14.second 7 7 (by decide +kernel)
private theorem e1_7g1853436 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1853436 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_7g1853428 e1_7g1853420 e1_7g1591292
private theorem e1_7g1984508 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1984508 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_7g1984504 e1_7g1984476 e1_7g1853436
private theorem e1_7g2050044 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2050044 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_7g2050040 e1_7g2050028 e1_7g1984508
private theorem e1_7g2050002 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2050002 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_7g2049994 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2049994 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_7g1787866 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1787866 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_7g2050010 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2050010 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_7g2050002 e1_7g2049994 e1_7g1787866
private theorem e1_7g2049998 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2049998 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_7g1984406 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1984406 :=
  leaf ElevenPalettes14.second 35 30 (by decide +kernel)
private theorem e1_7g1983446 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1983446 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_7g1967958 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1967958 :=
  leaf ElevenPalettes14.second 35 30 (by decide +kernel)
private theorem e1_7g1967062 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1967062 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_7g1837014 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1837014 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_7g1968086 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1968086 :=
  split ElevenPalettes14.second 1 3 6 (by decide) e1_7g1967958 e1_7g1967062 e1_7g1837014
private theorem e1_7g1984470 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1984470 :=
  split ElevenPalettes14.second 1 2 6 (by decide) e1_7g1984406 e1_7g1983446 e1_7g1968086
private theorem e1_7g1984462 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1984462 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_7g1722334 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1722334 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_7g1984478 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1984478 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_7g1984470 e1_7g1984462 e1_7g1722334
private theorem e1_7g2050014 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2050014 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_7g2050010 e1_7g2049998 e1_7g1984478
private theorem e1_7g2033650 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2033650 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_7g2033642 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2033642 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_7g1771514 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1771514 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_7g2033658 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2033658 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_7g2033650 e1_7g2033642 e1_7g1771514
private theorem e1_7g2033646 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2033646 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_7g1968114 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1968114 :=
  leaf ElevenPalettes14.second 35 29 (by decide +kernel)
private theorem e1_7g1968106 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1968106 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_7g1705978 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1705978 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_7g1968122 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1968122 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_7g1968114 e1_7g1968106 e1_7g1705978
private theorem e1_7g1968078 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1968078 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_7g1705950 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1705950 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_7g1968094 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1968094 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_7g1968086 e1_7g1968078 e1_7g1705950
private theorem e1_7g1837054 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1837054 :=
  leaf ElevenPalettes14.second 28 35 (by decide +kernel)
private theorem e1_7g1968126 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 1968126 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_7g1968122 e1_7g1968094 e1_7g1837054
private theorem e1_7g2033662 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2033662 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_7g2033658 e1_7g2033646 e1_7g1968126
private theorem e1_7g2050046 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2050046 :=
  split ElevenPalettes14.second 0 2 6 (by decide) e1_7g2050044 e1_7g2050014 e1_7g2033662
private theorem e1_7g2058238 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] 2058238 :=
  split ElevenPalettes14.second 0 2 5 (by decide) e1_7g2058236 e1_7g2058222 e1_7g2050046
theorem e1_7 : Good ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 272, 1, 0] :=
  ⟨2058238,by decide +kernel,e1_7g2058238⟩
private theorem e1_8g2058232 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2058232 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2058216 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2058216 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2058124 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2058124 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2057612 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2057612 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2056652 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2056652 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_8g2041292 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041292 :=
  leaf ElevenPalettes14.second 88 50 (by decide +kernel)
private theorem e1_8g2057676 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2057676 :=
  split ElevenPalettes14.second 1 2 6 (by decide) e1_8g2057612 e1_8g2056652 e1_8g2041292
private theorem e1_8g2049932 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2049932 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2048972 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2048972 :=
  leaf ElevenPalettes14.second 35 45 (by decide +kernel)
private theorem e1_8g2033484 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033484 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2033100 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033100 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g1968076 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1968076 :=
  leaf ElevenPalettes14.second 7 47 (by decide +kernel)
private theorem e1_8g2033612 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033612 :=
  split ElevenPalettes14.second 1 3 5 (by decide) e1_8g2033484 e1_8g2033100 e1_8g1968076
private theorem e1_8g2049996 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2049996 :=
  split ElevenPalettes14.second 1 2 6 (by decide) e1_8g2049932 e1_8g2048972 e1_8g2033612
private theorem e1_8g2058188 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2058188 :=
  split ElevenPalettes14.second 1 2 5 (by decide) e1_8g2058124 e1_8g2057676 e1_8g2049996
private theorem e1_8g1927076 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1927076 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g1926628 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1926628 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g1918948 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1918948 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g1927140 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1927140 :=
  split ElevenPalettes14.second 1 2 5 (by decide) e1_8g1927076 e1_8g1926628 e1_8g1918948
private theorem e1_8g1927052 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1927052 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g1926604 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1926604 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g1918924 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1918924 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g1927116 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1927116 :=
  split ElevenPalettes14.second 1 2 5 (by decide) e1_8g1927052 e1_8g1926604 e1_8g1918924
private theorem e1_8g1402860 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1402860 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g1927148 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1927148 :=
  split ElevenPalettes14.second 0 4 6 (by decide) e1_8g1927140 e1_8g1927116 e1_8g1402860
private theorem e1_8g2058220 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2058220 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_8g2058216 e1_8g2058188 e1_8g1927148
private theorem e1_8g1992696 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1992696 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g1992596 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1992596 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g1992148 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1992148 :=
  leaf ElevenPalettes14.second 35 46 (by decide +kernel)
private theorem e1_8g1984468 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1984468 :=
  leaf ElevenPalettes14.second 35 44 (by decide +kernel)
private theorem e1_8g1992660 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1992660 :=
  split ElevenPalettes14.second 1 2 5 (by decide) e1_8g1992596 e1_8g1992148 e1_8g1984468
private theorem e1_8g1992588 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1992588 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g1992140 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1992140 :=
  leaf ElevenPalettes14.second 7 47 (by decide +kernel)
private theorem e1_8g1984460 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1984460 :=
  leaf ElevenPalettes14.second 7 47 (by decide +kernel)
private theorem e1_8g1992652 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1992652 :=
  split ElevenPalettes14.second 1 2 5 (by decide) e1_8g1992588 e1_8g1992140 e1_8g1984460
private theorem e1_8g1730524 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1730524 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g1992668 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1992668 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_8g1992660 e1_8g1992652 e1_8g1730524
private theorem e1_8g1861540 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861540 :=
  leaf ElevenPalettes14.second 7 7 (by decide +kernel)
private theorem e1_8g1861092 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861092 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g1853412 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1853412 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g1861604 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861604 :=
  split ElevenPalettes14.second 1 2 5 (by decide) e1_8g1861540 e1_8g1861092 e1_8g1853412
private theorem e1_8g1861524 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861524 :=
  leaf ElevenPalettes14.second 7 7 (by decide +kernel)
private theorem e1_8g1861076 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861076 :=
  leaf ElevenPalettes14.second 35 46 (by decide +kernel)
private theorem e1_8g1853396 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1853396 :=
  leaf ElevenPalettes14.second 28 19 (by decide +kernel)
private theorem e1_8g1861588 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861588 :=
  split ElevenPalettes14.second 1 2 5 (by decide) e1_8g1861524 e1_8g1861076 e1_8g1853396
private theorem e1_8g813044 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 813044 :=
  leaf ElevenPalettes14.second 7 7 (by decide +kernel)
private theorem e1_8g1861620 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861620 :=
  split ElevenPalettes14.second 0 5 6 (by decide) e1_8g1861604 e1_8g1861588 e1_8g813044
private theorem e1_8g1861516 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861516 :=
  leaf ElevenPalettes14.second 7 7 (by decide +kernel)
private theorem e1_8g1861068 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861068 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g1853388 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1853388 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g1861580 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861580 :=
  split ElevenPalettes14.second 1 2 5 (by decide) e1_8g1861516 e1_8g1861068 e1_8g1853388
private theorem e1_8g1337324 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1337324 :=
  leaf ElevenPalettes14.second 7 7 (by decide +kernel)
private theorem e1_8g1861612 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861612 :=
  split ElevenPalettes14.second 0 4 6 (by decide) e1_8g1861604 e1_8g1861580 e1_8g1337324
private theorem e1_8g1599484 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1599484 :=
  leaf ElevenPalettes14.second 7 7 (by decide +kernel)
private theorem e1_8g1861628 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861628 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_8g1861620 e1_8g1861612 e1_8g1599484
private theorem e1_8g1992700 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1992700 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_8g1992696 e1_8g1992668 e1_8g1861628
private theorem e1_8g2058236 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2058236 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_8g2058232 e1_8g2058220 e1_8g1992700
private theorem e1_8g2057998 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2057998 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2057486 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2057486 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2056590 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2056590 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_8g1926542 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1926542 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g2057614 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2057614 :=
  split ElevenPalettes14.second 1 3 6 (by decide) e1_8g2057486 e1_8g2056590 e1_8g1926542
private theorem e1_8g1992462 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1992462 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g1991566 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1991566 :=
  leaf ElevenPalettes14.second 88 56 (by decide +kernel)
private theorem e1_8g1861262 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861262 :=
  leaf ElevenPalettes14.second 35 30 (by decide +kernel)
private theorem e1_8g1861006 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861006 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g1599374 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1599374 :=
  leaf ElevenPalettes14.second 7 7 (by decide +kernel)
private theorem e1_8g1861518 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1861518 :=
  split ElevenPalettes14.second 1 4 5 (by decide) e1_8g1861262 e1_8g1861006 e1_8g1599374
private theorem e1_8g1992590 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1992590 :=
  split ElevenPalettes14.second 1 3 6 (by decide) e1_8g1992462 e1_8g1991566 e1_8g1861518
private theorem e1_8g2058126 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2058126 :=
  split ElevenPalettes14.second 1 3 5 (by decide) e1_8g2057998 e1_8g2057614 e1_8g1992590
private theorem e1_8g2056654 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2056654 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_8g2041166 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041166 :=
  leaf ElevenPalettes14.second 7 43 (by decide +kernel)
private theorem e1_8g2040270 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2040270 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_8g1910222 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1910222 :=
  leaf ElevenPalettes14.second 7 35 (by decide +kernel)
private theorem e1_8g2041294 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041294 :=
  split ElevenPalettes14.second 1 3 6 (by decide) e1_8g2041166 e1_8g2040270 e1_8g1910222
private theorem e1_8g2057678 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2057678 :=
  split ElevenPalettes14.second 1 2 6 (by decide) e1_8g2057614 e1_8g2056654 e1_8g2041294
private theorem e1_8g2049806 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2049806 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2049422 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2049422 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g1984398 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1984398 :=
  leaf ElevenPalettes14.second 7 47 (by decide +kernel)
private theorem e1_8g2049934 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2049934 :=
  split ElevenPalettes14.second 1 3 5 (by decide) e1_8g2049806 e1_8g2049422 e1_8g1984398
private theorem e1_8g2048846 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2048846 :=
  leaf ElevenPalettes14.second 88 52 (by decide +kernel)
private theorem e1_8g2048462 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2048462 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_8g1983438 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1983438 :=
  leaf ElevenPalettes14.second 35 44 (by decide +kernel)
private theorem e1_8g2048974 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2048974 :=
  split ElevenPalettes14.second 1 3 5 (by decide) e1_8g2048846 e1_8g2048462 e1_8g1983438
private theorem e1_8g2033230 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033230 :=
  leaf ElevenPalettes14.second 35 30 (by decide +kernel)
private theorem e1_8g2032974 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2032974 :=
  leaf ElevenPalettes14.second 7 43 (by decide +kernel)
private theorem e1_8g1771342 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1771342 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_8g2033486 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033486 :=
  split ElevenPalettes14.second 1 4 5 (by decide) e1_8g2033230 e1_8g2032974 e1_8g1771342
private theorem e1_8g2032078 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2032078 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_8g1902030 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1902030 :=
  leaf ElevenPalettes14.second 7 35 (by decide +kernel)
private theorem e1_8g2033102 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033102 :=
  split ElevenPalettes14.second 1 3 6 (by decide) e1_8g2032974 e1_8g2032078 e1_8g1902030
private theorem e1_8g1967950 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1967950 :=
  leaf ElevenPalettes14.second 7 43 (by decide +kernel)
private theorem e1_8g1967054 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1967054 :=
  leaf ElevenPalettes14.second 35 44 (by decide +kernel)
private theorem e1_8g1837006 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1837006 :=
  leaf ElevenPalettes14.second 28 19 (by decide +kernel)
private theorem e1_8g1968078 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1968078 :=
  split ElevenPalettes14.second 1 3 6 (by decide) e1_8g1967950 e1_8g1967054 e1_8g1837006
private theorem e1_8g2033614 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033614 :=
  split ElevenPalettes14.second 1 3 5 (by decide) e1_8g2033486 e1_8g2033102 e1_8g1968078
private theorem e1_8g2049998 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2049998 :=
  split ElevenPalettes14.second 1 2 6 (by decide) e1_8g2049934 e1_8g2048974 e1_8g2033614
private theorem e1_8g2058190 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2058190 :=
  split ElevenPalettes14.second 1 2 5 (by decide) e1_8g2058126 e1_8g2057678 e1_8g2049998
private theorem e1_8g2041762 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041762 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2041314 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041314 :=
  leaf ElevenPalettes14.second 7 43 (by decide +kernel)
private theorem e1_8g2033506 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033506 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_8g2033122 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033122 :=
  leaf ElevenPalettes14.second 7 43 (by decide +kernel)
private theorem e1_8g1968098 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1968098 :=
  leaf ElevenPalettes14.second 7 43 (by decide +kernel)
private theorem e1_8g2033634 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033634 :=
  split ElevenPalettes14.second 1 3 5 (by decide) e1_8g2033506 e1_8g2033122 e1_8g1968098
private theorem e1_8g2041826 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041826 :=
  split ElevenPalettes14.second 1 2 5 (by decide) e1_8g2041762 e1_8g2041314 e1_8g2033634
private theorem e1_8g2041738 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041738 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2041290 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041290 :=
  leaf ElevenPalettes14.second 7 43 (by decide +kernel)
private theorem e1_8g2033482 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033482 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_8g2033098 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033098 :=
  leaf ElevenPalettes14.second 7 43 (by decide +kernel)
private theorem e1_8g1968074 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1968074 :=
  leaf ElevenPalettes14.second 7 43 (by decide +kernel)
private theorem e1_8g2033610 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033610 :=
  split ElevenPalettes14.second 1 3 5 (by decide) e1_8g2033482 e1_8g2033098 e1_8g1968074
private theorem e1_8g2041802 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041802 :=
  split ElevenPalettes14.second 1 2 5 (by decide) e1_8g2041738 e1_8g2041290 e1_8g2033610
private theorem e1_8g1517546 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1517546 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2041834 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041834 :=
  split ElevenPalettes14.second 0 4 6 (by decide) e1_8g2041826 e1_8g2041802 e1_8g1517546
private theorem e1_8g2041614 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041614 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2041102 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041102 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2040206 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2040206 :=
  leaf ElevenPalettes14.second 35 28 (by decide +kernel)
private theorem e1_8g1910158 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1910158 :=
  leaf ElevenPalettes14.second 7 35 (by decide +kernel)
private theorem e1_8g2041230 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041230 :=
  split ElevenPalettes14.second 1 3 6 (by decide) e1_8g2041102 e1_8g2040206 e1_8g1910158
private theorem e1_8g1976206 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1976206 :=
  leaf ElevenPalettes14.second 88 56 (by decide +kernel)
private theorem e1_8g2041742 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041742 :=
  split ElevenPalettes14.second 1 3 5 (by decide) e1_8g2041614 e1_8g2041230 e1_8g1976206
private theorem e1_8g2041806 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041806 :=
  split ElevenPalettes14.second 1 2 5 (by decide) e1_8g2041742 e1_8g2041294 e1_8g2033614
private theorem e1_8g1910758 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1910758 :=
  leaf ElevenPalettes14.second 28 51 (by decide +kernel)
private theorem e1_8g1910670 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1910670 :=
  leaf ElevenPalettes14.second 88 48 (by decide +kernel)
private theorem e1_8g1902414 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1902414 :=
  leaf ElevenPalettes14.second 88 48 (by decide +kernel)
private theorem e1_8g1902542 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1902542 :=
  split ElevenPalettes14.second 1 3 5 (by decide) e1_8g1902414 e1_8g1902030 e1_8g1837006
private theorem e1_8g1910734 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1910734 :=
  split ElevenPalettes14.second 1 2 5 (by decide) e1_8g1910670 e1_8g1910222 e1_8g1902542
private theorem e1_8g1386478 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1386478 :=
  leaf ElevenPalettes14.second 7 35 (by decide +kernel)
private theorem e1_8g1910766 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1910766 :=
  split ElevenPalettes14.second 0 4 6 (by decide) e1_8g1910758 e1_8g1910734 e1_8g1386478
private theorem e1_8g2041838 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2041838 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_8g2041834 e1_8g2041806 e1_8g1910766
private theorem e1_8g2058222 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2058222 :=
  split ElevenPalettes14.second 0 2 6 (by decide) e1_8g2058220 e1_8g2058190 e1_8g2041838
private theorem e1_8g2050040 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2050040 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2050024 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2050024 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g1918956 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1918956 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g2050028 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2050028 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_8g2050024 e1_8g2049996 e1_8g1918956
private theorem e1_8g1984504 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1984504 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g1722332 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1722332 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g1984476 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1984476 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_8g1984468 e1_8g1984460 e1_8g1722332
private theorem e1_8g1853428 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1853428 :=
  leaf ElevenPalettes14.second 28 19 (by decide +kernel)
private theorem e1_8g1853420 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1853420 :=
  leaf ElevenPalettes14.second 7 39 (by decide +kernel)
private theorem e1_8g1591292 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1591292 :=
  leaf ElevenPalettes14.second 7 7 (by decide +kernel)
private theorem e1_8g1853436 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1853436 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_8g1853428 e1_8g1853420 e1_8g1591292
private theorem e1_8g1984508 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1984508 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_8g1984504 e1_8g1984476 e1_8g1853436
private theorem e1_8g2050044 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2050044 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_8g2050040 e1_8g2050028 e1_8g1984508
private theorem e1_8g2049938 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2049938 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2048978 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2048978 :=
  leaf ElevenPalettes14.second 35 44 (by decide +kernel)
private theorem e1_8g2033490 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033490 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_8g2033106 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033106 :=
  leaf ElevenPalettes14.second 35 46 (by decide +kernel)
private theorem e1_8g1968082 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1968082 :=
  leaf ElevenPalettes14.second 28 19 (by decide +kernel)
private theorem e1_8g2033618 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033618 :=
  split ElevenPalettes14.second 1 3 5 (by decide) e1_8g2033490 e1_8g2033106 e1_8g1968082
private theorem e1_8g2050002 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2050002 :=
  split ElevenPalettes14.second 1 2 6 (by decide) e1_8g2049938 e1_8g2048978 e1_8g2033618
private theorem e1_8g2049930 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2049930 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2048970 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2048970 :=
  leaf ElevenPalettes14.second 35 45 (by decide +kernel)
private theorem e1_8g2049994 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2049994 :=
  split ElevenPalettes14.second 1 2 6 (by decide) e1_8g2049930 e1_8g2048970 e1_8g2033610
private theorem e1_8g1787866 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1787866 :=
  leaf ElevenPalettes14.second 7 15 (by decide +kernel)
private theorem e1_8g2050010 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2050010 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_8g2050002 e1_8g2049994 e1_8g1787866
private theorem e1_8g1984470 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1984470 :=
  leaf ElevenPalettes14.second 35 44 (by decide +kernel)
private theorem e1_8g1984462 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1984462 :=
  split ElevenPalettes14.second 1 2 6 (by decide) e1_8g1984398 e1_8g1983438 e1_8g1968078
private theorem e1_8g1722334 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1722334 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_8g1984478 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1984478 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_8g1984470 e1_8g1984462 e1_8g1722334
private theorem e1_8g2050014 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2050014 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_8g2050010 e1_8g2049998 e1_8g1984478
private theorem e1_8g985074 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 985074 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_8g2033650 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033650 :=
  split ElevenPalettes14.second 0 5 6 (by decide) e1_8g2033634 e1_8g2033618 e1_8g985074
private theorem e1_8g1509354 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1509354 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_8g2033642 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033642 :=
  split ElevenPalettes14.second 0 4 6 (by decide) e1_8g2033634 e1_8g2033610 e1_8g1509354
private theorem e1_8g1771514 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1771514 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_8g2033658 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033658 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_8g2033650 e1_8g2033642 e1_8g1771514
private theorem e1_8g1902566 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1902566 :=
  leaf ElevenPalettes14.second 28 19 (by decide +kernel)
private theorem e1_8g1378286 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1378286 :=
  leaf ElevenPalettes14.second 7 35 (by decide +kernel)
private theorem e1_8g1902574 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1902574 :=
  split ElevenPalettes14.second 0 4 6 (by decide) e1_8g1902566 e1_8g1902542 e1_8g1378286
private theorem e1_8g2033646 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033646 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_8g2033642 e1_8g2033614 e1_8g1902574
private theorem e1_8g1968114 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1968114 :=
  leaf ElevenPalettes14.second 28 19 (by decide +kernel)
private theorem e1_8g1968106 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1968106 :=
  leaf ElevenPalettes14.second 7 43 (by decide +kernel)
private theorem e1_8g1705978 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1705978 :=
  leaf ElevenPalettes14.second 7 11 (by decide +kernel)
private theorem e1_8g1968122 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1968122 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_8g1968114 e1_8g1968106 e1_8g1705978
private theorem e1_8g1968086 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1968086 :=
  leaf ElevenPalettes14.second 28 19 (by decide +kernel)
private theorem e1_8g1705950 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1705950 :=
  leaf ElevenPalettes14.second 35 60 (by decide +kernel)
private theorem e1_8g1968094 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1968094 :=
  split ElevenPalettes14.second 0 4 5 (by decide) e1_8g1968086 e1_8g1968078 e1_8g1705950
private theorem e1_8g1837054 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1837054 :=
  leaf ElevenPalettes14.second 28 19 (by decide +kernel)
private theorem e1_8g1968126 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 1968126 :=
  split ElevenPalettes14.second 0 3 6 (by decide) e1_8g1968122 e1_8g1968094 e1_8g1837054
private theorem e1_8g2033662 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2033662 :=
  split ElevenPalettes14.second 0 3 5 (by decide) e1_8g2033658 e1_8g2033646 e1_8g1968126
private theorem e1_8g2050046 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2050046 :=
  split ElevenPalettes14.second 0 2 6 (by decide) e1_8g2050044 e1_8g2050014 e1_8g2033662
private theorem e1_8g2058238 : Certified ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] 2058238 :=
  split ElevenPalettes14.second 0 2 5 (by decide) e1_8g2058236 e1_8g2058222 e1_8g2050046
theorem e1_8 : Good ElevenPalettes14.second [17825792, 17825792, 69888, 69888, 273, 0, 0] :=
  ⟨2058238,by decide +kernel,e1_8g2058238⟩
#print axioms e1_8
end Erdos23AdjacentNine.ElevenCases14
