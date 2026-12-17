/- El núcleo calcula subárboles separados para limitar la memoria. -/
import FiltroTres
namespace FiltroTres
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem unir {d n r x y u v : Nat}
    (s : siempre n r=false) (t : nunca n r=true)
    (a : verificar d (n+1) r=some (x,y)) (b : verificar d (n+1) (r+2^n)=some (u,v)) :
    verificar (d+1) n r=some (x+u,y+v) := by
  rw [verificar,s,t,a,b]
  rfl

private theorem v2_0 : verificar 18 2 0=some (0,0) := by decide +kernel
private theorem v5_2 : verificar 15 5 2=some (0,0) := by decide +kernel
private theorem v5_18 : verificar 15 5 18=some (0,0) := by decide +kernel
private theorem v7_10 : verificar 13 7 10=some (0,0) := by decide +kernel
private theorem v7_74 : verificar 13 7 74=some (0,0) := by decide +kernel
private theorem v9_42 : verificar 11 9 42=some (0,0) := by decide +kernel
private theorem v9_298 : verificar 11 9 298=some (0,0) := by decide +kernel
private theorem v11_170 : verificar 9 11 170=some (0,0) := by decide +kernel
private theorem v11_1194 : verificar 9 11 1194=some (0,0) := by decide +kernel
private theorem v11_682 : verificar 9 11 682=some (140,0) := by decide +kernel
private theorem v11_1706 : verificar 9 11 1706=some (0,0) := by decide +kernel
private theorem v10_426 : verificar 10 10 426=some (0,0) := by decide +kernel
private theorem v10_938 : verificar 10 10 938=some (0,0) := by decide +kernel
private theorem v8_106 : verificar 12 8 106=some (0,0) := by decide +kernel
private theorem v8_234 : verificar 12 8 234=some (0,0) := by decide +kernel
private theorem v6_26 : verificar 14 6 26=some (0,0) := by decide +kernel
private theorem v6_58 : verificar 14 6 58=some (0,0) := by decide +kernel
private theorem v4_6 : verificar 16 4 6=some (0,0) := by decide +kernel
private theorem v6_14 : verificar 14 6 14=some (0,0) := by decide +kernel
private theorem v6_46 : verificar 14 6 46=some (0,0) := by decide +kernel
private theorem v7_30 : verificar 13 7 30=some (0,0) := by decide +kernel
private theorem v7_94 : verificar 13 7 94=some (0,0) := by decide +kernel
private theorem v8_62 : verificar 12 8 62=some (0,0) := by decide +kernel
private theorem v8_190 : verificar 12 8 190=some (0,0) := by decide +kernel
private theorem v9_126 : verificar 11 9 126=some (0,0) := by decide +kernel
private theorem v9_382 : verificar 11 9 382=some (0,0) := by decide +kernel
private theorem v10_254 : verificar 10 10 254=some (0,0) := by decide +kernel
private theorem v10_766 : verificar 10 10 766=some (0,0) := by decide +kernel
private theorem v11_510 : verificar 9 11 510=some (0,0) := by decide +kernel
private theorem v11_1534 : verificar 9 11 1534=some (0,0) := by decide +kernel
private theorem v11_1022 : verificar 9 11 1022=some (0,0) := by decide +kernel
private theorem v11_2046 : verificar 9 11 2046=some (0,5) := by decide +kernel
private theorem v4_1 : verificar 16 4 1=some (0,0) := by decide +kernel
private theorem v4_9 : verificar 16 4 9=some (0,0) := by decide +kernel
private theorem v6_5 : verificar 14 6 5=some (0,0) := by decide +kernel
private theorem v6_37 : verificar 14 6 37=some (0,0) := by decide +kernel
private theorem v8_21 : verificar 12 8 21=some (0,0) := by decide +kernel
private theorem v8_149 : verificar 12 8 149=some (0,0) := by decide +kernel
private theorem v11_85 : verificar 9 11 85=some (339,0) := by decide +kernel
private theorem v11_1109 : verificar 9 11 1109=some (464,0) := by decide +kernel
private theorem v10_597 : verificar 10 10 597=some (0,0) := by decide +kernel
private theorem v11_341 : verificar 9 11 341=some (465,0) := by decide +kernel
private theorem v11_1365 : verificar 9 11 1365=some (502,0) := by decide +kernel
private theorem v11_853 : verificar 9 11 853=some (355,0) := by decide +kernel
private theorem v11_1877 : verificar 9 11 1877=some (457,0) := by decide +kernel
private theorem v9_213 : verificar 11 9 213=some (0,0) := by decide +kernel
private theorem v11_469 : verificar 9 11 469=some (137,0) := by decide +kernel
private theorem v11_1493 : verificar 9 11 1493=some (349,0) := by decide +kernel
private theorem v11_981 : verificar 9 11 981=some (354,0) := by decide +kernel
private theorem v11_2005 : verificar 9 11 2005=some (472,0) := by decide +kernel
private theorem v7_53 : verificar 13 7 53=some (0,0) := by decide +kernel
private theorem v7_117 : verificar 13 7 117=some (0,0) := by decide +kernel
private theorem v5_13 : verificar 15 5 13=some (0,0) := by decide +kernel
private theorem v5_29 : verificar 15 5 29=some (0,0) := by decide +kernel
private theorem v3_3 : verificar 17 3 3=some (0,0) := by decide +kernel
private theorem v5_7 : verificar 15 5 7=some (0,0) := by decide +kernel
private theorem v9_23 : verificar 11 9 23=some (0,0) := by decide +kernel
private theorem v9_279 : verificar 11 9 279=some (0,0) := by decide +kernel
private theorem v11_151 : verificar 9 11 151=some (20,0) := by decide +kernel
private theorem v11_1175 : verificar 9 11 1175=some (0,0) := by decide +kernel
private theorem v11_663 : verificar 9 11 663=some (0,0) := by decide +kernel
private theorem v11_1687 : verificar 9 11 1687=some (0,0) := by decide +kernel
private theorem v10_407 : verificar 10 10 407=some (0,0) := by decide +kernel
private theorem v10_919 : verificar 10 10 919=some (0,0) := by decide +kernel
private theorem v8_87 : verificar 12 8 87=some (0,0) := by decide +kernel
private theorem v8_215 : verificar 12 8 215=some (0,0) := by decide +kernel
private theorem v7_55 : verificar 13 7 55=some (0,0) := by decide +kernel
private theorem v7_119 : verificar 13 7 119=some (0,0) := by decide +kernel
private theorem v7_15 : verificar 13 7 15=some (0,0) := by decide +kernel
private theorem v7_79 : verificar 13 7 79=some (0,0) := by decide +kernel
private theorem v10_47 : verificar 10 10 47=some (0,0) := by decide +kernel
private theorem v10_559 : verificar 10 10 559=some (0,0) := by decide +kernel
private theorem v11_303 : verificar 9 11 303=some (371,0) := by decide +kernel
private theorem v11_1327 : verificar 9 11 1327=some (222,0) := by decide +kernel
private theorem v11_815 : verificar 9 11 815=some (0,0) := by decide +kernel
private theorem v11_1839 : verificar 9 11 1839=some (355,0) := by decide +kernel
private theorem v9_175 : verificar 11 9 175=some (0,0) := by decide +kernel
private theorem v9_431 : verificar 11 9 431=some (0,0) := by decide +kernel
private theorem v8_111 : verificar 12 8 111=some (0,0) := by decide +kernel
private theorem v8_239 : verificar 12 8 239=some (0,0) := by decide +kernel
private theorem v6_31 : verificar 14 6 31=some (0,0) := by decide +kernel
private theorem v8_63 : verificar 12 8 63=some (0,0) := by decide +kernel
private theorem v11_191 : verificar 9 11 191=some (0,0) := by decide +kernel
private theorem v11_1215 : verificar 9 11 1215=some (0,0) := by decide +kernel
private theorem v11_703 : verificar 9 11 703=some (0,0) := by decide +kernel
private theorem v11_1727 : verificar 9 11 1727=some (5,0) := by decide +kernel
private theorem v10_447 : verificar 10 10 447=some (0,0) := by decide +kernel
private theorem v10_959 : verificar 10 10 959=some (0,0) := by decide +kernel
private theorem v10_127 : verificar 10 10 127=some (0,0) := by decide +kernel
private theorem v10_639 : verificar 10 10 639=some (0,0) := by decide +kernel
private theorem v11_383 : verificar 9 11 383=some (0,0) := by decide +kernel
private theorem v11_1407 : verificar 9 11 1407=some (140,0) := by decide +kernel
private theorem v11_895 : verificar 9 11 895=some (0,0) := by decide +kernel
private theorem v11_1919 : verificar 9 11 1919=some (0,0) := by decide +kernel
private theorem v9_255 : verificar 11 9 255=some (0,0) := by decide +kernel
private theorem v11_511 : verificar 9 11 511=some (18,0) := by decide +kernel
private theorem v11_1535 : verificar 9 11 1535=some (2,0) := by decide +kernel
private theorem v11_1023 : verificar 9 11 1023=some (20,0) := by decide +kernel
private theorem v11_2047 : verificar 9 11 2047=some (35,0) := by decide +kernel

theorem tabla : verificar 20 0 0=some (5222,5) :=
  (unir (n:=0) (r:=0) (d:=19) (by decide +kernel) (by decide +kernel)
    (unir (n:=1) (r:=0) (d:=18) (by decide +kernel) (by decide +kernel)
      v2_0
      (unir (n:=2) (r:=2) (d:=17) (by decide +kernel) (by decide +kernel)
        (unir (n:=3) (r:=2) (d:=16) (by decide +kernel) (by decide +kernel)
          (unir (n:=4) (r:=2) (d:=15) (by decide +kernel) (by decide +kernel)
            v5_2
            v5_18)
          (unir (n:=4) (r:=10) (d:=15) (by decide +kernel) (by decide +kernel)
            (unir (n:=5) (r:=10) (d:=14) (by decide +kernel) (by decide +kernel)
              (unir (n:=6) (r:=10) (d:=13) (by decide +kernel) (by decide +kernel)
                v7_10
                v7_74)
              (unir (n:=6) (r:=42) (d:=13) (by decide +kernel) (by decide +kernel)
                (unir (n:=7) (r:=42) (d:=12) (by decide +kernel) (by decide +kernel)
                  (unir (n:=8) (r:=42) (d:=11) (by decide +kernel) (by decide +kernel)
                    v9_42
                    v9_298)
                  (unir (n:=8) (r:=170) (d:=11) (by decide +kernel) (by decide +kernel)
                    (unir (n:=9) (r:=170) (d:=10) (by decide +kernel) (by decide +kernel)
                      (unir (n:=10) (r:=170) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_170
                        v11_1194)
                      (unir (n:=10) (r:=682) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_682
                        v11_1706))
                    (unir (n:=9) (r:=426) (d:=10) (by decide +kernel) (by decide +kernel)
                      v10_426
                      v10_938)))
                (unir (n:=7) (r:=106) (d:=12) (by decide +kernel) (by decide +kernel)
                  v8_106
                  v8_234)))
            (unir (n:=5) (r:=26) (d:=14) (by decide +kernel) (by decide +kernel)
              v6_26
              v6_58)))
        (unir (n:=3) (r:=6) (d:=16) (by decide +kernel) (by decide +kernel)
          v4_6
          (unir (n:=4) (r:=14) (d:=15) (by decide +kernel) (by decide +kernel)
            (unir (n:=5) (r:=14) (d:=14) (by decide +kernel) (by decide +kernel)
              v6_14
              v6_46)
            (unir (n:=5) (r:=30) (d:=14) (by decide +kernel) (by decide +kernel)
              (unir (n:=6) (r:=30) (d:=13) (by decide +kernel) (by decide +kernel)
                v7_30
                v7_94)
              (unir (n:=6) (r:=62) (d:=13) (by decide +kernel) (by decide +kernel)
                (unir (n:=7) (r:=62) (d:=12) (by decide +kernel) (by decide +kernel)
                  v8_62
                  v8_190)
                (unir (n:=7) (r:=126) (d:=12) (by decide +kernel) (by decide +kernel)
                  (unir (n:=8) (r:=126) (d:=11) (by decide +kernel) (by decide +kernel)
                    v9_126
                    v9_382)
                  (unir (n:=8) (r:=254) (d:=11) (by decide +kernel) (by decide +kernel)
                    (unir (n:=9) (r:=254) (d:=10) (by decide +kernel) (by decide +kernel)
                      v10_254
                      v10_766)
                    (unir (n:=9) (r:=510) (d:=10) (by decide +kernel) (by decide +kernel)
                      (unir (n:=10) (r:=510) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_510
                        v11_1534)
                      (unir (n:=10) (r:=1022) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_1022
                        v11_2046))))))))))
    (unir (n:=1) (r:=1) (d:=18) (by decide +kernel) (by decide +kernel)
      (unir (n:=2) (r:=1) (d:=17) (by decide +kernel) (by decide +kernel)
        (unir (n:=3) (r:=1) (d:=16) (by decide +kernel) (by decide +kernel)
          v4_1
          v4_9)
        (unir (n:=3) (r:=5) (d:=16) (by decide +kernel) (by decide +kernel)
          (unir (n:=4) (r:=5) (d:=15) (by decide +kernel) (by decide +kernel)
            (unir (n:=5) (r:=5) (d:=14) (by decide +kernel) (by decide +kernel)
              v6_5
              v6_37)
            (unir (n:=5) (r:=21) (d:=14) (by decide +kernel) (by decide +kernel)
              (unir (n:=6) (r:=21) (d:=13) (by decide +kernel) (by decide +kernel)
                (unir (n:=7) (r:=21) (d:=12) (by decide +kernel) (by decide +kernel)
                  v8_21
                  v8_149)
                (unir (n:=7) (r:=85) (d:=12) (by decide +kernel) (by decide +kernel)
                  (unir (n:=8) (r:=85) (d:=11) (by decide +kernel) (by decide +kernel)
                    (unir (n:=9) (r:=85) (d:=10) (by decide +kernel) (by decide +kernel)
                      (unir (n:=10) (r:=85) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_85
                        v11_1109)
                      v10_597)
                    (unir (n:=9) (r:=341) (d:=10) (by decide +kernel) (by decide +kernel)
                      (unir (n:=10) (r:=341) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_341
                        v11_1365)
                      (unir (n:=10) (r:=853) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_853
                        v11_1877)))
                  (unir (n:=8) (r:=213) (d:=11) (by decide +kernel) (by decide +kernel)
                    v9_213
                    (unir (n:=9) (r:=469) (d:=10) (by decide +kernel) (by decide +kernel)
                      (unir (n:=10) (r:=469) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_469
                        v11_1493)
                      (unir (n:=10) (r:=981) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_981
                        v11_2005)))))
              (unir (n:=6) (r:=53) (d:=13) (by decide +kernel) (by decide +kernel)
                v7_53
                v7_117)))
          (unir (n:=4) (r:=13) (d:=15) (by decide +kernel) (by decide +kernel)
            v5_13
            v5_29)))
      (unir (n:=2) (r:=3) (d:=17) (by decide +kernel) (by decide +kernel)
        v3_3
        (unir (n:=3) (r:=7) (d:=16) (by decide +kernel) (by decide +kernel)
          (unir (n:=4) (r:=7) (d:=15) (by decide +kernel) (by decide +kernel)
            v5_7
            (unir (n:=5) (r:=23) (d:=14) (by decide +kernel) (by decide +kernel)
              (unir (n:=6) (r:=23) (d:=13) (by decide +kernel) (by decide +kernel)
                (unir (n:=7) (r:=23) (d:=12) (by decide +kernel) (by decide +kernel)
                  (unir (n:=8) (r:=23) (d:=11) (by decide +kernel) (by decide +kernel)
                    v9_23
                    v9_279)
                  (unir (n:=8) (r:=151) (d:=11) (by decide +kernel) (by decide +kernel)
                    (unir (n:=9) (r:=151) (d:=10) (by decide +kernel) (by decide +kernel)
                      (unir (n:=10) (r:=151) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_151
                        v11_1175)
                      (unir (n:=10) (r:=663) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_663
                        v11_1687))
                    (unir (n:=9) (r:=407) (d:=10) (by decide +kernel) (by decide +kernel)
                      v10_407
                      v10_919)))
                (unir (n:=7) (r:=87) (d:=12) (by decide +kernel) (by decide +kernel)
                  v8_87
                  v8_215))
              (unir (n:=6) (r:=55) (d:=13) (by decide +kernel) (by decide +kernel)
                v7_55
                v7_119)))
          (unir (n:=4) (r:=15) (d:=15) (by decide +kernel) (by decide +kernel)
            (unir (n:=5) (r:=15) (d:=14) (by decide +kernel) (by decide +kernel)
              (unir (n:=6) (r:=15) (d:=13) (by decide +kernel) (by decide +kernel)
                v7_15
                v7_79)
              (unir (n:=6) (r:=47) (d:=13) (by decide +kernel) (by decide +kernel)
                (unir (n:=7) (r:=47) (d:=12) (by decide +kernel) (by decide +kernel)
                  (unir (n:=8) (r:=47) (d:=11) (by decide +kernel) (by decide +kernel)
                    (unir (n:=9) (r:=47) (d:=10) (by decide +kernel) (by decide +kernel)
                      v10_47
                      v10_559)
                    (unir (n:=9) (r:=303) (d:=10) (by decide +kernel) (by decide +kernel)
                      (unir (n:=10) (r:=303) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_303
                        v11_1327)
                      (unir (n:=10) (r:=815) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_815
                        v11_1839)))
                  (unir (n:=8) (r:=175) (d:=11) (by decide +kernel) (by decide +kernel)
                    v9_175
                    v9_431))
                (unir (n:=7) (r:=111) (d:=12) (by decide +kernel) (by decide +kernel)
                  v8_111
                  v8_239)))
            (unir (n:=5) (r:=31) (d:=14) (by decide +kernel) (by decide +kernel)
              v6_31
              (unir (n:=6) (r:=63) (d:=13) (by decide +kernel) (by decide +kernel)
                (unir (n:=7) (r:=63) (d:=12) (by decide +kernel) (by decide +kernel)
                  v8_63
                  (unir (n:=8) (r:=191) (d:=11) (by decide +kernel) (by decide +kernel)
                    (unir (n:=9) (r:=191) (d:=10) (by decide +kernel) (by decide +kernel)
                      (unir (n:=10) (r:=191) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_191
                        v11_1215)
                      (unir (n:=10) (r:=703) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_703
                        v11_1727))
                    (unir (n:=9) (r:=447) (d:=10) (by decide +kernel) (by decide +kernel)
                      v10_447
                      v10_959)))
                (unir (n:=7) (r:=127) (d:=12) (by decide +kernel) (by decide +kernel)
                  (unir (n:=8) (r:=127) (d:=11) (by decide +kernel) (by decide +kernel)
                    (unir (n:=9) (r:=127) (d:=10) (by decide +kernel) (by decide +kernel)
                      v10_127
                      v10_639)
                    (unir (n:=9) (r:=383) (d:=10) (by decide +kernel) (by decide +kernel)
                      (unir (n:=10) (r:=383) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_383
                        v11_1407)
                      (unir (n:=10) (r:=895) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_895
                        v11_1919)))
                  (unir (n:=8) (r:=255) (d:=11) (by decide +kernel) (by decide +kernel)
                    v9_255
                    (unir (n:=9) (r:=511) (d:=10) (by decide +kernel) (by decide +kernel)
                      (unir (n:=10) (r:=511) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_511
                        v11_1535)
                      (unir (n:=10) (r:=1023) (d:=9) (by decide +kernel) (by decide +kernel)
                        v11_1023
                        v11_2047)))))))))))

#print axioms tabla
end FiltroTres
