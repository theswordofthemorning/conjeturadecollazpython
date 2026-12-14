/- Generado con certificar_cajas.py. Cada tabla se verifica en el núcleo. -/
import Cajas
namespace Cajas

set_option maxHeartbeats 4000000

private def t_fusion_seis : Tabla :=
  (.nodo 5 671
  (.nodo 4 295
    (.nodo 3 43
      (.nodo 2 5 (.nodo 1 1 .fin .fin) (.nodo 3 19 .fin .fin))
      (.nodo 4 70 (.nodo 4 65 .fin .fin) (.nodo 4 113 .fin .fin)))
    (.nodo 5 376
      (.nodo 5 221 (.nodo 5 211 .fin .fin) (.nodo 5 307 .fin .fin))
      (.nodo 5 457 (.nodo 5 443 .fin .fin) (.nodo 5 571 .fin .fin))))
  (.nodo 6 995
    (.nodo 6 686
      (.nodo 6 665 (.nodo 5 923 .fin .fin) (.nodo 6 685 .fin .fin))
      (.nodo 6 814 (.nodo 6 700 .fin .fin) (.nodo 6 857 .fin .fin)))
    (.nodo 6 1385
      (.nodo 6 1157 (.nodo 6 1129 .fin .fin) (.nodo 6 1166 .fin .fin))
      (.nodo 6 2089 (.nodo 6 1585 .fin .fin) .fin))))

theorem fusion_seis : sinFusion ⟨6,0⟩ := by
  apply niegaFusion (t := t_fusion_seis) <;> decide +kernel

#print axioms fusion_seis

private def t_fusion_siete_i_i : Tabla :=
  (.nodo 5 19099
  (.nodo 5 1327
    (.nodo 4 22375
      (.nodo 4 113
        (.nodo 3 43
          (.nodo 2 5 (.nodo 1 1 .fin .fin) (.nodo 3 19 .fin .fin))
          (.nodo 4 70 (.nodo 4 65 .fin .fin) .fin))
        (.nodo 4 10207 (.nodo 4 7615 (.nodo 4 295 .fin .fin) .fin) (.nodo 4 18271 (.nodo 4 13663 .fin .fin) .fin)))
      (.nodo 5 376
        (.nodo 5 211 (.nodo 4 29887 (.nodo 4 24415 .fin .fin) .fin) (.nodo 5 307 (.nodo 5 221 .fin .fin) .fin))
        (.nodo 5 571 (.nodo 5 457 (.nodo 5 443 .fin .fin) .fin) (.nodo 5 923 (.nodo 5 671 .fin .fin) .fin))))
    (.nodo 5 10747
      (.nodo 5 7696
        (.nodo 5 2251 (.nodo 5 1931 (.nodo 5 1567 .fin .fin) .fin) (.nodo 5 4379 (.nodo 5 3163 .fin .fin) .fin))
        (.nodo 5 10288 (.nodo 5 7939 (.nodo 5 7777 .fin .fin) .fin) (.nodo 5 10531 (.nodo 5 10423 .fin .fin) .fin)))
      (.nodo 5 14491
        (.nodo 5 13879 (.nodo 5 13744 (.nodo 5 11423 .fin .fin) .fin) (.nodo 5 14203 (.nodo 5 14059 .fin .fin) .fin))
        (.nodo 5 18487 (.nodo 5 18352 (.nodo 5 15311 .fin .fin) .fin) (.nodo 5 18907 (.nodo 5 18667 .fin .fin) .fin)))))
  (.nodo 6 685
    (.nodo 5 27407
      (.nodo 5 23167
        (.nodo 5 22456 (.nodo 5 20495 (.nodo 5 19483 .fin .fin) .fin) (.nodo 5 22807 (.nodo 5 22537 .fin .fin) .fin))
        (.nodo 5 24811 (.nodo 5 24631 (.nodo 5 24496 .fin .fin) .fin) (.nodo 5 25627 (.nodo 5 25051 .fin .fin) .fin)))
      (.nodo 5 33563
        (.nodo 5 30211 (.nodo 5 30103 (.nodo 5 29968 .fin .fin) .fin) (.nodo 5 31051 (.nodo 5 30571 .fin .fin) .fin))
        (.nodo 5 44831 (.nodo 5 36623 (.nodo 5 34331 .fin .fin) .fin) (.nodo 6 665 (.nodo 5 48911 .fin .fin) .fin))))
    (.nodo 6 1571
      (.nodo 6 1129
        (.nodo 6 814 (.nodo 6 700 (.nodo 6 686 .fin .fin) .fin) (.nodo 6 995 (.nodo 6 857 .fin .fin) .fin))
        (.nodo 6 1385 (.nodo 6 1166 (.nodo 6 1157 .fin .fin) .fin) (.nodo 6 1570 (.nodo 6 1399 .fin .fin) .fin)))
      (.nodo 6 2089
        (.nodo 6 1813 (.nodo 6 1810 (.nodo 6 1585 .fin .fin) .fin) (.nodo 6 2053 (.nodo 6 1991 .fin .fin) .fin))
        (.nodo 6 2494 (.nodo 6 2351 (.nodo 6 2174 .fin .fin) .fin) (.nodo 6 2599 (.nodo 6 2579 .fin .fin) .fin))))))

private def t_fusion_siete_i_d : Tabla :=
  (.nodo 6 18730
  (.nodo 6 9001
    (.nodo 6 4783
      (.nodo 6 3406
        (.nodo 6 3223 (.nodo 6 2903 (.nodo 6 2899 .fin .fin) .fin) (.nodo 6 3377 (.nodo 6 3271 .fin .fin) .fin))
        (.nodo 6 4351 (.nodo 6 4105 (.nodo 6 3811 .fin .fin) .fin) (.nodo 6 4745 (.nodo 6 4622 .fin .fin) .fin)))
      (.nodo 6 6569
        (.nodo 6 5567 (.nodo 6 5027 (.nodo 6 4847 .fin .fin) .fin) (.nodo 6 6287 (.nodo 6 5959 .fin .fin) .fin))
        (.nodo 6 8182 (.nodo 6 8020 (.nodo 6 6863 .fin .fin) .fin) (.nodo 6 8431 (.nodo 6 8425 .fin .fin) .fin))))
    (.nodo 6 14446
      (.nodo 6 11666
        (.nodo 6 10990 (.nodo 6 10774 (.nodo 6 10666 .fin .fin) .fin) (.nodo 6 11395 (.nodo 6 11179 .fin .fin) .fin))
        (.nodo 6 12487 (.nodo 6 11909 (.nodo 6 11719 .fin .fin) .fin) (.nodo 6 14302 (.nodo 6 14122 .fin .fin) .fin)))
      (.nodo 6 15635
        (.nodo 6 14851 (.nodo 6 14734 (.nodo 6 14707 .fin .fin) .fin) (.nodo 6 15391 (.nodo 6 15139 .fin .fin) .fin))
        (.nodo 6 16111 (.nodo 6 15797 (.nodo 6 15679 .fin .fin) .fin) (.nodo 6 17135 (.nodo 6 16121 .fin .fin) .fin)))))
  (.nodo 6 23653
    (.nodo 6 20819
      (.nodo 6 19726
        (.nodo 6 19315 (.nodo 6 19150 (.nodo 6 18910 .fin .fin) .fin) (.nodo 6 19555 (.nodo 6 19342 .fin .fin) .fin))
        (.nodo 6 20131 (.nodo 6 20095 (.nodo 6 19747 .fin .fin) .fin) (.nodo 6 20671 (.nodo 6 20287 .fin .fin) .fin)))
      (.nodo 6 21967
        (.nodo 6 21305 (.nodo 6 21089 (.nodo 6 21007 .fin .fin) .fin) (.nodo 6 21737 (.nodo 6 21391 .fin .fin) .fin))
        (.nodo 6 23089 (.nodo 6 23050 (.nodo 6 22780 .fin .fin) .fin) (.nodo 6 23410 (.nodo 6 23293 .fin .fin) .fin))))
    (.nodo 6 28001
      (.nodo 6 25870
        (.nodo 6 25294 (.nodo 6 25054 (.nodo 6 24874 .fin .fin) .fin) (.nodo 6 25699 (.nodo 6 25459 .fin .fin) .fin))
        (.nodo 6 26815 (.nodo 6 26275 (.nodo 6 26239 .fin .fin) .fin) (.nodo 6 27731 (.nodo 6 27535 .fin .fin) .fin)))
      (.nodo 6 30454
        (.nodo 6 28649 (.nodo 6 28495 (.nodo 6 28361 .fin .fin) .fin) (.nodo 6 30346 (.nodo 6 29225 .fin .fin) .fin))
        (.nodo 6 30865 (.nodo 6 30859 (.nodo 6 30814 .fin .fin) .fin) (.nodo 6 31271 (.nodo 6 31219 .fin .fin) .fin))))))

private def t_fusion_siete_i : Tabla :=
  .nodo 6 2897 t_fusion_siete_i_i t_fusion_siete_i_d

private def t_fusion_siete_d_i : Tabla :=
  (.nodo 7 3871
  (.nodo 6 51497
    (.nodo 6 38057
      (.nodo 6 34574
        (.nodo 6 32023 (.nodo 6 31699 (.nodo 6 31543 .fin .fin) .fin) (.nodo 6 34211 (.nodo 6 33806 .fin .fin) .fin))
        (.nodo 6 36947 (.nodo 6 34979 (.nodo 6 34751 .fin .fin) .fin) (.nodo 6 37577 (.nodo 6 37217 .fin .fin) .fin)))
      (.nodo 6 45857
        (.nodo 6 41233 (.nodo 6 39209 (.nodo 6 38441 .fin .fin) .fin) (.nodo 6 45317 (.nodo 6 45155 .fin .fin) .fin))
        (.nodo 6 49505 (.nodo 6 49235 (.nodo 6 46577 .fin .fin) .fin) (.nodo 6 50345 (.nodo 6 49865 .fin .fin) .fin))))
    (.nodo 7 2782
      (.nodo 7 2300
        (.nodo 7 2101 (.nodo 7 2099 (.nodo 7 2059 .fin .fin) .fin) (.nodo 7 2129 (.nodo 7 2128 .fin .fin) .fin))
        (.nodo 7 2542 (.nodo 7 2443 (.nodo 7 2357 .fin .fin) .fin) (.nodo 7 2720 (.nodo 7 2719 .fin .fin) .fin)))
      (.nodo 7 3328
        (.nodo 7 3061 (.nodo 7 3043 (.nodo 7 2987 .fin .fin) .fin) (.nodo 7 3308 (.nodo 7 3080 .fin .fin) .fin))
        (.nodo 7 3628 (.nodo 7 3527 (.nodo 7 3499 .fin .fin) .fin) (.nodo 7 3869 (.nodo 7 3632 .fin .fin) .fin)))))
  (.nodo 7 7016
    (.nodo 7 5431
      (.nodo 7 4540
        (.nodo 7 4000 (.nodo 7 3952 (.nodo 7 3899 .fin .fin) .fin) (.nodo 7 4355 (.nodo 7 4349 .fin .fin) .fin))
        (.nodo 7 4907 (.nodo 7 4835 (.nodo 7 4711 .fin .fin) .fin) (.nodo 7 5080 (.nodo 7 5077 .fin .fin) .fin)))
      (.nodo 7 5927
        (.nodo 7 5717 (.nodo 7 5576 (.nodo 7 5512 .fin .fin) .fin) (.nodo 7 5887 (.nodo 7 5756 .fin .fin) .fin))
        (.nodo 7 6527 (.nodo 7 6523 (.nodo 7 6296 .fin .fin) .fin) (.nodo 7 6688 (.nodo 7 6535 .fin .fin) .fin))))
    (.nodo 7 10219
      (.nodo 7 8351
        (.nodo 7 7483 (.nodo 7 7271 (.nodo 7 7175 .fin .fin) .fin) (.nodo 7 7592 (.nodo 7 7541 .fin .fin) .fin))
        (.nodo 7 9160 (.nodo 7 9154 (.nodo 7 8939 .fin .fin) .fin) (.nodo 7 9973 (.nodo 7 9431 .fin .fin) .fin)))
      (.nodo 7 12124
        (.nodo 7 10783 (.nodo 7 10423 (.nodo 7 10295 .fin .fin) .fin) (.nodo 7 11908 (.nodo 7 11863 .fin .fin) .fin))
        (.nodo 7 12647 (.nodo 7 12638 (.nodo 7 12448 .fin .fin) .fin) (.nodo 7 13303 (.nodo 7 13216 .fin .fin) .fin))))))

private def t_fusion_siete_d_d : Tabla :=
  (.nodo 7 31007
  (.nodo 7 22277
    (.nodo 7 17864
      (.nodo 7 16408
        (.nodo 7 15580 (.nodo 7 15436 (.nodo 7 14455 .fin .fin) .fin) (.nodo 7 16120 (.nodo 7 15868 .fin .fin) .fin))
        (.nodo 7 17093 (.nodo 7 16840 (.nodo 7 16769 .fin .fin) .fin) (.nodo 7 17591 (.nodo 7 17579 .fin .fin) .fin)))
      (.nodo 7 20860
        (.nodo 7 20284 (.nodo 7 20044 (.nodo 7 18731 .fin .fin) .fin) (.nodo 7 20824 (.nodo 7 20476 .fin .fin) .fin))
        (.nodo 7 21736 (.nodo 7 21400 (.nodo 7 21016 .fin .fin) .fin) (.nodo 7 22120 (.nodo 7 22061 .fin .fin) .fin))))
    (.nodo 7 26428
      (.nodo 7 24061
        (.nodo 7 23087 (.nodo 7 22709 (.nodo 7 22696 .fin .fin) .fin) (.nodo 7 24022 (.nodo 7 23519 .fin .fin) .fin))
        (.nodo 7 24547 (.nodo 7 24382 (.nodo 7 24167 .fin .fin) .fin) (.nodo 7 26188 (.nodo 7 25703 .fin .fin) .fin)))
      (.nodo 7 29224
        (.nodo 7 27544 (.nodo 7 27004 (.nodo 7 26968 .fin .fin) .fin) (.nodo 7 28973 (.nodo 7 28264 .fin .fin) .fin))
        (.nodo 7 30143 (.nodo 7 29621 (.nodo 7 29333 .fin .fin) .fin) (.nodo 7 30431 (.nodo 7 30197 .fin .fin) .fin)))))
  (.nodo 7 40223
    (.nodo 7 32971
      (.nodo 7 32087
        (.nodo 7 31948 (.nodo 7 31588 (.nodo 7 31511 .fin .fin) .fin) (.nodo 7 32000 (.nodo 7 31999 .fin .fin) .fin))
        (.nodo 7 32428 (.nodo 7 32323 (.nodo 7 32272 .fin .fin) .fin) (.nodo 7 32951 (.nodo 7 32752 .fin .fin) .fin)))
      (.nodo 7 38549
        (.nodo 7 35480 (.nodo 7 34999 (.nodo 7 34940 .fin .fin) .fin) (.nodo 7 38189 (.nodo 7 35708 .fin .fin) .fin))
        (.nodo 7 39413 (.nodo 7 39359 (.nodo 7 39029 .fin .fin) .fin) (.nodo 7 40181 (.nodo 7 39839 .fin .fin) .fin))))
    (.nodo 7 46289
      (.nodo 7 42743
        (.nodo 7 41303 (.nodo 7 40991 (.nodo 7 40919 .fin .fin) .fin) (.nodo 7 42367 (.nodo 7 42071 .fin .fin) .fin))
        (.nodo 7 43511 (.nodo 7 43339 (.nodo 7 42907 .fin .fin) .fin) (.nodo 7 44663 (.nodo 7 44203 .fin .fin) .fin)))
      (.nodo 7 50477
        (.nodo 7 47315 (.nodo 7 46907 (.nodo 7 46829 .fin .fin) .fin) (.nodo 7 48035 (.nodo 7 47549 .fin .fin) .fin))
        (.nodo 7 51647 (.nodo 7 51317 (.nodo 7 50837 .fin .fin) .fin) (.nodo 7 52469 (.nodo 7 52127 .fin .fin) .fin))))))

private def t_fusion_siete_d : Tabla :=
  .nodo 7 13867 t_fusion_siete_d_i t_fusion_siete_d_d

private def t_fusion_siete : Tabla :=
  .nodo 6 31294 t_fusion_siete_i t_fusion_siete_d

theorem fusion_siete : sinFusion ⟨7,53206⟩ := by
  apply niegaFusion (t := t_fusion_siete) <;> decide +kernel

#print axioms fusion_siete

private def t_fusion_ocho_i_i_i_i : Tabla :=
  (.nodo 5 8479
  (.nodo 5 571
    (.nodo 4 10207
      (.nodo 4 70
        (.nodo 3 19 (.nodo 2 5 (.nodo 1 1 .fin .fin) .fin) (.nodo 4 65 (.nodo 3 43 .fin .fin) .fin))
        (.nodo 4 4327 (.nodo 4 295 (.nodo 4 113 .fin .fin) .fin) (.nodo 4 8455 (.nodo 4 7615 .fin .fin) .fin)))
      (.nodo 5 211
        (.nodo 4 14567 (.nodo 4 13663 (.nodo 4 11327 .fin .fin) .fin) (.nodo 4 24415 (.nodo 4 18271 .fin .fin) .fin))
        (.nodo 5 376 (.nodo 5 307 (.nodo 5 221 .fin .fin) .fin) (.nodo 5 457 (.nodo 5 443 .fin .fin) .fin))))
    (.nodo 5 4489
      (.nodo 5 2095
        (.nodo 5 1327 (.nodo 5 923 (.nodo 5 671 .fin .fin) .fin) (.nodo 5 1931 (.nodo 5 1567 .fin .fin) .fin))
        (.nodo 5 3439 (.nodo 5 3163 (.nodo 5 2251 .fin .fin) .fin) (.nodo 5 4408 (.nodo 5 4379 .fin .fin) .fin)))
      (.nodo 5 5983
        (.nodo 5 5119 (.nodo 5 4759 (.nodo 5 4747 .fin .fin) .fin) (.nodo 5 5855 (.nodo 5 5407 .fin .fin) .fin))
        (.nodo 5 7696 (.nodo 5 6703 (.nodo 5 6491 .fin .fin) .fin) (.nodo 5 7939 (.nodo 5 7777 .fin .fin) .fin)))))
  (.nodo 5 13879
    (.nodo 5 10747
      (.nodo 5 9391
        (.nodo 5 8735 (.nodo 5 8617 (.nodo 5 8536 .fin .fin) .fin) (.nodo 5 9103 (.nodo 5 8887 .fin .fin) .fin))
        (.nodo 5 10288 (.nodo 5 10031 (.nodo 5 9535 .fin .fin) .fin) (.nodo 5 10531 (.nodo 5 10423 .fin .fin) .fin)))
      (.nodo 5 12011
        (.nodo 5 11467 (.nodo 5 11423 (.nodo 5 11408 .fin .fin) .fin) (.nodo 5 11651 (.nodo 5 11543 .fin .fin) .fin))
        (.nodo 5 12683 (.nodo 5 12299 (.nodo 5 12079 .fin .fin) .fin) (.nodo 5 13744 (.nodo 5 12875 .fin .fin) .fin))))
    (.nodo 5 16991
      (.nodo 5 14999
        (.nodo 5 14491 (.nodo 5 14203 (.nodo 5 14059 .fin .fin) .fin) (.nodo 5 14729 (.nodo 5 14648 .fin .fin) .fin))
        (.nodo 5 15451 (.nodo 5 15359 (.nodo 5 15311 .fin .fin) .fin) (.nodo 5 16267 (.nodo 5 15647 .fin .fin) .fin)))
      (.nodo 5 19483
        (.nodo 5 18667 (.nodo 5 18487 (.nodo 5 18352 .fin .fin) .fin) (.nodo 5 19099 (.nodo 5 18907 .fin .fin) .fin))
        (.nodo 5 22735 (.nodo 5 21851 (.nodo 5 20495 .fin .fin) .fin) (.nodo 5 24496 .fin .fin))))))

private def t_fusion_ocho_i_i_i_d : Tabla :=
  (.nodo 6 4105
  (.nodo 6 1991
    (.nodo 6 857
      (.nodo 5 36623
        (.nodo 5 25627 (.nodo 5 25051 (.nodo 5 24811 .fin .fin) .fin) (.nodo 5 29215 (.nodo 5 27407 .fin .fin) .fin))
        (.nodo 6 686 (.nodo 6 685 (.nodo 6 665 .fin .fin) .fin) (.nodo 6 814 (.nodo 6 700 .fin .fin) .fin)))
      (.nodo 6 1399
        (.nodo 6 1157 (.nodo 6 1129 (.nodo 6 995 .fin .fin) .fin) (.nodo 6 1385 (.nodo 6 1166 .fin .fin) .fin))
        (.nodo 6 1585 (.nodo 6 1571 (.nodo 6 1570 .fin .fin) .fin) (.nodo 6 1813 (.nodo 6 1810 .fin .fin) .fin))))
    (.nodo 6 2897
      (.nodo 6 2494
        (.nodo 6 2174 (.nodo 6 2089 (.nodo 6 2053 .fin .fin) .fin) (.nodo 6 2351 (.nodo 6 2338 .fin .fin) .fin))
        (.nodo 6 2599 (.nodo 6 2581 (.nodo 6 2579 .fin .fin) .fin) (.nodo 6 2863 (.nodo 6 2839 .fin .fin) .fin)))
      (.nodo 6 3271
        (.nodo 6 3067 (.nodo 6 2903 (.nodo 6 2899 .fin .fin) .fin) (.nodo 6 3223 (.nodo 6 3143 .fin .fin) .fin))
        (.nodo 6 3682 (.nodo 6 3406 (.nodo 6 3377 .fin .fin) .fin) (.nodo 6 3925 (.nodo 6 3811 .fin .fin) .fin)))))
  (.nodo 6 6098
    (.nodo 6 5002
      (.nodo 6 4622
        (.nodo 6 4351 (.nodo 6 4303 (.nodo 6 4271 .fin .fin) .fin) (.nodo 6 4433 (.nodo 6 4411 .fin .fin) .fin))
        (.nodo 6 4783 (.nodo 6 4745 (.nodo 6 4732 .fin .fin) .fin) (.nodo 6 4990 (.nodo 6 4847 .fin .fin) .fin)))
      (.nodo 6 5567
        (.nodo 6 5245 (.nodo 6 5159 (.nodo 6 5027 .fin .fin) .fin) (.nodo 6 5395 (.nodo 6 5362 .fin .fin) .fin))
        (.nodo 6 5719 (.nodo 6 5650 (.nodo 6 5605 .fin .fin) .fin) (.nodo 6 5959 (.nodo 6 5893 .fin .fin) .fin))))
    (.nodo 6 6946
      (.nodo 6 6415
        (.nodo 6 6287 (.nodo 6 6226 (.nodo 6 6223 .fin .fin) .fin) (.nodo 6 6367 (.nodo 6 6341 .fin .fin) .fin))
        (.nodo 6 6703 (.nodo 6 6569 (.nodo 6 6469 .fin .fin) .fin) (.nodo 6 6863 (.nodo 6 6734 .fin .fin) .fin)))
      (.nodo 6 7279
        (.nodo 6 7151 (.nodo 6 7139 (.nodo 6 7121 .fin .fin) .fin) (.nodo 6 7207 (.nodo 6 7189 .fin .fin) .fin))
        (.nodo 6 7783 (.nodo 6 7679 (.nodo 6 7675 .fin .fin) .fin) (.nodo 6 8020 .fin .fin))))))

private def t_fusion_ocho_i_i_i : Tabla :=
  .nodo 5 24631 t_fusion_ocho_i_i_i_i t_fusion_ocho_i_i_i_d

private def t_fusion_ocho_i_i_d_i : Tabla :=
  (.nodo 6 11909
  (.nodo 6 9778
    (.nodo 6 9059
      (.nodo 6 8722
        (.nodo 6 8359 (.nodo 6 8231 (.nodo 6 8182 .fin .fin) .fin) (.nodo 6 8431 (.nodo 6 8425 .fin .fin) .fin))
        (.nodo 6 8965 (.nodo 6 8860 (.nodo 6 8783 .fin .fin) .fin) (.nodo 6 9001 (.nodo 6 8975 .fin .fin) .fin)))
      (.nodo 6 9451
        (.nodo 6 9223 (.nodo 6 9221 (.nodo 6 9130 .fin .fin) .fin) (.nodo 6 9373 (.nodo 6 9346 .fin .fin) .fin))
        (.nodo 6 9671 (.nodo 6 9634 (.nodo 6 9589 .fin .fin) .fin) (.nodo 6 9761 (.nodo 6 9737 .fin .fin) .fin))))
    (.nodo 6 10831
      (.nodo 6 10399
        (.nodo 6 10055 (.nodo 6 10021 (.nodo 6 9877 .fin .fin) .fin) (.nodo 6 10363 (.nodo 6 10274 .fin .fin) .fin))
        (.nodo 6 10666 (.nodo 6 10517 (.nodo 6 10481 .fin .fin) .fin) (.nodo 6 10823 (.nodo 6 10774 .fin .fin) .fin)))
      (.nodo 6 11479
        (.nodo 6 11057 (.nodo 6 11003 (.nodo 6 10990 .fin .fin) .fin) (.nodo 6 11395 (.nodo 6 11179 .fin .fin) .fin))
        (.nodo 6 11719 (.nodo 6 11710 (.nodo 6 11666 .fin .fin) .fin) (.nodo 6 11894 (.nodo 6 11786 .fin .fin) .fin)))))
  (.nodo 6 13639
    (.nodo 6 12719
      (.nodo 6 12322
        (.nodo 6 12209 (.nodo 6 12115 (.nodo 6 11953 .fin .fin) .fin) (.nodo 6 12299 (.nodo 6 12254 .fin .fin) .fin))
        (.nodo 6 12542 (.nodo 6 12487 (.nodo 6 12439 .fin .fin) .fin) (.nodo 6 12659 (.nodo 6 12565 .fin .fin) .fin)))
      (.nodo 6 13225
        (.nodo 6 12983 (.nodo 6 12947 (.nodo 6 12926 .fin .fin) .fin) (.nodo 6 13118 (.nodo 6 13087 .fin .fin) .fin))
        (.nodo 6 13331 (.nodo 6 13271 (.nodo 6 13255 .fin .fin) .fin) (.nodo 6 13591 (.nodo 6 13523 .fin .fin) .fin))))
    (.nodo 6 14707
      (.nodo 6 14279
        (.nodo 6 13847 (.nodo 6 13655 (.nodo 6 13649 .fin .fin) .fin) (.nodo 6 14122 (.nodo 6 14087 .fin .fin) .fin))
        (.nodo 6 14311 (.nodo 6 14303 (.nodo 6 14302 .fin .fin) .fin) (.nodo 6 14446 (.nodo 6 14351 .fin .fin) .fin)))
      (.nodo 6 15139
        (.nodo 6 14927 (.nodo 6 14851 (.nodo 6 14734 .fin .fin) .fin) (.nodo 6 15047 (.nodo 6 14972 .fin .fin) .fin))
        (.nodo 6 15391 (.nodo 6 15271 (.nodo 6 15242 .fin .fin) .fin) (.nodo 6 15485 .fin .fin))))))

private def t_fusion_ocho_i_i_d_d : Tabla :=
  (.nodo 6 20287
  (.nodo 6 17315
    (.nodo 6 16133
      (.nodo 6 15845
        (.nodo 6 15694 (.nodo 6 15679 (.nodo 6 15635 .fin .fin) .fin) (.nodo 6 15797 (.nodo 6 15791 .fin .fin) .fin))
        (.nodo 6 16099 (.nodo 6 16039 (.nodo 6 15890 .fin .fin) .fin) (.nodo 6 16121 (.nodo 6 16111 .fin .fin) .fin)))
      (.nodo 6 16915
        (.nodo 6 16510 (.nodo 6 16423 (.nodo 6 16327 .fin .fin) .fin) (.nodo 6 16655 (.nodo 6 16639 .fin .fin) .fin))
        (.nodo 6 17135 (.nodo 6 17071 (.nodo 6 16943 .fin .fin) .fin) (.nodo 6 17239 (.nodo 6 17201 .fin .fin) .fin))))
    (.nodo 6 18910
      (.nodo 6 18023
        (.nodo 6 17713 (.nodo 6 17575 (.nodo 6 17477 .fin .fin) .fin) (.nodo 6 18017 (.nodo 6 17935 .fin .fin) .fin))
        (.nodo 6 18607 (.nodo 6 18449 (.nodo 6 18119 .fin .fin) .fin) (.nodo 6 18730 (.nodo 6 18671 .fin .fin) .fin)))
      (.nodo 6 19555
        (.nodo 6 19313 (.nodo 6 19150 (.nodo 6 19025 .fin .fin) .fin) (.nodo 6 19342 (.nodo 6 19315 .fin .fin) .fin))
        (.nodo 6 19747 (.nodo 6 19726 (.nodo 6 19567 .fin .fin) .fin) (.nodo 6 20131 (.nodo 6 20095 .fin .fin) .fin)))))
  (.nodo 6 24841
    (.nodo 6 22255
      (.nodo 6 21305
        (.nodo 6 20819 (.nodo 6 20671 (.nodo 6 20305 .fin .fin) .fin) (.nodo 6 21089 (.nodo 6 21007 .fin .fin) .fin))
        (.nodo 6 21871 (.nodo 6 21737 (.nodo 6 21391 .fin .fin) .fin) (.nodo 6 22094 (.nodo 6 21967 .fin .fin) .fin)))
      (.nodo 6 23329
        (.nodo 6 23059 (.nodo 6 23039 (.nodo 6 22499 .fin .fin) .fin) (.nodo 6 23177 (.nodo 6 23089 .fin .fin) .fin))
        (.nodo 6 24103 (.nodo 6 23545 (.nodo 6 23471 .fin .fin) .fin) (.nodo 6 24401 (.nodo 6 24265 .fin .fin) .fin))))
    (.nodo 6 26575
      (.nodo 6 25609
        (.nodo 6 25294 (.nodo 6 25054 (.nodo 6 24874 .fin .fin) .fin) (.nodo 6 25459 (.nodo 6 25295 .fin .fin) .fin))
        (.nodo 6 25993 (.nodo 6 25870 (.nodo 6 25699 .fin .fin) .fin) (.nodo 6 26275 (.nodo 6 26239 .fin .fin) .fin)))
      (.nodo 6 28361
        (.nodo 6 27559 (.nodo 6 27535 (.nodo 6 26815 .fin .fin) .fin) (.nodo 6 28001 (.nodo 6 27731 .fin .fin) .fin))
        (.nodo 6 29225 (.nodo 6 28649 (.nodo 6 28495 .fin .fin) .fin) (.nodo 6 29539 .fin .fin))))))

private def t_fusion_ocho_i_i_d : Tabla :=
  .nodo 6 15602 t_fusion_ocho_i_i_d_i t_fusion_ocho_i_i_d_d

private def t_fusion_ocho_i_i : Tabla :=
  .nodo 6 8111 t_fusion_ocho_i_i_i t_fusion_ocho_i_i_d

private def t_fusion_ocho_i_d_i_i : Tabla :=
  (.nodo 7 4295
  (.nodo 7 2719
    (.nodo 6 38441
      (.nodo 6 32777
        (.nodo 6 30961 (.nodo 6 30865 (.nodo 6 30241 .fin .fin) .fin) (.nodo 6 31537 (.nodo 6 31145 .fin .fin) .fin))
        (.nodo 6 37217 (.nodo 6 36947 (.nodo 6 34225 .fin .fin) .fin) (.nodo 6 38057 (.nodo 6 37577 .fin .fin) .fin)))
      (.nodo 7 2128
        (.nodo 7 2059 (.nodo 6 41233 (.nodo 6 39209 .fin .fin) .fin) (.nodo 7 2101 (.nodo 7 2099 .fin .fin) .fin))
        (.nodo 7 2357 (.nodo 7 2300 (.nodo 7 2129 .fin .fin) .fin) (.nodo 7 2542 (.nodo 7 2443 .fin .fin) .fin))))
    (.nodo 7 3568
      (.nodo 7 3080
        (.nodo 7 2987 (.nodo 7 2782 (.nodo 7 2720 .fin .fin) .fin) (.nodo 7 3061 (.nodo 7 3043 .fin .fin) .fin))
        (.nodo 7 3328 (.nodo 7 3310 (.nodo 7 3308 .fin .fin) .fin) (.nodo 7 3527 (.nodo 7 3499 .fin .fin) .fin)))
      (.nodo 7 3871
        (.nodo 7 3632 (.nodo 7 3628 (.nodo 7 3592 .fin .fin) .fin) (.nodo 7 3869 (.nodo 7 3796 .fin .fin) .fin))
        (.nodo 7 3952 (.nodo 7 3899 (.nodo 7 3872 .fin .fin) .fin) (.nodo 7 4259 (.nodo 7 4000 .fin .fin) .fin)))))
  (.nodo 7 5515
    (.nodo 7 4847
      (.nodo 7 4540
        (.nodo 7 4349 (.nodo 7 4321 (.nodo 7 4297 .fin .fin) .fin) (.nodo 7 4525 (.nodo 7 4355 .fin .fin) .fin))
        (.nodo 7 4711 (.nodo 7 4654 (.nodo 7 4601 .fin .fin) .fin) (.nodo 7 4835 (.nodo 7 4715 .fin .fin) .fin)))
      (.nodo 7 5083
        (.nodo 7 5032 (.nodo 7 5000 (.nodo 7 4907 .fin .fin) .fin) (.nodo 7 5080 (.nodo 7 5077 .fin .fin) .fin))
        (.nodo 7 5405 (.nodo 7 5167 (.nodo 7 5140 .fin .fin) .fin) (.nodo 7 5512 (.nodo 7 5431 .fin .fin) .fin))))
    (.nodo 7 6215
      (.nodo 7 5887
        (.nodo 7 5717 (.nodo 7 5576 (.nodo 7 5539 .fin .fin) .fin) (.nodo 7 5869 (.nodo 7 5756 .fin .fin) .fin))
        (.nodo 7 5927 (.nodo 7 5891 (.nodo 7 5888 .fin .fin) .fin) (.nodo 7 6124 (.nodo 7 5974 .fin .fin) .fin)))
      (.nodo 7 6448
        (.nodo 7 6296 (.nodo 7 6295 (.nodo 7 6247 .fin .fin) .fin) (.nodo 7 6407 (.nodo 7 6334 .fin .fin) .fin))
        (.nodo 7 6527 (.nodo 7 6523 (.nodo 7 6455 .fin .fin) .fin) (.nodo 7 6535 .fin .fin))))))

private def t_fusion_ocho_i_d_i_d : Tabla :=
  (.nodo 7 8840
  (.nodo 7 7739
    (.nodo 7 7144
      (.nodo 7 6863
        (.nodo 7 6688 (.nodo 7 6622 (.nodo 7 6619 .fin .fin) .fin) (.nodo 7 6791 (.nodo 7 6727 .fin .fin) .fin))
        (.nodo 7 7016 (.nodo 7 7015 (.nodo 7 6952 .fin .fin) .fin) (.nodo 7 7096 (.nodo 7 7070 .fin .fin) .fin)))
      (.nodo 7 7432
        (.nodo 7 7198 (.nodo 7 7187 (.nodo 7 7175 .fin .fin) .fin) (.nodo 7 7271 (.nodo 7 7219 .fin .fin) .fin))
        (.nodo 7 7541 (.nodo 7 7511 (.nodo 7 7483 .fin .fin) .fin) (.nodo 7 7663 (.nodo 7 7592 .fin .fin) .fin))))
    (.nodo 7 8311
      (.nodo 7 8008
        (.nodo 7 7880 (.nodo 7 7873 (.nodo 7 7868 .fin .fin) .fin) (.nodo 7 7936 (.nodo 7 7918 .fin .fin) .fin))
        (.nodo 7 8167 (.nodo 7 8161 (.nodo 7 8093 .fin .fin) .fin) (.nodo 7 8231 (.nodo 7 8227 .fin .fin) .fin)))
      (.nodo 7 8579
        (.nodo 7 8404 (.nodo 7 8351 (.nodo 7 8347 .fin .fin) .fin) (.nodo 7 8512 (.nodo 7 8408 .fin .fin) .fin))
        (.nodo 7 8699 (.nodo 7 8665 (.nodo 7 8609 .fin .fin) .fin) (.nodo 7 8807 (.nodo 7 8737 .fin .fin) .fin)))))
  (.nodo 7 9952
    (.nodo 7 9335
      (.nodo 7 9154
        (.nodo 7 8960 (.nodo 7 8939 (.nodo 7 8843 .fin .fin) .fin) (.nodo 7 9133 (.nodo 7 9088 .fin .fin) .fin))
        (.nodo 7 9271 (.nodo 7 9241 (.nodo 7 9160 .fin .fin) .fin) (.nodo 7 9307 (.nodo 7 9283 .fin .fin) .fin)))
      (.nodo 7 9689
        (.nodo 7 9551 (.nodo 7 9512 (.nodo 7 9431 .fin .fin) .fin) (.nodo 7 9623 (.nodo 7 9595 .fin .fin) .fin))
        (.nodo 7 9787 (.nodo 7 9704 (.nodo 7 9694 .fin .fin) .fin) (.nodo 7 9851 (.nodo 7 9817 .fin .fin) .fin))))
    (.nodo 7 10400
      (.nodo 7 10193
        (.nodo 7 10102 (.nodo 7 10055 (.nodo 7 9973 .fin .fin) .fin) (.nodo 7 10180 (.nodo 7 10171 .fin .fin) .fin))
        (.nodo 7 10295 (.nodo 7 10283 (.nodo 7 10219 .fin .fin) .fin) (.nodo 7 10375 (.nodo 7 10318 .fin .fin) .fin)))
      (.nodo 7 10727
        (.nodo 7 10606 (.nodo 7 10427 (.nodo 7 10423 .fin .fin) .fin) (.nodo 7 10709 (.nodo 7 10681 .fin .fin) .fin))
        (.nodo 7 10783 (.nodo 7 10750 (.nodo 7 10733 .fin .fin) .fin) (.nodo 7 10784 .fin .fin))))))

private def t_fusion_ocho_i_d_i : Tabla :=
  .nodo 7 6617 t_fusion_ocho_i_d_i_i t_fusion_ocho_i_d_i_d

private def t_fusion_ocho_i_d_d_i : Tabla :=
  (.nodo 7 13388
  (.nodo 7 12124
    (.nodo 7 11513
      (.nodo 7 11128
        (.nodo 7 11047 (.nodo 7 10919 (.nodo 7 10909 .fin .fin) .fin) (.nodo 7 11092 (.nodo 7 11083 .fin .fin) .fin))
        (.nodo 7 11246 (.nodo 7 11219 (.nodo 7 11129 .fin .fin) .fin) (.nodo 7 11453 (.nodo 7 11435 .fin .fin) .fin)))
      (.nodo 7 11821
        (.nodo 7 11560 (.nodo 7 11552 (.nodo 7 11519 .fin .fin) .fin) (.nodo 7 11732 (.nodo 7 11675 .fin .fin) .fin))
        (.nodo 7 11908 (.nodo 7 11863 (.nodo 7 11857 .fin .fin) .fin) (.nodo 7 12029 (.nodo 7 11939 .fin .fin) .fin))))
    (.nodo 7 12638
      (.nodo 7 12427
        (.nodo 7 12281 (.nodo 7 12208 (.nodo 7 12167 .fin .fin) .fin) (.nodo 7 12347 (.nodo 7 12289 .fin .fin) .fin))
        (.nodo 7 12515 (.nodo 7 12461 (.nodo 7 12448 .fin .fin) .fin) (.nodo 7 12587 (.nodo 7 12539 .fin .fin) .fin)))
      (.nodo 7 13168
        (.nodo 7 12925 (.nodo 7 12844 (.nodo 7 12647 .fin .fin) .fin) (.nodo 7 13028 (.nodo 7 12937 .fin .fin) .fin))
        (.nodo 7 13216 (.nodo 7 13181 (.nodo 7 13175 .fin .fin) .fin) (.nodo 7 13303 (.nodo 7 13294 .fin .fin) .fin)))))
  (.nodo 7 14384
    (.nodo 7 13867
      (.nodo 7 13667
        (.nodo 7 13463 (.nodo 7 13448 (.nodo 7 13411 .fin .fin) .fin) (.nodo 7 13663 (.nodo 7 13559 .fin .fin) .fin))
        (.nodo 7 13816 (.nodo 7 13712 (.nodo 7 13676 .fin .fin) .fin) (.nodo 7 13835 (.nodo 7 13819 .fin .fin) .fin)))
      (.nodo 7 14197
        (.nodo 7 14060 (.nodo 7 14000 (.nodo 7 13984 .fin .fin) .fin) (.nodo 7 14177 (.nodo 7 14135 .fin .fin) .fin))
        (.nodo 7 14320 (.nodo 7 14252 (.nodo 7 14251 .fin .fin) .fin) (.nodo 7 14383 (.nodo 7 14368 .fin .fin) .fin))))
    (.nodo 7 15019
      (.nodo 7 14755
        (.nodo 7 14576 (.nodo 7 14507 (.nodo 7 14455 .fin .fin) .fin) (.nodo 7 14713 (.nodo 7 14621 .fin .fin) .fin))
        (.nodo 7 14971 (.nodo 7 14927 (.nodo 7 14816 .fin .fin) .fin) (.nodo 7 15008 (.nodo 7 15007 .fin .fin) .fin)))
      (.nodo 7 15083
        (.nodo 7 15040 (.nodo 7 15032 (.nodo 7 15031 .fin .fin) .fin) (.nodo 7 15080 (.nodo 7 15049 .fin .fin) .fin))
        (.nodo 7 15143 (.nodo 7 15107 (.nodo 7 15097 .fin .fin) .fin) (.nodo 7 15215 .fin .fin))))))

private def t_fusion_ocho_i_d_d_d : Tabla :=
  (.nodo 7 17591
  (.nodo 7 16505
    (.nodo 7 15868
      (.nodo 7 15656
        (.nodo 7 15545 (.nodo 7 15436 (.nodo 7 15355 .fin .fin) .fin) (.nodo 7 15599 (.nodo 7 15580 .fin .fin) .fin))
        (.nodo 7 15776 (.nodo 7 15769 (.nodo 7 15737 .fin .fin) .fin) (.nodo 7 15835 (.nodo 7 15791 .fin .fin) .fin)))
      (.nodo 7 16187
        (.nodo 7 16079 (.nodo 7 16003 (.nodo 7 16000 .fin .fin) .fin) (.nodo 7 16120 (.nodo 7 16087 .fin .fin) .fin))
        (.nodo 7 16247 (.nodo 7 16235 (.nodo 7 16214 .fin .fin) .fin) (.nodo 7 16408 (.nodo 7 16295 .fin .fin) .fin))))
    (.nodo 7 17093
      (.nodo 7 16828
        (.nodo 7 16729 (.nodo 7 16574 (.nodo 7 16520 .fin .fin) .fin) (.nodo 7 16769 (.nodo 7 16768 .fin .fin) .fin))
        (.nodo 7 16871 (.nodo 7 16862 (.nodo 7 16840 .fin .fin) .fin) (.nodo 7 17056 (.nodo 7 16951 .fin .fin) .fin)))
      (.nodo 7 17335
        (.nodo 7 17219 (.nodo 7 17191 (.nodo 7 17152 .fin .fin) .fin) (.nodo 7 17275 (.nodo 7 17267 .fin .fin) .fin))
        (.nodo 7 17447 (.nodo 7 17384 (.nodo 7 17368 .fin .fin) .fin) (.nodo 7 17579 (.nodo 7 17497 .fin .fin) .fin)))))
  (.nodo 7 18752
    (.nodo 7 18173
      (.nodo 7 17800
        (.nodo 7 17672 (.nodo 7 17644 (.nodo 7 17623 .fin .fin) .fin) (.nodo 7 17785 (.nodo 7 17735 .fin .fin) .fin))
        (.nodo 7 17968 (.nodo 7 17864 (.nodo 7 17843 .fin .fin) .fin) (.nodo 7 18113 (.nodo 7 18055 .fin .fin) .fin)))
      (.nodo 7 18659
        (.nodo 7 18401 (.nodo 7 18304 (.nodo 7 18295 .fin .fin) .fin) (.nodo 7 18583 (.nodo 7 18449 .fin .fin) .fin))
        (.nodo 7 18691 (.nodo 7 18679 (.nodo 7 18664 .fin .fin) .fin) (.nodo 7 18731 (.nodo 7 18707 .fin .fin) .fin))))
    (.nodo 7 19339
      (.nodo 7 19079
        (.nodo 7 18989 (.nodo 7 18848 (.nodo 7 18847 .fin .fin) .fin) (.nodo 7 19033 (.nodo 7 19015 .fin .fin) .fin))
        (.nodo 7 19183 (.nodo 7 19175 (.nodo 7 19171 .fin .fin) .fin) (.nodo 7 19336 (.nodo 7 19195 .fin .fin) .fin)))
      (.nodo 7 19675
        (.nodo 7 19475 (.nodo 7 19421 (.nodo 7 19400 .fin .fin) .fin) (.nodo 7 19631 (.nodo 7 19481 .fin .fin) .fin))
        (.nodo 7 19907 (.nodo 7 19883 (.nodo 7 19879 .fin .fin) .fin) (.nodo 7 19997 .fin .fin))))))

private def t_fusion_ocho_i_d_d : Tabla :=
  .nodo 7 15287 t_fusion_ocho_i_d_d_i t_fusion_ocho_i_d_d_d

private def t_fusion_ocho_i_d : Tabla :=
  .nodo 7 10811 t_fusion_ocho_i_d_i t_fusion_ocho_i_d_d

private def t_fusion_ocho_i : Tabla :=
  .nodo 6 29701 t_fusion_ocho_i_i t_fusion_ocho_i_d

private def t_fusion_ocho_d_i_i_i : Tabla :=
  (.nodo 7 22735
  (.nodo 7 21455
    (.nodo 7 20615
      (.nodo 7 20296
        (.nodo 7 20251 (.nodo 7 20203 (.nodo 7 20071 .fin .fin) .fin) (.nodo 7 20285 (.nodo 7 20284 .fin .fin) .fin))
        (.nodo 7 20476 (.nodo 7 20459 (.nodo 7 20387 .fin .fin) .fin) (.nodo 7 20551 (.nodo 7 20483 .fin .fin) .fin)))
      (.nodo 7 20860
        (.nodo 7 20771 (.nodo 7 20731 (.nodo 7 20635 .fin .fin) .fin) (.nodo 7 20839 (.nodo 7 20824 .fin .fin) .fin))
        (.nodo 7 21277 (.nodo 7 21131 (.nodo 7 21016 .fin .fin) .fin) (.nodo 7 21419 (.nodo 7 21400 .fin .fin) .fin))))
    (.nodo 7 22061
      (.nodo 7 21587
        (.nodo 7 21511 (.nodo 7 21499 (.nodo 7 21467 .fin .fin) .fin) (.nodo 7 21527 (.nodo 7 21523 .fin .fin) .fin))
        (.nodo 7 21763 (.nodo 7 21736 (.nodo 7 21691 .fin .fin) .fin) (.nodo 7 22039 (.nodo 7 21931 .fin .fin) .fin)))
      (.nodo 7 22483
        (.nodo 7 22277 (.nodo 7 22231 (.nodo 7 22120 .fin .fin) .fin) (.nodo 7 22391 (.nodo 7 22375 .fin .fin) .fin))
        (.nodo 7 22615 (.nodo 7 22600 (.nodo 7 22571 .fin .fin) .fin) (.nodo 7 22709 (.nodo 7 22696 .fin .fin) .fin)))))
  (.nodo 7 24547
    (.nodo 7 23815
      (.nodo 7 23087
        (.nodo 7 22907 (.nodo 7 22843 (.nodo 7 22795 .fin .fin) .fin) (.nodo 7 22984 (.nodo 7 22951 .fin .fin) .fin))
        (.nodo 7 23519 (.nodo 7 23335 (.nodo 7 23228 .fin .fin) .fin) (.nodo 7 23768 (.nodo 7 23687 .fin .fin) .fin)))
      (.nodo 7 24199
        (.nodo 7 24061 (.nodo 7 24059 (.nodo 7 23911 .fin .fin) .fin) (.nodo 7 24167 (.nodo 7 24149 .fin .fin) .fin))
        (.nodo 7 24379 (.nodo 7 24301 (.nodo 7 24200 .fin .fin) .fin) (.nodo 7 24517 (.nodo 7 24491 .fin .fin) .fin))))
    (.nodo 7 25373
      (.nodo 7 24959
        (.nodo 7 24787 (.nodo 7 24635 (.nodo 7 24571 .fin .fin) .fin) (.nodo 7 24955 (.nodo 7 24832 .fin .fin) .fin))
        (.nodo 7 25171 (.nodo 7 25147 (.nodo 7 24983 .fin .fin) .fin) (.nodo 7 25327 (.nodo 7 25237 .fin .fin) .fin)))
      (.nodo 7 25859
        (.nodo 7 25607 (.nodo 7 25531 (.nodo 7 25415 .fin .fin) .fin) (.nodo 7 25813 (.nodo 7 25703 .fin .fin) .fin))
        (.nodo 7 26167 (.nodo 7 26047 (.nodo 7 26024 .fin .fin) .fin) (.nodo 7 26188 .fin .fin))))))

private def t_fusion_ocho_d_i_i_d : Tabla :=
  (.nodo 7 31007
  (.nodo 7 28183
    (.nodo 7 27179
      (.nodo 7 26903
        (.nodo 7 26587 (.nodo 7 26581 (.nodo 7 26428 .fin .fin) .fin) (.nodo 7 26695 (.nodo 7 26623 .fin .fin) .fin))
        (.nodo 7 27004 (.nodo 7 26968 (.nodo 7 26965 .fin .fin) .fin) (.nodo 7 27035 (.nodo 7 27019 .fin .fin) .fin)))
      (.nodo 7 27691
        (.nodo 7 27304 (.nodo 7 27271 (.nodo 7 27239 .fin .fin) .fin) (.nodo 7 27544 (.nodo 7 27391 .fin .fin) .fin))
        (.nodo 7 28007 (.nodo 7 27911 (.nodo 7 27775 .fin .fin) .fin) (.nodo 7 28039 (.nodo 7 28027 .fin .fin) .fin))))
    (.nodo 7 29287
      (.nodo 7 28519
        (.nodo 7 28288 (.nodo 7 28264 (.nodo 7 28219 .fin .fin) .fin) (.nodo 7 28459 (.nodo 7 28423 .fin .fin) .fin))
        (.nodo 7 28903 (.nodo 7 28859 (.nodo 7 28759 .fin .fin) .fin) (.nodo 7 29224 (.nodo 7 28973 .fin .fin) .fin)))
      (.nodo 7 30143
        (.nodo 7 29351 (.nodo 7 29335 (.nodo 7 29333 .fin .fin) .fin) (.nodo 7 29621 (.nodo 7 29431 .fin .fin) .fin))
        (.nodo 7 30583 (.nodo 7 30431 (.nodo 7 30197 .fin .fin) .fin) (.nodo 7 30823 (.nodo 7 30673 .fin .fin) .fin)))))
  (.nodo 7 34615
    (.nodo 7 32509
      (.nodo 7 31999
        (.nodo 7 31511 (.nodo 7 31271 (.nodo 7 31213 .fin .fin) .fin) (.nodo 7 31933 (.nodo 7 31699 .fin .fin) .fin))
        (.nodo 7 32311 (.nodo 7 32117 (.nodo 7 32087 .fin .fin) .fin) (.nodo 7 32419 (.nodo 7 32323 .fin .fin) .fin)))
      (.nodo 7 33383
        (.nodo 7 32951 (.nodo 7 32927 (.nodo 7 32807 .fin .fin) .fin) (.nodo 7 32995 (.nodo 7 32971 .fin .fin) .fin))
        (.nodo 7 34007 (.nodo 7 33749 (.nodo 7 33575 .fin .fin) .fin) (.nodo 7 34559 (.nodo 7 34039 .fin .fin) .fin))))
    (.nodo 7 36967
      (.nodo 7 35683
        (.nodo 7 35131 (.nodo 7 34999 (.nodo 7 34871 .fin .fin) .fin) (.nodo 7 35359 (.nodo 7 35207 .fin .fin) .fin))
        (.nodo 7 36599 (.nodo 7 36155 (.nodo 7 35879 .fin .fin) .fin) (.nodo 7 36775 (.nodo 7 36763 .fin .fin) .fin)))
      (.nodo 7 38779
        (.nodo 7 38071 (.nodo 7 37943 (.nodo 7 37627 .fin .fin) .fin) (.nodo 7 38549 (.nodo 7 38189 .fin .fin) .fin))
        (.nodo 7 39359 (.nodo 7 39355 (.nodo 7 39029 .fin .fin) .fin) (.nodo 7 39413 .fin .fin))))))

private def t_fusion_ocho_d_i_i : Tabla :=
  .nodo 7 26363 t_fusion_ocho_d_i_i_i t_fusion_ocho_d_i_i_d

private def t_fusion_ocho_d_i_d_i : Tabla :=
  (.nodo 8 8806
  (.nodo 8 6787
    (.nodo 7 43339
      (.nodo 7 41303
        (.nodo 7 40223 (.nodo 7 40181 (.nodo 7 39863 .fin .fin) .fin) (.nodo 7 40991 (.nodo 7 40919 .fin .fin) .fin))
        (.nodo 7 42367 (.nodo 7 42071 (.nodo 7 41339 .fin .fin) .fin) (.nodo 7 42907 (.nodo 7 42743 .fin .fin) .fin)))
      (.nodo 8 6445
        (.nodo 8 6385 (.nodo 8 6305 (.nodo 7 43511 .fin .fin) .fin) (.nodo 8 6443 (.nodo 8 6389 .fin .fin) .fin))
        (.nodo 8 6484 (.nodo 8 6482 (.nodo 8 6446 .fin .fin) .fin) (.nodo 8 6712 (.nodo 8 6508 .fin .fin) .fin))))
    (.nodo 8 7726
      (.nodo 8 7270
        (.nodo 8 6902 (.nodo 8 6901 (.nodo 8 6788 .fin .fin) .fin) (.nodo 8 7073 (.nodo 8 7034 .fin .fin) .fin))
        (.nodo 8 7625 (.nodo 8 7354 (.nodo 8 7271 .fin .fin) .fin) (.nodo 8 7702 (.nodo 8 7627 .fin .fin) .fin)))
      (.nodo 8 8347
        (.nodo 8 8161 (.nodo 8 8056 (.nodo 8 7751 .fin .fin) .fin) (.nodo 8 8309 (.nodo 8 8273 .fin .fin) .fin))
        (.nodo 8 8482 (.nodo 8 8434 (.nodo 8 8402 .fin .fin) .fin) (.nodo 8 8804 (.nodo 8 8803 .fin .fin) .fin)))))
  (.nodo 8 10348
    (.nodo 8 9451
      (.nodo 8 9241
        (.nodo 8 8914 (.nodo 8 8843 (.nodo 8 8807 .fin .fin) .fin) (.nodo 8 9185 (.nodo 8 8978 .fin .fin) .fin))
        (.nodo 8 9374 (.nodo 8 9371 (.nodo 8 9323 .fin .fin) .fin) (.nodo 8 9443 (.nodo 8 9406 .fin .fin) .fin)))
      (.nodo 8 9929
        (.nodo 8 9850 (.nodo 8 9779 (.nodo 8 9698 .fin .fin) .fin) (.nodo 8 9926 (.nodo 8 9925 .fin .fin) .fin))
        (.nodo 8 10060 (.nodo 8 9985 (.nodo 8 9931 .fin .fin) .fin) (.nodo 8 10187 (.nodo 8 10091 .fin .fin) .fin))))
    (.nodo 8 10885
      (.nodo 8 10705
        (.nodo 8 10418 (.nodo 8 10414 (.nodo 8 10354 .fin .fin) .fin) (.nodo 8 10534 (.nodo 8 10498 .fin .fin) .fin))
        (.nodo 8 10796 (.nodo 8 10781 (.nodo 8 10777 .fin .fin) .fin) (.nodo 8 10852 (.nodo 8 10829 .fin .fin) .fin)))
      (.nodo 8 11237
        (.nodo 8 10924 (.nodo 8 10897 (.nodo 8 10886 .fin .fin) .fin) (.nodo 8 11030 (.nodo 8 10994 .fin .fin) .fin))
        (.nodo 8 11389 (.nodo 8 11320 (.nodo 8 11267 .fin .fin) .fin) (.nodo 8 11428 .fin .fin))))))

private def t_fusion_ocho_d_i_d_d : Tabla :=
  (.nodo 8 14041
  (.nodo 8 12614
    (.nodo 8 12038
      (.nodo 8 11857
        (.nodo 8 11609 (.nodo 8 11495 (.nodo 8 11494 .fin .fin) .fin) (.nodo 8 11810 (.nodo 8 11617 .fin .fin) .fin))
        (.nodo 8 11974 (.nodo 8 11881 (.nodo 8 11876 .fin .fin) .fin) (.nodo 8 12004 (.nodo 8 12001 .fin .fin) .fin)))
      (.nodo 8 12353
        (.nodo 8 12251 (.nodo 8 12242 (.nodo 8 12187 .fin .fin) .fin) (.nodo 8 12347 (.nodo 8 12341 .fin .fin) .fin))
        (.nodo 8 12470 (.nodo 8 12467 (.nodo 8 12358 .fin .fin) .fin) (.nodo 8 12562 (.nodo 8 12521 .fin .fin) .fin))))
    (.nodo 8 13316
      (.nodo 8 13096
        (.nodo 8 12997 (.nodo 8 12914 (.nodo 8 12868 .fin .fin) .fin) (.nodo 8 13049 (.nodo 8 12998 .fin .fin) .fin))
        (.nodo 8 13217 (.nodo 8 13211 (.nodo 8 13106 .fin .fin) .fin) (.nodo 8 13270 (.nodo 8 13265 .fin .fin) .fin)))
      (.nodo 8 13862
        (.nodo 8 13622 (.nodo 8 13621 (.nodo 8 13339 .fin .fin) .fin) (.nodo 8 13700 (.nodo 8 13699 .fin .fin) .fin))
        (.nodo 8 13963 (.nodo 8 13961 (.nodo 8 13925 .fin .fin) .fin) (.nodo 8 14008 (.nodo 8 13969 .fin .fin) .fin)))))
  (.nodo 8 15425
    (.nodo 8 14774
      (.nodo 8 14534
        (.nodo 8 14435 (.nodo 8 14135 (.nodo 8 14044 .fin .fin) .fin) (.nodo 8 14476 (.nodo 8 14468 .fin .fin) .fin))
        (.nodo 8 14648 (.nodo 8 14617 (.nodo 8 14614 .fin .fin) .fin) (.nodo 8 14726 (.nodo 8 14681 .fin .fin) .fin)))
      (.nodo 8 15097
        (.nodo 8 14855 (.nodo 8 14779 (.nodo 8 14777 .fin .fin) .fin) (.nodo 8 15083 (.nodo 8 15001 .fin .fin) .fin))
        (.nodo 8 15241 (.nodo 8 15233 (.nodo 8 15124 .fin .fin) .fin) (.nodo 8 15421 (.nodo 8 15257 .fin .fin) .fin))))
    (.nodo 8 16219
      (.nodo 8 15913
        (.nodo 8 15641 (.nodo 8 15563 (.nodo 8 15431 .fin .fin) .fin) (.nodo 8 15850 (.nodo 8 15769 .fin .fin) .fin))
        (.nodo 8 16054 (.nodo 8 16022 (.nodo 8 16006 .fin .fin) .fin) (.nodo 8 16217 (.nodo 8 16091 .fin .fin) .fin)))
      (.nodo 8 16537
        (.nodo 8 16379 (.nodo 8 16364 (.nodo 8 16327 .fin .fin) .fin) (.nodo 8 16475 (.nodo 8 16438 .fin .fin) .fin))
        (.nodo 8 16583 (.nodo 8 16570 (.nodo 8 16561 .fin .fin) .fin) (.nodo 8 16625 .fin .fin))))))

private def t_fusion_ocho_d_i_d : Tabla :=
  .nodo 8 11470 t_fusion_ocho_d_i_d_i t_fusion_ocho_d_i_d_d

private def t_fusion_ocho_d_i : Tabla :=
  .nodo 7 39839 t_fusion_ocho_d_i_i t_fusion_ocho_d_i_d

private def t_fusion_ocho_d_d_i_i : Tabla :=
  (.nodo 8 19058
  (.nodo 8 17947
    (.nodo 8 17270
      (.nodo 8 17153
        (.nodo 8 16942 (.nodo 8 16900 (.nodo 8 16729 .fin .fin) .fin) (.nodo 8 17114 (.nodo 8 17051 .fin .fin) .fin))
        (.nodo 8 17218 (.nodo 8 17209 (.nodo 8 17206 .fin .fin) .fin) (.nodo 8 17269 (.nodo 8 17236 .fin .fin) .fin)))
      (.nodo 8 17665
        (.nodo 8 17402 (.nodo 8 17371 (.nodo 8 17284 .fin .fin) .fin) (.nodo 8 17542 (.nodo 8 17513 .fin .fin) .fin))
        (.nodo 8 17923 (.nodo 8 17786 (.nodo 8 17732 .fin .fin) .fin) (.nodo 8 17933 (.nodo 8 17924 .fin .fin) .fin))))
    (.nodo 8 18482
      (.nodo 8 18190
        (.nodo 8 18022 (.nodo 8 17978 (.nodo 8 17956 .fin .fin) .fin) (.nodo 8 18059 (.nodo 8 18023 .fin .fin) .fin))
        (.nodo 8 18374 (.nodo 8 18373 (.nodo 8 18203 .fin .fin) .fin) (.nodo 8 18434 (.nodo 8 18422 .fin .fin) .fin)))
      (.nodo 8 18809
        (.nodo 8 18641 (.nodo 8 18521 (.nodo 8 18509 .fin .fin) .fin) (.nodo 8 18692 (.nodo 8 18649 .fin .fin) .fin))
        (.nodo 8 18916 (.nodo 8 18889 (.nodo 8 18881 .fin .fin) .fin) (.nodo 8 19003 (.nodo 8 18995 .fin .fin) .fin)))))
  (.nodo 8 20453
    (.nodo 8 19801
      (.nodo 8 19462
        (.nodo 8 19405 (.nodo 8 19345 (.nodo 8 19211 .fin .fin) .fin) (.nodo 8 19454 (.nodo 8 19406 .fin .fin) .fin))
        (.nodo 8 19585 (.nodo 8 19522 (.nodo 8 19517 .fin .fin) .fin) (.nodo 8 19684 (.nodo 8 19661 .fin .fin) .fin)))
      (.nodo 8 20030
        (.nodo 8 19873 (.nodo 8 19867 (.nodo 8 19810 .fin .fin) .fin) (.nodo 8 19972 (.nodo 8 19922 .fin .fin) .fin))
        (.nodo 8 20242 (.nodo 8 20107 (.nodo 8 20065 .fin .fin) .fin) (.nodo 8 20363 (.nodo 8 20300 .fin .fin) .fin))))
    (.nodo 8 21049
      (.nodo 8 20753
        (.nodo 8 20588 (.nodo 8 20507 (.nodo 8 20495 .fin .fin) .fin) (.nodo 8 20729 (.nodo 8 20669 .fin .fin) .fin))
        (.nodo 8 20857 (.nodo 8 20801 (.nodo 8 20770 .fin .fin) .fin) (.nodo 8 20894 (.nodo 8 20878 .fin .fin) .fin)))
      (.nodo 8 21370
        (.nodo 8 21220 (.nodo 8 21211 (.nodo 8 21202 .fin .fin) .fin) (.nodo 8 21289 (.nodo 8 21266 .fin .fin) .fin))
        (.nodo 8 21433 (.nodo 8 21382 (.nodo 8 21377 .fin .fin) .fin) (.nodo 8 21526 .fin .fin))))))

private def t_fusion_ocho_d_d_i_d : Tabla :=
  (.nodo 8 24025
  (.nodo 8 22822
    (.nodo 8 22297
      (.nodo 8 21862
        (.nodo 8 21668 (.nodo 8 21595 (.nodo 8 21575 .fin .fin) .fin) (.nodo 8 21821 (.nodo 8 21761 .fin .fin) .fin))
        (.nodo 8 22070 (.nodo 8 22066 (.nodo 8 21889 .fin .fin) .fin) (.nodo 8 22133 (.nodo 8 22091 .fin .fin) .fin)))
      (.nodo 8 22625
        (.nodo 8 22547 (.nodo 8 22529 (.nodo 8 22391 .fin .fin) .fin) (.nodo 8 22574 (.nodo 8 22573 .fin .fin) .fin))
        (.nodo 8 22753 (.nodo 8 22738 (.nodo 8 22646 .fin .fin) .fin) (.nodo 8 22802 (.nodo 8 22777 .fin .fin) .fin))))
    (.nodo 8 23641
      (.nodo 8 23041
        (.nodo 8 22937 (.nodo 8 22918 (.nodo 8 22823 .fin .fin) .fin) (.nodo 8 23033 (.nodo 8 22987 .fin .fin) .fin))
        (.nodo 8 23549 (.nodo 8 23399 (.nodo 8 23318 .fin .fin) .fin) (.nodo 8 23606 (.nodo 8 23605 .fin .fin) .fin)))
      (.nodo 8 23710
        (.nodo 8 23686 (.nodo 8 23654 (.nodo 8 23653 .fin .fin) .fin) (.nodo 8 23698 (.nodo 8 23687 .fin .fin) .fin))
        (.nodo 8 23774 (.nodo 8 23755 (.nodo 8 23753 .fin .fin) .fin) (.nodo 8 24005 (.nodo 8 23809 .fin .fin) .fin)))))
  (.nodo 8 25537
    (.nodo 8 24758
      (.nodo 8 24418
        (.nodo 8 24281 (.nodo 8 24226 (.nodo 8 24118 .fin .fin) .fin) (.nodo 8 24371 (.nodo 8 24353 .fin .fin) .fin))
        (.nodo 8 24625 (.nodo 8 24445 (.nodo 8 24443 .fin .fin) .fin) (.nodo 8 24679 (.nodo 8 24670 .fin .fin) .fin)))
      (.nodo 8 25138
        (.nodo 8 25057 (.nodo 8 24982 (.nodo 8 24802 .fin .fin) .fin) (.nodo 8 25094 (.nodo 8 25093 .fin .fin) .fin))
        (.nodo 8 25291 (.nodo 8 25225 (.nodo 8 25213 .fin .fin) .fin) (.nodo 8 25522 (.nodo 8 25307 .fin .fin) .fin))))
    (.nodo 8 26435
      (.nodo 8 26003
        (.nodo 8 25901 (.nodo 8 25829 (.nodo 8 25651 .fin .fin) .fin) (.nodo 8 26002 (.nodo 8 25913 .fin .fin) .fin))
        (.nodo 8 26245 (.nodo 8 26098 (.nodo 8 26065 .fin .fin) .fin) (.nodo 8 26386 (.nodo 8 26246 .fin .fin) .fin)))
      (.nodo 8 26758
        (.nodo 8 26603 (.nodo 8 26566 (.nodo 8 26521 .fin .fin) .fin) (.nodo 8 26749 (.nodo 8 26678 .fin .fin) .fin))
        (.nodo 8 26974 (.nodo 8 26881 (.nodo 8 26765 .fin .fin) .fin) (.nodo 8 27041 .fin .fin))))))

private def t_fusion_ocho_d_d_i : Tabla :=
  .nodo 8 21565 t_fusion_ocho_d_d_i_i t_fusion_ocho_d_d_i_d

private def t_fusion_ocho_d_d_d_i : Tabla :=
  (.nodo 8 30581
  (.nodo 8 28963
    (.nodo 8 27875
      (.nodo 8 27358
        (.nodo 8 27170 (.nodo 8 27142 (.nodo 8 27109 .fin .fin) .fin) (.nodo 8 27265 (.nodo 8 27217 .fin .fin) .fin))
        (.nodo 8 27481 (.nodo 8 27463 (.nodo 8 27361 .fin .fin) .fin) (.nodo 8 27718 (.nodo 8 27602 .fin .fin) .fin)))
      (.nodo 8 28549
        (.nodo 8 28243 (.nodo 8 28061 (.nodo 8 28037 .fin .fin) .fin) (.nodo 8 28537 (.nodo 8 28523 .fin .fin) .fin))
        (.nodo 8 28774 (.nodo 8 28619 (.nodo 8 28550 .fin .fin) .fin) (.nodo 8 28793 (.nodo 8 28775 .fin .fin) .fin))))
    (.nodo 8 29819
      (.nodo 8 29305
        (.nodo 8 29113 (.nodo 8 29083 (.nodo 8 29009 .fin .fin) .fin) (.nodo 8 29222 (.nodo 8 29206 .fin .fin) .fin))
        (.nodo 8 29521 (.nodo 8 29513 (.nodo 8 29426 .fin .fin) .fin) (.nodo 8 29611 (.nodo 8 29539 .fin .fin) .fin)))
      (.nodo 8 30187
        (.nodo 8 29878 (.nodo 8 29857 (.nodo 8 29825 .fin .fin) .fin) (.nodo 8 30155 (.nodo 8 29921 .fin .fin) .fin))
        (.nodo 8 30406 (.nodo 8 30370 (.nodo 8 30307 .fin .fin) .fin) (.nodo 8 30541 (.nodo 8 30457 .fin .fin) .fin)))))
  (.nodo 8 32251
    (.nodo 8 31201
      (.nodo 8 30923
        (.nodo 8 30691 (.nodo 8 30689 (.nodo 8 30646 .fin .fin) .fin) (.nodo 8 30827 (.nodo 8 30706 .fin .fin) .fin))
        (.nodo 8 30955 (.nodo 8 30953 (.nodo 8 30946 .fin .fin) .fin) (.nodo 8 31097 (.nodo 8 31046 .fin .fin) .fin)))
      (.nodo 8 32041
        (.nodo 8 31613 (.nodo 8 31429 (.nodo 8 31339 .fin .fin) .fin) (.nodo 8 31819 (.nodo 8 31697 .fin .fin) .fin))
        (.nodo 8 32203 (.nodo 8 32201 (.nodo 8 32129 .fin .fin) .fin) (.nodo 8 32249 (.nodo 8 32225 .fin .fin) .fin))))
    (.nodo 8 33277
      (.nodo 8 32401
        (.nodo 8 32347 (.nodo 8 32285 (.nodo 8 32267 .fin .fin) .fin) (.nodo 8 32381 (.nodo 8 32353 .fin .fin) .fin))
        (.nodo 8 32761 (.nodo 8 32617 (.nodo 8 32473 .fin .fin) .fin) (.nodo 8 33059 (.nodo 8 32897 .fin .fin) .fin)))
      (.nodo 8 33739
        (.nodo 8 33499 (.nodo 8 33385 (.nodo 8 33347 .fin .fin) .fin) (.nodo 8 33725 (.nodo 8 33661 .fin .fin) .fin))
        (.nodo 8 33923 (.nodo 8 33857 (.nodo 8 33769 .fin .fin) .fin) (.nodo 8 34187 .fin .fin))))))

private def t_fusion_ocho_d_d_d_d : Tabla :=
  (.nodo 8 38795
  (.nodo 8 36569
    (.nodo 8 35335
      (.nodo 8 34657
        (.nodo 8 34427 (.nodo 8 34361 (.nodo 8 34345 .fin .fin) .fin) (.nodo 8 34615 (.nodo 8 34561 .fin .fin) .fin))
        (.nodo 8 35003 (.nodo 8 34777 (.nodo 8 34681 .fin .fin) .fin) (.nodo 8 35227 (.nodo 8 35197 .fin .fin) .fin)))
      (.nodo 8 35911
        (.nodo 8 35725 (.nodo 8 35723 (.nodo 8 35645 .fin .fin) .fin) (.nodo 8 35867 (.nodo 8 35843 .fin .fin) .fin))
        (.nodo 8 36299 (.nodo 8 36089 (.nodo 8 35929 .fin .fin) .fin) (.nodo 8 36491 (.nodo 8 36373 .fin .fin) .fin))))
    (.nodo 8 37475
      (.nodo 8 36955
        (.nodo 8 36737 (.nodo 8 36721 (.nodo 8 36625 .fin .fin) .fin) (.nodo 8 36923 (.nodo 8 36857 .fin .fin) .fin))
        (.nodo 8 37345 (.nodo 8 37181 (.nodo 8 37081 .fin .fin) .fin) (.nodo 8 37433 (.nodo 8 37369 .fin .fin) .fin)))
      (.nodo 8 37915
        (.nodo 8 37757 (.nodo 8 37657 (.nodo 8 37531 .fin .fin) .fin) (.nodo 8 37873 (.nodo 8 37787 .fin .fin) .fin))
        (.nodo 8 38413 (.nodo 8 38297 (.nodo 8 38123 .fin .fin) .fin) (.nodo 8 38777 (.nodo 8 38533 .fin .fin) .fin)))))
  (.nodo 8 41029
    (.nodo 8 39883
      (.nodo 8 39545
        (.nodo 8 39353 (.nodo 8 39085 (.nodo 8 38989 .fin .fin) .fin) (.nodo 8 39515 (.nodo 8 39505 .fin .fin) .fin))
        (.nodo 8 39649 (.nodo 8 39601 (.nodo 8 39569 .fin .fin) .fin) (.nodo 8 39881 (.nodo 8 39691 .fin .fin) .fin)))
      (.nodo 8 40537
        (.nodo 8 40253 (.nodo 8 40217 (.nodo 8 40165 .fin .fin) .fin) (.nodo 8 40529 (.nodo 8 40345 .fin .fin) .fin))
        (.nodo 8 40859 (.nodo 8 40577 (.nodo 8 40553 .fin .fin) .fin) (.nodo 8 40987 (.nodo 8 40865 .fin .fin) .fin))))
    (.nodo 8 42689
      (.nodo 8 41953
        (.nodo 8 41449 (.nodo 8 41149 (.nodo 8 41137 .fin .fin) .fin) (.nodo 8 41945 (.nodo 8 41537 .fin .fin) .fin))
        (.nodo 8 42275 (.nodo 8 42181 (.nodo 8 42001 .fin .fin) .fin) (.nodo 8 42593 (.nodo 8 42329 .fin .fin) .fin)))
      (.nodo 8 43139
        (.nodo 8 42779 (.nodo 8 42757 (.nodo 8 42755 .fin .fin) .fin) (.nodo 8 43105 (.nodo 8 42961 .fin .fin) .fin))
        (.nodo 8 43417 (.nodo 8 43289 (.nodo 8 43153 .fin .fin) .fin) (.nodo 8 43457 .fin .fin))))))

private def t_fusion_ocho_d_d_d : Tabla :=
  .nodo 8 34193 t_fusion_ocho_d_d_d_i t_fusion_ocho_d_d_d_d

private def t_fusion_ocho_d_d : Tabla :=
  .nodo 8 27083 t_fusion_ocho_d_d_i t_fusion_ocho_d_d_d

private def t_fusion_ocho_d : Tabla :=
  .nodo 8 16694 t_fusion_ocho_d_i t_fusion_ocho_d_d

private def t_fusion_ocho : Tabla :=
  .nodo 7 20044 t_fusion_ocho_i t_fusion_ocho_d

theorem fusion_ocho : sinFusion ⟨8,43648⟩ := by
  apply niegaFusion (t := t_fusion_ocho) <;> decide +kernel

#print axioms fusion_ocho

private def t_fusion_libre_i_i_i_i_i : Tabla :=
  (.nodo 5 4408
  (.nodo 4 24415
    (.nodo 4 4327
      (.nodo 4 65
        (.nodo 3 19 (.nodo 2 5 (.nodo 1 1 .fin .fin) .fin) (.nodo 3 43 .fin .fin))
        (.nodo 4 113 (.nodo 4 70 .fin .fin) (.nodo 4 295 .fin .fin)))
      (.nodo 4 11327
        (.nodo 4 8455 (.nodo 4 7615 (.nodo 4 6719 .fin .fin) .fin) (.nodo 4 10207 .fin .fin))
        (.nodo 4 14567 (.nodo 4 13663 .fin .fin) (.nodo 4 18271 .fin .fin))))
    (.nodo 5 923
      (.nodo 5 443
        (.nodo 5 307 (.nodo 5 221 (.nodo 5 211 .fin .fin) .fin) (.nodo 5 376 .fin .fin))
        (.nodo 5 571 (.nodo 5 457 .fin .fin) (.nodo 5 671 .fin .fin)))
      (.nodo 5 2251
        (.nodo 5 1931 (.nodo 5 1567 (.nodo 5 1327 .fin .fin) .fin) (.nodo 5 2095 .fin .fin))
        (.nodo 5 3439 (.nodo 5 3163 .fin .fin) (.nodo 5 4379 .fin .fin)))))
  (.nodo 5 8479
    (.nodo 5 6703
      (.nodo 5 5407
        (.nodo 5 4759 (.nodo 5 4747 (.nodo 5 4489 .fin .fin) .fin) (.nodo 5 5119 .fin .fin))
        (.nodo 5 5983 (.nodo 5 5855 .fin .fin) (.nodo 5 6491 .fin .fin)))
      (.nodo 5 7696
        (.nodo 5 7043 (.nodo 5 6881 (.nodo 5 6800 .fin .fin) .fin) (.nodo 5 7583 .fin .fin))
        (.nodo 5 7939 (.nodo 5 7777 .fin .fin) (.nodo 5 8015 .fin .fin))))
    (.nodo 5 10031
      (.nodo 5 8887
        (.nodo 5 8735 (.nodo 5 8617 (.nodo 5 8536 .fin .fin) .fin) (.nodo 5 8879 .fin .fin))
        (.nodo 5 9391 (.nodo 5 9103 .fin .fin) (.nodo 5 9535 .fin .fin)))
      (.nodo 5 10747
        (.nodo 5 10423 (.nodo 5 10288 (.nodo 5 10079 .fin .fin) .fin) (.nodo 5 10531 .fin .fin))
        (.nodo 5 11423 (.nodo 5 11408 .fin .fin) (.nodo 5 11467 .fin .fin))))))

private def t_fusion_libre_i_i_i_i_d : Tabla :=
  (.nodo 5 25627
  (.nodo 5 15451
    (.nodo 5 13879
      (.nodo 5 12683
        (.nodo 5 12079 (.nodo 5 12011 (.nodo 5 11651 .fin .fin) .fin) (.nodo 5 12299 .fin .fin))
        (.nodo 5 13519 (.nodo 5 12875 .fin .fin) (.nodo 5 13744 .fin .fin)))
      (.nodo 5 14729
        (.nodo 5 14491 (.nodo 5 14203 (.nodo 5 14059 .fin .fin) .fin) (.nodo 5 14648 .fin .fin))
        (.nodo 5 15311 (.nodo 5 14999 .fin .fin) (.nodo 5 15359 .fin .fin))))
    (.nodo 5 19099
      (.nodo 5 18352
        (.nodo 5 16991 (.nodo 5 16267 (.nodo 5 15647 .fin .fin) .fin) (.nodo 5 18187 .fin .fin))
        (.nodo 5 18667 (.nodo 5 18487 .fin .fin) (.nodo 5 18907 .fin .fin)))
      (.nodo 5 24496
        (.nodo 5 21851 (.nodo 5 20495 (.nodo 5 19483 .fin .fin) .fin) (.nodo 5 22735 .fin .fin))
        (.nodo 5 24811 (.nodo 5 24631 .fin .fin) (.nodo 5 25051 .fin .fin)))))
  (.nodo 6 1585
    (.nodo 6 857
      (.nodo 6 685
        (.nodo 5 36623 (.nodo 5 29215 (.nodo 5 27407 .fin .fin) .fin) (.nodo 6 665 .fin .fin))
        (.nodo 6 700 (.nodo 6 686 .fin .fin) (.nodo 6 814 .fin .fin)))
      (.nodo 6 1385
        (.nodo 6 1157 (.nodo 6 1129 (.nodo 6 995 .fin .fin) .fin) (.nodo 6 1166 .fin .fin))
        (.nodo 6 1570 (.nodo 6 1399 .fin .fin) (.nodo 6 1571 .fin .fin))))
    (.nodo 6 2494
      (.nodo 6 2089
        (.nodo 6 1991 (.nodo 6 1813 (.nodo 6 1810 .fin .fin) .fin) (.nodo 6 2053 .fin .fin))
        (.nodo 6 2338 (.nodo 6 2174 .fin .fin) (.nodo 6 2351 .fin .fin)))
      (.nodo 6 2863
        (.nodo 6 2599 (.nodo 6 2581 (.nodo 6 2579 .fin .fin) .fin) (.nodo 6 2839 .fin .fin))
        (.nodo 6 2899 (.nodo 6 2897 .fin .fin) (.nodo 6 2903 .fin .fin))))))

private def t_fusion_libre_i_i_i_i : Tabla :=
  .nodo 5 11543 t_fusion_libre_i_i_i_i_i t_fusion_libre_i_i_i_i_d

private def t_fusion_libre_i_i_i_d_i : Tabla :=
  (.nodo 6 6287
  (.nodo 6 4783
    (.nodo 6 4105
      (.nodo 6 3406
        (.nodo 6 3271 (.nodo 6 3223 (.nodo 6 3143 .fin .fin) .fin) (.nodo 6 3377 .fin .fin))
        (.nodo 6 3811 (.nodo 6 3682 .fin .fin) (.nodo 6 3925 .fin .fin)))
      (.nodo 6 4433
        (.nodo 6 4351 (.nodo 6 4303 (.nodo 6 4271 .fin .fin) .fin) (.nodo 6 4411 .fin .fin))
        (.nodo 6 4732 (.nodo 6 4622 .fin .fin) (.nodo 6 4745 .fin .fin))))
    (.nodo 6 5567
      (.nodo 6 5159
        (.nodo 6 5002 (.nodo 6 4990 (.nodo 6 4847 .fin .fin) .fin) (.nodo 6 5027 .fin .fin))
        (.nodo 6 5362 (.nodo 6 5245 .fin .fin) (.nodo 6 5395 .fin .fin)))
      (.nodo 6 5959
        (.nodo 6 5719 (.nodo 6 5650 (.nodo 6 5605 .fin .fin) .fin) (.nodo 6 5893 .fin .fin))
        (.nodo 6 6223 (.nodo 6 6098 .fin .fin) (.nodo 6 6226 .fin .fin)))))
  (.nodo 6 7286
    (.nodo 6 6863
      (.nodo 6 6469
        (.nodo 6 6415 (.nodo 6 6367 (.nodo 6 6341 .fin .fin) .fin) (.nodo 6 6463 .fin .fin))
        (.nodo 6 6703 (.nodo 6 6569 .fin .fin) (.nodo 6 6734 .fin .fin)))
      (.nodo 6 7151
        (.nodo 6 7124 (.nodo 6 7121 (.nodo 6 6946 .fin .fin) .fin) (.nodo 6 7139 .fin .fin))
        (.nodo 6 7207 (.nodo 6 7189 .fin .fin) (.nodo 6 7279 .fin .fin))))
    (.nodo 6 8182
      (.nodo 6 7826
        (.nodo 6 7679 (.nodo 6 7675 (.nodo 6 7529 .fin .fin) .fin) (.nodo 6 7783 .fin .fin))
        (.nodo 6 8069 (.nodo 6 8020 .fin .fin) (.nodo 6 8111 .fin .fin)))
      (.nodo 6 8425
        (.nodo 6 8287 (.nodo 6 8258 (.nodo 6 8231 .fin .fin) .fin) (.nodo 6 8359 .fin .fin))
        (.nodo 6 8501 (.nodo 6 8431 .fin .fin) (.nodo 6 8555 .fin .fin))))))

private def t_fusion_libre_i_i_i_d_d : Tabla :=
  (.nodo 6 10607
  (.nodo 6 9589
    (.nodo 6 9103
      (.nodo 6 8987
        (.nodo 6 8965 (.nodo 6 8860 (.nodo 6 8783 .fin .fin) .fin) (.nodo 6 8975 .fin .fin))
        (.nodo 6 9055 (.nodo 6 9001 .fin .fin) (.nodo 6 9059 .fin .fin)))
      (.nodo 6 9346
        (.nodo 6 9221 (.nodo 6 9130 (.nodo 6 9122 .fin .fin) .fin) (.nodo 6 9223 .fin .fin))
        (.nodo 6 9373 (.nodo 6 9365 .fin .fin) (.nodo 6 9451 .fin .fin))))
    (.nodo 6 10021
      (.nodo 6 9778
        (.nodo 6 9737 (.nodo 6 9671 (.nodo 6 9634 .fin .fin) .fin) (.nodo 6 9761 .fin .fin))
        (.nodo 6 9877 (.nodo 6 9851 .fin .fin) (.nodo 6 10015 .fin .fin)))
      (.nodo 6 10399
        (.nodo 6 10322 (.nodo 6 10274 (.nodo 6 10055 .fin .fin) .fin) (.nodo 6 10363 .fin .fin))
        (.nodo 6 10517 (.nodo 6 10481 .fin .fin) (.nodo 6 10565 .fin .fin)))))
  (.nodo 6 11786
    (.nodo 6 11179
      (.nodo 6 10975
        (.nodo 6 10823 (.nodo 6 10774 (.nodo 6 10666 .fin .fin) .fin) (.nodo 6 10831 .fin .fin))
        (.nodo 6 11003 (.nodo 6 10990 .fin .fin) (.nodo 6 11057 .fin .fin)))
      (.nodo 6 11666
        (.nodo 6 11471 (.nodo 6 11395 (.nodo 6 11375 .fin .fin) .fin) (.nodo 6 11479 .fin .fin))
        (.nodo 6 11719 (.nodo 6 11710 .fin .fin) (.nodo 6 11743 .fin .fin))))
    (.nodo 6 12322
      (.nodo 6 12115
        (.nodo 6 11953 (.nodo 6 11909 (.nodo 6 11894 .fin .fin) .fin) (.nodo 6 12023 .fin .fin))
        (.nodo 6 12254 (.nodo 6 12209 .fin .fin) (.nodo 6 12299 .fin .fin)))
      (.nodo 6 12559
        (.nodo 6 12487 (.nodo 6 12439 .fin .fin) (.nodo 6 12542 .fin .fin))
        (.nodo 6 12623 (.nodo 6 12565 .fin .fin) (.nodo 6 12659 .fin .fin))))))

private def t_fusion_libre_i_i_i_d : Tabla :=
  .nodo 6 8722 t_fusion_libre_i_i_i_d_i t_fusion_libre_i_i_i_d_d

private def t_fusion_libre_i_i_i : Tabla :=
  .nodo 6 3067 t_fusion_libre_i_i_i_i t_fusion_libre_i_i_i_d

private def t_fusion_libre_i_i_d_i_i : Tabla :=
  (.nodo 6 15242
  (.nodo 6 14005
    (.nodo 6 13319
      (.nodo 6 13118
        (.nodo 6 12983 (.nodo 6 12947 (.nodo 6 12926 .fin .fin) .fin) (.nodo 6 13087 .fin .fin))
        (.nodo 6 13255 (.nodo 6 13225 .fin .fin) (.nodo 6 13271 .fin .fin)))
      (.nodo 6 13649
        (.nodo 6 13591 (.nodo 6 13523 (.nodo 6 13331 .fin .fin) .fin) (.nodo 6 13639 .fin .fin))
        (.nodo 6 13843 (.nodo 6 13655 .fin .fin) (.nodo 6 13847 .fin .fin))))
    (.nodo 6 14446
      (.nodo 6 14303
        (.nodo 6 14279 (.nodo 6 14122 (.nodo 6 14087 .fin .fin) .fin) (.nodo 6 14302 .fin .fin))
        (.nodo 6 14329 (.nodo 6 14311 .fin .fin) (.nodo 6 14351 .fin .fin)))
      (.nodo 6 14972
        (.nodo 6 14851 (.nodo 6 14734 (.nodo 6 14707 .fin .fin) .fin) (.nodo 6 14927 .fin .fin))
        (.nodo 6 15119 (.nodo 6 15047 .fin .fin) (.nodo 6 15139 .fin .fin)))))
  (.nodo 6 16273
    (.nodo 6 15791
      (.nodo 6 15602
        (.nodo 6 15409 (.nodo 6 15391 (.nodo 6 15271 .fin .fin) .fin) (.nodo 6 15485 .fin .fin))
        (.nodo 6 15679 (.nodo 6 15635 .fin .fin) (.nodo 6 15694 .fin .fin)))
      (.nodo 6 16099
        (.nodo 6 15890 (.nodo 6 15845 (.nodo 6 15797 .fin .fin) .fin) (.nodo 6 16039 .fin .fin))
        (.nodo 6 16121 (.nodo 6 16111 .fin .fin) (.nodo 6 16133 .fin .fin))))
    (.nodo 6 17135
      (.nodo 6 16655
        (.nodo 6 16510 (.nodo 6 16423 (.nodo 6 16327 .fin .fin) .fin) (.nodo 6 16639 .fin .fin))
        (.nodo 6 16943 (.nodo 6 16915 .fin .fin) (.nodo 6 17071 .fin .fin)))
      (.nodo 6 17477
        (.nodo 6 17239 (.nodo 6 17231 (.nodo 6 17201 .fin .fin) .fin) (.nodo 6 17315 .fin .fin))
        (.nodo 6 17713 (.nodo 6 17575 .fin .fin) (.nodo 6 17935 .fin .fin))))))

private def t_fusion_libre_i_i_d_i_d : Tabla :=
  (.nodo 6 22094
  (.nodo 6 19591
    (.nodo 6 18943
      (.nodo 6 18607
        (.nodo 6 18430 (.nodo 6 18119 (.nodo 6 18017 .fin .fin) .fin) (.nodo 6 18449 .fin .fin))
        (.nodo 6 18730 (.nodo 6 18671 .fin .fin) (.nodo 6 18910 .fin .fin)))
      (.nodo 6 19315
        (.nodo 6 19159 (.nodo 6 19150 (.nodo 6 19025 .fin .fin) .fin) (.nodo 6 19313 .fin .fin))
        (.nodo 6 19555 (.nodo 6 19342 .fin .fin) (.nodo 6 19567 .fin .fin))))
    (.nodo 6 20819
      (.nodo 6 20287
        (.nodo 6 20095 (.nodo 6 19747 (.nodo 6 19726 .fin .fin) .fin) (.nodo 6 20131 .fin .fin))
        (.nodo 6 20401 (.nodo 6 20305 .fin .fin) (.nodo 6 20671 .fin .fin)))
      (.nodo 6 21391
        (.nodo 6 21089 (.nodo 6 21031 (.nodo 6 21007 .fin .fin) .fin) (.nodo 6 21305 .fin .fin))
        (.nodo 6 21871 (.nodo 6 21737 .fin .fin) (.nodo 6 21967 .fin .fin)))))
  (.nodo 6 25294
    (.nodo 6 23471
      (.nodo 6 23059
        (.nodo 6 22499 (.nodo 6 22255 (.nodo 6 22183 .fin .fin) .fin) (.nodo 6 23039 .fin .fin))
        (.nodo 6 23177 (.nodo 6 23089 .fin .fin) (.nodo 6 23329 .fin .fin)))
      (.nodo 6 24487
        (.nodo 6 24265 (.nodo 6 24103 (.nodo 6 23545 .fin .fin) .fin) (.nodo 6 24401 .fin .fin))
        (.nodo 6 24874 (.nodo 6 24841 .fin .fin) (.nodo 6 25054 .fin .fin))))
    (.nodo 6 26575
      (.nodo 6 25870
        (.nodo 6 25609 (.nodo 6 25459 (.nodo 6 25295 .fin .fin) .fin) (.nodo 6 25699 .fin .fin))
        (.nodo 6 26239 (.nodo 6 25993 .fin .fin) (.nodo 6 26275 .fin .fin)))
      (.nodo 6 28001
        (.nodo 6 27281 (.nodo 6 26815 .fin .fin) (.nodo 6 27731 .fin .fin))
        (.nodo 6 28649 (.nodo 6 28361 .fin .fin) (.nodo 6 29225 .fin .fin))))))

private def t_fusion_libre_i_i_d_i : Tabla :=
  .nodo 6 18001 t_fusion_libre_i_i_d_i_i t_fusion_libre_i_i_d_i_d

private def t_fusion_libre_i_i_d_d_i : Tabla :=
  (.nodo 7 3527
  (.nodo 7 2101
    (.nodo 6 36617
      (.nodo 6 31145
        (.nodo 6 30865 (.nodo 6 30241 (.nodo 6 29701 .fin .fin) .fin) (.nodo 6 30961 .fin .fin))
        (.nodo 6 32777 (.nodo 6 31537 .fin .fin) (.nodo 6 34225 .fin .fin)))
      (.nodo 6 38441
        (.nodo 6 37577 (.nodo 6 37217 (.nodo 6 36947 .fin .fin) .fin) (.nodo 6 38057 .fin .fin))
        (.nodo 7 2059 (.nodo 6 39209 .fin .fin) (.nodo 7 2099 .fin .fin))))
    (.nodo 7 2782
      (.nodo 7 2443
        (.nodo 7 2300 (.nodo 7 2129 (.nodo 7 2128 .fin .fin) .fin) (.nodo 7 2357 .fin .fin))
        (.nodo 7 2719 (.nodo 7 2542 .fin .fin) (.nodo 7 2720 .fin .fin)))
      (.nodo 7 3308
        (.nodo 7 3061 (.nodo 7 3043 (.nodo 7 2987 .fin .fin) .fin) (.nodo 7 3080 .fin .fin))
        (.nodo 7 3328 (.nodo 7 3310 .fin .fin) (.nodo 7 3499 .fin .fin)))))
  (.nodo 7 4525
    (.nodo 7 3899
      (.nodo 7 3796
        (.nodo 7 3628 (.nodo 7 3592 (.nodo 7 3568 .fin .fin) .fin) (.nodo 7 3632 .fin .fin))
        (.nodo 7 3871 (.nodo 7 3869 .fin .fin) (.nodo 7 3872 .fin .fin)))
      (.nodo 7 4297
        (.nodo 7 4259 (.nodo 7 4000 (.nodo 7 3952 .fin .fin) .fin) (.nodo 7 4295 .fin .fin))
        (.nodo 7 4349 (.nodo 7 4321 .fin .fin) (.nodo 7 4355 .fin .fin))))
    (.nodo 7 5000
      (.nodo 7 4715
        (.nodo 7 4654 (.nodo 7 4601 (.nodo 7 4540 .fin .fin) .fin) (.nodo 7 4711 .fin .fin))
        (.nodo 7 4847 (.nodo 7 4835 .fin .fin) (.nodo 7 4907 .fin .fin)))
      (.nodo 7 5140
        (.nodo 7 5080 (.nodo 7 5077 (.nodo 7 5032 .fin .fin) .fin) (.nodo 7 5083 .fin .fin))
        (.nodo 7 5405 (.nodo 7 5167 .fin .fin) (.nodo 7 5431 .fin .fin))))))

private def t_fusion_libre_i_i_d_d_d : Tabla :=
  (.nodo 7 7144
  (.nodo 7 6407
    (.nodo 7 5891
      (.nodo 7 5756
        (.nodo 7 5576 (.nodo 7 5539 (.nodo 7 5515 .fin .fin) .fin) (.nodo 7 5717 .fin .fin))
        (.nodo 7 5887 (.nodo 7 5869 .fin .fin) (.nodo 7 5888 .fin .fin)))
      (.nodo 7 6247
        (.nodo 7 6124 (.nodo 7 5974 (.nodo 7 5927 .fin .fin) .fin) (.nodo 7 6215 .fin .fin))
        (.nodo 7 6296 (.nodo 7 6295 .fin .fin) (.nodo 7 6334 .fin .fin))))
    (.nodo 7 6688
      (.nodo 7 6535
        (.nodo 7 6523 (.nodo 7 6455 (.nodo 7 6448 .fin .fin) .fin) (.nodo 7 6527 .fin .fin))
        (.nodo 7 6619 (.nodo 7 6617 .fin .fin) (.nodo 7 6622 .fin .fin)))
      (.nodo 7 7015
        (.nodo 7 6863 (.nodo 7 6791 (.nodo 7 6727 .fin .fin) .fin) (.nodo 7 6952 .fin .fin))
        (.nodo 7 7070 (.nodo 7 7016 .fin .fin) (.nodo 7 7096 .fin .fin)))))
  (.nodo 7 7921
    (.nodo 7 7511
      (.nodo 7 7219
        (.nodo 7 7192 (.nodo 7 7187 (.nodo 7 7175 .fin .fin) .fin) (.nodo 7 7198 .fin .fin))
        (.nodo 7 7432 (.nodo 7 7271 .fin .fin) (.nodo 7 7483 .fin .fin)))
      (.nodo 7 7868
        (.nodo 7 7663 (.nodo 7 7592 (.nodo 7 7541 .fin .fin) .fin) (.nodo 7 7739 .fin .fin))
        (.nodo 7 7880 (.nodo 7 7873 .fin .fin) (.nodo 7 7918 .fin .fin))))
    (.nodo 7 8311
      (.nodo 7 8167
        (.nodo 7 8093 (.nodo 7 8008 (.nodo 7 7936 .fin .fin) .fin) (.nodo 7 8161 .fin .fin))
        (.nodo 7 8231 (.nodo 7 8227 .fin .fin) (.nodo 7 8258 .fin .fin)))
      (.nodo 7 8408
        (.nodo 7 8351 (.nodo 7 8347 .fin .fin) (.nodo 7 8404 .fin .fin))
        (.nodo 7 8579 (.nodo 7 8512 .fin .fin) (.nodo 7 8591 .fin .fin))))))

private def t_fusion_libre_i_i_d_d : Tabla :=
  .nodo 7 5512 t_fusion_libre_i_i_d_d_i t_fusion_libre_i_i_d_d_d

private def t_fusion_libre_i_i_d : Tabla :=
  .nodo 6 29539 t_fusion_libre_i_i_d_i t_fusion_libre_i_i_d_d

private def t_fusion_libre_i_i : Tabla :=
  .nodo 6 12719 t_fusion_libre_i_i_i t_fusion_libre_i_i_d

private def t_fusion_libre_i_d_i_i_i : Tabla :=
  (.nodo 7 9817
  (.nodo 7 9283
    (.nodo 7 8960
      (.nodo 7 8807
        (.nodo 7 8737 (.nodo 7 8699 (.nodo 7 8665 .fin .fin) .fin) (.nodo 7 8798 .fin .fin))
        (.nodo 7 8843 (.nodo 7 8840 .fin .fin) (.nodo 7 8939 .fin .fin)))
      (.nodo 7 9160
        (.nodo 7 9133 (.nodo 7 9088 (.nodo 7 9016 .fin .fin) .fin) (.nodo 7 9154 .fin .fin))
        (.nodo 7 9241 (.nodo 7 9230 .fin .fin) (.nodo 7 9271 .fin .fin))))
    (.nodo 7 9623
      (.nodo 7 9431
        (.nodo 7 9335 (.nodo 7 9307 (.nodo 7 9284 .fin .fin) .fin) (.nodo 7 9379 .fin .fin))
        (.nodo 7 9551 (.nodo 7 9512 .fin .fin) (.nodo 7 9595 .fin .fin)))
      (.nodo 7 9716
        (.nodo 7 9695 (.nodo 7 9694 (.nodo 7 9689 .fin .fin) .fin) (.nodo 7 9704 .fin .fin))
        (.nodo 7 9784 (.nodo 7 9745 .fin .fin) (.nodo 7 9787 .fin .fin)))))
  (.nodo 7 10423
    (.nodo 7 10171
      (.nodo 7 10013
        (.nodo 7 9952 (.nodo 7 9851 (.nodo 7 9832 .fin .fin) .fin) (.nodo 7 9973 .fin .fin))
        (.nodo 7 10094 (.nodo 7 10055 .fin .fin) (.nodo 7 10102 .fin .fin)))
      (.nodo 7 10295
        (.nodo 7 10219 (.nodo 7 10193 (.nodo 7 10180 .fin .fin) .fin) (.nodo 7 10283 .fin .fin))
        (.nodo 7 10375 (.nodo 7 10318 .fin .fin) (.nodo 7 10400 .fin .fin))))
    (.nodo 7 10733
      (.nodo 7 10606
        (.nodo 7 10513 (.nodo 7 10445 (.nodo 7 10427 .fin .fin) .fin) (.nodo 7 10580 .fin .fin))
        (.nodo 7 10709 (.nodo 7 10681 .fin .fin) (.nodo 7 10727 .fin .fin)))
      (.nodo 7 10811
        (.nodo 7 10783 (.nodo 7 10750 (.nodo 7 10744 .fin .fin) .fin) (.nodo 7 10784 .fin .fin))
        (.nodo 7 10919 (.nodo 7 10909 .fin .fin) (.nodo 7 11047 .fin .fin))))))

private def t_fusion_libre_i_d_i_i_d : Tabla :=
  (.nodo 7 12200
  (.nodo 7 11675
    (.nodo 7 11336
      (.nodo 7 11219
        (.nodo 7 11129 (.nodo 7 11128 (.nodo 7 11092 .fin .fin) .fin) (.nodo 7 11203 .fin .fin))
        (.nodo 7 11294 (.nodo 7 11246 .fin .fin) (.nodo 7 11309 .fin .fin)))
      (.nodo 7 11519
        (.nodo 7 11473 (.nodo 7 11453 (.nodo 7 11435 .fin .fin) .fin) (.nodo 7 11513 .fin .fin))
        (.nodo 7 11560 (.nodo 7 11552 .fin .fin) (.nodo 7 11671 .fin .fin))))
    (.nodo 7 11939
      (.nodo 7 11821
        (.nodo 7 11743 (.nodo 7 11732 (.nodo 7 11704 .fin .fin) .fin) (.nodo 7 11791 .fin .fin))
        (.nodo 7 11863 (.nodo 7 11857 .fin .fin) (.nodo 7 11908 .fin .fin)))
      (.nodo 7 12104
        (.nodo 7 12029 (.nodo 7 12019 (.nodo 7 11971 .fin .fin) .fin) (.nodo 7 12065 .fin .fin))
        (.nodo 7 12124 (.nodo 7 12119 .fin .fin) (.nodo 7 12167 .fin .fin)))))
  (.nodo 7 12833
    (.nodo 7 12448
      (.nodo 7 12347
        (.nodo 7 12281 (.nodo 7 12247 (.nodo 7 12208 .fin .fin) .fin) (.nodo 7 12289 .fin .fin))
        (.nodo 7 12431 (.nodo 7 12427 .fin .fin) (.nodo 7 12433 .fin .fin)))
      (.nodo 7 12587
        (.nodo 7 12515 (.nodo 7 12472 (.nodo 7 12461 .fin .fin) .fin) (.nodo 7 12539 .fin .fin))
        (.nodo 7 12647 (.nodo 7 12638 .fin .fin) (.nodo 7 12752 .fin .fin))))
    (.nodo 7 13168
      (.nodo 7 12937
        (.nodo 7 12929 (.nodo 7 12925 (.nodo 7 12844 .fin .fin) .fin) (.nodo 7 12931 .fin .fin))
        (.nodo 7 13039 (.nodo 7 13028 .fin .fin) (.nodo 7 13111 .fin .fin)))
      (.nodo 7 13288
        (.nodo 7 13201 (.nodo 7 13181 (.nodo 7 13175 .fin .fin) .fin) (.nodo 7 13216 .fin .fin))
        (.nodo 7 13303 (.nodo 7 13294 .fin .fin) (.nodo 7 13352 .fin .fin))))))

private def t_fusion_libre_i_d_i_i : Tabla :=
  .nodo 7 11083 t_fusion_libre_i_d_i_i_i t_fusion_libre_i_d_i_i_d

private def t_fusion_libre_i_d_i_d_i : Tabla :=
  (.nodo 7 14567
  (.nodo 7 13963
    (.nodo 7 13663
      (.nodo 7 13523
        (.nodo 7 13463 (.nodo 7 13448 (.nodo 7 13411 .fin .fin) .fin) (.nodo 7 13481 .fin .fin))
        (.nodo 7 13583 (.nodo 7 13559 .fin .fin) (.nodo 7 13655 .fin .fin)))
      (.nodo 7 13819
        (.nodo 7 13712 (.nodo 7 13676 (.nodo 7 13667 .fin .fin) .fin) (.nodo 7 13816 .fin .fin))
        (.nodo 7 13867 (.nodo 7 13835 .fin .fin) (.nodo 7 13891 .fin .fin))))
    (.nodo 7 14252
      (.nodo 7 14135
        (.nodo 7 14048 (.nodo 7 14000 (.nodo 7 13984 .fin .fin) .fin) (.nodo 7 14060 .fin .fin))
        (.nodo 7 14197 (.nodo 7 14177 .fin .fin) (.nodo 7 14251 .fin .fin)))
      (.nodo 7 14387
        (.nodo 7 14383 (.nodo 7 14368 (.nodo 7 14320 .fin .fin) .fin) (.nodo 7 14384 .fin .fin))
        (.nodo 7 14503 (.nodo 7 14455 .fin .fin) (.nodo 7 14507 .fin .fin)))))
  (.nodo 7 15040
    (.nodo 7 14927
      (.nodo 7 14713
        (.nodo 7 14659 (.nodo 7 14621 (.nodo 7 14576 .fin .fin) .fin) (.nodo 7 14711 .fin .fin))
        (.nodo 7 14777 (.nodo 7 14755 .fin .fin) (.nodo 7 14816 .fin .fin)))
      (.nodo 7 15019
        (.nodo 7 15007 (.nodo 7 14977 (.nodo 7 14971 .fin .fin) .fin) (.nodo 7 15008 .fin .fin))
        (.nodo 7 15031 (.nodo 7 15023 .fin .fin) (.nodo 7 15032 .fin .fin))))
    (.nodo 7 15301
      (.nodo 7 15107
        (.nodo 7 15083 (.nodo 7 15080 (.nodo 7 15049 .fin .fin) .fin) (.nodo 7 15097 .fin .fin))
        (.nodo 7 15215 (.nodo 7 15143 .fin .fin) (.nodo 7 15287 .fin .fin)))
      (.nodo 7 15545
        (.nodo 7 15436 (.nodo 7 15367 (.nodo 7 15355 .fin .fin) .fin) (.nodo 7 15475 .fin .fin))
        (.nodo 7 15599 (.nodo 7 15580 .fin .fin) (.nodo 7 15656 .fin .fin))))))

private def t_fusion_libre_i_d_i_d_d : Tabla :=
  (.nodo 7 17056
  (.nodo 7 16295
    (.nodo 7 16000
      (.nodo 7 15835
        (.nodo 7 15787 (.nodo 7 15776 (.nodo 7 15769 .fin .fin) .fin) (.nodo 7 15791 .fin .fin))
        (.nodo 7 15868 (.nodo 7 15848 .fin .fin) (.nodo 7 15911 .fin .fin)))
      (.nodo 7 16187
        (.nodo 7 16087 (.nodo 7 16079 (.nodo 7 16003 .fin .fin) .fin) (.nodo 7 16120 .fin .fin))
        (.nodo 7 16235 (.nodo 7 16214 .fin .fin) (.nodo 7 16247 .fin .fin))))
    (.nodo 7 16768
      (.nodo 7 16505
        (.nodo 7 16408 (.nodo 7 16381 (.nodo 7 16351 .fin .fin) .fin) (.nodo 7 16463 .fin .fin))
        (.nodo 7 16574 (.nodo 7 16520 .fin .fin) (.nodo 7 16729 .fin .fin)))
      (.nodo 7 16862
        (.nodo 7 16828 (.nodo 7 16799 (.nodo 7 16769 .fin .fin) .fin) (.nodo 7 16840 .fin .fin))
        (.nodo 7 16871 (.nodo 7 16867 .fin .fin) (.nodo 7 16951 .fin .fin)))))
  (.nodo 7 17483
    (.nodo 7 17245
      (.nodo 7 17179
        (.nodo 7 17143 (.nodo 7 17093 (.nodo 7 17063 .fin .fin) .fin) (.nodo 7 17152 .fin .fin))
        (.nodo 7 17207 (.nodo 7 17191 .fin .fin) (.nodo 7 17219 .fin .fin)))
      (.nodo 7 17368
        (.nodo 7 17303 (.nodo 7 17275 (.nodo 7 17267 .fin .fin) .fin) (.nodo 7 17335 .fin .fin))
        (.nodo 7 17419 (.nodo 7 17384 .fin .fin) (.nodo 7 17447 .fin .fin))))
    (.nodo 7 17731
      (.nodo 7 17615
        (.nodo 7 17579 (.nodo 7 17527 (.nodo 7 17497 .fin .fin) .fin) (.nodo 7 17591 .fin .fin))
        (.nodo 7 17644 (.nodo 7 17623 .fin .fin) (.nodo 7 17672 .fin .fin)))
      (.nodo 7 17839
        (.nodo 7 17785 (.nodo 7 17735 .fin .fin) (.nodo 7 17800 .fin .fin))
        (.nodo 7 17864 (.nodo 7 17843 .fin .fin) (.nodo 7 17951 .fin .fin))))))

private def t_fusion_libre_i_d_i_d : Tabla :=
  .nodo 7 15737 t_fusion_libre_i_d_i_d_i t_fusion_libre_i_d_i_d_d

private def t_fusion_libre_i_d_i : Tabla :=
  .nodo 7 13388 t_fusion_libre_i_d_i_i t_fusion_libre_i_d_i_d

private def t_fusion_libre_i_d_d_i_i : Tabla :=
  (.nodo 7 19475
  (.nodo 7 18839
    (.nodo 7 18449
      (.nodo 7 18173
        (.nodo 7 18055 (.nodo 7 18035 (.nodo 7 17968 .fin .fin) .fin) (.nodo 7 18113 .fin .fin))
        (.nodo 7 18304 (.nodo 7 18295 .fin .fin) (.nodo 7 18401 .fin .fin)))
      (.nodo 7 18691
        (.nodo 7 18664 (.nodo 7 18659 (.nodo 7 18583 .fin .fin) .fin) (.nodo 7 18679 .fin .fin))
        (.nodo 7 18707 (.nodo 7 18703 .fin .fin) (.nodo 7 18731 .fin .fin))))
    (.nodo 7 19171
      (.nodo 7 18989
        (.nodo 7 18935 (.nodo 7 18848 (.nodo 7 18847 .fin .fin) .fin) (.nodo 7 18973 .fin .fin))
        (.nodo 7 19033 (.nodo 7 19015 .fin .fin) (.nodo 7 19079 .fin .fin)))
      (.nodo 7 19339
        (.nodo 7 19195 (.nodo 7 19183 (.nodo 7 19175 .fin .fin) .fin) (.nodo 7 19336 .fin .fin))
        (.nodo 7 19421 (.nodo 7 19400 .fin .fin) (.nodo 7 19459 .fin .fin)))))
  (.nodo 7 20320
    (.nodo 7 19997
      (.nodo 7 19883
        (.nodo 7 19675 (.nodo 7 19672 (.nodo 7 19631 .fin .fin) .fin) (.nodo 7 19879 .fin .fin))
        (.nodo 7 19907 (.nodo 7 19888 .fin .fin) (.nodo 7 19979 .fin .fin)))
      (.nodo 7 20251
        (.nodo 7 20075 (.nodo 7 20071 (.nodo 7 20044 .fin .fin) .fin) (.nodo 7 20203 .fin .fin))
        (.nodo 7 20285 (.nodo 7 20284 .fin .fin) (.nodo 7 20296 .fin .fin))))
    (.nodo 7 20731
      (.nodo 7 20483
        (.nodo 7 20459 (.nodo 7 20431 (.nodo 7 20387 .fin .fin) .fin) (.nodo 7 20476 .fin .fin))
        (.nodo 7 20615 (.nodo 7 20551 .fin .fin) (.nodo 7 20635 .fin .fin)))
      (.nodo 7 20839
        (.nodo 7 20795 (.nodo 7 20771 (.nodo 7 20759 .fin .fin) .fin) (.nodo 7 20824 .fin .fin))
        (.nodo 7 21016 (.nodo 7 20860 .fin .fin) (.nodo 7 21131 .fin .fin))))))

private def t_fusion_libre_i_d_d_i_d : Tabla :=
  (.nodo 7 22735
  (.nodo 7 21943
    (.nodo 7 21523
      (.nodo 7 21455
        (.nodo 7 21419 (.nodo 7 21400 (.nodo 7 21373 .fin .fin) .fin) (.nodo 7 21427 .fin .fin))
        (.nodo 7 21499 (.nodo 7 21467 .fin .fin) (.nodo 7 21511 .fin .fin)))
      (.nodo 7 21760
        (.nodo 7 21691 (.nodo 7 21587 (.nodo 7 21527 .fin .fin) .fin) (.nodo 7 21736 .fin .fin))
        (.nodo 7 21859 (.nodo 7 21763 .fin .fin) (.nodo 7 21931 .fin .fin))))
    (.nodo 7 22391
      (.nodo 7 22120
        (.nodo 7 22061 (.nodo 7 22039 (.nodo 7 21947 .fin .fin) .fin) (.nodo 7 22091 .fin .fin))
        (.nodo 7 22277 (.nodo 7 22231 .fin .fin) (.nodo 7 22375 .fin .fin)))
      (.nodo 7 22615
        (.nodo 7 22571 (.nodo 7 22507 (.nodo 7 22483 .fin .fin) .fin) (.nodo 7 22600 .fin .fin))
        (.nodo 7 22696 (.nodo 7 22679 .fin .fin) (.nodo 7 22709 .fin .fin)))))
  (.nodo 7 23947
    (.nodo 7 23299
      (.nodo 7 22951
        (.nodo 7 22907 (.nodo 7 22843 (.nodo 7 22795 .fin .fin) .fin) (.nodo 7 22912 .fin .fin))
        (.nodo 7 23087 (.nodo 7 22984 .fin .fin) (.nodo 7 23228 .fin .fin)))
      (.nodo 7 23687
        (.nodo 7 23519 (.nodo 7 23479 (.nodo 7 23335 .fin .fin) .fin) (.nodo 7 23671 .fin .fin))
        (.nodo 7 23815 (.nodo 7 23768 .fin .fin) (.nodo 7 23911 .fin .fin))))
    (.nodo 7 24379
      (.nodo 7 24199
        (.nodo 7 24149 (.nodo 7 24061 (.nodo 7 24059 .fin .fin) .fin) (.nodo 7 24167 .fin .fin))
        (.nodo 7 24215 (.nodo 7 24200 .fin .fin) (.nodo 7 24301 .fin .fin)))
      (.nodo 7 24547
        (.nodo 7 24491 (.nodo 7 24451 .fin .fin) (.nodo 7 24517 .fin .fin))
        (.nodo 7 24635 (.nodo 7 24571 .fin .fin) (.nodo 7 24683 .fin .fin))))))

private def t_fusion_libre_i_d_d_i : Tabla :=
  .nodo 7 21277 t_fusion_libre_i_d_d_i_i t_fusion_libre_i_d_d_i_d

private def t_fusion_libre_i_d_d_d_i : Tabla :=
  (.nodo 7 26965
  (.nodo 7 25703
    (.nodo 7 25171
      (.nodo 7 24959
        (.nodo 7 24832 (.nodo 7 24827 (.nodo 7 24787 .fin .fin) .fin) (.nodo 7 24955 .fin .fin))
        (.nodo 7 25099 (.nodo 7 24983 .fin .fin) (.nodo 7 25147 .fin .fin)))
      (.nodo 7 25373
        (.nodo 7 25243 (.nodo 7 25237 (.nodo 7 25216 .fin .fin) .fin) (.nodo 7 25327 .fin .fin))
        (.nodo 7 25531 (.nodo 7 25415 .fin .fin) (.nodo 7 25607 .fin .fin))))
    (.nodo 7 26363
      (.nodo 7 26024
        (.nodo 7 25859 (.nodo 7 25847 (.nodo 7 25813 .fin .fin) .fin) (.nodo 7 25975 .fin .fin))
        (.nodo 7 26167 (.nodo 7 26047 .fin .fin) (.nodo 7 26188 .fin .fin)))
      (.nodo 7 26623
        (.nodo 7 26581 (.nodo 7 26428 (.nodo 7 26395 .fin .fin) .fin) (.nodo 7 26587 .fin .fin))
        (.nodo 7 26755 (.nodo 7 26695 .fin .fin) (.nodo 7 26903 .fin .fin)))))
  (.nodo 7 28903
    (.nodo 7 27544
      (.nodo 7 27271
        (.nodo 7 27179 (.nodo 7 27004 (.nodo 7 26968 .fin .fin) .fin) (.nodo 7 27239 .fin .fin))
        (.nodo 7 27367 (.nodo 7 27304 .fin .fin) (.nodo 7 27391 .fin .fin)))
      (.nodo 7 28039
        (.nodo 7 28007 (.nodo 7 27911 (.nodo 7 27775 .fin .fin) .fin) (.nodo 7 28027 .fin .fin))
        (.nodo 7 28423 (.nodo 7 28415 .fin .fin) (.nodo 7 28739 .fin .fin))))
    (.nodo 7 30143
      (.nodo 7 29351
        (.nodo 7 29333 (.nodo 7 29287 (.nodo 7 28973 .fin .fin) .fin) (.nodo 7 29335 .fin .fin))
        (.nodo 7 29431 (.nodo 7 29387 .fin .fin) (.nodo 7 29621 .fin .fin)))
      (.nodo 7 30823
        (.nodo 7 30583 (.nodo 7 30431 (.nodo 7 30197 .fin .fin) .fin) (.nodo 7 30673 .fin .fin))
        (.nodo 7 31007 (.nodo 7 30967 .fin .fin) (.nodo 7 31213 .fin .fin))))))

private def t_fusion_libre_i_d_d_d_d : Tabla :=
  (.nodo 7 36763
  (.nodo 7 33383
    (.nodo 7 32323
      (.nodo 7 31999
        (.nodo 7 31699 (.nodo 7 31547 (.nodo 7 31511 .fin .fin) .fin) (.nodo 7 31933 .fin .fin))
        (.nodo 7 32117 (.nodo 7 32087 .fin .fin) (.nodo 7 32311 .fin .fin)))
      (.nodo 7 32951
        (.nodo 7 32807 (.nodo 7 32509 (.nodo 7 32419 .fin .fin) .fin) (.nodo 7 32927 .fin .fin))
        (.nodo 7 32995 (.nodo 7 32971 .fin .fin) (.nodo 7 33275 .fin .fin))))
    (.nodo 7 35131
      (.nodo 7 34559
        (.nodo 7 34007 (.nodo 7 33749 (.nodo 7 33575 .fin .fin) .fin) (.nodo 7 34039 .fin .fin))
        (.nodo 7 34871 (.nodo 7 34615 .fin .fin) (.nodo 7 34999 .fin .fin)))
      (.nodo 7 35879
        (.nodo 7 35359 (.nodo 7 35207 (.nodo 7 35191 .fin .fin) .fin) (.nodo 7 35683 .fin .fin))
        (.nodo 7 36599 (.nodo 7 36155 .fin .fin) (.nodo 7 36731 .fin .fin)))))
  (.nodo 7 40181
    (.nodo 7 38779
      (.nodo 7 38071
        (.nodo 7 37627 (.nodo 7 37589 (.nodo 7 36967 .fin .fin) .fin) (.nodo 7 37943 .fin .fin))
        (.nodo 7 38549 (.nodo 7 38189 .fin .fin) (.nodo 7 38615 .fin .fin)))
      (.nodo 7 39413
        (.nodo 7 39355 (.nodo 7 39047 (.nodo 7 39029 .fin .fin) .fin) (.nodo 7 39359 .fin .fin))
        (.nodo 7 39863 (.nodo 7 39839 .fin .fin) (.nodo 7 39911 .fin .fin))))
    (.nodo 8 6484
      (.nodo 8 6443
        (.nodo 8 6385 (.nodo 8 6305 (.nodo 7 40223 .fin .fin) .fin) (.nodo 8 6389 .fin .fin))
        (.nodo 8 6446 (.nodo 8 6445 .fin .fin) (.nodo 8 6482 .fin .fin)))
      (.nodo 8 6788
        (.nodo 8 6712 (.nodo 8 6508 .fin .fin) (.nodo 8 6787 .fin .fin))
        (.nodo 8 6902 (.nodo 8 6901 .fin .fin) (.nodo 8 7034 .fin .fin))))))

private def t_fusion_libre_i_d_d_d : Tabla :=
  .nodo 7 31271 t_fusion_libre_i_d_d_d_i t_fusion_libre_i_d_d_d_d

private def t_fusion_libre_i_d_d : Tabla :=
  .nodo 7 24775 t_fusion_libre_i_d_d_i t_fusion_libre_i_d_d_d

private def t_fusion_libre_i_d : Tabla :=
  .nodo 7 17960 t_fusion_libre_i_d_i t_fusion_libre_i_d_d

private def t_fusion_libre_i : Tabla :=
  .nodo 7 8609 t_fusion_libre_i_i t_fusion_libre_i_d

private def t_fusion_libre_d_i_i_i_i : Tabla :=
  (.nodo 8 9926
  (.nodo 8 8804
    (.nodo 8 8056
      (.nodo 8 7627
        (.nodo 8 7354 (.nodo 8 7271 (.nodo 8 7270 .fin .fin) .fin) (.nodo 8 7625 .fin .fin))
        (.nodo 8 7726 (.nodo 8 7702 .fin .fin) (.nodo 8 7751 .fin .fin)))
      (.nodo 8 8402
        (.nodo 8 8309 (.nodo 8 8273 (.nodo 8 8161 .fin .fin) .fin) (.nodo 8 8347 .fin .fin))
        (.nodo 8 8482 (.nodo 8 8434 .fin .fin) (.nodo 8 8803 .fin .fin))))
    (.nodo 8 9371
      (.nodo 8 8978
        (.nodo 8 8843 (.nodo 8 8807 (.nodo 8 8806 .fin .fin) .fin) (.nodo 8 8914 .fin .fin))
        (.nodo 8 9241 (.nodo 8 9185 .fin .fin) (.nodo 8 9323 .fin .fin)))
      (.nodo 8 9698
        (.nodo 8 9443 (.nodo 8 9406 (.nodo 8 9374 .fin .fin) .fin) (.nodo 8 9451 .fin .fin))
        (.nodo 8 9850 (.nodo 8 9779 .fin .fin) (.nodo 8 9925 .fin .fin)))))
  (.nodo 8 10796
    (.nodo 8 10354
      (.nodo 8 10091
        (.nodo 8 9985 (.nodo 8 9931 (.nodo 8 9929 .fin .fin) .fin) (.nodo 8 10060 .fin .fin))
        (.nodo 8 10187 (.nodo 8 10108 .fin .fin) (.nodo 8 10348 .fin .fin)))
      (.nodo 8 10705
        (.nodo 8 10498 (.nodo 8 10418 (.nodo 8 10414 .fin .fin) .fin) (.nodo 8 10534 .fin .fin))
        (.nodo 8 10778 (.nodo 8 10777 .fin .fin) (.nodo 8 10781 .fin .fin))))
    (.nodo 8 11237
      (.nodo 8 10897
        (.nodo 8 10885 (.nodo 8 10852 (.nodo 8 10829 .fin .fin) .fin) (.nodo 8 10886 .fin .fin))
        (.nodo 8 10994 (.nodo 8 10924 .fin .fin) (.nodo 8 11030 .fin .fin)))
      (.nodo 8 11470
        (.nodo 8 11389 (.nodo 8 11320 (.nodo 8 11267 .fin .fin) .fin) (.nodo 8 11428 .fin .fin))
        (.nodo 8 11495 (.nodo 8 11494 .fin .fin) (.nodo 8 11566 .fin .fin))))))

private def t_fusion_libre_d_i_i_i_d : Tabla :=
  (.nodo 8 13051
  (.nodo 8 12353
    (.nodo 8 12001
      (.nodo 8 11881
        (.nodo 8 11857 (.nodo 8 11810 (.nodo 8 11617 .fin .fin) .fin) (.nodo 8 11876 .fin .fin))
        (.nodo 8 11932 (.nodo 8 11882 .fin .fin) (.nodo 8 11974 .fin .fin)))
      (.nodo 8 12242
        (.nodo 8 12187 (.nodo 8 12038 (.nodo 8 12004 .fin .fin) .fin) (.nodo 8 12200 .fin .fin))
        (.nodo 8 12341 (.nodo 8 12251 .fin .fin) (.nodo 8 12347 .fin .fin))))
    (.nodo 8 12868
      (.nodo 8 12562
        (.nodo 8 12470 (.nodo 8 12467 (.nodo 8 12358 .fin .fin) .fin) (.nodo 8 12521 .fin .fin))
        (.nodo 8 12632 (.nodo 8 12614 .fin .fin) (.nodo 8 12700 .fin .fin)))
      (.nodo 8 12997
        (.nodo 8 12965 (.nodo 8 12914 (.nodo 8 12887 .fin .fin) .fin) (.nodo 8 12967 .fin .fin))
        (.nodo 8 13019 (.nodo 8 12998 .fin .fin) (.nodo 8 13049 .fin .fin)))))
  (.nodo 8 13753
    (.nodo 8 13339
      (.nodo 8 13234
        (.nodo 8 13211 (.nodo 8 13106 (.nodo 8 13096 .fin .fin) .fin) (.nodo 8 13217 .fin .fin))
        (.nodo 8 13270 (.nodo 8 13265 .fin .fin) (.nodo 8 13316 .fin .fin)))
      (.nodo 8 13622
        (.nodo 8 13496 (.nodo 8 13423 (.nodo 8 13390 .fin .fin) .fin) (.nodo 8 13621 .fin .fin))
        (.nodo 8 13699 (.nodo 8 13660 .fin .fin) (.nodo 8 13700 .fin .fin))))
    (.nodo 8 14008
      (.nodo 8 13961
        (.nodo 8 13925 (.nodo 8 13862 (.nodo 8 13858 .fin .fin) .fin) (.nodo 8 13930 .fin .fin))
        (.nodo 8 13969 (.nodo 8 13963 .fin .fin) (.nodo 8 13978 .fin .fin)))
      (.nodo 8 14158
        (.nodo 8 14069 (.nodo 8 14044 (.nodo 8 14041 .fin .fin) .fin) (.nodo 8 14135 .fin .fin))
        (.nodo 8 14206 (.nodo 8 14179 .fin .fin) (.nodo 8 14252 .fin .fin))))))

private def t_fusion_libre_d_i_i_i : Tabla :=
  .nodo 8 11609 t_fusion_libre_d_i_i_i_i t_fusion_libre_d_i_i_i_d

private def t_fusion_libre_d_i_i_d_i : Tabla :=
  (.nodo 8 15503
  (.nodo 8 14855
    (.nodo 8 14618
      (.nodo 8 14534
        (.nodo 8 14468 (.nodo 8 14435 (.nodo 8 14434 .fin .fin) .fin) (.nodo 8 14476 .fin .fin))
        (.nodo 8 14614 (.nodo 8 14543 .fin .fin) (.nodo 8 14617 .fin .fin)))
      (.nodo 8 14726
        (.nodo 8 14675 (.nodo 8 14648 (.nodo 8 14620 .fin .fin) .fin) (.nodo 8 14681 .fin .fin))
        (.nodo 8 14777 (.nodo 8 14774 .fin .fin) (.nodo 8 14779 .fin .fin))))
    (.nodo 8 15226
      (.nodo 8 15115
        (.nodo 8 15083 (.nodo 8 15020 (.nodo 8 15001 .fin .fin) .fin) (.nodo 8 15097 .fin .fin))
        (.nodo 8 15118 (.nodo 8 15116 .fin .fin) (.nodo 8 15124 .fin .fin)))
      (.nodo 8 15388
        (.nodo 8 15257 (.nodo 8 15241 (.nodo 8 15233 .fin .fin) .fin) (.nodo 8 15298 .fin .fin))
        (.nodo 8 15425 (.nodo 8 15421 .fin .fin) (.nodo 8 15431 .fin .fin)))))
  (.nodo 8 16091
    (.nodo 8 15769
      (.nodo 8 15668
        (.nodo 8 15619 (.nodo 8 15577 (.nodo 8 15563 .fin .fin) .fin) (.nodo 8 15641 .fin .fin))
        (.nodo 8 15710 (.nodo 8 15683 .fin .fin) (.nodo 8 15746 .fin .fin)))
      (.nodo 8 16022
        (.nodo 8 15913 (.nodo 8 15850 (.nodo 8 15770 .fin .fin) .fin) (.nodo 8 16006 .fin .fin))
        (.nodo 8 16054 (.nodo 8 16045 .fin .fin) (.nodo 8 16078 .fin .fin))))
    (.nodo 8 16327
      (.nodo 8 16165
        (.nodo 8 16117 (.nodo 8 16115 (.nodo 8 16111 .fin .fin) .fin) (.nodo 8 16150 .fin .fin))
        (.nodo 8 16219 (.nodo 8 16217 .fin .fin) (.nodo 8 16259 .fin .fin)))
      (.nodo 8 16475
        (.nodo 8 16379 (.nodo 8 16364 (.nodo 8 16345 .fin .fin) .fin) (.nodo 8 16438 .fin .fin))
        (.nodo 8 16537 (.nodo 8 16493 .fin .fin) (.nodo 8 16561 .fin .fin))))))

private def t_fusion_libre_d_i_i_d_d : Tabla :=
  (.nodo 8 17542
  (.nodo 8 17051
    (.nodo 8 16754
      (.nodo 8 16625
        (.nodo 8 16583 (.nodo 8 16574 (.nodo 8 16571 .fin .fin) .fin) (.nodo 8 16621 .fin .fin))
        (.nodo 8 16694 (.nodo 8 16690 .fin .fin) (.nodo 8 16729 .fin .fin)))
      (.nodo 8 16915
        (.nodo 8 16898 (.nodo 8 16846 (.nodo 8 16805 .fin .fin) .fin) (.nodo 8 16900 .fin .fin))
        (.nodo 8 16964 (.nodo 8 16942 .fin .fin) (.nodo 8 16975 .fin .fin))))
    (.nodo 8 17270
      (.nodo 8 17210
        (.nodo 8 17206 (.nodo 8 17153 (.nodo 8 17114 .fin .fin) .fin) (.nodo 8 17209 .fin .fin))
        (.nodo 8 17236 (.nodo 8 17218 .fin .fin) (.nodo 8 17269 .fin .fin)))
      (.nodo 8 17413
        (.nodo 8 17371 (.nodo 8 17305 (.nodo 8 17284 .fin .fin) .fin) (.nodo 8 17402 .fin .fin))
        (.nodo 8 17507 (.nodo 8 17485 .fin .fin) (.nodo 8 17513 .fin .fin)))))
  (.nodo 8 18023
    (.nodo 8 17897
      (.nodo 8 17687
        (.nodo 8 17662 (.nodo 8 17615 (.nodo 8 17554 .fin .fin) .fin) (.nodo 8 17665 .fin .fin))
        (.nodo 8 17786 (.nodo 8 17732 .fin .fin) (.nodo 8 17851 .fin .fin)))
      (.nodo 8 17956
        (.nodo 8 17933 (.nodo 8 17924 (.nodo 8 17923 .fin .fin) .fin) (.nodo 8 17947 .fin .fin))
        (.nodo 8 17978 (.nodo 8 17957 .fin .fin) (.nodo 8 18022 .fin .fin))))
    (.nodo 8 18371
      (.nodo 8 18190
        (.nodo 8 18098 (.nodo 8 18059 (.nodo 8 18029 .fin .fin) .fin) (.nodo 8 18179 .fin .fin))
        (.nodo 8 18259 (.nodo 8 18203 .fin .fin) (.nodo 8 18265 .fin .fin)))
      (.nodo 8 18422
        (.nodo 8 18374 (.nodo 8 18373 .fin .fin) (.nodo 8 18419 .fin .fin))
        (.nodo 8 18482 (.nodo 8 18434 .fin .fin) (.nodo 8 18509 .fin .fin))))))

private def t_fusion_libre_d_i_i_d : Tabla :=
  .nodo 8 16570 t_fusion_libre_d_i_i_d_i t_fusion_libre_d_i_i_d_d

private def t_fusion_libre_d_i_i : Tabla :=
  .nodo 8 14306 t_fusion_libre_d_i_i_i t_fusion_libre_d_i_i_d

private def t_fusion_libre_d_i_d_i_i : Tabla :=
  (.nodo 8 19585
  (.nodo 8 19033
    (.nodo 8 18761
      (.nodo 8 18650
        (.nodo 8 18647 (.nodo 8 18641 (.nodo 8 18538 .fin .fin) .fin) (.nodo 8 18649 .fin .fin))
        (.nodo 8 18703 (.nodo 8 18692 .fin .fin) (.nodo 8 18743 .fin .fin)))
      (.nodo 8 18916
        (.nodo 8 18887 (.nodo 8 18881 (.nodo 8 18809 .fin .fin) .fin) (.nodo 8 18889 .fin .fin))
        (.nodo 8 18995 (.nodo 8 18986 .fin .fin) (.nodo 8 19003 .fin .fin))))
    (.nodo 8 19394
      (.nodo 8 19330
        (.nodo 8 19211 (.nodo 8 19085 (.nodo 8 19058 .fin .fin) .fin) (.nodo 8 19250 .fin .fin))
        (.nodo 8 19366 (.nodo 8 19345 .fin .fin) (.nodo 8 19369 .fin .fin)))
      (.nodo 8 19462
        (.nodo 8 19406 (.nodo 8 19405 (.nodo 8 19397 .fin .fin) .fin) (.nodo 8 19454 .fin .fin))
        (.nodo 8 19522 (.nodo 8 19517 .fin .fin) (.nodo 8 19559 .fin .fin)))))
  (.nodo 8 20030
    (.nodo 8 19783
      (.nodo 8 19684
        (.nodo 8 19667 (.nodo 8 19661 (.nodo 8 19606 .fin .fin) .fin) (.nodo 8 19670 .fin .fin))
        (.nodo 8 19714 (.nodo 8 19699 .fin .fin) (.nodo 8 19741 .fin .fin)))
      (.nodo 8 19867
        (.nodo 8 19802 (.nodo 8 19801 (.nodo 8 19795 .fin .fin) .fin) (.nodo 8 19810 .fin .fin))
        (.nodo 8 19922 (.nodo 8 19873 .fin .fin) (.nodo 8 19972 .fin .fin))))
    (.nodo 8 20285
      (.nodo 8 20215
        (.nodo 8 20138 (.nodo 8 20107 (.nodo 8 20065 .fin .fin) .fin) (.nodo 8 20183 .fin .fin))
        (.nodo 8 20222 (.nodo 8 20219 .fin .fin) (.nodo 8 20242 .fin .fin)))
      (.nodo 8 20453
        (.nodo 8 20363 (.nodo 8 20339 (.nodo 8 20300 .fin .fin) .fin) (.nodo 8 20375 .fin .fin))
        (.nodo 8 20507 (.nodo 8 20495 .fin .fin) (.nodo 8 20588 .fin .fin))))))

private def t_fusion_libre_d_i_d_i_d : Tabla :=
  (.nodo 8 21677
  (.nodo 8 21211
    (.nodo 8 20837
      (.nodo 8 20753
        (.nodo 8 20725 (.nodo 8 20669 (.nodo 8 20647 .fin .fin) .fin) (.nodo 8 20729 .fin .fin))
        (.nodo 8 20770 (.nodo 8 20755 .fin .fin) (.nodo 8 20801 .fin .fin)))
      (.nodo 8 20945
        (.nodo 8 20878 (.nodo 8 20857 (.nodo 8 20851 .fin .fin) .fin) (.nodo 8 20894 .fin .fin))
        (.nodo 8 21173 (.nodo 8 21049 .fin .fin) (.nodo 8 21202 .fin .fin))))
    (.nodo 8 21433
      (.nodo 8 21362
        (.nodo 8 21289 (.nodo 8 21266 (.nodo 8 21220 .fin .fin) .fin) (.nodo 8 21307 .fin .fin))
        (.nodo 8 21377 (.nodo 8 21370 .fin .fin) (.nodo 8 21382 .fin .fin)))
      (.nodo 8 21577
        (.nodo 8 21565 (.nodo 8 21526 (.nodo 8 21517 .fin .fin) .fin) (.nodo 8 21575 .fin .fin))
        (.nodo 8 21595 (.nodo 8 21581 .fin .fin) (.nodo 8 21619 .fin .fin)))))
  (.nodo 8 22159
    (.nodo 8 21889
      (.nodo 8 21821
        (.nodo 8 21761 (.nodo 8 21755 (.nodo 8 21703 .fin .fin) .fin) (.nodo 8 21775 .fin .fin))
        (.nodo 8 21851 (.nodo 8 21835 .fin .fin) (.nodo 8 21862 .fin .fin)))
      (.nodo 8 22067
        (.nodo 8 22019 (.nodo 8 21989 (.nodo 8 21901 .fin .fin) .fin) (.nodo 8 22066 .fin .fin))
        (.nodo 8 22091 (.nodo 8 22070 .fin .fin) (.nodo 8 22133 .fin .fin))))
    (.nodo 8 22529
      (.nodo 8 22297
        (.nodo 8 22262 (.nodo 8 22213 (.nodo 8 22166 .fin .fin) .fin) (.nodo 8 22271 .fin .fin))
        (.nodo 8 22375 (.nodo 8 22325 .fin .fin) (.nodo 8 22391 .fin .fin)))
      (.nodo 8 22574
        (.nodo 8 22547 (.nodo 8 22535 .fin .fin) (.nodo 8 22573 .fin .fin))
        (.nodo 8 22639 (.nodo 8 22625 .fin .fin) (.nodo 8 22646 .fin .fin))))))

private def t_fusion_libre_d_i_d_i : Tabla :=
  .nodo 8 20623 t_fusion_libre_d_i_d_i_i t_fusion_libre_d_i_d_i_d

private def t_fusion_libre_d_i_d_d_i : Tabla :=
  (.nodo 8 23687
  (.nodo 8 23095
    (.nodo 8 22982
      (.nodo 8 22822
        (.nodo 8 22777 (.nodo 8 22753 (.nodo 8 22738 .fin .fin) .fin) (.nodo 8 22802 .fin .fin))
        (.nodo 8 22918 (.nodo 8 22823 .fin .fin) (.nodo 8 22937 .fin .fin)))
      (.nodo 8 23033
        (.nodo 8 22999 (.nodo 8 22991 (.nodo 8 22987 .fin .fin) .fin) (.nodo 8 23011 .fin .fin))
        (.nodo 8 23051 (.nodo 8 23041 .fin .fin) (.nodo 8 23077 .fin .fin))))
    (.nodo 8 23549
      (.nodo 8 23315
        (.nodo 8 23251 (.nodo 8 23213 (.nodo 8 23099 .fin .fin) .fin) (.nodo 8 23279 .fin .fin))
        (.nodo 8 23347 (.nodo 8 23318 .fin .fin) (.nodo 8 23399 .fin .fin)))
      (.nodo 8 23653
        (.nodo 8 23614 (.nodo 8 23606 (.nodo 8 23605 .fin .fin) .fin) (.nodo 8 23641 .fin .fin))
        (.nodo 8 23675 (.nodo 8 23654 .fin .fin) (.nodo 8 23686 .fin .fin)))))
  (.nodo 8 24353
    (.nodo 8 24005
      (.nodo 8 23774
        (.nodo 8 23753 (.nodo 8 23710 (.nodo 8 23698 .fin .fin) .fin) (.nodo 8 23755 .fin .fin))
        (.nodo 8 23863 (.nodo 8 23809 .fin .fin) (.nodo 8 23867 .fin .fin)))
      (.nodo 8 24134
        (.nodo 8 24079 (.nodo 8 24046 (.nodo 8 24025 .fin .fin) .fin) (.nodo 8 24118 .fin .fin))
        (.nodo 8 24278 (.nodo 8 24226 .fin .fin) (.nodo 8 24281 .fin .fin))))
    (.nodo 8 24625
      (.nodo 8 24503
        (.nodo 8 24443 (.nodo 8 24418 (.nodo 8 24371 .fin .fin) .fin) (.nodo 8 24445 .fin .fin))
        (.nodo 8 24539 (.nodo 8 24527 .fin .fin) (.nodo 8 24593 .fin .fin)))
      (.nodo 8 24758
        (.nodo 8 24694 (.nodo 8 24679 (.nodo 8 24670 .fin .fin) .fin) (.nodo 8 24695 .fin .fin))
        (.nodo 8 24802 (.nodo 8 24775 .fin .fin) (.nodo 8 24805 .fin .fin))))))

private def t_fusion_libre_d_i_d_d_d : Tabla :=
  (.nodo 8 26098
  (.nodo 8 25537
    (.nodo 8 25213
      (.nodo 8 25094
        (.nodo 8 25057 (.nodo 8 24982 (.nodo 8 24935 .fin .fin) .fin) (.nodo 8 25093 .fin .fin))
        (.nodo 8 25138 (.nodo 8 25133 .fin .fin) (.nodo 8 25199 .fin .fin)))
      (.nodo 8 25486
        (.nodo 8 25307 (.nodo 8 25291 (.nodo 8 25225 .fin .fin) .fin) (.nodo 8 25399 .fin .fin))
        (.nodo 8 25522 (.nodo 8 25507 .fin .fin) (.nodo 8 25529 .fin .fin))))
    (.nodo 8 25855
      (.nodo 8 25715
        (.nodo 8 25651 (.nodo 8 25595 (.nodo 8 25591 .fin .fin) .fin) (.nodo 8 25673 .fin .fin))
        (.nodo 8 25811 (.nodo 8 25769 .fin .fin) (.nodo 8 25829 .fin .fin)))
      (.nodo 8 25999
        (.nodo 8 25913 (.nodo 8 25907 (.nodo 8 25901 .fin .fin) .fin) (.nodo 8 25927 .fin .fin))
        (.nodo 8 26003 (.nodo 8 26002 .fin .fin) (.nodo 8 26065 .fin .fin)))))
  (.nodo 8 26566
    (.nodo 8 26317
      (.nodo 8 26225
        (.nodo 8 26143 (.nodo 8 26134 (.nodo 8 26129 .fin .fin) .fin) (.nodo 8 26167 .fin .fin))
        (.nodo 8 26246 (.nodo 8 26245 .fin .fin) (.nodo 8 26291 .fin .fin)))
      (.nodo 8 26435
        (.nodo 8 26423 (.nodo 8 26395 (.nodo 8 26386 .fin .fin) .fin) (.nodo 8 26425 .fin .fin))
        (.nodo 8 26467 (.nodo 8 26455 .fin .fin) (.nodo 8 26521 .fin .fin))))
    (.nodo 8 26765
      (.nodo 8 26678
        (.nodo 8 26627 (.nodo 8 26603 (.nodo 8 26587 .fin .fin) .fin) (.nodo 8 26638 .fin .fin))
        (.nodo 8 26749 (.nodo 8 26681 .fin .fin) (.nodo 8 26758 .fin .fin)))
      (.nodo 8 26974
        (.nodo 8 26881 (.nodo 8 26870 .fin .fin) (.nodo 8 26927 .fin .fin))
        (.nodo 8 27041 (.nodo 8 27014 .fin .fin) (.nodo 8 27049 .fin .fin))))))

private def t_fusion_libre_d_i_d_d : Tabla :=
  .nodo 8 24859 t_fusion_libre_d_i_d_d_i t_fusion_libre_d_i_d_d_d

private def t_fusion_libre_d_i_d : Tabla :=
  .nodo 8 22711 t_fusion_libre_d_i_d_i t_fusion_libre_d_i_d_d

private def t_fusion_libre_d_i : Tabla :=
  .nodo 8 18521 t_fusion_libre_d_i_i t_fusion_libre_d_i_d

private def t_fusion_libre_d_d_i_i_i : Tabla :=
  (.nodo 8 28793
  (.nodo 8 27875
    (.nodo 8 27358
      (.nodo 8 27170
        (.nodo 8 27131 (.nodo 8 27109 (.nodo 8 27083 .fin .fin) .fin) (.nodo 8 27142 .fin .fin))
        (.nodo 8 27265 (.nodo 8 27217 .fin .fin) (.nodo 8 27286 .fin .fin)))
      (.nodo 8 27602
        (.nodo 8 27463 (.nodo 8 27430 (.nodo 8 27361 .fin .fin) .fin) (.nodo 8 27481 .fin .fin))
        (.nodo 8 27718 (.nodo 8 27691 .fin .fin) (.nodo 8 27853 .fin .fin))))
    (.nodo 8 28537
      (.nodo 8 28243
        (.nodo 8 28049 (.nodo 8 28045 (.nodo 8 28037 .fin .fin) .fin) (.nodo 8 28061 .fin .fin))
        (.nodo 8 28409 (.nodo 8 28265 .fin .fin) (.nodo 8 28523 .fin .fin)))
      (.nodo 8 28619
        (.nodo 8 28582 (.nodo 8 28550 (.nodo 8 28549 .fin .fin) .fin) (.nodo 8 28589 .fin .fin))
        (.nodo 8 28774 (.nodo 8 28763 .fin .fin) (.nodo 8 28775 .fin .fin)))))
  (.nodo 8 29857
    (.nodo 8 29305
      (.nodo 8 29083
        (.nodo 8 28963 (.nodo 8 28942 (.nodo 8 28891 .fin .fin) .fin) (.nodo 8 29009 .fin .fin))
        (.nodo 8 29149 (.nodo 8 29113 .fin .fin) (.nodo 8 29233 .fin .fin)))
      (.nodo 8 29539
        (.nodo 8 29513 (.nodo 8 29497 (.nodo 8 29353 .fin .fin) .fin) (.nodo 8 29521 .fin .fin))
        (.nodo 8 29819 (.nodo 8 29611 .fin .fin) (.nodo 8 29825 .fin .fin))))
    (.nodo 8 30541
      (.nodo 8 30187
        (.nodo 8 30113 (.nodo 8 29969 (.nodo 8 29921 .fin .fin) .fin) (.nodo 8 30155 .fin .fin))
        (.nodo 8 30307 (.nodo 8 30283 .fin .fin) (.nodo 8 30457 .fin .fin)))
      (.nodo 8 30923
        (.nodo 8 30691 (.nodo 8 30689 (.nodo 8 30581 .fin .fin) .fin) (.nodo 8 30827 .fin .fin))
        (.nodo 8 30955 (.nodo 8 30953 .fin .fin) (.nodo 8 30961 .fin .fin))))))

private def t_fusion_libre_d_d_i_i_d : Tabla :=
  (.nodo 8 33347
  (.nodo 8 32233
    (.nodo 8 31697
      (.nodo 8 31429
        (.nodo 8 31321 (.nodo 8 31201 (.nodo 8 31193 .fin .fin) .fin) (.nodo 8 31339 .fin .fin))
        (.nodo 8 31609 (.nodo 8 31505 .fin .fin) (.nodo 8 31613 .fin .fin)))
      (.nodo 8 32141
        (.nodo 8 32041 (.nodo 8 31819 (.nodo 8 31741 .fin .fin) .fin) (.nodo 8 32129 .fin .fin))
        (.nodo 8 32203 (.nodo 8 32201 .fin .fin) (.nodo 8 32225 .fin .fin))))
    (.nodo 8 32473
      (.nodo 8 32347
        (.nodo 8 32267 (.nodo 8 32251 (.nodo 8 32249 .fin .fin) .fin) (.nodo 8 32285 .fin .fin))
        (.nodo 8 32381 (.nodo 8 32353 .fin .fin) (.nodo 8 32401 .fin .fin)))
      (.nodo 8 32921
        (.nodo 8 32789 (.nodo 8 32761 (.nodo 8 32617 .fin .fin) .fin) (.nodo 8 32897 .fin .fin))
        (.nodo 8 33137 (.nodo 8 33059 .fin .fin) (.nodo 8 33277 .fin .fin)))))
  (.nodo 8 34615
    (.nodo 8 33883
      (.nodo 8 33739
        (.nodo 8 33661 (.nodo 8 33499 (.nodo 8 33385 .fin .fin) .fin) (.nodo 8 33725 .fin .fin))
        (.nodo 8 33769 (.nodo 8 33761 .fin .fin) (.nodo 8 33857 .fin .fin)))
      (.nodo 8 34345
        (.nodo 8 34187 (.nodo 8 34009 (.nodo 8 33923 .fin .fin) .fin) (.nodo 8 34193 .fin .fin))
        (.nodo 8 34427 (.nodo 8 34361 .fin .fin) (.nodo 8 34561 .fin .fin))))
    (.nodo 8 35227
      (.nodo 8 34949
        (.nodo 8 34777 (.nodo 8 34681 (.nodo 8 34657 .fin .fin) .fin) (.nodo 8 34889 .fin .fin))
        (.nodo 8 35113 (.nodo 8 35003 .fin .fin) (.nodo 8 35197 .fin .fin)))
      (.nodo 8 35725
        (.nodo 8 35645 (.nodo 8 35335 .fin .fin) (.nodo 8 35723 .fin .fin))
        (.nodo 8 35843 (.nodo 8 35785 .fin .fin) (.nodo 8 35867 .fin .fin))))))

private def t_fusion_libre_d_d_i_i : Tabla :=
  .nodo 8 31097 t_fusion_libre_d_d_i_i_i t_fusion_libre_d_d_i_i_d

private def t_fusion_libre_d_d_i_d_i : Tabla :=
  (.nodo 8 37873
  (.nodo 8 36923
    (.nodo 8 36545
      (.nodo 8 36313
        (.nodo 8 36089 (.nodo 8 35929 (.nodo 8 35921 .fin .fin) .fin) (.nodo 8 36299 .fin .fin))
        (.nodo 8 36473 (.nodo 8 36373 .fin .fin) (.nodo 8 36491 .fin .fin)))
      (.nodo 8 36721
        (.nodo 8 36625 (.nodo 8 36601 (.nodo 8 36569 .fin .fin) .fin) (.nodo 8 36677 .fin .fin))
        (.nodo 8 36793 (.nodo 8 36737 .fin .fin) (.nodo 8 36857 .fin .fin))))
    (.nodo 8 37417
      (.nodo 8 37181
        (.nodo 8 37081 (.nodo 8 37025 (.nodo 8 36955 .fin .fin) .fin) (.nodo 8 37153 .fin .fin))
        (.nodo 8 37345 (.nodo 8 37241 .fin .fin) (.nodo 8 37369 .fin .fin)))
      (.nodo 8 37657
        (.nodo 8 37531 (.nodo 8 37475 (.nodo 8 37433 .fin .fin) .fin) (.nodo 8 37649 .fin .fin))
        (.nodo 8 37787 (.nodo 8 37757 .fin .fin) (.nodo 8 37865 .fin .fin)))))
  (.nodo 8 39593
    (.nodo 8 38777
      (.nodo 8 38257
        (.nodo 8 38107 (.nodo 8 38089 (.nodo 8 37915 .fin .fin) .fin) (.nodo 8 38123 .fin .fin))
        (.nodo 8 38413 (.nodo 8 38297 .fin .fin) (.nodo 8 38533 .fin .fin)))
      (.nodo 8 39505
        (.nodo 8 39085 (.nodo 8 38989 (.nodo 8 38795 .fin .fin) .fin) (.nodo 8 39353 .fin .fin))
        (.nodo 8 39545 (.nodo 8 39515 .fin .fin) (.nodo 8 39569 .fin .fin))))
    (.nodo 8 40217
      (.nodo 8 39883
        (.nodo 8 39865 (.nodo 8 39649 (.nodo 8 39601 .fin .fin) .fin) (.nodo 8 39881 .fin .fin))
        (.nodo 8 40133 (.nodo 8 40057 .fin .fin) (.nodo 8 40165 .fin .fin)))
      (.nodo 9 19339
        (.nodo 9 19171 (.nodo 8 40345 (.nodo 8 40253 .fin .fin) .fin) (.nodo 9 19331 .fin .fin))
        (.nodo 9 19448 (.nodo 9 19447 .fin .fin) (.nodo 9 19451 .fin .fin))))))

private def t_fusion_libre_d_d_i_d_d : Tabla :=
  (.nodo 9 22673
  (.nodo 9 20740
    (.nodo 9 19985
      (.nodo 9 19577
        (.nodo 9 19528 (.nodo 9 19526 (.nodo 9 19525 .fin .fin) .fin) (.nodo 9 19529 .fin .fin))
        (.nodo 9 19612 (.nodo 9 19580 .fin .fin) (.nodo 9 19984 .fin .fin)))
      (.nodo 9 20365
        (.nodo 9 20314 (.nodo 9 20137 (.nodo 9 20135 .fin .fin) .fin) (.nodo 9 20363 .fin .fin))
        (.nodo 9 20630 (.nodo 9 20629 .fin .fin) (.nodo 9 20707 .fin .fin))))
    (.nodo 9 21965
      (.nodo 9 21269
        (.nodo 9 21104 (.nodo 9 21103 (.nodo 9 21101 .fin .fin) .fin) (.nodo 9 21236 .fin .fin))
        (.nodo 9 21811 (.nodo 9 21676 .fin .fin) (.nodo 9 21815 .fin .fin)))
      (.nodo 9 22180
        (.nodo 9 22064 (.nodo 9 22063 (.nodo 9 22013 .fin .fin) .fin) (.nodo 9 22138 .fin .fin))
        (.nodo 9 22606 (.nodo 9 22244 .fin .fin) (.nodo 9 22672 .fin .fin)))))
  (.nodo 9 23866
    (.nodo 9 23179
      (.nodo 9 22883
        (.nodo 9 22726 (.nodo 9 22678 (.nodo 9 22676 .fin .fin) .fin) (.nodo 9 22820 .fin .fin))
        (.nodo 9 23054 (.nodo 9 22906 .fin .fin) (.nodo 9 23107 .fin .fin)))
      (.nodo 9 23429
        (.nodo 9 23365 (.nodo 9 23255 (.nodo 9 23182 .fin .fin) .fin) (.nodo 9 23366 .fin .fin))
        (.nodo 9 23525 (.nodo 9 23476 .fin .fin) (.nodo 9 23536 .fin .fin))))
    (.nodo 9 24247
      (.nodo 9 24169
        (.nodo 9 24068 (.nodo 9 24046 (.nodo 9 23974 .fin .fin) .fin) (.nodo 9 24167 .fin .fin))
        (.nodo 9 24175 (.nodo 9 24173 .fin .fin) (.nodo 9 24176 .fin .fin)))
      (.nodo 9 24458
        (.nodo 9 24389 (.nodo 9 24248 .fin .fin) (.nodo 9 24412 .fin .fin))
        (.nodo 9 24517 (.nodo 9 24494 .fin .fin) (.nodo 9 24518 .fin .fin))))))

private def t_fusion_libre_d_d_i_d : Tabla :=
  .nodo 9 19453 t_fusion_libre_d_d_i_d_i t_fusion_libre_d_d_i_d_d

private def t_fusion_libre_d_d_i : Tabla :=
  .nodo 8 35911 t_fusion_libre_d_d_i_i t_fusion_libre_d_d_i_d

private def t_fusion_libre_d_d_d_i_i : Tabla :=
  (.nodo 9 26776
  (.nodo 9 25646
    (.nodo 9 25303
      (.nodo 9 24980
        (.nodo 9 24931 (.nodo 9 24826 (.nodo 9 24820 .fin .fin) .fin) (.nodo 9 24932 .fin .fin))
        (.nodo 9 25207 (.nodo 9 25043 .fin .fin) (.nodo 9 25208 .fin .fin)))
      (.nodo 9 25447
        (.nodo 9 25322 (.nodo 9 25309 (.nodo 9 25304 .fin .fin) .fin) (.nodo 9 25373 .fin .fin))
        (.nodo 9 25463 (.nodo 9 25448 .fin .fin) (.nodo 9 25594 .fin .fin))))
    (.nodo 9 26356
      (.nodo 9 26228
        (.nodo 9 26119 (.nodo 9 25958 (.nodo 9 25957 .fin .fin) .fin) (.nodo 9 26120 .fin .fin))
        (.nodo 9 26261 (.nodo 9 26260 .fin .fin) (.nodo 9 26302 .fin .fin)))
      (.nodo 9 26531
        (.nodo 9 26419 (.nodo 9 26413 (.nodo 9 26411 .fin .fin) .fin) (.nodo 9 26423 .fin .fin))
        (.nodo 9 26743 (.nodo 9 26681 .fin .fin) (.nodo 9 26744 .fin .fin)))))
  (.nodo 9 27971
    (.nodo 9 27286
      (.nodo 9 26936
        (.nodo 9 26900 (.nodo 9 26846 (.nodo 9 26777 .fin .fin) .fin) (.nodo 9 26935 .fin .fin))
        (.nodo 9 27257 (.nodo 9 27184 .fin .fin) (.nodo 9 27269 .fin .fin)))
      (.nodo 9 27557
        (.nodo 9 27398 (.nodo 9 27397 (.nodo 9 27389 .fin .fin) .fin) (.nodo 9 27412 .fin .fin))
        (.nodo 9 27734 (.nodo 9 27629 .fin .fin) (.nodo 9 27868 .fin .fin))))
    (.nodo 9 28265
      (.nodo 9 28142
        (.nodo 9 28117 (.nodo 9 28115 (.nodo 9 28078 .fin .fin) .fin) (.nodo 9 28123 .fin .fin))
        (.nodo 9 28219 (.nodo 9 28153 .fin .fin) (.nodo 9 28264 .fin .fin)))
      (.nodo 9 28396
        (.nodo 9 28336 (.nodo 9 28333 (.nodo 9 28331 .fin .fin) .fin) (.nodo 9 28355 .fin .fin))
        (.nodo 9 28462 (.nodo 9 28409 .fin .fin) (.nodo 9 28549 .fin .fin))))))

private def t_fusion_libre_d_d_d_i_d : Tabla :=
  (.nodo 9 30424
  (.nodo 9 29552
    (.nodo 9 29096
      (.nodo 9 28832
        (.nodo 9 28628 (.nodo 9 28621 (.nodo 9 28580 .fin .fin) .fin) (.nodo 9 28720 .fin .fin))
        (.nodo 9 29035 (.nodo 9 28886 .fin .fin) (.nodo 9 29095 .fin .fin)))
      (.nodo 9 29417
        (.nodo 9 29272 (.nodo 9 29201 (.nodo 9 29200 .fin .fin) .fin) (.nodo 9 29339 .fin .fin))
        (.nodo 9 29549 (.nodo 9 29501 .fin .fin) (.nodo 9 29551 .fin .fin))))
    (.nodo 9 29812
      (.nodo 9 29660
        (.nodo 9 29612 (.nodo 9 29572 (.nodo 9 29560 .fin .fin) .fin) (.nodo 9 29656 .fin .fin))
        (.nodo 9 29779 (.nodo 9 29693 .fin .fin) (.nodo 9 29795 .fin .fin)))
      (.nodo 9 30275
        (.nodo 9 30181 (.nodo 9 29876 (.nodo 9 29840 .fin .fin) .fin) (.nodo 9 30236 .fin .fin))
        (.nodo 9 30323 (.nodo 9 30313 .fin .fin) (.nodo 9 30325 .fin .fin)))))
  (.nodo 9 31267
    (.nodo 9 30961
      (.nodo 9 30569
        (.nodo 9 30509 (.nodo 9 30428 (.nodo 9 30425 .fin .fin) .fin) (.nodo 9 30563 .fin .fin))
        (.nodo 9 30640 (.nodo 9 30637 .fin .fin) (.nodo 9 30935 .fin .fin)))
      (.nodo 9 31100
        (.nodo 9 31064 (.nodo 9 31063 (.nodo 9 31045 .fin .fin) .fin) (.nodo 9 31088 .fin .fin))
        (.nodo 9 31255 (.nodo 9 31243 .fin .fin) (.nodo 9 31256 .fin .fin))))
    (.nodo 9 31825
      (.nodo 9 31603
        (.nodo 9 31496 (.nodo 9 31495 (.nodo 9 31277 .fin .fin) .fin) (.nodo 9 31501 .fin .fin))
        (.nodo 9 31760 (.nodo 9 31685 .fin .fin) (.nodo 9 31789 .fin .fin)))
      (.nodo 9 32152
        (.nodo 9 31961 (.nodo 9 31960 .fin .fin) (.nodo 9 32068 .fin .fin))
        (.nodo 9 32297 (.nodo 9 32276 .fin .fin) (.nodo 9 32335 .fin .fin))))))

private def t_fusion_libre_d_d_d_i : Tabla :=
  .nodo 9 28550 t_fusion_libre_d_d_d_i_i t_fusion_libre_d_d_d_i_d

private def t_fusion_libre_d_d_d_d_i : Tabla :=
  (.nodo 9 33959
  (.nodo 9 32983
    (.nodo 9 32560
      (.nodo 9 32491
        (.nodo 9 32468 (.nodo 9 32416 (.nodo 9 32389 .fin .fin) .fin) (.nodo 9 32488 .fin .fin))
        (.nodo 9 32555 (.nodo 9 32495 .fin .fin) (.nodo 9 32557 .fin .fin)))
      (.nodo 9 32728
        (.nodo 9 32663 (.nodo 9 32659 (.nodo 9 32599 .fin .fin) .fin) (.nodo 9 32704 .fin .fin))
        (.nodo 9 32773 (.nodo 9 32753 .fin .fin) (.nodo 9 32852 .fin .fin))))
    (.nodo 9 33193
      (.nodo 9 33029
        (.nodo 9 33016 (.nodo 9 32995 (.nodo 9 32984 .fin .fin) .fin) (.nodo 9 33028 .fin .fin))
        (.nodo 9 33101 (.nodo 9 33091 .fin .fin) (.nodo 9 33188 .fin .fin)))
      (.nodo 9 33553
        (.nodo 9 33407 (.nodo 9 33341 (.nodo 9 33239 .fin .fin) .fin) (.nodo 9 33488 .fin .fin))
        (.nodo 9 33805 (.nodo 9 33803 .fin .fin) (.nodo 9 33881 .fin .fin)))))
  (.nodo 9 34973
    (.nodo 9 34499
      (.nodo 9 34411
        (.nodo 9 34277 (.nodo 9 34067 (.nodo 9 33961 .fin .fin) .fin) (.nodo 9 34285 .fin .fin))
        (.nodo 9 34483 (.nodo 9 34421 .fin .fin) (.nodo 9 34487 .fin .fin)))
      (.nodo 9 34699
        (.nodo 9 34643 (.nodo 9 34577 (.nodo 9 34517 .fin .fin) .fin) (.nodo 9 34649 .fin .fin))
        (.nodo 9 34877 (.nodo 9 34831 .fin .fin) (.nodo 9 34919 .fin .fin))))
    (.nodo 9 35789
      (.nodo 9 35497
        (.nodo 9 35429 (.nodo 9 35173 (.nodo 9 35065 .fin .fin) .fin) (.nodo 9 35431 .fin .fin))
        (.nodo 9 35629 (.nodo 9 35513 .fin .fin) (.nodo 9 35647 .fin .fin)))
      (.nodo 9 35911
        (.nodo 9 35801 (.nodo 9 35797 (.nodo 9 35795 .fin .fin) .fin) (.nodo 9 35857 .fin .fin))
        (.nodo 9 36013 (.nodo 9 35923 .fin .fin) (.nodo 9 36109 .fin .fin))))))

private def t_fusion_libre_d_d_d_d_d : Tabla :=
  (.nodo 9 38669
  (.nodo 9 37411
    (.nodo 9 36797
      (.nodo 9 36727
        (.nodo 9 36563 (.nodo 9 36271 (.nodo 9 36119 .fin .fin) .fin) (.nodo 9 36601 .fin .fin))
        (.nodo 9 36791 (.nodo 9 36755 .fin .fin) (.nodo 9 36793 .fin .fin)))
      (.nodo 9 37075
        (.nodo 9 37027 (.nodo 9 37013 (.nodo 9 36809 .fin .fin) .fin) (.nodo 9 37043 .fin .fin))
        (.nodo 9 37337 (.nodo 9 37157 .fin .fin) (.nodo 9 37403 .fin .fin))))
    (.nodo 9 37981
      (.nodo 9 37799
        (.nodo 9 37687 (.nodo 9 37567 (.nodo 9 37423 .fin .fin) .fin) (.nodo 9 37715 .fin .fin))
        (.nodo 9 37897 (.nodo 9 37843 .fin .fin) (.nodo 9 37927 .fin .fin)))
      (.nodo 9 38387
        (.nodo 9 38101 (.nodo 9 38099 (.nodo 9 38053 .fin .fin) .fin) (.nodo 9 38261 .fin .fin))
        (.nodo 9 38605 (.nodo 9 38573 .fin .fin) (.nodo 9 38651 .fin .fin)))))
  (.nodo 9 39635
    (.nodo 9 38999
      (.nodo 9 38795
        (.nodo 9 38783 (.nodo 9 38743 (.nodo 9 38717 .fin .fin) .fin) (.nodo 9 38791 .fin .fin))
        (.nodo 9 38891 (.nodo 9 38861 .fin .fin) (.nodo 9 38995 .fin .fin)))
      (.nodo 9 39319
        (.nodo 9 39251 (.nodo 9 39215 (.nodo 9 39079 .fin .fin) .fin) (.nodo 9 39289 .fin .fin))
        (.nodo 9 39511 (.nodo 9 39437 .fin .fin) (.nodo 9 39547 .fin .fin))))
    (.nodo 9 39949
      (.nodo 9 39727
        (.nodo 9 39703 (.nodo 9 39701 (.nodo 9 39683 .fin .fin) .fin) (.nodo 9 39709 .fin .fin))
        (.nodo 9 39811 (.nodo 9 39803 .fin .fin) (.nodo 9 39941 .fin .fin)))
      (.nodo 9 40253
        (.nodo 9 40069 (.nodo 9 40019 .fin .fin) (.nodo 9 40171 .fin .fin))
        (.nodo 9 40361 (.nodo 9 40357 .fin .fin) (.nodo 9 40391 .fin .fin))))))

private def t_fusion_libre_d_d_d_d : Tabla :=
  .nodo 9 36115 t_fusion_libre_d_d_d_d_i t_fusion_libre_d_d_d_d_d

private def t_fusion_libre_d_d_d : Tabla :=
  .nodo 9 32372 t_fusion_libre_d_d_d_i t_fusion_libre_d_d_d_d

private def t_fusion_libre_d_d : Tabla :=
  .nodo 9 24740 t_fusion_libre_d_d_i t_fusion_libre_d_d_d

private def t_fusion_libre_d : Tabla :=
  .nodo 8 27053 t_fusion_libre_d_i t_fusion_libre_d_d

private def t_fusion_libre : Tabla :=
  .nodo 8 7073 t_fusion_libre_i t_fusion_libre_d

theorem fusion_libre : sinFusion ⟨0,40444⟩ := by
  apply niegaFusion (t := t_fusion_libre) <;> decide +kernel

#print axioms fusion_libre

private def t_retorno_seis_i : Tabla :=
  (.nodo 5 763
  (.nodo 4 1375
    (.nodo 4 151
      (.nodo 3 383
        (.nodo 3 16
          (.nodo 2 7 (.nodo 2 1 .fin .fin) (.nodo 3 11 .fin .fin))
          (.nodo 3 79 (.nodo 3 23 .fin .fin) .fin))
        (.nodo 4 106
          (.nodo 4 59 (.nodo 4 49 .fin .fin) (.nodo 4 73 .fin .fin))
          (.nodo 4 133 (.nodo 4 119 .fin .fin) .fin)))
      (.nodo 4 575
        (.nodo 4 437
          (.nodo 4 391 (.nodo 4 185 .fin .fin) (.nodo 4 410 .fin .fin))
          (.nodo 4 527 (.nodo 4 487 .fin .fin) .fin))
        (.nodo 4 991
          (.nodo 4 703 (.nodo 4 599 .fin .fin) (.nodo 4 793 .fin .fin))
          (.nodo 4 1319 (.nodo 4 1111 .fin .fin) .fin))))
    (.nodo 5 451
      (.nodo 5 227
        (.nodo 5 199
          (.nodo 4 1895 (.nodo 4 1535 .fin .fin) (.nodo 5 179 .fin .fin))
          (.nodo 5 214 (.nodo 5 200 .fin .fin) .fin))
        (.nodo 5 347
          (.nodo 5 293 (.nodo 5 232 .fin .fin) (.nodo 5 319 .fin .fin))
          (.nodo 5 427 (.nodo 5 383 .fin .fin) .fin)))
      (.nodo 5 649
        (.nodo 5 568
          (.nodo 5 518 (.nodo 5 472 .fin .fin) (.nodo 5 553 .fin .fin))
          (.nodo 5 608 (.nodo 5 587 .fin .fin) .fin))
        (.nodo 5 689 (.nodo 5 680 (.nodo 5 656 .fin .fin) .fin) (.nodo 5 761 (.nodo 5 731 .fin .fin) .fin)))))
  (.nodo 5 1675
    (.nodo 5 1231
      (.nodo 5 955
        (.nodo 5 899
          (.nodo 5 791 (.nodo 5 784 .fin .fin) (.nodo 5 863 .fin .fin))
          (.nodo 5 919 (.nodo 5 901 .fin .fin) .fin))
        (.nodo 5 1135
          (.nodo 5 1055 (.nodo 5 1027 .fin .fin) (.nodo 5 1072 .fin .fin))
          (.nodo 5 1207 (.nodo 5 1192 .fin .fin) .fin)))
      (.nodo 5 1481
        (.nodo 5 1400
          (.nodo 5 1363 (.nodo 5 1279 .fin .fin) (.nodo 5 1387 .fin .fin))
          (.nodo 5 1456 (.nodo 5 1435 .fin .fin) .fin))
        (.nodo 5 1591 (.nodo 5 1531 (.nodo 5 1487 .fin .fin) .fin) (.nodo 5 1667 (.nodo 5 1616 .fin .fin) .fin))))
    (.nodo 5 2719
      (.nodo 5 2057
        (.nodo 5 1976
          (.nodo 5 1771 (.nodo 5 1751 .fin .fin) (.nodo 5 1867 .fin .fin))
          (.nodo 5 2011 (.nodo 5 1979 .fin .fin) .fin))
        (.nodo 5 2303
          (.nodo 5 2075 (.nodo 5 2063 .fin .fin) (.nodo 5 2203 .fin .fin))
          (.nodo 5 2651 (.nodo 5 2395 .fin .fin) .fin)))
      (.nodo 5 4363
        (.nodo 5 3355
          (.nodo 5 2843 (.nodo 5 2831 .fin .fin) (.nodo 5 3151 .fin .fin))
          (.nodo 5 3871 (.nodo 5 3787 .fin .fin) .fin))
        (.nodo 6 601 (.nodo 5 7259 (.nodo 5 5323 .fin .fin) .fin) (.nodo 6 643 (.nodo 6 641 .fin .fin) .fin))))))

private def t_retorno_seis_d : Tabla :=
  (.nodo 6 2297
  (.nodo 6 1459
    (.nodo 6 1009
      (.nodo 6 881
        (.nodo 6 796
          (.nodo 6 697 (.nodo 6 671 .fin .fin) (.nodo 6 707 .fin .fin))
          (.nodo 6 830 (.nodo 6 829 .fin .fin) .fin))
        (.nodo 6 974
          (.nodo 6 932 (.nodo 6 892 .fin .fin) (.nodo 6 937 .fin .fin))
          (.nodo 6 1006 (.nodo 6 1004 .fin .fin) .fin)))
      (.nodo 6 1270
        (.nodo 6 1145
          (.nodo 6 1097 (.nodo 6 1034 .fin .fin) (.nodo 6 1142 .fin .fin))
          (.nodo 6 1187 (.nodo 6 1162 .fin .fin) .fin))
        (.nodo 6 1379 (.nodo 6 1349 (.nodo 6 1279 .fin .fin) .fin) (.nodo 6 1450 (.nodo 6 1417 .fin .fin) .fin))))
    (.nodo 6 1825
      (.nodo 6 1678
        (.nodo 6 1606
          (.nodo 6 1555 (.nodo 6 1541 .fin .fin) (.nodo 6 1603 .fin .fin))
          (.nodo 6 1630 (.nodo 6 1621 .fin .fin) .fin))
        (.nodo 6 1769
          (.nodo 6 1724 (.nodo 6 1705 .fin .fin) (.nodo 6 1765 .fin .fin))
          (.nodo 6 1811 (.nodo 6 1774 .fin .fin) .fin)))
      (.nodo 6 2045
        (.nodo 6 1994
          (.nodo 6 1918 (.nodo 6 1834 .fin .fin) (.nodo 6 1969 .fin .fin))
          (.nodo 6 2041 (.nodo 6 2014 .fin .fin) .fin))
        (.nodo 6 2153 (.nodo 6 2110 (.nodo 6 2081 .fin .fin) .fin) (.nodo 6 2254 (.nodo 6 2222 .fin .fin) .fin)))))
  (.nodo 6 3745
    (.nodo 6 3017
      (.nodo 6 2627
        (.nodo 6 2387
          (.nodo 6 2318 (.nodo 6 2300 .fin .fin) (.nodo 6 2353 .fin .fin))
          (.nodo 6 2513 (.nodo 6 2446 .fin .fin) .fin))
        (.nodo 6 2801
          (.nodo 6 2657 (.nodo 6 2638 .fin .fin) (.nodo 6 2705 .fin .fin))
          (.nodo 6 2969 (.nodo 6 2894 .fin .fin) .fin)))
      (.nodo 6 3305
        (.nodo 6 3155
          (.nodo 6 3086 (.nodo 6 3043 .fin .fin) (.nodo 6 3113 .fin .fin))
          (.nodo 6 3217 (.nodo 6 3205 .fin .fin) .fin))
        (.nodo 6 3577 (.nodo 6 3475 (.nodo 6 3425 .fin .fin) .fin) (.nodo 6 3598 (.nodo 6 3593 .fin .fin) .fin))))
    (.nodo 6 5545
      (.nodo 6 4357
        (.nodo 6 4195
          (.nodo 6 3977 (.nodo 6 3785 .fin .fin) (.nodo 6 4030 .fin .fin))
          (.nodo 6 4265 (.nodo 6 4201 .fin .fin) .fin))
        (.nodo 6 4649
          (.nodo 6 4393 (.nodo 6 4369 .fin .fin) (.nodo 6 4606 .fin .fin))
          (.nodo 6 5033 (.nodo 6 4849 .fin .fin) .fin)))
      (.nodo 6 7502
        (.nodo 6 5929
          (.nodo 6 5681 (.nodo 6 5566 .fin .fin) (.nodo 6 5905 .fin .fin))
          (.nodo 6 6953 (.nodo 6 6545 .fin .fin) .fin))
        (.nodo 6 8969 (.nodo 6 7985 (.nodo 6 7817 .fin .fin) .fin) (.nodo 6 14761 (.nodo 6 10889 .fin .fin) .fin))))))

private def t_retorno_seis : Tabla :=
  .nodo 6 670 t_retorno_seis_i t_retorno_seis_d

theorem retorno_seis : soloCorto ⟨6,0⟩ := by
  apply corto (t := t_retorno_seis) <;> decide +kernel

#print axioms retorno_seis

private def t_retorno_libre_i : Tabla :=
  (.nodo 5 1027
  (.nodo 5 200
    (.nodo 4 391
      (.nodo 4 49
        (.nodo 3 16
          (.nodo 2 7 (.nodo 2 1 .fin .fin) (.nodo 3 11 .fin .fin))
          (.nodo 3 79 (.nodo 3 23 .fin .fin) (.nodo 3 383 .fin .fin)))
        (.nodo 4 119
          (.nodo 4 73 (.nodo 4 59 .fin .fin) (.nodo 4 106 .fin .fin))
          (.nodo 4 151 (.nodo 4 133 .fin .fin) (.nodo 4 185 .fin .fin))))
      (.nodo 4 793
        (.nodo 4 527
          (.nodo 4 437 (.nodo 4 410 .fin .fin) (.nodo 4 487 .fin .fin))
          (.nodo 4 599 (.nodo 4 575 .fin .fin) (.nodo 4 703 .fin .fin)))
        (.nodo 4 1375
          (.nodo 4 1111 (.nodo 4 991 .fin .fin) (.nodo 4 1319 .fin .fin))
          (.nodo 5 179 (.nodo 4 1535 .fin .fin) (.nodo 5 199 .fin .fin)))))
    (.nodo 5 649
      (.nodo 5 427
        (.nodo 5 293
          (.nodo 5 227 (.nodo 5 214 .fin .fin) (.nodo 5 232 .fin .fin))
          (.nodo 5 347 (.nodo 5 319 .fin .fin) (.nodo 5 383 .fin .fin)))
        (.nodo 5 553
          (.nodo 5 472 (.nodo 5 451 .fin .fin) (.nodo 5 518 .fin .fin))
          (.nodo 5 587 (.nodo 5 568 .fin .fin) (.nodo 5 608 .fin .fin))))
      (.nodo 5 791
        (.nodo 5 731
          (.nodo 5 680 (.nodo 5 656 .fin .fin) (.nodo 5 689 .fin .fin))
          (.nodo 5 763 (.nodo 5 761 .fin .fin) (.nodo 5 784 .fin .fin)))
        (.nodo 5 901
          (.nodo 5 895 (.nodo 5 863 .fin .fin) (.nodo 5 899 .fin .fin))
          (.nodo 5 943 (.nodo 5 919 .fin .fin) (.nodo 5 955 .fin .fin))))))
  (.nodo 5 2831
    (.nodo 5 1487
      (.nodo 5 1279
        (.nodo 5 1135
          (.nodo 5 1055 (.nodo 5 1031 .fin .fin) (.nodo 5 1072 .fin .fin))
          (.nodo 5 1207 (.nodo 5 1192 .fin .fin) (.nodo 5 1231 .fin .fin)))
        (.nodo 5 1400
          (.nodo 5 1363 (.nodo 5 1355 .fin .fin) (.nodo 5 1387 .fin .fin))
          (.nodo 5 1456 (.nodo 5 1435 .fin .fin) (.nodo 5 1481 .fin .fin))))
      (.nodo 5 1867
        (.nodo 5 1667
          (.nodo 5 1591 (.nodo 5 1531 .fin .fin) (.nodo 5 1616 .fin .fin))
          (.nodo 5 1751 (.nodo 5 1675 .fin .fin) (.nodo 5 1771 .fin .fin)))
        (.nodo 5 2075
          (.nodo 5 2011 (.nodo 5 1979 .fin .fin) (.nodo 5 2063 .fin .fin))
          (.nodo 5 2303 (.nodo 5 2203 .fin .fin) (.nodo 5 2719 .fin .fin)))))
    (.nodo 6 974
      (.nodo 6 707
        (.nodo 6 643
          (.nodo 6 601 (.nodo 5 3151 .fin .fin) (.nodo 6 641 .fin .fin))
          (.nodo 6 671 (.nodo 6 670 .fin .fin) (.nodo 6 697 .fin .fin)))
        (.nodo 6 881
          (.nodo 6 829 (.nodo 6 796 .fin .fin) (.nodo 6 830 .fin .fin))
          (.nodo 6 932 (.nodo 6 892 .fin .fin) (.nodo 6 937 .fin .fin))))
      (.nodo 6 1145
        (.nodo 6 1034
          (.nodo 6 1006 (.nodo 6 1004 .fin .fin) (.nodo 6 1009 .fin .fin))
          (.nodo 6 1138 (.nodo 6 1097 .fin .fin) (.nodo 6 1142 .fin .fin)))
        (.nodo 6 1270
          (.nodo 6 1186 (.nodo 6 1162 .fin .fin) (.nodo 6 1187 .fin .fin))
          (.nodo 6 1279 (.nodo 6 1274 .fin .fin) .fin))))))

private def t_retorno_libre_d : Tabla :=
  (.nodo 6 2969
  (.nodo 6 1918
    (.nodo 6 1603
      (.nodo 6 1450
        (.nodo 6 1405
          (.nodo 6 1379 (.nodo 6 1349 .fin .fin) (.nodo 6 1381 .fin .fin))
          (.nodo 6 1417 (.nodo 6 1415 .fin .fin) (.nodo 6 1429 .fin .fin)))
        (.nodo 6 1547
          (.nodo 6 1517 (.nodo 6 1459 .fin .fin) (.nodo 6 1541 .fin .fin))
          (.nodo 6 1591 (.nodo 6 1555 .fin .fin) (.nodo 6 1598 .fin .fin))))
      (.nodo 6 1735
        (.nodo 6 1675
          (.nodo 6 1621 (.nodo 6 1606 .fin .fin) (.nodo 6 1630 .fin .fin))
          (.nodo 6 1705 (.nodo 6 1678 .fin .fin) (.nodo 6 1724 .fin .fin)))
        (.nodo 6 1811
          (.nodo 6 1769 (.nodo 6 1765 .fin .fin) (.nodo 6 1774 .fin .fin))
          (.nodo 6 1831 (.nodo 6 1825 .fin .fin) (.nodo 6 1834 .fin .fin)))))
    (.nodo 6 2254
      (.nodo 6 2045
        (.nodo 6 2014
          (.nodo 6 1994 (.nodo 6 1969 .fin .fin) (.nodo 6 2003 .fin .fin))
          (.nodo 6 2035 (.nodo 6 2033 .fin .fin) (.nodo 6 2041 .fin .fin)))
        (.nodo 6 2153
          (.nodo 6 2110 (.nodo 6 2081 .fin .fin) (.nodo 6 2129 .fin .fin))
          (.nodo 6 2191 (.nodo 6 2179 .fin .fin) (.nodo 6 2222 .fin .fin))))
      (.nodo 6 2446
        (.nodo 6 2327
          (.nodo 6 2305 (.nodo 6 2297 .fin .fin) (.nodo 6 2318 .fin .fin))
          (.nodo 6 2359 (.nodo 6 2353 .fin .fin) (.nodo 6 2387 .fin .fin)))
        (.nodo 6 2705
          (.nodo 6 2627 (.nodo 6 2513 .fin .fin) (.nodo 6 2657 .fin .fin))
          (.nodo 6 2953 (.nodo 6 2801 .fin .fin) .fin)))))
  (.nodo 7 2513
    (.nodo 7 2108
      (.nodo 6 3425
        (.nodo 6 3155
          (.nodo 6 3043 (.nodo 6 3017 .fin .fin) (.nodo 6 3113 .fin .fin))
          (.nodo 6 3217 (.nodo 6 3205 .fin .fin) (.nodo 6 3305 .fin .fin)))
        (.nodo 7 2015
          (.nodo 7 1931 (.nodo 6 3475 .fin .fin) (.nodo 7 2011 .fin .fin))
          (.nodo 7 2071 (.nodo 7 2069 .fin .fin) (.nodo 7 2072 .fin .fin))))
      (.nodo 7 2276
        (.nodo 7 2143
          (.nodo 7 2123 (.nodo 7 2110 .fin .fin) (.nodo 7 2134 .fin .fin))
          (.nodo 7 2158 (.nodo 7 2144 .fin .fin) (.nodo 7 2246 .fin .fin)))
        (.nodo 7 2389
          (.nodo 7 2321 (.nodo 7 2320 .fin .fin) (.nodo 7 2387 .fin .fin))
          (.nodo 7 2464 (.nodo 7 2404 .fin .fin) (.nodo 7 2491 .fin .fin)))))
    (.nodo 7 3019
      (.nodo 7 2747
        (.nodo 7 2677
          (.nodo 7 2593 (.nodo 7 2560 .fin .fin) (.nodo 7 2603 .fin .fin))
          (.nodo 7 2737 (.nodo 7 2732 .fin .fin) (.nodo 7 2741 .fin .fin)))
        (.nodo 7 2920
          (.nodo 7 2797 (.nodo 7 2764 .fin .fin) (.nodo 7 2908 .fin .fin))
          (.nodo 7 3005 (.nodo 7 2923 .fin .fin) (.nodo 7 3013 .fin .fin))))
      (.nodo 7 3287
        (.nodo 7 3101
          (.nodo 7 3056 (.nodo 7 3053 .fin .fin) (.nodo 7 3088 .fin .fin))
          (.nodo 7 3269 (.nodo 7 3103 .fin .fin) (.nodo 7 3277 .fin .fin)))
        (.nodo 7 3491
          (.nodo 7 3427 (.nodo 7 3415 .fin .fin) (.nodo 7 3487 .fin .fin))
          (.nodo 7 3559 (.nodo 7 3539 .fin .fin) .fin))))))

private def t_retorno_libre : Tabla :=
  .nodo 6 1343 t_retorno_libre_i t_retorno_libre_d

theorem retorno_libre : soloCorto ⟨0,3562⟩ := by
  apply corto (t := t_retorno_libre) <;> decide +kernel

#print axioms retorno_libre

end Cajas
