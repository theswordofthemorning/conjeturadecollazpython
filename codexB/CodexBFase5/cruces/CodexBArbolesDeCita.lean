import CodexBLecturaDeCita

/- Codex B · Reproducible con control/CodexBGeneraCita.py.
   Cada hoja declara un resto y su peso. Otra tabla propone la
   fecha de entrada al comparar dos trayectos alineados. -/
namespace CodexBArbolesDeCita
open CodexBLecturaDeCita Arbol

def lector0 : Arbol :=
  (nodo (nodo (fin 0 0) (fin 3 0) (fin 6 0)) (nodo (fin 1 0) vacio (fin 7 0)) vacio)

def lector1 : Arbol :=
  (nodo
    vacio
    vacio
    (nodo (nodo (fin 1 1) (fin 7 1) vacio) (nodo (fin 3 1) (fin 9 1) (fin 15 1)) vacio))

def lector2 : Arbol :=
  (nodo
    vacio
    vacio
    (nodo
      vacio
      vacio
      (nodo (nodo (fin 3 2) (fin 15 2) (fin 27 2)) (nodo (fin 7 2) (fin 19 2) vacio) vacio)))

def lector3 : Arbol :=
  (nodo
    vacio
    (nodo
      vacio
      (nodo (nodo (fin 3 2) (fin 27 2) (fin 51 2)) vacio (nodo (fin 19 2) (fin 43 2) vacio))
      vacio)
    (nodo
      vacio
      vacio
      (nodo
        vacio
        vacio
        (nodo (nodo (fin 7 3) vacio (fin 55 3)) (nodo (fin 15 3) (fin 39 3) (fin 63 3)) vacio))))

def lector4 : Arbol :=
  (nodo
    vacio
    (nodo
      vacio
      (nodo
        vacio
        (nodo
          (nodo (fin 7 3) (fin 55 3) vacio)
          vacio
          (nodo (fin 39 3) (fin 87 3) (fin 135 3)))
        vacio)
      vacio)
    (nodo
      (nodo
        vacio
        vacio
        (nodo
          vacio
          (nodo (fin 27 3) (fin 75 3) (fin 123 3))
          (nodo (fin 43 3) (fin 91 3) vacio)))
      vacio
      (nodo
        vacio
        vacio
        (nodo
          vacio
          vacio
          (nodo
            (nodo (fin 15 4) (fin 63 4) (fin 111 4))
            (nodo vacio (fin 79 4) (fin 127 4))
            vacio)))))

def lector5 : Arbol :=
  (nodo
    vacio
    (nodo
      vacio
      (nodo
        vacio
        (nodo
          vacio
          (nodo
            (nodo (fin 15 4) (fin 111 4) (fin 207 4))
            vacio
            (nodo (fin 79 4) vacio (fin 271 4)))
          vacio)
        vacio)
      vacio)
    (nodo
      (nodo
        vacio
        vacio
        (nodo
          (nodo
            (nodo (fin 7 4) vacio (fin 199 4))
            (nodo (fin 39 4) (fin 135 4) (fin 231 4))
            vacio)
          vacio
          vacio))
      vacio
      (nodo
        vacio
        (nodo
          vacio
          vacio
          (nodo
            (nodo (fin 27 4) (fin 123 4) (fin 219 4))
            vacio
            (nodo (fin 91 4) (fin 187 4) vacio)))
        (nodo
          vacio
          vacio
          (nodo
            vacio
            vacio
            (nodo
              (nodo vacio (fin 127 5) (fin 223 5))
              (nodo (fin 63 5) (fin 159 5) (fin 255 5))
              vacio))))))

def lector6 : Arbol :=
  (nodo
    vacio
    (nodo
      (nodo
        vacio
        (nodo
          (nodo
            (nodo (fin 7 4) (fin 199 4) vacio)
            vacio
            (nodo (fin 135 4) (fin 327 4) (fin 519 4)))
          vacio
          vacio)
        vacio)
      (nodo
        vacio
        (nodo
          vacio
          (nodo
            vacio
            (nodo
              (nodo vacio (fin 223 5) (fin 415 5))
              vacio
              (nodo (fin 159 5) (fin 351 5) (fin 543 5)))
            vacio)
          vacio)
        (nodo
          vacio
          vacio
          (nodo
            vacio
            (nodo (fin 123 4) (fin 315 4) (fin 507 4))
            (nodo (fin 187 4) (fin 379 4) vacio))))
      vacio)
    (nodo
      (nodo
        vacio
        vacio
        (nodo
          (nodo
            vacio
            vacio
            (nodo
              vacio
              (nodo (fin 111 5) (fin 303 5) (fin 495 5))
              (nodo vacio (fin 367 5) (fin 559 5))))
          vacio
          vacio))
      vacio
      (nodo
        vacio
        (nodo
          vacio
          vacio
          (nodo
            vacio
            (nodo
              (nodo (fin 39 5) (fin 231 5) (fin 423 5))
              (nodo vacio (fin 295 5) (fin 487 5))
              vacio)
            vacio))
        (nodo
          (nodo
            vacio
            (nodo
              (nodo (fin 27 5) (fin 219 5) (fin 411 5))
              (nodo (fin 91 5) vacio (fin 475 5))
              vacio)
            vacio)
          vacio
          (nodo
            vacio
            vacio
            (nodo
              vacio
              vacio
              (nodo
                (nodo (fin 63 6) (fin 255 6) (fin 447 6))
                (nodo (fin 127 6) vacio (fin 511 6))
                vacio)))))))

def lector7 : Arbol :=
  (nodo
    vacio
    (nodo
      (nodo
        vacio
        (nodo
          (nodo
            vacio
            (nodo
              vacio
              (nodo vacio (fin 559 5) (fin 943 5))
              (nodo (fin 303 5) (fin 687 5) (fin 1071 5)))
            vacio)
          vacio
          vacio)
        vacio)
      (nodo
        vacio
        (nodo
          (nodo
            vacio
            vacio
            (nodo
              (nodo (fin 91 5) (fin 475 5) vacio)
              (nodo (fin 219 5) (fin 603 5) (fin 987 5))
              vacio))
          (nodo
            vacio
            (nodo
              vacio
              (nodo
                (nodo (fin 63 6) (fin 447 6) (fin 831 6))
                vacio
                (nodo vacio (fin 703 6) (fin 1087 6)))
              vacio)
            vacio)
          vacio)
        (nodo
          vacio
          vacio
          (nodo
            (nodo
              (nodo (fin 39 5) (fin 423 5) (fin 807 5))
              vacio
              (nodo (fin 295 5) vacio (fin 1063 5)))
            vacio
            vacio)))
      vacio)
    (nodo
      (nodo
        (nodo
          vacio
          vacio
          (nodo
            vacio
            (nodo
              vacio
              (nodo (fin 199 5) (fin 583 5) vacio)
              (nodo (fin 327 5) (fin 711 5) (fin 1095 5)))
            vacio))
        vacio
        (nodo
          (nodo
            vacio
            vacio
            (nodo
              (nodo
                (nodo vacio (fin 415 6) (fin 799 6))
                (nodo (fin 159 6) (fin 543 6) (fin 927 6))
                vacio)
              vacio
              vacio))
          vacio
          (nodo
            vacio
            vacio
            (nodo
              (nodo (fin 123 5) (fin 507 5) (fin 891 5))
              vacio
              (nodo (fin 379 5) (fin 763 5) vacio)))))
      vacio
      (nodo
        vacio
        (nodo
          vacio
          vacio
          (nodo
            vacio
            (nodo
              vacio
              vacio
              (nodo
                (nodo (fin 111 6) (fin 495 6) (fin 879 6))
                vacio
                (nodo (fin 367 6) vacio (fin 1135 6))))
            vacio))
        (nodo
          (nodo
            vacio
            (nodo
              vacio
              vacio
              (nodo
                (nodo vacio (fin 487 6) (fin 871 6))
                (nodo (fin 231 6) (fin 615 6) (fin 999 6))
                vacio))
            vacio)
          vacio
          (nodo
            vacio
            (nodo
              (nodo
                (nodo (fin 27 6) (fin 411 6) (fin 795 6))
                vacio
                (nodo vacio (fin 667 6) (fin 1051 6)))
              vacio
              vacio)
            (nodo
              vacio
              vacio
              (nodo
                vacio
                vacio
                (nodo
                  (nodo (fin 127 7) (fin 511 7) vacio)
                  (nodo (fin 255 7) (fin 639 7) (fin 1023 7))
                  vacio))))))))

def lector8 : Arbol :=
  (nodo
    vacio
    (nodo
      (nodo
        vacio
        (nodo
          (nodo
            vacio
            (nodo
              (nodo
                (nodo vacio (fin 799 6) (fin 1567 6))
                vacio
                (nodo (fin 543 6) (fin 1311 6) (fin 2079 6)))
              vacio
              vacio)
            vacio)
          vacio
          vacio)
        vacio)
      (nodo
        vacio
        (nodo
          (nodo
            vacio
            vacio
            (nodo
              vacio
              vacio
              (nodo
                (nodo (fin 231 6) (fin 999 6) (fin 1767 6))
                (nodo (fin 487 6) vacio (fin 2023 6))
                vacio)))
          (nodo
            vacio
            (nodo
              vacio
              (nodo
                vacio
                (nodo
                  (nodo (fin 127 7) vacio (fin 1663 7))
                  vacio
                  (nodo (fin 639 7) (fin 1407 7) (fin 2175 7)))
                vacio)
              vacio)
            (nodo
              vacio
              (nodo
                vacio
                (nodo (fin 411 6) (fin 1179 6) (fin 1947 6))
                (nodo (fin 667 6) vacio (fin 2203 6)))
              vacio))
          vacio)
        (nodo
          vacio
          vacio
          (nodo
            (nodo
              vacio
              (nodo
                (nodo (fin 111 6) (fin 879 6) (fin 1647 6))
                (nodo (fin 367 6) (fin 1135 6) vacio)
                vacio)
              vacio)
            vacio
            vacio)))
      vacio)
    (nodo
      (nodo
        (nodo
          vacio
          vacio
          (nodo
            vacio
            (nodo
              (nodo
                vacio
                (nodo (fin 303 6) (fin 1071 6) (fin 1839 6))
                (nodo (fin 559 6) vacio (fin 2095 6)))
              vacio
              vacio)
            vacio))
        vacio
        (nodo
          (nodo
            (nodo
              vacio
              (nodo
                (nodo (fin 91 6) vacio (fin 1627 6))
                vacio
                (nodo (fin 603 6) (fin 1371 6) (fin 2139 6)))
              vacio)
            vacio
            (nodo
              (nodo
                vacio
                vacio
                (nodo
                  vacio
                  (nodo (fin 447 7) (fin 1215 7) (fin 1983 7))
                  (nodo (fin 703 7) vacio (fin 2239 7))))
              vacio
              vacio))
          vacio
          (nodo
            vacio
            vacio
            (nodo
              vacio
              (nodo
                vacio
                (nodo (fin 423 6) (fin 1191 6) (fin 1959 6))
                (nodo vacio (fin 1447 6) (fin 2215 6)))
              vacio))))
      vacio
      (nodo
        vacio
        (nodo
          vacio
          (nodo
            vacio
            vacio
            (nodo
              (nodo
                vacio
                (nodo (fin 327 6) (fin 1095 6) (fin 1863 6))
                (nodo (fin 583 6) (fin 1351 6) vacio))
              vacio
              vacio))
          (nodo
            vacio
            (nodo
              vacio
              vacio
              (nodo
                vacio
                (nodo
                  (nodo (fin 159 7) (fin 927 7) (fin 1695 7))
                  (nodo (fin 415 7) vacio (fin 1951 7))
                  vacio)
                vacio))
            (nodo
              vacio
              vacio
              (nodo
                vacio
                (nodo (fin 507 6) (fin 1275 6) (fin 2043 6))
                (nodo (fin 763 6) (fin 1531 6) vacio)))))
        (nodo
          (nodo
            vacio
            (nodo
              vacio
              vacio
              (nodo
                vacio
                vacio
                (nodo
                  vacio
                  (nodo (fin 495 7) (fin 1263 7) (fin 2031 7))
                  (nodo vacio (fin 1519 7) (fin 2287 7)))))
            vacio)
          vacio
          (nodo
            vacio
            (nodo
              (nodo
                vacio
                (nodo
                  (nodo vacio (fin 871 7) (fin 1639 7))
                  vacio
                  (nodo (fin 615 7) (fin 1383 7) (fin 2151 7)))
                vacio)
              vacio
              vacio)
            (nodo
              (nodo
                (nodo
                  (nodo (fin 27 7) (fin 795 7) (fin 1563 7))
                  (nodo vacio (fin 1051 7) (fin 1819 7))
                  vacio)
                vacio
                vacio)
              vacio
              (nodo
                vacio
                vacio
                (nodo
                  vacio
                  vacio
                  (nodo
                    (nodo (fin 255 8) (fin 1023 8) (fin 1791 8))
                    (nodo (fin 511 8) (fin 1279 8) vacio)
                    vacio)))))))))

def lector9 : Arbol :=
  (nodo
    vacio
    (nodo
      (nodo
        (nodo
          vacio
          (nodo
            vacio
            vacio
            (nodo
              vacio
              (nodo
                (nodo (fin 303 6) (fin 1839 6) (fin 3375 6))
                vacio
                (nodo vacio (fin 2863 6) (fin 4399 6)))
              vacio))
          vacio)
        (nodo
          (nodo
            (nodo
              vacio
              vacio
              (nodo
                vacio
                (nodo vacio (fin 2395 6) (fin 3931 6))
                (nodo (fin 1371 6) (fin 2907 6) (fin 4443 6))))
            (nodo
              (nodo
                vacio
                (nodo
                  vacio
                  (nodo (fin 703 7) (fin 2239 7) vacio)
                  (nodo (fin 1215 7) (fin 2751 7) (fin 4287 7)))
                vacio)
              vacio
              vacio)
            vacio)
          (nodo
            vacio
            (nodo
              vacio
              vacio
              (nodo
                (nodo (fin 423 6) (fin 1959 6) (fin 3495 6))
                vacio
                (nodo (fin 1447 6) vacio (fin 4519 6))))
            vacio)
          vacio)
        vacio)
      (nodo
        vacio
        (nodo
          (nodo
            vacio
            vacio
            (nodo
              vacio
              vacio
              (nodo
                vacio
                vacio
                (nodo
                  (nodo (fin 495 7) (fin 2031 7) (fin 3567 7))
                  vacio
                  (nodo (fin 1519 7) vacio (fin 4591 7))))))
          (nodo
            vacio
            (nodo
              (nodo
                (nodo
                  (nodo (fin 27 7) (fin 1563 7) (fin 3099 7))
                  vacio
                  (nodo (fin 1051 7) vacio (fin 4123 7)))
                vacio
                vacio)
              (nodo
                vacio
                (nodo
                  vacio
                  (nodo
                    (nodo (fin 255 8) (fin 1791 8) (fin 3327 8))
                    vacio
                    (nodo (fin 1279 8) (fin 2815 8) vacio))
                  vacio)
                vacio)
              vacio)
            (nodo
              vacio
              (nodo
                (nodo
                  (nodo vacio (fin 1639 7) (fin 3175 7))
                  (nodo (fin 615 7) (fin 2151 7) (fin 3687 7))
                  vacio)
                vacio
                vacio)
              vacio))
          vacio)
        (nodo
          (nodo
            vacio
            (nodo
              (nodo
                vacio
                (nodo (fin 583 6) vacio (fin 3655 6))
                (nodo (fin 1095 6) (fin 2631 6) (fin 4167 6)))
              vacio
              vacio)
            vacio)
          vacio
          (nodo
            (nodo
              vacio
              (nodo
                vacio
                vacio
                (nodo
                  (nodo (fin 415 7) (fin 1951 7) vacio)
                  (nodo (fin 927 7) (fin 2463 7) (fin 3999 7))
                  vacio))
              vacio)
            vacio
            (nodo
              vacio
              vacio
              (nodo
                (nodo (fin 507 6) (fin 2043 6) (fin 3579 6))
                vacio
                (nodo (fin 1531 6) (fin 3067 6) vacio))))))
      vacio)
    (nodo
      (nodo
        (nodo
          vacio
          vacio
          (nodo
            vacio
            (nodo
              (nodo
                (nodo
                  (nodo vacio (fin 1567 7) (fin 3103 7))
                  (nodo (fin 543 7) (fin 2079 7) (fin 3615 7))
                  vacio)
                vacio
                vacio)
              vacio
              vacio)
            vacio))
        vacio
        (nodo
          (nodo
            (nodo
              vacio
              (nodo
                vacio
                (nodo
                  (nodo (fin 231 7) (fin 1767 7) (fin 3303 7))
                  vacio
                  (nodo vacio (fin 2791 7) (fin 4327 7)))
                vacio)
              vacio)
            vacio
            (nodo
              (nodo
                vacio
                vacio
                (nodo
                  (nodo
                    (nodo (fin 127 8) (fin 1663 8) vacio)
                    (nodo (fin 639 8) (fin 2175 8) (fin 3711 8))
                    vacio)
                  vacio
                  vacio))
              vacio
              (nodo
                (nodo
                  vacio
                  (nodo (fin 667 7) (fin 2203 7) vacio)
                  (nodo (fin 1179 7) (fin 2715 7) (fin 4251 7)))
                vacio
                vacio)))
          vacio
          (nodo
            vacio
            vacio
            (nodo
              vacio
              (nodo
                (nodo
                  (nodo (fin 111 7) (fin 1647 7) (fin 3183 7))
                  vacio
                  (nodo (fin 1135 7) (fin 2671 7) vacio))
                vacio
                vacio)
              vacio))))
      vacio
      (nodo
        vacio
        (nodo
          vacio
          (nodo
            vacio
            vacio
            (nodo
              (nodo
                (nodo
                  vacio
                  (nodo (fin 559 7) (fin 2095 7) vacio)
                  (nodo (fin 1071 7) (fin 2607 7) (fin 4143 7)))
                vacio
                vacio)
              vacio
              vacio))
          (nodo
            vacio
            (nodo
              vacio
              (nodo
                (nodo
                  (nodo (fin 91 7) (fin 1627 7) vacio)
                  (nodo (fin 603 7) (fin 2139 7) (fin 3675 7))
                  vacio)
                vacio
                vacio)
              (nodo
                vacio
                (nodo
                  vacio
                  vacio
                  (nodo
                    (nodo (fin 447 8) (fin 1983 8) (fin 3519 8))
                    vacio
                    (nodo vacio (fin 3007 8) (fin 4543 8))))
                vacio))
            (nodo
              vacio
              vacio
              (nodo
                (nodo
                  vacio
                  (nodo vacio (fin 2215 7) (fin 3751 7))
                  (nodo (fin 1191 7) (fin 2727 7) (fin 4263 7)))
                vacio
                vacio))))
        (nodo
          (nodo
            vacio
            (nodo
              vacio
              (nodo
                vacio
                (nodo
                  vacio
                  (nodo (fin 763 7) vacio (fin 3835 7))
                  (nodo (fin 1275 7) (fin 2811 7) (fin 4347 7)))
                vacio)
              (nodo
                vacio
                vacio
                (nodo
                  (nodo
                    (nodo (fin 159 8) (fin 1695 8) (fin 3231 8))
                    vacio
                    (nodo vacio (fin 2719 8) (fin 4255 8)))
                  vacio
                  vacio)))
            (nodo
              vacio
              vacio
              (nodo
                vacio
                (nodo
                  (nodo (fin 327 7) (fin 1863 7) (fin 3399 7))
                  vacio
                  (nodo (fin 1351 7) (fin 2887 7) vacio))
                vacio)))
          vacio
          (nodo
            vacio
            (nodo
              (nodo
                vacio
                (nodo
                  vacio
                  (nodo
                    vacio
                    (nodo vacio (fin 2287 8) (fin 3823 8))
                    (nodo (fin 1263 8) (fin 2799 8) (fin 4335 8)))
                  vacio)
                vacio)
              vacio
              vacio)
            (nodo
              (nodo
                (nodo
                  vacio
                  vacio
                  (nodo
                    vacio
                    (nodo (fin 871 8) vacio (fin 3943 8))
                    (nodo (fin 1383 8) (fin 2919 8) (fin 4455 8))))
                vacio
                vacio)
              vacio
              (nodo
                vacio
                (nodo
                  vacio
                  (nodo
                    (nodo vacio (fin 1819 8) (fin 3355 8))
                    (nodo (fin 795 8) (fin 2331 8) (fin 3867 8))
                    vacio)
                  vacio)
                (nodo
                  vacio
                  vacio
                  (nodo
                    vacio
                    vacio
                    (nodo
                      (nodo (fin 511 9) vacio (fin 3583 9))
                      (nodo (fin 1023 9) (fin 2559 9) (fin 4095 9))
                      vacio))))))))))

def lector10 : Arbol :=
  (nodo
    vacio
    (nodo
      (nodo
        (nodo
          vacio
          (nodo
            vacio
            vacio
            (nodo
              vacio
              (nodo
                vacio
                (nodo
                  (nodo (fin 543 7) (fin 3615 7) (fin 6687 7))
                  (nodo (fin 1567 7) vacio (fin 7711 7))
                  vacio)
                vacio)
              vacio))
          vacio)
        (nodo
          (nodo
            (nodo
              vacio
              vacio
              (nodo
                (nodo
                  (nodo (fin 231 7) (fin 3303 7) (fin 6375 7))
                  (nodo vacio (fin 4327 7) (fin 7399 7))
                  vacio)
                vacio
                vacio))
            (nodo
              (nodo
                vacio
                (nodo
                  (nodo
                    (nodo (fin 127 8) vacio (fin 6271 8))
                    vacio
                    (nodo (fin 2175 8) (fin 5247 8) (fin 8319 8)))
                  vacio
                  vacio)
                vacio)
              (nodo
                (nodo
                  vacio
                  (nodo (fin 1179 7) (fin 4251 7) (fin 7323 7))
                  (nodo (fin 2203 7) (fin 5275 7) vacio))
                vacio
                vacio)
              vacio)
            vacio)
          (nodo
            vacio
            (nodo
              vacio
              vacio
              (nodo
                vacio
                (nodo
                  vacio
                  (nodo (fin 1647 7) (fin 4719 7) (fin 7791 7))
                  (nodo (fin 2671 7) (fin 5743 7) vacio))
                vacio))
            vacio)
          vacio)
        vacio)
      (nodo
        vacio
        (nodo
          (nodo
            vacio
            (nodo
              vacio
              (nodo
                vacio
                vacio
                (nodo
                  vacio
                  (nodo (fin 1863 7) (fin 4935 7) (fin 8007 7))
                  (nodo (fin 2887 7) (fin 5959 7) vacio)))
              vacio)
            (nodo
              (nodo
                vacio
                vacio
                (nodo
                  (nodo (fin 763 7) (fin 3835 7) vacio)
                  vacio
                  (nodo (fin 2811 7) (fin 5883 7) (fin 8955 7))))
              vacio
              (nodo
                vacio
                vacio
                (nodo
                  vacio
                  (nodo
                    vacio
                    (nodo (fin 1695 8) (fin 4767 8) (fin 7839 8))
                    (nodo (fin 2719 8) vacio (fin 8863 8)))
                  vacio))))
          (nodo
            vacio
            (nodo
              (nodo
                (nodo
                  vacio
                  (nodo
                    vacio
                    (nodo (fin 1383 8) (fin 4455 8) (fin 7527 8))
                    (nodo vacio (fin 5479 8) (fin 8551 8)))
                  vacio)
                vacio
                vacio)
              (nodo
                vacio
                (nodo
                  vacio
                  (nodo
                    vacio
                    (nodo
                      (nodo (fin 511 9) (fin 3583 9) vacio)
                      vacio
                      (nodo (fin 2559 9) (fin 5631 9) (fin 8703 9)))
                    vacio)
                  vacio)
                (nodo
                  (nodo
                    (nodo vacio (fin 3355 8) (fin 6427 8))
                    vacio
                    (nodo (fin 2331 8) (fin 5403 8) (fin 8475 8)))
                  vacio
                  vacio))
              vacio)
            (nodo
              vacio
              (nodo
                (nodo
                  vacio
                  vacio
                  (nodo
                    (nodo vacio (fin 3823 8) (fin 6895 8))
                    vacio
                    (nodo (fin 2799 8) (fin 5871 8) (fin 8943 8))))
                vacio
                vacio)
              vacio))
          vacio)
        (nodo
          (nodo
            vacio
            (nodo
              (nodo
                (nodo
                  vacio
                  (nodo (fin 1071 7) (fin 4143 7) (fin 7215 7))
                  (nodo (fin 2095 7) (fin 5167 7) vacio))
                vacio
                vacio)
              vacio
              vacio)
            vacio)
          vacio
          (nodo
            (nodo
              vacio
              (nodo
                vacio
                vacio
                (nodo
                  vacio
                  vacio
                  (nodo
                    vacio
                    (nodo (fin 1983 8) (fin 5055 8) (fin 8127 8))
                    (nodo (fin 3007 8) vacio (fin 9151 8)))))
              (nodo
                vacio
                (nodo
                  (nodo (fin 603 7) (fin 3675 7) (fin 6747 7))
                  (nodo (fin 1627 7) (fin 4699 7) vacio)
                  vacio)
                vacio))
            vacio
            (nodo
              vacio
              vacio
              (nodo
                vacio
                (nodo
                  (nodo vacio (fin 3751 7) (fin 6823 7))
                  vacio
                  (nodo (fin 2727 7) (fin 5799 7) (fin 8871 7)))
                vacio)))))
      vacio)
    (nodo
      (nodo
        (nodo
          (nodo
            vacio
            vacio
            (nodo
              vacio
              vacio
              (nodo
                (nodo
                  (nodo (fin 303 7) (fin 3375 7) (fin 6447 7))
                  (nodo vacio (fin 4399 7) (fin 7471 7))
                  vacio)
                vacio
                vacio)))
          vacio
          (nodo
            (nodo
              vacio
              vacio
              (nodo
                vacio
                vacio
                (nodo
                  vacio
                  (nodo (fin 1959 7) (fin 5031 7) (fin 8103 7))
                  (nodo vacio (fin 6055 7) (fin 9127 7)))))
            (nodo
              (nodo
                (nodo
                  vacio
                  vacio
                  (nodo
                    (nodo (fin 703 8) vacio (fin 6847 8))
                    vacio
                    (nodo (fin 2751 8) (fin 5823 8) (fin 8895 8))))
                vacio
                vacio)
              (nodo
                vacio
                vacio
                (nodo
                  (nodo vacio (fin 3931 7) (fin 7003 7))
                  vacio
                  (nodo (fin 2907 7) (fin 5979 7) (fin 9051 7))))
              vacio)
            vacio))
        (nodo
          vacio
          (nodo
            (nodo
              vacio
              vacio
              (nodo
                vacio
                vacio
                (nodo
                  (nodo (fin 927 7) (fin 3999 7) (fin 7071 7))
                  (nodo (fin 1951 7) (fin 5023 7) vacio)
                  vacio)))
            vacio
            vacio)
          vacio)
        (nodo
          (nodo
            (nodo
              vacio
              (nodo
                vacio
                (nodo
                  vacio
                  (nodo
                    (nodo (fin 495 8) (fin 3567 8) (fin 6639 8))
                    (nodo (fin 1519 8) (fin 4591 8) vacio)
                    vacio)
                  vacio)
                vacio)
              vacio)
            vacio
            (nodo
              (nodo
                (nodo
                  (nodo
                    (nodo (fin 27 8) (fin 3099 8) (fin 6171 8))
                    (nodo (fin 1051 8) (fin 4123 8) vacio)
                    vacio)
                  vacio
                  vacio)
                vacio
                (nodo
                  (nodo
                    vacio
                    vacio
                    (nodo
                      vacio
                      (nodo (fin 1791 9) (fin 4863 9) (fin 7935 9))
                      (nodo (fin 2815 9) (fin 5887 9) vacio)))
                  vacio
                  vacio))
              vacio
              (nodo
                (nodo
                  (nodo
                    (nodo vacio (fin 3175 8) (fin 6247 8))
                    vacio
                    (nodo (fin 2151 8) (fin 5223 8) (fin 8295 8)))
                  vacio
                  vacio)
                vacio
                vacio)))
          (nodo
            vacio
            vacio
            (nodo
              vacio
              vacio
              (nodo
                vacio
                vacio
                (nodo
                  vacio
                  (nodo (fin 2031 7) (fin 5103 7) (fin 8175 7))
                  (nodo vacio (fin 6127 7) (fin 9199 7))))))
          (nodo
            vacio
            (nodo
              (nodo
                (nodo
                  vacio
                  (nodo (fin 1095 7) (fin 4167 7) (fin 7239 7))
                  (nodo vacio (fin 5191 7) (fin 8263 7)))
                vacio
                vacio)
              vacio
              vacio)
            (nodo
              vacio
              (nodo
                (nodo
                  vacio
                  (nodo
                    (nodo (fin 415 8) vacio (fin 6559 8))
                    vacio
                    (nodo (fin 2463 8) (fin 5535 8) (fin 8607 8)))
                  vacio)
                vacio
                vacio)
              (nodo
                vacio
                vacio
                (nodo
                  vacio
                  (nodo (fin 2043 7) (fin 5115 7) (fin 8187 7))
                  (nodo (fin 3067 7) (fin 6139 7) vacio)))))))
      (nodo
        (nodo
          (nodo
            vacio
            vacio
            (nodo
              vacio
              (nodo
                (nodo
                  vacio
                  (nodo (fin 1215 7) (fin 4287 7) (fin 7359 7))
                  (nodo (fin 2239 7) (fin 5311 7) vacio))
                vacio
                vacio)
              vacio))
          vacio
          vacio)
        vacio
        vacio)
      (nodo
        vacio
        (nodo
          vacio
          (nodo
            vacio
            vacio
            (nodo
              (nodo
                (nodo
                  (nodo
                    (nodo vacio (fin 3103 8) (fin 6175 8))
                    vacio
                    (nodo (fin 2079 8) (fin 5151 8) (fin 8223 8)))
                  vacio
                  vacio)
                vacio
                vacio)
              vacio
              vacio))
          (nodo
            vacio
            (nodo
              vacio
              (nodo
                (nodo
                  vacio
                  vacio
                  (nodo
                    vacio
                    (nodo (fin 1767 8) (fin 4839 8) (fin 7911 8))
                    (nodo (fin 2791 8) vacio (fin 8935 8))))
                vacio
                vacio)
              (nodo
                vacio
                (nodo
                  vacio
                  vacio
                  (nodo
                    vacio
                    (nodo
                      (nodo (fin 639 9) (fin 3711 9) (fin 6783 9))
                      (nodo (fin 1663 9) (fin 4735 9) vacio)
                      vacio)
                    vacio))
                (nodo
                  vacio
                  (nodo
                    (nodo (fin 667 8) vacio (fin 6811 8))
                    vacio
                    (nodo (fin 2715 8) (fin 5787 8) (fin 8859 8)))
                  vacio)))
            (nodo
              vacio
              vacio
              (nodo
                (nodo
                  (nodo
                    (nodo (fin 111 8) (fin 3183 8) (fin 6255 8))
                    (nodo (fin 1135 8) vacio (fin 7279 8))
                    vacio)
                  vacio
                  vacio)
                vacio
                vacio))))
        (nodo
          (nodo
            vacio
            (nodo
              vacio
              (nodo
                vacio
                (nodo
                  (nodo
                    vacio
                    (nodo (fin 1191 8) (fin 4263 8) (fin 7335 8))
                    (nodo (fin 2215 8) vacio (fin 8359 8)))
                  vacio
                  vacio)
                vacio)
              (nodo
                (nodo
                  (nodo
                    (nodo (fin 91 8) vacio (fin 6235 8))
                    vacio
                    (nodo (fin 2139 8) (fin 5211 8) (fin 8283 8)))
                  vacio
                  vacio)
                vacio
                (nodo
                  (nodo
                    vacio
                    (nodo
                      (nodo (fin 447 9) (fin 3519 9) (fin 6591 9))
                      (nodo vacio (fin 4543 9) (fin 7615 9))
                      vacio)
                    vacio)
                  vacio
                  vacio)))
            (nodo
              vacio
              vacio
              (nodo
                vacio
                (nodo
                  vacio
                  (nodo
                    (nodo (fin 559 8) vacio (fin 6703 8))
                    vacio
                    (nodo (fin 2607 8) (fin 5679 8) (fin 8751 8)))
                  vacio)
                vacio)))
          vacio
          (nodo
            vacio
            (nodo
              (nodo
                vacio
                (nodo
                  vacio
                  (nodo
                    (nodo
                      (nodo (fin 159 9) (fin 3231 9) (fin 6303 9))
                      (nodo vacio (fin 4255 9) (fin 7327 9))
                      vacio)
                    vacio
                    vacio)
                  vacio)
                (nodo
                  (nodo
                    vacio
                    (nodo (fin 1275 8) (fin 4347 8) (fin 7419 8))
                    (nodo vacio (fin 5371 8) (fin 8443 8)))
                  vacio
                  vacio))
              vacio
              (nodo
                vacio
                vacio
                (nodo
                  (nodo
                    (nodo (fin 327 8) (fin 3399 8) (fin 6471 8))
                    (nodo (fin 1351 8) vacio (fin 7495 8))
                    vacio)
                  vacio
                  vacio)))
            (nodo
              (nodo
                (nodo
                  vacio
                  vacio
                  (nodo
                    (nodo
                      vacio
                      (nodo (fin 1263 9) (fin 4335 9) (fin 7407 9))
                      (nodo (fin 2287 9) vacio (fin 8431 9)))
                    vacio
                    vacio))
                vacio
                vacio)
              vacio
              (nodo
                vacio
                (nodo
                  vacio
                  (nodo
                    vacio
                    vacio
                    (nodo
                      (nodo (fin 871 9) (fin 3943 9) vacio)
                      vacio
                      (nodo (fin 2919 9) (fin 5991 9) (fin 9063 9))))
                  vacio)
                (nodo
                  (nodo
                    vacio
                    vacio
                    (nodo
                      (nodo (fin 795 9) (fin 3867 9) (fin 6939 9))
                      (nodo (fin 1819 9) vacio (fin 7963 9))
                      vacio))
                  vacio
                  (nodo
                    vacio
                    vacio
                    (nodo
                      vacio
                      vacio
                      (nodo
                        (nodo (fin 1023 10) (fin 4095 10) (fin 7167 10))
                        (nodo vacio (fin 5119 10) (fin 8191 10))
                        vacio)))))))))))

def lector : ℕ → Arbol
  | 0 => lector0
  | 1 => lector1
  | 2 => lector2
  | 3 => lector3
  | 4 => lector4
  | 5 => lector5
  | 6 => lector6
  | 7 => lector7
  | 8 => lector8
  | 9 => lector9
  | 10 => lector10
  | _ => vacio

def prefijos : ℕ := 95503819320577731025162809541997229119957909253044984704359444057363756753333542132346442913314323788704201976509447608201425463978535952656856431994195949539368544304421898152480295302684657389326287445521343723574792604180501352108388659363394318813809054076698909549190725755108843749661238280066179268608
def inicio : ℕ := 21545516813582276086679457785362565398417658039688590277955890230719815923230805483050175122840177153717238840123174923154469768695534811039976458140633737018141838317439278536411212752380134754583154747695062582272
def pasoUno : ℕ := 750131400972114076844746496492732904434054840987992551737486402511717876556629920736195907336127753058132074333615260169665334249436980373709478008069397799953424768715083984569469607917460143815266289852066419156451328

end CodexBArbolesDeCita
#print axioms CodexBArbolesDeCita.lector
