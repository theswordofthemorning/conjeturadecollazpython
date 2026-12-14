/- Generado por generar_tres_unos.py. No editar a mano. -/
import TresUnos

namespace TresUnos
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def arbol4 : Arbol :=
  (.paridad
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.hoja 7 1 10)
            (.paridad
              (.hoja 783 3 10)
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 663 27 9)
                      (.paridad
                        (.hoja 631 9 8)
                        (.hoja 55 9 3)
                      )
                    )
                    (.paridad
                      (.paridad
                        (.hoja 4119 27 10)
                        (.paridad
                          (.hoja 13463 81 9)
                          (.paridad
                            (.hoja 3799 9 10)
                            (.hoja 1399 3 9)
                          )
                        )
                      )
                      (.paridad
                        (.hoja 775 243 3)
                        (.paridad
                          (.hoja 8279 9 11)
                          (.hoja 52503 27 11)
                        )
                      )
                    )
                  )
                  (.paridad
                    (.hoja 223 81 3)
                    (.paridad
                      (.hoja 1943 9 9)
                      (.hoja 2391 81 5)
                    )
                  )
                )
                (.hoja 55 1 6)
              )
            )
          )
          (.paridad
            (.hoja 55 27 3)
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 663 27 9)
                    (.paridad
                      (.hoja 631 9 8)
                      (.hoja 55 9 3)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 4119 27 10)
                      (.paridad
                        (.hoja 13463 81 9)
                        (.paridad
                          (.hoja 3799 9 10)
                          (.hoja 1399 3 9)
                        )
                      )
                    )
                    (.paridad
                      (.hoja 775 243 3)
                      (.paridad
                        (.hoja 8279 9 11)
                        (.hoja 52503 27 11)
                      )
                    )
                  )
                )
                (.paridad
                  (.hoja 223 81 3)
                  (.paridad
                    (.hoja 1943 9 9)
                    (.hoja 2391 81 5)
                  )
                )
              )
              (.hoja 1799 1 11)
            )
          )
        )
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.hoja 7 27 3)
                (.paridad
                  (.hoja 407 3 9)
                  (.hoja 663 27 5)
                )
              )
              (.paridad
                (.paridad
                  (.hoja 663 9 9)
                  (.paridad
                    (.hoja 7 3 3)
                    (.hoja 631 3 8)
                  )
                )
                (.paridad
                  (.paridad
                    (.hoja 127 81 3)
                    (.paridad
                      (.hoja 2135 3 11)
                      (.hoja 15639 9 11)
                    )
                  )
                  (.paridad
                    (.hoja 4119 9 10)
                    (.paridad
                      (.paridad
                        (.hoja 727 3 10)
                        (.hoja 375 1 9)
                      )
                      (.hoja 13463 27 9)
                    )
                  )
                )
              )
            )
            (.paridad
              (.hoja 7 3 3)
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 7 9 3)
                    (.paridad
                      (.hoja 87 9 5)
                      (.hoja 407 1 9)
                    )
                  )
                  (.paridad
                    (.hoja 2199 3 11)
                    (.paridad
                      (.hoja 663 3 9)
                      (.paridad
                        (.hoja 119 1 8)
                        (.hoja 7 1 3)
                      )
                    )
                  )
                )
                (.hoja 87 3 5)
              )
            )
          )
          (.hoja 391 1 9)
        )
      )
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.hoja 7 27 3)
              (.paridad
                (.hoja 407 3 9)
                (.hoja 663 27 5)
              )
            )
            (.paridad
              (.paridad
                (.hoja 663 9 9)
                (.paridad
                  (.hoja 7 3 3)
                  (.hoja 631 3 8)
                )
              )
              (.paridad
                (.paridad
                  (.hoja 127 81 3)
                  (.paridad
                    (.hoja 2135 3 11)
                    (.hoja 15639 9 11)
                  )
                )
                (.paridad
                  (.hoja 4119 9 10)
                  (.paridad
                    (.paridad
                      (.hoja 727 3 10)
                      (.hoja 375 1 9)
                    )
                    (.hoja 13463 27 9)
                  )
                )
              )
            )
          )
          (.hoja 183 9 5)
        )
        (.hoja 55 9 3)
      )
    )
    (.hoja 55 3 5)
  )
theorem control4 : comprueba arbol4 4 0 = true := by decide +kernel

def arbol5 : Arbol :=
  (.paridad
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.hoja 7 1 10)
            (.paridad
              (.hoja 783 3 10)
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 663 27 9)
                      (.paridad
                        (.hoja 631 9 8)
                        (.hoja 55 9 3)
                      )
                    )
                    (.paridad
                      (.paridad
                        (.hoja 4119 27 10)
                        (.paridad
                          (.hoja 13463 81 9)
                          (.paridad
                            (.hoja 3799 9 10)
                            (.hoja 1399 3 9)
                          )
                        )
                      )
                      (.paridad
                        (.hoja 775 243 3)
                        (.paridad
                          (.hoja 8279 9 11)
                          (.hoja 52503 27 11)
                        )
                      )
                    )
                  )
                  (.paridad
                    (.hoja 223 81 3)
                    (.paridad
                      (.hoja 1943 9 9)
                      (.hoja 2391 81 5)
                    )
                  )
                )
                (.hoja 55 1 6)
              )
            )
          )
          (.paridad
            (.hoja 55 27 3)
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 663 27 9)
                    (.paridad
                      (.hoja 631 9 8)
                      (.hoja 55 9 3)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 4119 27 10)
                      (.paridad
                        (.hoja 13463 81 9)
                        (.paridad
                          (.hoja 3799 9 10)
                          (.hoja 1399 3 9)
                        )
                      )
                    )
                    (.paridad
                      (.hoja 775 243 3)
                      (.paridad
                        (.hoja 8279 9 11)
                        (.hoja 52503 27 11)
                      )
                    )
                  )
                )
                (.paridad
                  (.hoja 223 81 3)
                  (.paridad
                    (.hoja 1943 9 9)
                    (.hoja 2391 81 5)
                  )
                )
              )
              (.hoja 1799 1 11)
            )
          )
        )
        (.hoja 151 9 5)
      )
      (.hoja 39 9 3)
    )
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.hoja 23 1 10)
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 7 27 3)
                      (.paridad
                        (.hoja 407 3 9)
                        (.hoja 663 27 5)
                      )
                    )
                    (.paridad
                      (.paridad
                        (.hoja 663 9 9)
                        (.paridad
                          (.hoja 7 3 3)
                          (.hoja 631 3 8)
                        )
                      )
                      (.hoja 14487 9 11)
                    )
                  )
                  (.paridad
                    (.hoja 7 3 3)
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 7 9 3)
                          (.paridad
                            (.hoja 87 9 5)
                            (.hoja 407 1 9)
                          )
                        )
                        (.paridad
                          (.hoja 2199 3 11)
                          (.paridad
                            (.hoja 663 3 9)
                            (.paridad
                              (.hoja 119 1 8)
                              (.hoja 7 1 3)
                            )
                          )
                        )
                      )
                      (.hoja 87 3 5)
                    )
                  )
                )
                (.hoja 1175 3 9)
              )
            )
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 7 27 3)
                    (.paridad
                      (.hoja 407 3 9)
                      (.hoja 663 27 5)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 663 9 9)
                      (.paridad
                        (.hoja 7 3 3)
                        (.hoja 631 3 8)
                      )
                    )
                    (.hoja 14487 9 11)
                  )
                )
                (.hoja 1303 1 11)
              )
              (.hoja 55 9 3)
            )
          )
          (.hoja 55 3 5)
        )
        (.hoja 15 3 3)
      )
      (.paridad
        (.paridad
          (.paridad
            (.hoja 87 27 5)
            (.hoja 919 3 9)
          )
          (.hoja 151 27 3)
        )
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 55 243 3)
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 4119 243 10)
                            (.paridad
                              (.hoja 96407 729 9)
                              (.paridad
                                (.hoja 31447 81 10)
                                (.hoja 12151 27 9)
                              )
                            )
                          )
                          (.paridad
                            (.hoja 4663 2187 3)
                            (.paridad
                              (.hoja 63575 81 11)
                              (.hoja 439575 243 11)
                            )
                          )
                        )
                        (.paridad
                          (.paridad
                            (.hoja 2935 81 8)
                            (.hoja 415 81 3)
                          )
                          (.hoja 97431 243 9)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 6551 81 9)
                          (.hoja 15351 729 5)
                        )
                        (.hoja 4759 729 3)
                      )
                    )
                    (.hoja 14087 9 11)
                  )
                )
                (.paridad
                  (.paridad
                    (.hoja 1927 27 9)
                    (.paridad
                      (.hoja 183 9 6)
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 2391 729 5)
                            (.hoja 24983 81 9)
                          )
                          (.hoja 4111 729 3)
                        )
                        (.paridad
                          (.paridad
                            (.hoja 28311 243 9)
                            (.paridad
                              (.hoja 7543 81 8)
                              (.hoja 559 81 3)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 59415 243 10)
                              (.paridad
                                (.hoja 137879 729 9)
                                (.paridad
                                  (.hoja 6007 27 9)
                                  (.hoja 77527 81 10)
                                )
                              )
                            )
                            (.paridad
                              (.hoja 8551 2187 3)
                              (.paridad
                                (.hoja 82007 81 11)
                                (.hoja 494871 243 11)
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                  (.hoja 7175 9 10)
                )
              )
              (.paridad
                (.hoja 1887 3 11)
                (.paridad
                  (.hoja 407 1 10)
                  (.hoja 2775 3 10)
                )
              )
            )
            (.paridad
              (.paridad
                (.hoja 471 81 5)
                (.hoja 4183 3 11)
              )
              (.hoja 559 81 3)
            )
          )
          (.paridad
            (.paridad
              (.paridad
                (.hoja 119 1 10)
                (.hoja 951 3 9)
              )
              (.hoja 159 27 3)
            )
            (.paridad
              (.hoja 375 3 8)
              (.hoja 23 3 3)
            )
          )
        )
      )
    )
  )
theorem control5 : comprueba arbol5 5 0 = true := by decide +kernel

def arbol7 : Arbol :=
  (.paridad
    (.paridad
      (.paridad
        (.hoja 7 27 3)
        (.paridad
          (.hoja 135 1 9)
          (.hoja 663 27 5)
        )
      )
      (.paridad
        (.paridad
          (.paridad
            (.hoja 15 27 3)
            (.paridad
              (.hoja 439 3 9)
              (.paridad
                (.paridad
                  (.hoja 127 81 3)
                  (.paridad
                    (.hoja 2135 3 11)
                    (.hoja 15639 9 11)
                  )
                )
                (.paridad
                  (.hoja 4119 9 10)
                  (.paridad
                    (.paridad
                      (.hoja 727 3 10)
                      (.hoja 375 1 9)
                    )
                    (.hoja 13463 27 9)
                  )
                )
              )
            )
          )
          (.paridad
            (.hoja 7 3 3)
            (.hoja 631 3 8)
          )
        )
        (.paridad
          (.paridad
            (.hoja 127 81 3)
            (.paridad
              (.hoja 711 1 11)
              (.hoja 2199 81 5)
            )
          )
          (.paridad
            (.paridad
              (.paridad
                (.hoja 687 3 11)
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 223 729 3)
                        (.paridad
                          (.hoja 11159 81 9)
                          (.hoja 17943 729 5)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 13463 729 9)
                              (.paridad
                                (.hoja 22231 81 10)
                                (.hoja 10615 27 9)
                              )
                            )
                            (.hoja 142359 243 10)
                          )
                          (.paridad
                            (.paridad
                              (.hoja 26711 81 11)
                              (.hoja 328983 243 11)
                            )
                            (.hoja 14383 2187 3)
                          )
                        )
                        (.paridad
                          (.paridad
                            (.hoja 127 81 3)
                            (.hoja 14455 81 8)
                          )
                          (.hoja 111255 243 9)
                        )
                      )
                    )
                    (.hoja 375 9 6)
                  )
                  (.paridad
                    (.hoja 783 243 3)
                    (.paridad
                      (.hoja 3511 243 5)
                      (.hoja 3287 27 7)
                    )
                  )
                )
              )
              (.paridad
                (.hoja 703 243 3)
                (.paridad
                  (.hoja 3351 243 5)
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 7255 243 11)
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 887 27 9)
                                    (.hoja 46807 81 10)
                                  )
                                  (.hoja 234647 729 9)
                                )
                                (.hoja 1130647 729 11)
                              )
                            )
                            (.hoja 21943 81 9)
                          )
                          (.hoja 3255 729 3)
                        )
                        (.paridad
                          (.hoja 199 81 3)
                          (.hoja 16759 81 8)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 3799 81 10)
                              (.hoja 7543 27 9)
                            )
                            (.hoja 220823 729 9)
                          )
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 143511 6561 11)
                                      (.paridad
                                        (.hoja 857751 6561 9)
                                        (.paridad
                                          (.hoja 6607 2187 3)
                                          (.hoja 491383 2187 8)
                                        )
                                      )
                                    )
                                    (.paridad
                                      (.hoja 41047 19683 3)
                                      (.paridad
                                        (.hoja 425879 2187 9)
                                        (.hoja 554487 19683 5)
                                      )
                                    )
                                  )
                                  (.hoja 8439 243 6)
                                )
                                (.hoja 655511 2187 9)
                              )
                              (.hoja 500759 729 10)
                            )
                            (.paridad
                              (.hoja 22087 6561 3)
                              (.paridad
                                (.hoja 687383 729 11)
                                (.paridad
                                  (.paridad
                                    (.hoja 37807 19683 3)
                                    (.paridad
                                      (.hoja 233079 19683 5)
                                      (.hoja 974231 2187 9)
                                    )
                                  )
                                  (.paridad
                                    (.paridad
                                      (.paridad
                                        (.hoja 2143 2187 3)
                                        (.hoja 348535 2187 8)
                                      )
                                      (.hoja 2502807 6561 9)
                                    )
                                    (.paridad
                                      (.paridad
                                        (.hoja 1662999 6561 10)
                                        (.paridad
                                          (.paridad
                                            (.hoja 418519 2187 10)
                                            (.hoja 256375 729 9)
                                          )
                                          (.hoja 8805527 19683 9)
                                        )
                                      )
                                      (.hoja 13370455 6561 11)
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                        (.paridad
                          (.paridad
                            (.hoja 15159 2187 5)
                            (.hoja 118871 81 11)
                          )
                          (.hoja 16327 2187 3)
                        )
                      )
                    )
                    (.paridad
                      (.hoja 2815 729 3)
                      (.paridad
                        (.hoja 20375 81 9)
                        (.hoja 23127 729 5)
                      )
                    )
                  )
                )
              )
            )
            (.paridad
              (.paridad
                (.hoja 727 3 10)
                (.hoja 375 1 9)
              )
              (.hoja 2991 3 10)
            )
          )
        )
      )
    )
    (.paridad
      (.hoja 7 3 3)
      (.paridad
        (.paridad
          (.paridad
            (.hoja 7 9 3)
            (.paridad
              (.hoja 87 9 5)
              (.hoja 407 1 9)
            )
          )
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 87 1 11)
                  (.hoja 3351 3 11)
                )
                (.hoja 127 27 3)
              )
              (.paridad
                (.hoja 1047 3 10)
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 7 9 3)
                      (.paridad
                        (.hoja 87 9 5)
                        (.hoja 407 1 9)
                      )
                    )
                    (.hoja 727 1 10)
                  )
                  (.hoja 4247 9 9)
                )
              )
            )
            (.paridad
              (.hoja 663 3 9)
              (.paridad
                (.hoja 119 1 8)
                (.hoja 7 1 3)
              )
            )
          )
        )
        (.hoja 87 3 5)
      )
    )
  )
theorem control7 : comprueba arbol7 7 0 = true := by decide +kernel

def arbol8 : Arbol :=
  (.paridad
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.hoja 15 1 11)
              (.paridad
                (.hoja 1175 9 9)
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 663 27 9)
                        (.paridad
                          (.hoja 631 9 8)
                          (.hoja 55 9 3)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 24727 81 11)
                          (.paridad
                            (.hoja 13463 81 9)
                            (.paridad
                              (.hoja 3799 9 10)
                              (.hoja 1399 3 9)
                            )
                          )
                        )
                        (.hoja 44119 27 11)
                      )
                    )
                    (.paridad
                      (.hoja 223 81 3)
                      (.paridad
                        (.hoja 1943 9 9)
                        (.hoja 2391 81 5)
                      )
                    )
                  )
                  (.hoja 55 1 6)
                )
              )
            )
            (.paridad
              (.hoja 55 27 3)
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 663 27 9)
                      (.paridad
                        (.hoja 631 9 8)
                        (.hoja 55 9 3)
                      )
                    )
                    (.paridad
                      (.paridad
                        (.hoja 4119 27 10)
                        (.paridad
                          (.hoja 13463 81 9)
                          (.paridad
                            (.hoja 3799 9 10)
                            (.hoja 1399 3 9)
                          )
                        )
                      )
                      (.paridad
                        (.hoja 775 243 3)
                        (.paridad
                          (.hoja 8279 9 11)
                          (.hoja 52503 27 11)
                        )
                      )
                    )
                  )
                  (.paridad
                    (.hoja 223 81 3)
                    (.paridad
                      (.hoja 1943 9 9)
                      (.hoja 2391 81 5)
                    )
                  )
                )
                (.hoja 5399 3 11)
              )
            )
          )
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 7 27 3)
                  (.paridad
                    (.hoja 407 3 9)
                    (.hoja 663 27 5)
                  )
                )
                (.paridad
                  (.paridad
                    (.hoja 663 9 9)
                    (.paridad
                      (.hoja 7 3 3)
                      (.hoja 631 3 8)
                    )
                  )
                  (.paridad
                    (.hoja 7255 9 11)
                    (.paridad
                      (.hoja 4119 9 10)
                      (.paridad
                        (.paridad
                          (.hoja 727 3 10)
                          (.hoja 375 1 9)
                        )
                        (.hoja 13463 27 9)
                      )
                    )
                  )
                )
              )
              (.paridad
                (.hoja 7 3 3)
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 7 9 3)
                      (.paridad
                        (.hoja 87 9 5)
                        (.hoja 407 1 9)
                      )
                    )
                    (.paridad
                      (.hoja 2199 3 11)
                      (.paridad
                        (.hoja 663 3 9)
                        (.paridad
                          (.hoja 119 1 8)
                          (.hoja 7 1 3)
                        )
                      )
                    )
                  )
                  (.hoja 87 3 5)
                )
              )
            )
            (.hoja 1175 3 9)
          )
        )
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.hoja 7 27 3)
                (.paridad
                  (.hoja 407 3 9)
                  (.hoja 663 27 5)
                )
              )
              (.paridad
                (.paridad
                  (.hoja 663 9 9)
                  (.paridad
                    (.hoja 7 3 3)
                    (.hoja 631 3 8)
                  )
                )
                (.paridad
                  (.paridad
                    (.hoja 127 81 3)
                    (.paridad
                      (.hoja 2135 3 11)
                      (.hoja 15639 9 11)
                    )
                  )
                  (.paridad
                    (.hoja 4119 9 10)
                    (.paridad
                      (.paridad
                        (.hoja 727 3 10)
                        (.hoja 375 1 9)
                      )
                      (.hoja 13463 27 9)
                    )
                  )
                )
              )
            )
            (.hoja 183 9 5)
          )
          (.hoja 55 9 3)
        )
      )
      (.hoja 55 3 5)
    )
    (.hoja 15 3 3)
  )
theorem control8 : comprueba arbol8 8 0 = true := by decide +kernel

def arbol10 : Arbol :=
  (.paridad
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.hoja 15 1 11)
              (.paridad
                (.hoja 1175 9 9)
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 663 27 9)
                        (.paridad
                          (.hoja 631 9 8)
                          (.hoja 55 9 3)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 24727 81 11)
                          (.paridad
                            (.hoja 13463 81 9)
                            (.paridad
                              (.hoja 3799 9 10)
                              (.hoja 1399 3 9)
                            )
                          )
                        )
                        (.hoja 44119 27 11)
                      )
                    )
                    (.paridad
                      (.hoja 223 81 3)
                      (.paridad
                        (.hoja 1943 9 9)
                        (.hoja 2391 81 5)
                      )
                    )
                  )
                  (.hoja 55 1 6)
                )
              )
            )
            (.paridad
              (.hoja 55 27 3)
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 663 27 9)
                      (.paridad
                        (.hoja 631 9 8)
                        (.hoja 55 9 3)
                      )
                    )
                    (.paridad
                      (.paridad
                        (.hoja 4119 27 10)
                        (.paridad
                          (.hoja 13463 81 9)
                          (.paridad
                            (.hoja 3799 9 10)
                            (.hoja 1399 3 9)
                          )
                        )
                      )
                      (.paridad
                        (.hoja 775 243 3)
                        (.paridad
                          (.hoja 8279 9 11)
                          (.hoja 52503 27 11)
                        )
                      )
                    )
                  )
                  (.paridad
                    (.hoja 223 81 3)
                    (.paridad
                      (.hoja 1943 9 9)
                      (.hoja 2391 81 5)
                    )
                  )
                )
                (.hoja 5399 3 11)
              )
            )
          )
          (.hoja 151 9 5)
        )
        (.hoja 39 9 3)
      )
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.hoja 23 1 10)
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 7 27 3)
                        (.paridad
                          (.hoja 407 3 9)
                          (.hoja 663 27 5)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 663 9 9)
                          (.paridad
                            (.hoja 7 3 3)
                            (.hoja 631 3 8)
                          )
                        )
                        (.hoja 14487 9 11)
                      )
                    )
                    (.paridad
                      (.hoja 7 3 3)
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 7 9 3)
                            (.paridad
                              (.hoja 87 9 5)
                              (.hoja 407 1 9)
                            )
                          )
                          (.paridad
                            (.hoja 2199 3 11)
                            (.paridad
                              (.hoja 663 3 9)
                              (.paridad
                                (.hoja 119 1 8)
                                (.hoja 7 1 3)
                              )
                            )
                          )
                        )
                        (.hoja 87 3 5)
                      )
                    )
                  )
                  (.hoja 1175 3 9)
                )
              )
              (.hoja 1111 1 11)
            )
            (.hoja 55 3 5)
          )
          (.hoja 15 3 3)
        )
        (.paridad
          (.paridad
            (.paridad
              (.hoja 87 27 5)
              (.hoja 919 3 9)
            )
            (.hoja 151 27 3)
          )
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 55 243 3)
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 4119 243 10)
                              (.paridad
                                (.hoja 96407 729 9)
                                (.paridad
                                  (.hoja 31447 81 10)
                                  (.hoja 12151 27 9)
                                )
                              )
                            )
                            (.paridad
                              (.hoja 4663 2187 3)
                              (.paridad
                                (.hoja 63575 81 11)
                                (.hoja 439575 243 11)
                              )
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 2935 81 8)
                              (.hoja 415 81 3)
                            )
                            (.hoja 97431 243 9)
                          )
                        )
                        (.paridad
                          (.paridad
                            (.hoja 6551 81 9)
                            (.hoja 15351 729 5)
                          )
                          (.hoja 4759 729 3)
                        )
                      )
                      (.hoja 14087 9 11)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 5783 81 9)
                      (.paridad
                        (.hoja 183 9 6)
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 2391 729 5)
                              (.hoja 24983 81 9)
                            )
                            (.hoja 4111 729 3)
                          )
                          (.paridad
                            (.paridad
                              (.hoja 28311 243 9)
                              (.paridad
                                (.hoja 7543 81 8)
                                (.hoja 559 81 3)
                              )
                            )
                            (.paridad
                              (.paridad
                                (.hoja 356503 729 11)
                                (.paridad
                                  (.hoja 137879 729 9)
                                  (.paridad
                                    (.hoja 6007 27 9)
                                    (.hoja 77527 81 10)
                                  )
                                )
                              )
                              (.hoja 486487 243 11)
                            )
                          )
                        )
                      )
                    )
                    (.hoja 14351 9 11)
                  )
                )
                (.paridad
                  (.hoja 2831 9 10)
                  (.paridad
                    (.hoja 407 1 10)
                    (.hoja 2775 3 10)
                  )
                )
              )
              (.paridad
                (.paridad
                  (.hoja 471 81 5)
                  (.hoja 4183 3 11)
                )
                (.hoja 559 81 3)
              )
            )
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 119 1 10)
                  (.hoja 951 3 9)
                )
                (.hoja 159 27 3)
              )
              (.paridad
                (.hoja 375 3 8)
                (.hoja 23 3 3)
              )
            )
          )
        )
      )
    )
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.hoja 7 81 3)
                (.paridad
                  (.hoja 663 81 5)
                  (.hoja 3479 9 9)
                )
              )
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 127 243 3)
                    (.paridad
                      (.hoja 2199 243 5)
                      (.hoja 14423 9 11)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 727 9 10)
                        (.hoja 887 3 9)
                      )
                      (.hoja 27287 81 9)
                    )
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 223 2187 3)
                                (.paridad
                                  (.hoja 17943 2187 5)
                                  (.hoja 94103 243 9)
                                )
                              )
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 127 243 3)
                                    (.hoja 35191 243 8)
                                  )
                                  (.hoja 235671 729 9)
                                )
                                (.hoja 1138839 729 11)
                              )
                            )
                            (.hoja 951 27 6)
                          )
                          (.hoja 74903 243 9)
                        )
                        (.hoja 58391 81 10)
                      )
                      (.paridad
                        (.hoja 2647 729 3)
                        (.paridad
                          (.hoja 79127 81 11)
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 3799 243 10)
                                      (.hoja 21367 81 9)
                                    )
                                    (.hoja 594071 2187 9)
                                  )
                                  (.hoja 418839 729 10)
                                )
                                (.hoja 928855 729 11)
                              )
                              (.paridad
                                (.hoja 138903 729 9)
                                (.paridad
                                  (.hoja 847 243 3)
                                  (.hoja 58231 243 8)
                                )
                              )
                            )
                            (.paridad
                              (.hoja 8647 2187 3)
                              (.paridad
                                (.hoja 61847 243 9)
                                (.hoja 69783 2187 5)
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 439 9 9)
                      (.paridad
                        (.paridad
                          (.hoja 24727 81 11)
                          (.paridad
                            (.hoja 13463 81 9)
                            (.paridad
                              (.hoja 3799 9 10)
                              (.hoja 1399 3 9)
                            )
                          )
                        )
                        (.hoja 44119 27 11)
                      )
                    )
                    (.hoja 447 81 3)
                  )
                  (.paridad
                    (.hoja 55 1 7)
                    (.hoja 2167 9 8)
                  )
                )
              )
            )
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 7 27 3)
                    (.paridad
                      (.hoja 407 3 9)
                      (.hoja 663 27 5)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 663 9 9)
                      (.paridad
                        (.hoja 7 3 3)
                        (.hoja 631 3 8)
                      )
                    )
                    (.hoja 14487 9 11)
                  )
                )
                (.hoja 1303 1 11)
              )
              (.hoja 55 9 3)
            )
          )
          (.paridad
            (.hoja 63 27 3)
            (.paridad
              (.hoja 343 27 5)
              (.hoja 343 3 7)
            )
          )
        )
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 55 81 5)
                  (.hoja 599 9 7)
                )
                (.hoja 351 81 3)
              )
              (.paridad
                (.hoja 55 3 6)
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 4119 81 10)
                        (.paridad
                          (.paridad
                            (.hoja 3799 27 10)
                            (.hoja 2935 9 9)
                          )
                          (.hoja 96407 243 9)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 8279 27 11)
                          (.hoja 107799 81 11)
                        )
                        (.hoja 4663 729 3)
                      )
                    )
                    (.paridad
                      (.hoja 14487 81 9)
                      (.paridad
                        (.hoja 2935 27 8)
                        (.hoja 199 27 3)
                      )
                    )
                  )
                  (.paridad
                    (.hoja 871 243 3)
                    (.paridad
                      (.hoja 6551 27 9)
                      (.hoja 7575 243 5)
                    )
                  )
                )
              )
            )
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 663 243 9)
                          (.paridad
                            (.hoja 5239 81 8)
                            (.hoja 487 81 3)
                          )
                        )
                        (.paridad
                          (.paridad
                            (.hoja 31767 243 10)
                            (.paridad
                              (.paridad
                                (.hoja 13015 81 10)
                                (.hoja 9079 27 9)
                              )
                              (.hoja 303767 729 9)
                            )
                          )
                          (.paridad
                            (.hoja 6607 2187 3)
                            (.paridad
                              (.hoja 218391 243 11)
                              (.hoja 155735 81 11)
                            )
                          )
                        )
                      )
                      (.paridad
                        (.hoja 1519 729 3)
                        (.paridad
                          (.hoja 15767 81 9)
                          (.hoja 20535 729 5)
                        )
                      )
                    )
                    (.hoja 311 9 6)
                  )
                  (.paridad
                    (.hoja 567 243 3)
                    (.paridad
                      (.hoja 1367 27 7)
                      (.hoja 6967 243 5)
                    )
                  )
                )
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 3463 81 9)
                      (.paridad
                        (.hoja 503 27 6)
                        (.paridad
                          (.paridad
                            (.hoja 3463 2187 3)
                            (.paridad
                              (.hoja 43415 243 9)
                              (.hoja 59415 2187 5)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 83607 729 9)
                              (.paridad
                                (.hoja 703 243 3)
                                (.hoja 53623 243 8)
                              )
                            )
                            (.paridad
                              (.paridad
                                (.hoja 12439 6561 3)
                                (.paridad
                                  (.hoja 550167 729 11)
                                  (.hoja 432215 243 11)
                                )
                              )
                              (.paridad
                                (.hoja 363543 729 10)
                                (.paridad
                                  (.hoja 552599 2187 9)
                                  (.paridad
                                    (.hoja 123607 243 10)
                                    (.hoja 41335 81 9)
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 1943 729 9)
                                  (.hoja 106071 6561 5)
                                )
                                (.hoja 26791 6561 3)
                              )
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 12151 729 8)
                                    (.hoja 3295 729 3)
                                  )
                                  (.hoja 705687 2187 9)
                                )
                                (.paridad
                                  (.paridad
                                    (.hoja 29935 19683 3)
                                    (.paridad
                                      (.hoja 1545495 2187 11)
                                      (.hoja 1261655 729 11)
                                    )
                                  )
                                  (.paridad
                                    (.paridad
                                      (.paridad
                                        (.hoja 13687 243 9)
                                        (.hoja 455383 729 10)
                                      )
                                      (.hoja 2418839 6561 9)
                                    )
                                    (.hoja 2105367 2187 10)
                                  )
                                )
                              )
                            )
                            (.hoja 2807 81 6)
                          )
                          (.hoja 72583 243 9)
                        )
                        (.hoja 55303 81 10)
                      )
                      (.paridad
                        (.paridad
                          (.hoja 34567 81 11)
                          (.paridad
                            (.paridad
                              (.hoja 9295 6561 3)
                              (.paridad
                                (.hoja 126359 729 9)
                                (.hoja 176055 6561 5)
                              )
                            )
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 179351 6561 9)
                                    (.paridad
                                      (.hoja 206551 729 10)
                                      (.hoja 96631 243 9)
                                    )
                                  )
                                  (.hoja 1358871 2187 10)
                                )
                                (.paridad
                                  (.paridad
                                    (.hoja 266327 729 11)
                                    (.hoja 3038487 2187 11)
                                  )
                                  (.hoja 134911 19683 3)
                                )
                              )
                              (.paridad
                                (.paridad
                                  (.hoja 1351 729 3)
                                  (.hoja 136567 729 8)
                                )
                                (.hoja 1078935 2187 9)
                              )
                            )
                          )
                        )
                        (.hoja 16039 2187 3)
                      )
                    )
                  )
                  (.paridad
                    (.hoja 2431 729 3)
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 55 243 3)
                              (.hoja 32887 243 8)
                            )
                            (.hoja 208023 729 9)
                          )
                          (.paridad
                            (.paridad
                              (.hoja 114711 729 10)
                              (.paridad
                                (.paridad
                                  (.hoja 40663 243 10)
                                  (.hoja 27511 81 9)
                                )
                                (.hoja 925847 2187 9)
                              )
                            )
                            (.paridad
                              (.paridad
                                (.hoja 100439 243 11)
                                (.hoja 1047831 729 11)
                              )
                              (.hoja 47431 6561 3)
                            )
                          )
                        )
                        (.paridad
                          (.paridad
                            (.hoja 12759 2187 5)
                            (.hoja 84887 243 9)
                          )
                          (.hoja 15127 2187 3)
                        )
                      )
                      (.hoja 22359 729 5)
                    )
                  )
                )
              )
              (.paridad
                (.paridad
                  (.hoja 1623 243 5)
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 775 2187 3)
                          (.paridad
                            (.hoja 45143 81 11)
                            (.hoja 54039 2187 5)
                          )
                        )
                        (.paridad
                          (.paridad
                            (.hoja 54935 729 9)
                            (.paridad
                              (.hoja 4471 27 9)
                              (.hoja 68311 81 10)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 10423 6561 3)
                              (.paridad
                                (.hoja 521495 729 11)
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 1426519 6561 11)
                                      (.paridad
                                        (.paridad
                                          (.paridad
                                            (.hoja 169687 2187 10)
                                            (.hoja 214903 729 9)
                                          )
                                          (.hoja 6566039 19683 9)
                                        )
                                        (.hoja 5395479 6561 10)
                                      )
                                    )
                                    (.paridad
                                      (.paridad
                                        (.hoja 99703 2187 8)
                                        (.hoja 11863 2187 3)
                                      )
                                      (.hoja 2876055 6561 9)
                                    )
                                  )
                                  (.paridad
                                    (.hoja 72799 19683 3)
                                    (.paridad
                                      (.hoja 303063 19683 5)
                                      (.hoja 1098647 2187 9)
                                    )
                                  )
                                )
                              )
                            )
                            (.paridad
                              (.hoja 334871 729 10)
                              (.paridad
                                (.hoja 531095 2187 9)
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 1636503 6561 11)
                                      (.paridad
                                        (.paridad
                                          (.hoja 2719 2187 3)
                                          (.hoja 366967 2187 8)
                                        )
                                        (.hoja 2723991 6561 9)
                                      )
                                    )
                                    (.paridad
                                      (.hoja 58543 19683 3)
                                      (.paridad
                                        (.hoja 274551 19683 5)
                                        (.hoja 1047959 2187 9)
                                      )
                                    )
                                  )
                                  (.hoja 15351 243 6)
                                )
                              )
                            )
                          )
                        )
                      )
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 3511 81 9)
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 27287 729 9)
                                  (.paridad
                                    (.hoja 3959 27 9)
                                    (.hoja 65239 81 10)
                                  )
                                )
                                (.hoja 964759 729 11)
                              )
                              (.hoja 394327 243 11)
                            )
                          )
                          (.hoja 3903 729 3)
                        )
                        (.paridad
                          (.hoja 271 81 3)
                          (.hoja 19063 81 8)
                        )
                      )
                    )
                    (.paridad
                      (.paridad
                        (.hoja 4983 729 5)
                        (.hoja 29591 81 9)
                      )
                      (.hoja 5407 729 3)
                    )
                  )
                )
                (.hoja 1783 243 3)
              )
            )
          )
          (.paridad
            (.hoja 271 81 3)
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 223 243 3)
                  (.paridad
                    (.hoja 2391 243 5)
                    (.hoja 11159 27 9)
                  )
                )
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 631 27 8)
                      (.hoja 127 27 3)
                    )
                    (.paridad
                      (.hoja 663 243 3)
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 727 27 10)
                                (.hoja 2423 9 9)
                              )
                              (.hoja 68759 243 9)
                            )
                            (.hoja 50199 81 10)
                          )
                          (.hoja 117847 81 11)
                        )
                        (.hoja 12727 27 9)
                      )
                    )
                  )
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 8975 81 10)
                        (.paridad
                          (.hoja 1399 9 9)
                          (.hoja 22231 27 10)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 33431 729 9)
                            (.paridad
                              (.hoja 1527 81 6)
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 111255 2187 9)
                                    (.paridad
                                      (.hoja 55927 729 8)
                                      (.hoja 4663 729 3)
                                    )
                                  )
                                  (.paridad
                                    (.paridad
                                      (.hoja 2347159 6561 11)
                                      (.paridad
                                        (.hoja 1133207 6561 9)
                                        (.paridad
                                          (.hoja 52087 243 9)
                                          (.hoja 685783 729 10)
                                        )
                                      )
                                    )
                                    (.hoja 3804247 2187 11)
                                  )
                                )
                                (.paridad
                                  (.hoja 23551 6561 3)
                                  (.paridad
                                    (.hoja 177047 729 9)
                                    (.hoja 204567 6561 5)
                                  )
                                )
                              )
                            )
                          )
                          (.hoja 112655 81 11)
                        )
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 2815 6561 3)
                                (.paridad
                                  (.hoja 103319 729 9)
                                  (.hoja 163095 6561 5)
                                )
                              )
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 170007 2187 10)
                                    (.paridad
                                      (.hoja 967319 6561 9)
                                      (.paridad
                                        (.hoja 49015 243 9)
                                        (.hoja 667351 729 10)
                                      )
                                    )
                                  )
                                  (.paridad
                                    (.hoja 51319 19683 3)
                                    (.paridad
                                      (.hoja 616535 729 11)
                                      (.hoja 4089111 2187 11)
                                    )
                                  )
                                )
                                (.paridad
                                  (.paridad
                                    (.hoja 37495 729 8)
                                    (.hoja 4087 729 3)
                                  )
                                  (.hoja 1009815 2187 9)
                                )
                              )
                            )
                            (.hoja 118535 81 11)
                          )
                          (.hoja 16255 2187 3)
                        )
                      )
                    )
                    (.paridad
                      (.hoja 2719 729 3)
                      (.paridad
                        (.hoja 26711 27 11)
                        (.hoja 22935 729 5)
                      )
                    )
                  )
                )
              )
              (.hoja 2487 81 5)
            )
          )
        )
      )
      (.paridad
        (.paridad
          (.hoja 183 27 5)
          (.paridad
            (.paridad
              (.paridad
                (.hoja 407 9 9)
                (.hoja 1527 81 5)
              )
              (.hoja 439 81 3)
            )
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 7 9 3)
                  (.hoja 1399 9 8)
                )
                (.paridad
                  (.hoja 231 81 3)
                  (.paridad
                    (.hoja 1975 9 9)
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 2135 9 11)
                          (.hoja 34071 27 11)
                        )
                        (.hoja 1423 243 3)
                      )
                      (.paridad
                        (.hoja 13335 27 10)
                        (.paridad
                          (.paridad
                            (.hoja 375 3 9)
                            (.hoja 6871 9 10)
                          )
                          (.hoja 41111 81 9)
                        )
                      )
                    )
                  )
                )
              )
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 2135 9 11)
                    (.hoja 4791 243 5)
                  )
                  (.hoja 1423 243 3)
                )
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 703 729 3)
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 14487 729 9)
                              (.paridad
                                (.hoja 16759 243 8)
                                (.hoja 1495 243 3)
                              )
                            )
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 107799 729 11)
                                  (.hoja 284759 243 11)
                                )
                                (.hoja 33823 6561 3)
                              )
                              (.paridad
                                (.paridad
                                  (.hoja 220823 2187 9)
                                  (.paridad
                                    (.hoja 86743 243 10)
                                    (.hoja 35191 81 9)
                                  )
                                )
                                (.hoja 667671 729 10)
                              )
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 20375 243 9)
                              (.hoja 46455 2187 5)
                            )
                            (.hoja 14479 2187 3)
                          )
                        )
                        (.hoja 44807 27 11)
                      )
                    )
                    (.paridad
                      (.hoja 10247 27 10)
                      (.paridad
                        (.paridad
                          (.hoja 375 27 6)
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 11159 243 9)
                                (.hoja 41271 2187 5)
                              )
                              (.hoja 11887 2187 3)
                            )
                            (.paridad
                              (.paridad
                                (.hoja 320599 729 11)
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 22231 243 10)
                                      (.hoja 24439 81 9)
                                    )
                                    (.hoja 759959 2187 9)
                                  )
                                  (.hoja 640023 729 10)
                                )
                              )
                              (.paridad
                                (.paridad
                                  (.hoja 14455 243 8)
                                  (.hoja 1423 243 3)
                                )
                                (.hoja 360087 729 9)
                              )
                            )
                          )
                        )
                        (.hoja 77583 81 10)
                      )
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 375 3 9)
                      (.hoja 6871 9 10)
                    )
                    (.hoja 18271 9 11)
                  )
                )
              )
            )
          )
        )
        (.hoja 199 27 3)
      )
    )
  )
theorem control10 : comprueba arbol10 10 0 = true := by decide +kernel

def arbol11 : Arbol :=
  (.paridad
    (.paridad
      (.hoja 7 9 3)
      (.paridad
        (.hoja 87 9 5)
        (.paridad
          (.paridad
            (.paridad
              (.hoja 87 27 5)
              (.hoja 919 3 9)
            )
            (.hoja 151 27 3)
          )
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 55 243 3)
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 4119 243 10)
                              (.paridad
                                (.hoja 96407 729 9)
                                (.paridad
                                  (.hoja 31447 81 10)
                                  (.hoja 12151 27 9)
                                )
                              )
                            )
                            (.paridad
                              (.hoja 4663 2187 3)
                              (.paridad
                                (.hoja 63575 81 11)
                                (.hoja 439575 243 11)
                              )
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 2935 81 8)
                              (.hoja 415 81 3)
                            )
                            (.hoja 97431 243 9)
                          )
                        )
                        (.paridad
                          (.paridad
                            (.hoja 6551 81 9)
                            (.hoja 15351 729 5)
                          )
                          (.hoja 4759 729 3)
                        )
                      )
                      (.hoja 14087 9 11)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 5783 81 9)
                      (.paridad
                        (.hoja 183 9 6)
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 2391 729 5)
                              (.hoja 24983 81 9)
                            )
                            (.hoja 4111 729 3)
                          )
                          (.paridad
                            (.paridad
                              (.hoja 28311 243 9)
                              (.paridad
                                (.hoja 7543 81 8)
                                (.hoja 559 81 3)
                              )
                            )
                            (.paridad
                              (.paridad
                                (.hoja 356503 729 11)
                                (.paridad
                                  (.hoja 137879 729 9)
                                  (.paridad
                                    (.hoja 6007 27 9)
                                    (.hoja 77527 81 10)
                                  )
                                )
                              )
                              (.hoja 486487 243 11)
                            )
                          )
                        )
                      )
                    )
                    (.hoja 14351 9 11)
                  )
                )
                (.paridad
                  (.hoja 2831 9 10)
                  (.paridad
                    (.hoja 407 1 10)
                    (.hoja 2775 3 10)
                  )
                )
              )
              (.paridad
                (.paridad
                  (.hoja 471 81 5)
                  (.hoja 4183 3 11)
                )
                (.hoja 559 81 3)
              )
            )
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 119 1 10)
                  (.hoja 951 3 9)
                )
                (.hoja 159 27 3)
              )
              (.paridad
                (.hoja 375 3 8)
                (.hoja 23 3 3)
              )
            )
          )
        )
      )
    )
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.hoja 7 81 3)
                (.paridad
                  (.hoja 663 81 5)
                  (.hoja 3479 9 9)
                )
              )
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 127 243 3)
                    (.paridad
                      (.hoja 2199 243 5)
                      (.hoja 14423 9 11)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 727 9 10)
                        (.hoja 887 3 9)
                      )
                      (.hoja 27287 81 9)
                    )
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 223 2187 3)
                                (.paridad
                                  (.hoja 17943 2187 5)
                                  (.hoja 94103 243 9)
                                )
                              )
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 127 243 3)
                                    (.hoja 35191 243 8)
                                  )
                                  (.hoja 235671 729 9)
                                )
                                (.hoja 1138839 729 11)
                              )
                            )
                            (.hoja 951 27 6)
                          )
                          (.hoja 74903 243 9)
                        )
                        (.hoja 58391 81 10)
                      )
                      (.paridad
                        (.hoja 2647 729 3)
                        (.paridad
                          (.hoja 79127 81 11)
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 3799 243 10)
                                      (.hoja 21367 81 9)
                                    )
                                    (.hoja 594071 2187 9)
                                  )
                                  (.hoja 418839 729 10)
                                )
                                (.hoja 928855 729 11)
                              )
                              (.paridad
                                (.hoja 138903 729 9)
                                (.paridad
                                  (.hoja 847 243 3)
                                  (.hoja 58231 243 8)
                                )
                              )
                            )
                            (.paridad
                              (.hoja 8647 2187 3)
                              (.paridad
                                (.hoja 61847 243 9)
                                (.hoja 69783 2187 5)
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 439 9 9)
                      (.paridad
                        (.paridad
                          (.hoja 24727 81 11)
                          (.paridad
                            (.hoja 13463 81 9)
                            (.paridad
                              (.hoja 3799 9 10)
                              (.hoja 1399 3 9)
                            )
                          )
                        )
                        (.hoja 44119 27 11)
                      )
                    )
                    (.hoja 447 81 3)
                  )
                  (.paridad
                    (.hoja 55 1 7)
                    (.hoja 2167 9 8)
                  )
                )
              )
            )
            (.hoja 471 27 5)
          )
          (.hoja 127 27 3)
        )
        (.paridad
          (.paridad
            (.paridad
              (.hoja 55 81 3)
              (.paridad
                (.hoja 1799 3 11)
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 4119 81 10)
                        (.paridad
                          (.paridad
                            (.hoja 3799 27 10)
                            (.hoja 2935 9 9)
                          )
                          (.hoja 96407 243 9)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 8279 27 11)
                          (.hoja 107799 81 11)
                        )
                        (.hoja 4663 729 3)
                      )
                    )
                    (.paridad
                      (.hoja 14487 81 9)
                      (.paridad
                        (.hoja 2935 27 8)
                        (.hoja 199 27 3)
                      )
                    )
                  )
                  (.paridad
                    (.hoja 871 243 3)
                    (.paridad
                      (.hoja 6551 27 9)
                      (.hoja 7575 243 5)
                    )
                  )
                )
              )
            )
            (.paridad
              (.hoja 1031 3 10)
              (.paridad
                (.hoja 1927 9 9)
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 223 243 3)
                      (.paridad
                        (.hoja 2391 243 5)
                        (.hoja 11159 27 9)
                      )
                    )
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 631 27 8)
                          (.hoja 127 27 3)
                        )
                        (.hoja 28311 81 9)
                      )
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 13463 243 9)
                            (.paridad
                              (.hoja 1399 9 9)
                              (.hoja 22231 27 10)
                            )
                          )
                          (.hoja 59415 81 10)
                        )
                        (.paridad
                          (.hoja 2719 729 3)
                          (.paridad
                            (.hoja 26711 27 11)
                            (.hoja 163095 81 11)
                          )
                        )
                      )
                    )
                  )
                  (.hoja 183 3 6)
                )
              )
            )
          )
          (.paridad
            (.paridad
              (.paridad
                (.hoja 7 9 3)
                (.paridad
                  (.hoja 87 9 5)
                  (.hoja 407 1 9)
                )
              )
              (.hoja 727 1 10)
            )
            (.hoja 1415 3 9)
          )
        )
      )
      (.paridad
        (.paridad
          (.hoja 15 9 3)
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 87 1 11)
                  (.hoja 3351 3 11)
                )
                (.hoja 127 27 3)
              )
              (.paridad
                (.hoja 1047 3 10)
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 7 9 3)
                      (.paridad
                        (.hoja 87 9 5)
                        (.hoja 407 1 9)
                      )
                    )
                    (.hoja 727 1 10)
                  )
                  (.hoja 4247 9 9)
                )
              )
            )
            (.hoja 439 1 9)
          )
        )
        (.paridad
          (.hoja 119 1 8)
          (.hoja 7 1 3)
        )
      )
    )
  )
theorem control11 : comprueba arbol11 11 0 = true := by decide +kernel

def arbol13 : Arbol :=
  (.hoja 7 1 4)
theorem control13 : comprueba arbol13 13 0 = true := by decide +kernel

def arbol14 : Arbol :=
  (.paridad
    (.paridad
      (.paridad
        (.paridad
          (.hoja 7 27 3)
          (.paridad
            (.hoja 407 3 9)
            (.hoja 663 27 5)
          )
        )
        (.paridad
          (.paridad
            (.paridad
              (.hoja 15 27 3)
              (.paridad
                (.hoja 439 3 9)
                (.paridad
                  (.paridad
                    (.hoja 127 81 3)
                    (.paridad
                      (.hoja 2135 3 11)
                      (.hoja 15639 9 11)
                    )
                  )
                  (.paridad
                    (.hoja 4119 9 10)
                    (.paridad
                      (.paridad
                        (.hoja 727 3 10)
                        (.hoja 375 1 9)
                      )
                      (.hoja 13463 27 9)
                    )
                  )
                )
              )
            )
            (.paridad
              (.hoja 7 3 3)
              (.hoja 631 3 8)
            )
          )
          (.paridad
            (.paridad
              (.hoja 127 81 3)
              (.paridad
                (.hoja 2135 3 11)
                (.hoja 2199 81 5)
              )
            )
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 1031 9 10)
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 223 729 3)
                          (.paridad
                            (.hoja 11159 81 9)
                            (.hoja 17943 729 5)
                          )
                        )
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 13463 729 9)
                                (.paridad
                                  (.hoja 22231 81 10)
                                  (.hoja 10615 27 9)
                                )
                              )
                              (.hoja 142359 243 10)
                            )
                            (.paridad
                              (.paridad
                                (.hoja 26711 81 11)
                                (.hoja 328983 243 11)
                              )
                              (.hoja 14383 2187 3)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 127 81 3)
                              (.hoja 14455 81 8)
                            )
                            (.hoja 111255 243 9)
                          )
                        )
                      )
                      (.hoja 375 9 6)
                    )
                    (.hoja 11143 27 9)
                  )
                )
                (.paridad
                  (.hoja 703 243 3)
                  (.paridad
                    (.hoja 7943 9 11)
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 14487 243 9)
                          (.paridad
                            (.hoja 199 81 3)
                            (.hoja 16759 81 8)
                          )
                        )
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 3799 81 10)
                                (.hoja 7543 27 9)
                              )
                              (.hoja 220823 729 9)
                            )
                            (.hoja 170007 243 10)
                          )
                          (.paridad
                            (.paridad
                              (.hoja 107799 243 11)
                              (.hoja 118871 81 11)
                            )
                            (.hoja 16327 2187 3)
                          )
                        )
                      )
                      (.paridad
                        (.hoja 2815 729 3)
                        (.paridad
                          (.hoja 20375 81 9)
                          (.hoja 23127 729 5)
                        )
                      )
                    )
                  )
                )
              )
              (.paridad
                (.paridad
                  (.hoja 727 3 10)
                  (.hoja 375 1 9)
                )
                (.hoja 5983 3 11)
              )
            )
          )
        )
      )
      (.paridad
        (.hoja 7 3 3)
        (.paridad
          (.paridad
            (.paridad
              (.hoja 7 9 3)
              (.paridad
                (.hoja 87 9 5)
                (.hoja 407 1 9)
              )
            )
            (.paridad
              (.paridad
                (.hoja 1111 3 11)
                (.paridad
                  (.hoja 1047 3 10)
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 7 9 3)
                        (.paridad
                          (.hoja 87 9 5)
                          (.hoja 407 1 9)
                        )
                      )
                      (.hoja 727 1 10)
                    )
                    (.hoja 4247 9 9)
                  )
                )
              )
              (.paridad
                (.hoja 663 3 9)
                (.paridad
                  (.hoja 119 1 8)
                  (.hoja 7 1 3)
                )
              )
            )
          )
          (.hoja 87 3 5)
        )
      )
    )
    (.paridad
      (.paridad
        (.hoja 55 9 5)
        (.hoja 87 1 7)
      )
      (.hoja 63 9 3)
    )
  )
theorem control14 : comprueba arbol14 14 0 = true := by decide +kernel

def arbol16 : Arbol :=
  (.paridad
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.hoja 23 1 10)
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 7 27 3)
                    (.paridad
                      (.hoja 407 3 9)
                      (.hoja 663 27 5)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 663 9 9)
                      (.paridad
                        (.hoja 7 3 3)
                        (.hoja 631 3 8)
                      )
                    )
                    (.hoja 14487 9 11)
                  )
                )
                (.paridad
                  (.hoja 7 3 3)
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 7 9 3)
                        (.paridad
                          (.hoja 87 9 5)
                          (.hoja 407 1 9)
                        )
                      )
                      (.paridad
                        (.hoja 2199 3 11)
                        (.paridad
                          (.hoja 663 3 9)
                          (.paridad
                            (.hoja 119 1 8)
                            (.hoja 7 1 3)
                          )
                        )
                      )
                    )
                    (.hoja 87 3 5)
                  )
                )
              )
              (.hoja 1175 3 9)
            )
          )
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 7 27 3)
                  (.paridad
                    (.hoja 407 3 9)
                    (.hoja 663 27 5)
                  )
                )
                (.paridad
                  (.paridad
                    (.hoja 663 9 9)
                    (.paridad
                      (.hoja 7 3 3)
                      (.hoja 631 3 8)
                    )
                  )
                  (.paridad
                    (.hoja 7255 9 11)
                    (.paridad
                      (.hoja 4119 9 10)
                      (.paridad
                        (.paridad
                          (.hoja 727 3 10)
                          (.hoja 375 1 9)
                        )
                        (.hoja 13463 27 9)
                      )
                    )
                  )
                )
              )
              (.hoja 1303 1 11)
            )
            (.hoja 55 9 3)
          )
        )
        (.hoja 55 3 5)
      )
      (.hoja 15 3 3)
    )
    (.paridad
      (.paridad
        (.paridad
          (.hoja 87 27 5)
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 55 729 3)
                      (.paridad
                        (.hoja 14087 27 11)
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 2935 243 8)
                                (.hoja 1063 243 3)
                              )
                              (.hoja 221847 729 9)
                            )
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 96407 2187 9)
                                  (.paridad
                                    (.hoja 12151 81 9)
                                    (.hoja 197335 243 10)
                                  )
                                )
                                (.hoja 501783 729 10)
                              )
                              (.paridad
                                (.hoja 22159 6561 3)
                                (.paridad
                                  (.hoja 229463 243 11)
                                  (.hoja 1434903 729 11)
                                )
                              )
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 15351 2187 5)
                              (.hoja 89495 243 9)
                            )
                            (.hoja 16423 2187 3)
                          )
                        )
                      )
                    )
                    (.paridad
                      (.hoja 7175 27 10)
                      (.paridad
                        (.hoja 31503 81 10)
                        (.paridad
                          (.hoja 759 27 6)
                          (.paridad
                            (.paridad
                              (.hoja 4111 2187 3)
                              (.paridad
                                (.hoja 25719 2187 5)
                                (.hoja 107927 243 9)
                              )
                            )
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 7543 243 8)
                                  (.hoja 1207 243 3)
                                )
                                (.hoja 277143 729 9)
                              )
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 137879 2187 9)
                                    (.paridad
                                      (.hoja 77527 243 10)
                                      (.hoja 33655 81 9)
                                    )
                                  )
                                  (.hoja 557079 729 10)
                                )
                                (.hoja 1481815 729 11)
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 407 3 10)
                      (.hoja 5847 9 10)
                    )
                    (.hoja 14175 9 11)
                  )
                )
                (.paridad
                  (.hoja 559 243 3)
                  (.paridad
                    (.hoja 3063 243 5)
                    (.hoja 16471 9 11)
                  )
                )
              )
              (.paridad
                (.paridad
                  (.hoja 375 9 8)
                  (.hoja 47 9 3)
                )
                (.paridad
                  (.paridad
                    (.hoja 951 9 9)
                    (.hoja 2167 3 10)
                  )
                  (.hoja 591 81 3)
                )
              )
            )
            (.paridad
              (.paridad
                (.hoja 919 9 9)
                (.hoja 1815 81 5)
              )
              (.hoja 583 81 3)
            )
          )
        )
        (.hoja 151 27 3)
      )
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.hoja 55 243 3)
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 3095 729 10)
                              (.paridad
                                (.hoja 282263 2187 9)
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.paridad
                                        (.hoja 52631 2187 9)
                                        (.hoja 344535 19683 5)
                                      )
                                      (.hoja 93535 19683 3)
                                    )
                                    (.paridad
                                      (.hoja 4622487 6561 11)
                                      (.paridad
                                        (.paridad
                                          (.hoja 118135 2187 8)
                                          (.hoja 12439 2187 3)
                                        )
                                        (.hoja 3097239 6561 9)
                                      )
                                    )
                                  )
                                  (.hoja 13623 243 6)
                                )
                              )
                            )
                            (.paridad
                              (.paridad
                                (.hoja 189719 729 11)
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 263319 6561 9)
                                      (.paridad
                                        (.hoja 161911 2187 8)
                                        (.hoja 13807 2187 3)
                                      )
                                    )
                                    (.paridad
                                      (.hoja 4412503 6561 11)
                                      (.paridad
                                        (.paridad
                                          (.hoja 2087063 19683 9)
                                          (.paridad
                                            (.hoja 131959 729 9)
                                            (.hoja 1911511 2187 10)
                                          )
                                        )
                                        (.hoja 6141975 6561 10)
                                      )
                                    )
                                  )
                                  (.paridad
                                    (.paridad
                                      (.hoja 227735 2187 9)
                                      (.hoja 443031 19683 5)
                                    )
                                    (.hoja 142783 19683 3)
                                  )
                                )
                              )
                              (.hoja 39583 6561 3)
                            )
                          )
                          (.paridad
                            (.hoja 96407 729 9)
                            (.paridad
                              (.hoja 31447 81 10)
                              (.hoja 12151 27 9)
                            )
                          )
                        )
                        (.paridad
                          (.hoja 4663 2187 3)
                          (.paridad
                            (.hoja 63575 81 11)
                            (.hoja 61815 2187 5)
                          )
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 2935 81 8)
                          (.hoja 415 81 3)
                        )
                        (.paridad
                          (.paridad
                            (.hoja 8119 81 9)
                            (.paridad
                              (.hoja 173143 243 11)
                              (.paridad
                                (.hoja 632983 729 11)
                                (.paridad
                                  (.paridad
                                    (.hoja 19159 81 10)
                                    (.hoja 10103 27 9)
                                  )
                                  (.hoja 359063 729 9)
                                )
                              )
                            )
                          )
                          (.hoja 5199 729 3)
                        )
                      )
                    )
                    (.paridad
                      (.paridad
                        (.hoja 6551 81 9)
                        (.hoja 15351 729 5)
                      )
                      (.hoja 4759 729 3)
                    )
                  )
                  (.hoja 5943 243 5)
                )
              )
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 135 243 3)
                    (.paridad
                      (.hoja 983 27 7)
                      (.hoja 6103 243 5)
                    )
                  )
                  (.paridad
                    (.hoja 183 9 6)
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 2391 729 5)
                          (.hoja 24983 81 9)
                        )
                        (.hoja 4111 729 3)
                      )
                      (.paridad
                        (.paridad
                          (.hoja 28311 243 9)
                          (.paridad
                            (.hoja 7543 81 8)
                            (.hoja 559 81 3)
                          )
                        )
                        (.paridad
                          (.paridad
                            (.hoja 59415 243 10)
                            (.paridad
                              (.hoja 137879 729 9)
                              (.paridad
                                (.hoja 6007 27 9)
                                (.hoja 77527 81 10)
                              )
                            )
                          )
                          (.paridad
                            (.hoja 8551 2187 3)
                            (.paridad
                              (.hoja 82007 81 11)
                              (.hoja 494871 243 11)
                            )
                          )
                        )
                      )
                    )
                  )
                )
                (.hoja 4783 3 11)
              )
            )
            (.paridad
              (.hoja 943 3 10)
              (.paridad
                (.hoja 407 1 10)
                (.hoja 2775 3 10)
              )
            )
          )
          (.paridad
            (.paridad
              (.hoja 471 81 5)
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 663 243 5)
                    (.hoja 8087 27 9)
                  )
                  (.hoja 1303 243 3)
                )
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 727 27 10)
                          (.hoja 2423 9 9)
                        )
                        (.hoja 45839 81 10)
                      )
                      (.paridad
                        (.paridad
                          (.hoja 2647 2187 3)
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.paridad
                                        (.hoja 3799 729 10)
                                        (.hoja 62839 243 9)
                                      )
                                      (.hoja 1713815 6561 9)
                                    )
                                    (.hoja 1165335 2187 10)
                                  )
                                  (.paridad
                                    (.paridad
                                      (.hoja 605463 2187 11)
                                      (.hoja 948311 729 11)
                                    )
                                    (.hoja 121303 19683 3)
                                  )
                                )
                                (.paridad
                                  (.paridad
                                    (.hoja 847 729 3)
                                    (.hoja 120439 729 8)
                                  )
                                  (.hoja 885399 2187 9)
                                )
                              )
                              (.paridad
                                (.paridad
                                  (.hoja 61847 729 9)
                                  (.hoja 139767 6561 5)
                                )
                                (.hoja 43639 6561 3)
                              )
                            )
                            (.hoja 136967 81 11)
                          )
                        )
                        (.paridad
                          (.paridad
                            (.hoja 74903 729 9)
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 127 729 3)
                                      (.hoja 97399 729 8)
                                    )
                                    (.hoja 608919 2187 9)
                                  )
                                  (.paridad
                                    (.hoja 1315927 2187 11)
                                    (.paridad
                                      (.hoja 5333143 6561 11)
                                      (.paridad
                                        (.hoja 1506455 6561 9)
                                        (.paridad
                                          (.hoja 354007 729 10)
                                          (.hoja 121207 243 9)
                                        )
                                      )
                                    )
                                  )
                                )
                                (.paridad
                                  (.hoja 17719 6561 3)
                                  (.paridad
                                    (.hoja 87927 6561 5)
                                    (.hoja 342935 729 9)
                                  )
                                )
                              )
                              (.hoja 4407 81 6)
                            )
                          )
                          (.hoja 149519 81 11)
                        )
                      )
                    )
                    (.paridad
                      (.hoja 2071 729 3)
                      (.paridad
                        (.hoja 9975 729 5)
                        (.hoja 51287 27 11)
                      )
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 447 243 3)
                      (.paridad
                        (.hoja 5047 27 9)
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 13463 243 9)
                              (.paridad
                                (.hoja 1399 9 9)
                                (.hoja 22231 27 10)
                              )
                            )
                            (.hoja 59415 81 10)
                          )
                          (.hoja 154711 81 11)
                        )
                      )
                    )
                    (.paridad
                      (.hoja 183 3 7)
                      (.hoja 6775 27 8)
                    )
                  )
                )
              )
            )
            (.hoja 559 81 3)
          )
        )
        (.paridad
          (.paridad
            (.paridad
              (.hoja 119 1 10)
              (.hoja 951 3 9)
            )
            (.hoja 159 27 3)
          )
          (.paridad
            (.hoja 375 3 8)
            (.hoja 23 3 3)
          )
        )
      )
    )
  )
theorem control16 : comprueba arbol16 16 0 = true := by decide +kernel

def arbol17 : Arbol :=
  (.paridad
    (.hoja 7 3 3)
    (.paridad
      (.paridad
        (.paridad
          (.hoja 7 9 3)
          (.paridad
            (.hoja 87 9 5)
            (.hoja 407 1 9)
          )
        )
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.hoja 87 1 11)
                (.hoja 3351 3 11)
              )
              (.hoja 127 27 3)
            )
            (.paridad
              (.hoja 1047 3 10)
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 7 9 3)
                    (.paridad
                      (.hoja 87 9 5)
                      (.hoja 407 1 9)
                    )
                  )
                  (.hoja 727 1 10)
                )
                (.hoja 4247 9 9)
              )
            )
          )
          (.paridad
            (.hoja 663 3 9)
            (.paridad
              (.hoja 119 1 8)
              (.hoja 7 1 3)
            )
          )
        )
      )
      (.hoja 87 3 5)
    )
  )
theorem control17 : comprueba arbol17 17 0 = true := by decide +kernel

def arbol19 : Arbol :=
  (.paridad
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.hoja 7 81 3)
              (.paridad
                (.hoja 663 81 5)
                (.hoja 3479 9 9)
              )
            )
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 127 243 3)
                  (.paridad
                    (.hoja 2199 243 5)
                    (.hoja 14423 9 11)
                  )
                )
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 727 9 10)
                      (.hoja 887 3 9)
                    )
                    (.hoja 12127 9 11)
                  )
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 223 2187 3)
                              (.paridad
                                (.hoja 17943 2187 5)
                                (.hoja 94103 243 9)
                              )
                            )
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 127 243 3)
                                  (.hoja 35191 243 8)
                                )
                                (.hoja 235671 729 9)
                              )
                              (.paridad
                                (.paridad
                                  (.hoja 142359 729 10)
                                  (.paridad
                                    (.hoja 386711 2187 9)
                                    (.paridad
                                      (.hoja 105175 243 10)
                                      (.hoja 38263 81 9)
                                    )
                                  )
                                )
                                (.hoja 1315927 729 11)
                              )
                            )
                          )
                          (.hoja 951 27 6)
                        )
                        (.hoja 49935 81 10)
                      )
                      (.hoja 19463 27 10)
                    )
                    (.paridad
                      (.hoja 2647 729 3)
                      (.paridad
                        (.hoja 26375 27 11)
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 3799 243 10)
                                    (.hoja 21367 81 9)
                                  )
                                  (.hoja 594071 2187 9)
                                )
                                (.hoja 418839 729 10)
                              )
                              (.paridad
                                (.hoja 16327 6561 3)
                                (.paridad
                                  (.hoja 605463 729 11)
                                  (.hoja 450647 243 11)
                                )
                              )
                            )
                            (.paridad
                              (.hoja 138903 729 9)
                              (.paridad
                                (.hoja 847 243 3)
                                (.hoja 58231 243 8)
                              )
                            )
                          )
                          (.paridad
                            (.hoja 8647 2187 3)
                            (.paridad
                              (.hoja 61847 243 9)
                              (.hoja 69783 2187 5)
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 439 9 9)
                    (.paridad
                      (.paridad
                        (.hoja 4119 27 10)
                        (.paridad
                          (.hoja 13463 81 9)
                          (.paridad
                            (.hoja 3799 9 10)
                            (.hoja 1399 3 9)
                          )
                        )
                      )
                      (.paridad
                        (.hoja 775 243 3)
                        (.paridad
                          (.hoja 8279 9 11)
                          (.hoja 52503 27 11)
                        )
                      )
                    )
                  )
                  (.hoja 447 81 3)
                )
                (.paridad
                  (.hoja 55 1 7)
                  (.hoja 2167 9 8)
                )
              )
            )
          )
          (.hoja 471 27 5)
        )
        (.hoja 127 27 3)
      )
      (.paridad
        (.paridad
          (.paridad
            (.hoja 55 81 3)
            (.paridad
              (.hoja 759 81 5)
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 2063 81 11)
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.paridad
                                        (.hoja 13463 6561 9)
                                        (.paridad
                                          (.hoja 188119 729 10)
                                          (.hoja 93559 243 9)
                                        )
                                      )
                                      (.hoja 6826135 6561 11)
                                    )
                                    (.hoja 2311255 2187 11)
                                  )
                                  (.paridad
                                    (.paridad
                                      (.hoja 775 729 3)
                                      (.hoja 118135 729 8)
                                    )
                                    (.hoja 857751 2187 9)
                                  )
                                )
                                (.paridad
                                  (.paridad
                                    (.hoja 52631 729 9)
                                    (.hoja 134583 6561 5)
                                  )
                                  (.hoja 41047 6561 3)
                                )
                              )
                              (.hoja 3255 81 6)
                            )
                            (.hoja 282263 729 9)
                          )
                        )
                        (.paridad
                          (.hoja 4591 2187 3)
                          (.paridad
                            (.hoja 63239 81 11)
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 23127 6561 5)
                                  (.hoja 227735 729 9)
                                )
                                (.hoja 37807 6561 3)
                              )
                              (.paridad
                                (.paridad
                                  (.hoja 263319 2187 9)
                                  (.paridad
                                    (.hoja 2143 729 3)
                                    (.hoja 161911 729 8)
                                  )
                                )
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.paridad
                                        (.hoja 7543 243 9)
                                        (.hoja 418519 729 10)
                                      )
                                      (.hoja 2087063 6561 9)
                                    )
                                    (.hoja 1662999 2187 10)
                                  )
                                  (.paridad
                                    (.paridad
                                      (.hoja 1103127 2187 11)
                                      (.hoja 1114199 729 11)
                                    )
                                    (.hoja 156295 19683 3)
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 3799 27 10)
                          (.hoja 2935 9 9)
                        )
                        (.hoja 64271 81 10)
                      )
                    )
                    (.paridad
                      (.paridad
                        (.hoja 8279 27 11)
                        (.hoja 15159 729 5)
                      )
                      (.hoja 4663 729 3)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 7255 81 11)
                          (.paridad
                            (.hoja 22551 81 10)
                            (.paridad
                              (.paridad
                                (.hoja 887 9 9)
                                (.hoja 19159 27 10)
                              )
                              (.hoja 110231 243 9)
                            )
                          )
                        )
                        (.hoja 8119 27 9)
                      )
                      (.hoja 1311 243 3)
                    )
                    (.paridad
                      (.hoja 2935 27 8)
                      (.hoja 199 27 3)
                    )
                  )
                )
                (.paridad
                  (.hoja 871 243 3)
                  (.paridad
                    (.hoja 6551 27 9)
                    (.hoja 7575 243 5)
                  )
                )
              )
            )
          )
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 15 729 3)
                          (.paridad
                            (.paridad
                              (.hoja 62551 243 11)
                              (.paridad
                                (.hoja 467095 729 11)
                                (.paridad
                                  (.hoja 151703 729 9)
                                  (.paridad
                                    (.hoja 37591 81 10)
                                    (.hoja 13175 27 9)
                                  )
                                )
                              )
                            )
                            (.hoja 31159 81 9)
                          )
                        )
                        (.paridad
                          (.hoja 5239 81 8)
                          (.hoja 487 81 3)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 23831 729 11)
                                (.paridad
                                  (.paridad
                                    (.hoja 20311 19683 3)
                                    (.paridad
                                      (.hoja 352151 2187 9)
                                      (.hoja 513015 19683 5)
                                    )
                                  )
                                  (.paridad
                                    (.paridad
                                      (.hoja 636567 6561 9)
                                      (.paridad
                                        (.hoja 6031 2187 3)
                                        (.hoja 472951 2187 8)
                                      )
                                    )
                                    (.paridad
                                      (.hoja 5905495 6561 11)
                                      (.paridad
                                        (.hoja 3155991 6561 10)
                                        (.paridad
                                          (.paridad
                                            (.hoja 90487 729 9)
                                            (.hoja 1662679 2187 10)
                                          )
                                          (.hoja 9925271 19683 9)
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                              (.hoja 27919 6561 3)
                            )
                            (.paridad
                              (.paridad
                                (.hoja 157847 2187 9)
                                (.paridad
                                  (.hoja 4983 243 6)
                                  (.paridad
                                    (.paridad
                                      (.paridad
                                        (.hoja 64599 19683 5)
                                        (.hoja 674711 2187 9)
                                      )
                                      (.hoja 111031 19683 3)
                                    )
                                    (.paridad
                                      (.hoja 6115479 6561 11)
                                      (.paridad
                                        (.hoja 1604247 6561 9)
                                        (.paridad
                                          (.hoja 8551 2187 3)
                                          (.hoja 553591 2187 8)
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                              (.hoja 583703 729 10)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 13015 81 10)
                              (.hoja 9079 27 9)
                            )
                            (.hoja 303767 729 9)
                          )
                        )
                        (.paridad
                          (.hoja 6607 2187 3)
                          (.paridad
                            (.hoja 30711 2187 5)
                            (.hoja 155735 81 11)
                          )
                        )
                      )
                    )
                    (.paridad
                      (.hoja 1519 729 3)
                      (.paridad
                        (.hoja 15767 81 9)
                        (.hoja 20535 729 5)
                      )
                    )
                  )
                  (.hoja 4215 243 5)
                )
                (.hoja 1135 243 3)
              )
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 487 729 3)
                    (.paridad
                      (.hoja 6807 729 5)
                      (.paridad
                        (.paridad
                          (.hoja 3463 2187 3)
                          (.paridad
                            (.hoja 43415 243 9)
                            (.hoja 59415 2187 5)
                          )
                        )
                        (.paridad
                          (.paridad
                            (.hoja 83607 729 9)
                            (.paridad
                              (.hoja 703 243 3)
                              (.hoja 53623 243 8)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 12439 6561 3)
                              (.paridad
                                (.hoja 550167 729 11)
                                (.hoja 432215 243 11)
                              )
                            )
                            (.paridad
                              (.hoja 363543 729 10)
                              (.paridad
                                (.hoja 552599 2187 9)
                                (.paridad
                                  (.hoja 123607 243 10)
                                  (.hoja 41335 81 9)
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 1943 729 9)
                                (.hoja 106071 6561 5)
                              )
                              (.hoja 26791 6561 3)
                            )
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 12151 729 8)
                                  (.hoja 3295 729 3)
                                )
                                (.hoja 705687 2187 9)
                              )
                              (.paridad
                                (.paridad
                                  (.hoja 29935 19683 3)
                                  (.paridad
                                    (.hoja 1545495 2187 11)
                                    (.hoja 1261655 729 11)
                                  )
                                )
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 13687 243 9)
                                      (.hoja 455383 729 10)
                                    )
                                    (.hoja 2418839 6561 9)
                                  )
                                  (.hoja 2105367 2187 10)
                                )
                              )
                            )
                          )
                          (.hoja 89863 81 11)
                        )
                        (.hoja 10207 2187 3)
                      )
                      (.paridad
                        (.hoja 27655 81 10)
                        (.paridad
                          (.paridad
                            (.hoja 1079 81 6)
                            (.paridad
                              (.paridad
                                (.hoja 9295 6561 3)
                                (.paridad
                                  (.hoja 126359 729 9)
                                  (.hoja 176055 6561 5)
                                )
                              )
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 179351 6561 9)
                                      (.paridad
                                        (.hoja 206551 729 10)
                                        (.hoja 96631 243 9)
                                      )
                                    )
                                    (.hoja 1358871 2187 10)
                                  )
                                  (.paridad
                                    (.paridad
                                      (.hoja 266327 729 11)
                                      (.hoja 3038487 2187 11)
                                    )
                                    (.hoja 134911 19683 3)
                                  )
                                )
                                (.paridad
                                  (.paridad
                                    (.hoja 1351 729 3)
                                    (.hoja 136567 729 8)
                                  )
                                  (.hoja 1078935 2187 9)
                                )
                              )
                            )
                          )
                          (.hoja 114055 243 9)
                        )
                      )
                    )
                    (.paridad
                      (.hoja 17287 81 9)
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 55 243 3)
                                (.hoja 32887 243 8)
                              )
                              (.hoja 208023 729 9)
                            )
                            (.paridad
                              (.paridad
                                (.hoja 114711 729 10)
                                (.paridad
                                  (.paridad
                                    (.hoja 40663 243 10)
                                    (.hoja 27511 81 9)
                                  )
                                  (.hoja 925847 2187 9)
                                )
                              )
                              (.paridad
                                (.paridad
                                  (.hoja 100439 243 11)
                                  (.hoja 1047831 729 11)
                                )
                                (.hoja 47431 6561 3)
                              )
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 12759 2187 5)
                              (.hoja 84887 243 9)
                            )
                            (.hoja 15127 2187 3)
                          )
                        )
                        (.hoja 1655 27 6)
                      )
                    )
                  )
                )
                (.paridad
                  (.paridad
                    (.hoja 119 9 6)
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 775 2187 3)
                            (.paridad
                              (.hoja 45143 81 11)
                              (.hoja 384279 243 11)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 54935 729 9)
                              (.paridad
                                (.hoja 4471 27 9)
                                (.hoja 68311 81 10)
                              )
                            )
                            (.hoja 197655 243 10)
                          )
                        )
                        (.paridad
                          (.hoja 42135 243 9)
                          (.paridad
                            (.hoja 271 81 3)
                            (.hoja 19063 81 8)
                          )
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 4983 729 5)
                          (.hoja 29591 81 9)
                        )
                        (.hoja 5407 729 3)
                      )
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 1783 243 5)
                      (.hoja 2519 27 7)
                    )
                    (.hoja 1863 243 3)
                  )
                )
              )
            )
            (.paridad
              (.paridad
                (.hoja 135 81 3)
                (.paridad
                  (.hoja 919 81 5)
                  (.hoja 983 9 7)
                )
              )
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 223 243 3)
                    (.paridad
                      (.hoja 2391 243 5)
                      (.hoja 11159 27 9)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 631 27 8)
                        (.hoja 127 27 3)
                      )
                      (.hoja 28311 81 9)
                    )
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 13463 243 9)
                          (.paridad
                            (.hoja 1399 9 9)
                            (.hoja 22231 27 10)
                          )
                        )
                        (.hoja 59415 81 10)
                      )
                      (.paridad
                        (.hoja 2719 729 3)
                        (.paridad
                          (.hoja 26711 27 11)
                          (.hoja 163095 81 11)
                        )
                      )
                    )
                  )
                )
                (.hoja 183 3 6)
              )
            )
          )
        )
        (.paridad
          (.paridad
            (.paridad
              (.hoja 7 9 3)
              (.paridad
                (.hoja 87 9 5)
                (.hoja 407 1 9)
              )
            )
            (.hoja 727 1 10)
          )
          (.paridad
            (.paridad
              (.hoja 87 3 7)
              (.hoja 631 27 5)
            )
            (.hoja 207 27 3)
          )
        )
      )
    )
    (.paridad
      (.paridad
        (.hoja 15 9 3)
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.hoja 87 1 11)
                (.hoja 3351 3 11)
              )
              (.hoja 127 27 3)
            )
            (.paridad
              (.hoja 1047 3 10)
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 7 9 3)
                    (.paridad
                      (.hoja 87 9 5)
                      (.hoja 407 1 9)
                    )
                  )
                  (.hoja 727 1 10)
                )
                (.hoja 4247 9 9)
              )
            )
          )
          (.hoja 439 1 9)
        )
      )
      (.paridad
        (.hoja 119 1 8)
        (.hoja 7 1 3)
      )
    )
  )
theorem control19 : comprueba arbol19 19 0 = true := by decide +kernel

def arbol20 : Arbol :=
  (.hoja 23 1 5)
theorem control20 : comprueba arbol20 20 0 = true := by decide +kernel

def arbol22 : Arbol :=
  (.paridad
    (.paridad
      (.paridad
        (.hoja 7 9 3)
        (.paridad
          (.hoja 87 9 5)
          (.hoja 407 1 9)
        )
      )
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.hoja 87 1 11)
              (.hoja 471 27 5)
            )
            (.hoja 127 27 3)
          )
          (.paridad
            (.paridad
              (.paridad
                (.hoja 55 81 3)
                (.paridad
                  (.hoja 1799 3 11)
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 4119 81 10)
                          (.paridad
                            (.paridad
                              (.hoja 3799 27 10)
                              (.hoja 2935 9 9)
                            )
                            (.hoja 96407 243 9)
                          )
                        )
                        (.paridad
                          (.paridad
                            (.hoja 8279 27 11)
                            (.hoja 107799 81 11)
                          )
                          (.hoja 4663 729 3)
                        )
                      )
                      (.paridad
                        (.hoja 14487 81 9)
                        (.paridad
                          (.hoja 2935 27 8)
                          (.hoja 199 27 3)
                        )
                      )
                    )
                    (.paridad
                      (.hoja 871 243 3)
                      (.paridad
                        (.hoja 6551 27 9)
                        (.hoja 7575 243 5)
                      )
                    )
                  )
                )
              )
              (.paridad
                (.hoja 2063 3 11)
                (.paridad
                  (.hoja 3855 9 10)
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 223 243 3)
                        (.paridad
                          (.hoja 2391 243 5)
                          (.hoja 11159 27 9)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 631 27 8)
                            (.hoja 127 27 3)
                          )
                          (.hoja 28311 81 9)
                        )
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 13463 243 9)
                              (.paridad
                                (.hoja 1399 9 9)
                                (.hoja 22231 27 10)
                              )
                            )
                            (.hoja 59415 81 10)
                          )
                          (.hoja 154711 81 11)
                        )
                      )
                    )
                    (.hoja 183 3 6)
                  )
                )
              )
            )
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 7 9 3)
                  (.paridad
                    (.hoja 87 9 5)
                    (.hoja 407 1 9)
                  )
                )
                (.hoja 727 1 10)
              )
              (.hoja 2831 3 10)
            )
          )
        )
        (.paridad
          (.paridad
            (.hoja 15 9 3)
            (.paridad
              (.paridad
                (.hoja 1111 3 11)
                (.paridad
                  (.hoja 1047 3 10)
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 7 9 3)
                        (.paridad
                          (.hoja 87 9 5)
                          (.hoja 407 1 9)
                        )
                      )
                      (.hoja 727 1 10)
                    )
                    (.hoja 4247 9 9)
                  )
                )
              )
              (.hoja 439 1 9)
            )
          )
          (.paridad
            (.hoja 119 1 8)
            (.hoja 7 1 3)
          )
        )
      )
    )
    (.hoja 87 3 5)
  )
theorem control22 : comprueba arbol22 22 0 = true := by decide +kernel

def arbol23 : Arbol :=
  (.paridad
    (.paridad
      (.hoja 15 9 3)
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.hoja 87 1 11)
              (.hoja 471 27 5)
            )
            (.hoja 127 27 3)
          )
          (.paridad
            (.paridad
              (.paridad
                (.hoja 55 81 3)
                (.paridad
                  (.hoja 1799 3 11)
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 4119 81 10)
                          (.paridad
                            (.paridad
                              (.hoja 3799 27 10)
                              (.hoja 2935 9 9)
                            )
                            (.hoja 96407 243 9)
                          )
                        )
                        (.paridad
                          (.paridad
                            (.hoja 8279 27 11)
                            (.hoja 107799 81 11)
                          )
                          (.hoja 4663 729 3)
                        )
                      )
                      (.paridad
                        (.hoja 14487 81 9)
                        (.paridad
                          (.hoja 2935 27 8)
                          (.hoja 199 27 3)
                        )
                      )
                    )
                    (.paridad
                      (.hoja 871 243 3)
                      (.paridad
                        (.hoja 6551 27 9)
                        (.hoja 7575 243 5)
                      )
                    )
                  )
                )
              )
              (.paridad
                (.hoja 2063 3 11)
                (.paridad
                  (.hoja 3855 9 10)
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 223 243 3)
                        (.paridad
                          (.hoja 2391 243 5)
                          (.hoja 11159 27 9)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 631 27 8)
                            (.hoja 127 27 3)
                          )
                          (.hoja 28311 81 9)
                        )
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 13463 243 9)
                              (.paridad
                                (.hoja 1399 9 9)
                                (.hoja 22231 27 10)
                              )
                            )
                            (.hoja 59415 81 10)
                          )
                          (.hoja 154711 81 11)
                        )
                      )
                    )
                    (.hoja 183 3 6)
                  )
                )
              )
            )
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 7 9 3)
                  (.paridad
                    (.hoja 87 9 5)
                    (.hoja 407 1 9)
                  )
                )
                (.hoja 727 1 10)
              )
              (.hoja 2831 3 10)
            )
          )
        )
        (.hoja 247 9 5)
      )
    )
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.hoja 87 3 11)
                (.hoja 1335 81 5)
              )
              (.hoja 343 81 3)
            )
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 7 27 3)
                    (.paridad
                      (.hoja 407 3 9)
                      (.hoja 663 27 5)
                    )
                  )
                  (.hoja 1751 3 10)
                )
                (.hoja 3935 3 11)
              )
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 1799 9 11)
                    (.paridad
                      (.paridad
                        (.hoja 871 729 3)
                        (.paridad
                          (.hoja 7575 729 5)
                          (.hoja 34199 81 9)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 8279 81 11)
                              (.hoja 273687 243 11)
                            )
                            (.hoja 10495 2187 3)
                          )
                          (.paridad
                            (.hoja 87063 243 10)
                            (.paridad
                              (.paridad
                                (.hoja 2935 27 9)
                                (.hoja 59095 81 10)
                              )
                              (.hoja 345239 729 9)
                            )
                          )
                        )
                        (.paridad
                          (.hoja 55959 243 9)
                          (.paridad
                            (.hoja 9847 81 8)
                            (.hoja 631 81 3)
                          )
                        )
                      )
                    )
                  )
                  (.hoja 1351 243 3)
                )
                (.paridad
                  (.hoja 4103 9 10)
                  (.paridad
                    (.hoja 6535 27 9)
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 631 81 8)
                              (.hoja 343 81 3)
                            )
                            (.hoja 69783 243 9)
                          )
                          (.paridad
                            (.paridad
                              (.hoja 2719 2187 3)
                              (.paridad
                                (.hoja 163095 243 11)
                                (.hoja 137303 81 11)
                              )
                            )
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 1399 27 9)
                                  (.hoja 49879 81 10)
                                )
                                (.hoja 262295 729 9)
                              )
                              (.hoja 225303 243 10)
                            )
                          )
                        )
                        (.paridad
                          (.hoja 2167 729 3)
                          (.paridad
                            (.hoja 10167 729 5)
                            (.hoja 38807 81 9)
                          )
                        )
                      )
                      (.hoja 567 9 6)
                    )
                  )
                )
              )
            )
          )
          (.paridad
            (.paridad
              (.hoja 119 3 8)
              (.hoja 663 1 10)
            )
            (.paridad
              (.hoja 87 27 3)
              (.paridad
                (.hoja 919 1 11)
                (.hoja 1463 3 9)
              )
            )
          )
        )
        (.paridad
          (.hoja 79 27 3)
          (.paridad
            (.hoja 375 27 5)
            (.hoja 1431 3 9)
          )
        )
      )
      (.hoja 7 1 3)
    )
  )
theorem control23 : comprueba arbol23 23 0 = true := by decide +kernel

def arbol25 : Arbol :=
  (.paridad
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 7 243 3)
                  (.paridad
                    (.hoja 3479 27 9)
                    (.hoja 5847 243 5)
                  )
                )
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 439 27 9)
                        (.paridad
                          (.hoja 44119 81 11)
                          (.paridad
                            (.hoja 31767 81 10)
                            (.paridad
                              (.hoja 54935 243 9)
                              (.paridad
                                (.hoja 13015 27 10)
                                (.hoja 4471 9 9)
                              )
                            )
                          )
                        )
                      )
                      (.hoja 1095 243 3)
                    )
                    (.paridad
                      (.hoja 2167 27 8)
                      (.hoja 311 3 7)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 2199 729 5)
                        (.hoja 32855 27 11)
                      )
                      (.hoja 4015 729 3)
                    )
                    (.paridad
                      (.paridad
                        (.hoja 18191 81 10)
                        (.paridad
                          (.hoja 9943 27 10)
                          (.hoja 3959 9 9)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 38927 81 11)
                          (.paridad
                            (.paridad
                              (.hoja 951 81 6)
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 17943 6561 5)
                                    (.hoja 218519 729 9)
                                  )
                                  (.hoja 35215 6561 3)
                                )
                                (.paridad
                                  (.paridad
                                    (.hoja 235671 2187 9)
                                    (.paridad
                                      (.hoja 2071 729 3)
                                      (.hoja 159607 729 8)
                                    )
                                  )
                                  (.paridad
                                    (.paridad
                                      (.paridad
                                        (.hoja 386711 6561 9)
                                        (.paridad
                                          (.hoja 38263 243 9)
                                          (.hoja 602839 729 10)
                                        )
                                      )
                                      (.hoja 9812119 6561 11)
                                    )
                                    (.hoja 4301911 2187 11)
                                  )
                                )
                              )
                            )
                            (.hoja 323735 729 9)
                          )
                        )
                        (.paridad
                          (.hoja 8479 2187 3)
                          (.paridad
                            (.hoja 81671 81 11)
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 138903 2187 9)
                                  (.paridad
                                    (.hoja 58231 729 8)
                                    (.hoja 4735 729 3)
                                  )
                                )
                                (.paridad
                                  (.paridad
                                    (.hoja 418839 2187 10)
                                    (.paridad
                                      (.paridad
                                        (.hoja 21367 243 9)
                                        (.hoja 501463 729 10)
                                      )
                                      (.hoja 2833559 6561 9)
                                    )
                                  )
                                  (.paridad
                                    (.hoja 68815 19683 3)
                                    (.paridad
                                      (.hoja 2098455 2187 11)
                                      (.hoja 1445975 729 11)
                                    )
                                  )
                                )
                              )
                              (.paridad
                                (.hoja 26143 6561 3)
                                (.paridad
                                  (.hoja 186263 729 9)
                                  (.hoja 209751 6561 5)
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
              (.hoja 1335 81 5)
            )
            (.hoja 343 81 3)
          )
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 7 27 3)
                  (.paridad
                    (.hoja 407 3 9)
                    (.hoja 663 27 5)
                  )
                )
                (.hoja 1751 3 10)
              )
              (.hoja 1967 3 10)
            )
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 759 243 5)
                  (.paridad
                    (.paridad
                      (.hoja 871 729 3)
                      (.paridad
                        (.hoja 7575 729 5)
                        (.hoja 34199 81 9)
                      )
                    )
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 8279 81 11)
                            (.hoja 38487 2187 5)
                          )
                          (.hoja 10495 2187 3)
                        )
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 4591 6561 3)
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 23127 19683 5)
                                      (.hoja 600983 2187 9)
                                    )
                                    (.hoja 90295 19683 3)
                                  )
                                  (.paridad
                                    (.paridad
                                      (.paridad
                                        (.paridad
                                          (.paridad
                                            (.hoja 7543 729 9)
                                            (.hoja 1165015 2187 10)
                                          )
                                          (.hoja 5446295 19683 9)
                                        )
                                        (.hoja 3902487 6561 10)
                                      )
                                      (.hoja 8891479 6561 11)
                                    )
                                    (.paridad
                                      (.hoja 1383063 6561 9)
                                      (.paridad
                                        (.hoja 7975 2187 3)
                                        (.hoja 535159 2187 8)
                                      )
                                    )
                                  )
                                )
                                (.hoja 1185047 729 11)
                              )
                            )
                            (.paridad
                              (.hoja 251927 729 10)
                              (.paridad
                                (.paridad
                                  (.hoja 3255 243 6)
                                  (.paridad
                                    (.paridad
                                      (.paridad
                                        (.paridad
                                          (.hoja 775 2187 3)
                                          (.hoja 304759 2187 8)
                                        )
                                        (.hoja 1977495 6561 9)
                                      )
                                      (.hoja 9101463 6561 11)
                                    )
                                    (.paridad
                                      (.paridad
                                        (.hoja 134583 19683 5)
                                        (.hoja 799127 2187 9)
                                      )
                                      (.hoja 146023 19683 3)
                                    )
                                  )
                                )
                                (.hoja 1028759 2187 9)
                              )
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 2935 27 9)
                              (.hoja 59095 81 10)
                            )
                            (.hoja 345239 729 9)
                          )
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 1311 729 3)
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 135319 729 11)
                                (.paridad
                                  (.hoja 110231 729 9)
                                  (.paridad
                                    (.hoja 5495 27 9)
                                    (.hoja 74455 81 10)
                                  )
                                )
                              )
                              (.hoja 339031 243 11)
                            )
                            (.hoja 35767 81 9)
                          )
                        )
                        (.paridad
                          (.hoja 9847 81 8)
                          (.hoja 631 81 3)
                        )
                      )
                    )
                  )
                )
                (.hoja 1351 243 3)
              )
              (.paridad
                (.hoja 2735 3 11)
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 919 243 5)
                      (.hoja 2135 27 7)
                    )
                    (.hoja 1431 243 3)
                  )
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 631 81 8)
                            (.hoja 343 81 3)
                          )
                          (.hoja 69783 243 9)
                        )
                        (.paridad
                          (.paridad
                            (.hoja 2719 2187 3)
                            (.paridad
                              (.hoja 163095 243 11)
                              (.hoja 137303 81 11)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 1399 27 9)
                                (.hoja 49879 81 10)
                              )
                              (.hoja 262295 729 9)
                            )
                            (.hoja 225303 243 10)
                          )
                        )
                      )
                      (.paridad
                        (.hoja 2167 729 3)
                        (.paridad
                          (.hoja 10167 729 5)
                          (.hoja 38807 81 9)
                        )
                      )
                    )
                    (.hoja 567 9 6)
                  )
                )
              )
            )
          )
        )
        (.paridad
          (.paridad
            (.hoja 119 3 8)
            (.hoja 663 1 10)
          )
          (.paridad
            (.hoja 87 27 3)
            (.paridad
              (.hoja 919 1 11)
              (.hoja 1463 3 9)
            )
          )
        )
      )
      (.paridad
        (.hoja 79 27 3)
        (.paridad
          (.hoja 375 27 5)
          (.paridad
            (.paridad
              (.hoja 151 81 3)
              (.paridad
                (.hoja 951 81 5)
                (.hoja 3991 9 9)
              )
            )
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 471 243 5)
                    (.hoja 10327 9 11)
                  )
                  (.hoja 1207 243 3)
                )
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 3855 81 10)
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 2391 2187 5)
                                (.hoja 66455 243 9)
                              )
                              (.hoja 9943 2187 3)
                            )
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 59415 729 10)
                                  (.paridad
                                    (.paridad
                                      (.hoja 6007 81 9)
                                      (.hoja 160471 243 10)
                                    )
                                    (.hoja 884375 2187 9)
                                  )
                                )
                                (.hoja 984151 729 11)
                              )
                              (.paridad
                                (.hoja 152727 729 9)
                                (.paridad
                                  (.hoja 28279 243 8)
                                  (.hoja 1855 243 3)
                                )
                              )
                            )
                          )
                          (.hoja 1335 27 6)
                        )
                      )
                      (.hoja 16391 27 10)
                    )
                    (.paridad
                      (.hoja 1999 729 3)
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 6551 243 9)
                              (.hoja 38679 2187 5)
                            )
                            (.hoja 10591 2187 3)
                          )
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 4663 6561 3)
                                (.paridad
                                  (.hoja 439575 729 11)
                                  (.hoja 395351 243 11)
                                )
                              )
                              (.paridad
                                (.hoja 252951 729 10)
                                (.paridad
                                  (.hoja 469655 2187 9)
                                  (.paridad
                                    (.hoja 114391 243 10)
                                    (.hoja 39799 81 9)
                                  )
                                )
                              )
                            )
                            (.paridad
                              (.paridad
                                (.hoja 415 243 3)
                                (.hoja 44407 243 8)
                              )
                              (.hoja 346263 729 9)
                            )
                          )
                        )
                        (.hoja 50951 27 11)
                      )
                    )
                  )
                  (.paridad
                    (.hoja 8031 9 11)
                    (.paridad
                      (.hoja 1431 3 10)
                      (.hoja 8919 9 10)
                    )
                  )
                )
              )
              (.paridad
                (.paridad
                  (.hoja 159 81 3)
                  (.paridad
                    (.hoja 1143 3 10)
                    (.hoja 4023 9 9)
                  )
                )
                (.paridad
                  (.hoja 1143 9 8)
                  (.hoja 71 9 3)
                )
              )
            )
          )
        )
      )
    )
    (.hoja 7 1 3)
  )
theorem control25 : comprueba arbol25 25 0 = true := by decide +kernel

def arbol26 : Arbol :=
  (.hoja 7 1 3)
theorem control26 : comprueba arbol26 26 0 = true := by decide +kernel

def arbol28 : Arbol :=
  (.paridad
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.hoja 7 27 3)
            (.paridad
              (.hoja 407 3 9)
              (.hoja 663 27 5)
            )
          )
          (.paridad
            (.paridad
              (.paridad
                (.hoja 15 27 3)
                (.paridad
                  (.hoja 439 3 9)
                  (.paridad
                    (.hoja 7255 9 11)
                    (.paridad
                      (.hoja 4119 9 10)
                      (.paridad
                        (.paridad
                          (.hoja 727 3 10)
                          (.hoja 375 1 9)
                        )
                        (.hoja 13463 27 9)
                      )
                    )
                  )
                )
              )
              (.paridad
                (.hoja 7 3 3)
                (.hoja 631 3 8)
              )
            )
            (.paridad
              (.paridad
                (.hoja 127 81 3)
                (.paridad
                  (.hoja 2135 3 11)
                  (.hoja 2199 81 5)
                )
              )
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 2063 9 11)
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 223 729 3)
                            (.paridad
                              (.hoja 11159 81 9)
                              (.hoja 17943 729 5)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 13463 729 9)
                                  (.paridad
                                    (.hoja 22231 81 10)
                                    (.hoja 10615 27 9)
                                  )
                                )
                                (.hoja 854167 729 11)
                              )
                              (.hoja 320599 243 11)
                            )
                            (.paridad
                              (.paridad
                                (.hoja 127 81 3)
                                (.hoja 14455 81 8)
                              )
                              (.hoja 111255 243 9)
                            )
                          )
                        )
                        (.hoja 375 9 6)
                      )
                      (.hoja 33431 81 9)
                    )
                  )
                  (.paridad
                    (.hoja 703 243 3)
                    (.paridad
                      (.hoja 7943 9 11)
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 14487 243 9)
                            (.paridad
                              (.hoja 199 81 3)
                              (.hoja 16759 81 8)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 3799 81 10)
                                  (.hoja 7543 27 9)
                                )
                                (.hoja 220823 729 9)
                              )
                              (.hoja 170007 243 10)
                            )
                            (.paridad
                              (.paridad
                                (.hoja 107799 243 11)
                                (.hoja 118871 81 11)
                              )
                              (.hoja 16327 2187 3)
                            )
                          )
                        )
                        (.paridad
                          (.hoja 2815 729 3)
                          (.paridad
                            (.hoja 20375 81 9)
                            (.hoja 23127 729 5)
                          )
                        )
                      )
                    )
                  )
                )
                (.paridad
                  (.paridad
                    (.hoja 727 3 10)
                    (.hoja 375 1 9)
                  )
                  (.hoja 8975 9 10)
                )
              )
            )
          )
        )
        (.paridad
          (.hoja 7 3 3)
          (.paridad
            (.paridad
              (.paridad
                (.hoja 7 9 3)
                (.paridad
                  (.hoja 87 9 5)
                  (.hoja 407 1 9)
                )
              )
              (.paridad
                (.hoja 2199 3 11)
                (.paridad
                  (.hoja 663 3 9)
                  (.paridad
                    (.hoja 119 1 8)
                    (.hoja 7 1 3)
                  )
                )
              )
            )
            (.hoja 87 3 5)
          )
        )
      )
      (.paridad
        (.paridad
          (.hoja 55 9 5)
          (.hoja 87 1 7)
        )
        (.hoja 63 9 3)
      )
    )
    (.paridad
      (.paridad
        (.hoja 55 27 3)
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 15 81 3)
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 127 243 3)
                        (.paridad
                          (.hoja 15639 27 11)
                          (.hoja 14423 9 11)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 727 9 10)
                            (.hoja 887 3 9)
                          )
                          (.hoja 27287 81 9)
                        )
                        (.hoja 22551 27 10)
                      )
                    )
                    (.hoja 3511 9 9)
                  )
                )
                (.paridad
                  (.hoja 631 9 8)
                  (.hoja 55 9 3)
                )
              )
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 1031 27 10)
                      (.paridad
                        (.hoja 22287 81 10)
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 13463 2187 9)
                                    (.paridad
                                      (.hoja 10615 81 9)
                                      (.hoja 188119 243 10)
                                    )
                                  )
                                  (.hoja 391191 729 10)
                                )
                                (.hoja 818263 729 11)
                              )
                              (.paridad
                                (.hoja 111255 729 9)
                                (.paridad
                                  (.hoja 775 243 3)
                                  (.hoja 55927 243 8)
                                )
                              )
                            )
                            (.paridad
                              (.hoja 6055 2187 3)
                              (.paridad
                                (.hoja 52631 243 9)
                                (.hoja 64599 2187 5)
                              )
                            )
                          )
                          (.hoja 1527 27 6)
                        )
                      )
                    )
                    (.paridad
                      (.paridad
                        (.hoja 7943 27 11)
                        (.paridad
                          (.paridad
                            (.hoja 2815 2187 3)
                            (.paridad
                              (.hoja 23127 2187 5)
                              (.hoja 103319 243 9)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 199 243 3)
                                (.hoja 37495 243 8)
                              )
                              (.hoja 263319 729 9)
                            )
                            (.paridad
                              (.paridad
                                (.hoja 170007 729 10)
                                (.paridad
                                  (.paridad
                                    (.hoja 7543 81 9)
                                    (.hoja 169687 243 10)
                                  )
                                  (.hoja 967319 2187 9)
                                )
                              )
                              (.paridad
                                (.paridad
                                  (.hoja 118871 243 11)
                                  (.hoja 1103127 729 11)
                                )
                                (.hoja 51319 6561 3)
                              )
                            )
                          )
                        )
                      )
                      (.hoja 4591 729 3)
                    )
                  )
                  (.paridad
                    (.hoja 5983 9 11)
                    (.paridad
                      (.hoja 3799 9 10)
                      (.hoja 1399 3 9)
                    )
                  )
                )
                (.paridad
                  (.hoja 775 243 3)
                  (.paridad
                    (.hoja 8279 9 11)
                    (.hoja 7383 243 5)
                  )
                )
              )
            )
            (.paridad
              (.hoja 223 81 3)
              (.paridad
                (.hoja 1943 9 9)
                (.hoja 2391 81 5)
              )
            )
          )
          (.hoja 759 27 5)
        )
      )
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.hoja 55 27 5)
              (.hoja 215 3 7)
            )
            (.hoja 135 27 3)
          )
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 15 81 3)
                    (.paridad
                      (.paridad
                        (.hoja 7255 27 11)
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 727 9 10)
                              (.hoja 887 3 9)
                            )
                            (.hoja 27287 81 9)
                          )
                          (.hoja 135319 81 11)
                        )
                      )
                      (.hoja 3511 9 9)
                    )
                  )
                  (.paridad
                    (.hoja 631 9 8)
                    (.hoja 55 9 3)
                  )
                )
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 3095 81 10)
                        (.paridad
                          (.hoja 33431 243 9)
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 143511 729 11)
                                (.paridad
                                  (.hoja 111255 729 9)
                                  (.paridad
                                    (.hoja 775 243 3)
                                    (.hoja 55927 243 8)
                                  )
                                )
                              )
                              (.paridad
                                (.hoja 6055 2187 3)
                                (.paridad
                                  (.hoja 52631 243 9)
                                  (.hoja 64599 2187 5)
                                )
                              )
                            )
                            (.hoja 1527 27 6)
                          )
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 23831 81 11)
                          (.paridad
                            (.paridad
                              (.hoja 2815 2187 3)
                              (.paridad
                                (.hoja 23127 2187 5)
                                (.hoja 103319 243 9)
                              )
                            )
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 199 243 3)
                                  (.hoja 37495 243 8)
                                )
                                (.hoja 263319 729 9)
                              )
                              (.paridad
                                (.paridad
                                  (.hoja 170007 729 10)
                                  (.paridad
                                    (.paridad
                                      (.hoja 7543 81 9)
                                      (.hoja 169687 243 10)
                                    )
                                    (.hoja 967319 2187 9)
                                  )
                                )
                                (.hoja 1426519 729 11)
                              )
                            )
                          )
                        )
                        (.hoja 4591 729 3)
                      )
                    )
                    (.paridad
                      (.hoja 13463 81 9)
                      (.paridad
                        (.hoja 3799 9 10)
                        (.hoja 1399 3 9)
                      )
                    )
                  )
                  (.paridad
                    (.hoja 775 243 3)
                    (.paridad
                      (.hoja 8279 9 11)
                      (.hoja 7383 243 5)
                    )
                  )
                )
              )
              (.paridad
                (.hoja 223 81 3)
                (.paridad
                  (.hoja 1943 9 9)
                  (.hoja 2391 81 5)
                )
              )
            )
            (.hoja 55 1 6)
          )
        )
        (.paridad
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 15 243 3)
                      (.paridad
                        (.hoja 3511 27 9)
                        (.paridad
                          (.hoja 62551 81 11)
                          (.paridad
                            (.paridad
                              (.hoja 27287 243 9)
                              (.paridad
                                (.hoja 9943 27 10)
                                (.hoja 3959 9 9)
                              )
                            )
                            (.hoja 77847 81 10)
                          )
                        )
                      )
                    )
                    (.paridad
                      (.hoja 55 27 3)
                      (.hoja 5239 27 8)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 775 729 3)
                      (.paridad
                        (.hoja 7383 729 5)
                        (.hoja 45143 27 11)
                      )
                    )
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 7943 81 11)
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 199 729 3)
                                    (.hoja 99703 729 8)
                                  )
                                  (.hoja 636567 2187 9)
                                )
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 118871 729 11)
                                      (.hoja 2596119 2187 11)
                                    )
                                    (.hoja 103807 19683 3)
                                  )
                                  (.paridad
                                    (.hoja 916503 2187 10)
                                    (.paridad
                                      (.paridad
                                        (.hoja 169687 729 10)
                                        (.hoja 90487 243 9)
                                      )
                                      (.hoja 3206807 6561 9)
                                    )
                                  )
                                )
                              )
                              (.paridad
                                (.hoja 20311 6561 3)
                                (.paridad
                                  (.hoja 93111 6561 5)
                                  (.hoja 352151 729 9)
                                )
                              )
                            )
                          )
                          (.hoja 10423 2187 3)
                        )
                        (.paridad
                          (.hoja 57359 81 11)
                          (.paridad
                            (.hoja 157847 729 9)
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 6055 6561 3)
                                  (.paridad
                                    (.hoja 64599 6561 5)
                                    (.hoja 301463 729 9)
                                  )
                                )
                                (.paridad
                                  (.paridad
                                    (.hoja 818263 2187 11)
                                    (.paridad
                                      (.paridad
                                        (.paridad
                                          (.hoja 10615 243 9)
                                          (.hoja 436951 729 10)
                                        )
                                        (.hoja 2252951 6561 9)
                                      )
                                      (.hoja 11305111 6561 11)
                                    )
                                  )
                                  (.paridad
                                    (.hoja 484503 2187 9)
                                    (.paridad
                                      (.hoja 2719 729 3)
                                      (.hoja 180343 729 8)
                                    )
                                  )
                                )
                              )
                              (.hoja 4983 81 6)
                            )
                          )
                        )
                      )
                      (.paridad
                        (.hoja 36623 81 10)
                        (.paridad
                          (.hoja 13015 27 10)
                          (.hoja 4471 9 9)
                        )
                      )
                    )
                  )
                )
                (.paridad
                  (.paridad
                    (.hoja 1943 27 9)
                    (.hoja 4983 243 5)
                  )
                  (.hoja 1519 243 3)
                )
              )
              (.hoja 1623 81 5)
            )
            (.hoja 487 81 3)
          )
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 663 81 9)
                      (.paridad
                        (.hoja 55 27 3)
                        (.hoja 5239 27 8)
                      )
                    )
                    (.paridad
                      (.paridad
                        (.hoja 775 729 3)
                        (.paridad
                          (.hoja 52503 81 11)
                          (.hoja 45143 27 11)
                        )
                      )
                      (.paridad
                        (.hoja 31767 81 10)
                        (.paridad
                          (.hoja 54935 243 9)
                          (.paridad
                            (.hoja 13015 27 10)
                            (.hoja 4471 9 9)
                          )
                        )
                      )
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 1943 27 9)
                      (.hoja 4983 243 5)
                    )
                    (.hoja 1519 243 3)
                  )
                )
                (.hoja 119 3 6)
              )
              (.paridad
                (.paridad
                  (.hoja 215 9 7)
                  (.hoja 1783 81 5)
                )
                (.hoja 567 81 3)
              )
            )
            (.paridad
              (.paridad
                (.hoja 487 243 3)
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 1943 81 9)
                        (.hoja 12759 729 5)
                      )
                      (.hoja 3463 729 3)
                    )
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 55 81 3)
                          (.hoja 12151 81 8)
                        )
                        (.paridad
                          (.hoja 1959 729 3)
                          (.paridad
                            (.hoja 17335 81 9)
                            (.paridad
                              (.hoja 228439 243 11)
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 9943 81 10)
                                    (.hoja 8567 27 9)
                                  )
                                  (.hoja 276119 729 9)
                                )
                                (.hoja 1462423 729 11)
                              )
                            )
                          )
                        )
                      )
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 7383 2187 5)
                            (.hoja 100439 81 11)
                          )
                          (.hoja 12439 2187 3)
                        )
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 86039 729 10)
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 6055 19683 3)
                                      (.paridad
                                        (.hoja 301463 2187 9)
                                        (.hoja 484503 19683 5)
                                      )
                                    )
                                    (.paridad
                                      (.paridad
                                        (.hoja 484503 6561 9)
                                        (.paridad
                                          (.hoja 180343 2187 8)
                                          (.hoja 14383 2187 3)
                                        )
                                      )
                                      (.hoja 10594455 6561 11)
                                    )
                                  )
                                  (.hoja 10167 243 6)
                                )
                                (.hoja 904343 2187 9)
                              )
                            )
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.paridad
                                        (.hoja 199 2187 3)
                                        (.hoja 286327 2187 8)
                                      )
                                      (.hoja 1756311 6561 9)
                                    )
                                    (.paridad
                                      (.paridad
                                        (.hoja 916503 6561 10)
                                        (.paridad
                                          (.hoja 3206807 19683 9)
                                          (.paridad
                                            (.hoja 916183 2187 10)
                                            (.hoja 339319 729 9)
                                          )
                                        )
                                      )
                                      (.hoja 10384471 6561 11)
                                    )
                                  )
                                  (.paridad
                                    (.paridad
                                      (.hoja 93111 19683 5)
                                      (.hoja 725399 2187 9)
                                    )
                                    (.hoja 125287 19683 3)
                                  )
                                )
                                (.hoja 1019159 729 11)
                              )
                              (.hoja 45415 6561 3)
                            )
                          )
                          (.paridad
                            (.hoja 179351 729 9)
                            (.paridad
                              (.hoja 40663 81 10)
                              (.hoja 13687 27 9)
                            )
                          )
                        )
                      )
                    )
                  )
                  (.hoja 6807 243 5)
                )
              )
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 215 27 7)
                      (.hoja 4375 243 5)
                    )
                    (.hoja 1215 243 3)
                  )
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.hoja 1943 81 9)
                          (.hoja 12759 729 5)
                        )
                        (.hoja 3463 729 3)
                      )
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 55 81 3)
                            (.hoja 12151 81 8)
                          )
                          (.hoja 83607 243 9)
                        )
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 52503 243 11)
                              (.hoja 100439 81 11)
                            )
                            (.hoja 12439 2187 3)
                          )
                          (.paridad
                            (.hoja 114711 243 10)
                            (.paridad
                              (.hoja 179351 729 9)
                              (.paridad
                                (.hoja 40663 81 10)
                                (.hoja 13687 27 9)
                              )
                            )
                          )
                        )
                      )
                    )
                    (.hoja 503 9 6)
                  )
                )
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 1943 243 9)
                            (.hoja 36087 2187 5)
                          )
                          (.hoja 9295 2187 3)
                        )
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 52503 729 11)
                                (.hoja 266327 243 11)
                              )
                              (.hoja 29935 6561 3)
                            )
                            (.paridad
                              (.paridad
                                (.hoja 179351 2187 9)
                                (.paridad
                                  (.hoja 13687 81 9)
                                  (.hoja 206551 243 10)
                                )
                              )
                              (.hoja 612375 729 10)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.hoja 12151 243 8)
                              (.hoja 1351 243 3)
                            )
                            (.hoja 332439 729 9)
                          )
                        )
                      )
                      (.hoja 14583 729 5)
                    )
                    (.hoja 4375 729 3)
                  )
                  (.paridad
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 1943 243 9)
                              (.hoja 36087 2187 5)
                            )
                            (.hoja 9295 2187 3)
                          )
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 52503 729 11)
                                  (.hoja 266327 243 11)
                                )
                                (.hoja 29935 6561 3)
                              )
                              (.paridad
                                (.paridad
                                  (.hoja 179351 2187 9)
                                  (.paridad
                                    (.hoja 13687 81 9)
                                    (.hoja 206551 243 10)
                                  )
                                )
                                (.hoja 612375 729 10)
                              )
                            )
                            (.paridad
                              (.paridad
                                (.hoja 12151 243 8)
                                (.hoja 1351 243 3)
                              )
                              (.hoja 332439 729 9)
                            )
                          )
                        )
                        (.hoja 1079 27 6)
                      )
                      (.hoja 31111 81 9)
                    )
                    (.paridad
                      (.paridad
                        (.hoja 4375 2187 3)
                        (.paridad
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.hoja 52503 2187 11)
                                    (.hoja 763991 729 11)
                                  )
                                  (.hoja 82423 19683 3)
                                )
                                (.paridad
                                  (.hoja 612375 2187 10)
                                  (.paridad
                                    (.hoja 1299095 6561 9)
                                    (.paridad
                                      (.hoja 55159 243 9)
                                      (.hoja 704215 729 10)
                                    )
                                  )
                                )
                              )
                              (.paridad
                                (.hoja 332439 2187 9)
                                (.paridad
                                  (.hoja 74359 729 8)
                                  (.hoja 5239 729 3)
                                )
                              )
                            )
                            (.paridad
                              (.paridad
                                (.hoja 36087 6561 5)
                                (.hoja 250775 729 9)
                              )
                              (.hoja 44287 6561 3)
                            )
                          )
                          (.hoja 145159 81 11)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 31111 243 9)
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.paridad
                                    (.paridad
                                      (.hoja 52503 2187 11)
                                      (.hoja 763991 729 11)
                                    )
                                    (.hoja 82423 19683 3)
                                  )
                                  (.paridad
                                    (.hoja 612375 2187 10)
                                    (.paridad
                                      (.hoja 1299095 6561 9)
                                      (.paridad
                                        (.hoja 55159 243 9)
                                        (.hoja 704215 729 10)
                                      )
                                    )
                                  )
                                )
                                (.paridad
                                  (.hoja 332439 2187 9)
                                  (.paridad
                                    (.hoja 74359 729 8)
                                    (.hoja 5239 729 3)
                                  )
                                )
                              )
                              (.paridad
                                (.paridad
                                  (.hoja 36087 6561 5)
                                  (.hoja 250775 729 9)
                                )
                                (.hoja 44287 6561 3)
                              )
                            )
                            (.hoja 4535 81 6)
                          )
                        )
                        (.hoja 82951 81 10)
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
  )
theorem control28 : comprueba arbol28 28 0 = true := by decide +kernel

def arbol29 : Arbol :=
  (.paridad
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.hoja 7 27 3)
            (.paridad
              (.hoja 407 3 9)
              (.hoja 663 27 5)
            )
          )
          (.paridad
            (.paridad
              (.paridad
                (.hoja 15 27 3)
                (.paridad
                  (.hoja 439 3 9)
                  (.paridad
                    (.hoja 7255 9 11)
                    (.paridad
                      (.hoja 4119 9 10)
                      (.paridad
                        (.paridad
                          (.hoja 727 3 10)
                          (.hoja 375 1 9)
                        )
                        (.hoja 13463 27 9)
                      )
                    )
                  )
                )
              )
              (.paridad
                (.hoja 7 3 3)
                (.hoja 631 3 8)
              )
            )
            (.paridad
              (.paridad
                (.hoja 127 81 3)
                (.paridad
                  (.hoja 2135 3 11)
                  (.hoja 2199 81 5)
                )
              )
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 2063 9 11)
                    (.paridad
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 223 729 3)
                            (.paridad
                              (.hoja 11159 81 9)
                              (.hoja 17943 729 5)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 13463 729 9)
                                  (.paridad
                                    (.hoja 22231 81 10)
                                    (.hoja 10615 27 9)
                                  )
                                )
                                (.hoja 854167 729 11)
                              )
                              (.hoja 320599 243 11)
                            )
                            (.paridad
                              (.paridad
                                (.hoja 127 81 3)
                                (.hoja 14455 81 8)
                              )
                              (.hoja 111255 243 9)
                            )
                          )
                        )
                        (.hoja 375 9 6)
                      )
                      (.hoja 33431 81 9)
                    )
                  )
                  (.paridad
                    (.hoja 703 243 3)
                    (.paridad
                      (.hoja 7943 9 11)
                      (.paridad
                        (.paridad
                          (.paridad
                            (.hoja 14487 243 9)
                            (.paridad
                              (.hoja 199 81 3)
                              (.hoja 16759 81 8)
                            )
                          )
                          (.paridad
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 3799 81 10)
                                  (.hoja 7543 27 9)
                                )
                                (.hoja 220823 729 9)
                              )
                              (.hoja 170007 243 10)
                            )
                            (.paridad
                              (.paridad
                                (.hoja 107799 243 11)
                                (.hoja 118871 81 11)
                              )
                              (.hoja 16327 2187 3)
                            )
                          )
                        )
                        (.paridad
                          (.hoja 2815 729 3)
                          (.paridad
                            (.hoja 20375 81 9)
                            (.hoja 23127 729 5)
                          )
                        )
                      )
                    )
                  )
                )
                (.paridad
                  (.paridad
                    (.hoja 727 3 10)
                    (.hoja 375 1 9)
                  )
                  (.hoja 8975 9 10)
                )
              )
            )
          )
        )
        (.hoja 183 9 5)
      )
      (.hoja 55 9 3)
    )
    (.paridad
      (.paridad
        (.paridad
          (.paridad
            (.paridad
              (.hoja 7 27 3)
              (.paridad
                (.hoja 407 3 9)
                (.hoja 663 27 5)
              )
            )
            (.paridad
              (.paridad
                (.hoja 663 9 9)
                (.paridad
                  (.hoja 7 3 3)
                  (.hoja 631 3 8)
                )
              )
              (.paridad
                (.paridad
                  (.hoja 127 81 3)
                  (.paridad
                    (.hoja 2135 3 11)
                    (.hoja 15639 9 11)
                  )
                )
                (.paridad
                  (.hoja 4119 9 10)
                  (.paridad
                    (.paridad
                      (.hoja 727 3 10)
                      (.hoja 375 1 9)
                    )
                    (.hoja 13463 27 9)
                  )
                )
              )
            )
          )
          (.paridad
            (.hoja 7 3 3)
            (.paridad
              (.paridad
                (.paridad
                  (.hoja 7 9 3)
                  (.paridad
                    (.hoja 87 9 5)
                    (.hoja 407 1 9)
                  )
                )
                (.paridad
                  (.hoja 2199 3 11)
                  (.paridad
                    (.hoja 663 3 9)
                    (.paridad
                      (.hoja 119 1 8)
                      (.hoja 7 1 3)
                    )
                  )
                )
              )
              (.hoja 87 3 5)
            )
          )
        )
        (.paridad
          (.paridad
            (.hoja 55 9 5)
            (.hoja 87 1 7)
          )
          (.hoja 63 9 3)
        )
      )
      (.paridad
        (.paridad
          (.hoja 55 27 3)
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 15 81 3)
                    (.paridad
                      (.paridad
                        (.hoja 7255 27 11)
                        (.paridad
                          (.paridad
                            (.paridad
                              (.hoja 727 9 10)
                              (.hoja 887 3 9)
                            )
                            (.hoja 27287 81 9)
                          )
                          (.hoja 135319 81 11)
                        )
                      )
                      (.hoja 3511 9 9)
                    )
                  )
                  (.paridad
                    (.hoja 631 9 8)
                    (.hoja 55 9 3)
                  )
                )
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 3095 81 10)
                        (.paridad
                          (.hoja 33431 243 9)
                          (.paridad
                            (.paridad
                              (.paridad
                                (.hoja 143511 729 11)
                                (.paridad
                                  (.hoja 111255 729 9)
                                  (.paridad
                                    (.hoja 775 243 3)
                                    (.hoja 55927 243 8)
                                  )
                                )
                              )
                              (.paridad
                                (.hoja 6055 2187 3)
                                (.paridad
                                  (.hoja 52631 243 9)
                                  (.hoja 64599 2187 5)
                                )
                              )
                            )
                            (.hoja 1527 27 6)
                          )
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 23831 81 11)
                          (.paridad
                            (.paridad
                              (.hoja 2815 2187 3)
                              (.paridad
                                (.hoja 23127 2187 5)
                                (.hoja 103319 243 9)
                              )
                            )
                            (.paridad
                              (.paridad
                                (.paridad
                                  (.hoja 199 243 3)
                                  (.hoja 37495 243 8)
                                )
                                (.hoja 263319 729 9)
                              )
                              (.paridad
                                (.paridad
                                  (.hoja 170007 729 10)
                                  (.paridad
                                    (.paridad
                                      (.hoja 7543 81 9)
                                      (.hoja 169687 243 10)
                                    )
                                    (.hoja 967319 2187 9)
                                  )
                                )
                                (.hoja 1426519 729 11)
                              )
                            )
                          )
                        )
                        (.hoja 4591 729 3)
                      )
                    )
                    (.paridad
                      (.hoja 13463 81 9)
                      (.paridad
                        (.hoja 3799 9 10)
                        (.hoja 1399 3 9)
                      )
                    )
                  )
                  (.paridad
                    (.hoja 775 243 3)
                    (.paridad
                      (.hoja 8279 9 11)
                      (.hoja 7383 243 5)
                    )
                  )
                )
              )
              (.paridad
                (.hoja 223 81 3)
                (.paridad
                  (.hoja 1943 9 9)
                  (.hoja 2391 81 5)
                )
              )
            )
            (.hoja 759 27 5)
          )
        )
        (.paridad
          (.paridad
            (.hoja 391 3 9)
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.hoja 663 27 9)
                    (.paridad
                      (.hoja 631 9 8)
                      (.hoja 55 9 3)
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 4119 27 10)
                      (.paridad
                        (.hoja 13463 81 9)
                        (.paridad
                          (.hoja 3799 9 10)
                          (.hoja 1399 3 9)
                        )
                      )
                    )
                    (.paridad
                      (.hoja 775 243 3)
                      (.paridad
                        (.hoja 8279 9 11)
                        (.hoja 52503 27 11)
                      )
                    )
                  )
                )
                (.paridad
                  (.hoja 223 81 3)
                  (.paridad
                    (.hoja 1943 9 9)
                    (.hoja 2391 81 5)
                  )
                )
              )
              (.hoja 55 1 6)
            )
          )
          (.paridad
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.hoja 663 81 9)
                      (.paridad
                        (.hoja 55 27 3)
                        (.hoja 5239 27 8)
                      )
                    )
                    (.paridad
                      (.paridad
                        (.hoja 775 729 3)
                        (.paridad
                          (.hoja 52503 81 11)
                          (.hoja 45143 27 11)
                        )
                      )
                      (.paridad
                        (.hoja 31767 81 10)
                        (.paridad
                          (.hoja 54935 243 9)
                          (.paridad
                            (.hoja 13015 27 10)
                            (.hoja 4471 9 9)
                          )
                        )
                      )
                    )
                  )
                  (.paridad
                    (.paridad
                      (.hoja 1943 27 9)
                      (.hoja 4983 243 5)
                    )
                    (.hoja 1519 243 3)
                  )
                )
                (.hoja 3847 3 11)
              )
              (.hoja 487 81 3)
            )
            (.paridad
              (.paridad
                (.paridad
                  (.paridad
                    (.paridad
                      (.paridad
                        (.hoja 663 81 9)
                        (.paridad
                          (.hoja 55 27 3)
                          (.hoja 5239 27 8)
                        )
                      )
                      (.paridad
                        (.paridad
                          (.hoja 775 729 3)
                          (.paridad
                            (.hoja 52503 81 11)
                            (.hoja 45143 27 11)
                          )
                        )
                        (.paridad
                          (.hoja 31767 81 10)
                          (.paridad
                            (.hoja 54935 243 9)
                            (.paridad
                              (.hoja 13015 27 10)
                              (.hoja 4471 9 9)
                            )
                          )
                        )
                      )
                    )
                    (.paridad
                      (.paridad
                        (.hoja 1943 27 9)
                        (.hoja 4983 243 5)
                      )
                      (.hoja 1519 243 3)
                    )
                  )
                  (.hoja 119 3 6)
                )
                (.hoja 3463 9 9)
              )
              (.hoja 3079 3 10)
            )
          )
        )
      )
    )
  )
theorem control29 : comprueba arbol29 29 0 = true := by decide +kernel

theorem cobertura (x : Nat) (hu : x % 3 ≠ 0) :
    Visita x 21 11 (max 7 (2*x+1)) := by
  by_cases hx : x < 3
  · rcases (show x = 1 ∨ x = 2 by omega) with h | h
    · subst x
      exact ⟨7,1,10,by decide⟩
    · subst x
      exact ⟨7,0,10,by decide⟩
  rw [Nat.max_eq_right (by omega : 7 ≤ 2*x+1)]
  let r := (x-3)%27 + 3
  let k := (x-3)/27
  have e : x = r + 2^0*27*k := by unfold r k; omega
  have hr : r = 4 ∨ r = 5 ∨ r = 7 ∨ r = 8 ∨ r = 10 ∨ r = 11 ∨ r = 13 ∨ r = 14 ∨ r = 16 ∨ r = 17 ∨ r = 19 ∨ r = 20 ∨ r = 22 ∨ r = 23 ∨ r = 25 ∨ r = 26 ∨ r = 28 ∨ r = 29 := by unfold r; omega
  rw [e]
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact correcto arbol4 4 0 control4 k
  · rw [h]
    exact correcto arbol5 5 0 control5 k
  · rw [h]
    exact correcto arbol7 7 0 control7 k
  · rw [h]
    exact correcto arbol8 8 0 control8 k
  · rw [h]
    exact correcto arbol10 10 0 control10 k
  · rw [h]
    exact correcto arbol11 11 0 control11 k
  · rw [h]
    exact correcto arbol13 13 0 control13 k
  · rw [h]
    exact correcto arbol14 14 0 control14 k
  · rw [h]
    exact correcto arbol16 16 0 control16 k
  · rw [h]
    exact correcto arbol17 17 0 control17 k
  · rw [h]
    exact correcto arbol19 19 0 control19 k
  · rw [h]
    exact correcto arbol20 20 0 control20 k
  · rw [h]
    exact correcto arbol22 22 0 control22 k
  · rw [h]
    exact correcto arbol23 23 0 control23 k
  · rw [h]
    exact correcto arbol25 25 0 control25 k
  · rw [h]
    exact correcto arbol26 26 0 control26 k
  · rw [h]
    exact correcto arbol28 28 0 control28 k
  · rw [h]
    exact correcto arbol29 29 0 control29 k

end TresUnos
#print axioms TresUnos.cobertura
