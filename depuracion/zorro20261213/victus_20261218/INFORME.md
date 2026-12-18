# Revisión de HP Victus · 212383

18 de diciembre de 2026 · Fase 3 · Laboratorio en `05ea14b` · [ZIP original](HP-Victus-212383.zip) · [Reproducción](METODO.md#reproducción)

**Siguen pendientes 6.800 padres.** La transferencia sirve para demostrar encuentros con menores en subfamilias infinitas. Entre los diez padres del piloto, 4.669 de las 4.670 combinaciones examinadas aportan cobertura adicional. El paquete deja sin demostrar el cierre de un padre entero.

## Qué cambia para 212383

El padre es `n = 212383 + 589824t`, con t entero no negativo. Para retirarlo se necesita, para cada t, algún entero m entre 1 y n−1 con el que n comparta un valor futuro. Los dos tiempos pueden diferir. Usamos T, que divide por dos al par y aplica (3n+1)/2 al impar. El reloj sigue después de llegar a 1.

| Reglas acumuladas en este padre | Densidad de parámetros t cubiertos |
|---|---:|
| Piloto previo, incluidas las condiciones ternarias | 93,23587169 % |
| Piloto más la regla impar, par, par (IPP) | 93,51831518 % |
| Piloto, IPP y descenso propio hasta el paso 33 | **94,13763451 %** |

La ganancia de IPP sobre el piloto es **0,28244348 puntos porcentuales**. La fracción añadida es 1.770.675.799 / 626.913.312.768. El cálculo descuenta el solapamiento con la criba ternaria. Son densidades naturales dentro de 212383. El tiempo 30 del piloto fija la posición de comparación y la decisión lateral puede necesitar más pasos.

Un ejemplo del ZIP muestra por qué el enlace es útil. Para todo entero v ≥ 0 se tiene

    t = 115102 + 131072v
    n = 67890134431 + 77309411328v
    m = 55115265241 + 62762119218v
    T³³(n) = T(m) = 82672897862 + 94143178827v.

Así, 0 < m < n en toda la progresión. El ejemplo permite descartar a n como mínimo contraejemplo sin suponer de antemano el destino de m. [Salida de Lean de la regla](evidencia/Ramas.txt) y [control de densidades del piloto](evidencia/piloto.txt).

## Qué pudimos verificar además del paquete

**Traslado entre padres.** Una prueba adicional en Lean comprueba que las 467 posiciones son distintas, que 1.570 padres distintos cumplen las hipótesis y que la fórmula produce una progresión válida por pareja. Son **733.190 progresiones certificadas**. Se cotejaron las 733.190 con aritmética entera. El beneficio neto se midió en los diez padres del piloto. Nueve ganan en las 467 posiciones. En 325567 ganan 466, porque una ya tenía el testigo lateral. No se extrapola ese beneficio a los otros 1.560 padres. [Prueba del traslado](controles/Revision.lean) · [Axiomas](evidencia/Revision.txt) · [Resultados por padre](evidencia/contraste_local.txt).

**Qué queda al paso 8.192.** El cruce del ZIP terminaba en 640. Dos cálculos independientes lo prolongan hasta 8.192. Las cifras siguientes son fracciones de todos los t de 212383, expresadas en unidades de 1.

| Condiciones acumuladas para seguir pendiente | Fracción aproximada |
|---|---:|
| No bajar del propio inicio en los primeros 8.192 pasos | 4,84085155 × 10⁻¹²⁸ |
| Además, quedar fuera de las reglas del piloto | 2,65962715 × 10⁻¹²⁸ |
| Además, quedar fuera de las 467 posiciones IPP | **2,65292451 × 10⁻¹²⁸** |

Entre quienes siguen sin bajar, el piloto e IPP juntos cubren el **45,19715 %**. Si primero se descuenta el piloto, IPP cubre el **0,25201 %** de lo que aún queda. Los denominadores son distintos. Estos cruces son cálculos exactos con justificación escrita. La formalización de Lean cubre los enlaces y la criba de peso. [Derivación y controles](METODO.md) · [Tabla comparativa](evidencia/cruce_plazo.txt) · [Comprobación independiente](evidencia/cruce_directo.txt).

**Por qué sigue abierto.** Una progresión infinita de 212383 satisface las tres condiciones de la última fila. Lean verifica que no baja hasta 8.192 y que supera la criba de peso. Los registros del piloto permiten comprobar que las reglas examinadas tampoco la cubren. Sus miembros podrían bajar después o compartir futuro con un menor por otra vía. [Demostración y alcance](METODO.md#una-progresión-que-pasa-los-filtros).

## Qué significa el 99,901 %

En `lean/Certificado.lean` el suceso es visitar alguna vez un entero positivo inferior a una altura fija, incluido el instante inicial. El mapa clásico aplica 3n+1 al impar. En toda progresión aritmética fija el enunciado da una densidad límite superior al **99,901 % para 2⁵⁶⁵** y al **99,9671 % para 2⁶⁴⁰**. Los exponentes designan alturas. El tiempo de visita queda libre. Para un inicio mayor o igual que el umbral, la visita aporta un menor. Sigue sin probarse la llegada a 1 de ese porcentaje.

La revisión local comprobó la definición y los cuantificadores, la salida de axiomas incluida y las [nueve filas aritméticas](evidencia/control_numerico.txt). El ZIP trae un manifiesto de 1.579 fuentes externas y las salidas de la otra máquina. Faltan las fuentes externas para recompilar aquí esa dependencia de Lean 4.35.0-rc2. Los controles de los padres y las dos pruebas nuevas usan Lean 4.32.2 y son independientes de esa dependencia.

## Integridad y reproducción

Las dos copias recibidas coinciden byte por byte. Se conserva una de 207.814 bytes. Pasaron el CRC de las 34 entradas y las 33 huellas internas. La lista de padres coincide exactamente con la del laboratorio. Se recompilaron `Ramas.lean`, `Cota.lean` y sus nueve módulos locales. Las salidas de axiomas coinciden con el material entregado y no aparece `sorryAx`. [Método, archivos y reproducción](METODO.md#reproducción).
