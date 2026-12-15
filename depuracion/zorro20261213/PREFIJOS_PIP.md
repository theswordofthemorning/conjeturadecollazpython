# Ratón y Leonas · Qué gana la copa en 2625 prefijos PIP

15 de diciembre de 2026 · [Caso de partida](PREFIJO_PIP.md) · [Unión anterior](COPA_RADIOS.md) · [Filas](prefijos_pip_20261215.jsonl) · [Cruce](cruce_pip_20261215.jsonl)

**Se reducen 1081 prefijos completos y siete octavos de cada uno de los otros 1544.** Tras descontar solapes con la unión anterior, la fracción de los 6800 padres con reducción contabilizada crece del 36,59999 % al 37,64620 %. La parte nueva se divide en 0,97235 puntos por descenso del origen y 0,07386 por reunión con un menor antes de bajar. Cada enlace sirve para un paso de inducción. Aún hay que cubrir los demás orígenes para concluir la llegada a 1.

## Qué se fija en cada origen

Se usa T en positivos con valor x/2 en pares y (3x+1)/2 en impares, continuando tras 1. El reloj parte de cero. El peso cuenta entradas impares. De los 6800 padres r módulo 589824 se toman los 2625 con peso 11 en el corte 16. Dentro de cada uno se impone par, impar, par desde ese corte, o sea X=T¹⁶(n)≡2 módulo 8. Cada prefijo ocupa una octava parte de su padre.

Sea b el primer origen de la rama PIPI, 0<b<9·2²⁰, y x=T²⁰(b). En toda esa rama n=b+9·2²⁰t y T²⁰(n)=x+3¹⁵t, de peso 13. Se prueban la [visita directa F](MESETA_UNIVERSAL.md#qué-visita-se-admite) y los dos lados de la terna C₂ en el mismo n. El izquierdo, (T²⁰(n)−2)/3, siempre tiene visita de reloj cero. Es menor que n y 3¹⁴≤9·2²⁰.

| Tipo | Padres | Lo que se consigue |
|---|---:|---|
| F | 1055 | Hay F en PIPI al corte 20. El corte binario anterior ya cubría todo el prefijo PIP. |
| C | 26 | Hay visita derecha a 3x+2 y falta F en 20. El calendario da la primera fecha en todo PIP. |
| I | 1544 | Sólo hay lado izquierdo. Se reduce todo salvo la salida PI tras al menos un impar adicional a PIPI. |

PIPP siempre baja en 20. En los tipos C e I esta fecha es la primera con F pues en 19 sólo hay identidad. En PIPI se escribe T²⁰(n)+1=2ᵃ·3z con z impar. Si a=0 el origen baja en 21, ya que x<2b y 3¹⁵<9·2²¹. Si a≥1, poner h=20+a, U=3ᵃz, Y=Tʰ(n)=3U−1. El primer par de salida está en el tiempo h.

## Por qué la misma prueba vale con una racha arbitraria

En C e I se resuelve x+1+3¹⁵k≡0 módulo 2¹⁸ con 0≤k<2¹⁸. Para N=b+9·2²⁰k se invierten los dos sitios en 38 con presupuesto 9·2³⁸. En el centro Y₀=T³⁸(N) con exponente 33 sólo hay identidad. En I, el lado 3Y₀+2 con exponente 34 carece de toda inversa admisible, incluso sin imponer el orden.

* La [prueba del árbol finito](ARBOL_FINITO.md) excluye F en h para cualquier a≥0. El argumento de necesidad vale sin terna. El primer par sólo permite añadir el reloj cero, imposible cuando a≥1 porque 9·2²²<3¹⁶ y cada impar aumenta el cociente.
* En I tampoco puede haber una visita derecha en h. Por [retroceso](MESETA_UNIVERSAL.md), con H=20, exponente inicial 16, B=7 y K=18, bastaría una en 20+min(a,18). En ese corte se puede levantar el índice para imponer los 18 impares y estar por encima de k. El lado 3Y+2 se desplaza por la potencia de tres correspondiente y también lee esos impares. La visita se conserva al trasladarla y prolongarla. En el corte 38 la fórmula de [recuperación del visitante](ARBOL_FINITO.md#cómo-se-recupera-al-visitante) produciría una inversa en N. Contradicción.
* En PP el menor (T²⁰(n)−2)/3 lee a impares y luego PI. Se reúne con el origen en Y/4. En PI, escribir Y=4q+2. Al retroceder desde 3q+2, la entrada impar exigiría F en h+1 y la par obliga a otro par hasta 3Y+2. Se excluye el reloj cero por coste en ambos pasos. Así, en I no hay F ni siquiera en h+2 en esta salida. En C la visita derecha se prolonga por a impares y dos pares, dando F en h+2.

Para C las fechas son 20 en PIPP, 21 si a=0 y 22+a en los demás casos. En I se obtienen esas mismas primeras fechas salvo en la última salida PI, donde la primera visita, de existir, tiene que ser posterior. En PIP, PIPP pesa 1/2 y PIPIP pesa 1/4. Cada una de las dos salidas tras a≥1 reúne 1/8 del prefijo porque la pendiente de T²⁰ es impar.

## Qué se cuenta una sola vez

El denominador del cruce es 6800·2²². Son unidades de densidad natural en los padres equiponderados. Hasta a=15 las dos letras de salida se leen en las 21 cifras de X. En los dos restos de X que dejan a≥16 se divide cada resto a partes iguales entre PP y PI. Esto es exacto porque, después del primer par, las dos continuaciones tienen igual densidad para cada a finito. La cifra 22 corresponde a la escala de las masas y no limita el reloj del origen.

Con X par no actúa [ninguno de los ocho niveles](SALIDA_OCHO.md) ni [las seis progresiones](VECINO_ANTERIOR.md). El corte binario cubre justamente los 1055 del tipo F. En los 1570 restantes hay desplazamientos disponibles dentro del radio 128. Se descuentan sus reuniones de igual peso hasta 21 pasos desde el corte 16. La [regla de radios mayores](COPA_RADIOS.md) sólo contabilizaba padres ajenos a estos 1570. En 578671 quedan 164408 de las 524288 unidades del prefijo, un 31,35834 % que aporta el calendario.

| Salida | Nuevas unidades en C | Nuevas unidades en I |
|---|---:|---:|
| PIPP | 1697206 | 144996350 |
| PIPIP | 1170776 | 89952868 |
| PP con a=1 o 2 | 658104 | 38850922 |
| PP con a≥3 | 338088 | 19499248 |
| PI con a≥1 | 1227280 | 0 |

Tras PIPI y a≥1 impares, las pendientes se mantienen por encima de uno hasta h+1. Al corte h+2, PP baja exactamente para a=1,2 y PI sigue arriba. Para el descenso efectivo en PP con a=1,2 se usa Y=3ᵃ(T²⁰(n)+1)/2ᵃ−1 y T²⁰(n)+1≤(16/9)n, comprobable en b y en la pendiente. Los otros casos se deciden por 3 elevado al peso frente a 2 elevado al reloj.

El total nuevo es 298390842 unidades, 21064616 de ellas en pie. La unión resulta 87958918273367/233646220902400. Contando también la reducción previa fuera de los 6800 padres, la fracción de los positivos alcanza 20120511020538199/20266198323167232. Estas densidades miden reducciones a menores, sin afirmar llegada a 1. En la salida PI de tipo I restan 74358832 unidades fuera de ambas coberturas. Esa es la subfamilia concreta para la siguiente prueba.

## Evidencia

[VeintiseisPIP](VeintiseisPIP.lean) verifica las 26 filas de tipo C en el núcleo. [CalendarioPIP](CalendarioPIP.lean) demuestra las primeras fechas de cada origen de cada prefijo y la ausencia de plazo uniforme. Lean 4.32.2, con [PrefijoPIP](PrefijoPIP.lean) y [EjemplosArbol](EjemplosArbol.lean), da a lo sumo propext, Classical.choice y Quot.sound en `#print axioms`. Las 1544 filas de tipo I quedaron además certificadas en [el paso siguiente](TERCERA_ENTRADA_PIP.md). La clasificación y las densidades se apoyan en la derivación escrita y en dos cálculos enteros.

    python3 -B control_prefijos_pip.py --ruta .
    python3 -B verificar_prefijos_pip.py --ruta . --pendientes "$directorio/pendientes.txt"

Se requiere NumPy y la lista JSON de `#eval QuinceMenos.pendientes`. El [primer control](control_prefijos_pip.py) usa las paridades, las inversas paso a paso y el recorrido de los sitios. El [segundo](verificar_prefijos_pip.py) usa los orígenes, congruencias en X=8b+2 y dos tablas de iterados. Véanse [conteos](evidencia_prefijos_pip.txt) y [contraste](evidencia_verificar_prefijos_pip.txt). Las filas conservan r, tipo, b, menor y reloj en el centro o la derecha, k y el solape anterior por salida. En el cruce los índices 0–4, 5–9 y 10–14 corresponden a F, C e I en el orden de la tabla. El plazo 21 es el de los desplazamientos anteriores.
