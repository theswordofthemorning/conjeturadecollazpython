# Vicuñas. Densidad límite del primer visitante en la quinta división

Sea pᵦ la densidad de primera visita de **cualquier** entero menor en el paso 3b+5, dentro de los múltiplos de tres m=8ᵇu−5 con 9ᵇu≡5 módulo 32. Se usa el atajo positivo y el reloj del candidato. Se toma primero la densidad natural a b fijo. La [prueba de la primera visita](QUINTA_DIVISION.md) deja un suceso que se estabiliza cuando crece b. Existe p∞ y, para todo b≥300,

    |pᵦ−p∞| < 1/1000000.

El cálculo de restos ternarios da **86,3966 % ≤ p∞ ≤ 88,4418 %**. Los siete vecinos, el carácter de primera visita absoluta y el adelanto respecto al descenso son los de la construcción anterior. La [quinta salida impar](SALIDAS_DEL_CICLO.md) conserva la misma ley con visitantes lejanos.

## Un suceso independiente de la longitud

Considérense los impares z>5 que alcanzan 5 por primera vez con la dinámica de magnitudes F de los modelos negativos. Sean I la fecha, Q el número de salidas impares y d=I−3Q/2. Sólo se retienen Q pares. Para estas raíces d es entero positivo. Defina el blanco X_z=2ᵈ(m+5)−z. Una llegada desde un alumno a<m a este blanco tiene, en densidad, ganancia estrictamente mayor que 2ᵈ. Una igualdad para una palabra ordinaria requeriría 3ˢ=2^(d+i), imposible. Cada palabra inversa legal desde X_z selecciona restos ternarios de m/3. Su densidad es independiente de toda progresión binaria fija del candidato, por el teorema chino y la [imagen pequeña](../revision20261209/VISITAS_SIN_TOPE.md). Se puede describir por tanto el suceso en los dígitos ternarios uniformes de m/3.

La probabilidad de la unión al permitir **todas** estas z es 1−p∞. Para ver la correspondencia, en la cuarta división la rama (v,ℓ)=(5,0) de la [prueba anterior](QUINTA_DIVISION.md) exige una de esas llegadas con Q≤2b. Recíprocamente una llegada a X_z con Q≤2b continúa hasta el sitio t y después hasta t+4. Se invierten exactamente los 2b tramos desde el sitio t, que es −5 módulo 3^(2b). El origen de ese corte es X_z. El recorrido cíclico canónico da el propio m y no admite visitante directo porque 3|m. La unión por z es numerable con cola en z acotada por 60/A al cortar en A. Esto justifica el paso desde las uniones finitas en una progresión binaria al mismo suceso ternario. Las otras dos ramas de la cuarta división se acotan aparte.

## Velocidad de convergencia

Antes de la primera llegada de z a 5, cada salida impar tiene magnitud ≥7. Por la identidad de producto de F,

    2^(−2d) ≤ (25/z²) (49/50)^Q.

En efecto G=3^Q/2ᴵ≤(5/z)(21/20)^Q y (21/20)²·8/9=49/50. Omitir Q>2b en la unión aporta a lo sumo 120(49/50)^(2b), usando cᵣ≤12/5 y Σz⁻²≤2. Del otro lado están las dos ramas v=2,3, con la cota 6·13·(45/14)²(49/50)^(2b) ya demostrada. Así pᵦ converge a p∞ exponencialmente.

El [censo de 3001 raíces](evidencia_fases.txt) mejora ambos coeficientes. En los primeros 112 pasos cada impar z≤3001 está clasificado por su llegada a 1, 5, 17 o a un ciclo ya identificado. Para excluir visitas muy tardías a 2 o 3, se comprobó que ningún ciclo de la clasificación contiene esos valores. Tampoco puede aparecer una nueva primera llegada a 5 después de terminar el recorrido de clasificación. Si b≥300, los caminos con Q>2b que faltan y los caminos de 2b−1 impares a 2 o 3 tienen por tanto z>3001. Reemplazar Σz⁻²≤2 por 1/3001 da

    p∞ − [3·13·(45/14)²/3001](49/50)^(2b)
      ≤ pᵦ ≤ p∞ + [60/3001](49/50)^(2b).

Ambos errores son inferiores a una parte por millón desde b=300.

## Censo de la unión y solapamientos

Se enumeran las z impares hasta 300001, clasificando las que alcanzan 5 y su Q. Para d≤8 se usa el [enumerador previo de primeros cruces](../revision20261209/visitas_una_division.py) con ganancia >2ᵈ. Si un cruce con s salidas impares admite destinos en ξ módulo 3ˢ, sus candidatos satisfacen

    m/3 ≡ ((ξ−5·2ᵈ+z)/3) · (2ᵈ)⁻¹   módulo 3^(s−1),

cuando el cociente por tres es entero. Se unen los residuos de todos los cruces y todas las z antes de medir su masa. Con s≤19 quedan 44779147 de las 387420489 clases. Para las palabras posteriores se suman por multiplicidad los primeros cruces hasta 320 pasos y se acota el resto por la masa auxiliar 3ˢ/4ⁱ. Para las raíces excluidas se usa cᵣ4^(−d) o, más allá del corte en z, 60Σ_(z>A, impar)z⁻²≤30/A para A impar. La masa adicional, en partes por millón, es ≤19921 por cruces y ≤530 por raíces. Los extremos declarados se redondearon desde las fracciones completas.

## La progresión binaria entera

Sea ahora m≡h módulo 3, h=0,1,2. La misma prueba vale en cada resto incorporando en el corte cíclico el suceso de una visita de cualquier menor al **propio m**. Equivale a una palabra de ganancia estrictamente mayor que uno dirigida a m, pues a pendiente uno sólo está la palabra vacía. Se incluye en el censo como (z,d)=(5,0). Es vacío para h=0. En las demás raíces el blanco es el mismo X_z y su resto ternario es (2ᵈ(h+5)−z) módulo 3. La fórmula de clases sustituye m/3 por (m−h)/3 y 5 por 5+h. El corte cíclico se incluye en todas las longitudes, así que los errores de convergencia sólo afectan a los términos no cíclicos y a v=2,3. Las cotas anteriores siguen siendo válidas en cada resto. Para h=2 el origen (2m−1)/3<m visita el sitio inicial si m>1, y la fracción con primera visita en la quinta división es exactamente cero.

| Población en m=8ᵇu−5, 9ᵇu≡5 módulo 32 | Clases tachadas en el censo finito | Intervalo del límite de primera visita en 3b+5 |
|---|---:|---:|
| m≡0 módulo 3 | 44779147/387420489 | 86,3966 % a 88,4418 % |
| m≡1 módulo 3 | 165135852/387420489 | 55,3082 % a 57,3756 % |
| m≡2 módulo 3 | todas desde el sitio inicial | 0 % |
| Toda la progresión binaria | tres restos equiprobables | **47,2349 % a 48,6058 %** |

Dentro de la progresión binaria completa, para cada b≥300 la densidad a esa longitud dista de su límite en menos de una parte por millón. Esta última precisión acota la variación con la longitud; la anchura de los intervalos de la tabla procede del censo finito.

El [programa del límite](limite_quinta_division.py) conserva las clases solapadas una sola vez. El [cotejo independiente](cotejar_limite_quinta.py) proyecta recorridos físicos, incorpora el salto (5+h)·2ᵈ−z en la semilla y compara las uniones de los tres restos a una precisión menor. [Evidencia y márgenes](evidencia_limite_quinta.txt). El valor exacto del límite queda abierto.

## En qué pasos cae la primera visita

Para k≤b, todas las visitas al candidato hasta el sitio 3k inclusive se resumen en el último de esos sitios. En él vale exactamente la rama v=5 anterior, con k en lugar de b. Por tanto su suceso ternario es la unión de las raíces Q≤2k y de la posible visita inicial al propio m. En la progresión con b bloques, la fracción con primera visita τ estrictamente entre 3k y 3b+5 se acota por las raíces de Q>2k y por los dos términos v=2,3. Para el resto h=2 esa fracción es cero.

Para z≤A=300001 se sumaron cᵣ4^(−d) sólo cuando Q>2k. Para z>A basta (30/A)(49/50)^(2k), usando que los z son impares y el producto anterior a su primera llegada a cinco. Los términos v=2,3 suman como máximo [3·13·(45/14)²/(2A)] · (49/50)^600. En efecto la clasificación hasta A usa a lo sumo 141 salidas impares, insuficientes para los 2b−1≥599 tramos necesarios. El [cotejo del reloj](reloj_quinta_division.py) usa tanto los pasos individuales como las divisiones agrupadas.

| Corte inicial | Fracción máxima con primera visita posterior al corte y anterior a 3b+5, en la progresión binaria completa |
|---|---:|
| 18 pasos | 468 por millón |
| 36 pasos | 48 por millón |
| 345 pasos | 1 por millón |

Así **al menos el 99,9532 %** de los candidatos recibe su primera visita en los pasos 0,…,18 o exactamente en 3b+5. Vale para cada longitud b≥300 aunque el intervalo intermedio sea arbitrariamente largo.

## Ventanas con longitud de rampa creciente

Fíjese C>1. Tómense los candidatos en [Y,CY) de la progresión binaria de la tabla, opcionalmente en uno de los tres restos ternarios. Uniformemente para 300≤b≤(log₂Y)/200, la fracción con τ=3b+5 es la densidad correspondiente a esa longitud más o(1) cuando Y→∞. Si b=b(Y)→∞ dentro de ese rango, **la fracción converge al mismo límite de la tabla**. No se presupone un intercambio de límites.

Basta medir las visitas al sitio j=3b+4, pues un primer visitante está garantizado un paso después. Sea L=⌊(3/5)log₂Y⌋. Con i≤L pasos del alumno, su origen viene de una palabra inversa de aditivo Bᵢ y cuenta u. La condición 1≤a<m, tras multiplicar por 3ᵘ2ʲ, compara un coeficiente entero por m con aditivos de módulo ≤2ⁱ3ʲ+2ʲ3ⁱ. Si el coeficiente se anula, la comparación se decide por la constante. Si no se anula, se estabiliza para m mayor que esa cota. Lo mismo da la positividad. La cota es o(Y) en todo el rango, pues (3/200)+(3/5)log₂3<1 y (3/5)+(3/200)log₂3<1. La legalidad de una palabra se decide módulo 3ᵘ de la llegada. En la progresión binaria prescrita, todas las decisiones truncadas forman una unión de clases de módulo a lo sumo 2^(3b+5)3ᴸ. El error relativo al contar en esa progresión es O_C(2^(3b)3ᴸ/Y)=o(1), incluso imponiendo un residuo módulo 3.

Los sitios j correspondientes a distintos candidatos de la progresión son distintos. Tanto los alumnos iniciales como esos sitios están en [1,U] con U=O_C(Y(9/8)ᵇ). La imagen pequeña quita los relojes ≥L con error relativo

    O_C((L+1)[9ᵇ qᴸ + 2^(3b)((3/2)ᴸ+1)/Y]),    q=981/1000.

A b,L fijos, al pasar primero a densidad natural la misma estimación conserva sólo su primer término. Ésta es la comparación uniforme entre el censo en la ventana y la ley a longitud fija. El primer término tiende a cero porque 9q¹²⁰<1. El segundo también, ya que 3/200+(3/5)log₂(3/2)<1. La convergencia en b demostrada arriba concluye el paso al límite en ventanas. El mismo argumento en el sitio fijo 18, 36 o 345 conserva las cotas de la tabla del reloj con error o(1) en esas ventanas.
