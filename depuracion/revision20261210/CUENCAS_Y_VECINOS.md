# Vicuñas y Cigarras. Qué vecinos suelen visitar una rampa periódica antes del descenso

En la progresión completa m=8ᵇu−5, con u positivo, la probabilidad de que **el vecino más próximo que visita antes del descenso sea m−2** tiende a uno cuando crece b. Entre los doce más cercanos, el conjunto de distancias visitadoras tiende en probabilidad a {2,4,5,8,9}. Los visitantes disponen de tiempo ilimitado. Es un resultado sobre el tramo completo anterior al primer descenso de m. Se puede condicionar a cualquiera de las dos quintas salidas ya estudiadas.

Este patrón procede de los ciclos de la regla F(z)=z/2 en los pares y (3z−1)/2 en los impares, es decir, la magnitud del atajo T sobre los enteros negativos. Las fases positivas 1, 5 y 17 de F generan tres poblaciones de enteros positivos distintas. La clasificación siguiente es simultánea para un radio fijado antes de que crezca la longitud de la rampa.

| m≡−c módulo 2ᵗ, t múltiplo del período | Período de F en c | Impares por período | Distancias que visitan típicamente entre 1 y 12 | Cuántas de 1 a 1000 visitan típicamente |
|---:|---:|---:|---|---:|
| c=1 | 1 | 1 | 1, 2, 3, 5, 7, 10, 11 | 349 |
| c=5 | 3 | 2 | 2, 4, 5, 8, 9 | 308 |
| c=17 | 11 | 7 | 4, 6, 8 | 347 |

“Típicamente” en la tabla significa que la densidad natural relativa de **todo el patrón exacto** de ese radio tiende a uno. No se presupone independencia de los vecinos ni la eventual periodicidad de todos los enteros en F.

## Enunciado para una fase periódica

Sea c>0 una fase de un ciclo de F de período l con r salidas impares. Escójase la fase de modo que en todos los prefijos de una vuelta la pendiente 3^S/2ʲ sea ≥1. Siempre hay tal fase: en un ciclo 2ˡc=3ʳc−B con B>0 y por tanto 3ʳ>2ˡ. Basta empezar tras un mínimo de la suma parcial de los logaritmos de los factores de pendiente. Fíjese d≥1. Para t=bl sea Pᵦ(d) la densidad en u, con m=2ᵗu−c>0, de que m−d alcance algún Tʲ(m) anterior al primer descenso. Se excluyen los finitos m≤d.

* Si la órbita de c+d en F es eventualmente periódica y su ciclo tiene **la misma proporción de impares r/l**, Pᵦ(d)→1.
* Si su proporción de impares converge a un valor diferente de r/l, Pᵦ(d)→0 exponencialmente en b. Esta parte permite también una órbita no periódica. Más generalmente, basta que la diferencia absoluta entre sus cuentas y las del candidato en t, dividida por √t, tienda a infinito para concluir Pᵦ(d)→0.

## Dos controles diferentes

Hasta t, los dos inicios se trasladan a −c y −(c+d) restando 2ᵗu. Sus pesos son los de F en las respectivas magnitudes. En t el candidato está en X=3^(br)u−c. Si el visitante tiene magnitud v=Fᵗ(c+d) y ventaja g=Sₜ(−c−d)−br, está en 3ᵍ(X+c)−v. Cada paso mantiene al menos la mitad del sitio anterior. La altura en t es ≥(3ʳ/2ˡ)ᵇ m y los prefijos hasta t están por encima de m por la elección de fase. Se dispone de al menos ⌊b log₂(3ʳ/2ˡ)⌋ pasos adicionales antes del descenso, contando los sitios que aún no están por debajo de m.

A cada b fijo, u recorre clases consecutivas y cada trayectoria tiene por separado bits justos independientes tras t. Las visitas a reloj o peso distintos de los del candidato, a sitios anteriores al descenso, tienen densidad cero para cada d fijo. Se usa el [argumento de pendientes e imagen pequeña](../revision20261209/RADIO_ANTES_DEL_DESCENSO.md#por-qué-basta-comparar-al-mismo-paso): para horizontes finitos y pendientes distintas, la igualdad acota m en términos de d y los horizontes; el reloj tardío del visitante y el descenso tardío se quitan luego por separado. Este argumento también da la existencia de las densidades.

**Diferencia de frecuencias.** Elija un entero A tal que A·(ln 2−(ln 3)/2)>ln(3ʳ/2ˡ). En H=Ab pasos tras t, la probabilidad de que el candidato siga sin descender es O(exp(−κb)) para algún κ>0: su cuenta adicional es binomial justa y debe apartarse linealmente de H/2. Si hubo una cita equilibrada hasta t+H, ambos contadores están igualados en esa última fecha. Una de las dos cuentas adicionales se apartó de H/2 al menos |g|/2, en uno de los dos sentidos unilaterales correspondientes al signo de g. La desigualdad de Hoeffding da

    Pᵦ(d) ≤ 2 exp(−g²/(2H)) + O(exp(−κb)).

Para c=5, d=1 se puede tomar H=2b. El 6 alcanza 1 por 3,4,2 y de ahí sale siempre de impar, de modo que g=b−3 para b≥2. El cruce tardío exige desviación ≥3b/20 por (32/27)²⁰>3³. En consecuencia Pᵦ(1)≤2 exp(−(b−3)²/(4b))+exp(−9b/400).

**Igual frecuencia y periodicidad.** Tras el transitorio, los pares (v,g) sólo toman un número finito de valores. En cada clase de b módulo un período común se repite el mismo par. Para un horizonte h fijo, la probabilidad de cita equilibrada en t+h depende de ese par, de c y de h. Al recorrer u, X es uniforme módulo 2ʰ. La otra entrada es 3ᵍ(X+c)−v, con inversas de potencias impares de tres en los residuos binarios cuando g<0. Una vez fijadas las dos palabras, si los pesos finales coinciden, las dos imágenes tienen idéntica pendiente en X, y su diferencia es constante en esa clase. Esto transporta la ley binaria sin comparación del tamaño real de las dos imágenes.

Para cada par (v,g), elija **una sola** longitud b₀ que lo realice. [Martas](../gao20260920/Martas.md) y el transporte por [Tejonas](../gao20260920/Tejonas.md) dan para una pareja adyacente que la fracción sin fusión de sitio y peso hasta h tiende a cero. Para una distancia fija d se encadenan d pares adyacentes y se suman las probabilidades de fallo, usando la persistencia de la fusión. Condicionar a la progresión binaria fija de b₀ conserva ese límite. Por tanto, en la ley transportada de cada par, la probabilidad de fusión equilibrada tiende a uno con h. Hay finitos pares. La altura disponible crece linealmente en b, lo que prueba la primera afirmación. Esta parte utiliza la absorción de la cadena de pares del laboratorio. La cota para frecuencias distintas se obtiene sin ese resultado.

## Consecuencia para el momento en que aparece el vecino próximo

En la [quinta salida impar](SALIDAS_DEL_CICLO.md), ninguna de las primeras 299996 distancias visita en densidad hasta 3b+5 inclusive, para b≥300. Sin embargo m−2 sí visita, con fracción que tiende a uno, **después** de ese punto y antes del descenso. En efecto fijar cinco bits adicionales sólo multiplica por 32 una cota de fallo que tiende a cero. Pedir que J=3b+5 haya sido la primera visita absoluta también conserva ese límite en la población binaria completa de esa extensión, porque su [densidad queda separada de cero](LIMITE_QUINTA_DIVISION.md). En esta población el primer visitante puede estar arbitrariamente lejos y el visitante más cercano de todo el tramo suele estar a dos unidades.

El [cotejo](cotejar_cuencas.py) clasifica cada desplazamiento de la tabla por sus dos implementaciones de F y verifica que las leyes transportadas coinciden a horizontes finitos en fases repetidas. [Lean](VicunasCuencas.lean) comprueba los tres ciclos, sus prefijos de altura y las comparaciones para la cota. La transferencia de una longitud a otra tiene prueba escrita. [Resultados](evidencia_cuencas.txt). Para una órbita de F no periódica, con igual frecuencia y sin separación suficiente de los contadores, el argumento no decide el límite.
