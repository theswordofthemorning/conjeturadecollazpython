# Perdices. Muchas llegadas al mismo entero desde impares de una sola órbita

Cuatro semillas alcanzan **4616** aunque su esqueleto, el factor 3ˢ/2ᵗ, predice una bajada. Al quitarles las divisiones iniciales quedan cuatro impares que aparecen, en orden, en la misma trayectoria.

| Impar en la trayectoria de 4513 | Semilla al añadir doses | Pasos hasta 4616 | Salidas impares |
|---:|---:|---:|---:|
| 4513 | 4513 | 92 | 58 |
| 1145 | 4580 | 73 | 46 |
| 2177 | 4354 | 65 | 41 |
| 71 | 4544 | 46 | 29 |

**Resultado.** Si existiera una órbita positiva sin repeticiones, para **cada** M y cada ε>0 se podrían elegir M impares distintos de esa órbita, tan tarde como se pida. Para un conjunto de destinos de densidad inferior positiva en el reloj de salidas impares, habría un múltiplo por una potencia de dos de **cada** uno de los M impares que llegaría al **mismo** destino y. Para esos caminos se cumplirían simultáneamente

    y/(1+ε) < semilla < y,          1/(1+ε) < 3ˢ/2ᵗ < 1.

La elección de los impares permanece fija al variar los destinos. Cambian sus potencias de dos. Los destinos pedidos aparecen incluso con huecos acotados en ese reloj, con cota dependiente de la elección. Las semillas elevadas pueden estar fuera de la órbita inicial. Tras sus primeras divisiones pasan por el impar elegido y recorren la propia órbita hasta y. Los caminos pueden solaparse y sus relojes pueden diferir.

## Qué se cuenta exactamente

Sea T(x)=x/2 para x par y (3x+1)/2 para x impar. Omita las posibles mitades iniciales y enumere las entradas impares o₀,o₁,… de una órbita inyectiva. Para q≥1, el destino y_q=T(o_(q−1)) es el sitio **inmediatamente posterior** a la salida impar número q y puede ser par. Para 0≤r<q, del impar oᵣ al destino hay h=q−r salidas impares en l pasos del atajo. Fije

    α=log₂3,      b=⌈hα⌉,      k=b−l,      δₕ=b−hα∈(0,1).

Sólo se cuenta una llegada si k≥0 y el destino supera estrictamente a la semilla 2ᵏoᵣ. Llamamos M_q a su número de índices r. La semilla hace primero k divisiones. Su camino hasta y_q tiene **exactamente** b pasos y coeficiente 3ʰ/2ᵇ. Éste es el primer largo entero para ese h que hace el coeficiente menor que uno. Con el reloj así fijado hay a lo sumo una semilla por r y q. Las semillas elegidas por distintos r son distintas, porque sus partes impares son distintas.

Ponga wᵢ=log₂(1+1/(3oᵢ)), cᵣ,ᑫ=Σ_(r≤i<q)wᵢ y cᵣ=Σ_(i≥r)wᵢ. [Pandas y Colisiones](../revision20261209/PANDAS_FUGA.md) dan 0<cᵣ<log₂(19/16)<1 y cᵣ→0. Vale exactamente

    y_q/(2ᵏoᵣ)=2^(cᵣ,ᑫ−δₕ).

La igualdad algebraica vale incluso para k negativo interpretando la potencia como racional. Para r fijo se tiene k→∞, pues y_q→∞, oᵣ permanece fijo y el cociente de la derecha está acotado. Así la condición tardía de visita es δₕ<cᵣ,ᑫ. La desigualdad estricta excluye un empate físico.

## Los intervalos que se pueden superponer

La fase θ_q es la parte fraccionaria de qα. Para cada r considere el arco abierto Iᵣ del círculo que termina en la parte fraccionaria de rα y tiene longitud cᵣ, recorrido en sentido creciente. El test finito usa el mismo extremo con longitud cᵣ,ᑫ porque δₕ es la parte fraccionaria de rα−qα. Para cualquier **conjunto finito fijo** de orígenes, la densidad de destinos que sirven para todos es exactamente la longitud de la intersección de sus Iᵣ. En efecto, los arcos efectivos crecen hacia los indicados y sus fronteras son finitas. Los extremos de k negativo desaparecen para cada origen fijo. Se encierra el indicador por uniones finitas de intervalos apartados de las fronteras y se aplica la equidistribución de qα, que se sigue de que 3 no es una potencia racional de 2 y de la suma geométrica de cada modo de Fourier.

Empiece tan tarde que cᵣ<log₂(1+ε) para todo origen posterior. En cualquier intervalo abierto J del círculo cabe el extremo derecho de algún arco posterior, por la densidad de los múltiplos de α. Como la longitud de ese arco es positiva, su intersección con J contiene otro intervalo abierto. Repita M veces con índices crecientes. Un intervalo cerrado de longitud positiva dentro de la intersección final sigue sirviendo cuando los cᵣ,ᑫ son finitos y q es suficientemente grande. Todo intervalo abierto recibe la rotación con huecos acotados, pues sus traslaciones hacia atrás cubren el círculo y basta una subcubierta finita. Las cotas de ganancia y de tamaño del enunciado salen de 0<δₕ<cᵣ,ᑫ<log₂(1+ε). [Lean comprueba la selección de M intervalos y el efecto de anteponer mitades](LlegadasComunes.lean).

Para un destino fijo, la acumulación ocupa sólo una parte pequeña de los orígenes. En todo bloque de H rangos r, los que llegan se proyectan a centros dentro de un arco de longitud log₂(19/16). Para contar el máximo se ordenan los significandos binarios de 3⁰,…,3^(H−1) y se prueba cuántos caben en un intervalo circular de razón 19/16. El máximo es 1 para H=2, 5 para H=16, 17 para H=64 y 249 para H=1000. Por tanto, dos impares consecutivos de la misma fuga nunca producen las dos llegadas escogidas al mismo destino. Más aún, M_q/q→0. Para r≥R basta un arco de longitud c_R. La frecuencia de la rotación es uniforme en la posición del arco (se aproxima por una rejilla finita). De los q orígenes se pierden a lo sumo R al quitar los anteriores. Primero envíe q a infinito y después R a infinito. El argumento vale también para cualquier bloque de orígenes de longitud creciente antes del destino.

## Una misma lista de enteros a muchas escalas

Se puede fijar algo más que las M partes impares. Existen **M enteros fijos distintos** a₁,…,a_M tales que todos los orígenes en las llegadas anteriores tienen la forma **2ᴷa₁,…,2ᴷa_M con el mismo K**. Además, hay un entero B tal que cada bloque de B exponentes consecutivos suficientemente grandes contiene al menos una de las escalas K que funcionan. En cada una hay un entero y de la órbita con 2ᴷ·max aᵢ < y < (1+ε)2ᴷ·min aᵢ. Cada coeficiente sigue siendo menor que uno y mayor que 1/(1+ε). En particular max aᵢ/min aᵢ < 1+ε.

Para comprobarlo, denote por j_q el tiempo físico del destino y por tᵣ el de oᵣ. El exponente del origen r es

    kᵣ,ᑫ = ⌈qα⌉−j_q + tᵣ − (⌈qα⌉−⌈(q−r)α⌉).

El paréntesis sólo puede cambiar cuando la fase qα cruza 0 o la fase rα. Reduzca el intervalo común para evitar esos finitos puntos. Su valor queda fijado para cada r. Llame dᵣ al entero tᵣ menos ese valor y d al mínimo de los dᵣ elegidos. Basta tomar aᵣ=2^(dᵣ−d)oᵣ y K(q)=⌈qα⌉−j_q+d. Los aᵣ son distintos por sus partes impares. Para todo q suficientemente grande K(q) es positivo y tiende a infinito, por la fórmula de ganancia desde o₀ y el hecho de que y_q→∞. En cada paso de q la función K aumenta a lo sumo en una unidad, pues el techo aumenta a lo sumo en dos y j_q aumenta al menos en uno. Entre visitas consecutivas al intervalo común hay a lo sumo B salidas impares, de modo que los exponentes observados aumentan a lo sumo en B. Al cruzar por primera vez un umbral H suficientemente grande, el exponente cae en [H,H+B−1]. [Lema de los umbrales en Lean](LlegadasComunes.lean).

## El factor que podría aprovechar un argumento de multiplicidad

Pandas impone además **unicidad**: para los mismos impares elegidos, todos los éxitos comunes, aun fuera del intervalo construido, tienen la misma lista aᵣ tras quitar la potencia de dos que divide a todas las semillas. En efecto, dos semillas exitosas m,n satisfacen 16/19<m/n<19/16. Para sus dos partes impares fijadas, los candidatos sucesivos a la razón m/n difieren por un factor dos. En ese intervalo sólo cabe uno, pues (19/16)²<2. Comparando todos los orígenes con el primero queda fijada la lista normalizada entera. Este argumento vale también si se observa el siguiente impar o_q como destino. De y_q a o_q sólo hay divisiones. Incorporarlas al recorrido aumenta l y reduce k en la misma cantidad, mientras permanecen idénticos δₕ, cᵣ,ᑫ y el cociente destino/semilla. Para r fijo el nuevo k sigue tendiendo a infinito, ahora porque o_q→∞. La construcción simultánea y el argumento de escalas valen en esta convención también.

En ese **destino impar**, con K≥1 y al menos dos orígenes, los excesos positivos son Eᵢ=y−2ᴷaᵢ. Son impares. Todo divisor común g de los Eᵢ divide las diferencias 2ᴷ(aᵢ−a₁). Luego divide

    parte impar de mcd(|a₂−a₁|,…,|a_M−a₁|).

Es un entero positivo fijo, independiente del destino y de K. Se obtuvo una familia del tamaño solicitado dentro de la misma órbita, pero con los orígenes fijos la divisibilidad común de sus excesos queda limitada por las distancias entre ellos una vez quitada la escala. Si se usan las diferencias entre las propias semillas, todas se multiplican exactamente por 2ᴷ y su tamaño real crece en la misma proporción. Para trasladar aquí la idea de multiplicidad de Alpöge, el problema pendiente pasa a ser el control de esas distancias **al cambiar la lista de impares**. [Lemas de unicidad y divisibilidad en Lean](LlegadasComunes.lean) · [Preguntas iniciales sobre el mcd](MULTIPLICIDAD_EN_UNA_ORBITA.md).

## Alcance y antecedentes

Rozier y Terracol introducen las elevaciones por potencias de dos en su teorema 3.2. Weaver, teorema 4 y corolario 4.2, usa la corrección acumulada y la rotación para cuantificar fechas y tratar una fuente dada. El preprint 265 de Lean Assurance Lab obtiene muchos pares de visitantes por el árbol inverso de un punto fijo, con la misma fecha y grado de primera llegada al punto. Aquí elegimos partes impares que **se visitan unas a otras en orden** y contamos, en el reloj de un destino común, la intersección de sus condiciones. Esta prueba usa la suma de los correctores de la trayectoria y la rotación elemental. [Rozier–Terracol](https://doi.org/10.1016/j.disc.2026.115167) · [Weaver, §4](https://rstation.ai/problems/collatz/papers/231/v1) · [Lean Assurance Lab, planteamiento y C364](https://rstation.ai/problems/collatz/papers/265/v1).

Dos recorridos independientes, por semilla y por impar, reproducen los 593 ejemplos de la tabla 1 de Rozier–Terracol en el rectángulo semillas 3 a 4614 y plazos 1 a 92. De ellos, 455 tienen el largo elegido para su número de impares y terminan inmediatamente después de un impar. Hay 30 destinos. En 4616 coinciden 79 partes impares si se unen diferentes ramas. El máximo cuyas partes impares están en **una misma trayectoria** es cuatro, en el ejemplo inicial. Para calcular ese máximo basta recorrer la trayectoria del primero de los impares del grupo y contar los siguientes que también aporten una semilla. Lean comprueba las cuatro llegadas, las desigualdades de coeficientes y el orden de sus partes impares. La exhaustividad fuera del rectángulo corresponde a las fuentes citadas. [Censo por dos vías](cotejar_llegadas_comunes.py) · [Salidas y axiomas](evidencia_llegadas_comunes.txt).

El resultado ofrece una condición suficiente de exclusión de fugas: bastaría acotar, para cada trayectoria, el número máximo de orígenes distintos que pueden dar estas llegadas al mismo destino. Sigue pendiente una cota válida para todos los destinos de cada trayectoria. El [promedio de la multiplicidad](MEDIA_LLEGADAS_COMUNES.md) precisa qué implicaría incluso una cota media para una fuga de crecimiento cuadrático.
