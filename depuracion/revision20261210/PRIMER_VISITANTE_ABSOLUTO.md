# Vicuñas. El cuarto vecino alcanza el primer sitio visitado por cualquier menor

En las cinco familias de la tabla hay una proporción positiva de candidatos m cuyo primer sitio visitado por **algún entero positivo a<m** es exactamente Tᴶ(m). El cuarto vecino m−4 lo alcanza en J pasos. Ninguno de los tres vecinos más próximos visita ningún sitio hasta el primer descenso D, excluido. Otros menores pueden llegar al mismo sitio J. El reloj del visitante es ilimitado. Usamos el atajo T del laboratorio.

| Referencia n | Longitud t | Sector | Primera visita de cualquiera J | Descenso D | Fracción garantizada en la progresión |
|---:|---:|---:|---:|---:|---:|
| 375231 | 6 | 7 | 27 | 51 | 74,6886 % |
| 480495 | 4 | 7 | 38 | 40 | 73,4592 % |
| 501759 | 11 | 7 | 31 | 32 | 76,1954 % |
| 521343 | 7 | 3 | 20 | 21 | 76,2042 % |
| 523807 | 5 | 3 | 36 | 53 | 22,4617 % |

El denominador de cada fila son **todos los enteros positivos m≡n módulo 3·2ᴰ**, en densidad natural. Al reemplazar el tres por 3ᵛ, la fracción tiende a uno cuando v crece. Las propias referencias realizan el primer encuentro absoluto en la fecha de su fila. La exclusión de los tres vecinos con reloj arbitrario se obtiene en densidad mediante la [imagen pequeña](../revision20261209/RADIO_ANTES_DEL_DESCENSO.md#por-qué-basta-comparar-al-mismo-paso).

## Criterio para una referencia positiva cualquiera

Fíjense n≥1, un sitio j≥0 y K≥j. Sean b=Tʲ(n), s el número de salidas impares anteriores y P=3ˢ/2ʲ. Las semillas m≡n módulo 2ᴷ tienen Tʲ(m)=b+P(m−n). En la progresión m≡n módulo 2ᴷ3ᵛ, llámese pᵥ a la densidad de candidatos para los que existe a<m que alcanza ese sitio. Como una visita se propaga hacia delante, pᵥ es también la densidad que recibió alguna visita en los sitios 0,…,j. La existencia se obtiene limitando primero el reloj del alumno y retirando el límite con el [control de imágenes tardías](../revision20261209/VISITAS_SIN_TOPE.md).

Considérense los recorridos **enteros positivos** desde un origen a₀ hasta b. Para un recorrido con i pasos y u impares escríbase G=3ᵘ/2ⁱ. Una palabra testigo cumple G>P, o bien G=P y a₀<n.

* Si hay palabra testigo, pᵥ=1 desde algún v finito.
* Si no hay palabra testigo, Σᵥ₌₁^∞ pᵥ<∞. En particular pᵥ→0. Para v≥1 se tiene pᵥ≤J_(v+s)(b)/P², con la suma Jᵣ de ganancias cuadradas en la raíz b descrita abajo.

Una palabra testigo debe empezar en a₀≤⌊b/P⌋ porque Ga₀≤b. Es un límite finito de orígenes posibles. Comprobar que una órbita concreta termina de visitar b puede requerir certificar su continuación. En un ciclo positivo la pendiente de cada vuelta completa es menor que uno, por la identidad afín con término aditivo positivo.

**Transporte de una palabra.** Una palabra inversa con u impares es legal en un único resto de la llegada módulo 3ᵘ. Si v+s≥u y la palabra llega a b desde a₀, en la progresión prescrita llega a Tʲ(m) desde a=a₀+(P/G)(m−n). Los recorridos son enteros positivos para m grande. Así G>P fuerza a<m para todos los m suficientemente grandes de la progresión. A pendientes iguales, a−m=a₀−n. Recíprocamente una palabra legal en Tʲ(m) con u≤v+s es legal desde b. La inversión en una raíz positiva, duplicando o tomando el padre impar cuando corresponde, da siempre preimágenes positivas. En ausencia de testigo, cada una de estas palabras falla en densidad. A reloj fijo su unión es finita.

**Cola con más impares.** Póngase r=v+s. Se pueden quitar las divisiones iniciales del alumno hasta que salga de un impar, conservando un alumno menor. Una llegada sin impares queda ya en la parte de palabras cortas. Se recorren en sentido inverso los primeros r tramos que terminan en un padre impar, cada uno de la forma (2ᵉx−1)/3, e≥1. Son legales también desde b. Sea G₀ la ganancia de esos r tramos. Al terminar, la diferencia entre la preimagen real y la de b es 2^(Σe)·(Tʲ(m)−b)/3ʳ. Es una potencia de dos por el parámetro libre (m−n)/(2ᴷ3ᵛ). Por tanto todos los dígitos ternarios del nuevo sitio son uniformes dentro de esta progresión.

Una llegada con más de r impares necesita ganancia total estrictamente mayor que P en densidad. Una igualdad exigiría u=s, i=j. Cuando G₀<P, la unión de ganancias futuras superiores a P/G₀ tiene medida a lo sumo G₀²/P² por la [cota cuadrática del primer cruce](../revision20261209/ANTEPASADOS_POR_FACTOR.md). Si G₀≥P la misma cota es automática. Sumando sobre los prefijos de r tramos legales desde b resulta Jᵣ(b)/P². La cota es uniforme en el reloj finito y al pasar a las visitas sin tope. Para toda raíz entera positiva b la [serie ΣᵣJᵣ(b) converge](../revision20261209/VISITAS_POR_VALORACION.md#cualquier-tramo-inicial-fijo-de-pasos-impares). Esto prueba la segunda alternativa sin suponer que todas las órbitas positivas llegan a uno.

## Cómo se certificaron los cinco primeros encuentros

A fecha J hay una palabra testigo con a₀=n−4, i=J y u=Sⱼ(n). En los sitios hasta J−1 no hay palabra testigo. Se contrastó por enteros para cada origen hasta el mayor ⌊Tᵏ(n)·2ᵏ/3^Sₖ(n)⌋ en 0≤k≤J. Al tomar el primer sitio del prefijo que alcanza ese origen, el cociente entre las dos ganancias se conserva a lo largo del sufijo común. Se comprobó en cada referencia que los sitios son distintos y que la órbita posterior llega al ciclo de uno sin volver a ellos. El censo da además el primer encuentro físico de cualquier menor en la propia referencia, comparando sólo a₀<n. Para trasladarlo a una progresión se usa la comparación de pendientes. El [cotejo de los cinco recorridos y de todos los orígenes](cotejar_referencia_positiva.py) también verifica el primer cruce de pendiente en D.

Para obtener los porcentajes basta estimar una única raíz, b=T^(J−1)(n), puesto que allí se acumulan todas las visitas anteriores. En la tabla se usa v=1. La ganancia cuadrada de un tramo con exponente e es 9/4ᵉ. Ningún tramo sale de una raíz divisible por tres. Para los otros dos restos los exponentes posibles son e=e₀+2h, h≥0, con e₀=1 si la raíz es 2 módulo 3 y e₀=2 si es 1. La suma de pesos de un nivel es a lo sumo 12/5, luego Jᵣ≤(12/5)ʳ para toda raíz. Se presupuesta Σh≤9. En cada nodo se expanden todas las ramas hasta agotar ese saldo. Para los h que ya lo superan se suma la cola geométrica de razón 1/16 y se multiplica por (12/5) elevado al número de tramos que faltan. Así se obtiene un mayorante racional U del peso total, incluida la parte fuera del presupuesto. Las cifras son (1−U/P²) redondeado hacia abajo a partes por millón. Un [segundo recuento](cotejar_peso_inverso.py) enumera las duplicaciones individuales, usa las raíces enteras completas y agrupa los términos por longitud física. Los dos racionales coinciden en cada fila.

[Lean](VicunasReferenciaPositiva.lean) comprueba el límite del origen, el transporte de la desigualdad y las cinco igualdades de valor y peso del cuarto. Estas últimas se calcularon en el núcleo sin axiomas. El control del reloj ilimitado, la suma en una raíz y el paso a densidad tienen prueba escrita. [Resultados reproducibles](evidencia_referencia_positiva.txt). Queda abierta una familia con longitudes t sin cota donde se prescriba la primera visita de cualquier menor, además de la [primera visita del cuarto](EXCLUSION_DEL_TRIO.md).

La [comparación con las dos familias de Weaver](CUARTO_PROTEGIDO_HASTA_EL_DESCENSO.md) da fechas absolutas 34+20k sin cota a longitud inicial t=8 fija (k≥1) y cubre t=10 para k=0. La separación firmada permite prescribir el descenso manteniendo fuera al trío.
