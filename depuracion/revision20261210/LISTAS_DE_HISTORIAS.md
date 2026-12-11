# Vicuñas. Presupuesto para reconstruir una historia inversa

Observe sólo Yᵣ, la raíz módulo 3ʳ después de r separaciones geométricas de parámetro p. Se permite entregar una lista de M≥1 historias completas de r separaciones por residuo. Denote por sᵣ(p,M) la máxima probabilidad de incluir la verdadera. La regla óptima toma las M de menor fecha total y desempata lexicográficamente. Un antecedente de la minimización a profundidad acelerada fija es el estudio de los mínimos de división de [Mahler](https://rstation.ai/problems/collatz/papers/148/v1). Aquí se mide el acierto en una ley de historias dada.

Sea q=1−p y h(p)=−ln p−(q/p)ln q. Para ln Mᵣ/r→d≥0, defina b por h(b)=ln3+d. La función h decrece desde infinito a cero y b es único. Entonces

    lim (1/r)ln sᵣ(p,Mᵣ) = −D(Geom(b) || Geom(p))      si p<b,
                              0                          si p≥b.

Aquí D(Geom(b)||Geom(p))=ln(b/p)+(1/b−1)ln[(1−b)/(1−p)]. Si d>(h(p)−ln3)₊ la probabilidad tiende a uno. En particular, en el modelo justo p=1/2 el tamaño crítico de lista tiene base 4/3 por impar. Para M=1, en el parámetro crítico p₀ (h(p₀)=ln3) el acierto tiende a cero aunque su raíz r-ésima tienda a uno y la raíz ternaria completa determine la historia. La cota obtenida para ese acierto es O(ln(2+r)/√r). Para p>ln2/ln3 el acierto de una sola historia tiene límite estrictamente positivo.

## Demostración de las tasas

Escriba Dᵣ=−ln P(Wᵣ|Yᵣ) para la sorpresa posterior de la historia verdadera e Iᵣ=−ln P(Wᵣ) para la sorpresa de la palabra sin observar el residuo. La [identidad de entropía condicional](DECODIFICACION_TERNARIA.md) y el teorema C de Leen dan E Dᵣ/r→(h(p)−ln3)₊. También Dᵣ/r converge a esa misma constante en media absoluta. En efecto Iᵣ/r→h(p) en media absoluta por las separaciones independientes. En como máximo 3ʳ residuos, la probabilidad de que el observado tenga masa <exp[−r(ln3+ε)] es ≤exp(−εr). Como Dᵣ=Iᵣ+ln P(Yᵣ), se controlan así las desviaciones inferiores respecto a (h(p)−ln3)₊. Se tiene 0≤Dᵣ≤Iᵣ y las Iᵣ/r son uniformemente integrables. La convergencia de las medias controla también las desviaciones superiores. [Leen](https://doi.org/10.5281/zenodo.23268832).

Para la cota inferior pruebe una lista aleatoria muestreando M veces, con reemplazo, desde la distribución condicional bajo otro parámetro β. Si una palabra tiene masa posterior R en esa ley, su probabilidad de inclusión es ≥(1−exp(−1))min(1,MR). La regla óptima mejora la esperanza de ese procedimiento. Cambie de medida de p a β en el promedio y aplique Jensen al logaritmo. Se deduce

    ln sᵣ(p,M) ≥ ln(1−exp(−1)) − r D(Geom(β)||Geom(p))
                                      − E_β[(Dᵣ−ln M)₊].

Para p<b use β=b y para p≥b use β=p. Al dividir por r el último término tiende a cero en ambos casos. Si d>(h(p)−ln3)₊, con la ley p las historias de masa condicional ≥1/M contienen a la verdadera con probabilidad tendiente a uno. Todas caben en una lista de tamaño M.

Por arriba considere p<b. Todas las historias con tᵣ≤r/b tienen masa conjunta ≤exp[−rD(Geom(b)||Geom(p))] por Chernoff, o directamente por cambio de medida porque el cociente de p respecto de b crece con t. Para el resto, la masa de cada palabra es ≤pʳq^(r/b−r), y se pueden escoger a lo sumo 3ʳM palabras. Como h(b)=ln3+d, su contribución tiene la misma cota exponencial, salvo exp(o(r)). Para p≥b basta la cota uno. El exponente es por separación impar, no por paso del atajo.

## Una sola historia en el punto crítico

Fije M=1, elija el menor t y en caso de empate la palabra lexicográficamente menor. Si una palabra es seleccionada, lo es también cualquier sufijo suyo para el residuo correspondiente: sustituir un sufijo por uno de fecha menor, o por uno anterior en un empate, conserva la clase de llegada de la palabra entera y mejora la elección. En una sucesión independiente que crece por la izquierda, los sucesos Eᵣ de acertar toda la palabra están anidados. Así sᵣ(p,1) decrece. Para p>ln2/ln3 la cota positiva de la [decodificación finita](DECODIFICACION_TERNARIA.md#cuántos-dígitos-hacen-falta-para-decidir) asegura límite positivo.

Para p=p₀ y la palabra terminal de longitud k, ponga Sₖ=Iₖ−k ln3. Es un paseo centrado de varianza positiva y con incrementos que son una constante más un múltiplo positivo de una geométrica. A cada k la selección conserva como máximo 3ᵏ palabras; por tanto P(Eₖ,Sₖ>x)≤exp(−x). El anidamiento implica

    P(Eᵣ) ≤ P(maxₖ≤ᵣ Sₖ≤x) + r exp(−x).

Para x≥0 sea T el primer cruce estricto de x. Por falta de memoria geométrica, la media del sobrepaso S_T−x condicionada al pasado y al cruce en ese paso es ≤C, uniforme en x. Si incluso el menor incremento supera la distancia hasta la barrera, basta la misma cota aumentando C. Por parada acotada, E[(x−Sᵣ)1_{T>r}]≤x+C. Tanto T>r como Sᵣ<−√r son sucesos decrecientes en incrementos independientes, de modo que su intersección tiene probabilidad ≥P(T>r)P(Sᵣ<−√r). Es la desigualdad de asociación para productos, obtenida en una coordenada comparando dos copias y por inducción en el número de coordenadas. El último factor está separado de cero para r grande por el límite central. De aquí P(T>r)≤C'(x+1)/√r. Elija x=2 ln(2+r) para obtener la cota anunciada. La fórmula exponencial ya prueba la raíz r-ésima uno. Sigue pendiente el orden inferior en el punto crítico y si el acierto de una sola historia tiene límite positivo en todo p₀<p≤ln2/ln3.

## Ventana normal cuando la ley de raíces es absolutamente continua

Si la ley de Y tiene densidad f respecto de Haar, las densidades de cilindro fᵣ(Y)=3ʳ P(Yᵣ) convergen a f(Y) casi seguramente, con 0<f(Y)<∞ en la ley de la raíz. Se sigue por convergencia de las esperanzas condicionales de f bajo Haar. Así Dᵣ=Iᵣ−r ln3+O(1) casi seguramente. Para h(p)>ln3, si

    ln Mᵣ = r(h(p)−ln3) + z |ln q|√(rq)/p + o(√r),

entonces sᵣ(p,Mᵣ)→Φ(z). En efecto, para a>0 se tiene P(Dᵣ≤ln Mᵣ)≤sᵣ≤P(Dᵣ≤ln Mᵣ+a)+exp(−a). La parte restante de cualquier lista pesa a lo sumo Mᵣ exp(−ln Mᵣ−a) en cada clase. Tome a=r^(1/4) y aplique el límite central a Iᵣ. Para p=1/2 esto da centro r ln(4/3) y desviación (ln2)√(2r) del logaritmo de la lista. Leen acredita la hipótesis de densidad para p=1/4 y para cada p del intervalo [1/2,0,550024]. [Teoremas A y B](https://doi.org/10.5281/zenodo.23268832).

[Cotejo exacto de listas por fechas y por separación inicial](cotejar_listas_historias.py) · [Evidencia](evidencia_listas_historias.txt).
