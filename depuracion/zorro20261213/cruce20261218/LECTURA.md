# Dos porcentajes y dos pruebas

**Qué explica el cruce.** En cada padre \(r+589824t\), incluso en cada subprogresión fija de ese padre, la proporción límite que visita \([1,2^{565})\) supera el 99,901 % por el teorema de Rahil Banthia. El mismo límite vale en las clases ya cerradas. El dato no identifica un solo resto en el que *todos* los parámetros tengan socio menor. Sí permite acotar la masa de clases de reunión en las que buscar un posible mínimo. Esa es la relación con Ratón.

La lectura parte del artículo `merging_smaller.tex` de Ratón, de las pruebas de este laboratorio en `3edc7e3` y de las fuentes de [Banthia en la revisión comprobada](https://github.com/anotb/collatz-density-local/tree/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent). Las rutas externas de abajo son relativas a `Level/Descent` salvo donde se indique otra raíz. Las afirmaciones citadas por número son las de la base anterior a este cruce.

## Qué mide el 98,84711 %

Para \(n>0\), el mapa clásico \(C\) divide el par por dos y lleva al impar a \(3n+1\). El atajo \(T\) incorpora en la rama impar la división inmediata por dos. Se continúa después de 1. Pongo \(J_j(x)=\sum_{0\le i<j}(T^i x\bmod 2)\). Entonces \(T^j x=C^{j+J_j(x)}x\). Se permite \(i=0\) o \(j=0\) en \(n\sim m\), que significa que \(C^i n=C^j m\) para algún par de índices. Los dos índices son libres. Véanse [Contraofensiva](../../raton20261212/Contraofensiva.lean), [QuinceMenos](../QuinceMenos.lean) y [Masas](../victus2_20261218/lean/Masas.lean).

1. Si cada \(n\ge2\) tiene \(0<m<n\) con \(n\sim m\), la inducción fuerte y la transitividad lo llevan a la clase de 1. El recíproco toma \(m=1\). La inducción usa el orden de los orígenes, aunque el punto común esté muy por encima de ambos. Es la ley de Omar.
2. Para los pares se toma \(n/2\). Para \(4q+1>1\) se toma \(3q+1\) después de tres pasos clásicos. Para \(n\equiv2\bmod3\) sirve el antepasado \((2n-1)/3\). La unión deja \(3,7\bmod12\), seis raíces \(3,7,15,19,27,31\bmod36\).
3. Se escribe \(n=Mt+r\), \(M=9\cdot2^a\), \(a\ge2\). Para \(j\le a\), \(T^j n=3^{J_j(r)}(M/2^j)t+T^j r\). El [buscador](../../raton20261212/contraofensiva.py) explora bajadas y antepasados de sitios de la órbita. Desde una forma \(y\), usa \(D(y)=2y\) e \(I(y)=(2y-1)/3\) cuando el coeficiente es múltiplo de 3 y la constante es 2 módulo 3. El límite de tres duplicaciones pertenece a la búsqueda. El certificado solo necesita las dos formas clásicas finales iguales y un socio \(\alpha t+\beta\) con \(0\le\alpha\le M,\ 1\le\beta<r\). Por ejemplo en \(36t+31\) funciona \(D,I,I\) en ese orden y da \(32t+27\).
4. Si no encuentra testigo, parte el parámetro en par e impar. Cada hoja a nivel \(a\) pesa \(2^{16-a}\) restos finales. La comprobación exterior [lee directamente las seis expresiones Lean](control/leer_arboles.py), reproduce los dos caminos sobre coeficientes y constantes, verifica paridad fija en cada paso y despliega los restos sin solapamiento. Deja [este desglose por profundidad](evidencia/arboles.csv).

| Certificación | Hojas | Restos entre 589824 |
| --- | ---: | ---: |
| Criba inicial | | 491520 |
| Bajada del origen al socio | 1695 | 57895 |
| Dos visitas posteriores | 600 | 17210 |
| Antepasado directo del origen | 1 | 16384 |
| Pendientes en la primera lista | 6815 | 6815 |

Hay 9111 hojas. Las tres filas de testigos, más la criba inicial, certifican \(583009/589824\). Las 6815 hojas pendientes representan 1363 residuos binarios con las cinco cifras \(0,1,3,6,7\bmod9\). En particular, «pendiente» significa que falta una regla universal. La propia base \(r\) ya llega a 1 por [BasesPadres.intervalo](../BasesPadres.lean), afirmación 2792.

**Dónde cambió el cuantificador.** [TresCimas](../TresCimas.lean) deja que el reloj dependa de \(t\). En las tres filas \(39423,52223,59135\bmod65536\), los dos socios menores se preparan de manera que, al sumar 1 a los tres sitios, se obtiene \(a,3a,9a\) con el origen en el centro. Si \(a=2^s q\) con \(q\) impar, tras \(s\) pasos las tres cantidades aumentadas son \(u,3u,9u\) con \(u=3^s q\). Uno de \(u,3u\) vale 3 módulo 4. En dos pasos más se reúne la pareja correspondiente. El índice \(s\) puede crecer sin cota. Las [tres filas](../QUINCE_MENOS.md) quitan 15 restos y dan \(583024/589824\). Esto explica las afirmaciones 983 a 985. El control compara los 6800 restantes, uno por uno, con [la lista de trabajo](../padres_tres_20261215.txt).

El artículo ya explica una barrera del buscador. En los imitadores de \(-1\bmod2^a\), hasta \(a\) pasos impares, si se retroceden \(i\) ramas impares y \(d\) pares desde la fecha \(j\), la comparación de pendientes exige \(2^{d+e}\le3^e\) con \(e=i-j\le2\) por el módulo ternario. Sin duplicación se rehace el camino hasta el origen, salvo que admita un antepasado impar. Con duplicación queda \(d=1,e=2\), que exige la cifra 4 módulo 9. Las cinco cifras restantes resisten ese formato. Esto limita el método, no las órbitas individuales.

## Qué mide el 99,901 %

Para cada \(R\) fijo se estudia \(E_R(x)\), existencia de \(j\ge0\) con \(0<C^j x<2^R\). En `Thresholds/Fraction.lean`, `Fraction R v` pide un único \(p>v\) y para cada \(u>0,\ 0\le r<u\)

\[
 \lim_{N\to\infty} N^{-1}\#\{0\le i<N:E_R(ui+r)\}=p .
\]

El 0 posible en la muestra aporta como máximo un término. El módulo se fija antes del límite. El enunciado no da un plazo de visita ni permite escoger \(u=u(N)\). Un padre particular se obtiene con \(u=589824\), incluidos los que son 0 módulo 3. La afirmación 2803 ya lo había hecho para \(r=212383\).

El [resumen del autor](https://github.com/anotb/collatz-density/blob/04becabe43f7eaf08afd8ba1282729d8c5543a1b/README.md) también enumera \(R=553,406,379\). La revisión `061782b` distingue una prueba Lean todavía sin publicar para 553, una estimación analítica para 406 y otra condicionada para 379. No atribuyo esas tres filas al código comprobado. El resultado de llegada a 1, el de primera entrada y el de visita a una altura tienen predicados distintos. En particular `Thresholds/Audit.lean` usa una cota adicional de peso en `sufficient_weight`.

### De los bits a las progresiones

* Se toma una etiqueta \(F\) estable por \(T\) para \(x\ge2^{640}\). El complemento de \(E_R\) sirve si \(R\le640\). `Density/Ordinary.lean` trata el paso clásico intermedio. Los argumentos de paridad usan el atajo.
* Se leen simultáneamente los bits bajos de \(x,x+1\). Un estado \((h,z)\) representa \(z+3^h c\) al quedar por leer \(c\). Al leer \(b\in\{0,1\}\), se transforma en \((h+(y\bmod2),T(y))\), donde en la primera coordenada se suma la paridad de \(y=z+3^h b\) a \(h\). Cuando coinciden los dos estados, coinciden para todo el resto común. `Coupling/FairTail.lean` controla la fracción que sigue separada tras \(M^2\) bits por \(2^{5200}(1+\text{diferencia de niveles}+\text{tamaño})/M\). Usa una función de la diferencia con curvatura negativa, un coste de espera cuando las paridades coinciden y oportunidades de reunión a nivel igual. El factor enorme deja intacto el límite.
* En `Density/Adjacent.lean` se apartan los bloques con \(c<2^{640}\). En los demás \(F\) se preserva hasta leer los bits. Dado \(\varepsilon>0\) se fija primero \(M\), después se deja crecer la muestra. Así el número de cambios \(F(x)\ne F(x+1)\) es \(o(N)\). Una suma por partes frente a cualquier peso periódico de media cero da error \(o(N)\). Esto iguala las proporciones de progresiones fijas si existe el límite global.
* La estabilidad en las ramas \(2x\) y \(2x+1\), junto con esa comparación de progresiones, permite cambiar la escala por 2 o por 3 con error \(o(1)\) en los promedios. Se aproximan cocientes entre 1 y 6 por potencias de un cociente de dilataciones próximo a 1. `Density/Uniform.lean` y `Limit.lean` extienden el límite sobre una sucesión geométrica a todo \(N\). Aún hace falta demostrar la existencia de ese primer límite.

### Del balance ternario a una densidad

Esta parte explica por qué el recuento finito de palabras puede llegar a acotar una densidad natural. Es también la parte que más premisas utiliza.

Para cada precisión \(k\), \(\rho_k\) es el peso de referencia en los residuos módulo \(3^k\), de media 1. Representa la ley de traslaciones afines tras \(k\) impares con esperas geométricas. `Density/Law.lean` establece

\[
 \rho_{k+1}(x)=\tfrac12\rho_{k+1}(2x)+
 [x\equiv2\bmod3]\tfrac32\rho_k((2x-1)/3).
\]

Son los mismos antepasados \(D,I\) de Ratón. El factor \(1/x\) en el peso \(w_k(x)=[F(x)]\rho_k(x)/x\) transforma la rama par exactamente. La rama impar desde \(y\) pierde \(w_k(y)/(3y+1)\). Sean \(H_k[a,b)\) la suma de los pesos y

\[
 N(a,k)=H_k^{\rm par}[3a,6a)-H_k^{\rm impar}[2a,3a).
\]

Al triplicar \(a\) y subir un trit, `Density/Flux.balance` da

\[
 N(3a,k+1)-N(a,k)
 =H_{k+1}[3a,6a)-H_k[3a,6a)
  +\sum_{2a\le y<6a,\ y\ {\rm impar}}\frac{w_k(y)}{3y+1}.
\]

En una suma de precisiones consecutivas se cancelan los términos interiores. Se toman \(a_t=1024\cdot3^{116999+t}\) y seis bandas de 5000 precisiones desde \(87000+t\) hasta \(117000+t\) sin incluir el extremo derecho. La divisibilidad de las escalas permite usar periodos completos para controlar las sumas. Una sola banda ya tiene error sumable. La reserva \(47000/(m+t+4999)+10000/a_t\) de `Density/Climb` controla el cambio futuro de la banda inicial en \(m\).

**Por qué se puede mover la precisión.** A \(k\) fijo, cada paridad con peso \(\rho_k\) tiene media \(1/2\) en el periodo \(2\cdot3^k\). Se obtiene \(N(a,k)-\kappa\,\operatorname{prom}_a F\to0\) con \(\kappa=\log 2-\tfrac12\log 3\), logaritmos naturales. Para pasar a \(k=m+t\), `Density/Trim` controla el cambio desde un \(k_0\ge92000\) fijo por \(376000/k_0\) en las escalas permitidas. Se hace grande \(k_0\) antes de enviar \(t\) al infinito. Una banda converge a \(5000\kappa\) por la densidad en las potencias. Así se obtiene primero la existencia y luego con las dilataciones la densidad natural (`Density/Powers`, `Limit`).

**De dónde sale la reserva.** La ley ternaria a dos precisiones \(m<n\) se compara con las proyecciones de un flujo binario de \(4n\) bits. Cuando hay al menos \(n\) unos, los bits posteriores al último requerido dejan de influir en la proyección. Las dos pérdidas cuestan en conjunto \(128/n^2\) (`Density/Projection`).

* Se corta la palabra tras \(H\) bits con \(3^n\le 2^H\). Se retienen conteos \(d\) próximos a \(H/2\), de radio \(\lceil\sqrt{2n\log n}\rceil\), y prefijos cuyo multiplicador cumple la barrera \(n^2\). La masa perdida es \(\le3/n^2\). Para \(n\ge92000\), \(0<n-m\le5000\), queda \(m+1-d\ge0,135n\) (`Density/Retain`).
* A conteo y residuo fijos, los numeradores distintos de los desplazamientos afines dan cocientes enteros distintos al dividir por \(3^n\). La suma de \(a\) cocientes no negativos distintos es como mínimo \(a(a-1)/2\). El segundo momento total de los prefijos se acota usando la media del desplazamiento con la barrera anterior, hasta \(9\log n\) (`Level/Five/HeadCollisionPack`, `HeadCollision`).
* Para una frecuencia primitiva de conductor \(3^s\), se suman palabras de \(s\) esperas con peso \(2^{-\text{suma de esperas}}\), carácter del desplazamiento y una marca compleja de módulo a lo sumo 1 sobre esa suma. La marca permite truncar por fecha. `Level/Five/PrefixCrestReduce` toma un primer fallo de la cota ponderada en una frecuencia centrada. Los saltos cortos y largos se excluyen por separado. En los intervalos 550 a 1000 y 1000 a 6000 se verifican los costes de los cortes 320 y 440. La función de comparación crece con razones \(41/40\) y \(158/157\) hasta 205 y 1158, luego como \(s^{5/2}\). Resulta el cuadrado \(\le10^{-10}(1000/s)^5\) para \(s\ge1158\) (`PrefixCrestFinal`).
* Al separar prefijo y continuación se usa \(s\ge m+1-d\). Cauchy y la ortogonalidad de caracteres acotan el cuadrado medio por el segundo momento anterior multiplicado por \(10^{-10}\sum_d(1000/(m+1-d))^5\). `Density/Energy` lo acota por \((93000/n^2)^2\). En `Thresholds/JointBand` se suman **cuadrados** de bandas disjuntas y se añaden las pérdidas absolutas. Si \(n_i=87000+t+5000i\), \(1\le i\le6\), la distancia entre extremos queda bajo \(39200\sum_i n_i^{-2}\). Para una etiqueta indicadora solo se cobra la mitad, por igualdad de medias.
* `Thresholds/JointLedger` acota entonces el aumento total en el paso \(t\) por \(19600\sum_i n_i^{-2}+30000/a_t\). La caída de \(\sum_i19600/(n_i-1)+45000/a_t\) lo cubre y su valor inicial no supera 1,133. Esta mejora usa la suma de seis bandas. La existencia previa del límite no depende de ella.

### De la escala inicial al último mínimo

Falta acotar la suma en \(t=0\). Se usa \(\operatorname{harm}(S)=\sum_{x\in S}1/x\). `BandCost F A` dice que el peso de **cualquier** conjunto finito de impares con \(F(x)\) en \([2^{218000},2^{238000})\) no supera \(A\).

1. Se marca el lado alto del corte \(3a_0\). La diferencia entre la marca antes y después de aplicar \(T\) da los dos intervalos con signo de \(N\). Se tira de la recurrencia de \(\rho\) hacia atrás. La rama impar consume una unidad de precisión y la par la conserva. Al sumar sobre precisiones las aportaciones se cancelan hasta llegar a \(\rho_0=1\) en orígenes impares (`Density/Split` y `Sum`).
2. En un camino, \(g_j=3^{J_j}/2^j\) y \(g_j/T^j x\) es decreciente en sentido amplio. Las diferencias de la marca se suman con ese descuento. Un origen aporta como máximo \(1/x\) aunque cruce muchas veces. Para que aporte positivamente debe estar alto en alguna fecha con 87000 impares y bajo en otra con a lo sumo 117000 impares antes del horizonte auxiliar (`Cross` y `Paths`).
3. La suma se corta a 2340000 pasos. Por la permutación de prefijos de paridad, el momento residual por celda sumada sobre orígenes está acotado por \(4\cdot6^{117000}(3/4)^t\). La suma residual cuesta a lo sumo 0,001. Los dos extremos exteriores al intervalo fuente cuestan juntos a lo sumo 0,063, por momentos binarios inclinados con \(r=127/125,\ u=(r+r^{-1})/2\) (`Ranks`, `Budget`). Por tanto `starting_net` da \(A+0,064\).
4. Se concluye \(30000\kappa\,p_F\le A+1,197\), donde \(p_F\) es la densidad de la etiqueta. Con \(F=\neg E_R\) y \(\kappa>0,14384\) basta verificar \(A+1,197<4315,2(1-v)\) para obtener `Fraction R v`.

Para hallar \(A\) se fija un origen impar del intervalo fuente que nunca visita la región baja. En cada inclinación \(p/q\le27/43\) se toma la última fecha \(t\) de mínimo de \(qJ_i-pi\). Todos los sufijos que terminan allí tienen incremento no positivo (`Low`). Todos los prefijos futuros no vacíos tienen incremento **estrictamente positivo** (`Steep`). El mínimo existe porque \(3^{200}\le2^{317}\), el error aditivo en el sitio de mínimo es a lo sumo 47 y \(200q-317p>0\). Para una órbita sobre 128 esto acota las fechas de récord, por `Density/Time` y `Last`. Es un mínimo de una suma de paridades, distinto del menor entero en una clase de reunión.

* Se cobran aparte los récords de pendientes \(8/15,3/5,8/13\) que aún están por encima o en \(2^{21000},2^{2100},2^{1100}\) respectivamente. También los fallos de \(|2J_j-j|\le h\) para prefijos hasta el rango \(m=\lfloor\log_2 x\rfloor\), cuando \(h^2\ge92m\). El peso de los sitios marcados no excede \(10^{-14}\), el de los orígenes que los producen a las fechas controladas no excede 0,011 (`Thresholds/Flag`).
* Para el resto, los mínimos van ordenados por pendiente. El de \(27/43\) ocurre antes de 2230000. Su sitio \(z\) es impar por el primer paso futuro, unidad módulo 3 por provenir de un impar inicial y fecha positiva, y \(2^R\le z<2^{1101}\). Para \(k=J_t\) se tiene \(g=3^k/2^t\le1\) y \(gx\le z\le gx+47\).
* `CalendarSchedule` verifica dos listas de rangos y errores. En un sentido usa el primer mínimo después de un bloque entero, en el otro pasa por el último mínimo de pendiente \(8/13\). Con \(m=\lfloor\log_2z\rfloor\) resultan \(t\le2k+33589+\max(622-m,0)\) y \(328(2k)+17600m\le328t+38965186\). La desviación \(e=2k+53300-t\) tiene a lo sumo
  \(W_R=33590+\max(622-R,0)+\lfloor(38965186-17600R)/328\rfloor\)
  valores. Fijados \(z,e\) quedan a lo sumo 48200 valores de \(k\) por el ancho de la fuente y \(2^{53300}g=2^e(3/4)^k\). Así quedan fijados también los tiempos (`Span` y `Calendar`).

### Del sitio a la cifra publicada

Aquí \(p=27,\ q=43\) en las pendientes. Sea \(P_b(n)\) la fracción de las \(2^n\) palabras para las que \(b+43J_i>27i\) en **cada** \(1\le i\le n\). La fracción es exacta en un periodo de residuos de \(T\). La independencia se usa en esos bits libres, jamás en la trayectoria elegida por no haber bajado.

1. La identidad centrada de `Density/Cut` es \(4z+2=g(4x+2)+\sum_{j<t}g_j(T^{t-j}x)\). Cada ganancia de sufijo está acotada por \(B(j)=3^{\lfloor27j/43\rfloor}/2^j\). La versión desplazada \((32/243)B(j+5)\) suma a lo sumo 24,34. Basta añadir \(8/9\) de la ganancia cuando el déficit \(27j-43J_j\) es menor que 80.
2. Esos recargos se atribuyen a los sitios anteriores \(y=T^{t-j}x\) incluyendo \(j=0\). Cumplen \(y\ge z\), \(3\nmid y\) y todos los prefijos con margen 80. El último mínimo es único. Un \(y\) no se atribuye a dos \(z\) distintos. La separación entre orígenes impares y \(gx\ge z-47\) llevan al precio local \(2,8/z+0,112\operatorname{harm}(\text{near}(z))\) para \(z,t,k\) fijos (`Thresholds/Affine` y `AffineNear`).
3. En el intervalo \([2^{n+4},2^{n+5})\), fijados los \(n\) bits bajos, quedan cocientes 16 a 31. La condición ternaria excluye una clase módulo 3. La suma de los recíprocos de los cocientes restantes no supera 0,494. Se obtiene \(0,494P_b(n)\) para el peso de esa octava. `AffineAllowance` compara \(P_{80}(n)\le19,5P_0(n)\) mediante una función comprobada en los 80 estados bajos. Al sumar por separado los centros y los sitios imputados, \(2,8+0,112\cdot19,5=4,984\le5\).
4. Bajo la pendiente estricta se mantienen los caminos vivos de altura \(h=43J_n-27n\) y capital \(h+27\). Una rama suma 16 y la otra resta 27. Se descartan las alturas no positivas. Si \(S_n\) suma el capital de la fila viva, \(S_{n+1}+11\cdot2^nP_0(n)\le2S_n\). Por telescopado \(\sum_{m\ge n}P_0(m)\le 2S_n/(11\cdot2^n)\). Esta cota es `price`. El núcleo de Lean calcula \(S_n\) empaquetando el polinomio de conteos en una base \(C+1\) y leyendo su valor y derivada en 1 módulo \(C^2\). Basta \(C>(n+1)2^n\). Véanse `Density/Stock`, `Pack` y `Read`.

Con \(n=R-4\), `Thresholds/Bounds.ceiling` comprueba

\[
 1,208 + W_R\cdot48200\cdot5\cdot0,494\cdot
 \frac{2S_{R-4}}{11\cdot2^{R-4}} < 4315,2(1-v).
\]

Para \(R=565\), \(W_R=122126\) y `stock_565` da \(2S_{561}/(11\cdot2^{561})\le2107033/10^{16}\). Se admite \(v=99901/100000\). El [control independiente anterior](../victus2_20261218/evidencia/cotas.txt) da 99,9010117923 % usando el capital exacto y 99,8983217548 % para 564. Esta transición procede del coste certificado. Nada en esa aritmética fija una discontinuidad de la dinámica.

## Qué se puede trasladar a la fase 3

| Objeto | En el laboratorio | En Banthia | Consecuencia |
| --- | --- | --- | --- |
| Ramas inversas | \(D,I\) dan un socio | Dan la recurrencia de \(\rho\) | La validez aritmética es la misma. Para la inducción hay que comparar el socio con el origen. |
| Palabra binaria | Árbol de familias con coeficiente \(9\cdot2^a\) | Dos hijos equiponderados de cada prefijo | El coeficiente impar restante permuta los hijos. La recurrencia de conteo se conserva. |
| Calendario | Dos índices de reunión libres y posiblemente variables | Tiempo del mínimo inclinado y número de impares | La reducción a una lista de mínimos de clase exige un puente de reunión. |
| Peso | Una hoja aporta \(2^{16-a}\) restos | Un sitio aporta \(1/x\) y se controla una densidad | Los porcentajes no se suman ni se multiplican. |
| Excepción | Un parámetro sin socio menor deja el padre abierto | Una clase completa tiene densidad estrictamente positiva por `meet_above` | Se debe medir la saturación por reunión de los mínimos sin socio. |

La [prueba de Victus2](../victus2_20261218/lean/Masas.lean) ya distinguía la densidad nula de primeros índices y la masa positiva que induce **un solo** mínimo nuevo. Para un conjunto saturado de clases de reunión, la cota de visitas se puede aplicar al complemento si toda llegada bajo el umbral lo excluye. Si se tiene una implicación solo para una parte de las alturas, hay que contabilizar las restantes. La prueba de Banthia con `unresolved L D` exige una suma de recíprocos de receptores fallidos. El número de padres, o la fracción de sus descendientes sin testigo, no acredita esa hipótesis.

Una familia completa que quede en \(r+589824t\) tiene un parámetro arbitrariamente grande. Por eso también hay que conservar el caso de larga racha impar en [Rama impar](../RAMA_IMPAR.md). Si el comienzo copia una órbita que siempre sube durante el horizonte permitido, aumentar un plazo fijo vuelve a dejar una subfamilia. El mecanismo de las quince filas evita ese obstáculo cuando están disponibles ambos visitantes menores.

### Comprobación de las dependencias

[LeerPruebas](control/LeerPruebas.lean) extrae de Lean las constantes citadas en tipos y valores de las declaraciones en los módulos seleccionados, incluidas las privadas. [El recorrido](control/dependencias.py) toma el cierre desde cada raíz, incluyéndola. Se excluyen Lean, Mathlib y las demás bibliotecas auxiliares. Los [resultados](evidencia/dependencias.csv) y [módulos](evidencia/modulos.csv) miden declaraciones sintácticas, incluyendo auxiliares generados. No son un conteo de afirmaciones independientes, ni una afirmación de haber estudiado por separado cada prueba auxiliar.

* `visits_565` utiliza 3130 declaraciones en 282 módulos. `QuinceMenos.reduccion` utiliza 226 en cinco. Dentro del filtro no tienen una declaración en común.
* `Raices.familias559` utiliza 3561 en 302 módulos. Comparte 3111 con el primer cierre y 215 con el segundo. Una vía pasa por `Raices.contiene`, `Raices.obligado`, `QuinceMenos.salvo_pendientes` y `IgualdadIdentitaria.ley_salvo_abiertas`. La otra pasa por `Tramos.visita559` y `ledger_orthogonal`.
* `Auditoria.criterio_padre` pasa por `masa_estable`, `masa_positiva`, `masa_clase` y `meet_above`. Esta rama de Banthia exige otras premisas que la cota de visitas. Las afirmaciones 2801 a 2804 distinguen los usos en \(212383+589824t\).
