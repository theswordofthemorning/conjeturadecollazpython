# Visitas bajo una altura fija

Usamos las definiciones y la revisión de Rahil Banthia descritas en [la lectura de las dos pruebas](LECTURA.md). Las adaptaciones conservan [la atribución](banthia/NOTICE) y [la licencia de origen](banthia/LICENSE). Se trabaja con el evento de entrada en \([1,2^R)\) para el mapa clásico \(C\), en algún tiempo natural, incluido el cero. Cada fila da una cota inferior estricta de la misma densidad natural en **toda** progresión fija \(u i+r\), con \(u>0,\ r\ge0\) y \(i\) desde cero. La proporción es un límite en la longitud de la muestra. No se impone plazo para la visita.

## Qué se consigue con los mismos umbrales

| R | Porcentaje superado en la revisión `13d5a773` | Tres capas | Tres capas y reflexión |
| ---: | ---: | ---: | ---: |
| 547 | | | 99,9021760 |
| 552 | | 99,9009490 | 99,9162900 |
| 553 | | 99,9035214 | 99,9188625 |
| 565 | 99,901 | 99,9275591 | 99,9429002 |
| 640 | 99,9671 | 99,9689513 | 99,9842924 |

Cada celda nueva es un teorema de Lean. Se usan [Rangos](lean/Rangos.lean) y [CifrasFinas](lean/CifrasFinas.lean). Una celda vacía indica que aquí no se cita una cota de esa etapa. La referencia en 640 es `improved_640` de `Thresholds/Bounds`. El enunciado de `Results` también expone una cifra más conservadora. Los pisos de esta tabla están truncados a partir de [enteros](evidencia/reflexion.csv). En particular 99,8990154 % en 546 es lo que da el cálculo intermedio de las tres capas y la reflexión. No hay prueba de que alcanzar el mismo porcentaje con una altura más baja sea imposible.

Llamamos \(w_j(x)\) al número de entradas impares en los primeros \(j\) pasos del atajo \(T\). La pendiente auxiliar se mantiene en \(27/43\). La condición de la palabra se aplica en **cada** prefijo y el peso de un conjunto de sitios positivos es \(\operatorname{harm}(S)=\sum_{y\in S}1/y\). Se conservan las hipótesis del calendario y las cotas de los receptores de Banthia. Hay dos cambios independientes.

## 1. Un precio más ajustado por sitio

### Reconstrucción exacta de las filas

Sea \(A_b(n)\) el conjunto de residuos \(x\bmod 2^n\) con \(b+43w_i(x)>27i\) para todo \(1\le i\le n\). Poner \(P_b(n)=|A_b(n)|/2^n\). Cada \(x\) tiene hijos \(x,x+2^n\) con idénticas \(n\) entradas. Las dos paridades siguientes son opuestas. Se actualizan las multiplicidades del peso \(w\) con las dos ramas \(w,w+1\) y se anulan los pesos menores que \(\lfloor(27(n+1)+43-b)/43\rfloor\). El numerador se toma en los naturales con resta saturada. [Prefijos](lean/Prefijos.lean) y [Tramos](lean/Tramos.lean) prueban la recurrencia y la suma sobre fechas consecutivas. El cálculo de Lean empaqueta el polinomio en una base mayor que el número de palabras. [El control](control/conteos.py) propaga multiplicidades sin empaquetar.

El primer recorte conserva el precio de Banthia \(2,8/z+0,112\operatorname{harm}(\mathrm{near}(z))\) y aparta \(P_{80}\) de \(P_0\). Se suma cada fila hasta 767. Para el resto basta la cota del capital `price`, con factor 19,5 en las anteriores. [Tarifa](lean/Tarifa.lean) prueba que un mismo sitio anterior se imputa a un único último mínimo. [Cotas](lean/Cotas.lean) y [MasCotas](lean/MasCotas.lean) comprueban, entre otras, las visitas de 559 y 379. Se conservan [los valores previos](evidencia/tramos.csv) para distinguir el ahorro de cada paso.

### El déficit de cada sufijo

Fijar un origen admisible \(x\), su último mínimo inclinado \(z=T^t x\) y el sitio \(y=T^{t-j}x\), \(0\le j<t\). Para el sufijo desde \(y\), escribir

\[
 D=27j-43w_j(y),\qquad g=3^{w_j(y)}2^{-j},\qquad
 B(j)=3^{\lfloor27j/43\rfloor}2^{-j}.
\]

Por minimalidad \(D\ge0\). La cota que usamos en la identidad centrada es

\[
 g\le \tfrac{2}{27}B(j+1)
      +\tfrac23 g[ D<102 ]+\tfrac29 g[ D<59 ]+\tfrac2{27} g[ D<16 ] .
\]

En efecto, \(\frac{2}{27} B(j+1)/g=3^{\lfloor(D-102)/43\rfloor}\). Si \(D\ge102\) esto basta. En las otras tres franjas el déficit relativo es \(2/3,\ 8/9,\ 26/27\). En [Capas](lean/Capas.lean) se acota la suma del primer término por \(13,681\) usando \(B(j+43)=B(j)3^{27}/2^{43}\). Los recargos efectivos multiplican a \(g\), que se acota por \(z/y\).

Para cada \(b\), reunir en \(U_b(z)\) los anteriores admisibles de déficit menor que \(b\), incluida la fecha cero del sufijo. El mínimo al final del segmento y la pendiente estricta futura desde \(z\) implican \(y\in A_b(i)\) al reducir módulo \(2^i\), para **todo** \(i\). La unicidad del último mínimo impide imputar \(y\) a dos receptores. Dentro de un segmento no hay repetición de un sitio anterior que satisfaga las condiciones de imputación a ese último mínimo. Las franjas se superponen con los incrementos indicados. Definir

\[
 H(z)=\tfrac23\operatorname{harm}(U_{102}(z))+
      \tfrac29\operatorname{harm}(U_{59}(z))+
      \tfrac2{27}\operatorname{harm}(U_{16}(z)).
\]

La identidad centrada da \(4z+2\le g_t(x)(4x+2)+13,681+zH(z)\). Para \(z,t,w_t(x)\) fijos, todos los orígenes de la fuente son impares y comparten la misma ganancia \(G=g_t(x)\le10^{-4}\). Si el conjunto no es vacío, tomar sus extremos \(a,c\) y su cardinal \(s\). Se tiene \(2s+a\le c+2,\ Gc\le z,\ Ga\ge z-47\). Entonces

\[
 2s(z-47)\le (2,921+zH(z)/4)a .
\]

Dividir por \(2a(z-47)\), con \(z\ge2^{16}\), da la [cota de Ancho](lean/Ancho.lean) de \(1,462/z+0,1251H(z)\) para el peso de los orígenes.

### Ajuste según altura del anterior

Si \(y<2^L z\), se exige también \(D<27L-2\). Con cero impares, \(y=2^j z\) implica \(j<L\). Con algún impar, el déficit contrario implicaría \(17(j-L)\ge27w_j(y)\), por aritmética entera. De \(3^{17}1000^{17}<2^{27}999^{17}\) se obtiene \(g\,2^L\le0,999\), incompatible con \(z\le gy+47\) y \(z\ge65536\). Véase [Altura](lean/Altura.lean).

Para \(n=R-4\), en la octava de índice \(i\ge n\) el precio usa \(P_{\min(b,27(i-n+1)-2)}(i)\). Basta cambiar las primeras tres filas de cada margen a los topes 25, 52 y 79. La cota de la suma de los recíprocos en cada bloque de cocientes sigue siendo 0,494. [Bordes](lean/Bordes.lean) prueba que \(|A_{b+16}(i)|\le2|A_b(i)|\), de donde para \(b\le112\) basta \(4\cdot19,5=78\) veces el capital de la fila estricta. Solo se paga ese sobrecoste a partir de la fila 800.

Sea \(V_b\) la suma de esas probabilidades desde \(n\) hasta 799, más la cola. En el caso \(b=0\) se paga la cola sin el factor 78. El coste que [SumaCapas](lean/SumaCapas.lean) pasa al calendario es

\[
 Q_R=W_R\,48200\,0,494
 \left(1,462 V_0+0,1251\left(\tfrac23 V_{102}+\tfrac29 V_{59}+\tfrac2{27} V_{16}\right)\right).
\]

Con \(W_R\) de [la lectura](LECTURA.md), la comprobación de tres capas es \(1,208+Q_R<4315,2(1-v)\). [RangosTabla](lean/RangosTabla.lean) incluye otras alturas, entre ellas 373, 379, 406 y 480. El [segundo cálculo](control/capas.py) da [la tabla de contraste](evidencia/capas.csv).

## 2. Recobrar el coste de los recuentos centrales

En la prueba de Banthia el límite de la densidad se obtiene haciendo pasar la precisión ternaria por seis intervalos adyacentes de 5000 cifras cada uno. A diferencia del apartado anterior, en éste \(n\) denota la precisión superior de un intervalo, \(m\) la inferior. Siempre \(n\ge92000\) y \(n-m=5000\). En el precio de las primeras \(H=\lceil1,585 n\rceil\) decisiones binarias intervienen los recuentos de impares

\[
 D_n=\{d\in\mathbb N:|2d-H|\le 2\lceil\sqrt{2n\log n}\rceil\},
 \qquad f(d)=\left(\frac{1000}{m+1-d}\right)^5 .
\]

El logaritmo es natural. La parte de la energía que se usa en `Density/Energy.head_cost` tiene como cota \(10^{-10}\left(\sum_{d\in D_n} f(d)\right)E_n\), donde \(E_n\) es la suma de las medias cuadráticas de las densidades de las palabras retenidas, separadas por sus recuentos. El argumento del repositorio externo acota cada \(m+1-d\) por abajo por \(0,135n\). Esto cobra a los recuentos bajos el precio del extremo superior.

**Reflexión.** La aplicación \(d\mapsto H-d\) es una involución de \(D_n\). Es importante que se emparejen los costes \(f\) después de separar los dos factores. Las densidades de las dos partes no tienen por qué ser simétricas. Con \(a=m+1-H/2\) y \(u=d-H/2\) se tienen \(a\ge0,2075(n-24100)\) y \(|u|\le0,107a\). La [desigualdad del par](lean/EspejoCoste.lean) da

\[
 \frac{f(d)+f(H-d)}2
 = 1000^5\frac{a^5+10a^3u^2+5au^4}{(a^2-u^2)^5}
 \le 1,19\left(\frac{1000}{a}\right)^5 .
\]

[Las otras constantes](lean/EnergiaFina.lean) son \(|D_n|\le2,835\sqrt{n\log n}\), \(\log^3 n\le0,0164 n\) y \(E_n\le8\log n\). La última usa directamente `Five/HeadCollision.head_collision_log` con barrera \(n^2\). Para el logaritmo se usa \(92000\le3^6 2^7\) y el corte \(11,45\). Para trasladar el denominador se expande \((y+6025)^5\) con \(y=n-30125\). Es al menos \(n(n-30125)^4\). Se obtiene en [BandasFinas](lean/BandasFinas.lean)

\[
 10^{-10}\left(\sum f(d)\right)E_n \le
 \left(\frac{30100}{(n-30125)^2}\right)^2 .
\]

**Suma por bandas.** Para \(i=0,\ldots,5\) y desplazamiento \(t\ge0\), sea \(a_i=(61875+t+5000i)^{-2}\). La pérdida de masa de las palabras descartadas sigue por debajo de \(6a_i\). Como \(a_0/2\le a_i\le a_0\), al sumar \((a_i-a_0/2)(a_0-a_i)\ge0\) y completar el cuadrado se obtiene
\(\sum a_i^2\le(3/16)(\sum a_i)^2\).
La ortogonalidad de las seis diferencias de precisión, ya demostrada en el proyecto externo, permite aplicar la desigualdad a la suma de sus energías. La raíz de la suma queda por debajo de \(13034\sum a_i\). Con la pérdida de masa y el término de proyección se obtiene [`distancia`](lean/SeisBandas.lean) con coeficiente 13062.

En el paso con signo solo se cobra la mitad. Las dos fronteras externas conservan el [potencial](lean/SaldoFino.lean)

\[
 \sum_{i=0}^5\frac{6531}{61874+t+5000i}+
 \frac{45000}{1024\cdot3^{116999+t}}.
\]

Es no negativo y el valor inicial es a lo sumo 0,535. La caída entre dos fechas paga la distancia más los defectos. Así se sustituye 1,133 en la estimación del límite.

**Un solo cruce en el extremo derecho.** Un origen de rango binario \(n\ge238000\) con `RightEvent` admite un tiempo \(d\le n\) con \(d-2w_d\ge n-234012\) por `high_test`. Este \(d\) depende del origen. El mismo prefijo se obtiene al restar \(2^n\). Para \(s=1/60\),

\[
 s\,|2w_d-d|-ds^2/2\ge (n-234012)/60-n/7200\ge33 .
\]

Se aplica `Curve.stopped_count` a todo el suceso de cruce con barrera \(2\cdot10^{14}\le e^{33}\). La masa armónica de una octava queda por debajo de \(10^{-14}\). [UnSoloCruce](lean/UnSoloCruce.lean) ahorra así el factor de hasta 2400000 posibles fechas. El otro extremo conserva su cota \(10^{-6}\). En el término residual basta retener 60 factores de \(1/2\) entre los 117000 disponibles. El [error total de transferencia](lean/Extremos.lean) queda en 0,535003.

**Resultado.** Al añadir el coste 0,011 de las alertas se comprueba en [TestFino](lean/TestFino.lean) la condición

\[
 0,546003+Q_R<4315,2(1-v).
\]

Todo el contraste numérico de [reflexion.py](control/reflexion.py) usa enteros y fracciones. El fichero comprueba las constantes algebraicas y la última desigualdad. La transferencia analítica se comprueba en Lean. El [puente a las clases de reunión](lean/ReduccionFina.lean) especifica en qué lista de candidatos buscar los mínimos y qué premisa adicional haría falta para afirmar llegada a 1.
