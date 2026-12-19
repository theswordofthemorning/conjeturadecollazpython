# Mínimo visitado y prueba de repetición por medias

**Resultado.** Fijado cualquier \(x>0\), una estadística calculable con dos prefijos tiene la siguiente disyuntiva. Si la órbita de \(x\) repite, sus medias están acotadas incluso antes de tomar el límite. Si no repite, las medias tienden a \(+\infty\) para toda progresión de tamaño subpotencial. También se identifica el límite en el primer caso. La decisión matemática requiere una propiedad asintótica. El programa de una muestra finita no decide si \(x\) repite.

## El programa

Para \(y>0\) sean \(\ell(y)=\lfloor\log_2 y\rfloor\), \(a(y)=\lceil7.2283(\ell(y)+1)\rceil\) y \(d(y)=\ell(\ell(y))\), con \(\ell(0)=0\). Se usa el mapa clásico \(C\) y se sigue después de 1.

1. Se busca \(C^i y=C^j x\) para \(0\le i\le a(y),\ 0\le j\le d(y)\). Si no se encuentra, se devuelve 0.
2. Si se encuentra, se devuelve \(\min_{0\le i\le a(y)}C^i y\), usando el prefijo completo. Es \(D_x(y)\). Por convenio \(D_x(0)=0\).

[Futuro.dato y Futuro.lectura](lean/ReconoceClase.lean) son ejecutables en Lean. Se promedian los \(D_x(Mi+r)\) sobre **todos** los \(0\le i<N\), ceros incluidos. Se puede tomar \(M,r\) fijos con \(M>0\) y \(r\ge0\). Más generalmente se admite \(M=M(N)\ge1,r=r(N)\ge0\) tales que, para cada \(L\ge1\), a partir de cierto \(N\) ambos quedan bajo \(2^{\lfloor\ell(N)/L\rfloor}\) o igual. Las afirmaciones de uniformidad más abajo usan [el filtro común de muestras](PROGRESIONES.md).

## Qué ley se observa

Sean \(b(y)=\min_{i\ge0} C^i y\) y \(m(y)\) el menor origen positivo cuya órbita se reúne con la de \(y>0\). Se permite fecha cero. Siempre \(m(y)\le b(y)\) y \(m(y)=m(b(y))\). La letra \(b\) denota en lo sucesivo un valor del mínimo visitado.

* [MinimoFuturo](lean/MinimoFuturo.lean) construye \(b(y)\) por buena ordenación. La igualdad \(b(y)=b\) equivale a primera entrada clásica en \([0,b]\) por \(b\) y a \(C^i b\ge b\) para todo \(i\). Es estable por \(T\) para \(y>b\).
* Sea \(\mu_b\) su densidad natural. [PesoFuturo](lean/PesoFuturo.lean) la obtiene en cualquier progresión. Se llama **fondo** a un \(b\) impar, \(3\nmid b\), con \(b(b)=b\), condición `Bottom` de Banthia. Si la densidad es positiva, el suceso aparece en una progresión de impares mayores que \(b\). Ello exige \(3\nmid b\), y el mínimo es impar pues un par positivo bajaría. A la inversa, para cada fondo [la primera entrada](TRONCO.md) produce en la banda impar una proporción de origen \(\ge 1/(2^{424738}b)\) contada sobre \(N\), de donde
\[
 \mu_b>0\ \Longleftrightarrow\ b\text{ es fondo},\qquad
 2^{424738}b\,\mu_b\ge3\quad\text{para cada fondo}.
\]
Los valores de mínimo divisibles por tres exigen atención. Una fibra no vacía puede tener densidad cero. Se estudia el soporte de la ley.
* Para todo \(k\ge0\) se tiene \(\sum_{b\ge 2^{312(k+40)}}\mu_b\le2^{-k}\). En efecto, todo origen de esa cola nunca baja del umbral y se aplica la cota `evasion`. Al agotar por conjuntos finitos, \(\sum_b\mu_b=1\). [SumaFutura](lean/SumaFutura.lean) y [ProbabilidadFutura](lean/ProbabilidadFutura.lean) prueban convergencia incondicional. [TodasFuturas](lean/TodasFuturas.lean) muestra convergencia en variación total incluso en las progresiones variables admitidas. En un tramo finito se toman a la vez todas las preguntas posibles, y la cola y el complemento controlan ambos sentidos del error.
* Para toda consulta \(F\) sobre el mínimo de componente, por la transitividad se tiene \(F(m(y))=F(m(b(y)))\) en positivos. Por tanto la [ley de Ratón](LEY.md) es la distribución que se obtiene agrupando los pesos \(\mu_b\) por ese mínimo. Para \(m\) mínimo de componente,
\[
 \mathrm{atomo}(m)=\sum_{b\sim m}\mu_b,\qquad
 \mathrm{carga}(r)=\sum_{b:\ m(b)\equiv r\bmod589824}\mu_b.
\]
[ReunionFutura](lean/ReunionFutura.lean) da también \(\mu_1=\mathrm{atomo}(1)\). Ésta es la suma que corresponde al retiro de un padre. Usar \(b\bmod589824\) mezclaría dos etiquetas distintas.

## Cómo se ordenan los fondos de una clase

Si \(b\) es fondo, \(b'=b(Cb)\), el mínimo desde el siguiente punto, también lo es. Todo paso posterior al primer impar queda fuera de los múltiplos de tres. Además
\[
 b\le b'\le\operatorname{rim}(b)=\lfloor(3b+1)/2\rfloor .
\]
Se tiene \(b'=b\) exactamente cuando \(b\) es periódico. Obsérvese la diferencia entre pertenecer a un ciclo y acabar en uno. Para \(x>0\), `repite x` es lo segundo o lo primero, es decir, existen \(i<j\) con \(C^i x=C^j x\).

Si \(x\) repite, el mínimo del ciclo es fondo, toda su componente lo visita y domina a todos los fondos de la clase. Si \(x\) no repite, partimos de un fondo de su clase, cuya existencia está garantizada por `orbit_point`. La sucesión \(b,b',\ldots\) crece estrictamente. Para cada \(B\) a partir de ese primer fondo hay otro de la misma clase en \(B<c\le\operatorname{rim}(B)\), tomando el primer cruce. Véanse [SucesionFutura](lean/SucesionFutura.lean) y [FondoDeClase](lean/FondoDeClase.lean).

Para cualquier conjunto de valores \(F\), la serie de términos \(b\mu_b\,1_F(b)\) converge si y solo si contiene finitos fondos, pues cada fondo aporta al menos \(3/2^{424738}\). Ya basta que el término general tienda a cero. En particular
\[
 x\text{ repite}\quad\Longleftrightarrow\quad
 \sum_{b\sim x} b\mu_b<\infty .
\]
Con todos los valores a la vez, el criterio es que exista \(H\) fijo tal que **todo** inicio positivo visite \([1,H)\). [MomentoFuturo](lean/MomentoFuturo.lean) demuestra ambas equivalencias. La finitud de la suma para cada clase por separado permite infinitas clases.

## Primera entrada, reunión y cobro sin conocer los tiempos

Fijado \(0\le b\le B\), la densidad común \(p\) de la primera entrada clásica en \([0,B]\) por \(b\) es positiva exactamente si \(B<2b\) y \(3\nmid b\). Entonces \(3\le 2^{424738}(22b)p\). En el otro sentido basta mirar la progresión de impares mayores que \(B\). Si toda la órbita de \(x>0\) queda por encima de \(M\) o en \(M\), la densidad común \(p\) de los \(y\) que cumplen esa misma barrera y se reúnen con \(x\) satisface \(3\le2^{424738}\operatorname{rim}(x)p\). [LlegadasDensas](lean/LlegadasDensas.lean) usa un fondo de \(x\) entre \(M\) y \(\operatorname{rim}(x)\), la cota de [Tronco](TRONCO.md) y el límite de [BandaComun](lean/BandaComun.lean).

Sea \(S\) un conjunto finito de fondos \(\le D\). Para un horizonte cualquiera \(v\) sea \(o(y,v)\) el mínimo clásico entre las fechas 0 y \(v\). Para todo \(N\ge2^{841393}D\), con cualesquiera plazos \(V_y\), incluso distintos para cada origen,
\[
 N|S|\le2^{424738}\sum_{\substack{N/3<y<N\\y\ \mathrm{impar}}}o(y,V_y).
\]
Cada fondo \(b\) recibe al menos \(N/(2^{424738}b)\) orígenes, cada uno con mínimo observado al menos \(b\). Los conjuntos son disjuntos por el mínimo **real**. Para la muestra \(y_i=Mi+r,\ 0\le i<N\), se conserva la cota cambiando el exponente derecho a 424739 y añadiendo `Hasta` con parámetros \(\ell(D+1)+2\) y \(2^{424738}D\) según [Retiro finito](RETIRO_FINITO.md). Aquí basta transferir la propiedad de mínimo real, sin exigir puntualidad. La prueba se aplica a los conjuntos de marcas `Separate.marks` de Banthia, que añaden \(k\) marcas por cada componente de fuga separada al pasar de \(B\) a \(2^k B\). Véanse [CuentasFuturas](lean/CuentasFuturas.lean) y [CortesFuturos](lean/CortesFuturos.lean).

Sea ahora \(F\) una unión de componentes y \(S\) como antes con \(F(b)\) para todo \(b\in S\). Basta sumar sobre los \(y_i\) que cumplen \(F\). En toda sucesión de progresiones admitida se tiene la equivalencia
\[
 \sum_b b\mu_b\,1_F(b)<\infty
 \quad\Longleftrightarrow\quad
 \exists K\ \forall L\ \exists N\ge L\ \exists V\
 \sum_{\substack{i<N\\ F(y_i)}}o(y_i,V_i)\le K N .
\]
Si los fondos están acotados, cada muestra finita permite esperar hasta que todos los correspondientes orígenes bajen al tope, incluso con una fecha común. En caso contrario se toman tantos fondos como se quiera, se fija \(D\) y se hace crecer \(N\). La cota inferior vale para **todo** horizonte. [MediasFuturas](lean/MediasFuturas.lean) y [MediaDeClase](lean/MediaDeClase.lean) no suponen que el filtro \(F\) sea calculable.

## Por qué basta el programa de dos prefijos

Para cada \(H\) fijo y para todos los \(z<H\) a la vez existe un plazo \(L\) en que se ha visto el mínimo de \(z\) y, si \(z\sim x\), una reunión con \(x\) con ambos índices a lo sumo \(L\). Por tanto basta que \(y\) llegue a uno de esos \(z\) con \(L\) pasos de margen y que \(d(y)\ge L\). [EncuentroFuturo](lean/EncuentroFuturo.lean) usa el [perfil de tiempos](VELOCIDAD.md) y el [traslado a muestras móviles](PROGRESIONES.md). Como \(7.2283\) está por encima del umbral clásico por bit y \(d(y)\) crece sin límite, el conjunto donde falla la lectura tiene densidad cero. Para todo \(b>0\), la frecuencia límite de la respuesta \(b\) es \(\mu_b\,1_{b\sim x}\).

* Si \(x\) repite, sea \(B\) el mayor valor de su órbita. En todo acierto de reunión la respuesta queda bajo el valor de la reunión o es igual, luego \(D_x(y)\le B\) **para todo** \(y\), aun cuando se ignore el mínimo verdadero. La media se descompone en la suma de las frecuencias ponderadas para \(1\le b\le B\). Los fondos de la clase fuera de ese rango son imposibles.
* Si \(x\) no repite, elegimos \(S\) con tantos fondos de su clase como se quiera. Para cada uno, \(2^{424738}b\mu_b\ge3\), así que para toda muestra suficientemente grande el aporte de esa respuesta es al menos \(N/2^{424738}\). Las respuestas son disjuntas. El margen permite reunir las finitísimas exigencias impuestas por \(S\).

En conclusión, para las muestras indicadas, incluso uniformemente en el sentido de `Longitud.muestras`,
\[
 \lim_{N\to\infty}\frac1N\sum_{i<N}D_x(y_i)=
 \begin{cases}
 \sum_{b\sim x}b\mu_b & x\text{ repite},\\
 +\infty & x\text{ no repite}.
 \end{cases}
\]
No se intercambia una suma infinita no acotada con un límite. [CosteVisible](lean/CosteVisible.lean), [MediaVisible](lean/MediaVisible.lean), [LeyVisible](lean/LeyVisible.lean) y [LimiteVisible](lean/LimiteVisible.lean) dan, en particular, que basta una subsucesión de medias acotadas en una progresión admitida para probar repetición. La repetición por sí sola permite ciclos ajenos a 1.

## Control independiente

[Minimos.lean](control/Minimos.lean) evalúa el programa para seis valores de \(x\) y seis progresiones de 128 términos, incluida la de paso 589824 y comienzo 212383. [futuros.py](control/futuros.py) reconstruye el mapa clásico reinsertando los pasos omitidos por \(T\) y contrasta la suma, el número de lecturas positivas y el máximo en cada una de las [36 filas](evidencia/minimos.csv). Coinciden los tres agregados y, una por una, las 4608 lecturas. También comprueba bordes de los dos plazos y mínimos sucesivos de prefijos de 192 pasos en 8192 orígenes. Véase [la salida](evidencia/futuros.txt). Los controles son finitos.

```bash
python3 -B -I control/futuros.py --lean evidencia/minimos.csv --maximo 8192 --pasos 192
```

## Una frecuencia finita con fecha de referencia conocida

Para un fondo de la forma \(b=C^k x\) hay una garantía adicional. Supóngase \(N\ge2^{841393}b\). Si \(3\cdot2^{2^k}\le N\), entre los impares de la banda natural hay al menos \(N/(2^{424738}b)\) respuestas \(D_x(y)=b\). Se toma el primer instante en que los orígenes de `arrivals` llegan a \(b\). Antes no podían estar por debajo. La fecha está dentro de \(a(y)\) y la condición adicional asegura \(k\le d(y)\). El mínimo del prefijo es \(b\) porque la órbita desde \(b\) nunca baja de ese valor.

En una progresión se añade `Hasta` con \(C_0=\ell(b)+2000001\), \(H=2^{424738}b\), y se exige \(3\cdot2^{2^{k+1}}\le N\). Hay al menos \(N/(2^{424739}b)\) respuestas iguales a \(b\). El bit adicional en la referencia natural absorbe el traslado de \(u\) a \(z\) pues \(u\le z^2\). Véanse [EntradaVisible](lean/EntradaVisible.lean) y [FrecuenciaFinita](lean/FrecuenciaFinita.lean). Es una condición suficiente sobre un fondo ya localizado. La búsqueda de un fondo posterior a un plazo no recibe una fecha efectiva por este argumento.

## Contar también los encuentros intermedios

Se puede evitar la condición de fondo cambiando la estadística. [Pagos](lean/Pagos.lean) calcula
\[
 B_S(y)=\sum_{b\in S\cap\{C^i y:0\le i\le a(y)\}} b,
 \qquad
 W_{x,k}(M,r,N)=\sum_{i<N}B_{\{C^j x:0\le j\le k\}}(Mi+r).
\]
Se cuentan **valores diferentes**. Las intersecciones entre distintos sucesos de visita están permitidas. El objetivo es precisamente cobrar todas las visitas distintas del mismo origen.

Sea \(S\subset[1,D]\) sin múltiplos de tres, \(G=22\cdot2^{424738}\), \(N\ge22\cdot2^{841393}D\). Para cada \(b\) de la lista, [Tronco](TRONCO.md) garantiza suficientes primeras entradas clásicas en \([0,b]\) por \(b\). Por [PesoPagos](lean/PesoPagos.lean),
\[
 |S|N\le G\sum_{y<N}B_S(y).
\]
En una muestra aritmética basta duplicar \(G\) a la derecha y añadir `Hasta` con \(C_0=\ell(D)+2000001\), \(H=GD\).

Para \(x\) impar se toman \(C^j x\) en las fechas \(1\le j\le k\), siempre unidades módulo tres. Sea \(D\) su máximo, con la convención 0 para la lista vacía. Si son distintos, para **cualquier** \(K\ge k\) el lado izquierdo es \(kN\) y la suma queda por debajo de \(W_{x,K}\) o es igual a ella. Si la cota falla, entonces dos de esas fechas hasta \(k\) coinciden. Naturalmente, al disponer del prefijo ya se pueden comparar sus términos. El interés de [FechasDistintas](lean/FechasDistintas.lean) es el control de la media.

* Para \(x\) impar, en toda muestra de parámetros subpotenciales y para cualquier \(K(N)\to\infty\), hay una subsucesión de \(W_{x,K(N)}/N\) acotada si y solo si \(x\) repite. Para la vuelta se usa que el conjunto de valores de \(x\) es finito. Para la fuga se fija un \(k\) arbitrario. Entonces \(D\) también es fijo y acaba cumpliéndose el presupuesto. [MediaPagos](lean/MediaPagos.lean).
* Para paso 1 y comienzo 0, si \(x\) no repite se tiene \(2kN\le G W_{x,2k}\) ya en \(N\ge22\cdot2^{841393+k+1}x\). En efecto \(C^2z\le2z\) en las dos paridades y \(Cz\le4z\). Hasta \(2k\) pasos se queda bajo \(2^{k+1}x\) o se alcanza ese máximo. Por tanto en esa escala el crecimiento exigido a la media es al menos lineal en \(k\). [RitmoPagos](lean/RitmoPagos.lean).

[Control de pagos y clasificación](DESFASE.md).
