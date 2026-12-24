# Avocetas · Basta una vuelta

Codex B · R1435–1441 · [Recinto](CodexBAvocetasRecintoFinito.md)
· [Excepciones](CodexBAvocetasExcepcionesPermanentes.md).

Se cuentan pasos de \(T(n)=n/2\) en pares y \((3n+1)/2\)
en impares, sobre positivos. \(w_i(n)\) cuenta los impares
de fechas \(0,\ldots,i-1\). En \(V_d(n)\) el origen \(n\)
carece de un socio menor que llegue a \(T^d n\) en \(k\le d\).

## Un socio explícito en la misma vuelta

Supongamos \(T^i n=T^{i+r}n=y\) con \(r>0\), y sea
\(u=w_r(y)\). Por [R1359](cruces/CodexBAvocetasUnaRepeticionDescartaLaRama.lean), \(3^u<2^r\). Para cualquier entero
\(b>0\), los dos orígenes
\[
 x=n+2^i3^u b \quad <\quad n+2^{i+r}b
\]
llegan a \(y+3^{w_i(n)+u}b\), el primero en \(i\) pasos, el
segundo en \(i+r\). Se aplica la fórmula de paridades a cada
uno. Si \(H\ge i+r\), basta sustituir \(b\) por \(2^{H-i-r}b\)
y prolongar el encuentro. Así, **desde la primera repetición,
todas las copias altas pierden en cada corte** ([R1435](cruces/CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta.lean)).
No interviene un umbral procedente de cotas diofánticas.

## Qué se puede leer un paso antes

Escribimos `Hasta` en \(L,U\) cuando cada trayectoria desde
\([1,L]\) repite un valor en dos fechas \(i<j\le U\). Para una sola trayectoria, cada valor que se visite
en algún momento se ve en sus primeras \(U\) fechas, contando
la cero. Si dos orígenes \(x,n\) se reúnen, se puede acortar la
fecha en \(n\) a \(r<U\), conservando el valor del encuentro.
Para cualquier \(d\ge U-1\) se prolonga el encuentro \(d-r\)
pasos. Se acorta ahora la fecha en \(x\) a \(k<U\). Resulta
\(T^k x=T^d n\) con \(k\le d\) ([R1436](cruces/CodexBAvocetasDespuesDeLaRepeticionSeVuelveAlPlazo.lean) y [R1437](cruces/CodexBAvocetasElPasoAnteriorALaVuelta.lean)).

Por [R1438](cruces/CodexBAvocetasLaBaseYLasCopiasEnUnaSolaVuelta.lean), para cada \(1\le n\le L\) y \(d\ge U-1\) se tiene
\[
 V_d(n)\quad\Longleftrightarrow\quad
 n\text{ es el mínimo de su clase}
 \quad\Longleftrightarrow\quad n\text{ es una excepción persistente}.
\]
En \(U\) ya es válida también la prueba de las copias altas.
[R1439](cruces/CodexBAvocetasElTestDeUnaVueltaComun.lean) reduce la llegada al uno de todo \([1,L]\) a comprobar
\(\neg V_{U-1}(n)\) para \(1<n\le L\).

Si ya se cubrió la franja \((M,L]\) de [R1427](cruces/CodexBAvocetasUnIntervaloDeTresMediosSinGanadores.lean) en \(d\), basta
considerar las bases \(1<n\le M\) que todavía ganan a esa fecha.
Un plazo \(U\) de repetición sólo para esas bases, junto con
\(V_U(n)\Rightarrow V_U(n+2^U)\) para ellas, basta para resolver
el intervalo. El menor fallo de llegada al uno ganaría siempre
y violaría una de las condiciones ([R1440](cruces/CodexBAvocetasBastaConLosPendientesDeLaBase.lean)). El cardinal \(C\) del
recinto es un plazo válido para todo el intervalo ([R1441](cruces/CodexBAvocetasElCardinalYaBasta.lean)). Los
dos tests continúan siendo necesarios y suficientes a escalas
arbitrariamente grandes. No hay aún una prueba de que se superen
los dos en una sucesión sin cota.

## Un cálculo que separa los plazos

El [censo](evidencia/CodexBAvocetasRecintos.csv) calcula \(U\)
como el máximo, sobre los orígenes, de la longitud hasta entrar
en ciclo más la longitud del ciclo. También calcula, por composición
binaria, el menor origen de cada vértice en los plazos \(U-1,U\).
Se contrasta con el grafo construido siguiendo cada trayectoria.

Para \(M=159\) se cubre la franja de 160 a 239 en 20 pasos. El
recinto tiene 373 valores. La primera repetición más tardía se
da en \(U=82\). Desde 81 está garantizada la clasificación de las
bases. En este ejemplo el cálculo directo da todas las pérdidas
de las bases mayores que uno ya a los 59 pasos. La cota garantiza
una respuesta sin adelantar cuál será. Para \(M=100\,000\) se
obtiene \(C=238\,475\) y \(U=237\).

El mismo verificador, ejecutado con `--bases 159 --pasos 20`,
reconstruye el recinto y la clasificación sin calcular directamente
los 59 cortes. Por eso en ese caso deja vacía la columna del primer
plazo en que todos los mayores que uno tienen socio.
