# Avocetas · Un prefijo creciente con fallos permitidos

Codex B · 23 de diciembre de 2026 · R987–1000 · [Índice](CodexBAvocetasIndice.md).

Seguimos la [lista de un resto](CodexBAvocetasUnResto.md). El atajo \(T\)
divide por dos al par y lleva el impar a \((3x+1)/2\). Cada rama dispone de
un reloj independiente entre 0 y \(q\) inclusive. Para \(\ell\ge1\),
\(P=3^\ell\), \(0<a<P\), \(3\nmid a\), \(t\ge0\) y \(D=3^{\ell+t}\),
se ensayan las columnas

\[
 s+j=t,\quad 0\le j\le t,\quad 0<x<2P3^j,\quad
 2^s x\equiv a\pmod P,\qquad R=3^s x.
\]

En cada columna se comparan \(4R-1\) y \(4(R+D)-1\). En la variante de
dos parejas se exige también el encuentro entre las entradas desplazadas
en \(8D\). Se cuenta una sola falta \(F\) por columna si la exigencia falla.

**Para cada \(K\) natural, Collatz equivale a lo siguiente.** Para \(\ell\)
arbitrariamente grande se pueden elegir \(j_0\ge0\), un resto \(a\) y un
plazo \(q\) tales que

\[
 \ell+t=5(P+j_0),\qquad F\le K\,3^{4j_0}.
\]

Sirve cualquiera de las dos variantes. La lista tiene \(3^{t+1}-1\)
columnas, una proporción menor que \(3/(2P)\) del tablero de \(2D\).
Por ejemplo, fijando \(j_0=15P\) se obtiene \(D=3^{80P}\) y se admiten
\(K D^{3/4}\) faltas. La suficiencia usa el criterio anterior y la
necesidad se obtiene porque Collatz daría un plazo sin fallos para toda
lista finita. El tamaño absoluto de la lista sigue creciendo.

## Qué conecta exactamente la lista

Sea \(f\) una función booleana constante entre trayectorias que se
encuentran. Para \(r>0\) usamos
\(h(r)=f(4r-1)=f(6r-1)=f(9r-1)\) y \(h(2r)=h(3r)\).
Al sustituir \(3^s\) por \(2^s\), las primeras comparaciones son las
aristas

\[
 (2^s x,\ 2^s(x+P3^j))
\]

en la progresión \(0<y<3D,\ y\equiv a\bmod P\). Son un árbol.
Para verlo, cada terna de levantamientos de un resto módulo \(P3^j\)
queda unida por dos aristas. Se puede elegir un levantamiento par
entre los dos primeros y pasar a \(s+1,j-1\) dividiendo por dos.
En \(j=0\) queda una única terna. Hay \(3^{t+1}\) vértices y un enlace
menos que vértices. [R987](cruces/CodexBAvocetasLosVerticesDelArbol.lean) y [R988](cruces/CodexBAvocetasElArbolDeUnaProgresion.lean) formalizan la conectividad como equivalencia
entre igualdad en las aristas y constancia sobre los vértices para todo
etiquetado booleano. El recuento que da el carácter de árbol es directo.

[R989](cruces/CodexBAvocetasLasParejasDelArbol.lean) y [R990](cruces/CodexBAvocetasElPlazoDeLaProgresion.lean) trasladan la equivalencia a las órbitas. **Existe un plazo
para las primeras parejas si y sólo si \(h\) es constante en esa
progresión para todo \(f\) invariante.** En la vuelta basta tomar la
indicadora de la clase de uno de los extremos de cada arista y reunir
los plazos de la lista finita.

## Qué se obtiene en una sola altura sin fallos

Si \(3\nmid x\), [R991](cruces/CodexBAvocetasLaUnidadEnElRestoElegido.lean) escribe \(9r=2^e x+1\) con \(0\le e<6P\) y
\(r\equiv a\bmod P\), usando el orden de 2 módulo \(9P\). Todo positivo
se puede representar por una unidad de su clase de tamaño a lo sumo
doble. Aplicando la constancia a esa unidad y a la de 1, [R992](cruces/CodexBAvocetasUnIntervaloDesdeUnResiduo.lean) da

\[
  0<x,\qquad 2^{6P}x<27D \quad\Longrightarrow\quad x\text{ llega a }1.
\]

Con \(\ell=n+1\) y \(\ell+t=4P\) se cubren todos los
\(x\le27\cdot 2^{3^n}\) por \(2^{19}<3^{12}\). De ahí la primera
equivalencia con prefijo creciente, sin tolerancia, de [R993](cruces/CodexBAvocetasUnPrefijoQueCrece.lean).

## Por qué los fallos deben verse en esa misma lista

Supóngase \(\ell\le n\), \(2^{6P}\le3^d\), \(D=3^{n+d}\). Para un \(f\)
invariante sea \(B\) el número de primeras parejas de la lista donde
los dos bits de \(f\) difieren. Se tiene

\[
 \#\{0<x<27\cdot3^n:\ 3\nmid x,\ f(x)\ne f(x+9\cdot3^n)\}\le18P B.
\]

[R994](cruces/CodexBAvocetasDeUnCambioALaLista.lean) proyecta el cambio a una comparación rota \(z\) usando la
representación anterior y el [rastro por escalas](CodexBAvocetasParejasConErrores.md).
[R995](cruces/CodexBAvocetasLaEscalaDeLaColumnaRota.lean) recupera la escala \(i\) de la factorización \(z=3^i b,\ 3\nmid b\)
y conserva \(2^i b\equiv r\bmod 3^n\). Así [R996](cruces/CodexBAvocetasSoloFallosDelMismoResto.lean) coloca a \(z\) en la
lista de \(a\). La clave \((\lfloor x/(9\cdot3^n)\rfloor,e,z)\) recupera
\(x\), con tres opciones para la primera coordenada y \(6P\) para la
segunda. [R997](cruces/CodexBAvocetasDieciochoPorElModulo.lean) prueba la cota.

Si Collatz falla, para \(f\) igual a la indicadora de la clase de 1,
[R998](cruces/CodexBAvocetasLaCotaUniformeEnElPrefijo.lean) obtiene para todo \(K\) y todo \(n\) suficientemente grande

\[
                  (P B)^5>K^5(3^n)^4
\]

uniformemente en los demás parámetros admisibles. Una diferencia de
clase impide la cita a cualquier plazo, así que \(B\le F\).
Para \(\ell\) fijo, [R999](cruces/CodexBAvocetasLasReunionesDeUnRestoConErrores.lean) da la equivalencia con \(F^5\le K^5D^4\)
en alturas arbitrariamente grandes. Para el prefijo creciente, [R1000](cruces/CodexBAvocetasMenosColumnasConErrores.lean)
elige \(n=P+5j_0,\ d=4P\) y usa \(5\ell\le4P\) para obtener la
desigualdad del inicio. Queda por demostrar que se alcanza ese umbral
en una sucesión ilimitada de alturas.
