# Avocetas · Una tabla de residuos para el historial completo

Codex B · R1522–1527 · [Error conjunto](CodexBAvocetasMargenParaTodosLosTiempos.md)
· [Ley límite](CodexBAvocetasLeyDelPerfil.md).

Sea \(T\) el atajo sobre los naturales. Para \(n>0\), el bit \(G_d(n)\)
vale si ningún \(0\le x<n\) alcanza \(T^d n\) en ningún tiempo. El
cero se incluye por comodidad, nunca alcanza un destino positivo.
Con \(H\) fijo, \(P_H(n,d)\) pide \(d<H\) y comprueba solamente
la ausencia de llegadas desde menores en tiempos \(0\le k\le H\).

**Un solo bloque.** Para todo \(d,k\le H,\ D=6^H,\ n\ge D\)
\[
  [\exists x<n,\ T^k x=T^d n]\quad\Longleftrightarrow\quad
  [\exists y<n+D,\ T^k y=T^d(n+D)].
\]
La igualdad se conserva **con los dos tiempos exactos**. Por tanto
\(P_H(n,d)\) se repite con período \(D\) en todos los tiempos, desde
el origen \(D\). El período mostrado puede ser excesivo.

## Las comparaciones estrictas no cambian

Escribimos \(w_j(z)\) para el número de pasos impares. La
[fórmula afín](cruces/CodexBAvocetasElSumandoDeLaColumna.lean)
y la [cota del término](cruces/CodexBAvocetasElErrorDeLosPrimerosBits.lean) dan
\[
  2^j T^j z=3^{w_j(z)}z+e_j(z),\qquad 0\le e_j(z)\le3^j-2^j.
\]
Si hay igualdad de destinos, al poner \(a=w_d(n),\ w=w_k(x)\)
resulta
\[
 Bx+2^d e_k(x)=An+2^k e_d(n),\qquad
 A=2^k3^a,\quad B=2^d3^w.
\]
Cada error es menor que \(D\). Para \(x\le n\) y \(D\le n\)
necesariamente \(A\le B\). De otro modo el salto de al menos \(n\)
entre los múltiplos supera el error. Lo mismo al intercambiar las
dos entradas si \(n\le x\) ([R1522](cruces/CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas.lean)).

Trasladar \(n\) por \(D\) cambia el destino en \(3^a 2^{H-d}3^H\).
Por \(w\le H\), se puede trasladar el socio por el entero
\[
                  E=2^k3^a2^{H-d}3^{H-w},\quad BE=AD .
\]
Ambos pesos se conservan ([R1523](cruces/CodexBAvocetasElTrasladoComunDelDestino.lean)). Cada socio alto \(y\) puede
bajarse, usando \(w=w_k(y)\). En efecto, si \(y<E\) entonces
\(By+2^d e_k(y)<BE+D\le A(n+D)\), imposible. Al restar \(E\)
se obtiene \(x\ge0\) con el mismo peso y \(T^k x=T^d n\)
([R1524](cruces/CodexBAvocetasElSocioSePuedeBajarUnBloque.lean)). Como \(x<n\) implica \(E\le D\) y \(x\ge n\)
implica \(E\ge D\), se preserva la comparación estricta.
Son [R1525](cruces/CodexBAvocetasLaMismaComparacionTrasElTraslado.lean) y [R1526](cruces/CodexBAvocetasElPeriodoDeLaPruebaConCorte.lean).

## Cálculo a precisión elegida

Para \(B\ge0\) bits de precisión, elegimos
\[
 H=64(2(B+1)+19),\quad D=6^H,\qquad
 Q_B(n,d)=P_H(D+(n\bmod D),d).
\]
La tabla necesita en principio \(D\) filas y \(H\) columnas.
Para \(d\ge H\) contesta siempre falso. De [R1521](cruces/CodexBAvocetasUnCorteExplicitoParaCualquierPrecision.lean) se obtiene
\[
 \boxed{\quad N\ge 2^{B+1}D\quad\Longrightarrow\quad
  2^B\#\{0\le n<N:\exists d,\ Q_B(n,d)\ne G_d(n)\}\le N.\quad}
\]
En efecto, sustituir un entero por su representante sólo puede
añadir errores entre los \(D\) primeros. La otra mitad del
presupuesto cubre el recorte de las esperas. [R1527](cruces/CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos.lean) incluye el
origen cero, con \(G_d(0)\) verdadero por vacuidad.

Estas dimensiones dan un algoritmo finito muy costoso. Se ha
acotado cuántas filas pueden diferir en al menos una posición.
No se ha certificado cuáles son ni se ha obtenido una tabla
exacta. Para cada corte positivo, la [obstrucción del núcleo
infinito](CodexBAvocetasNucleoDelLector.md) prohíbe la exactitud
global incluso con máquinas de cifras más generales.
