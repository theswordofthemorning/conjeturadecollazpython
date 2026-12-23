# Vicuñas y Leonas · Una vuelta puede empezar subiendo todo el tiempo que se pida

[Inicio](README.md) · [El camino único](CodexBRayo.md) · [La extensión a los padres](CodexBPadres.md)

## Dos resultados de control

1. Para cualquier clase de reunión, cualquier k y cualquier N hay
   \(x>N\) admisible de esa clase tal que
   \[
                   x<Lx<\cdots<L^k x
   \]
   y L acaba volviendo a x. Todo período positivo de x supera k.
2. Fijar un impar admisible a y \(J,K\ge1\). Cualquier clase de reunión
   contiene infinitos miembros de \(a+2^J3^K\mathbb N\) que dan vueltas
   finitas en L. La afirmación se aplica incluso a una clase que escapara
   bajo T.

Ambos resultados están **demostrados en Lean**, sin presuponer la
convergencia a 1. En el segundo no se exige que la vuelta sea larga.
Por ejemplo, la condición \(x\equiv1\bmod4\) en los admisibles ya
fuerza \(Lx=x\). No se confunden las dos elecciones de x.

## Preparar la llegada a una clase arbitraria

Sea m el mínimo de la clase y \(u=Tm\). Se tiene \(m<u,\ 3\nmid u\).
Para cualquier a con \(3\nmid a\), todo e y todo límite N hay
\(i\ge N\) y \(v\ge0\) con \(2^i u=a+3^e v\). Se puede exigir que v
sea tan grande como se desee.

Para módulo 3 se elige la paridad de i. Si un exponente h verifica
\(2^h=1+3^{d+1}w,\ w\equiv1\bmod3\), al multiplicarlo por tres se
obtiene la misma forma un nivel más arriba, por el cubo del binomio.
Se empieza en \(h=2\). Así, para pasar al trito siguiente basta elegir
entre i, \(i+h\) e \(i+2h\), que realizan las tres correcciones.
[`salto`, `ajusta` y `negativas`](lean/CodexBPasoTernario.lean).

**Por qué hay vuelta finita.** Si \(x>m\) es admisible y alcanza u,
entonces \(L^d x=x\) para algún \(d>0\). Tomar el máximo p del
recorrido hasta u. Como \(Tx>Tm\), \(p>u\). Si la clase es cíclica
esto ya se sabe. En fuga, la órbita de m no puede pasar por p, pues
p a su vez llega a u. El líder de la salida p al techo \(p-1\) es
mayor que m por minimalidad en la clase. Abriendo p, ese líder ya
puede reunirse con m en u sin rebasar p. Se retira y se cumple el
[certificado de cierre](CodexBRayo.md#cimas-comunes-y-certificado-del-cierre).
[`vuelve_hasta`](lean/CodexBDespuesCima.lean).
Es imprescindible \(x>m\) porque m llega a u en un paso incluso
si su propia clase escapa.

## La subida larga

Elegir d suficientemente grande de modo que
\(3^{2(k+1)+1}\mid2^d u+5\). Poner
\[
 v=\frac{2^d u+5}{9^{k+1}},\qquad
 x=8^{k+1}v-5,\qquad y_i=8^{k+1-i}9^i v-5\quad(0\le i\le k+1).
\]
Se puede hacer \(v>N+6\), y \(3\mid v\).
Para \(0\le i\le k\) el tramo de \(y_i\) es impar, impar, par.
La cima es \(2y_{i+1}\), seguida por \(y_{i+1}\). Como
\(y_{i+1}+5=9(y_i+5)/8\), los \(y_i\) crecen estrictamente.
Hasta \(i<k\) se tiene \(y_{i+1}\equiv31\bmod36\), de donde
\[
              L(y_i)=G(y_{i+1})=y_{i+1}
\]
por la [segunda zona de precio](CodexBTecho.md#tres-zonas-de-precio).

Al completar los \(k+1\) tramos se alcanza \(y_{k+1}=2^d u\)
y de allí se desciende hasta u. La última cima, \(2^{d+1}u\),
es la mayor. Se aplica el cierre anterior. La prueba en Lean trata
directamente la última cima seguida de divisiones.
[`corre` y `cierra_al_bajar`](lean/CodexBRegreso.lean) ·
[`cualquier_clase`](lean/CodexBVueltasLargas.lean).

## La misma clase en cada progresión

Para \(x=a+2^J3^K t\), la palabra de J paridades queda fija y
\[
 T^Jx=T^Ja+3^{w_J(a)+K}t.
\]
Como a es impar y \(J>0\), el primer término del lado derecho no
es múltiplo de tres. Elegir \(i,t\) para que el lado derecho sea
\(2^i u\) con t mayor que cualquier límite fijado y que m. Entonces
\(x>m\) llega a u en \(J+i\) pasos, es de esa clase y vuelve en L.
[`mixta` y `cualquier_clase`](lean/CodexBProgresionesL.lean).
Estos testigos no aportan por sí solos una densidad positiva.

## Qué significa para los padres

De la raíz a cada padre se fijan 16 bits y dos tritos. A partir del padre,
una subfamilia con s bits y b tritos adicionales tiene paso
\(2^{16+s}3^{2+b}\). El segundo resultado se aplica dentro de ella.
Por ello ningún bloque fijo de esas cifras puede distinguir íntegramente
una clase de otra, en caso de haber varias. También hay infinitos
ejemplos de la clase del 1 dentro de cada subfamilia de
[gran separación de alturas](CodexBPadres.md). La visita forzada
a \(T1=2\) les da convergencia efectiva. La afirmación de convergencia
se refiere a los testigos construidos.

