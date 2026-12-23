# Vicuñas · Cuántos nombres podrían no volver

[Inicio](README.md) · [La regla L](CodexBRayo.md) · [Vueltas largas](CodexBVueltas.md)

## Enunciado

Sea \(R(X)\) el número de \(1\le x<X\), \(x\equiv1,3\bmod6\),
que nunca vuelven a sí mismos bajo L. Para cada entero \(k\ge1\),
\[
             X\ge 2^{4057k}\quad\Longrightarrow\quad
             2^k R(X)\le 29770X .
\]
**Demostrado en Lean**, [`caminos_infinitos`](lean/CodexBProporcionL.lean).
No se necesita una cota externa de densidad ni una hipótesis sobre T.
La versión `global` cuenta incluso los nombres admisibles que no
satisfacen **las dos condiciones simultáneamente**
\[
 \exists\,1\le d\le2^{4056k},\ L^d x=x,
 \qquad \forall i\ge0,\quad p(L^i x)<2^{52k}x.
\]

**Deducción escrita.** Tomando \(k=\lfloor\log_2 X/4057\rfloor\)
para X suficientemente grande,
\(R(X)\le59540X^{1-1/4057}\). En particular la densidad natural es
cero en cualquier progresión fija de paso positivo. Los tamaños
empleados en la prueba son grandes y la cota da información asintótica.

El alcance es importante. En una clase que escapara, R solo cuenta
los nombres del camino que nace en el mínimo. Puede haber infinitas
vueltas finitas de L en esa misma clase. La estima **no acota el número
de enteros sin convergencia bajo T**. Esta diferencia permite que el
[resultado sobre mínimos de fase 3](../../depuracion/zorro20261213/cruce20261218/LEY.md)
asigne masa a una clase entera, bajo sus propios insumos, aun cuando
el camino único de esa clase tuviera masa cero.

## La alternativa en el máximo de un tramo

Sea \(x\in\mathcal O,\ K\ge1\), y \(p=b+1\) el máximo de \(T^j x\)
para \(0\le j\le K\). Por ser x impar, \(p>x\). El extremo p es la
primera salida de x a techo b. Sea \(a\) el menor origen con esa salida.

Si el líder a pierde al incorporar p, la vuelta de x queda certificada.
Si permanece, necesariamente
\[
                         a\le T^K x .
\]
Para verlo, desde a se llega a p dentro del nuevo techo y se puede
continuar hasta \(T^K x\) repitiendo el final del tramo de x. Si ese
punto fuese menor que a, ya habría una reunión con un menor. La misma
prueba vale para cualquier visitante de \(T^K x\) cuyo camino hasta la
visita se mantenga dentro del techo p. No se compara aquí la duración
de la visita con K.
[`limite` y `disyuntiva`](lean/CodexBDespuesCima.lean).

Esto convierte el caso difícil en una pregunta sobre una misma cima.
Tiene que verla x y también algún origen tan pequeño como el final
del tramo. El recuento solo debe eliminar esa coincidencia.

## El recuento sobre palabras

Tomar \(N=2^D\), enteros \(A,r\ge0\) y \(j\le A+D\). Definir
\[
 E(D,A,j,r)=\{0\le z<2^{A+D}:2^r T^j z\ge N\}.
\]
El cero se usa solo para completar un bloque y T lo deja en cero.
Escribir \(w=w_j(z)\) para las entradas impares del tramo sin su extremo.
Dar a cada origen el peso auxiliar \(V=7^w4^{j-w}\). Entonces
\[
 2^j\sum_{0\le z<2^{A+D}}V=2^{A+D}11^j.
\]
Los nombres z y \(z+2^j\) conservan los primeros j pasos en paridad
y sus dos entradas siguientes tienen paridades opuestas. Sus dos
nuevos pesos suman once veces el anterior. Con esto se demuestra la
fórmula entera por bloques completos.
[`pareja` y `completa`](lean/CodexBCuentaPalabras.lean).

La cota de [`RelojPar.altos`](../../depuracion/fase4_20261218/lean/BandaPar.lean)
es \(2^j(T^j z+1)\le3^w(z+2^{j-w})\). Para un miembro de E,
\(2^j\le2^{A+r+1}3^w\). Como \(49\ge3\cdot16\), se tiene
\(16^j3^w\le V^2\). Por tanto \(128^j\le2^{A+r+1}(2^jV)^2\).
Tomar el menor V en E si E no está vacío y aplicar la suma anterior.
Resulta
\[
 |E|^2 128^j \le 2^{3A+1+r} N^2 121^j .
\]
Como \(2\cdot121^{13}\le128^{13}\), se obtiene la regla
\[
    13t\le j,\quad 3A+1+r+2q\le t+4
      \quad\Longrightarrow\quad |E|\,2^q\le4N .
\]
[`cuadrados` y `cola`](lean/CodexBColaEntera.lean).
Las comparaciones de potencias en Lean se hacen en naturales.

## Cuatro motivos de excepción

Sea \(26q\le J,\ J>0,\ 78J\le D\), y \(N\le x<2N\). Se toma el máximo
del tramo hasta \(K=52J\). Toda la prueba descansa en separar dos largos.
El máximo debe producirse pronto. El extremo del tramo largo debe bajar
mucho. Además se controlan las llegadas a la **misma** cima, aun desde
orígenes fuera de la banda de x.

| Excepción incluida en la cubierta | Cota del número de x, multiplicado por \(2^q\) |
|---|---:|
| Algún \(J\le i\le52J\) con \(T^i x\ge N\) | \(4(52J+1)N\) |
| \(2^{2J}T^{52J}x\ge N\) | \(4N\) |
| Una posible cima temprana tiene una llegada de \(78J\) pasos desde un \(z<2^{J+1}N\) hasta al menos N | \(4N\) |
| Una posible cima temprana se alcanza en menos de \(78J\) pasos desde un \(z<N/2^{2J}\) | \(78JN\) |

Para la primera fila se usa E con \(A=1,r=0,t=2q\) en cada fecha.
Para la segunda, \(A=1,r=2J,t=4J\). Fuera de ambas, el máximo p
es anterior a J y \(p<2^Jx<2^{J+1}N\), pues \(T(z)\le2z\).
Además \(T^Kx<N/2^{2J}\).

Para la tercera fila se toman los destinos de E con
\(A=J+1,j=78J,r=0,t=6J\). Se puede usar \(q+J\) en la regla de cola.
Cada destino tiene a lo sumo \(2^J-1\) orígenes posibles a fechas
menores que J, sumando el árbol binario inverso. Una llegada a p
más larga dentro del techo también queda incluida, usando sus últimos
\(78J\) pasos. Para la cuarta fila basta multiplicar la cantidad de
inicios pequeños por \(78J\) fechas, y de nuevo por \(2^J\) posibles
preimágenes. Las cuatro cotas suman \((286J+12)N\).
[`cuenta`](lean/CodexBVecindad.lean).

Fuera de la cubierta, si a siguiera activo, sería una de esas entradas
pequeñas y cortas. Esto es imposible. Por tanto se cierra la vuelta
de x. Cada uno de sus nombres tiene salida p a techo \(p-1\) y
llega allí en menos de \(78J\) pasos. El árbol inverso tiene menos de
\(2^{78J}\) nodos en esos niveles. La inyectividad de L fuerza una
vuelta de longitud a lo sumo \(2^{78J}\).
[Certificado](lean/CodexBCertificadoLocal.lean) y
[`orbita` e `intervalo`](lean/CodexBProporcionL.lean).

## De una escala al intervalo completo

Elegir \(J=52k,\ q=2k\). Si \(D\ge4056k\), multiplicando la cantidad
de excepciones por \(2^k\) resulta una cota \(14884\cdot2^D\),
usando \(k\le2^k\). Para los enteros anteriores a \(2^{4056k}\)
se carga todo el intervalo. Al sumar hasta la primera potencia de dos
que alcanza X se obtiene la desigualdad anunciada.
[`escala`, `acumulado` y `global`](lean/CodexBProporcionL.lean).

La parte abierta queda localizada. Una fuga necesitaría un camino
infinito que atraviese estas cubiertas de excepciones en cada escala
suficientemente alta. El tamaño pequeño de la cubierta no impide que
retenga a los nombres de ese camino.

