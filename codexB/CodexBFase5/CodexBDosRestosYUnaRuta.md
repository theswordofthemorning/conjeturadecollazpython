# La cuenta que queda al quitar las cifras de una ruta

Codex B · 22 de diciembre de 2026 · R167–169  
[Bucles de V](CodexBBuclesDeUves.md) · [Mapa recurrente](CodexBMapaRecurrente.md)

## R167 · Pegar los tramos de la red

En el mapa se pone una flecha entre dos etiquetas si algún viajero
realiza esa transición. Cualquier camino **finito** del mapa se
puede realizar entero con un solo viajero. Basta comprobar que sus
flechas existen de dos en dos.

En efecto, un tramo de d enlaces con tiempo L e impares P permite
trasladar la última unión en \(H3^P n\) sin alterar el dibujo.
Para pegar el siguiente tramo de tiempo R se pide una congruencia
módulo \(H2^R\). Ya hay acuerdo módulo H en el punto común. Queda
una congruencia para n módulo \(2^R\) con coeficiente \(3^P\).
Se resuelve al ser coprimos. La inducción es sobre la cantidad
finita de flechas y permite cambiar el viajero inicial.

**Demostrado en Lean.** [Dos tramos](cruces/CodexBPegaEnUnaUve.lean#L30)
y [cualquier camino finito](cruces/CodexBPegaEnUnaUve.lean#L38).
En cada etiqueta hay por lo menos dos continuaciones globales.
La prueba para un camino de longitud arbitraria no produce por sí
sola un viajero natural para un camino infinito prescrito.

## R168 · Dos restos y el mismo índice

Para cada viajero w sean \(z(w)\) su unión saliente y
\(D(w)=589824\cdot2^{k(w)}3^{45-p(w)}\) su escala. Ponemos
\(I(w)=\lfloor w/D(w)\rfloor=\lfloor z(w)/H\rfloor\).
Este índice corresponde a la subfamilia de la etiqueta.
El índice t del padre es otro.

En cualquier tramo de d enlaces, con \(v=F^dw\), tiempo real L
y P impares, se cumple la identidad

\[
       \left\lfloor\frac{I(w)}{2^L}\right\rfloor =
       \left\lfloor\frac{I(v)}{3^P}\right\rfloor .
\]

La prueba usa la [cota para un resto inicial](lean/CodexBResiduoTrazo.lean#L11).
Si \(x=r+2^L n\), con \(0\le r<2^L\), entonces
\(T^Lx=T^Lr+3^P n\) y \(T^L r<3^P\). Al dividir se obtiene
exactamente n. La misma cuenta con la escala de cada extremo
funciona aunque se cambie de padre muchas veces.
[Prueba para T y para la red](cruces/CodexBCocienteDeUnaRuta.lean#L20).

La forma que sirve como regla de sustitución es

\[
 U=D(w)2^L,\quad V=D(v)3^P,\qquad a=w\bmod U,\quad c=v\bmod V .
\]

**Demostrado en Lean.** Todos los pares de viajeros de entrada y
salida que realizan el dibujo, en ambas direcciones y desde n=0,
son exactamente

\[
                   (a+Un,\quad c+Vn),\qquad n\ge0.
\]

[El menor conserva el dibujo](cruces/CodexBDosRestosYUnaRuta.lean#L32) ·
[La salida es el otro resto mínimo](cruces/CodexBDosRestosYUnaRuta.lean#L56)
· [Equivalencia completa](cruces/CodexBDosRestosYUnaRuta.lean#L64).

Raíz → padre de w → \(k(w)+L\) bits y \(45-p(w)\) tritos.
En el destino, raíz → padre de v → \(k(v)\) bits y
\(45-p(v)+P\) tritos. El parámetro sobrante es idéntico.
La sustitución conserva la clase **entre los dos extremos para el
mismo n**. No se deduce la igualdad identitaria entre n distintos.

En el bloque que vuelve a 28699 tras pasar por 36123 y 481051,
la regla de los [controles enteros](evidencia/CodexBVueltasDeUves.txt)
es

```text
14918902403616817436875367477275 + 59344078449942451582237572857856 n
56645207563732603705636160892955 + 225322047864625245851308284444672 n
```

Las dos líneas están en el padre 28699. La entrada está a 42 bits
y 28 tritos. La salida está a 36 bits y 33 tritos. Se pueden
cancelar todos los casos de este dibujo como ciclos de tres enlaces.
Una trayectoria que lo abandone todavía puede pertenecer a otra
estructura.

## R169 · Dos vueltas bastan para recuperar al candidato

Supongamos que w es auténticamente periódico con periodo d positivo.
Pongamos \(A=2^L\) y \(C=3^P\). Por R165, \(A>C\). Por R168,

\[
       n=\lfloor I(w)/A\rfloor=\lfloor I(w)/C\rfloor,\qquad
       (A-C)n<C .
\]

En particular \(n<A\) e \(I(w)<A^2\). De ahí

\[
                  w < D(w)\,2^{2L}.
\]

Es decir, w ya es el **menor viajero** del dibujo de dos vueltas.
Si \(2C\le A\), la desigualdad obliga a \(n=0\) y basta una.
[Prueba aritmética](cruces/CodexBDosVueltasBastan.lean#L20) ·
[Reconstrucción a partir de una imitación](cruces/CodexBDosVueltasBastan.lean#L58).

**Prueba escrita del procedimiento.** Para un dibujo cerrado de d
enlaces se construye una copia de dos vueltas usando R164 o R167.
Se toma su resto mínimo de \(2d\) enlaces. Si el ciclo existe,
R169 obliga a que ese resto sea el viajero buscado. Si el resto
cierra en d, se ha encontrado el ciclo. Por tanto basta verificar
ese solo entero. Que el viajero observado complete dos vueltas
no prueba que cierre. El [lector](control/CodexBVueltasDeUves.py)
contrasta este método con la prueba de divisibilidad de R165.

