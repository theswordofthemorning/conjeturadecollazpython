# Vicuñas y Leonas · A quién se conserva al añadir capas

Codex B · Fase 5 · 21 de diciembre de 2026 · [Inicio](README.md)

**Resultado.** Se fija cualquier entero positivo y se le deja avanzar. A cada
paso se buscan todos los orígenes que alcanzan su posición en ese mismo
número de pasos y con el menor precio inverso. Llega un momento en que
**la lista entera de ganadores se queda fija**. Se incluyen todos los
empates. Vale aunque la trayectoria que se sigue nunca se repita.

La fecha puede depender del viajero. Ver que la lista se repite unas cuantas
veces no certifica que ya sea definitiva. El resultado tampoco identifica al
viajero con el ganador. Esta última cautela afecta directamente a la idea de
[agrupar generaciones](../../papers/fase4_20261220/PATRONES.md).

## El cruce

La [pregunta de Omar](../../fase5.md#las-tres-preguntas) pide conservar la
identidad al cambiar de escala. En el [mapa de aportaciones](../../MapaDeAportacionesEInvestigaciones.md)
se juntan aquí la rama de Perdices, la igualdad identitaria de Ratón y la
pregunta de El Zorro sobre la elección del socio. En
[Complex](../../depuracion/mapa20261011/MapaDependenciasComplex.html) el enlace
\(\texttt{fase4_inversa}\to\texttt{fase4_flujo}\) remite a
[F4-105](../../depuracion/fase4_20261218/INVERSA.md) y
[F4-107, apartado B](../../depuracion/fase4_20261218/FLUJO.md).
Allí se comparan precios y se toman supremos por grupos de reloj igual.
Aquí se prueba la estabilización **exacta**, incluido quién gana en cada
grupo, sin decidir el tipo de trayectoria.

Para todo positivo seguimos el atajo \(T(x)=x/2\) en pares,
\(T(x)=(3x+1)/2\) en impares, también después de 1. Contamos los impares
de las entradas, sin incluir el extremo, mediante \(w_d\). Para
\(d=0,1,\ldots\) usamos la notación de F4-105
\[
 V_d(z)=3^{w_d(z)}z,\qquad M_d(y)=\min_{T^dz=y} V_d(z),\qquad
 A_d(x)=\{z:T^dz=T^dx,\ V_d(z)=M_d(T^dx)\}.
\]
Aquí \(V_d\) es un precio. Los vértices de la copa se refieren al mapa
clásico en que el impar va a \(3x+1\). Una llegada con T equivale a una
reunión clásica para algún par de relojes libres. El reloj igual en esta
nota siempre se mide en T.

## Demostración de la estabilización

**Lema de las entradas altas.** En un recorrido \(u\) de longitud \(i\)
que llega por primera vez a su extremo y cuyas entradas son todas al
menos \(32^{9280q}\), con \(q\) entero positivo, vale
\[
 (q-1)\,2^i T^i u\le q V_i(u).
\]
Es [PrecioCamino.alta](../../depuracion/fase4_20261218/lean/PrecioCamino.lean).
Solo usa las cotas de recíprocos de
[ColaTreinta](../../depuracion/fase4_20261218/lean/ColaTreinta.lean).
El producto \(P_i(u)=2^i T^iu/V_i(u)\) multiplica un factor
\(1+1/(3t)\) por entrada impar \(t\) y un factor 1 por par.

**Fuga.** Si la órbita de \(x\) es inyectiva, el extremo de cada llegada
a \(T^d x\) se visita por primera vez. Repetirlo lo haría periódico.
Tras el primer impar existe un \(q>1\) fijo con \(P_d(x)>q/(q-1)\)
para toda fecha posterior. Por optimalidad \(P_d(z)\ge P_d(x)\) si
\(z\in A_d(x)\). Cada ganador debe visitar algún \(r<32^{9280q}\)
en una fecha \(i<d\). Para cada \(r\) hay a lo sumo un desfase
\(b-a\) con \(T^a r=T^b x\), por inyectividad. Aquí ese desfase es
\(d-(d-i)=i\). Hay finitos \(r\), luego las fechas \(i\) están acotadas
y también \(z\le 2^i r\). En Lean se reutiliza
[LeyInversa.tarde](../../depuracion/fase4_20261218/lean/LeyInversa.lean).

**Ciclo.** Tomar un múltiplo \(L\) del periodo con
\(2\cdot3^{w_L(y)}<2^L\) para todo punto \(y\) del ciclo. Existe porque
cada vuelta contiene un impar, de modo que su producto supera 1.
Fijar \(R\) mayor que los puntos del ciclo y al menos \(32^{9280\cdot2}\).
Una vez que \(y=T^d x\) está en el ciclo, tomar cualquier ganador \(z\).
Sea \(i\le d\) la primera visita por debajo de \(R\), digamos a \(r\).
El prefijo hasta \(r\) cumple \(2^i r\le 2V_i(z)\).

Si \(i\ge L\), reemplazar ese prefijo por \(i-L\) pasos pares desde
\(2^{i-L}r\), conservar el tramo desde \(r\) hasta \(y\) y gastar los
\(L\) pasos restantes dando vueltas desde \(y\). La razón entre el
nuevo precio y el anterior es
\[
  \frac{3^{w_L(y)}2^{i-L}r}{V_i(z)}
      \le\frac{2\cdot3^{w_L(y)}}{2^L}<1.
\]
Contradice el mínimo. Luego \(i<L\) y \(z<2^L R\).

**Cierre común.** Queda una lista finita de posibles orígenes para todo
plazo suficientemente largo. Entre los que alguna vez se sincronizan con
\(x\), esperar hasta que todos lo hayan hecho. Al prolongar un paso, todos
sus precios se multiplican por el mismo factor, 1 o 3. El orden y los
empates se conservan. Así, para algún \(D=D(x)\) y todo \(d\ge D\),
\[
 A_d(x)=A_D(x),\qquad
 M_d(T^d x)=3^{w_{d-D}(T^D x)} M_D(T^D x).
\]

**Demostrado en Lean.** [CodexBFijo.lean](lean/CodexBFijo.lean),
`acotados_fuga`, `entra_pronto`, `acotados_ciclo`, `estabiliza`, `paso_fijo`.

## Qué se conserva y qué certifica una V

Decimos que \(z\) es óptimo si \(V_d(z)=M_d(T^d z)\) para todo \(d\).
No es el «permanente» de fase 3, que ordena pendientes y admite relojes
distintos. Escribimos \(x\simeq z\) cuando \(T^i x=T^i z\) para algún
**mismo** \(i\). Llamamos fase a cada grupo de este tipo. En una clase
de reunión con relojes libres puede haber varias fases.

El conjunto definitivo \(S(x)\) es exactamente el de los óptimos
sincronizados con \(x\). Una mejora estricta de un prefijo seguiría siendo
estricta al prolongarlo. Por eso cada ganador definitivo es óptimo desde
el principio de su propio recorrido. La recíproca se obtiene desde el
instante en que se sincronizan. En particular
\[
 x\simeq z\quad\Longleftrightarrow\quad S(x)=S(z)
 \quad\Longleftrightarrow\quad S(x)\cap S(z)\ne\varnothing .
\]
Para el último sentido se prolongan ambas sincronizaciones hasta la
mayor de las dos fechas. Esta observación no requiere esperar al límite
para certificar una reunión concreta. Si dos listas finitas de fechas
diferentes comparten un origen, hay una reunión con relojes libres
por transitividad. Para deducir el sentido contrario general hay que
permitir desplazar una trayectoria respecto de la otra.

Si \(2z\) es óptimo, \(z\) también lo es. Una mejora desde \(z\) se
podría preceder de un paso par. Al quitar las potencias de dos a cualquier
ganador definitivo se obtiene un **impar óptimo en la misma clase de
reunión**. Su V clásica es \(3z+1\) si \(z\) denota ese impar.

En la clase del 1 los únicos óptimos son 1 y 2. En efecto,
\(V_2(t)\ge3T^2t\), con desigualdad estricta para \(t>2\), por los
cuatro pares de paridades. Al concatenar resulta
\(V_{2k}(t)\ge 3^kT^{2k}t\), estrictamente para \(k>0,t>2\).
Los propios 1 y 2 empatan la cota en los plazos pares y por prefijos
ganan en todos. Un \(t>2\) que llegue al ciclo pierde en cualquier
plazo par positivo posterior frente al propio punto del ciclo.

**Demostrado en Lean.** [CodexBRelevo.lean](lean/CodexBRelevo.lean),
`equivalencia`, `representante`, `optima_raiz`, `solo_raiz`, `impar_cercano` y `criterio_impar`.
En consecuencia, Collatz equivale a que el único impar óptimo sea 1.
Si \(m\) fuera el menor contraejemplo, el impar óptimo obtenido dentro
de su clase sería al menos \(m\). **No se ha demostrado que sea \(m\).**

**Alcance en el árbol.** Raíz completa, sin bits ni tritos añadidos.
Aplica a un miembro fijo de cualquier padre y de cualquier subfamilia.
La restricción a los 6800 restos atañe al mínimo físico de una clase
ajena. No se traslada a los ganadores sin un argumento adicional.
