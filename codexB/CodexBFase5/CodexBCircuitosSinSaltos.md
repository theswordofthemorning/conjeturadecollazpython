# Un regreso expansivo de principio a fin en cada nivel

Codex B · Fase 5 · R227–237 · 22 de diciembre de 2026  
[Cinco letras](CodexBCincoLetras.md) · [Primeros circuitos](CodexBRegresosAD.md) · [Dos copias](CodexBDosCopias.md) · [La lectura de tres letras](CodexBTresLetras.md)

## Respuesta a la propuesta de Omar

Una fuga tendría que exhibir, a **cada precisión finita**, un mismo tramo que vuelve a un dibujo con mayor altura y reaparece arbitrariamente tarde, con todos sus enlaces en el orden real. Recíprocamente, que esto se cumpla para todas las precisiones en un mismo viaje basta para que ese viaje escape. [Equivalencia en Lean](cruces/CodexBEscapeEnUnSoloRecorrido.lean).

La elección del tramo puede cambiar al aumentar la precisión. Reaparecer significa encontrar nuevas copias completas en posiciones arbitrariamente tardías. Puede haber otras rutas entre dos apariciones. Repetir el mismo bloque de manera indefinida **sin intervalos** sería una condición diferente y mucho más fuerte.

## Qué observa cada nivel

Se usa el atajo T, con división por dos incorporada en la operación impar. U es el primer regreso positivo a los sitios de resto 2 u 8 módulo 9. Toda entrada positiva tiene un sitio de su misma clase por [la proyección del mapa](cruces/CodexBMismoViajeEnCincoLetras.lean). En un padre basta partir de \(T^2(P_r(t))\), sin fijar bits ni tritos.

En el nivel b se leen \(b+1\) letras en cada posición. Hay \(K=5\cdot4^b\) dibujos. Un tramo de d enlaces empieza en un sitio y y termina en \(U^d y\). Su reloj L cuenta pasos de T y P cuenta salidas impares. Se considera expansivo si \(3^P>2^L\). Entonces \(U^d y>y\) para y positivo.

### Tres condiciones equivalentes, para un mismo sitio inicial w

1. La órbita de w no repite ningún entero.
2. Para cada b hay alguna pareja de posiciones \(i<j\) con el mismo dibujo y con \(U^i w<U^j w\).
3. Para cada b se puede fijar una palabra de \(d+b+1\) letras que empieza y acaba con el mismo dibujo, tiene pendiente expansiva en los d enlaces y aparece arbitrariamente tarde en la órbita. Se admite una cota para d dependiente sólo de b.

Una sola pareja del apartado 2 exige una separación entre alturas de al menos \(9\cdot2^L\), con L ahora el tiempo de los b enlaces del dibujo. En particular exige que una altura supere \(9\cdot2^b\). Si hay tales parejas en niveles arbitrariamente grandes, la órbita es ilimitada. La determinación del sucesor excluye que una órbita ilimitada repita. La parte difícil es obtener 3 desde 1.

## R227–231 · De finitos vértices a una condición sobre todos los niveles

Primero se dejan los enlaces que ocurren arbitrariamente tarde, sin exigir que aparezcan seguidos. En cualquier cola en que todo enlace sea recurrente se toma el menor sitio de cada dibujo presente. Se avanza un paso de U y se vuelve a elegir el mínimo del dibujo de llegada. Esta operación f siempre cumple \(f(y)\le U(y)\).

Por las [ocho filas](cruces/CodexBOchoFilas.lean), en un paso con relojes \(l,p\),

\[
                3^p y\le2^lU(y)\le3^p y+8 .
\]
Al componer d pasos y las sustituciones por mínimos queda
\(2^L f^d(y)\le3^P y+16^d\).
El error crece en cada etapa a lo sumo por un factor tres más una contribución de ocho veces la potencia de dos acumulada. [Demostración](cruces/CodexBErrorDeOchoUnidades.lean).

Si se vuelve a y y \(y>16^d\), esa vuelta debe expandir. En una fuga, para cada b se puede escoger una cola entera por encima de \(16^K\). Los mínimos forman un circuito simple de a lo sumo K enlaces. Algún reemplazo es estricto o el propio viaje ya habría cerrado. [Todos los anchos](cruces/CodexBCircuitosSinLimiteDeLetras.lean).

Al revés, si en un circuito expansivo cada dibujo tuviera una única altura en toda una cola, los enlaces de esa vuelta podrían realizarse por los enteros mismos. Al multiplicar \(3^p y\le2^lU(y)\) se obtendría \(3^P\le2^L\). Por tanto en toda cola hay dos alturas separadas al menos \(9\cdot2^b\) en algún dibujo. [Lean](cruces/CodexBSiElCircuitoSeRealiza.lean).

### El orden de las elecciones

| Condición en el grafo de enlaces recurrentes | Consecuencia equivalente |
|---|---|
| Para cada viaje existe algún nivel sin circuito simple expansivo | Toda órbita acaba en un ciclo |
| Existe un nivel común sin esos circuitos para ningún viaje | Hay finitas clases identitarias y toda órbita acaba en un ciclo |
| Existe un techo M común que cada órbita acaba respetando para siempre | La misma condición de la fila anterior |

La primera condición deja a cada viaje elegir su precisión. La segunda equivale también a la existencia de una [longitud común en la red funcional de 45](CodexBMapaRecurrente.md). Si en el nivel b faltan esos circuitos en un viaje, toda cola del viaje vuelve a un sitio de valor a lo sumo \(16^K\). [Orden de los cuantificadores](cruces/CodexBNivelQueDetieneLosCircuitos.lean) · [Techo común y red de 45](cruces/CodexBUnaResolucionParaTodos.lean). La existencia de un nivel común sigue abierta.

## R232–235 · Obligar a que la vuelta se vea seguida

Se colorea cada posición por su dibujo de \(b+1\) letras. Desde un mínimo x de una cola se escribe la altura entera de cada posición como

\[
            r_i=\lfloor\log_2((U^ix)^D)\rfloor-\lfloor\log_2(x^D)\rfloor .
\]

El cálculo en Lean usa logaritmos enteros. La altura empieza en cero, sigue no negativa y a cada paso gana como máximo D. Supongamos que al repetir un color nunca se regresa más alto. Entonces ninguna posición supera \(DK\), pues para superar el récord se necesita un color nuevo.

En cada bloque de K enlaces hay dos posiciones con el mismo color. Se elige una pareja en cada bloque, permitiendo que bloques vecinos compartan un extremo. Si todos esos regresos cortos quitan al menos una unidad de altura, las parejas elegidas gastan combinaciones distintas de color y altura inicial. Sólo hay \(K(DK+1)\) combinaciones. Al cabo de
\[
                 B(K,D)=K\,[K(DK+1)+1]
\]
enlaces la suposición es insostenible. [Lema combinatorio en Lean](cruces/CodexBPresupuestoDeColores.lean).

* Para una fuga, en una cola por encima de \(2\cdot16^K\) sirve \(D=2\cdot3^K\). Si en d enlaces, \(1\le d\le K\), se baja de y a z, por la fórmula con error se obtiene \(z\le2\cdot3^K(y-z)\), luego \(2z^D\le y^D\) por el binomio. [Escala](cruces/CodexBEscalaParaLosRegresos.lean) · [Retorno a mayor altura](cruces/CodexBMismoDibujoMasArriba.lean).
* Cuando \(K<1636\), para **cualquier** viaje que evite el 1 sirve \(D=1636\), incluso antes de saber si es un ciclo grande. En un regreso corto contractivo, \(2593P<1636L\) por [R191](cruces/CodexBPendienteDeLosSitios.lean). De ahí el descenso de al menos un nivel. Si las alturas son iguales habría un ciclo corto ya excluido. [Prueba](cruces/CodexBRetornoAscendenteAcotado.lean).

La cota cuenta desde el mínimo de una cola. No proporciona la fecha a la que se alcanzará ese mínimo. Para ventanas pequeñas hay [plazos mucho mejores](CodexBTresLetras.md).

## R236–237 · Fijar la misma palabra para las apariciones posteriores

En una fuga, una vez fijada la cota B del apartado anterior se puede tomar una cola por encima de \(16^B\). En ella el ascenso encontrado tiene que ser expansivo por la cota del error. Hay finitas palabras de \(B+b+1\) letras. Se toma la cola posterior a todas las apariciones finales de las que dejan de verse. El bloque encontrado en ella, recortado a \(d+b+1\) letras, se repite arbitrariamente tarde. Conserva ambos relojes y la coincidencia de los dibujos aun si se solapan. [Construcción](cruces/CodexBVueltaRealEnCadaNivel.lean) · [Equivalencia](cruces/CodexBEscapeEnUnSoloRecorrido.lean).

## Recuento que vigila la interpretación

Raíz → 6800 padres → sólo \(t=0\). Todos sus recorridos llegan al sitio 2. Aun así, 5504 muestran al menos un retorno expansivo de cinco letras y tres muestran uno de diecisiete. En el padre 459759, las posiciones 15 y 16 desde \(T^2w\) comparten diecisiete D y las alturas son 2359295 y 3538943. Los dibujos se solapan. Una presencia, incluso en muchas ventanas, sigue siendo compatible con el final en 1.

[Recuento exacto](evidencia/CodexBRetornosConsecutivos.txt) · [Control en Python](control/CodexBRetornosConsecutivos.py). Se lee la continuación constante en 2 para completar las últimas ventanas, y se exige que ambas alturas comparadas sean anteriores a esa llegada.

