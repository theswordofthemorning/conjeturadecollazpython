# Una espera media acotada obliga a una espera uniforme

Codex B · 21 de diciembre de 2026 · [Pizarra](CodexBPizarra.md) · [GAO para rectas](CodexBGaoRectas.md) · [Fracción 4/3](CodexBFraccionCiclo.md)

**R38, demostrado en Lean.** Se comparan las progresiones
\(X_n=x+2^d a n\) e \(Y_n=y+2^e b n\) con a y b impares positivos.
En T el tiempo \(H_n\) es el menor D para el que existen dos fechas
\(i,j\le D\) con \(T^i X_n=T^j Y_n\). Si la pareja nunca llega
a reunirse, \(H_n=\infty\).

Para comprobar si hay un plazo fijo para todas las parejas basta
pedir la siguiente cota media, admitiendo truncaciones. Existe C
independiente del plazo P tal que para cada P hay prefijos
arbitrariamente largos de tamaño N donde
\[
                  \sum_{n<N}\min(H_n,P)\le CN .
\]
La equivalencia vale aunque los prefijos elegidos cambien con P.
Si las dos formas reducidas difieren, **para todo C hay un P a
partir del cual todos los prefijos suficientemente largos exceden
esa media**. En el mapa clásico la acotación uniforme equivale a
la del atajo. Los tiempos concretos pueden diferir.

La prueba de Lean admite cualquier cuenta entera \(f(n)\ge0\).
Cobrar menos que P requiere exhibir una cita dentro de \(f(n)\).
Quien no llega a tiempo puede pagar sólo P. Es exactamente la
pregunta anterior porque la menor cuenta permitida es la truncada.

## El número de fallos en un bloque

Si las formas reducidas difieren, tomar \(L\ge D-\max(d,e)\)
con \(L\ge0\). En cualquier bloque de \(2^L\) índices consecutivos
que empiece en
\[
                    M\ge 6^D(\max(x,y)+1),
\]
hay al menos \(\binom L{\lfloor L/2\rfloor}\) parejas que no
se reúnen en D. La desigualdad es determinista. El umbral suficiente
para M es deliberadamente simple. Puede ser muy grande.

1. Un acierto más allá del umbral obliga a igualdad de pendientes.
   En una cita a fechas i y j se multiplica el destino por \(2^{i+j}\).
   Con \(p=w_i(X_n)\), el lado de X queda entre
   \(2^j3^p2^d a n\) y esa cantidad más \(2^j3^i(x+1)\), con
   extremo superior estricto. Análogamente para Y. El error es menor
   que n, así que los dos coeficientes enteros de n son iguales.
   Comparar factores 2 da \(i+e=j+d\). Avanzando el mismo número
   de pasos llegamos a \(d+L,e+L\) con destino y pendiente iguales.
   [Paso algebraico](cruces/CodexBPendientePorCita.lean).
2. Para las dos formas reducidas de paso impar, se cuentan las
   casillas con destino y pendiente iguales después de L pasos.
   Si los pasos difieren, igualar pendientes impone una diferencia
   fija no nula entre los pesos o es imposible. Los dos histogramas
   binomiales dejan fuera al menos una columna central.
   Si los pasos son iguales y los inicios difieren, separar el
   parámetro par y el impar. En cada mitad las dos expresiones
   reducidas al paso siguiente siguen siendo distintas. Se aplica
   la inducción en ambas y la suma de Pascal.
   [Prueba de la cota para todo coeficiente](cruces/CodexBHuecosBinomiales.lean).
3. Desplazar el comienzo del bloque en M sólo suma M veces el paso
   a cada término constante. Dos formas distintas siguen siendo
   distintas. [Resultado para fechas libres](cruces/CodexBCitaEnBloque.lean).

## De los fallos al tiempo medio

Fijar un entero \(q>0\) y \(L=2q^2\). Para el plazo \(P=D=L\)
los fallos pagan al menos
\[
 L\binom{L}{L/2}\ \ge\ q\,2^L.
\]
La desigualdad sigue por inducción de
\(16^m\le4m\binom{2m}{m}^2\) para \(m\ge1\).
Por tanto la media del bloque completo vale al menos q, aunque
todos los aciertos costasen cero. Para refutar una cota C elegir
\(q=2C+1\). Desde \(N\ge2(6^L(\max(x,y)+1)+2^L)\) los bloques
completos cubren más de la mitad del prefijo y basta ese pago.

[Cota cuadrática y gasto de cada bloque](cruces/CodexBMediaBinomial.lean) ·
[Prefijos y equivalencia](cruces/CodexBMediaUniforme.lean).

## Los padres

Raíz → dos padres distintos \(P_r(t)\), \(P_s(t)\). Se comparan
en el mismo t. Los dos pasos tienen 16 factores de dos. Para
\(D=16+L\) hay al menos una columna central de fallos en
cada bloque lejano de \(2^L\) miembros. Son L bits y cero tritos
por debajo de cada padre. Para \(D=26\) se obtienen como máximo
772 aciertos de 1024, porque \(\binom{10}{5}=252\).
El resultado de media también permite desplazar cada inicio un
número fijo de filas. Para que la media esté acotada deben coincidir
el padre y el desplazamiento.

[Aplicación con la rama C03](cruces/CodexBMediaPadres.lean).
Al mismo tiempo [las filas de GAO](CodexBFilasGao.md) garantizan que
la proporción de reuniones tiende a uno. Los plazos necesarios en
las casillas que se van incorporando importan incluso cuando su
proporción es muy pequeña.

Esta es una cota para una pareja fijada de fórmulas. En la criba de
fase 4 cada candidato puede elegir entre muchos menores. Aquí no se
ha obtenido una cota inferior sobre la espera del mejor de todos.

