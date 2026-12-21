# Leonas y Ratón · El mismo entero en todos los cortes

F4-57 a F4-59 y F4-63 a F4-64 · 19 de diciembre de 2026 · [Estado](ESTADO.md)

Escribimos \(T(n)=n/2\) en el par y \((3n+1)/2\) en el impar. La fecha
cero es la entrada, se continúa después del 1, y \(w_j\) cuenta impares
en las posiciones \(0,\ldots,j-1\). Un socio de \(n\) en esta nota es
un \(0<m<n\) con \(T^j n=T^k m\) para ciertos \(j,k\ge0\). Un
descenso exige \(k=0\). La equivalencia de reunión con el mapa clásico
se usa con relojes libres.

## Qué había dentro del resto

Un padre es \(P_r(t)=r+589824t\), \(t\ge0\), con \(r\) en la
[lista de 6800](../zorro20261213/padres_tres_20261215.txt).
Cada casilla de \(K\) bits agrupa todos los \(t\) de un mismo resto
módulo \(2^K\). La [garantía anterior](../zorro20261213/cruce20261218/SUBFAMILIAS.md)
supera el 99,9999 % dentro de **cada** padre a fecha 389. Se garantiza
socio, no el tiempo para llegar a 1.

Aquí se aplica la condición necesaria más fina
[con signo](../zorro20261213/cruce20261218/lean/Rastros.lean).
Desde \(j=16\) se exige \(w_j\ge c_j=\lfloor4961j/7863\rfloor+1\).
Con igualdad se pide que el primer sitio de resto 1 módulo 3 a
partir de \(j\) sea impar. Mientras el resto es 2 la petición
se conserva. Si al llegar al corte todavía se pide el signo, se
acepta el estado. Se lee el peso final pero se omite la paridad
de ese sitio. El bit siguiente no se anticipa.

En el [recuento exacto](evidencia/57.csv), dos recorridos opuestos
de los estados por peso, resto y petición dan la misma tabla.
En el peor de los once grupos quedan menos de 0,788 casillas por
millón. En el piloto \(P=P_{212383}\), \(T^{16}P(t)=574085+3^{13}t\)
y \(w_{16}=11\). Quedan aproximadamente 8,4632 por mil millones,
unas \(1,6283\cdot10^{104}\) casillas módulo \(2^{373}\).
Cada una agrupa infinitos enteros. La fracción de casillas puede
tender a cero aunque algún entero fijo quede siempre.

## Dos plazos para el piloto

Fijamos \(0\le t_0<2^{32}\). Al continuar la lectura se ponen a
cero los bits que faltan, sin cambiar ese entero.

| Prueba | Superan el corte de 389 | Primera fecha que deja vacía la lista | Familia que queda cubierta, \(q\ge0\) |
|---|---:|---:|---|
| [Criba con signo](evidencia/58.csv) | 35 | 494 | \(P(t_0+2^{478}q)\) tiene socio |
| [Descenso estricto](evidencia/63.csv) | 65 | 501 | \(P(t_0+2^{485}q)\) baja a más tardar en 501 |

El primer superviviente de la criba en esta muestra es \(t_0=98293300\).
Su origen es \(57975747591583\), su imagen en 389 es
\(8767821995165740\), y en 411 llega a \(41145572741234\).
En el rectángulo \(0\le j<411,\ 0\le k\le75\) se descartó
[todo socio](evidencia/visita75.txt). Para verificarlo se buscan
antecesores \(2z\) y, si \(z\equiv2\bmod3\), \((2z-1)/3\).
Si el último salto fue desde el mismo sitio que el del origen, ya
se vio el encuentro un paso antes. Desde un múltiplo de tres sólo
se dobla. Con \(d\) pasos disponibles se corta si
\(z\ge\lfloor n(3/2)^d\rfloor\), pues \(T^i(m)+1\le(3/2)^i(m+1)\)
para cada \(i\le d,\ m<n\). El reloj 75 limita sólo esta búsqueda.

El caso extremo para ambas filas es \(t_0=1744070623\).
Permanece en la criba hasta 493. Su primer descenso es de
\(1028694711352735\) a \(925923636826966\) en 501. Por tanto 494 es
el plazo justo **de la criba** para esta muestra, y 501 el del
descenso. El primero no asegura que el encuentro tarde 494 pasos.

## Prueba de la prolongación y alcance de los programas

Para la fila del signo, [ColaCeros.familia](lean/ColaCeros.lean)
usa la periodicidad de la prueba de \(K\) bits y su necesidad
para los mínimos. Para la segunda, [PlazoPiloto](lean/PlazoPiloto.lean)
prueba por inducción que, si no ha habido descenso hasta \(j\),
\[
 2^j 212383^{w_j} T^j(n) \le 637150^{w_j}n .
\]
Para \(1\le j\le501\), \(v=\lfloor4961j/7863\rfloor\), se verifica
en el núcleo \(637150^v<2^j 212383^v\). Por tanto un fallo en el peso
asegura algún descenso hasta esa fecha. El peso no cambia al añadir
un múltiplo de \(2^j\) al origen. Para los 65 casos restantes,
[DescensosPiloto](lean/DescensosPiloto.lean) verifica directamente
la bajada de la tabla y la eleva a todo \(P(t_0+2^{j-16}q)\),
pues la pendiente \(3^{w_j}\) es menor que \(2^j\). El núcleo
verifica además que el ejemplo de 501 no baja antes.

**La exhaustividad de las dos tablas sobre \(2^{32}\) parámetros es
un cálculo externo.** La hipótesis `fila` de `plazo` es que se detectó
el fallo de peso o se está en la lista. [Primera vía](control/ceros.cpp)
bifurca por bits bajos y aplica la barrera en cada paso, con o sin
signo. [Segunda vía](control/bloquesCeros.cpp) conserva más candidatos,
compara por bloques de 13 y deja el filtro completo a Python.
En ambas se remite todo riesgo de desborde a enteros arbitrarios.
[Signo](control/ceros.py) compara lectura hacia delante y desde el
final. [Descenso](control/descensosPiloto.py) compara los relojes de
\(T\) y del mapa clásico e identifica la tabla literal de Lean.

## Lo que falta para todos los parámetros

[ColaCeros.criterio](lean/ColaCeros.lean) demuestra
\[
 \text{Collatz}\quad\Longleftrightarrow\quad
 \forall B\in\mathbb N\ \exists K\ \forall r\in\text{padres}\
 \forall\,0\le t<B,\quad \mathrm{ciclo}(r,t,K)=\mathrm{none}.
\]
Si todos llegan a 1, después se alternan 1 y 2, con proporción de
impares \(1/2\). La barrera termina por superarla. Se toma un máximo
finito de las fechas necesarias. A la inversa, un mínimo distinto de 1
daría un mismo \(r,t\) que sobrevive a todo corte, incluso con
\(B=t+1\). El ensayo cubre un solo \(B\) y un solo padre. Ningún
padre se retira. Véase el [control de fechas](FECHA_COMUN.md#reproducción).
