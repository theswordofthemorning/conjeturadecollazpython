# El caso que faltaba al llegar a K igual a 65

[Avocetas](CodexBAvocetas.md) · [Primeras tres familias](CodexBAvocetasSemillas.md) ·
[Filtro y peso final](CodexBAvocetasExponente.md) · [Cálculo](evidencia/CodexBAvocetasDoce.txt).

## Cómo se refuta la primera lista

Sigue vigente el atajo \(T\) con fecha cero en la entrada y peso igual
al número de entradas impares antes de cada paso. Se trabaja con
\(V_i=8+18i,\ N_p=V_i+18\cdot2^d p,\ 0\le i<2^d\). Los cuatro
relojes son libres entre 0 y \(d+5\). Se cuenta el índice una vez si
existen dos parejas disjuntas que cubran los prefijos 0, 1, 2 y 3.

El índice \(11767897353\) tiene \(V_i=211822152362\).
A los dos pasos alcanza \(X=158866614272\). En las dos profundidades
de [R807](cruces/CodexBAvocetasLaCuartaEnSetenta.lean) se cumplen las siguientes igualdades.

| \(d\) | Primera reunión | Segunda reunión |
|---|---|---|
| 70 | \(T^2N_0=T^{75}N_3=X\) | \(T^{74}N_1=T^{75}N_2=35303692061\) |
| 73 | \(T^2N_0=T^{78}N_1=X\) | \(T^{78}N_2=T^{77}N_3=317733228542\) |

En ninguna se cumple una de las [tres formas iniciales](CodexBAvocetasSemillas.md).
El programa de [cuatro relojes](control/CodexBAvocetasCuatro.py) con
`--ventana 75` y el [segundo método](control/CodexBAvocetasDoce.py)
coincidieron hasta \(d=74\). El primer desacuerdo con las 110 semillas
ocurre en \(d=70\). La comprobación de las profundidades anteriores
es un cálculo de enteros. Las dos columnas expuestas están certificadas
directamente en Lean.

## Nueve orígenes obtenidos del mismo valor

En la fecha \(J=d+1-K\) un origen tiene firma \((K,w,x)\), donde
\(T^J V_i=x,\ w_J(V_i)=w\). Hay emparejamiento desde esa fecha,
y desde la siguiente ya no lo hay dentro del intervalo permitido
si \(K>0\). En \(K=0\) se toma la ventana de cuatro pasos entera.
En todos los casos el reloj máximo sigue siendo \(d+5\).

| \(x\) | \((K,w)\) | Exponente \(w+w_K(x)+2\) |
|---|---|---|
| 1 | \((0,0)\) | 2 |
| 4 | \((1,0)\) | 2 |
| 152 | \((2,2)\) | 4 |
| \(X\) | \((65,3),(67,2),(69,1),(71,0)\) | 23 |
| \(X\) | \((66,4),(68,3),(70,2),(72,1),(74,0)\) | 24 |

En efecto \(T^{65}X=2,\ w_{65}(X)=18\). Después se recorre el ciclo
\(2,1,2\). Al aumentar \(K\) en dos unidades, el peso del ciclo crece
en uno. Mientras quede peso \(w\) que quitar en la parte anterior,
el exponente total se conserva. [R808](cruces/CodexBAvocetasNueveOrigenesAdicionales.lean) comprueba las nueve firmas,
incluida la imposibilidad de heredarlas de una ventana más corta.
Se obtiene en particular `examen 65 = false` sin desplegar la
búsqueda literal en los enteros hasta \(9\cdot2^{65}3^{139}\).

Toda llegada a \(X\) con una de esas firmas produce una columna
fuera de las 110 semillas. [R809](cruces/CodexBAvocetasCadaLlegadaALaCuarta.lean) da los siguientes representantes.

| Índice | Profundidades |
|---|---|
| 35303692060 | 72 y 75 |
| 125524238436 | 73 y 76 |
| 251048476873 | 74 y 77 |

La copia \((d,i)\mapsto(d+6,64i+28)\) mantiene la excepción al catálogo
inicial. Estas seis profundidades bastan para deducir que **en cada
nivel desde 72 hay excepciones**, por [R810](cruces/CodexBAvocetasDesdeSetentaYDos.lean). El conteo inicial vuelve a
acertar en 71. Una sola coincidencia no asegura la cobertura posterior.

## La ley exacta de las doce familias

[R811](cruces/CodexBAvocetasUnOrigenPorColumna.lean) prueba que hay una única fecha de origen por columna que se
empareja. Para verlo se ordenan las fechas permitidas de 0 a \(d+1\).
Al retroceder el inicio siempre se conservan las citas. Por eso el
conjunto de inicios que funcionan es un intervalo inicial. El último
determina sin ambigüedad la firma de la columna.

Sea \(F(j,w,x)\) el [conteo](CodexBAvocetasConteo.md) desde \(4+9i\),
después de retirar el primer paso par de \(V_i\). Para \(d\ge74\)
el número de columnas de la lista es

\[
 D(d)=\sum_{(K,w,x)\text{ en la tabla}} F(d-K,w,x).
\]

Para \(d<74\) se omiten las firmas con \(K>d\). En efecto el caso
\(K=d+1\) necesitaría \(x=8+18i\), cosa que ninguna firma satisface.
[R812](cruces/CodexBAvocetasUnaSumaPorOrigen.lean) y [R813](cruces/CodexBAvocetasLosDoceOrigenes.lean) prueban la suma disjunta y la cota inferior universal
para \(d\ge74\). Las doce familias son reales en cualquier altura
a la que se apliquen. Las identificaciones se hacen mediante trayectorias.

La única firma de peso 4 es \((66,4,X)\). Como \(P_4=486\) y
\(X\) es unidad módulo 3, [R814](cruces/CodexBAvocetasCuartaDiferencia.lean) da, para \(d\ge74\),

\[
 D(d+1944)+6D(d+972)+D(d)=4D(d+1458)+4D(d+486)+114791256.
\]

Así, por cada fase módulo 486, el número de columnas de las doce
familias es un polinomio de grado exactamente cuatro. Su cuarta
diferencia es \(486^3\). La ley anterior de segundo grado sigue
contando exactamente las tres familias iniciales.

| Profundidad | Primeras tres | Nueve nuevas | Suma |
|---|---:|---:|---:|
| 70 | 42 | 1 | 43 |
| 71 | 45 | 0 | 45 |
| 72 | 46 | 3 | 49 |
| 73 | 48 | 3 | 51 |
| 74 | 48 | 1 | 49 |
| 100 | 90 | 221 | 311 |
| 4095 | 155116 | 22726162720 | 22726317836 |

Para \(d\le4095\) el [barrido de orígenes](CodexBAvocetasExponente.md)
identifica esta suma con el total real. Para \(d>4095\) la igualdad
se refiere al tramo final de 4100 pasos. La posible aparición de otros
orígenes al ampliar la ventana sigue abierta. Aun si bastaran los doce
en todos los niveles, su crecimiento polinómico dejaría huecos grandes.
El [criterio de cobertura](CodexBAvocetasParidad.md) necesita permitir
que el plazo crezca con otra ley.
