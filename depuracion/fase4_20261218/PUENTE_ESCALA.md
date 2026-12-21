# Hormigas y Vicuñas · Enlazar progresiones al doblar la escala

[Hormigas](HORMIGAS.md) · [La clase y el reloj](CLASE_Y_RELOJ.md) ·
[Control](control/comprobarPuente.sh) · [Familias](evidencia/puenteEscala/familias.csv)

**Dos progresiones cualesquiera de positivos contienen familias
paralelas a escalas 1 y 2 que se reúnen siempre con una fecha de
diferencia e igual peso.** Se puede imponer el mismo resto a ambos
lados. El resultado permite localizar cambios de clase dentro de
una progresión elegida de antemano.

Se usa \(Tz=z/2\) en pares y \(Tz=(3z+1)/2\) en impares, incluso
en 1. \(w_i\) cuenta entradas impares antes de la fecha \(i\).
Todos los parámetros e índices son enteros no negativos.

## F4-350. El ensayo entre siete casillas

En el paso \(M=2^{389}3^{16}\) tomamos los seis mínimos de
[F4-224](GIRO_MINIMO.md) de los padres 65535, 262143, 327679,
458751, 524287 y 287983, y el [primer entero global](PRIMER_GLOBAL.md)
1200991791. Para cada par ordenado de sus casillas, con repetición,
se eligieron \(X,Y\) respectivamente en la primera y la segunda
con \(0<X<Y\) y
\[
 T^\ell(X+2^\ell3^{16}q)=T^{\ell+1}(Y+2^{\ell+1}3^{16}q)
\]
con pesos iguales para todo \(q\ge0\). La cuenta da
\(389\le\ell\le956\). Las siete pruebas iniciales más pequeñas
incluyen paso uno y casos con peso inicial cero o máximo.

[Elección de los bits](control/puenteEscala.py). Con \(j=389\)
se alcanza \(W=\max(w_j(x),w_j(y))\) añadiendo \(e\) y \(e+1\)
bits, \(e=\max(W-w_j(x),W-w_j(y)-1,0)\). Se dan primero los unos
que falten y luego ceros. Ahora los destinos dependen del parámetro
con el mismo paso impar. Se usa la regla de F4-232 para hacerlos
coincidir. Una segunda evaluación avanza por rachas.

[Reducción afín](control/contrastarPuente.py). Para cada pareja se
recorre la fórmula entera de las dos órbitas hasta la primera
igualdad de sitio y peso con esa diferencia de relojes, \(d-1,d\).
Reducir \(Y\) a \(y=Y\bmod 2^d\) y \(X\) a
\(x=X-2^{d-1}\lfloor Y/2^d\rfloor\).
En los [49 resultados](evidencia/puenteEscala/reducidas.csv)
se comprueba \(0<x<y\) y la visita desde \(x+2^{d-1}q\) para
**todo** \(y+2^d q\), incluso sin pedir tritos.

**Saldo a 14 tritos y 373 bits del parámetro.** Se intersecta con
cada casilla de partida. De las 49 familias, 14 están en las dos
casillas ya cubiertas de 327679 y 524287, por [F4-259](FIN_DE_RACHA.md)
y los [niveles de mínimos](evidencia/siguientes/primeros.csv).
Las otras 35 están en los cinco primeros huecos correspondientes de
[F4-282](SALDO_MINIMOS.md). Su desglose es el siguiente.

Padre | Fechas \(d\) de los siete residuos reducidos
---:|:---
65535 | 449, 454, 938, 941, 941, 945, 947
262143 | 455, 930, 931, 938, 946, 948, 949
458751 | 936, 943, 943, 945, 945, 947, 947
287983 | 459, 462, 940, 943, 945, 945, 945
110127 | 453, 453, 930, 931, 936, 937, 948

En cada fila se comprobó que para dos residuos cualesquiera ya hay
diferencia módulo \(2^{\min(d,d')}\). La fracción cubierta por esas
siete subfamilias **dentro de esa casilla** es exactamente
\(\sum_d 2^{389-d}\), con repeticiones de fecha. Queda muy por
debajo de uno. El único \(d\le389\), igual a 19, ya estaba cubierto
en 327679. Saldo de casillas completas nuevas en el ensayo **cero**.
No se actualiza la garantía general.

## F4-351. Dos restos arbitrarios, una sola regla

Tomar un módulo común \(M=2^ja\), con \(a\) impar y \(a\le2^p\).
Para \(1\le x,y\le M\), sea
\[
 \ell=10j+2p+14,\quad S=2^\ell a\le 2^{14}M^{10}
 \quad\text{si }p=\lceil\log_2 a\rceil .
\]
En la desigualdad para \(a\ge3\) se usa \(2^{2p}a<4a^3\le a^{10}\).
Existen \(X\equiv x,\ Y\equiv y\bmod M\), con
\(1\le X\le S,\ 1\le Y\le2S\), tales que
\[
 T^\ell(X+S q)=T^{\ell+1}(Y+2S q),\qquad
 w_\ell(X+S q)=w_{\ell+1}(Y+2S q)                         \tag{1}
\]
para todo \(q\ge0\). A partir de \(q=1\) el primero es siempre
menor. Para dos pasos distintos basta tomar el mínimo común múltiplo
y una subprogresión de cada una. Se pueden omitir finitos términos
iniciales si es necesario.

**Prueba.** Completar \(x,y\) con \(j,j+1\) bits hasta peso \(j\)
a fechas \(2j,2j+1\). El bit siguiente se prescribe por la imparidad
de \(3^w a\). Las dos imágenes son rectas de la misma pendiente
impar \(3^j a\). Como \(Tz\le2z\), ambas bases caben en \(2^s\)
con \(s=2(2j+1)+p\). Su distancia \(D\) satisface
\(3^{2s}D^5\le32^{2s}\). Por [F4-232](HORMIGAS.md) se pueden
elegir \(2s+10\) bits comunes para reunir las bases a igual peso.
Sustituir en la fórmula de levantamiento da (1).

[PuenteEscala](lean/PuenteEscala.lean) y
[DosProgresiones](lean/DosProgresiones.lean) importan el certificado
`TodasHormigas` de F4-232. `une` da la fórmula con los límites \(S,2S\).
El paso de \(S\) a \(2^{14}M^{10}\), el uso del múltiplo común y la
aplicación siguiente son escritos. El [generador](control/formalPuente.py)
también comprueba por el núcleo las 49 familias **reducidas** con
el criterio de [F4-228](lean/AvisoPrevio.lean). La selección, la
minimalidad del recorte y el saldo son cálculos externos.
[Lean 4.35.0-rc2 y leanchecker](evidencia/puenteEscala/axiomas.txt).

## F4-352. Cambios entre vecinos dentro de cada progresión

Sea \(P=b+M\mathbb N\) de positivos, fijada de antemano. Separar
los mínimos reales en un número finito de grupos y marcar
\(z\) por el grupo \(f(z)\) de su mínimo de clase.
Poner una arista no orientada entre dos grupos distintos si
\[
 \sum_{\substack{z\in P\\\{f(z),f(z+M)\}=\{i,j\}}}1/z=\infty .
\]
Entonces el grafo de los grupos ocupados es **conexo**, para toda
\(P\), incluso una casilla de otro padre. Para una partición en dos,
las dos orientaciones por separado tienen serie infinita. Su
diferencia parcial es acotada por telescopio con los pesos decrecientes.

En efecto, aproximar \(\lfloor 2^s u\rfloor\), \(1\le u<2\), por el
siguiente miembro \(z_s\) de \(P\). Para cada grupo de masa positiva,
casi todo \(u\) lo ve infinitas veces. En intervalos de \(u\) la
proporción converge por la densidad en \(P\), pues cada miembro
completo tiene la misma longitud de preimagen. Aplicar
[F4-349](CLASE_Y_RELOJ.md). Usar (1) con las dos progresiones
iguales, tomando \(X+Sq\) a distancia a lo sumo \(S\) por encima
de \(2^s u\). La otra entrada está a distancia a lo sumo \(4S\)
de \(2^{s+1}u\). Las dos llevan la misma marca. Así, el paso de
\(z_s\) a \(z_{s+1}\) se hace recorriendo vecinos de \(P\)
en esas dos ventanas y pasando de una a otra sin cambio de marca.

Cada arista de suma finita tiene probabilidad sumable de aparecer
en esas ventanas. Para cada \(z\) el intervalo de parámetros que
lo puede ver mide \(O_P(1/z)\), en un número acotado de escalas.
Luego casi todo recorrido deja de usar todas las aristas de suma
finita y sigue visitando cada grupo. Esto da la conexión anunciada.

También funciona para marcas estables a partir de un umbral con
densidad positiva en cada grupo, ya que los plazos de (1) son fijos.
No se identifica el grupo del mínimo por la progresión del observador.

```bash
bash control/comprobarPuente.sh datos
bash control/comprobarPuente.sh formal
```

En `formal` se puede dar como segundo argumento el directorio ya
verificado que contiene `TodasHormigas.olean` y sus dependencias.
