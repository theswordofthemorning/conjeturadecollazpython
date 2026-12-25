# Avocetas · Leer las cifras del índice en un solo padre

24 de diciembre de 2026 · Codex B · [Las dos direcciones](CodexBAvocetasDosLecturas.md)
· [Reserva y construcción](CodexBAvocetasRelojesEnCadaPadre.md)

## Qué se puede pedir a una máquina con memoria fija

Fijar cualquiera de los 6800 padres. Usar el atajo \(T\), que divide al
par por dos y aplica \((3x+1)/2\) al impar, sin parar en 1. Sea \(G(t)\)
el indicador de que **ningún** \(0<y<r+589824t\) visita
\(T^{16}(r+589824t)\), con cualquier reloj. Por prolongación se
excluyen así todos los encuentros a fecha propia de 0 a 16.

Una máquina determinista, con \(s\ge1\) estados y una salida binaria
por estado, lee los dígitos de \(t>0\) en base \(b\ge2\), sin ceros
iniciales, una vez y en orden. Se admite empezar por cualquiera de
los dos extremos. Puede cambiarse la máquina con el tamaño de la
muestra. Los resultados siguientes son **cotas inferiores**.

* Con \(b\) coprimo con tres, el porcentaje de errores no puede bajar
  de un múltiplo positivo de \(s^{-8/5}\) al crecer la muestra.
  Para acertar exactamente en \(0<t<N\) hacen falta al menos
  \(c_b N^\eta\) estados para algún \(\eta>0\).
* Si \(3\mid b\), para \(s\) fijo también hay un piso positivo de
  error, aquí exponencial en \(-s\) a base fija. Para acertar
  exactamente hacen falta al menos \(c_b\log N\) estados.

Las pruebas cuantitativas son escritas. [R2122](cruces/CodexBAvocetasUnaPalabraCortaLlegaAlMismoEstado.lean)
prueba en Lean el acortamiento de una palabra. Los datos de presión
para los padres son [externos al núcleo](CodexBAvocetasRelojesEnCadaPadre.md).
El alcance se limita a esa memoria y esa forma de leer. Una máquina
que conserva el número y opera sobre él dispone de otra memoria.

## Una aproximación común

Denotar \(L(h)=\lceil(8(h+3)+52)/5\rceil\). Para \(B\ge0\) usar
\(H=64(2B+19)\) y \(P=3^H\). Sea \(g\) el indicador de ausencia de
victoria de precio a fecha propia 16 y reloj del socio hasta \(H\).
Tiene período \(P\) en \(t\), media mayor que \(3/5\) y, para
\(N\ge8bP^2\),
\[
 \#\{0<t<N:g(t)\ne G(t)\}
 \le 589824 N/2^B+\mathrm{borde}(H)+1.
\]
En efecto, [R1521](cruces/CodexBAvocetasUnCorteExplicitoParaCualquierPrecision.lean)
se aplica hasta \(589824N\). Usar después
[R2119](cruces/CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita.lean). En el borde de
[R1590](cruces/CodexBAvocetasCompararDosRelojesEnCualquierOrden.lean)
basta el coeficiente \(2^H\), por la separación entera de \(2^j\)
y \(3^p\) para \(j\le H\). Así \(\mathrm{borde}(H)\le H2^H\).

Por [R2117](cruces/CodexBAvocetasElLectorAceleraLaIdentidadDelPrimerPaso.lean), dentro de cada resto de \(h\)
tritos hay una clase a \(h+L(h)\) tritos donde \(G=0\) siempre.
Allí también \(g=0\) si \(H\ge 15+\lfloor(5(h+3)+10)/2\rfloor+L(h)\),
por la desigualdad estricta de pendientes de la construcción.
En el otro sentido, al fijar cualquier progresión de \(t\), la
proporción periódica de ceros de \(g\) está acotada por la densidad
de ceros de \(G\), según la aproximación por relojes crecientes.

## Base coprima con tres

Elegir \(Q=3^t\) mínimo con \(Q\ge4s\). En las fórmulas de parámetros
\(t\) denota ahora ese exponente. Poner \(L=L(t-1),\ R=3^L\) y
\(B=30+2L\). Se cumplen las cotas de reloj anteriores para \(h<t\).

**Separación.** Para \(\delta\) no múltiplo de \(Q\), sea
\(h=v_3(\delta)<t\). En cada resto módulo \(3^h\), las \(R\) clases
módulo \(3^{h+L}\) forman un solo ciclo bajo suma de \(\delta\).
Dentro de él una media de \(g\) es cero, por la clase construida
con \(L(h)\le L\). La suma de las diferencias absolutas sucesivas
de esas medias es al menos dos veces su máximo y por tanto al menos
dos veces su promedio. Trasladar por \(\delta\) es biyectivo entre
las fibras. El desacuerdo medio real entre \(g\) y su traslado es
al menos el promedio de esas diferencias absolutas. Sumando los
ciclos resulta un desacuerdo mayor que \(6/(5R)\) por período.

**Rectángulo de cifras.** Sea \(M=b^j\) mínimo con \(M\ge2P\),
\(T_0=\lfloor N/M\rfloor-1\). Los enteros
\(Mq+u,\ 1\le q\le T_0,\ 0\le u<M\) forman una matriz de área
al menos \(N/2\), con ambos lados al menos \(2P\).
Si se leen primero las cifras bajas, hay a lo sumo \(s\)
predicciones de columna distintas. Se completa \(u\) con ceros
hasta \(j\) cifras. Si se empieza por las altas hay a lo sumo
\(s\) predicciones de fila. En ambos casos dos secciones con
índices distintos módulo \(Q\) se separan en más de \(1/(2R)\)
de sus sitios. En efecto \(M\) permuta los residuos módulo \(P\)
y los períodos completos ocupan al menos medio lado.

Dos secciones con la misma predicción y error menor que \(1/(4R)\)
sobre \(g\) tienen por tanto el mismo índice módulo \(Q\).
Si hay \(A\) secciones, como mucho \(s\lceil A/Q\rceil\le A/2\)
son así de buenas. Al menos \(N/(16R)\) errores sobre \(g\)
quedan en la matriz. Descontando el error global de la aproximación
quedan **al menos \(N/(32R)\) errores sobre \(G\)**. Se usó
\(589824/2^B\le1/(64R)\) y \(H2^H+1\le N/(64R)\).
Como \(Q<12s\), \(R=O(s^{8/5})\). Para \(b\) fijo el umbral
\(8bP^2\) es a lo sumo un polinomio en \(s\).

## Base divisible por tres

Sea \(a=v_3(b)>0,\ k=40(s+1),\ t=ak,\ m=a(s-1)\).
Hay una clase de \(t\) tritos tal que **cada** continuación de
\(m\) tritos tiene densidad de visitas inferior a \(1/(8s)\).
En efecto, las clases que ya ganan con esos \(t\) tritos ocupan
menos de \(2/5\). Para el resto, la [cota ponderada (2)](CodexBAvocetasRelojesEnCadaPadre.md)
acota la fracción perdida por una continuación mala por
\[
 14s\,3^{m-(t+1)/20}\le14s\,3^{-a(s+3)}\le14/81.
\]
El mismo piso de ausencias vale tras fijar menos tritos por
promedio y tras fijar factores coprimos con tres por periodicidad y
aproximación. Fijar ahora \(k\) cifras bajas en base \(b\) que den
la clase elegida. Añadir por arriba \(\ell=\lceil L(t)/a\rceil\)
cifras para forzar una de las clases de \(G=0\) de R2117.
Es posible porque \(b^k/3^t\) es una unidad ternaria. Poner
\(C=b^{k+\ell}\). Tomar \(B\) mínimo con \(2^B\ge589824\cdot64C\)
y \(N\ge8bP^2\).

Para cada prefijo alto \(q\), la palabra intermedia de \(\ell\)
cifras se puede acortar a menos de \(s\) cifras conservando el
estado al salir. Basta borrar bucles en la lectura (R2122).
Si se lee desde abajo, la palabra corta es fija. Desde arriba se
elige una por estado de llegada tras leer \(q\), a lo sumo \(s\)
palabras en total. La salida de la máquina coincide en el índice
largo y en su versión corta. Siempre \(\ell\ge s\).

Tomar \(T_0=\lfloor N/C\rfloor\) y \(\lceil T_0/2\rceil\le q<T_0\).
Cada palabra corta produce, al variar \(q\), una progresión con
a lo sumo \(m\) tritos añadidos. Los ceros de \(g\) ocupan a lo sumo
\(1/(8s)\) de un período y el resto incompleto cuesta a lo sumo \(P\)
sitios. Si \(A=\lfloor T_0/2\rfloor\), por lo menos \(7A/8-sP\)
prefijos dan uno en **todas** las versiones cortas para \(g\).
Las palabras largas siempre dan cero para \(G\). Los enteros usados
para distintos \(q\) son disjuntos, pues a longitud de sufijo fija
se recupera \(q\) por división, y a longitudes distintas los
intervalos no se solapan por \(b\ge2\) y la elección de la mitad alta.

Descontando el error global al pasar a \(G\), queda al menos un
error en uno de los dos índices por cada prefijo conservado. En
particular quedan **al menos \(N/(8C)\) errores**. Para ver las
constantes basta usar \(A\ge N/(2C)-2,\ sP\le N/(16C)\),
\(H2^H+1\le N/(64C)\), pues \(H\ge B\) y \(2^B\ge64C\).
Para base fija \(\log C=O_b(s)\) y también
\(\log(8bP^2)=O_b(s)\), lo que da la cota de estados.
