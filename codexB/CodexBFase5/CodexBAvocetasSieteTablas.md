# Avocetas · Siete tablas bastan para reconstruir todos los largos

Codex B · R1801–1820 · [Clasificación de R1800](CodexBAvocetasDosNovenos.md)
· [Cálculo por dos caminos](CodexBAvocetasPlazosDeFinales.md)
· [Restos](evidencia/CodexBAvocetasRestosDosNovenos.csv)
· [Plazos](evidencia/CodexBAvocetasDosNovenos.csv)
· [Bloques](evidencia/CodexBAvocetasBloquesDosNovenos.csv).

Se fija \(\Delta\le2/9\), incluyendo la igualdad. Sea
\(A_i^h\) el conjunto de los \(y\bmod 2^h\) que aparecen como
\(T^i z\bmod 2^h\) en alguna de las palabras admisibles de
\(i+h\) pasos del atajo. El origen \(z\) recorre el período entero
módulo \(2^{i+h}\). Se exige \(w_j(z)\ge m_j\) en \(0\le j<i+h\).
El máximo para calcular la pérdida se toma en ese mismo período.
La [definición completa](CodexBAvocetasTablasDeFinales.md)
permite elegir un testigo diferente para cada \(y\).

**Para cada \(h\ge3\) hay exactamente \(2h+1\) tablas distintas
al recorrer todos los \(i\ge2\). Para \(H\ge1\) aparecen exactamente
\(2(h+H)-1\) bloques distintos de \(H\) tablas consecutivas.**
Cada bloque vuelve con espera acotada. Un bloque equivale, por
correspondencia biyectiva, a la tabla de largo \(h+H-1\) en su
primer índice. En particular \(A_i^h\) equivale a las \(h-2\)
tablas de tres bits que empiezan en \(i,\ldots,i+h-3\).
La sucesión no tiene período, ni siquiera después de suprimir
cualquier cantidad finita de términos.

## Prueba en Lean

En `Tabla h p y` la posición es \(i=p+1\). Se permite cualquier
natural \(y\). La respuesta depende de su resto módulo \(2^h\).

* [R1802](cruces/CodexBAvocetasDosCortesNuevosEnCadaPaso.lean) cuenta los cortes. [R1804](cruces/CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion.lean) identifica cada celda con su
  clave y [R1805](cruces/CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha.lean) cuenta las claves aun si sólo se miran las
  posiciones desde una fecha dada.
* [R1809](cruces/CodexBAvocetasLaLecturaConservaLaPerdidaAdmisible.lean) transporta las tres formas interiores entre dos guías.
  [R1810](cruces/CodexBAvocetasLaUnicaExcepcionQueVieneDelPasoAnterior.lean) aísla la única excepción que viene de antes. [R1811](cruces/CodexBAvocetasLaClaveBastaParaCopiarTodaLaTabla.lean) prueba
  que la clave determina la tabla para \(h\ge2\).
* [R1812](cruces/CodexBAvocetasLeerEnElNucleoLaTablaDeTresPasos.lean) verifica con `decide +kernel` las siete filas de tres
  pasos. Se usan los índices \(p=1,2,3,4,5,6,8\). [R1813](cruces/CodexBAvocetasSieteEjemplosQueSeparanLasSietePalabras.lean) demuestra
  que las filas son suficientes y distintas.
* [R1816](cruces/CodexBAvocetasLaPresenciaDeUnRestoParLeeElCorteDeCuatroQuintos.lean) reconoce el corte \(4/5\) por los restos pares. [R1817](cruces/CodexBAvocetasQuitarElPrimerBitSinPerderNingunaOpcion.lean)
  proyecta quitando el primer bit. [R1818](cruces/CodexBAvocetasCadaTablaPermiteRecuperarSuClave.lean) recupera la clave y
  cuenta las tablas para \(h\ge3\).
* [R1819](cruces/CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo.lean) prueba la cuenta de bloques y la equivalencia con la
  tabla larga. [R1820](cruces/CodexBAvocetasTodaLaListaVuelvePeroSinPeriodoComun.lean) da un plazo común de retorno para los
  bloques. Si hubiera período \(P>0\) a partir de alguna fecha,
  desde ella habría a lo sumo \(P\) bloques de \(P\) tablas,
  contradicción con \(2(h+P)-1\).

## La clave de tres símbolos

Escribir \(i=p+1\), \(u=R_p\) y \(D(u)=2u\) si \(u\le1/2\),
\(D(u)=2u/3\) en otro caso. Así \(R_{p+1}=D(u)\). En el
intervalo \((1/3,1]\) dar el símbolo 0 hasta \(1/2\), el 1
por encima de \(1/2\) y hasta \(4/5\), y el 2 por encima de \(4/5\).
Llamemos \(K_h(p)\) a los \(h\) símbolos que empiezan en \(p\).

### Los símbolos determinan la tabla

El símbolo cero indica una pausa de la guía. Dados \(K_h(p)\)
se conocen, por tanto, los \(h\) bits de guía entre \(p\) y
\(e-1\) inclusive, donde \(e=p+h\) es la fecha del último paso.
Para un cambio que empieza en \(t\ge p\), se sabe si \(R_t\le2/5\)
por ser cero el símbolo de \(t\) y distinto de dos el de \(t+1\).
Cuando la guía pausa en \(t\), \(R_t\le3/8\) equivale a que pause
en \(t+2\). Esta última comparación se usa para \(t+3\le e\).

Por las [reglas de generación](CodexBAvocetasDosNovenos.md),
todas las modificaciones empezadas desde \(p\) se pueden decidir.
De las que empiezan antes, las que se cierran antes de \(i\) o
justo en \(i\) dejan en el final la guía, quizá con el cambio
terminal permitido ya por la primera regla. Sólo falta una
modificación larga que empieza en \(p-1\) y acaba en el primer
bit observado. Requiere \(3/8<R_{p-1}\le2/5\), es decir,
\(3/4<u\le4/5\). Esto equivale a que el símbolo de \(p\) sea uno
y el de \(p+1\) no sea cero. El primer bit observado pasa de uno
a cero y el resto sigue la palabra máxima. La correspondencia
entre paridades y restos es biyectiva por [R1635](cruces/CodexBAvocetasUnaPalabraParaCadaListaDePesos.lean).

### La tabla determina los símbolos

Para tres bits, éstos son todos los casos. Los intervalos son
abiertos a izquierda y cerrados a derecha.

| \(u\) | \(K_3(p)\) | Restos permitidos módulo ocho |
|---|---|---|
| \((1/3,3/8]\) | 010 | 1, 3, 4, 6, 7 |
| \((3/8,2/5]\) | 011 | 1, 3, 6, 7 |
| \((2/5,1/2]\) | 021 | 3, 6, 7 |
| \((1/2,3/5]\) | 101 | 1, 2, 3, 6, 7 |
| \((3/5,3/4]\) | 102 | 1, 2, 6, 7 |
| \((3/4,4/5]\) | 110 | 1, 3, 4, 7 |
| \((4/5,1]\) | 210 | 1, 3, 7 |

Se obtienen aplicando los dos pasos previos de [R1787](cruces/CodexBAvocetasUnaMemoriaDeAjusteQueNoCreceConElFinal.lean) y enumerando
los 32 restos, o por las reglas anteriores. Las siete filas difieren.

En cualquier largo \(h\ge3\) se cumple
\[
 \text{todos los restos de }A_i^h\text{ son impares}
 \quad\Longleftrightarrow\quad R_p>4/5 .
\]
Si la guía pausa en \(i\), la palabra máxima empieza el final
con un par. Si pausa en \(p\), el intercambio corto en \(p\)
produce un par en \(i\). Queda el caso en que avanza en ambas
fechas, equivalente a \(u>3/4\). La única opción que puede poner
un cero en \(i\) es el cambio largo iniciado en \(p-1\), posible
precisamente hasta \(4/5\).

Si \(h>3\), aplicar \(y\mapsto Ty\bmod 2^{h-1}\) a todas las
entradas da exactamente \(A_{i+1}^{h-1}\). Los dos lados usan
las mismas palabras de largo total \(i+h\). Por inducción se leen
los símbolos desde \(p+1\). Sus tres primeros revelan si
\(R_{p+1}>3/5\) por las siete filas. El símbolo en \(p\)
es dos si todos los restos son impares. En otro caso es cero
si \(R_{p+1}>3/5\) y uno en el resto. En efecto, cuando \(u\le1/2\)
se tiene \(R_{p+1}=2u>2/3\), mientras que para
\(1/2<u\le4/5\) se tiene \(R_{p+1}\le8/15\).

## Por qué el número es exacto

Escribir \([x]\) para el único múltiplo \(3^k x\) en \((1/3,1]\)
con \(k\) entero. Los extremos derechos de las tablas son
\[
 \{[2^{-j}]:0\le j\le h\}
 \quad\cup\quad
 \{[(4/5)2^{-j}]:0\le j<h\}.
\]
Para una letra son \(1/2,4/5,1\). Al añadir una letra por delante
se dividen todos los cortes por dos, se normalizan y se añaden
\(4/5\) y 1. Dentro de cada uno de los tres intervalos de la
primera letra, \(D\) es estrictamente creciente. Cada corte
interior trasladado separa dos sufijos distintos y los intervalos
con primera letra distinta no se pueden confundir. Los extremos
son todos distintos por los factores primos 2, 3 y 5. Por
[R1714](cruces/CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque.lean) todas las celdas se visitan con espera acotada incluso
al restringir \(p\ge1\).

Un bloque de \(H\) ventanas de \(h\) símbolos que se desplazan de
uno en uno determina y queda determinado por los \(h+H-1\)
símbolos cubiertos. Se obtiene la segunda cuenta y, tomando
ventanas de tres, la reconstrucción anunciada.

## Plazo y contraste independiente

Cada tabla ocupa un único intervalo \((a,c]\). El plazo que
garantiza verlas todas es el de [R1714](cruces/CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque.lean) para el menor cociente
\(c/a\), porque dicho plazo depende sólo del cociente y no crece
al ensanchar el intervalo. Para \(h=10\) es 149 y para \(h=64\)
es 1054. Para los bloques se usa el mismo cálculo con \(h+H-1\).

El [control](control/CodexBAvocetasDosNovenos.py) trabaja internamente
también con \(R_{i-2}\), una fecha antes de \(u\). Esa es la fase
indicada en el CSV de bloques. Para cada \(3\le h\le10\), comprueba
todos los restos de largo \(h+2\) en cada intervalo de guía y
cada punto donde podría cambiar la admisión por el coste. Se
contrasta con la enumeración anterior que elegía otro margen.
Hasta \(h=64\) prueba las reglas y proyecciones en todos los
cortes y en un punto de cada intervalo. Para \(h=10\) vuelve a
dividir por todos los cortes de cada bloque sin usar la fórmula de
cantidad para generarlos. Hay 315 bloques de 148 posiciones y en
alguno se ven sólo 20 tablas. Los 317 bloques de 149 las ven todas.

```bash
set -euo pipefail
t=$(mktemp -d)
python3 -I -B control/CodexBAvocetasDosNovenos.py \
  --literal 10 --maximo 64 --final 10 --bloques 1 2 3 8 12 25 50 99 147 148 149 150 \
  --entrada evidencia --salida "$t"
e=evidencia/CodexBAvocetas
cmp "$t/calendario.csv" "$e"DosNovenos.csv
cmp "$t/restos.csv" "$e"RestosDosNovenos.csv
cmp "$t/bloques.csv" "$e"BloquesDosNovenos.csv
```

El resultado describe todos los finales de paridades bajo una
cota fija. No se exige que los testigos de distintas entradas
coincidan ni que alcancen un mismo destino. Una cota para sus
tablas tampoco controla las pérdidas sin cota.
