# Copias con tres y cuatro impares · R138

Codex B · 22 de diciembre de 2026 · [Pregunta y construcción general](CodexBCuartoPiso.md)

**Prueba escrita y recuento exacto.** Se ha comprobado por dos programas
el plazo mínimo del tramo final si tiene exactamente tres o cuatro
pasos impares, termina en \(T w\) para cualquier viajero \(w\) y parte de
\(A+3^Q n\) para un \(A\) fijado con \(0\le A<3^Q\). No se afirma un
mínimo para otros pesos, otros objetivos ni otras formas de copiar.

| \(Q\) | Padres con \(Q=2+p_{16}\) | Tres impares | Cuatro impares |
|---:|---:|---:|---:|
| 13 | 2625 | 1291 | 427 |
| 14 | 2465 | 1971 | 575 |
| 15 | 1250 | 2821 | 771 |
| 16 | 385 | 4066 | 1014 |
| 17 | 70 | 6346 | 1331 |
| 18 | 5 | 8932 | 1792 |

Los plazos de la tabla se añaden a la fecha 16 para copiar en un solo
padre sin ajuste. Para sincronizar **todos** los padres se usan primero
los cinco bits de R137. Después la última fila se aplica a todos, porque
a la fecha 21 el peso ya es 16. Con cuatro impares se llega en \(1813\)
pasos a \(T w\) con peso 20. Con tres, en \(8953\) pasos con peso 19.

## De la palabra al índice

Sean \(r=3\) o \(4\) y \(0\le b_1<\cdots<b_r<L\) las posiciones
impares. Pónganse

\[
 B=\sum_{i=1}^{r}3^{r-i}2^{b_i},\qquad C=3^{Q+r-1}.
\]

La ecuación es \(3^r(A+3^Q n)+B=2^L T w\).
Por tanto \(n=(2^L T w-B-3^r A)/(3C)\). Se divide por **\(3C\)**
para recuperar el índice. \(C\) será el módulo de las clases.

Si se cumple la congruencia módulo \(3C\), el entero
\(Y=(2^L T w-B)/3^r\) es positivo. En efecto
\(B/2^L\le(3/2)^r-1\le65/16<41\le T w\).
Como \(0\le A<3^Q\) y \(Y\equiv A\bmod3^Q\), se tiene \(Y\ge A\).
La palabra se realiza. La paridad de \(Y\) se lee reduciendo la ecuación
módulo 2. Si \(b_1=0\), se absorbe el término \(3^{r-1}\) en
\(3^{r-1}(3Y+1)\), se divide por 2 y se continúa con \(T Y\).
Si \(b_1>0\), se divide directamente por 2. La inducción termina en \(T w\).

La diferencia entre dos viajeros distintos es al menos 4, por lo que
sus primeros pasos difieren en al menos 6. Esto supera toda la posible
variación de \(B/2^L\). Incluso si existen varias representaciones,
cualquier elección de una por viajero preserva estrictamente el orden.
Dentro de un mismo peso, dos plazos distintos dan conjuntos disjuntos
por la imparidad de \(T w\).

## Cuántas clases hay que leer

Como \(T w\equiv2\bmod3\), se tiene \(b_r=L-1-2j\) con \(j\ge0\).
Escribimos \(g_k=b_r-b_{r-k}\), de modo que
\(1\le g_1<\cdots<g_{r-1}=d\). El coste de esta palabra es
\(d+1+2j\le L\). Sea \(F(x)=4x+1\) módulo \(C\) sólo en este apartado.
Usamos inversos módulo \(C\) para las potencias negativas de 2.

\[
 X=\sum_{k=1}^{r-1}3^{k-1}2^{-g_k},\qquad
 U=w-3^{r-1}A\,2^{1-L}\pmod C,\qquad X=F^j(U)\pmod C .
\]

En efecto, al multiplicar la ecuación por \(2^{1-L}\) módulo \(3C\)
se obtiene \(4^j(1+3U)=1+3X\), que da la igualdad anterior.
La lista de los 6800 padres tiene exactamente los restos
\(\{0,1,3,6,7\}\) módulo 9. Para cada resto que aparece, un solo padre
recorre con su índice todas sus elevaciones módulo \(C\), porque
\(589824=2^{16}3^2\). Como \(r\ge3\), \(U\) recorre precisamente esas
cinco clases para **cualquier** \(L,A\). Esta independencia es la que
permite convertir el fracaso a \(L-1\) en una cota inferior para todos
los plazos más cortos.

La vuelta \(s\mapsto F^{-s}(0)\) tiene longitud \(C\), pues
\(1+3F^{-s}(0)=4^{-s}\) módulo \(3C\) y 4 tiene orden \(C\) ahí.
Véanse [la vuelta ternaria](lean/CodexBVentanaTernaria.lean) y
[la unicidad de posición](lean/CodexBCicloTernario.lean).
Los restos admitidos de \(s\) módulo 9 son \(\{0,2,3,6,8\}\).

Una forma de huecos con \(X=F^{-s_0}(0)\) cubre las posiciones
\(s_0+j\) de coste \(d+1+2j\). Se trata pues de cubrir un círculo con
intervalos orientados. La misma forma sirve para todos los índices
que den esa posición.

## Dos comprobaciones

1. [Barrido](control/CodexBBarridoDeCopias.cpp). Se genera cada forma
   hasta una cota tentativa. Se calcula su posición mediante dos partes
   de la vuelta de \(F\). De una casilla a la siguiente sube el coste en
   dos, salvo que una forma nueva lo rebaje. Se incluye el tramo que
   cruza el origen. El máximo por resto permitido da el plazo. Si supera
   la cota tentativa, el programa de control falla. Una forma más larga
   que la cota no puede mejorar un resultado ya inferior.
2. [Contraste](control/CodexBContrasteDeCopias.cpp). Se verifica para
   **cada** forma la igualdad \((1+3X)4^{s_0}=1\bmod 3C\) mediante dos
   tablas de potencias. Se marcan directamente los intervalos admisibles
   en una tabla de bits. Se exige cada bit de los cinco restos.
   Independientemente se siguen los sucesivos \(F^j U_*\) de un
   testigo extremo y se comprueba que ninguna forma lo sirve a coste
   menor. El [controlador](control/CodexBPlazosDeCopias.py) exige las
   cantidades de formas y de clases y traduce el testigo a un viajero.

En la última fila, con cuatro impares, se comprobaron **5 811 307 335**
clases y **955 889 535** formas. La posición \(735627684\) da
\(U_*=5841150774\). Para el prefijo de 16 del padre 65535, a plazo
1791 falla el viajero \(P_{159}(175796549)\). Con otros valores de \(A\)
puede cambiar el índice del testigo. Véase el [recibo](evidencia/CodexBPlazosDeCopias.txt).

## Repetir y usar

Desde esta carpeta, con Python estándar y g++ para los recuentos.

```sh
python3 -IB control/CodexBPlazosDeCopias.py --rapido
python3 -IB control/CodexBPlazosDeCopias.py
python3 -IB control/CodexBCopiasEn6800.py 27 --padre 327679
python3 -IB control/CodexBCopiasEn6800.py 27
```

El [constructor](control/CodexBCopiasEn6800.py) busca primero los dos
huecos menores y conserva la pareja que menos espacio ocupa para cada
suma. Después prueba el tercer hueco y el desplazamiento \(j\).
Para cada padre verifica directamente el prefijo de 21 y las 1792
paridades siguientes. La opción `--tabla` imprime el CSV con el índice
y el número completo. Los 6800 representantes de 27 en este ensayo
alcanzaron 41 a la fecha 1813 con peso 20. El [recibo del ejemplo](evidencia/CodexBCopiasEn6800.txt)
incluye la huella de las filas. Es una comprobación concreta adicional.
El caso universal proviene de la reducción a clases y del recuento.

