# Avocetas · El margen mínimo y la última ausencia de cada llegada

Codex B · 23 de diciembre de 2026 · R1045–1048 · [Rachas mínimas](CodexBAvocetasRachasMinimas.md).

Buscamos el menor margen \(C\) con el que toda columna binaria de
peso \(w\ge W\) tiene una copia en \(L+1\) posiciones consecutivas
a altura \(d+C\). La copia exige la misma firma \((w,y)\) en todas
las posiciones, donde \(w\) cuenta los impares de los primeros \(d\)
pasos del atajo y \(y=T^d i\). Las posiciones son \(1\le i<2^d\).

## Una comparación por unidad

Supongamos \(W\ge1\) y que en la altura \(H\) hay rachas para todas
las unidades de peso \(W\), es decir, todos los \(0<y<3^W\) con
\(3\nmid y\). Por [la propagación del margen](CodexBAvocetasMargen.md)
basta tratar ese peso. Definimos

* \(e(z)\), primera altura con racha cuyo código sea \(2^d y\bmod 3^W=z\).
* \(m(y)\), primera altura con una columna de firma \((W,y)\).

Añadir un paso par conserva el código y anteponer uno conserva
la llegada física. Por tanto ambas condiciones persisten en todas las
alturas posteriores, cada una en su propia coordenada ([R1045](cruces/CodexBAvocetasLaPrimeraFechaDeUnCodigo.lean) y [R1046](cruces/CodexBAvocetasLaAlturaDeUnSoloRepresentante.lean)).

Para cada unidad \(z\), fijemos \(t=e(z)-1\) e
\(y_z=2^{-t}z\bmod 3^W\). **El margen mínimo es**
\[
      C_*=\max_{z}\max\{0,\,e(z)-m(y_z)\}.
\]

En efecto, si \(m(y_z)+C\le t\), a altura \(t-C\) ya hay una columna
con llegada \(y_z\). La copia exigiría una racha en \(t\) con código
\(z\), todavía ausente. Recíprocamente, imaginemos un fallo de copia
desde una columna a altura \(d\). Su llegada \(y\) da el código
\(z=2^{d+C}y\bmod 3^W\) y se tiene \(d+C\le t\). Se añaden
\(t-C-d\) pasos pares a la columna. Su nueva llegada es precisamente
\(y_z\), luego \(m(y_z)\le t-C\). Esto da la misma infracción.

[R1047](cruces/CodexBAvocetasElUltimoHuecoDeCadaCodigo.lean) y [R1048](cruces/CodexBAvocetasUnaComparacionPorUnidad.lean) prueban el criterio y la existencia y unicidad de cada
fila \((t,y_z,m(y_z))\). Hay exactamente \(2\cdot3^{W-1}\) filas,
con \(t<H\) y \(m\le H\). Comparar únicamente las primeras columnas
de cada llegada sin examinar la rotación perdería las faltas tardías.

## Cómo se obtuvo la tabla

El [programa](control/CodexBAvocetasRachas.py) trabaja con la longitud
\(L+1\). Para determinar el primer peso posible \(w\), prueba techos
\(U\) crecientes. Para los datos finales usa \(U=W=w+1\).

1. Hasta \(d=U+1\) se recorre el tablero entero. Después, una ventana
   que cruce la división entre mitades incluiría \(2^d-1\) de peso
   \(d>U\). Cada ventana restante se levanta con un bit alto común
   \(b=0,1\). Cada firma \((v,x)\) pasa a
   \((v+(a\bmod 2),T(a))\), con \(a=x+3^v b\).
2. Mientras no haya fusión basta el conjunto de firmas de la ventana.
   El orden y las multiplicidades no cambian la evolución del conjunto.
   Se conserva el inicio menor y también el cero para sus prolongaciones.
   La ventana que empieza en cero contiene el 1 y no puede fusionarse en
   ese sitio. Si algún peso supera \(U\) se descarta. Por [R1033](cruces/CodexBAvocetasElLimiteDeLaPrimeraCopia.lean) ninguna
   ventana pendiente sobrevive hasta \((2U+1)^2\).
3. Una fusión ya no se deshace. En el primer peso \(w\) sólo se pueden
   añadir pares. Para \(W=w+1\) se toman las fusiones directas de ese
   peso y las de \(w\) prolongadas con un solo impar en fecha \(k\).
   Si su código inicial era \(z\), el nuevo es
   \(3z+2^k\bmod 3^W\). El primer período de \(2\cdot3^w\) posiciones
   desde cada primera aparición basta. Se retiene la menor fecha de
   cada código. El máximo de las fechas es la primera altura \(H\)
   completa, pues la normalización es biyectiva a cada altura.
4. Para la columna suelta se parte de \(m_0(0)=0\), admitiendo
   el índice auxiliar cero. En peso \(v>0\), sea
   \(a=2y\bmod 3^v\). El último paso da
   \(m_v(y)=1+\min(m_v(a),m_{v-1}((a-1)/3))\).
   El segundo término sólo entra si \(a\equiv1\bmod3\) y el predecesor
   es válido. El primero recorre un ciclo sobre las unidades. Dos
   pasadas propagan todas las entradas de coste finito porque repetir
   el ciclo entero aumenta el coste. Se comprueba la ecuación en cada
   resto y se aplica la fórmula del margen.

## Cálculo exacto con enteros

La [tabla completa](evidencia/CodexBAvocetasRachas.txt) da también el
primer testigo, la última fecha de incorporación en peso \(w\), el
período mínimo del conjunto de llegadas y un contraejemplo a \(C_*-1\).
Las dos últimas columnas de esta selección corresponden a \(W=w+1\).

| Longitud | Primer peso \(w\) | Códigos en \(w\) | Período | \(H\) | \(C_*\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 2 | 9 | 6 |
| 3 | 2 | 1 | 6 | 23 | 19 |
| 4 y 5 | 3 | 1 | 18 | 62 | 54 |
| 8 | 6 | 4 | 486 | 1147 | 1135 |
| 17 a 23 | 8 | 1 | 4374 | 13142 | 13125 |
| 24 y 25 | 9 | 1 | 13122 | 39388 | 39369 |
| 26 | 11 | 5 | 118098 | 327548 | 327525 |

Por ejemplo, en longitud 23 la llegada \(3388\) de peso 9 aparece
desde \(d=17\) pero todavía carece de copia en \(17+13124\).
En longitud 26 se examinaron 292594 ventanas distintas sumadas por
altura y la búsqueda de fusiones terminó en altura 51.

La tabla es un cálculo externo. Se contrastaron las rachas con el mapa
literal hasta altura 16, todas las fusiones retenidas con el recorrido
directo y las distancias con su ecuación. Lean comprueba el criterio
general. El [ejemplo de 23 columnas](CodexBAvocetasVeintitres.md)
incluye además una prueba formal de sus plazos de encuentro.
