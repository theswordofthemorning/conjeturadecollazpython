# Vicuñas y Perdices · Mayoría con el sumando exacto

F4-90 a F4-93 · 19 de diciembre de 2026 · [Estado](ESTADO.md) ·
[Precios](ESTABILIDAD.md) · [Mayoría proporcional](MAYORIA.md)

**Se recupera la pregunta física para cada origen por separado.**
El test usa dos relojes acotados y un panel de potencias de tres.
La conclusión es la existencia de un positivo menor que se reúne
con el origen. Las filas individuales admiten falsos positivos.

Se itera \(T(x)=x/2\) en pares y \(T(x)=(3x+1)/2\) en impares
positivos, continuando después de 1. Las clases se definen por una
reunión con relojes libres, incluido el cero. En cada paso impar de una
palabra \(\omega\), aplicar \(u\mapsto(3u+1)/2\), y en cada paso par
\(u\mapsto u/2\), **sin consultar la paridad**. La composición es
\(F_\omega(u)=(3^W u+c)/2^D\), con \(D\) pasos y \(W\) impares.
Aquí \(c\) es el numerador del sumando.

## Cómo se hace el panel

Elegir \(m\ge3,\ H,J,a\ge0\). Usar \(m+3\) filas
\(B=a+1,\ldots,a+m+3\) y \(3^J\) columnas \(t=0,\ldots,3^J-1\).
Poner
\[
 n=m+2^H3^Bt,\qquad y_h=T^h m,\qquad Y_h=T^h n .
\]
La siguiente prueba vale **uno o cero** por casilla, aunque haya
varios aciertos. Buscar una fecha \(h\le H\) y una palabra \(\omega\)
de longitud \(D\le J\) que cumplan las cuatro condiciones.

1. Ninguno de \(y_h,\ldots,y_{h+J}\) aparece en \(y_0,\ldots,y_{h-1}\).
2. La palabra llega a \(Y_h\) desde un entero positivo \(M\) que la sigue
   con la paridad real. Equivale a \(2^D Y_h\equiv c\bmod 3^W\).
3. Ningún sufijo no vacío \(\sigma\) de la palabra cumple
   \(F_\sigma(y_h)=y_h\). Se incluye la palabra entera entre los sufijos.
4. Se tiene \(F_\omega(m)>y_h\).

El paso 4 conserva el sumando completo. Equivale a
\[
      3^W(M-m)<2^D(Y_h-y_h).
\]
El socio buscado al final sí debe ser menor que \(m\). **En el panel
no se exige \(M<n\).** También puede pasar una casilla con
\(F_\omega^{-1}(y_h)\) fraccionario. La condición 3 descarta una
vuelta completa al mismo sitio. Las comparaciones de los puntos 3
y 4 se hacen con enteros en [PrimeraAfin](lean/PrimeraAfin.lean)
y [CuentaAfin](lean/CuentaAfin.lean).

Sea \(C_B\) la suma de la fila. Se comprueba en Lean lo siguiente.

* **Resultado local.** Si
  \[
                    2\sum_B C_B>(m+3)3^J,                      \tag{1}
  \]
  existen \(0<r<m,\ h\le H,\ L\le J\) con \(T^L r=T^h m\).
  [PanelAfin.localiza](lean/PanelAfin.lean).
* **Equivalencia individual.** Para un \(m\) fijo, existe un socio
  menor con relojes libres si y sólo si existen \(H,J,a\) con (1).
  También equivale a que existan \(H,J,B_0\) tales que **todas**
  las casillas de **todas** las filas \(B\ge B_0\) pasen con esos
  dos plazos, para todo \(t\ge0\).
  [LeyAfin.exacta y plena](lean/LeyAfin.lean).
* **Equivalencia global.** Fijar \(a\) de antemano, por ejemplo cero.
  `LeyDeOmar` equivale a que para cada \(m\ge3\) existan \(H,J\)
  con (1). Collatz equivale a esta última exigencia restringida a
  \(m\ge589824\) con resto entre los 6800 pendientes.
  [LeyAfin.ley y padres](lean/LeyAfin.lean). En el sentido de Collatz
  al panel, usar el primer sitio en \(\{1,2\}\) y el socio 1 con plazo
  \(J=1\). En el otro sentido, el mínimo de cualquier clase ajena
  contradice la conclusión local.

**Límite.** No está probada la existencia de los paneles favorables
para todos los orígenes. El 99,9999214 % de [Cifras](CIFRAS.md)
se refiere a otra prueba y a otra población.

## Por qué una sola fila engaña

Con \(H=0,\ J=7,\ a=0\) se observa

| \(m\) | \(C_1/3^7\) | resto de filas | fracción del panel | menor en los plazos |
|---:|---:|---:|---:|---:|
| 7 | \(10/27\) | todas a cero | \(1/27\) | ninguno |
| 13 | \(10/27\) | todas completas | \(415/432\) | 7 |

Por ejemplo \(7\to11\to17\to26\to13\). La visita desde 11 ya
usa sólo dos impares y da todas las columnas de \(B\ge2\).
Con \(m=7\) el destino 7 no se alcanza desde 1 a 6, como se ve
siguiendo sus trayectorias hasta 1. [Recuentos](evidencia/91.csv).

## 1. El coste de una rama con el sumando

En una progresión de destinos \(u+s t\), \(3\nmid s\), contar
\(0\le t<N\) con alguna palabra legal de longitud \(\le J\)
que satisfaga \(F_\omega(m)>x\), \(x\ge0\) racional. Si
\(m\ge3,\ 3^J\mid N\), el número \(V\) satisface
\[
                    (x+3)^2 V\le(m+3)^2 N .                    \tag{2}
\]
Para \(x\le m\) basta el total. Para \(x>m\) separar el último
paso. La rama par pide superar \(2x\). La impar pide superar
\((2x-1)/3\), usa un tercio de las columnas y, al reindexar,
la pendiente de la nueva progresión vuelve a ser \(2s\).
La desigualdad para sumar las dos cotas de inducción es
\[
 \frac{1}{(2x+3)^2}+\frac{3}{(2x+8)^2}\le\frac{1}{(x+3)^2}.
\]
Al quitar denominadores con \(v=x-3\), la diferencia a favor
es \(12v^3+141v^2+420v+72\). Esta es la razón del desplazamiento
por tres. La base \(J=0\) se comprueba con la identidad.
[CuentaAfin.cuenta](lean/CuentaAfin.lean).
## 2. Un solo exponente aun en presencia de ciclos

Supongamos que no hay \(0<r<m\) con \(T^Lr=T^h m\) en los dos
plazos. Escribir \(k=w_h(m)+B\), con el número de impares \(w_h\)
antes de la fecha \(h\). Se tiene
\(Y_h=y_h+3^k 2^{H-h} t\). Si \(W\le k\), la legalidad en \(Y_h\)
pasa a \(y_h\) y el inverso de \(y_h\) es un entero positivo menor
que \(m\) por el test 4. Queda el caso \(W>k\).

Cortar justo antes del primero de los últimos \(k\) impares.
Como en [Mayoría](MAYORIA.md), el sufijo de longitud \(L\) produce
un impar \(r\) con
\[
 T^Lr=y_h,\quad w_L(r)=w_h(m)+B .
\]
La condición 3 asegura que \(L\) es la primera llegada desde \(r\)
al sitio. La palabra restante es legal en \(r+2^{L+H-h}t\) y debe
llevar \(m\) estrictamente por encima de \(r\), por monotonía
estricta de las ramas afines. Tenemos \(r\ge m\) por la hipótesis,
y \(r=m\) es imposible, pues el peso indica \(L>h\), en contra
de la primera llegada. Luego \(r>m\).

Para un mismo \(r\), tomar dos citas \((h,L)\) e \((i,j)\), con
\(h\le i\). Si \(j<L\) se vuelve desde \(y_i\) a \(y_h\) en
\(L-j\le J\) pasos. Eso contradice la condición 1 si \(h<i\) y
la primera llegada si \(h=i\). Por tanto \(j\ge L\).
Se tiene \(y_{h+j-L}=y_i\). Un índice menor que \(i\) contradice
la condición 1 en \(i\). Si el índice fuese mayor, desde \(r\)
se llegaría a \(y_i\) ya en \(L+i-h<j\) pasos. Así
\(L-h=j-i\), los tramos entre las dos citas son idénticos y
\(w_L(r)-w_h(m)=w_j(r)-w_i(m)\). Este argumento da la **misma
potencia \(B\)** y la **misma pendiente** del destino auxiliar.
[PrimeraAfin.unico](lean/PrimeraAfin.lean).

Cada impar \(r\) cuesta a lo sumo \((m+3)^2 N/(r+3)^2\) por (2).
Usar \(r=2u+1\), \(u\ge K=\lfloor(m+1)/2\rfloor\), y
\[
 \frac1{(r+3)^2}\le\frac12\left(\frac1{2u+3}-\frac1{2u+5}\right).
\]
En Lean basta llegar a \(u<3^J(m+1)\) por la cota del sumando.
Si se usan **cualesquiera filas positivas distintas**, con los
mismos plazos y cualquier intervalo común de \(N\) parámetros
con \(3^J\mid N\), se obtiene
\[
          \frac1N\sum_B C_B
             \le\frac{(m+3)^2}{2(2K+3)}\le \frac{m+3}{2}.       \tag{3}
\]
Esto prueba (1) por contraposición.

Si el socio físico existe, tomar el menor \(h\) que recibe a algún
menor y una primera llegada desde uno de ellos, de longitud \(D\).
La condición 1 se cumple para todo \(J\), porque cualquier retorno
a una fecha anterior prolongaría esa llegada a una fecha menor.
La condición 3 se cumple por la primera llegada. La palabra es legal
en toda columna desde \(B\ge w_D(r)\), y el test 4 es estricto porque
\(r<m\). Esto prueba la equivalencia individual.

## 3. Recuperar el mínimo entero con los dos relojes libres

F4-93 es un **corolario escrito**. Usar la misma \(Z\) ternaria
uniforme de [Estabilidad](ESTABILIDAD.md) en todas las observaciones.
En las condiciones 1 a 3 sustituir \(Y_h\) por
\(y_h+3^{w_h(m)+B}2^{-h} Z\), la condición 2 por legalidad ternaria
y el plazo de la condición 1 por todos los índices futuros. Admitir
cualquier \(h,D\) finitos. Para todo \(m>0\) definir
\[
 R_B(m,Z)=\inf_{h,\omega} F_\omega^{-1}(y_h)
\]
entre los pares así admitidos. Se permite el ínfimo extendido. La
identidad en \(h=0\) siempre es candidata. Si \(r_0\) es el mínimo
físico de la clase, se tiene
\[
 \Pr\bigl[\ \text{para todo } m>0,\
       R_B(m,Z)=r_0(m)\ \text{para todo } B
       \text{ suficientemente grande según }m,Z\ \bigr]=1.    \tag{4}
\]

En efecto, elegir la primera fecha de la ruta alcanzable desde \(r_0\)
y la primera llegada a ella. Esta palabra da el valor \(r_0\) desde
un \(B\) finito en adelante. Una palabra que dé un valor menor
tiene \(W>k\). Cortar como en la sección 2. El entero auxiliar
satisface \(r\ge r_0\), y sólo contribuye a un \(B\). La demostración
de la unicidad se aplica a dos citas finitas tomando \(J\) mayor que
ambas longitudes. El resto de la palabra debe llevar \(r_0\) por
encima de \(r\). Usar (2) con \(\max(3,r_0)\) como argumento en
lugar de \(m\). Al aumentar el plazo de esa palabra se conserva la
cota, pues el multiplicador \(2^{L-h}\) es unidad ternaria. Por tanto
\[
 \sum_{B\ge1}\Pr[R_B(m,Z)<r_0]\le
 (\max(3,r_0)+3)^2\sum_{\substack{r\ {\rm impar}\\r\ge r_0}}
                     (r+3)^{-2}<\infty .
\]
La primera parte de Borel y Cantelli y la intersección numerable en
\(m\) dan (4). Para \(r_0=m\ge3\), se puede omitir \(r=m\) y usar
exactamente la cota (3). Las condiciones infinitas se recuperan en
los plazos finitos. Si la órbita es inyectiva todas las fechas se
admiten. Si entra en un ciclo, para \(J\) al menos su período quedan
exactamente las fechas hasta la primera entrada incluida.

(4) recupera el mínimo que exista, incluso si es distinto de 1.
El corte de estabilización depende de la trayectoria. La igualdad
casi segura no autoriza a fijar un entero cualquiera como \(Z\).

## Controles

* [F4-90](evidencia/90.csv) compara 180 paneles. Se invirtieron
  las trayectorias en las 705570 casillas físicas, además de dos
  cálculos por clases. [F4-91](evidencia/91.csv) compara los métodos
  por clases en 126 paneles con \(J\le13\).
  [Código](control/panelAfin.py). Se cuentan por separado los
  verdaderos visitantes menores con esos plazos.
* F4-92 consiste en los cuatro módulos Lean enlazados y las
  [14 consultas de axiomas](evidencia/afinAxiomas.txt). La parte
  de probabilidad en (4) no está formalizada.
* Desde esta carpeta, usar el [control](control/comprobarMayoria.sh)
  con los [objetos externos y locales](FECHA_COMUN.md#reproducción).

```sh
bash control/comprobarMayoria.sh panel
LEAN_PATH="$LOCAL:$EXTERNA:$LIB" bash control/comprobarMayoria.sh afin
```
