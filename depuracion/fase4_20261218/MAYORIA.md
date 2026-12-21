# Vicuñas y Perdices · De una mayoría a un socio del origen

F4-82 a F4-86 · 19 de diciembre de 2026 · [Estado](ESTADO.md) ·
[Combinar potencias de tres](EXPONENTES.md) · [Sin tope en los relojes](ESTABILIDAD.md)

Se usa \(T(x)=x/2\) en el par y \(T(x)=(3x+1)/2\) en el impar
positivo, con el paso desde 1 incluido. \(w_d(x)\) cuenta los impares
en las entradas de índices \(0,\ldots,d-1\). En Lean,
[`LeyDeOmar`](../raton20261212/Contraofensiva.lean) usa el mapa
clásico y permite índices diferentes en la cita. Un paso de \(T\)
equivale a uno o dos pasos clásicos.

## La afirmación local

Fijar \(m\ge3\), \(B\ge1\) y dos topes de tiempo \(H\ge0,\ J\ge1\).
Sean
\[
 K=\lfloor(m-1)/2\rfloor,\qquad q=\lfloor\sqrt{18K}\rfloor,\qquad
 A=3^{H+J+1}(m+1),\quad N=3^J .
\]
Para cada uno de los **\(N\) parámetros** \(A\le t<A+N\), poner
\[
 n=m+2^H3^B t,\quad y_h=T^h m,\quad Y_h=T^h n .
\]
Contar una vez el parámetro si se encuentran \(h,D,M\) con
\[
 0\le h\le H,\quad y_h\ge2,\quad 1\le D\le J,\quad
 0<M<n,\quad T^D M=Y_h,\quad 3M y_h< qY_h.                  \tag{1}
\]

**Si pasa estrictamente más de la mitad, hay un positivo \(r<m\)
con \(T^L r=T^h m\) para ciertos \(h\le H,\ L\le J\).** Las dos
cotas de tiempo vuelven al origen. Véase
[`LeyMayoritaria.localiza`](lean/LeyMayoritaria.lean).

La exigencia sobre \(M\) es importante. De la traslación resulta
\(Y_h/y_h\le n/m\). Se pide \(M< qY_h/(3y_h)\le qn/(3m)\).
En particular el factor máximo es de orden \(1/\sqrt m\). Las
[coberturas con bits y trits](CIFRAS.md) se refieren a socios
menores sin este descuento y sobre otra población. No se puede
insertar su porcentaje directamente en (1).

## La equivalencia global

Con cualquier \(B\ge1\) fijado **de antemano**, `LeyDeOmar` equivale
a que para todo \(m\ge3\) existan \(H,J\) que superen esa mitad.
Para Collatz basta hacerlo con
\[
 m\ge589824,\qquad m\bmod589824\in
     \{\text{los 6800 restos pendientes}\}.
\]
[`LeyMayoritaria.ley` y `padres`](lean/LeyMayoritaria.lean) lo
prueban. El número 2 tiene socio 1. Un mínimo distinto de 1
está en esa lista y es al menos 589824 por
[`Raices.obligado`](../zorro20261213/cruce20261218/lean/Raices.lean).
Así, si todos esos orígenes superan la prueba, no puede haber tal
mínimo. En el otro sentido, si \(m\) llega a 1, pasa por 2.
Elegir \(h=H\) en ese paso y \(J=1\). Se tiene \(Y_h=2+3d\) para
algún \(d\ge0\). Sirve \(M=1+2d\) con \(D=1\). Como \(q\ge4\),
\(3M y_h=4Y_h-2<qY_h\). Además \(M<n\) por la comparación
\(mY_h\le2n\). La cobertura es completa.

El resultado identifica una condición suficiente local y una
condición equivalente global. **Falta la mayoría para cada parámetro
de los padres.** La prueba en sentido inverso usa la hipótesis de
que el propio \(m\) ya llega a 1.

## Ejemplo que usa la unión

Para \(m=141,\ B=1,\ H=6,\ J=20\) se tiene \(q=35\).
El origen sigue \(141,212,106,53,80,40,20\), aún sin pasar por 2.
En las \(3^{20}\) prolongaciones hay exactamente 1748066913 aciertos.
La fracción reducida es
\[
       \frac{88811}{177147}>\frac12.
\]
Ninguna palabra fija de paridades del socio en un sitio fijo sirve
para todos los parámetros. La mayor clase individual tiene masa
\(1/3\). Para \(J=19\) la unión de las siete fechas todavía da
\(265343/531441<1/2\). El cambio de \(J\) incluye el cambio de \(A,N\).
En el origen se comprueba directamente
\(7\to11\to17\to26\to13\to20=T^6(141)\). Ese testigo satisface el
teorema. También hay otros, incluida la bajada de 141 a 106
tras sus primeros dos pasos.

[Dos recuentos exactos](control/variable.py) dan la misma
[tabla de 63 pruebas](evidencia/85.csv). El primero genera las palabras
directas y despeja la congruencia final. El segundo retrocede por las
ramas enteras de las progresiones y retiene la primera ganancia
suficiente de cada rama. Para la unión se usaron intervalos de cifras
invertidas y eliminación de clases contenidas, respectivamente.

## 1. La desigualdad que controla los falsos positivos

Usamos enteros \(P,Q>0\) y reemplazamos el último test de (1) por
\(PM y_h<QY_h\). Se puede empezar en cualquier \(A\ge
P3^{H+J}(m+1)\) y usar cualquier \(N\) múltiplo positivo de \(3^J\).
Sea \(C\) el número de parámetros aceptados. Supongamos
\[
\begin{split}
 &Q<P(2K+1),\qquad K\ge1,\\
 &\text{si } 0<r,\ T^L r=y_h\ge2,\quad h\le H,\ L\le J,
                         \text{ entonces }r\ge2K+1 .
\end{split}                                                  \tag{2}
\]
Se cumple
\[
                       4P^2 K C\ \le\ Q^2 N .                 \tag{3}
\]
El segundo supuesto es local a los **dos plazos indicados**.
Si no hay socio menor del origen con esos topes, se aplica con
\(K=\lfloor(m-1)/2\rfloor\). Para \(P=3,Q=q\) tenemos
\(q<3(2K+1)\), \(q^2\le18K\). Sale \(2C\le N\).
Esta es la contraposición buscada.

La demostración completa de (3) está en
[`Mayoria.proporcional`](lean/Mayoria.lean).
Los cálculos siguientes describen lo que verifica el núcleo.

## 2. El entero que identifica una visita

Escribir \(y=y_h,\ Y=Y_h,\ k=w_h(m)+B,\ z=2^{H-h}t\). Entonces
\[
 Y=y+3^k z,\qquad 3^{w_h(m)}m\le2^h y,\qquad y\le3^h m .
\]
La última desigualdad da \(Y>3^D P y\) por la elección del intervalo.
Poner \(W=w_D(M)\). En la fórmula \(2^D Y=3^W M+c\) se tiene
\(0\le c\le3^D-2^D\). Si \(2^D P y>Q3^W\), la diferencia es
al menos uno. Multiplicando por \(Y\) y usando \(PM y<QY\)
se obtiene \(Y<3^D P y\). Luego
\[
                      2^D P y\le Q3^W.                        \tag{4}
\]

Para \(W\le k\), retirar la traslación \(2^D3^{k-W}z\) de \(M\)
deja un entero \(r>0\) con \(T^D r=y,\ w_D(r)=W\). En efecto, si
\(M<2^D a\) entonces \(T^D M<3^W a\) por inducción. Con
\(a=3^{k-W}z\) esto impide salir de los naturales. La traslación
conserva la palabra y 0 no llega a \(y>0\). De \(3^W r\le2^D y\)
y (4) sale \(Pr\le Q\), contra (2).

Para \(W>k\), cortar en el primero de los últimos \(k\) impares
del socio. Sean \(L\) la longitud del sufijo e \(i=D-L\). Retirar
la traslación en ese sufijo da **un impar** \(r>0\) con
\[
 T^L r=T^h m,\quad w_L(r)=w_h(m)+B,\quad
 T^i M=r+2^{L+H-h}t,\quad
               2^i P r\le Q3^{w_i(M)} .                       \tag{5}
\]
Para la última desigualdad se usaron (4) y \(3^k r\le2^L y\).
Que \(r\) sea impar se sigue de \(L\ge1\) y la elección del corte.

Para el mismo \(m,B,r\) el valor \(L-h\) es único, **incluso si
se llega a un ciclo**. Dadas dos apariciones \((h,L),(h',L')\),
comparar los tiempos \(L+h',L'+h\) de la misma trayectoria de
\(r\). Coinciden tanto los sitios como los pesos, por (5). Si
los tiempos fueran diferentes tendríamos un regreso positivo
con sólo entradas pares, imposible. Véanse
[`mismo_sitio` y `desfase`](lean/CitasProporcionales.lean).
Por eso basta una progresión en (5) por cada impar \(r\), sin
pagar un factor \(H+1\).

## 3. Cuánto puede aportar cada impar

En una progresión \(a+s t\), \(3\nmid s\), contar los \(0\le t<N\)
con alguna llegada desde \(x\) en \(d\le J\) que tenga
\(3^{w_d(x)}/2^d\ge p/q\), \(p,q>0\).
Su número \(U\) cumple \(p^2 U\le q^2 N\) si \(3^J\mid N\).

De ser \(p\le q\) basta el total. En otro caso se separa el último paso
del visitante. El par da la progresión duplicada con precio requerido
\(2p/q\). El impar exige destino 2 módulo 3, o sea una clase de
parámetros de cada tres. Tras retirar esa cifra, la nueva pendiente
es \(2s\), con precio requerido \(2p/(3q)\). Se dispone de \(N/3\)
parámetros y el corte se reduce en uno. La inducción y la cota de
unión dan \(q^2N/4+9q^2(N/3)/4=q^2N\) como límite para \(p^2 U\).
[`CuentaRamas.cuenta`](lean/CuentaRamas.lean) incluye el reloj cero.

Usar \(p=Pr,\ q=Q\) en (5). Para \(r=2u+1,\ u\ge K\), la
fracción aceptada por ese impar no supera
\[
 \frac{Q^2}{P^2 r^2}\le\frac{Q^2}{4P^2}
                      \left(\frac1u-\frac1{u+1}\right).
\]
Basta sumar hasta \(u=Q3^J\) por (5). Al telescopar resulta (3).

## Ensayos y comparación con la cuota fija

* [F4-82](evidencia/82.csv) compara un primer test de ganancia
  \(\ge y_h\) con \(D=0\) permitido. [F4-83](evidencia/83.csv)
  pide \(D\ge1,\ y_h\ge2\) y la cuota fija \(P=3,Q=4\).
  [Retroceso](control/proporciones.py) y [avance desde los centros](control/centrosProporciones.py)
  coinciden en las 231 y 300 filas, respectivamente.
* Con la cuota fija, si no se ha visto 2 en \(0,\ldots,H\),
  todo socio que llegue a un \(y_h\ge2\) necesariamente parte de
  un \(r\ge3\), pues desde 1 y desde 2 sólo se ven 1 y 2.
  Tomar \(K=1\) en (3) da \(C/N\le4/9\). Si se ve 2, se alcanza
  el 100 %. Así el criterio fijo está decidido por el propio paso
  por 2. [`Mayoria.exacta`](lean/Mayoria.lean) comprueba la equivalencia
  con el mismo \(H\). Para \(m=27\) los topes \(H=68\) y \(69\)
  con \(B=1,J=20\) dan, respectivamente, \(64/1594323\) y 1.
* En [F4-84](evidencia/84.csv) se replicaron 84 pruebas de cuota fija
  por los dos métodos y por [inversión literal](control/fisicas.py)
  sobre los \(3^7\) enteros del intervalo en cada una.
* [F4-85](evidencia/85.csv) usa la cuota variable. El papel de la
  congruencia final en los programas se ve en
  \(2^D Y=3^W M+c\). Con el reloj y la palabra fijos basta la
  divisibilidad. Los pasos intermedios son enteros al invertir y las
  paridades están determinadas. Además de (4), a igualdad de precios
  el test estricto de tamaños requiere \(c>0\). Para \(P=3,Q=4\)
  dicha igualdad exige al menos un impar cuando \(y_h\ge2,\ D\ge1\).
  En la cuota variable se apartan explícitamente las palabras de
  sólo pares que dan igualdad.
* [F4-86](lean/LeyMayoritaria.lean) prueba el paso de la estadística
  a la cita física y los criterios globales. Las tablas ilustran el
  resultado. La prueba no necesita sus filas.

La cota para una sola progresión se relaciona con la criba de
[ganancia inversa](../revision20261210/COLA_EXACTA_GANANCIA.md).
En el [trabajo de Weaver sobre la primera reunión, sección 7](https://rstation.ai/problems/collatz/papers/178)
también se corta por número de impares en cilindros que siguen
referencias negativas. Aquí se usa el origen positivo \(m\), una
comparación de tamaños proporcional y el desfase único al agregar
todas sus fechas.

## Reproducción

Desde esta carpeta, el [control](control/comprobarMayoria.sh) acepta
`cuentas` y `formal`. Las bibliotecas son las de
[la comprobación de las fechas](FECHA_COMUN.md#reproducción).
El segundo control comprueba nueve dependencias de la fase 4 y
siete módulos de esta tanda y la siguiente. Para los dos enteros
grandes del control de separación se eleva `LEAN_NAT_MAX_SIZE`
sólo dentro del proceso. [Informe de axiomas](evidencia/mayoriaAxiomas.txt).

```sh
bash control/comprobarMayoria.sh cuentas
LEAN_PATH="$LOCAL:$EXTERNA:$LIB" bash control/comprobarMayoria.sh formal
```
