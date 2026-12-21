# Ratón y Vicuñas · Una reserva de cifras ternarias

[Fase 4](ESTADO.md) · [Representantes](REPRESENTANTES.md) ·
[Ventajas](VENTAJAS.md) · [Espera libre](ESPERA_LIBRE.md)

## F4-126. Un obstáculo en el número de impares

Se usa el atajo \(T\), incluido el ciclo posterior a 1. \(w_i\)
cuenta las entradas impares anteriores a la fecha \(i\). Para un
[representante](REPRESENTANTES.md) \(a=r+589824t_0\) se pone
\[
 Y=T^{16}a,\quad W=w_{16}(a),\quad
 x=a+2^{16}3^Bv,\qquad X=T^{16}x=Y+3^{W+B}v.
\]
Aquí \(n,B,v\ge0\) son enteros. Si \(B\ge2\), \(x\) está en el
padre original con \(t=t_0+3^{B-2}v\). Imponer
\[
                       2^n\mid X+1                              \tag{1}
\]
equivale a escoger una clase de \(v\bmod 2^n\) porque la pendiente
de \(X\) es impar. Así se fijan \(n\) entradas impares a partir de
la fecha 16, sin condición en la salida.

Para **cada** parámetro de esa progresión, cada \(0<y<x\) y
cualesquiera \(j,D\ge0\),
\[
 j\le16+n,\quad T^D y=T^j x
       \quad\Longrightarrow\quad w_D(y)>w_j(x)+B .              \tag{2}
\]
Se elige \(y\) después de \(x\). La conclusión permite un reloj
arbitrariamente largo del visitante.

Basta trabajar en \(j=16+n\), pues se puede prolongar un encuentro
sumando los mismos pasos y pesos a los dos lados. Por \(W\ge11\)
se tiene \(X>x\). Escribir \(X+1=2^n b\) da \(T^n X+1=3^n b\).
Por \(T u+1\le3(u+1)/2\), desde \(y<X\) se requieren más de \(n\)
pasos. Poner \(D=\nu+n,\ Z=T^\nu y,\ h=n-w_n(Z)\).
De las dos desigualdades
\[
 3^{w_i(u)}u\le2^iT^i u,\qquad
 2^i(T^i u+1)\le3^{w_i(u)}(u+2^{i-w_i(u)})
\]
aplicadas a \(Z\), se sigue
\(Z\in I_h(X)=[3^h(X+1)-2^h,3^h(X+1))\).
La primera se obtiene omitiendo los sumandos positivos. La segunda
se prueba por inducción, separando la primera paridad.

Si \(w=w_\nu(y)\le W+B+h\), tomar \(c=3^{W+B+h-w}v\). Se tiene
\(Z>3^w c\). Para \(y<2^\nu c\) se tendría \(T^\nu y<3^w c\)
por [la cota de bloque](lean/ImparesSocio.lean), que se obtiene
siguiendo la desigualdad estricta en cada paso entero. Por tanto
\(y=z+2^\nu c\) y, al restar la pendiente, \(z>0,\ w_\nu(z)=w\),
\(T^\nu z\in I_h(Y)\). Por F4-118 se necesita \(z\ge a\).
De \(y<x\) se obtiene \(2^\nu c<2^{16}3^Bv\), imposible si \(v=0\).
Si \(v>0\), se deduce
\[
              2^\nu3^{W+h}<2^{16}3^w .
\]
La cota inferior sobre \(T^\nu z\) fuerza
\(z<2^{16}(Y+1)/3^W=A\). F4-125 contradice la desigualdad estricta.
Queda probado (2). Con \(v=0\), si se satisface (1), (2) vale
para todo \(B\) a la vez y excluye cualquier encuentro hasta
esa fecha.

[ImparesSocio](lean/ImparesSocio.lean), [BandaPar](lean/BandaPar.lean),
[RestarPar](lean/RestarPar.lean), [ReservaPar](lean/ReservaPar.lean)
y [FamiliaPar](lean/FamiliaPar.lean) comprueban el argumento y la
existencia de la progresión. En 65535 se descarga la premisa
`reserva` mediante [PadrePar](lean/PadrePar.lean). En los 6800
padres se usa el doble cotejo externo de F4-118 y F4-125.

## F4-128. Un obstáculo en la diferencia de fechas

En una reunión en \(16+n\), (2) permite elegir un sufijo del
visitante con exactamente \(W+B+n\) impares, dejando al menos
un paso inicial fuera. Cortar además las últimas \(n\) entradas
y aplicar la resta anterior con \(c=v\). Se obtiene un **centro**
\[
 \begin{split}
 D&=t'+L+n,\quad t'>0,\qquad T^{t'}y=z+2^L v,\quad z>0,\\
 w_L(z)&=W+B+h,\quad T^L z\in I_h(Y),\qquad 0\le h\le n .
 \end{split}                                                     \tag{3}
\]
Se puede exigir \(z\) impar, trasladando pares iniciales del tramo
\(L\) al plazo \(t'\). Queda al menos un impar porque \(W>0\).
En particular
\[
       \lambda_L=\frac{2^L}{2^{16}3^B},\quad
       a\le z<\lambda_L A,\quad \lambda_L\ge1 .                 \tag{4}
\]
La cota superior procede de \(3^{w_L(z)}z\le2^LT^L z\).
Si \(\lambda_L<1\), se tiene \(z<A\) y F4-125 da la contradicción.
Además \(T^i z\ge a\) para \(0\le i\le L\), pues cada uno de esos
sitios llega a la misma banda. De aquí para todo \(j\le16+n\)
se obtiene
\[
            T^D y=T^j x\quad\Longrightarrow\quad
               D\ge j+1+\lceil B\log_2 3\rceil .               \tag{5}
\]
En \(B=n=373\), \(2^{607}<2^{16}3^{373}<2^{608}\), luego
\(D\ge j+593\) y en \(j=389\) se requieren al menos 982 pasos.
[CentroSocio](lean/CentroSocio.lean), [CostoPar](lean/CostoPar.lean),
[PlazosPar](lean/PlazosPar.lean) y [CentroPar](lean/CentroPar.lean)
dan la versión formal, por desigualdades de enteros.

## F4-127 y F4-129. Qué hacen los primeros ejemplos

Para \(n=B=373\), tomar el único \(0\le v_0<2^{373}\) que satisface
(1). El [cálculo directo](control/ejemplosPar.py) y el
[cálculo por rachas](control/rachasReserva.py) coinciden en las
6800 filas. Los valores usan pasos de \(T\). La primera bajada es
la primera fecha con valor estrictamente menor que el de partida.
La primera llegada a 1 se cuenta por separado.

| Medida | Mínimo | Máximo | Suma |
|---|---:|---:|---:|
| Longitud del origen en bits | 968 | 981 | |
| Primera bajada | 1061 en 380575 | 2099 en 48799 | 9927162 |
| Primera llegada a 1 | 4922 en 174751 | 7296 en 166399 | 41987470 |

Los números junto a las fechas son padres. [Agrupación por peso](evidencia/127.csv)
· [Generador de la tabla](control/resumenReserva.py).
En 65535 el origen de 975 bits inicia exactamente 389 impares,
baja en 1257 con 793 impares y llega a 1 en 6015 con 3180 impares.
[EjemploPar](lean/EjemploPar.lean) comprueba el primer instante
en ambos casos y la barrera en toda su progresión.

Si \(T^d x<x\), entonces \(3^{w_d(x)}<2^d\), y por la fórmula
afín la bajada en \(d\) se conserva al sumar \(2^k t\) para
\(k\ge d,\ t\ge0\). Por tanto, en **cada** fila, al primer ejemplo
se le puede sumar
\[
                      2^{2099}3^{373}q,\qquad q\ge0,
\]
conservando la barrera hasta 389 y una bajada en la fecha registrada.
En 65535 basta \(2^{1257}3^{373}q\). La bajada heredada podría
estar precedida por otra. [HeredarPar](lean/HeredarPar.lean) prueba
la implicación y el caso de 65535. La tabla general de fechas es
externa.

## F4-130. Densidad de encuentros sin límite para el visitante

Sea \(p(a,B,n)\) la densidad natural relativa de quienes tienen
algún socio menor hasta la fecha \(16+n\), en la progresión (1).
Se admite \(D\) arbitrario. Se puede fijar cualquier subprogresión
binaria adicional de \(v\), manteniendo la misma densidad. Se tiene
para \(B\ge2\)
\[
 p(a,B,n)\le
 \sum_{\substack{(L,z)\ {\rm centros}\\z\ {\rm impar},\ h\le n}}
                     \lambda_L^{-2}.                         \tag{6}
\]
El índice \(h=w_L(z)-W-B\) queda fijado por el par. Se cuentan una
vez los pares aunque varias rutas lleguen a ellos.

En efecto, para cada palabra fija del visitante y plazo fijo
de (3), el origen \(y\) es afín en \(v\) sobre su condición de
legalidad ternaria. Para que \(y<x\) en infinitos parámetros, la
ganancia \(G=3^{w_{t'}(y)}/2^{t'}\) al llegar a \(z+2^L v\) debe
ser al menos \(\lambda_L\). Dado un centro, este último sitio es
uniforme en cifras ternarias al variar \(v\) en cualquier clase
binaria. Cada prefijo inverso de longitud \(l\) y peso \(b\)
es legal en una clase módulo \(3^b\). Parando al primer cruce de
\(\lambda_L\), la masa de ese prefijo multiplicada por el cuadrado
de su ganancia es
\[
             3^{-b}(3^b/2^l)^2=(3/4)^b(1/4)^{l-b}.
\]
Como los prefijos detenidos no se prolongan entre sí, estos últimos
pesos suman a lo sumo uno. Basta aplicar unión a las legalidades.
Así se obtiene (6) con plazo finito. Para el reloj ilimitado se usa
[la cota uniforme de llegadas tardías](SOCIOS_LIBRES.md#1-una-cota-uniforme-para-las-llegadas-muy-tardías),
como en [Espera libre, sección 1](ESPERA_LIBRE.md#1-palabras-y-paso-a-densidad).
Aquí el destino es inyectivo y afín en el parámetro y al menos
tan grande como el origen. Cada \(a,B,n\) se fija antes de tomar
densidad. La igualdad de densidades en las subprogresiones binarias
vale porque para cada plazo finito todas las legalidades de las
rutas inversas y las comparaciones de pendientes o constantes son
las mismas en ley. Se pasa al límite de plazos en cada progresión.
No se usa subaditividad numerable de densidades naturales.

**Dos consecuencias.** Para \(n\) fijo, \(p(a,B,n)\to0\) cuando
\(B\to\infty\). Si \(\lambda_L\le M\), sólo hay finitos \(z<AM\).
Los destinos en las bandas con \(h\le n\) son también finitos. Un
mismo \(z\) no puede dar infinitos de esos centros de escala acotada,
pues \(L\) crecería y se repetiría algún destino. En el ciclo
resultante \(2^iT^i z/3^{w_i(z)}\) crece sin límite por el sumando
de algún impar en cada vuelta, pese a estar acotado por \(MA\)
en los centros. Los términos con escala mayor que \(M\) cuestan
en conjunto a lo sumo \(2A/M\) por (4) y la duplicación de la escala.

Incluso al tomar el supremo en **todos** los \(n\), el conjunto
de \(B\) en que ese supremo supera cualquier \(\varepsilon>0\)
tiene densidad superior de Banach cero, simultáneamente en los
6800 padres. En efecto el [argumento de rotaciones de la sección 3](ESPERA_LIBRE.md#3-elegir-la-reserva-ternaria)
para descartar escalas acotadas funciona en todo intervalo de
exponentes consecutivos. Fijado \(k\), para cada \(z\) hay a lo
sumo una excepción por bloque de \(k\) después de un conjunto finito.
El resto tiene el mismo coste geométrico \(2A/M\). Se elige \(M\)
primero y \(k\) después. Esta parte es escrita.

## Verificación

Desde esta carpeta, `bash control/comprobarReserva.sh representantes ventajas ejemplos`
reproduce las tablas. Para `bash control/comprobarReserva.sh formal`
se da a `LEAN_PATH` la ruta de las dependencias previas de fase 3 y
Mathlib descritas en [el cierre local](../zorro20261213/cruce20261218/CIERRE.md).
Se usa Lean 4.35.0-rc2, un hilo y los archivos locales recompilados
en orden. Se comparan el número de consultas y sus respuestas con
[la versión y los axiomas](evidencia/reservaAxiomas.txt).
Las afirmaciones de densidad y los censos generales no forman parte
de esa certificación.

[Cota numérica a 373](COSTE_RESERVA.md) · [Diferencia exacta de fechas](PUERTA.md)
