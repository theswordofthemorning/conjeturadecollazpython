# Qué dato permitiría retirar un padre hasta una cota

Sea \(M_F=589824\), \(r\) uno de los [6800 padres](../padres_tres_20261215.txt), \(X\ge1\). El objetivo finito es demostrar, a la vez para todos los \(t\ge0\) con \(0<M_F t+r\le X\), que \(M_F t+r\) tiene socio positivo menor. Por [la ley de Omar](LECTURA.md), falla exactamente cuando uno de esos orígenes es mínimo de su componente de reunión, con índices libres para \(C\). Escribimos \(R(x)=\lfloor(3x+1)/2\rfloor\) y definimos

\[
 H(x)=2^{423509}R(x),\qquad U(x)=2^{840164}R(x).
\]

Para muestras naturales de tamaño moderado, la [prueba a potencia
cuatro quintos](CUATRO_QUINTOS.md) permite empezar en \(32R(X)\).
En progresiones, [la construcción directa](DIRECTA.md) conserva los
precios \(U,H\) multiplicados por \(2^K\), con \(K\) entre 200 y 897
para los padres. Más abajo se explica el otro traslado, que admite
mover paso y resto con un precio final de \(2H(X)\) a cambio de una
muestra más larga.

## El lector de dos pasos

Se elige una sola profundidad \(d\ge0\) con \(X<2^{19+d}\). Se toman 1 y las [celdas de la criba](lean/Celdas.lean) de los 6800 padres a esa profundidad. Se conservan únicamente los candidatos \(m\) para los que

\[
 C^i z=C^j m,\qquad
 0\le i\le\left\lceil 7.2283(\lfloor\log_2 z\rfloor+1)\right\rceil,\quad
 0\le j\le2.
\]
Denotamos por \(D_d(z)\) al menor de los conservados o 0 si se vacía el conjunto. En \(z=0\) se usa `Nat.log 2 0 = 0` y la respuesta es 0. Los pasos son clásicos y la trayectoria se prolonga después de 1. Véanse [Lector](lean/Lector.lean), [Relojes](lean/Relojes.lean) y `Longitud.dos` en [ControlMinimo](lean/ControlMinimo.lean).

Si \(m\) es mínimo positivo entonces es impar o su mitad sería menor y estaría en la misma componente. Si \(3\nmid m\), ponemos \(a=m\). Si \(3\mid m\), se usa \(a=C^2m=(3m+1)/2\). Este último es unidad módulo 3 e impar, pues si fuera par se tendría \(C^3m=(3m+1)/4<m\) al ser \(m\ge3\). En ambos casos \(a\le R(m)\) y cualquier \(y>0\) que alcance \(a\) cumple \(m\le y\), de donde \(a\le64y\). Es la hipótesis `Piso` de [la cuenta inversa](TRONCO.md).

Para \(m\le X\), si \(z\ge a\) y su reloj clásico hasta \(a\) no pasa de \(10.42819\ln(z/a)\), el lector incluye a \(m\). En efecto, la criba es necesaria para un mínimo bajo ese tope, la fecha en \(m\) es a lo sumo 2 y \(10.42819\ln 2<7.2283\). Ningún candidato menor se reúne con \(z\) porque por transitividad se reuniría con \(m\). Luego \(D_d(z)=m\). La implicación inversa puede fallar, ya que la búsqueda de socios es finita. Véanse [DianaMinima](lean/DianaMinima.lean) y [UnidadCorta](lean/UnidadCorta.lean).

## Dos pruebas suficientes

**Banda natural.** Para \(N\ge U(X)\), póngase
\[
 A_r=\#\{z\text{ impar}:N/3<z<N,\ D_d(z)\equiv r\bmod M_F\}.
\]
Si \(H(X) A_r<N\), queda retirado el padre **hasta \(X\)**. [NaturalMinimo](lean/NaturalMinimo.lean) prueba primero que un mínimo \(m\le X\) fuerza al menos \(N/H(m)\) respuestas exactamente iguales a \(m\), empleando la tercera fila de [Tronco](TRONCO.md). Es más fuerte que la exigencia para el residuo.

**Muestra aritmética.** Sea \(M>0,\ b\ge0\). Ahora
\(A_r=\#\{0\le i<N:D_d(Mi+b)\equiv r\bmod M_F\}\).
Con \(N\ge U(X)\) y el presupuesto de longitud indicado abajo, basta \(2H(X) A_r<N\) para retirar el padre hasta \(X\). El módulo de la muestra es libre. El módulo de la **respuesta** sigue siendo \(M_F\). Para probar que todos los \(1\le x\le X\) llegan a 1, basta la misma desigualdad usando las respuestas distintas de 1, **incluido el 0**. Si hubiera un contraejemplo, el mínimo de su componente sería distinto de 1 y a lo sumo \(X\). Estas son `Prueba.retirar` y `Prueba.unidad`. En ambas versiones la desigualdad requerida es estricta.

Al pasar al límite de la banda natural dividida por \(N\), para un mínimo de componente ya fijado se obtiene
\[
 3\le H(m)\,\mathrm{atomo}(m)\le H(m)\,\mathrm{carga}(m\bmod M_F).
\]
El factor 3 se debe a que la banda de impares tiene longitud asintótica \(N/3\) y la clase tiene la misma densidad en impares y en enteros. Se usa que la respuesta \(m\) implica pertenencia a esa clase. No hace falta suponer que el lector de dos pasos acierta con probabilidad límite 1. Véanse [BandaComun](lean/BandaComun.lean) y [la ley](LEY.md).

## Longitud uniforme para la muestra aritmética

Escribimos \(\ell(x)=\lfloor\log_2 x\rfloor\) para \(x>0\). Sean
\[
 C_0=\ell(R(X))+2000001,\quad
 G(C_0,H)=10C_0(2^{5211}H)^2 .
\]
`Hasta` exige \(N,M>0\) y algún entero \(s\ge1\) con
\(\max(M,b)\le2^s\), \(G(C_0,H(X))s\le\ell(N)\).
Basta \(N\ge(2\max(M,b))^{G(C_0,H(X))}\). Se admite elegir paso y comienzo tras fijar la longitud, dentro de ese presupuesto.

En [la comparación de progresiones](PROGRESIONES.md), dos enteros \(u,z\) relacionados por `Nexo` se reúnen en hasta \(j,k\le d'\) pasos de \(T\), con tamaños \(\ge2^{C_0d'}\) y cociente en \([2^{-d'},2^{d'}]\). Sus fechas clásicas crecen a lo sumo a \(2d'\). Todos los puntos de ambos prefijos anteriores a esa fecha superan \(R(X)\). Para \(d'>0\), la diferencia de logaritmos es a lo sumo \(d'\) y \(\ln(z/a)\ge1300000d'\). Por ello la reserva \(0.00001\ln(z/a)\) paga hasta \(11d'+2d'\). Si \(d'=0\), los enteros son iguales. [AlturaReloj](lean/AlturaReloj.lean) y [PrecioDirecto](lean/PrecioDirecto.lean) transfieren de \(u\) a \(z\) la visita de \(10.42818\) a \(10.42819\). Se puede exigir también la primera entrada con el precio de la segunda fila de [Tronco](TRONCO.md).

Se aplica la comparación con radio \(2^{5211}H(\lfloor\sqrt s\rfloor+1)\). [ExponenteExplicito](lean/ExponenteExplicito.lean) acota el error por \(1/(2H)\). Si para toda longitud \(Y\ge N\) hay al menos \(Y/H\) aciertos de origen, [TrasladoFinito](lean/TrasladoFinito.lean) garantiza al menos \(N/(2H)\) aciertos después del traslado. Esto explica el factor 2.

## Otra lectura y límite práctico

[PrimeraLarga](lean/PrimeraLarga.lean), [MuestraFinita](lean/MuestraFinita.lean) y [LecturaFinita](lean/LecturaFinita.lean) conservan un contraste con la primera entrada original de Banthia. Sirve para el lector con profundidad y reloj del candidato iguales a \(\ell(\ell z)\), tomando 0 en el dominio excepcional. El test `Cupo` usa \(P=2^{3746232315}\cdot44X\), `Hasta` con \(C_0=\ell(2X)+2000001,\ H=P\), \(N\ge2^{4269617743}\cdot44X\) y \(N\ge4P\,2^{4X}\). El precio final es \(4P\). El término \(2^{4X}\) permite que el segundo reloj cubra \(\ell m+2\) y que los candidatos incluyan todos los mínimos hasta \(X\). En la prueba de dos pasos se fija el conjunto de candidatos antes de muestrear.

**Alcance.** Los tamaños de la cuenta lineal hacen inviable la enumeración directa. La utilidad es precisar qué cota superior simbólica sobre el mismo lector y la misma población bastaría. Para retirar un padre completo harían falta cortes \(X\) arbitrariamente grandes que pasen la prueba, o una regla universal independiente. Una medición de baja frecuencia sin las cotas indicadas no cumple ese requisito.
