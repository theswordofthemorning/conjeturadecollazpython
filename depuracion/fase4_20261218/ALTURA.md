# Leonas y Vicuñas · La altura de las preimágenes

[Vecino](VECINO.md) · [Dos salidas](DERECHA.md) · [Pendiente sin fecha máxima](PENDIENTE.md)

El atajo \(T\) divide el par por dos y lleva el impar a
\((3x+1)/2\). Se sigue después de 1. Un mínimo es el menor entero
positivo de una clase de trayectorias que se reúnen, con índices
libres. Para \(x>1\) es equivalente a carecer de socio \(0<y<x\)
con \(T^l y=T^i x\) para ciertos \(i,l\ge0\).
Con \(x=r+2^{16}at,\ r,t\ge0,\ a\) positivo impar, una casilla
binaria es un resto de \(t\bmod 2^{373}\). Se quiere acotar
cuántas pueden contener algún mínimo mayor que 1.

## F4-156. Cuatro pruebas locales

Suponer que \(x>1\) es mínimo. Sean \(16\le j\le389\),
\(Z=T^j x,\ w=w_j(x)\) el número de entradas impares antes
de \(j\), \(Q=3^w/2^j\). Por la [condición de peso](CEROS.md)
y las separaciones de abajo, \(Q>1\). Por minimalidad todos
los sitios son al menos \(x\). Se descartan los \(2\le x<65536\)
por un recorrido hasta la primera caída. Luego
\[
 Z\le Qx(1+1/(3x))^{389},\qquad
 (1+1/(3x))^{389}+2/(3x)<501/500 .
\]
La primera desigualdad multiplica las contribuciones de los
pasos impares. Para la segunda se evalúa el extremo \(x=65536\)
con enteros.

Sea \(G_k(V)\) la mayor ganancia \(3^p/2^l\) de una ruta inversa
legal desde \(V>0\) con \(p\le k\) pasos impares, incluyendo la
ruta vacía. Basta considerar \(2^l<3^k\) para mejorar la unidad.
Se duplica en el paso par inverso. El impar inverso exige resto
2 módulo 3 y lleva a \((2V-1)/3\). Esto da enteros positivos y
muestra que \(G_k\) depende sólo de \(V\bmod 3^k\).
El visitante \(y\) que realiza una ganancia \(G\) satisface
\(y\le V/G\), por la fórmula afín del atajo.

Para \(1\le K\le10\), cada fila que cumpla la comparación de la
tercera columna produce un visitante **estrictamente menor** que
\(x\) en el destino \(V\). Las tres últimas filas se usan sólo con
\(Z\) impar.

Destino \(V\) | Ganancia usada | Comparación | Efecto
---|---|---|---
\(Z\) | \(G_K(Z)\) | \(G>Q\) | Retirar
\(3Z+1\) | \(G_{K+1}(3Z+1)\) | \(G>3Q\) | Retirar tras leer el bit impar
\((Z-1)/2\) | \(G_K((Z-1)/2)\) | \(G>Q/2\) | Impedir salida 00
\(3Z+2\) | \(G_{K+1}(3Z+2)\) | \(G>3Q\) | Impedir salida 01

En efecto, para \(d=1,\ldots,390\), \(P_d=\lfloor4961d/7863\rfloor\)
satisface
\[
    501\cdot3^{P_d}<500\cdot2^d,\qquad
    501\cdot2^d<500\cdot3^{P_d+1}.
\]
Se comprueban los 390 pares de desigualdades con enteros. Por
inversión valen también las separaciones de potencias para las
diferencias negativas. Una razón estrictamente mayor que uno en
la tabla supera \(501/500\), pues \(l\le17\) y la diferencia
binaria es \(j-l\) o \(j+1-l\). Si la diferencia es cero basta
que el exponente neto de tres sea positivo. Por la cota de \(Z\)
resulta \(V/G<x\) en los cuatro casos.

Para la segunda fila \(T(3Z+1)=T Z\). En las otras dos, si
\(Z+1=2^s u,\ u\) impar, \(s>0\), se llega a
\(U=T^s Z=3^s u-1\), par. Los dos bits que empiezan en \(U\)
son 00 si \(U\equiv0\bmod4\), y 01 si \(U\equiv2\bmod4\).
En el primer caso \(T^{s+1}((Z-1)/2)=T^{s+2}Z\), y en el
segundo \(T^{s+2}(3Z+2)=T^{s+2} Z\), por [F4-138](SALTO.md).
Si ambas salidas quedan impedidas, se descarta la rama aunque
no se haya leído todavía el primer cero. Existe tal cero porque
\(Z\) es entero positivo. Véase también
[`HuellaPar.dos_salidas`](lean/ColumnasPar.lean).

## F4-157. Cómo se leen las prohibiciones

Si \(w_{16}<16\) se mantiene la cota de
[F4-112](VECINO.md), inferior a 0,404138 por millón.
En caso contrario \(T^{16}x=3^{16}(x+1)/2^{16}-1\), por lo
que se conocen de partida sus \(K\) cifras ternarias.
Se propagan con el bit \(i=Z\bmod2\) por
\[
       w'=w+i,\qquad z'=(3^i z+i)2^{-1}\bmod3^K .
\]
El resto \(z\) es siempre 1 o 2 módulo 3. Los sitios \(3Z+1,3Z+2\)
se conocen con una cifra más. El resto de \((Z-1)/2\) se toma
con el inverso de dos en el módulo impar.

Se conservan el [signo de F4-57](CEROS.md) y las
[ecuaciones del vecino](VECINO.md) hasta 68, estas últimas
incluido el control de encuentro en esa fecha. El signo continúa
hasta el corte. Las dos prohibiciones de F4-156 se combinan con
las anteriores de la misma racha impar. Un estado adicional
tiene cinco valores posibles.

* 0 permite ambas salidas.
* 1 o 2 impiden 00 o 01 al fin de la racha. Leer un uno conserva
  la prohibición y añade las nuevas. Leer el primer cero produce
  3 o 4 respectivamente.
* 3 o 4 impiden que el bit inmediato sea cero o uno. Al leer el
  bit lícito caducan, y si es uno ya se prueban sus nuevas reglas.

Una rama se retira si ambas prohibiciones se juntan dentro de la
misma racha. En \(j=389\) sólo se aplica la primera comparación
de la tabla, junto con el peso exigido. Se permiten las
prohibiciones y el signo que queden pendientes. No se mira el
bit 390 de la palabra.

En enteros se usa
\[
   F(d)=\begin{cases}P_d&d>0,\\-1-P_{-d}&d\le0,\end{cases}
        \qquad P_0=0 .
\]
Los cuatro cortes para una ganancia \(3^p/2^l\) son, por orden,
\(w\le p+F(j-l),\ w+1\le p+F(j-l),\
w\le p+F(j+1-l),\ w+1\le p+F(j-l)\).
A partir de \(w=P_{390}+K+1\), ningún corte puede activarse
de nuevo, ni el caso de igualdad del signo. Se pueden reunir
los pesos superiores en ese nivel conservando los demás datos.

Como \(a\) es impar, cambiar \(t\) por \(t+2^n\) respeta todas
las decisiones leídas en \(16+n\) y cambia la paridad siguiente.
Así, cada palabra tiene exactamente una casilla binaria y cada
paso del filtro vale para todos sus miembros. La prohibición de
ambas salidas puede garantizar una reunión posterior a 389.

## F4-158. Cuenta binaria

En [la tabla de recorridos](evidencia/alturas.csv) los prefijos
se miden al entrar en 68, antes del corte de altura de esa fecha.
La fila \(K=1\) recupera el recuento de F4-112. La cuarta columna
es el techo en partes por millón tras los 373 bits, con seis
decimales. La última corresponde a F4-159.

\(K\) | Estados a 68 | Prefijos a 68 | Binaria | Con 14 cifras
---:|---:|---:|---:|---:
1 | 82 | 714402336320440 | 0,499629 | 0,470187
3 | 470 | 705650104380126 | 0,487453 | 0,458728
6 | 9802 | 701760258335358 | 0,481565 | 0,453187
8 | 80483 | 700014437312546 | 0,478861 | 0,450643
9 | 230644 | 699353841817298 | 0,477717 | 0,449566
10 | 660105 | 698827269040550 | 0,476656 | 0,448568

Para \(K=10\) la cuenta del filtro en peso 16 es exactamente

```text
9170500005930038587614600823868224635931990110962213641104337320916799246638932701871396079579888340935143
```

entre \(2^{373}\). De aquí se garantiza más del **99,99995233 %**
de las casillas de cada progresión \(r+2^{16}at\), incluido cada
padre. No es un valor exacto del número de casillas con mínimos.

* [Cálculo desde los dos extremos](control/alturaVecino.cpp).
  Los máximos de ganancia se obtienen fijando el primer paso impar
  inverso y recurriendo con una cifra menos. Se propagan los
  prefijos hasta 68 y se cuentan las continuaciones desde 389
  hacia atrás en seis palabras de 64 bits. Se multiplica cada
  multiplicidad de entrada por su recuento de salidas.
* [Cálculo hacia delante](control/directoAltura.cpp). Los máximos
  se obtienen por [enumeración de palabras](control/umbralesAltura.py)
  con control de los enteros bajos, de los 390 pisos y de cada
  arista usada del vecino. Se ordenan los prefijos y se avanza
  hasta 389 con doce palabras de 32 bits. Se conserva un nivel
  más de peso antes de agrupar. Ambos tamaños bastan ya que una
  cuenta de continuaciones o de prefijos nunca supera \(2^{373}\).

## F4-159. Cruce en los padres

De [F4-155](DERECHA.md) se reemplaza la cantidad binaria sólo en
los cinco padres de peso 16. Con \(K=10\), a 12 cifras ternarias
adicionales el peor caso queda bajo 0,449510 por millón y a 14
queda bajo **0,448568 por millón**, en 327679. Dando igual peso
a cada padre, la media de los techos exactos a 14 cifras es menor
que 0,041930 por millón. El [cálculo](control/unionAltura.py)
utiliza los enteros previos a redondear. Se guardan las
[90 filas del cruce](evidencia/unionAltura.csv).

Son cálculos externos. Para reproducir desde fase 4 ejecutar
`bash control/comprobarAltura.sh 4 derecha alturas union`.
La [prueba numérica de Lean](PENDIENTE.md) cubre una versión
reducida, sin los dos avisos y con reinicio de las cifras en 68.
Ninguna de las tres garantías, binaria, mixta o formal, excluye
por ahora que un mismo entero sobreviva a todos los cortes.
